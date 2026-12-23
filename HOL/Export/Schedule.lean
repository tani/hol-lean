import HOL.Export.Prf

namespace HOL.Export.Schedule
open _root_.Std (HashSet)

abbrev Load := String → Option (Array Node)
/-- Registered or previously replayed proofs are leaves. -/
def fromStore (stored : String → Option Thm) (skip : String → Bool) : Load :=
  fun n => do
    let th ← stored n
    if skip n then return #[]
    return linearize th.prf

abbrev Job := String × Array Node
inductive Task where
  | enter (n : String)
  | close (n : String) (code : Array Node)

structure State where
  active : HashSet String := {}
  finished : HashSet String := {}
  rev : List Job := []

def State.start (s : State) (n : String) : State :=
  {s with active := s.active.insert n}

def State.finish (s : State) (n : String) (code : Array Node) : State :=
  {active := s.active.erase n, finished := s.finished.insert n, rev := (n,code) :: s.rev}

/-- The outer Option denotes possible divergence of an arbitrary lookup
    oracle. A finite acyclic graph yields an ordinary success, proved in HOL.ExportSchedule. -/
def walk (load : Load) (todo : List Task) (s : State) : Option (Except String State) :=
  match todo with
  | [] => some (.ok s)
  | .close n code :: rest => walk load rest (s.finish n code)
  | .enter n :: rest =>
    if s.finished.contains n then walk load rest s
    else if s.active.contains n then some (.error s!"hol export: the proof of '{n}' depends on itself")
    else match load n with
      | none => some (.error s!"hol export: no theorem is stored as '{n}'")
      | some code =>
        walk load ((storedNames code).map Task.enter ++ .close n code :: rest) (s.start n)
partial_fixpoint

def plan (load : Load) (roots : List String) : Option (Except String (List Job)) :=
  (walk load (roots.map Task.enter) {}).map (Except.map (fun s => s.rev.reverse))

end HOL.Export.Schedule
