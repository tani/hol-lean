import HOL.Semantics.Extension
import HOL.Export.Correctness
import HOL.Export.Total
import HOL.ExportGraph
import HOL.ExportSchedule
import HOL.ExportFaithful
import HOL.ExportFailure
import HOL.Fibres
import HOL.Kernel.CTerm
import HOL.Library.Export
import HOL.Frontend.Tactic
/-
Audit of the axioms.  The build fails if one of the results or rules below depends
on anything but Lean's three standard axioms `propext`, `Classical.choice` and
`Quot.sound`; in particular if it depends on `sorry` or `native_decide`.
-/

/-! ### The metatheory -/

/-- info: 'HOL.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.soundness

/-- info: 'HOL.Model.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Model.extend

/-- info: 'HOL.Agrees.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Agrees.valid_iff

/-- info: 'HOL.standard_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.standard_has_model

/-- info: 'HOL.consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.consistency

/-- info: 'HOL.consistency_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.consistency_F

/-- info: 'HOL.Theory.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.sound

/-! ### Typed embedding, specialization and translation validation -/

/-- info: 'HOL.Embedding.Code.exact_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.exact_image

/-- info: 'HOL.Embedding.Code.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.agrees

/-- info: 'HOL.Embedding.Code.term_subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.term_subst

/-- info: 'HOL.Embedding.Code.type_subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.type_subst

/-- info: 'HOL.Embedding.Code.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.derivation

/-- info: 'HOL.Embedding.Code.standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.standard

/-- info: 'HOL.Embedding.compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.compatible_iff

/-- info: 'HOL.Embedding.instance_truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.instance_truth

/-- info: 'HOL.Embedding.Collision.nonreflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Collision.nonreflection

/-- info: 'HOL.Embedding.Code.erase_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.Code.erase_compile

/-- info: 'HOL.Embedding.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.roundtrip

/-- info: 'HOL.Embedding.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.inverse

/-- info: 'HOL.Embedding.conclusion_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.conclusion_sound

/-- info: 'HOL.Embedding.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.closed

/-- info: 'HOL.Embedding.instance_sequent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.instance_sequent

/-- info: 'HOL.Embedding.no_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Embedding.no_merge

/-- info: 'HOL.Export.Statement.lookup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.lookup_spec

/-- info: 'HOL.Export.Statement.emit_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.emit_correct

/-- info: 'HOL.Export.Statement.premises_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.premises_correct

/-- info: 'HOL.Export.Statement.bind_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.bind_correct

/-- info: 'HOL.Export.Statement.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.compile_correct

/-- info: 'HOL.Export.Statement.publish_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.publish_correct

/-- info: 'HOL.Export.Statement.hasTheorem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.hasTheorem_iff

/-- info: 'HOL.Export.Statement.validate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.validate_correct

/-- info: 'HOL.Export.Statement.export_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.export_correct

/-- info: 'HOL.Export.Statement.standard_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.standard_export

/-- info: 'HOL.Export.Statement.Receipt.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Receipt.correct

/-- info: 'HOL.Export.Statement.ty_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.ty_correct

/-- info: 'HOL.Export.Statement.tys_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.tys_correct

/-- info: 'HOL.Export.Statement.constant_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.constant_correct

/-- info: 'HOL.Export.Statement.equality_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.equality_correct

/-- info: 'HOL.Export.Statement.validate_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.validate_store

/-- info: 'HOL.Export.Statement.hol_export_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.hol_export_correct

/-- info: 'HOL.Export.Statement.recheck_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.recheck_correct

/-! ### Statement generation, decision procedure and limits of replay -/

/-- info: 'HOL.Export.expand_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.expand_cost

/-- info: 'HOL.Export.expand_nodes_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.expand_nodes_cost

/-- info: 'HOL.Export.Graph.linearize_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Graph.linearize_ordered

/-- info: 'HOL.Export.Graph.linearize_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Graph.linearize_exact

/-- info: 'HOL.Export.Graph.storedNames_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Graph.storedNames_exact

/-- info: 'HOL.Export.Schedule.plan_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Schedule.plan_total

/-- info: 'HOL.Export.Schedule.fromStore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Schedule.fromStore_total

/-- info: 'HOL.Export.Statement.Chain.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Chain.holds_iff

/-- info: 'HOL.Export.Statement.prepare_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.prepare_total

/-- info: 'HOL.Export.Statement.receipt_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.receipt_faithful

/-- info: 'HOL.Export.Statement.Faithful.withProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Faithful.withProof

/-- info: 'HOL.Export.Statement.SameSymbols.compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.SameSymbols.compile_eq

/-- info: 'HOL.Export.Equation.derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Equation.derives

/-- info: 'HOL.Export.History.subproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.History.subproof

/-- info: 'HOL.Export.History.derives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.History.derives

/-- info: 'HOL.Export.Eligible.derive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Eligible.derive

/-- info: 'HOL.Export.Eligible.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Eligible.node

/-- info: 'HOL.Export.Eligible.scheduled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Eligible.scheduled

/-- info: 'HOL.Export.Execution.runs_binders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_binders

/-- info: 'HOL.Export.Execution.binder_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.binder_count

/-- info: 'HOL.Export.Execution.context_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.context_const

/-- info: 'HOL.Export.Execution.context_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.context_type

/-- info: 'HOL.Export.Execution.ProofOps.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.ProofOps.certify

/-- info: 'HOL.Export.Execution.runs_given' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_given

/-- info: 'HOL.Export.Execution.definition_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.definition_step

/-- info: 'HOL.Export.Execution.absRep_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.absRep_step

/-- info: 'HOL.Export.Execution.repAbs_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.repAbs_step

/-- info: 'HOL.Export.Execution.eligible_definition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.eligible_definition

/-- info: 'HOL.Export.Execution.runs_eligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_eligible

/-- info: 'HOL.Export.Execution.unmatched_axiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.unmatched_axiom

/-- info: 'HOL.Export.Execution.empty_axioms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.empty_axioms

/-- info: 'HOL.Export.Execution.missing_axiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.missing_axiom

/-- info: 'HOL.Export.Execution.eligible_axiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.eligible_axiom

/-- info: 'HOL.Export.Execution.occupied_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.occupied_name

/-- info: 'HOL.Export.Execution.registration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.registration

/-- info: 'HOL.Export.Execution.runs_audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_audit

/-- info: 'HOL.Export.Execution.runs_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_presentation

/-- info: 'HOL.Export.Execution.runs_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_known

/-- info: 'HOL.Export.Execution.runs_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_native

/-- info: 'HOL.Export.Execution.runs_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_raw

/-- info: 'HOL.Export.Execution.runs_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_certified

/-- info: 'HOL.Export.Execution.Step.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.Step.runs

/-- info: 'HOL.Export.Execution.runs_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_nodes

/-- info: 'HOL.Export.Execution.runs_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_finish

/-- info: 'HOL.Export.Execution.runs_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_fresh

/-- info: 'HOL.Export.Execution.runs_stored_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_stored_loop

/-- info: 'HOL.Export.Execution.runs_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_stored

/-- info: 'HOL.Export.Execution.runs_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_leaf

/-- info: 'HOL.Export.Execution.runs_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_named

/-- info: 'HOL.Export.Execution.runs_hol_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.runs_hol_export

/-- info: 'HOL.Export.Execution.missing_definition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.missing_definition

/-- info: 'HOL.Export.Execution.missing_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.missing_nodes

/-- info: 'HOL.Export.Execution.missing_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.missing_stored

/-- info: 'HOL.Export.Execution.fails_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.fails_replay

/-- info: 'HOL.Export.Execution.missing_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.missing_export

/-- info: 'HOL.Export.Execution.Fails.not_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.Fails.not_runs

/-- info: 'HOL.Export.Execution.faithful_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Execution.faithful_obstruction

/-- info: 'HOL.Export.Schedule.retries_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Schedule.retries_lt

/-- info: 'HOL.Export.Statement.Faithful.missing_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Faithful.missing_certificate

/-- info: 'HOL.Export.Graph.linearize_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Graph.linearize_correct

/-- info: 'HOL.Export.Statement.matchConst_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.matchConst_complete

/-- info: 'HOL.Export.Statement.compile_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.compile_total

/-- info: 'HOL.Export.Statement.compile_total_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.compile_total_correct

/-- info: 'HOL.Export.Statement.generate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.generate_total

/-- info: 'HOL.Export.Statement.standard_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.standard_total

/-- info: 'HOL.Export.Statement.stored_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.stored_dependency

/-- info: 'HOL.Export.Statement.missing_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.missing_dependency

/-- info: 'HOL.Export.Statement.Counterexample.input_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Counterexample.input_accepted

/-- info: 'HOL.Export.Statement.Counterexample.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Counterexample.covered

/-- info: 'HOL.Export.Statement.Counterexample.actual_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Counterexample.actual_statement

/-- info: 'HOL.Export.Statement.Counterexample.no_proof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Counterexample.no_proof

/-- info: 'HOL.Export.Statement.Counterexample.no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.Counterexample.no_model

/-- info: 'HOL.Export.Statement.validated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.validated_iff

/-- info: 'HOL.Export.Statement.verification_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.verification_total

/-- info: 'HOL.Export.Statement.no_unconditional_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Export.Statement.no_unconditional_export

/-! ### Theorems of the kernel, and the functions making them outside the rules -/

/-- info: 'HOL.Thm.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.sound

/-- info: 'HOL.Thm.sound'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.sound'

/-- info: 'HOL.Thm.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.refl

/-- info: 'HOL.Thm.assume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.assume

/-- info: 'HOL.Thm.liftTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.liftTo

/-- info: 'HOL.Thm.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.lift

/-- info: 'HOL.Thm.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.store

/-- info: 'HOL.Thm.beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.beta

/-- info: 'HOL.Thm.abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.abs

/-- info: 'HOL.Thm.inst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.inst

/-- info: 'HOL.Thm.instType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Thm.instType

/-! ### The ten primitive rules, and their variants for a later theory -/

/-- info: 'HOL.Kernel.REFL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.REFL

/-- info: 'HOL.Kernel.TRANS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.TRANS

/-- info: 'HOL.Kernel.MK_COMB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.MK_COMB

/-- info: 'HOL.Kernel.ABS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ABS

/-- info: 'HOL.Kernel.BETA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.BETA

/-- info: 'HOL.Kernel.ASSUME' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ASSUME

/-- info: 'HOL.Kernel.EQ_MP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.EQ_MP

/-- info: 'HOL.Kernel.DEDUCT_ANTISYM_RULE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.DEDUCT_ANTISYM_RULE

/-- info: 'HOL.Kernel.INST_TYPE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_TYPE

/-- info: 'HOL.Kernel.INST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST

/-- info: 'HOL.Kernel.INST_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_IN

/-- info: 'HOL.Kernel.INST_TYPE_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.INST_TYPE_IN

/-- info: 'HOL.Kernel.ABS_IN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.ABS_IN

/-! ### Certified terms -/

/-- info: 'HOL.CTerm.REFL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.REFL

/-- info: 'HOL.CTerm.ASSUME' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.ASSUME

/-- info: 'HOL.CTerm.BETA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.BETA

/-- info: 'HOL.CTerm.INST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.CTerm.INST

/-! ### Extending a theory -/

/-- info: 'HOL.Kernel.newType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newType

/-- info: 'HOL.Kernel.newConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newConstant

/-- info: 'HOL.Kernel.newAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newAxiom

/-- info: 'HOL.Kernel.newBasicDefinition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newBasicDefinition

/-- info: 'HOL.Kernel.newBasicTypeDefinition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Kernel.newBasicTypeDefinition

/-! ### Theories -/

/-- info: 'HOL.Theory.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.initial

/-- info: 'HOL.Theory.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.extend

/-- info: 'HOL.Theory.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Theory.join

/-! ### Exported theorems

The command `hol_export` and the tactic `hol_light` make this check for each theorem.  For the
theorems of the library it is made here, for some of them, and for all at once. -/

/-- info: HOL.ADD_COMM (m n : ℕ) : m + n = n + m -/
#guard_msgs in #check HOL.ADD_COMM
example : ∀ m n : Nat, m + n = n + m := HOL.ADD_COMM

/-- info: 'HOL.ADD_COMM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.ADD_COMM

open HOL.Native in
section
-- theorems.ml
example {A : Type} [Nonempty A] (P Q : A → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ ∀ x, Q x :=
  FORALL_AND_THM P Q
example (p q r : Prop) : (p ∧ q) ∧ r ↔ p ∧ q ∧ r := (CONJ_ASSOC p q r).symm
-- class.ml
example (p : Prop) : p ∨ ¬p := EXCLUDED_MIDDLE p
example {A B : Type} [Nonempty A] [Nonempty B] (P : A → B → Prop) :
    (∀ x, ∃ y, P x y) ↔ ∃ f : A → B, ∀ x, P x (f x) := SKOLEM_THM P
-- pair.ml, nums.ml
example {A B : Type} [Nonempty A] [Nonempty B] (p : A × B) : ∃ x y, p = (x, y) := PAIR_SURJECTIVE p
example (P : Nat → Prop) : (P 0 ∧ ∀ n, P n → P (n + 1)) → ∀ n, P n := num_INDUCTION P
-- arith.ml
example (m n p : Nat) : m * (n + p) = m * n + m * p := LEFT_ADD_DISTRIB m n p
example (m n : Nat) : ¬ n = 0 → m = m / n * n + m % n ∧ m % n < n := DIVISION m n
example (P : Nat → Prop) : (∃ n, P n) ↔ ∃ n, P n ∧ ∀ m, m < n → ¬ P m := num_WOP P
end

/-- info: 'HOL.Native.FORALL_AND_THM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.FORALL_AND_THM

/-- info: 'HOL.Native.SKOLEM_THM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.SKOLEM_THM

/-- info: 'HOL.Native.DIVISION' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HOL.Native.DIVISION

-- all theorems of the library
open Lean in
run_meta do
  let names := (← getEnv).constants.fold (init := []) fun l n _ =>
    if (`HOL.Native).isPrefixOf n then n :: l else l
  if names.length < 5000 then throwError "{names.length}"
  HOL.Export.checkAxioms names
