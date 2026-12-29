module

meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts
import all PowerTransfer.Adapter
import all PowerTransfer.Trace
import all PowerTransfer.Lifts
import all PowerTransfer.Eighteen
import all PowerTransfer.Onset
import all PowerTransfer.Infinite
import all PowerTransfer.Coding
import all PowerTransfer
import all Examples

/-! Inspect proof terms. These checks fail if an import remains but the
stated direct theorem dependency disappears from the compiled proof. -/
open Lean PowerTransfer PowerTransfer.Eighteen
open TurmiteLean.Highways

run_cmd do
  let edges := [
    (``diagonal_cut_iff, ``traceFrom_iff),
    (``diagonal_cut_iff, ``diagonal_reads),
    (``diagonal_spectrum, ``diagonal_cut_iff),
    (``diagonal_spectrum, ``position_spectrum),
    (``every_multiple, ``diagonal_spectrum),
    (``transfer, ``TurmiteInterop.fixed_period_iff),
    (``periods, ``TurmiteInterop.period_sets),
    (``least, ``TurmiteInterop.least_period_iff),
    (``traceFrom_iff, ``TurmiteInterop.run_eq),
    (``machineRead_eq, ``TurmiteInterop.reading),
    (``project_step, ``Short.read_block),
    (``observed_iff, ``transfer),
    (``root_translation, ``Short.same_translation),
    (``divisible, ``LLRLLR.period_multiple_of_eighteen),
    (``exact_path_onset, ``LLRLLR.exact_path_onset),
    (``spectrum, ``transfer),
    (``least_eighteen, ``least),
    (``single_mark, ``least_eighteen),
    (``single_mark, ``exact_trace_onset),
    (``exact_trace_onset, ``traceFrom_iff),
    (``finite_paint_essential, ``observed_eighteen),
    (``fails_without_finite_paint, ``finite_paint_essential)]
  for (source, target) in edges do
    let some info := (← getEnv).find? source | throwError "Missing declaration {source}"
    let some term := info.value? true | throwError "Missing proof of {source}"
    unless term.getUsedConstants.contains target do
      throwError "Expected {source} to use {target} directly"
    logInfo m!"{source} uses {target}"

#print axioms PowerTransfer.observed_iff
#print axioms PowerTransfer.least_iff
#print axioms PowerTransfer.Eighteen.spectrum
#print axioms PowerTransfer.Eighteen.lag_iff
#print axioms PowerTransfer.Eighteen.least_eighteen
#print axioms PowerTransfer.Eighteen.single_mark
#print axioms PowerTransfer.no_uniform_onset
#print axioms PowerTransfer.Eighteen.diagonal_reads
#print axioms PowerTransfer.Eighteen.periodic_marks
#print axioms PowerTransfer.Eighteen.no_observation
#print axioms PowerTransfer.Eighteen.finite_paint_essential
#print axioms PowerTransfer.fails_without_finite_paint
#print axioms Examples.position_start
#print axioms Examples.sharp_threshold
#print axioms Examples.machine_least
#print axioms Examples.nine_phases

#print axioms PowerTransfer.Eighteen.diagonal_cut_iff
#print axioms PowerTransfer.Eighteen.diagonal_spectrum
#print axioms PowerTransfer.Eighteen.every_multiple
