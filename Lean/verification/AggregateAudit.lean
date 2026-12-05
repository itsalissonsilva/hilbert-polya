import HilbertPolya.PrimeDilationFromWindows
import Lean.Util.FoldConsts

open Lean HilbertPolya.Weil

-- Follow project declarations through their elaborated types and proof terms.
-- Private auxiliary lemmas carry the module name after their _private prefix.
private partial def projectDependencies (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n || !n.toString.contains "HilbertPolya." then
      projectDependencies env ns seen
    else
      let deps := (env.find? n).toList.flatMap (fun decl => decl.getUsedConstantsAsSet.toList)
      projectDependencies env (deps ++ ns) (seen.insert n)

run_cmd
  let deps := projectDependencies (← getEnv) [``positive_of_sparsePrimeWindows]
  for n in [``outer_rect_residueTotal_zero, ``aggregate_strip_nonneg,
      ``rectTotal_tendsto_form_of_heights] do
    unless deps.contains n do throwError "aggregate positivity is missing {n}"
  for n in [``positive_of_windowTransfer, ``multiplier_zero_off_axis, ``exists_detecting_test,
      ``centeredXi_root_on_axis, ``windowTransfer_of_primeCutoff, ``generator_zero_locations] do
    if deps.contains n then throwError "aggregate positivity unexpectedly uses {n}"
  logInfo "Checked the aggregate positivity proof uses exterior totals, the shrinking-strip bound, and the height limit, independently of the individual-root transfer and spectral identification."
  let stone := projectDependencies (← getEnv) [``prime_generator_of_positive]
  for n in [``exists_detecting_test, ``centeredXi_root_on_axis, ``generator_zero_locations] do
    if stone.contains n then throwError "the generator construction unexpectedly uses {n}"
  let finalDeps := projectDependencies (← getEnv) [``prime_dilation_of_sparsePrimeWindows]
  for n in [``positive_of_sparsePrimeWindows, ``prime_generator_of_positive,
      ``abs_re_form_translate_le_self, ``generator_zero_locations] do
    unless finalDeps.contains n do throwError "the final proof is missing {n}"
  logInfo "Checked the operator theorem uses aggregate positivity, the Stone generator, the unitary orbit bound and full zero-set identification."

#print positive_of_sparsePrimeWindows
#print axioms positive_of_sparsePrimeWindows
#print prime_dilation_of_positive
#print axioms prime_dilation_of_positive
#print prime_dilation_of_sparsePrimeWindows
#print axioms prime_dilation_of_sparsePrimeWindows
