module
public import Sun.Exponential
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! In finite dimension the argument is continuous on the spectrum, including
when the spectrum contains -1. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix Complex Unitary
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

theorem unitary_log (U : G (Fin n)) :
    ∃ H : M (Fin n), IsSelfAdjoint H ∧ NormedSpace.exp (I • H) = U.val := by
  refine ⟨(argSelfAdjoint U).val,(argSelfAdjoint U).property,?_⟩
  have ha : ContinuousOn (fun z : ℂ => (z.arg : ℂ)) (spectrum ℂ U.val) :=
    (Matrix.finite_spectrum _).continuousOn _
  have hb : ContinuousOn arg (spectrum ℂ U.val) := (Matrix.finite_spectrum _).continuousOn _
  rw [argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ U.val]
  congr! 1 with y hy
  have hr : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary U.property hy
  simpa only [smul_eq_mul,← exp_eq_exp_ℂ, mul_comm I,hr,ofReal_one,one_mul]
    using norm_mul_exp_arg_mul_I y

theorem unitary_basis (U : G (Fin n)) (hs : special U) :
    ∃ (V : G (Fin n)) (θ : Fin n → ℝ), cis (∑ i, θ i) = 1 ∧
      U.val = V.val * (diagU θ).val * star V.val := by
  obtain ⟨H,hh,he⟩ := unitary_log U
  obtain ⟨V,θ,_,e⟩ := exp_diag hh
  rw [he] at e
  refine ⟨V,θ,?_,e⟩
  unfold special at hs
  rwa [e,conj_det,diag_det] at hs
end Singular
end Sun
