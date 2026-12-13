module
public import Sun.OffDiagonal
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

def diagU (θ : Fin n → ℝ) : G (Fin n) :=
  ⟨diagonal (fun i => cis (θ i)), by
    simp only [Unitary.mem_iff,star_eq_conjTranspose,diagonal_conjTranspose,
      diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,neg_add_cancel,add_neg_cancel,
      cis_zero,diagonal_one,and_self]⟩

theorem diag_det (θ : Fin n → ℝ) : (diagU θ).val.det = cis (∑ i, θ i) := by
  rw [diagU]; exact Matrix.det_diagonal.trans (cis_sum θ)

theorem diag_action (θ : Fin n → ℝ) :
    action (diagU θ) = ∑ i, (1-Real.cos (θ i)) := by
  simp [action,tr,diagU,Complex.re_sum,cis_re,dim]

theorem conj_det (V : G (Fin n)) (A : M (Fin n)) :
    (V.val * A * star V.val).det = A.det := by
  rw [det_mul,det_mul,mul_comm V.val.det,mul_assoc,← det_mul,V.property.2,det_one,mul_one]

theorem conj_trace (V : G (Fin n)) (A : M (Fin n)) :
    (V.val * A * star V.val).trace = A.trace := by
  rw [trace_mul_cycle,V.property.1,one_mul]

theorem exp_diag {H : M (Fin n)} (hh : IsSelfAdjoint H) :
    ∃ (V : G (Fin n)) (θ : Fin n → ℝ),
      H.trace = ↑(∑ i, θ i) ∧ exp (Complex.I • H) = V.val * (diagU θ).val * star V.val := by
  have h := Matrix.isHermitian_iff_isSelfAdjoint.mpr hh
  let V := h.eigenvectorUnitary
  let θ := h.eigenvalues
  let D := diagonal (fun i => (θ i : ℂ))
  have e : H = V.val * D * star V.val := h.spectral_theorem
  have inv : V.val⁻¹ = star V.val := Matrix.inv_eq_right_inv V.property.2
  have unit : IsUnit V.val := ⟨⟨V.val,star V.val,V.property.2,V.property.1⟩,rfl⟩
  refine ⟨V,θ,?_,?_⟩
  · rw [e,conj_trace,Complex.ofReal_sum]
    exact trace_diagonal _
  · rw [e,← Matrix.smul_mul,← Matrix.mul_smul,← inv,Matrix.exp_conj _ _ unit]
    suffices exp (Complex.I • D) = (diagU θ).val by rw [this]
    unfold D
    rw [← diagonal_smul,exp_diagonal]
    apply congrArg diagonal
    funext i
    rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,mul_comm]
    exact congrFun Complex.exp_eq_exp_ℂ.symm _

def flow {H : M (Fin n)} (hh : IsSelfAdjoint H) (t : ℝ) : G (Fin n) :=
  ⟨exp (t • (Complex.I • H)), by
    let A := t • (Complex.I • H)
    have h : star A = -A := by simp [A,star_smul,hh.star_eq]
    change exp A ∈ unitary _
    rw [Unitary.mem_iff,star_exp,h,← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,add_neg_cancel,neg_add_cancel,
      exp_zero]
    exact ⟨rfl,rfl⟩⟩

theorem flow_inv {H : M (Fin n)} (hh : IsSelfAdjoint H) (t : ℝ) :
    (flow hh t)⁻¹ = flow hh (-t) := by
  apply Subtype.ext
  change star (exp (t • (Complex.I • H))) = exp ((-t) • (Complex.I • H))
  rw [star_exp]
  simp [star_smul,hh.star_eq]

theorem flow_su {H : M (Fin n)} (hh : IsSelfAdjoint H) (hz : H.trace = 0) (t : ℝ) :
    special (flow hh t) := by
  have h : IsSelfAdjoint (t • H) := by
    change star (t • H) = t • H
    rw [star_smul,star_trivial,hh.star_eq]
  obtain ⟨V,θ,e,k⟩ := exp_diag h
  rw [trace_smul,hz,smul_zero] at e
  have s : ∑ i, θ i = 0 := Complex.ofReal_eq_zero.mp e.symm
  change (exp (t • (Complex.I • H))).det = 1
  rw [smul_comm,k,conj_det,diag_det,s,cis_zero]
end Singular
end Sun
