module
public import Sun.UnitaryBasis

@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix Real Finset
variable {n : ℕ}

def matrixValues (n : ℕ) : Set ℝ :=
  {r | ∃ (H : M (Fin n)) (U : G (Fin n)), IsSelfAdjoint H ∧ H.trace = 0 ∧ special U ∧
    0 < ns H ∧ 0 < action U ∧ quotient (energy H U.val) (ns H) (action U) = r}

theorem scalar_subset (n : ℕ) : values n ⊆ matrixValues n := by
  rintro r ⟨α,θ,ha,ht,hm,hs,rfl⟩
  let H := diagonal (fun i => (α i : ℂ))
  have e : ns H = ∑ i, α i^2 := by
    simp [mass_entries,H,diagonal_apply,apply_ite norm,ite_pow]
  have f : energy H (diagU θ).val = ∑ i, (1-cos (θ i))*α i^2 := by
    unfold diagU
    simp [entries,H,diagonal_apply,apply_ite norm,ite_pow]
  refine ⟨H,diagU θ,?_,?_,(diag_det θ).trans ht,by rwa [e],by rwa [diag_action],?_⟩
  · change star H = H
    simp [H,star_eq_conjTranspose,diagonal_conjTranspose]
  · rw [trace_diagonal,← Complex.ofReal_sum,ha,Complex.ofReal_zero]
  · rw [f,e,diag_action]

theorem change_basis (V : G (Fin n)) (H D : M (Fin n)) :
    ns (star V.val * H * V.val) = ns H ∧
    energy (star V.val * H * V.val) D = energy H (V.val * D * star V.val) := by
  constructor
  · rw [ns,strip_right]
    exact strip_left V⁻¹ H H
  · have e : star V.val * H * V.val * star (star V.val * H * V.val) =
        star V.val * (H * star H) * V.val := by
      simp only [star_mul,star_star,mul_assoc]
      rw [← mul_assoc V.val (star V.val),V.property.2,one_mul]
    rw [energy,e,energy]
    have aux (A B : M (Fin n)) : dot (star V.val*A*V.val) B =
        dot A (V.val*B*star V.val) := by
      simp only [dot,star_mul,star_star,mul_assoc]
      rw [re_cyc (star V.val)]
      simp only [mul_assoc]
    rw [aux,mul_sub,mul_one,sub_mul,V.property.2]

theorem ratio_le {e m s r : ℝ} (he : 0 ≤ e) (hm : 0 < m) (hs : 0 < s) (hr : 0 ≤ r) :
    quotient e m s ≤ r ↔ e ≤ √(r*s)*m := by
  rw [quotient,div_le_iff₀ hs,← div_le_iff₀ hm,← sq_le_sq₀ (div_nonneg he hm.le)
    (sqrt_nonneg (r*s)),sq_sqrt (mul_nonneg hr hs.le)]

theorem matrix_upper {r : ℝ} (hr : 0 ≤ r) (hu : r ∈ upperBounds (values n)) :
    r ∈ upperBounds (matrixValues n) := by
  rintro _ ⟨H,U,hh,hz,hs,hm,ha,rfl⟩
  obtain ⟨V,θ,ht,e⟩ := unitary_basis U hs
  let K := star V.val * H * V.val
  have kh : star K = K := by simp [K,star_mul,hh.star_eq,mul_assoc]
  have kz : K.trace = 0 := by rw [show K = star V.val * H * V.val from rfl,trace_mul_cycle,V.property.2,one_mul,hz]
  have a : action U = ∑ i, (1-cos (θ i)) := by
    rw [← diag_action,action,action,e,tr,conj_trace]; rfl
  have pos (i) : 0 ≤ 1 - cos (θ i) := sub_nonneg.mpr (cos_le_one _)
  rw [a] at ha
  obtain ⟨k,l⟩ := change_basis V H (diagU θ).val
  rw [a,e,← l,← k]
  rw [← k] at hm
  have lo : 0 ≤ energy K (diagU θ).val := by
    unfold diagU
    rw [entries]
    exact sum_nonneg fun i _ => mul_nonneg (pos i) (sum_nonneg fun _ _ => sq_nonneg _)
  apply (ratio_le lo hm ha hr).mpr
  apply off_diagonal K kh kz θ
  intro α hα
  rcases (sum_nonneg (s := univ) (f := fun i => α i^2) (fun _ _ => sq_nonneg _)).eq_or_lt with h|h
  · have t := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h.symm
    simp only [fun i => t i (mem_univ i),mul_zero,sum_const_zero,le_refl]
  · apply (ratio_le (sum_nonneg (fun i _ => mul_nonneg (pos i) (sq_nonneg _))) h ha hr).mp
    exact hu ⟨α,θ,hα,ht,h,ha,rfl⟩

theorem matrix_sup (hn : 2 ≤ n) : sSup (matrixValues n) = Phi n := by
  have lo : 1 ≤ Phi n := le_csSup (bounded n) (endpoint hn)
  have ub : Phi n ∈ upperBounds (values n) := fun _ h => le_csSup (bounded n) h
  have b := matrix_upper (zero_le_one.trans lo) ub
  apply le_antisymm (csSup_le ⟨1,scalar_subset n (endpoint hn)⟩ b)
  exact csSup_le ⟨1,endpoint hn⟩ (fun _ h => le_csSup ⟨_,b⟩ (scalar_subset n h))

theorem matrix_phase (hn : 2 ≤ n) :
    (n ≤ 5 → IsGreatest (matrixValues n) 1) ∧ (6 ≤ n → 1 < sSup (matrixValues n)) :=
  ⟨fun hl => ⟨scalar_subset n (endpoint hn),matrix_upper zero_le_one (maximum hn hl).2⟩,
   fun hl => by rw [matrix_sup hn]; exact (phase hn).2 hl⟩
end Singular
end Sun
