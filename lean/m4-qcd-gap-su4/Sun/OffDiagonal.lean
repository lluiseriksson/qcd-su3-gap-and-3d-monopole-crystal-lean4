module
public import Sun.SingularPhase

/-! The diagonal and the symmetric pairs of off-diagonal entries are
separate trace-zero tests. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix Finset Real
variable {n : ℕ}

theorem pair_test (d : Fin n → ℝ) (r : ℝ)
    (bound : ∀ α : Fin n → ℝ, (∑ i, α i) = 0 →
      ∑ i, d i*α i^2 ≤ r * ∑ i, α i^2) (i j : Fin n) (h : i ≠ j) :
    d i + d j ≤ 2*r := by
  let a (k : Fin n) : ℝ := (if k=i then 1 else 0) - (if k=j then 1 else 0)
  have e (k) : a k ^ 2 = (if k=i then (1:ℝ) else 0) + (if k=j then 1 else 0) := by
    by_cases u : k=i
    · simp [a,u,h]
    · simp [a,u]
  have t := bound a (by simp [a,sum_sub_distrib])
  simp only [e,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',
    mem_univ,ite_true] at t
  linarith

theorem symmetric_test (d : Fin n → ℝ) (r : ℝ)
    (bound : ∀ α : Fin n → ℝ, (∑ i, α i) = 0 →
      ∑ i, d i*α i^2 ≤ r * ∑ i, α i^2)
    (W : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (sym : ∀ i j, W i j = W j i) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) (diag : ∀ i, W i i = a i^2) :
    ∑ i, d i*(∑ j, W i j) ≤ r * ∑ i, ∑ j, W i j := by
  let b i := d i-r
  have aux (i j) : (b i+b j)*W i j ≤ if j=i then 2*b i*a i^2 else 0 := by
    split
    · rename_i h; subst j; rw [diag]; exact le_of_eq (by ring)
    · rename_i h
      exact mul_nonpos_of_nonpos_of_nonneg
        (by unfold b; linarith [pair_test d r bound i j (Ne.symm h)]) (hw i j)
  have e := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => aux i j))
  simp only [sum_ite_eq',mem_univ,ite_true,add_mul,sum_add_distrib] at e
  have sw : ∑ i, ∑ j, b j * W i j = ∑ i, ∑ j, b i * W i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j]
  rw [sw] at e
  simp only [b,← mul_sum, mul_assoc,sub_mul,sum_sub_distrib] at e
  linarith only [e,bound a ha]

def energy (H U : M (Fin n)) := dot (H * star H) (1-U)

theorem entries (H : M (Fin n)) (θ : Fin n → ℝ) :
    energy H (diagonal (fun i => cis (θ i))) =
      ∑ i, (1-cos (θ i)) * ∑ j, ‖H i j‖^2 := by
  have e (i) : (H * star H) i i = ↑(∑ j, ‖H i j‖^2) := by
    simp [Matrix.mul_apply,star_eq_conjTranspose,Complex.mul_conj,Complex.sq_norm]
  unfold energy dot tr
  rw [star_sub,star_one,mul_sub,mul_one,Matrix.trace_sub,Complex.sub_re]
  simp only [Matrix.trace,diag_apply,Complex.re_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [star_eq_conjTranspose (diagonal _),diagonal_conjTranspose,Matrix.mul_diagonal,e]
  simp only [Complex.mul_re,Pi.star_apply,Complex.star_def,Complex.conj_re,cis_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem mass_entries (H : M (Fin n)) : ns H = ∑ i, ∑ j, ‖H i j‖^2 := by
  simp [ns,dot,tr,Matrix.trace,Complex.re_sum,Matrix.mul_apply,star_eq_conjTranspose,
    Complex.mul_conj,Complex.sq_norm]

theorem off_diagonal (H : M (Fin n)) (hh : star H = H) (hz : H.trace = 0)
    (θ : Fin n → ℝ) (r : ℝ)
    (bound : ∀ α : Fin n → ℝ, (∑ i, α i) = 0 →
      ∑ i, (1-cos (θ i))*α i^2 ≤ r * ∑ i, α i^2) :
    energy H (diagonal (fun i => cis (θ i))) ≤ r * ns H := by
  rw [entries,mass_entries]
  have e (i j) : star (H j i) = H i j := by
    simpa [star_eq_conjTranspose] using congrArg (fun A : M (Fin n) => A i j) hh
  refine symmetric_test _ _ bound (fun i j => ‖H i j‖^2) (fun _ _ => sq_nonneg _) ?_
    (fun i => (H i i).re) ?_ ?_
  · intro i j
    rw [← e i j,norm_star]
  · simpa [Matrix.trace,Complex.re_sum] using congrArg Complex.re hz
  · intro i
    have q := congrArg Complex.im (e i i)
    simp at q
    have t : (H i i).im = 0 := by linarith
    rw [Complex.sq_norm,Complex.normSq_apply,t]; ring
end Singular
end Sun
