module
public import Sun.Basic

@[expose] public noncomputable section
namespace Sun
open Finset
def beta (n : ℝ) := (n^2-3*n+3)/(n*(n-1))

theorem beta_pos {n : ℝ} (hn : 2 ≤ n) : 0 < beta n := by
  apply div_pos _ (mul_pos (by linarith) (by linarith))
  nlinarith [sq_nonneg (n-1.5)]

/- Diagonal vs. total squared mass for a centered Gram matrix. -/
set_option maxHeartbeats 1500000 in
theorem centered {m : ℕ} (hm : 2 < (m : ℝ)) (d : Fin m → ℝ) (X : Fin m → Fin m → ℝ)
    (diag : ∀ i, X i i = d i) (sym : ∀ i j, X i j = X j i)
    (row : ∀ i, ∑ j, X i j = 0) (cs : ∀ i j, X i j ^ 2 ≤ d i * d j) :
    ∑ i, d i ^ 2 ≤ beta m * (∑ i, d i)^2 := by
  let n : ℝ := m
  let S := ∑ i, d i
  let D := ∑ i, d i ^ 2
  let c := S/(n-1)
  have hn : 2 < n := hm
  let A (i j : Fin m) := (n-2)^2*d i*d j + 2*(n-2)*(d i+d j-c)*X i j +
      (d i^2+d j^2+c^2+2*d i*d j-2*c*d i-2*c*d j)
  have lo : ∑ i, (n*d i-c)^2 ≤ ∑ i, ∑ j, A i j := by
    refine sum_le_sum fun i _ => ?_
    have ha : (n*d i-c)^2 = A i i := by unfold A; rw [diag]; ring
    rw [ha]
    refine Finset.single_le_sum (f := A i) ?_ (mem_univ i)
    intro j _
    unfold A
    linarith only [sq_nonneg ((n-2)*X i j + d i+d j-c),
      mul_le_mul_of_nonneg_left (cs i j) (sq_nonneg (n-2))]
  have col (j) : ∑ i, X i j = 0 := by simp_rw [sym _ j]; exact row j
  have cross : ∑ i, ∑ j, 2*(n-2)*(d i+d j-c)*X i j = 0 := by
    simp only [mul_assoc, sub_mul, add_mul, ← mul_sum, sum_sub_distrib, sum_add_distrib, row,
      mul_zero, zero_add, sub_zero]
    rw [sum_comm]
    simp only [← mul_sum, col, mul_zero, sum_const_zero, sub_zero]
  have low : ∑ i, (n*d i-c)^2 = n^2*D - 2*n*c*S + n*c^2 := by
    simp only [show ∀ x : ℝ, (n*x-c)^2 = n^2*x^2 - 2*n*c*x+c^2 by intro x; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul,D,S,n]
  have hi : ∑ i, ∑ j, A i j =
      (n-2)^2*S*S + (n*D+n*D+n*n*c^2+2*S*S-4*n*c*S) := by
    unfold A
    simp only [sum_add_distrib,sum_sub_distrib,cross]
    simp only [← mul_sum, ← sum_mul, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold D S n
    ring
  rw [low,hi] at lo
  change D ≤ beta n * S^2
  have hc : (n-1)*c = S := mul_div_cancel₀ _ (by linarith : n-1 ≠ 0)
  rw [beta, div_mul_eq_mul_div, le_div_iff₀ (by nlinarith : 0 < n*(n-1))]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n-2)
  rw [← hc] at lo ⊢
  linarith only [mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ n-1)]

theorem polygon {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℂ) (hx : ∑ i, x i = 0) :
    ∑ i, (‖x i‖^2)^2 ≤ beta n * (∑ i, ‖x i‖^2)^2 := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    simp [Fin.sum_univ_succ] at hx
    have e : x 0 = -x 1 := eq_neg_of_add_eq_zero_left hx
    simp [Fin.sum_univ_succ,e,beta]
    norm_num
    apply le_of_eq
    ring
  let X (i j : Fin n) := (x i).re*(x j).re + (x i).im*(x j).im
  refine centered (by exact_mod_cast hl) (fun i => ‖x i‖^2) X ?_ ?_ ?_ ?_
  · intro i
    rw [Complex.sq_norm, Complex.normSq_apply]
  · intro i j
    unfold X
    ring
  · intro i
    simp only [X,sum_add_distrib,← mul_sum,← Complex.re_sum,← Complex.im_sum,hx]
    simp
  · intro i j
    simp only [X,Complex.sq_norm,Complex.normSq_apply]
    linarith only [sq_nonneg ((x i).re*(x j).im - (x i).im*(x j).re)]

theorem chord_moment {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℂ)
    (hu : ∀ i, ‖v i‖ = 1) (hp : ∏ i, v i = 1) :
    ∑ i, (‖v i - 1‖^2)^2 ≤ beta n * (∑ i, ‖v i - 1‖^2)^2 := by
  let a (j : ℕ) := if h : j < n then v ⟨j,h⟩ else 1
  let p (k : ℕ) := ∏ j ∈ range k, a j
  have ha (i : Fin n) : a i = v i := by simp [a,i.isLt]
  have hpn : p n = 1 := by
    unfold p
    rw [← Fin.prod_univ_eq_prod_range]
    simpa only [ha] using (show (∏ i : Fin n, a i) = 1 by simp only [ha,hp])
  have eq (i : Fin n) : ‖p (i.val+1) - p i.val‖ = ‖v i - 1‖ := by
    have h : ‖p i.val‖ = 1 := by
      unfold p
      rw [norm_prod]
      apply prod_eq_one
      intro j hj
      simp [a, lt_trans (mem_range.mp hj) i.isLt,hu]
    rw [show p (i.val+1) = p i.val * v i by unfold p; rw [prod_range_succ,ha],
      ← mul_sub_one, norm_mul,h,one_mul]
  have hz : ∑ i : Fin n, (p (i.val+1) - p i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => p (j+1) - p j),sum_range_sub,hpn]
    simp [p]
  simpa only [eq] using polygon hn _ hz
end Sun
