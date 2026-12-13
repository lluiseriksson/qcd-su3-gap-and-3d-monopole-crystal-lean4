module
public import Sun.Odd
public import Sun.Six

/-! A diagonal quadratic form compressed to the trace-zero hyperplane. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Real Finset

theorem budget {n : ℕ} (h : 2 ≤ n) (l : n ≤ 5) : n*cos (π/n) ≤ (n:ℝ)-4/5 := by
  interval_cases n <;> norm_num [cos_pi_div_two,cos_pi_div_three,cos_pi_div_four,cos_pi_div_five]
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

def loss (z : ℂ) := 1 - z.re

theorem range_loss {z : ℂ} (h : ‖z‖ = 1) : 0 ≤ loss z ∧ loss z ≤ 2 := by
  have t := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq h)
  unfold loss
  constructor <;> linarith

theorem imbalance {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 5) (v : Fin n → ℂ)
    (hu : ∀ i, ‖v i‖ = 1) (hp : ∏ i, v i = 1) (i : Fin n) :
    2*loss (v i) - (∑ j, loss (v j)) ≤ 6/5 := by
  let w (j) := (if j = i then (-1 : ℂ) else 1) * v j
  have prod : ∏ j, w j = -1 := by
    unfold w
    rw [prod_mul_distrib,hp,mul_one]
    simp
  have h := (minus_one_budget hn w (by intro j; simp [w,apply_ite,hu]) prod).trans (budget hn hl)
  have e (j) : (w j).re = (v j).re - (if j = i then 2*(v j).re else 0) := by
    unfold w
    split <;> simp; ring
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at h
  simp only [loss,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- The determinant condition for the two-variable quadratic form. -/
theorem disc {r a b : ℝ} (hr : 0 ≤ r) (ha : r < a) (hb : 0 ≤ b)
    (hu : a ≤ 2) (he : a+b = r^2) (hi : a-b ≤ 6/5) :
    r^2 ≤ (4*r-3*a)*(4*r-3*b) := by
  have h : b < r := by nlinarith [mul_nonneg hr (show 0 ≤ 2-r by linarith)]
  suffices 0 ≤ 5*r^2-4*r^3+3*a*b by
    linarith only [this,congrArg (fun x => r*x) he]
  rcases le_total r (5/4) with t|t
  · linarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr t),mul_nonneg (hr.trans ha.le) hb]
  rcases le_total (5/3) r with u|u
  · have e : 0 ≤ 4*r^2-3*r-6 := by nlinarith
    linarith only [mul_nonneg (show 0 ≤ 2-r by linarith) e,
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2-b by linarith),he]
  have k := (sq_le_sq₀ (by linarith : 0 ≤ a-b) (by norm_num)).mpr hi
  let x := 5/3-r
  have hx : 0 ≤ x := sub_nonneg.mpr u
  have xl : x ≤ 5/12 := by unfold x; linarith
  have j : 0 ≤ x*(100/9-10*x-4*x^2)+3*x^4+209/675 := by
    have e : 0 ≤ 100/9-10*x-4*x^2 := by nlinarith
    positivity
  unfold x at j
  linarith only [j,k,congrArg (fun y => y^2) he]

theorem quadratic {r a b : ℝ} (hr : 0 ≤ r) (ha : r < a) (hb : 0 ≤ b) (hu : a ≤ 2)
    (he : a+b = r^2) (hi : a-b ≤ 6/5) {x y z : ℝ} (hz : (x+y)^2 ≤ 3*z) :
    a*x^2 + b*y^2 ≤ r*(x^2+y^2+z) := by
  have h : b < r := by nlinarith [mul_nonneg hr (show 0 ≤ 2-r by linarith)]
  have l := disc hr ha hb hu he hi
  have e : 0 ≤ (4*r-3*a)*x^2 + 2*r*x*y + (4*r-3*b)*y^2 := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 4*r-3*b)
    linarith only [sq_nonneg (r*x+(4*r-3*b)*y),mul_le_mul_of_nonneg_right l (sq_nonneg x)]
  linarith only [e,mul_le_mul_of_nonneg_left hz hr]

theorem compression {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 5) (v : Fin n → ℂ)
    (hu : ∀ i, ‖v i‖ = 1) (hp : ∏ i, v i = 1) (α : Fin n → ℝ) (hz : ∑ i, α i = 0) :
    ∑ i, loss (v i)*α i^2 ≤ √(∑ i, loss (v i)) * ∑ i, α i^2 := by
  let d (i) := loss (v i)
  have hd (i) : 0 ≤ d i := (range_loss (hu i)).1
  let r := √(∑ i, d i)
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 = ∑ i, d i := sq_sqrt (sum_nonneg fun i _ => hd i)
  by_cases h : ∀ i, d i ≤ r
  · rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  push Not at h
  obtain ⟨i,hi⟩ := h
  let s := univ.erase i
  have cs : #s = n-1 := by simp [s]
  obtain ⟨j,hj,hmax⟩ := exists_max_image s (fun k => α k^2)
    (card_pos.mp (by omega))
  let t := s.erase j
  have ct : (#t : ℝ) ≤ 3 := by
    have c : #t ≤ 3 := by rw [show t = s.erase j from rfl,card_erase_of_mem hj,cs]; omega
    exact_mod_cast c
  have spl (f : Fin n → ℝ) : ∑ k, f k = (∑ k ∈ s, f k) + f i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have spl' (f : Fin n → ℝ) : ∑ k, f k = f i+f j+∑ k ∈ t, f k := by
    rw [spl,← sum_erase_add s f hj]; unfold t; ring
  have z : (α i+α j)^2 ≤ 3 * ∑ k ∈ t, α k^2 := by
    have e := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) α
    simp only [one_mul,one_pow,sum_const, nsmul_eq_mul,mul_one] at e
    rw [spl' α] at hz
    rw [show α i+α j = -∑ k ∈ t, α k by linarith,neg_sq]
    exact e.trans (mul_le_mul_of_nonneg_right ct (sum_nonneg fun _ _ => sq_nonneg _))
  have b : 0 ≤ ∑ k ∈ s, d k := sum_nonneg fun k _ => hd k
  have ib := imbalance hn hl v hu hp i
  change 2*d i - ∑ k, d k ≤ _ at ib
  rw [spl d] at he ib
  have q := quadratic hr hi b (range_loss (hu i)).2 (by linarith only [he])
    (by linarith only [ib]) z
  have m : ∑ k ∈ s, d k*α k^2 ≤ (∑ k ∈ s, d k)*α j^2 := by
    rw [sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmax _ hk) (hd k)
  change ∑ k, d k*α k^2 ≤ r * ∑ k, α k^2
  rw [spl,spl' (fun k => α k^2)]
  linarith only [m,q]
end Singular
end Sun
