module
public import Sun.Cube
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! The determinant obstruction for odd rank. -/
@[expose] public noncomputable section
namespace Sun
open Real Finset

theorem cos_budget {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = π) :
    ∑ i, cos (x i) ≤ n*cos (π/n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have jensen (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ π/2) (he : ∑ i, y i = π) :
      ∑ i, cos (y i) ≤ n*cos (π/n) := by
    have e := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t := univ)
      (w := fun _ => (n:ℝ)⁻¹) (p := y) (by intros; positivity)
      (by simp [hp.ne']) (by
        intro i _
        exact ⟨by linarith [(hy i).1,pi_pos],(hy i).2⟩)
    simp only [smul_eq_mul,← mul_sum,he] at e
    rw [← div_eq_inv_mul,← div_eq_inv_mul] at e
    simpa [mul_comm] using (div_le_iff₀ hp).mp e
  by_cases h : ∀ i, x i ≤ π/2
  · exact jensen x (fun i => ⟨hx i,h i⟩) hs
  push Not at h
  obtain ⟨i,hi⟩ := h
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have bound (k) (hk : k ≠ i) : x k + x i ≤ π := by
    rw [← hs,← sum_pair (f := x) hk]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hx a
  let v := (x j+x i)/2
  have hv : 0 ≤ v ∧ v ≤ π/2 := ⟨by unfold v; linarith [hx i,hx j],by unfold v; linarith [bound j hj]⟩
  let y (k) := if k ∈ ({j,i} : Finset (Fin n)) then v else x k
  have hy (k) : 0 ≤ y k ∧ y k ≤ π/2 := by
    unfold y
    split
    · exact hv
    · rename_i h
      have hk : k ≠ i := by intro e; simp [e] at h
      exact ⟨hx k,by linarith [bound k hk]⟩
  have split_sum (f : ℝ → ℝ) : ∑ k, f (y k) =
      (∑ k, f (x k)) - (f (x j)+f (x i)) + (f v+f v) := by
    have hs' (z : Fin n → ℝ) := sum_sdiff (f := fun k => f (z k))
      (subset_univ ({j,i} : Finset (Fin n)))
    rw [← hs' y,← hs' x,sum_pair hj,sum_pair hj]
    have eq : ∑ k ∈ univ \ ({j,i} : Finset (Fin n)), f (y k) =
        ∑ k ∈ univ \ ({j,i} : Finset (Fin n)), f (x k) := by
      exact sum_congr rfl fun k hk => by rw [show y k = x k from ite_eq_right (mem_sdiff.mp hk).2]
    rw [eq,show y j = v by simp [y],show y i = v by simp [y]]
    ring
  have he : ∑ k, y k = π := by
    have t := split_sum id
    simp only [id,v] at t
    linarith
  apply le_trans _ (jensen y hy he)
  rw [split_sum cos,cos_add_cos]
  have hc : 0 ≤ cos v := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hv.1,pi_pos]) hv.2
  unfold v at *
  linarith only [mul_le_of_le_one_right hc (cos_le_one ((x j-x i)/2))]

theorem minus_one_budget {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hu : ∀ i, ‖z i‖ = 1) (hp : ∏ i, z i = -1) :
    ∑ i, (z i).re ≤ n*cos (π/n) := by
  have ha (i) : Complex.exp (↑(z i).arg * Complex.I) = z i := by
    simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (z i)
  have he : cos |∑ i, (z i).arg| = -1 := by
    rw [cos_abs,← Complex.exp_ofReal_mul_I_re,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
    simp only [ha,hp,Complex.neg_re,Complex.one_re]
  have hl : π ≤ |∑ i, (z i).arg| := by
    by_contra! h
    linarith [cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h,cos_pi]
  let S := ∑ i, |(z i).arg|
  have hs : π ≤ S := hl.trans (abs_sum_le_sum_abs _ _)
  have sp := pi_pos.trans_le hs
  let x (i) := π/S * |(z i).arg|
  have hx (i) : 0 ≤ x i := by unfold x; positivity
  apply le_trans _ (cos_budget hn x hx (by
    unfold x
    rw [← mul_sum,show (∑ i, |(z i).arg|) = S from rfl,div_mul_cancel₀ _ sp.ne']))
  apply sum_le_sum
  intro i _
  have hr := Complex.norm_mul_cos_arg (z i)
  rw [hu,one_mul] at hr
  rw [← hr,← cos_abs]
  exact cos_le_cos_of_nonneg_of_le_pi (hx i) (Complex.abs_arg_le_pi _)
    (mul_le_of_le_one_left (abs_nonneg _) ((div_le_iff₀ sp).mpr (by simpa using hs)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem odd_trace (hn : 2 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι))
    (x : G ι) (hs : special x) : -(dim ι*cos (π/dim ι)) ≤ tr x.val := by
  obtain ⟨v,hu,hp,ht,_⟩ := spectral_data x
  have h := minus_one_budget hn (fun i => -v i) (by simp [hu]) (by
    rw [prod_neg,card_univ,Fintype.card_fin,ho.neg_one_pow,hp,hs,mul_one])
  simp only [Complex.neg_re,sum_neg_distrib] at h
  rw [ht,dim]
  linarith

theorem odd_gap (hn : 2 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι)) (h : Hex ι)
    (hs : h.SU) : h.equators - 2*h.faces ≤ 1 + cos (π/dim ι) := by
  have hi {x : G ι} (hx : special x) : special x⁻¹ := by
    change (star x.val).det = 1
    rw [Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,hx,star_one]
  have bound {x y : G ι} (hx : special x) (hy : special y) :
      cost x y ≤ dim ι + dim ι*cos (π/dim ι) := by
    rw [cost_action,action]
    linarith only [odd_trace hn ho (x*y⁻¹) (Cube.special_mul hx (hi hy))]
  obtain ⟨a,b,c,d,e,f⟩ := hs
  have w : special (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹) :=
    Cube.special_mul (Cube.special_mul (Cube.special_mul (Cube.special_mul
      (Cube.special_mul a (hi b)) c) (hi d)) e) (hi f)
  have hw := odd_trace hn ho _ w
  change _ ≤ tr h.W at hw
  have hl := h.linear
  unfold Hex.equators Hex.faces
  have hd : 0 < dim ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  field_simp
  unfold Hex.Sh at hl ⊢
  linarith only [hl,bound a d,bound b e,bound c f,hw]

theorem trivial_SU (h : Hex (Fin 1)) (hs : h.SU) :
    h.Sf = 0 ∧ h.Sh = 0 ∧ h.R = 0 := by
  have e (x : G (Fin 1)) (hx : special x) : x.val = 1 := by
    rw [special,Matrix.det_fin_one] at hx
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0,hx,Matrix.one_apply_eq]
  obtain ⟨a,b,c,d,f,g⟩ := hs
  simp [Hex.Sf,Hex.Sh,Hex.R,Hex.z,Hex.W,ns,dot,cost,tr,e _ a,e _ b,e _ c,e _ d,e _ f,e _ g,dim]
end Sun
