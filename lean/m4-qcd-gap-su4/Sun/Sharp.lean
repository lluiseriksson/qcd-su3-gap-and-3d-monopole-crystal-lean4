module
public import Sun.Embedding
public import Sun.Examples
public import Sun.Six
@[expose] public noncomputable section
namespace Sun
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem Hex.endpoint (h : Hex ι) {d : ℝ} (hd : 0 < d) (hf : h.Sf = 3*d) (hh : h.Sh = 8*d) :
    0 < h.faces ∧ 0 < h.pairs ∧ 4*(√(dim ι)/√d)*h.pairs ≤ h.defect ∧
    h.equators - 2*h.faces = (√(dim ι)/√d)*(2/(3*√3))*h.faces*√h.faces ∧
    h.equators = 8/3*h.faces := by
  have hn : 0 < dim ι := by unfold dim; positivity
  have hr : 0 < √(dim ι) := by positivity
  have hd' : 0 < √d := by positivity
  have hc : 4*d ≤ h.R := by linarith only [hf,hh,h.p1,h.Q_nonneg]
  have hp : 0 < h.pairs := by
    have hu := h.unitary_bounds.1
    have hl : 0 < h.defect := div_pos (by linarith) hn
    exact pos_of_mul_pos_right (hl.trans_le hu) (by positivity)
  refine ⟨by rw [Hex.faces,hf]; positivity,hp,?_,?_,?_⟩
  · have hm := h.product_amgm
    rw [hf,show 3*d/3 = d by ring,pow_succ,Real.sq_sqrt hd.le] at hm
    unfold Hex.pairs Hex.defect
    rw [Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
      Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
      Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..))]
    field_simp
    rw [Real.sq_sqrt hn.le]
    unfold Hex.N0 Hex.N1 Hex.N2 at hm
    linarith only [mul_le_mul_of_nonneg_right hm hn.le,
      mul_le_mul_of_nonneg_right hc (mul_pos hd' hn).le]
  · rw [Hex.faces,Hex.equators,hf,hh,Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num)]
    field_simp
    norm_num
  · rw [Hex.faces,Hex.equators,hf,hh]; ring

theorem unitary_sharp :
    ∃ h : Hex ι, 0 < h.faces ∧ 0 < h.pairs ∧ h.defect = 4*√(dim ι)*h.pairs ∧
    h.equators - 2*h.faces = √(dim ι)*(2/(3*√3))*h.faces*√h.faces ∧
    h.equators = 8/3*h.faces := by
  obtain ⟨x,hf,hh⟩ := rank_one (ι := ι)
  have he := x.endpoint zero_lt_one (by simpa using hf) (by simpa using hh)
  simp only [Real.sqrt_one,div_one] at he
  exact ⟨x,he.1,he.2.1,le_antisymm x.unitary_bounds.1 he.2.2.1,he.2.2.2⟩

theorem special_lower (hn : 2 ≤ Fintype.card ι) :
    ∃ h : Hex ι, h.SU ∧ 0 < h.faces ∧ 0 < h.pairs ∧ 4*√(dim ι/2)*h.pairs ≤ h.defect ∧
    h.equators - 2*h.faces = √(dim ι/2)*(2/(3*√3))*h.faces*√h.faces ∧
    h.equators = 8/3*h.faces := by
  obtain ⟨x,hs,hf,hh⟩ := stacked 1
  obtain ⟨y,hy,fy,ey⟩ := pad (x := x) (κ := ι) (by simpa using hn)
  have he := y.endpoint (d := 2) (by norm_num) (by rw [fy,hf]; norm_num)
    (by rw [ey,hh]; norm_num)
  rw [← Real.sqrt_div (by unfold dim; positivity)] at he
  exact ⟨y,hy hs,he⟩

theorem special_sharp (hn : Fintype.card ι = 2 ∨ Fintype.card ι = 3) :
    ∃ h : Hex ι, h.SU ∧ 0 < h.faces ∧ 0 < h.pairs ∧ h.defect = 4*√(dim ι/2)*h.pairs ∧
    h.equators - 2*h.faces = √(dim ι/2)*(2/(3*√3))*h.faces*√h.faces ∧
    h.equators = 8/3*h.faces := by
  obtain ⟨x,hs,hf,hp,hc,he⟩ := special_lower (ι := ι) (by omega)
  exact ⟨x,hs,hf,hp,le_antisymm (x.low_rank hn hs).1 hc,he⟩

theorem even_sharp (hn : Even (Fintype.card ι)) :
    ∃ h : Hex ι, h.SU ∧ h.equators - 2*h.faces = 2 := by
  obtain ⟨x,hs,he⟩ := monopole (ι := ι)
  refine ⟨x,hs,he.trans ?_⟩
  have hd : 0 < dim ι := by unfold dim; positivity
  rw [div_eq_iff hd.ne']
  have e : (2:ℝ) * ↑(Fintype.card ι / 2) = dim ι := by
    unfold dim
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  linarith
end Sun
