module
public import Sun.Odd
public import Sun.Embedding

/-! Quadratic adjugates and the two chords of a pair of special unitaries. -/
@[expose] public noncomputable section
namespace Sun
namespace QCD
open Matrix
open scoped Matrix.Norms.Frobenius
abbrev Mat := M (Fin 3)
abbrev Group3 := G (Fin 3)

theorem adj_trace (A : Mat) :
    2 * A.adjugate.trace = A.trace ^ 2 - (A * A).trace := by
  simp [trace_fin_three, adjugate_fin_succ_eq_det_submatrix, det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.succAbove]
  norm_num
  ring

theorem det_shift (A : Mat) (z : ℂ) :
    (z • (1 : Mat) - A).det = z^3 - z^2 * A.trace + z * A.adjugate.trace - A.det := by
  have e := adj_trace A
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [mul_sub, mul_add, mul_left_comm 2 z, e]
  simp [det_fin_three, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem adj_norm (A : Mat) : 3 * ns A.adjugate ≤ ns A ^ 2 := by
  let X := A * star A
  have hx : star X = X := by simp [X]
  have hr : X.trace.im = 0 := by
    have e := congrArg (fun x : Mat => x.trace.im) hx
    simp [star_eq_conjTranspose] at e
    linarith
  have he := congrArg Complex.re (adj_trace X)
  have he' : tr X.adjugate = ns A.adjugate := by
    simp only [X,adjugate_mul_distrib,star_eq_conjTranspose, ← adjugate_conjTranspose]
    rw [re_cyc]
    rfl
  change 3 * ns A.adjugate ≤ (tr X)^2
  have eq : 2 * ns A.adjugate = tr X ^ 2 - ns X := by
    rw [← he',ns,dot,hx]
    simp [tr,Complex.mul_re,sq,hr] at he ⊢
    linarith
  have lower : 0 ≤ ns (X - (tr X / 3) • (1 : Mat)) := ns_nonneg
  rw [sq_sub,real_inner_comm _ X,inner_smul,ns_eq (_ • _), norm_smul, mul_pow, ← ns_eq,
    show ns (1 : Mat) = 3 by simp [ns,dot,tr], Real.norm_eq_abs, sq_abs,
    show dot (1 : Mat) X = tr X by rw [dot,one_mul,hx]] at lower
  linarith

theorem adj_bound (A : Mat) : ‖A.adjugate‖ ≤ 7/12 * ns A := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) ns_nonneg)).mp
  rw [← ns_eq]
  linarith only [adj_norm A,sq_nonneg (ns A)]

theorem adj_polar (X Y : Mat) (r : ℝ) :
    (X + Y + r • (X - Y)).adjugate - (X + Y - r • (X - Y)).adjugate =
      (4*r) • (X.adjugate - Y.adjugate) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply, adjugate_fin_succ_eq_det_submatrix, det_fin_two, submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

theorem adj_lip (X Y : Mat) (L : ℝ) (hl : 0 < L) (hx : ‖X‖ ≤ L) (hy : ‖Y‖ ≤ L) :
    ‖X.adjugate - Y.adjugate‖ ≤ 7/6 * L * ‖X-Y‖ := by
  by_cases e : X = Y
  · simp [e]
  have hd : 0 < ‖X-Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  let r := 2*L / ‖X-Y‖
  have hr : 0 < r := by unfold r; positivity
  have er : r * ‖X-Y‖ = 2*L := div_mul_cancel₀ _ hd.ne'
  have u := (norm_sub_le _ _).trans (add_le_add (adj_bound (X+Y+r • (X-Y)))
    (adj_bound (X+Y-r • (X-Y))))
  rw [adj_polar,norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4*r),
    ns_add,sq_sub,ns_eq (X+Y), ns_eq (r • _), norm_smul, Real.norm_of_nonneg hr.le, er] at u
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*L)).mpr
    ((norm_add_le X Y).trans (by linarith))
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc, mul_right_comm r, mul_assoc]
  linarith only [u,h,congrArg (fun x => L*x) er]

theorem adj_pair (X Y : Mat) :
    (X-Y).adjugate + (X+Y).adjugate = X.adjugate + X.adjugate + (Y.adjugate + Y.adjugate) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.sub_apply,adjugate_fin_succ_eq_det_submatrix,det_fin_two,submatrix_apply,Matrix.add_apply]
  ring

theorem adj_su (x : Group3) (hx : special x) : x.val.adjugate = star x.val := by
  rw [← one_mul x.val.adjugate,← x.property.1,mul_assoc,mul_adjugate,hx,one_smul,mul_one]

theorem det_pair (x y : Group3) (hx : special x) (hy : special y) :
    (x.val + y.val).det = ↑(8-2*cost x y) ∧ (x.val-y.val).det.re = 0 := by
  let U := x.val * star y.val
  unfold special at hx hy
  have hu : U.det = 1 := by
    simp [U,det_mul,star_eq_conjTranspose,det_conjTranspose,hx,hy]
  have ha : U.adjugate = star U := adj_su (x*y⁻¹) hu
  have e (z : ℂ) : (z • y.val - x.val).det =
      z^3 - z^2 * U.trace + z * star U.trace - 1 := by
    have h : (z • (1 : Mat) - U) * y.val = z • y.val - x.val := by
      simp only [U,sub_mul,Matrix.smul_mul,one_mul,mul_assoc,y.property.1,mul_one]
    rw [← h,det_mul,hy,mul_one,det_shift,hu,ha,star_eq_conjTranspose,trace_conjTranspose]
  have a := e (-1)
  have b := e 1
  rw [neg_smul,one_smul,show -y.val - x.val = -(x.val + y.val) by abel,det_neg] at a
  rw [one_smul,← neg_sub, det_neg] at b
  norm_num at a b
  constructor
  · unfold cost dot tr
    push_cast
    apply Complex.ext
    · have h := congrArg Complex.re a
      norm_num [dim,U] at h ⊢
      linarith
    · have h := congrArg Complex.im a
      norm_num [dim,U] at h ⊢
      linarith
  · have h := congrArg Complex.re b
    norm_num at h
    linarith

theorem det_mod (A : Mat) : (A * star A).det.re = ‖A.det‖^2 := by
  simp [star_eq_conjTranspose,det_mul,det_conjTranspose,Complex.mul_conj,Complex.sq_norm]

theorem chord_det (x y : Group3) (hx : special x) (hy : special y) :
    ‖(x.val-y.val).det‖^2 = 64 - 16 * ns (x.val+y.val) +
      4 * ns (x.val+y.val).adjugate - (8-2*cost x y)^2 := by
  let A := x.val+y.val
  have eq : (x.val-y.val) * star (x.val-y.val) = (4:ℂ) • (1 : Mat) - A * star A := by
    simp only [A,star_sub,star_add,sub_mul,mul_sub,add_mul,mul_add,x.property.2,y.property.2]
    rw [show (4:ℂ) = 1+1+1+1 by norm_num,add_smul,add_smul,add_smul,one_smul]
    abel
  have e : (A * star A).adjugate.trace.re = ns A.adjugate := by
    simp only [adjugate_mul_distrib,star_eq_conjTranspose,← adjugate_conjTranspose]
    rw [trace_mul_comm]
    rfl
  rw [← det_mod,eq,det_shift]
  simp only [Complex.sub_re,Complex.add_re,det_mod,show A.det = _ from (det_pair x y hx hy).1,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  norm_num [Complex.mul_re,e]
  rfl

theorem pair_bounds (x y : Group3) (hx : special x) (hy : special y) (hc : 4 ≤ cost x y) :
    ‖x.val+y.val‖ ≤ 2 ∧ 8 ≤ ns (x.val-y.val) ∧ ns (x.val-y.val) ≤ 9 ∧
    50 * (cost x y - 4) ≤ (x.val-y.val).det.im ^ 2 := by
  have ht := odd_trace (ι := Fin 3) (by decide) (by decide) (x*y⁻¹) (by
    change (x.val * star y.val).det = 1
    rw [det_mul,star_eq_conjTranspose,det_conjTranspose,hx,hy,star_one,one_mul])
  change -(dim (Fin 3) * Real.cos (Real.pi / dim (Fin 3))) ≤ dot x.val y.val at ht
  have hu : cost x y ≤ 9/2 := by
    norm_num [dim,Real.cos_pi_div_three] at ht
    unfold cost
    norm_num [dim]
    linarith
  let A := x.val+y.val
  have ha : ns A = 12 - 2*cost x y := by
    rw [ns_add,unit_sq,unit_sq,cost]
    norm_num [dim]
    ring
  refine ⟨?_,by rw [chord]; linarith,by rw [chord]; linarith,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [← ns_eq]
    change ns A ≤ _
    linarith
  have lo : 5/3 ≤ ‖A‖ := by
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
    rw [← ns_eq,ha]
    linarith
  have u := adj_bound A.adjugate
  rw [adjugate_adjugate',Fintype.card_fin,show 3-2=1 by decide,pow_one,norm_smul,
    show A.det = _ from (det_pair x y hx hy).1,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (by linarith : 8-2*cost x y ≤ 0)] at u
  have l := mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ -(8-2*cost x y))
  have b := chord_det x y hx hy
  rw [Complex.sq_norm,Complex.normSq_apply,(det_pair x y hx hy).2] at b
  change _ = 64 - 16 * ns A + 4 * ns A.adjugate - _ at b
  linarith only [b,ha,u,l,hc,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]
end QCD
end Sun
