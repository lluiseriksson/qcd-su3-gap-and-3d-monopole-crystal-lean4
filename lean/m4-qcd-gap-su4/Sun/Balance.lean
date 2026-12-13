module
public import Sun.Odd
public import Sun.Winding

/-! A constrained scalar optimization for three opposite pairs of faces. -/
@[expose] public noncomputable section
namespace Sun
namespace Profile
open Real Set Filter Topology

def score (a b c : ℝ) := (a^2*b^2 + b^2*c^2 + c^2*a^2)/(2*a*b*c) + a*b*c

def triad (a b c : ℝ) : Prop :=
  b*c ≤ a*b+a*c ∧ c*a ≤ b*c+b*a ∧ a*b ≤ c*a+c*b

theorem score_rot (a b c : ℝ) : score a b c = score b c a := by
  unfold score
  ring_nf

theorem triad_rot {a b c : ℝ} (h : triad a b c) : triad b c a :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem score_boundary {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    score a b c = b+c-a+a*b*c + (a*b+a*c-b*c)^2/(2*a*b*c) := by
  unfold score
  field_simp
  ring

theorem boundary_le {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (ub : b ≤ 1) (uc : c ≤ 1) : b+c-a+a*b*c ≤ 2 := by
  linarith only [ub,uc,mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hc ub).trans uc) ha]

theorem interior {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ub : b ≤ 1) (uc : c ≤ 1) (ht : triad a b c) (hs : 2 < score a b c) :
    1/4 < a ∧ b*c < a*b+a*c := by
  obtain ⟨t,u,v⟩ := ht
  rw [score_boundary ha hb hc] at hs
  have pos : b*c < a*b+a*c := by
    by_contra! h
    rw [le_antisymm h t,sub_self] at hs
    norm_num at hs
    linarith [boundary_le ha.le hb.le hc.le ub uc]
  refine ⟨?_,pos⟩
  have d : (a*b+a*c-b*c)^2 / (2*a*b*c) ≤ 2*a := by
    rw [div_le_iff₀ (by positivity)]
    have l : a*b+a*c-b*c ≤ 2*a*b := by linarith
    have r : a*b+a*c-b*c ≤ 2*a*c := by linarith
    linarith only [mul_le_mul l r (sub_nonneg.mpr t) (by positivity)]
  have w : b+c ≤ 1+2*a := by
    rcases le_total b c with bc|cb
    · have h : b ≤ 2*a := le_of_mul_le_mul_right (by
        linarith [mul_le_mul_of_nonneg_left bc ha.le]) hc
      linarith
    · have h : c ≤ 2*a := le_of_mul_le_mul_right (by
        linarith [mul_le_mul_of_nonneg_left cb ha.le]) hb
      linarith
  linarith only [hs,d,w,mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hc.le ub).trans uc) ha.le]

theorem phase_sq (b c y z : ℝ) :
    (b*cos y + c*cos z)^2 ≤ b^2 + c^2 + 2*b*c*cos (y+z) := by
  rw [cos_add]
  linarith only [sq_nonneg (b*sin y-c*sin z),congrArg (fun x => b^2*x) (sin_sq_add_cos_sq y),
    congrArg (fun x => c^2*x) (sin_sq_add_cos_sq z)]

theorem phase_tri {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ub : b ≤ 1) (uc : c ≤ 1)
    (he : cos (x+y+z) = -1) (hs : 2 < a*cos x+b*cos y+c*cos z+a*b*c) :
    0 < a ∧ b*c ≤ a*b+a*c := by
  have ht := boundary_le ha hb hc ub uc
  have l := mul_le_of_le_one_right hb (cos_le_one y)
  have r := mul_le_of_le_one_right hc (cos_le_one z)
  have p := mul_le_of_le_one_right ha (cos_le_one x)
  have pa : 0 < a := by linarith
  refine ⟨pa,?_⟩
  by_contra! h
  have e : cos (y+z) = - cos x := by
    have si : sin (x+y+z) = 0 := by
      have s := sin_sq_add_cos_sq (x+y+z)
      rw [he] at s
      nlinarith
    rw [show y+z = x+y+z-x by ring,cos_sub,he,si]; ring
  have q := phase_sq b c y z
  rw [e] at q
  have t := mul_le_mul_of_nonneg_right h.le (show 0 ≤ 1+cos x by linarith [neg_one_le_cos x])
  have w : 0 ≤ b+c-a*(1+cos x) := by
    have u : a ≤ b := le_of_mul_le_mul_right (by linarith [mul_nonneg ha hb])
      (show 0 < c by by_contra! k; nlinarith)
    have v : a ≤ c := le_of_mul_le_mul_right (by linarith [mul_nonneg ha hc])
      (show 0 < b by by_contra! k; nlinarith)
    linarith
  have m : b+c-a*(1+cos x) < b*cos y + c*cos z := by linarith
  linarith only [(sq_lt_sq₀ w (w.trans m.le)).mpr m, q,t,sq_nonneg (a*(1+cos x))]

theorem phase_score {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : cos (x+y+z) = -1) :
    a*cos x+b*cos y+c*cos z+a*b*c ≤ score a b c := by
  have si : sin (x+y+z) = 0 := by
    have s := sin_sq_add_cos_sq (x+y+z)
    rw [he] at s
    nlinarith
  have e : cos (y+z) = - cos x := by
    rw [show y+z = x+y+z-x by ring,cos_sub,he,si]; ring
  have q := phase_sq b c y z
  rw [e] at q
  unfold score
  rw [add_le_add_iff_right,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg a),
    sq_nonneg (a*(b*cos y+c*cos z)-b*c)]

/-- Holding x+y fixed, the score is a positive linear term in cos x cos y
plus a constant and a reciprocal term. -/
def slice (t c d : ℝ) := (1+2*c^2)*d/(2*c) + c*t + c*(1-t^2)/(2*d)

theorem slice_eq (x y c : ℝ) (hx : 0 < cos x) (hy : 0 < cos y) (hc : 0 < c) :
    score (cos x) (cos y) c = slice (cos (x+y)) c (cos x * cos y) := by
  have h : cos x ^ 2 + cos y ^ 2 = 1 - cos (x+y)^2 + 2*cos (x+y)*(cos x*cos y) := by
    rw [cos_add]
    linarith only [congrArg (fun t => sin x^2*t) (sin_sq_add_cos_sq y),
      congrArg (fun t => t*cos y^2) (sin_sq_add_cos_sq x),sin_sq_add_cos_sq x]
  unfold score slice
  field_simp
  linarith only [congrArg (fun t => c^2*t) h]

theorem slice_exclude {t c d u v : ℝ} (hc : 0 < c) (hu : 0 < u) (l : u < d) (r : d < v)
    (a : slice t c u ≤ slice t c d) (b : slice t c v ≤ slice t c d) : False := by
  have hd := hu.trans l
  have hv := hd.trans r
  have comp (w : ℝ) (hw : 0 < w) (h : slice t c w ≤ slice t c d) :
      (w-d)*((1+2*c^2)*w*d - c^2*(1-t^2)) ≤ 0 := by
    unfold slice at h
    field_simp at h
    linarith only [h]
  have p := nonneg_of_mul_nonpos_right (comp u hu a) (sub_neg.mpr l)
  have q := nonpos_of_mul_nonpos_right (comp v hv b) (sub_pos.mpr r)
  linarith only [p,q,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (l.trans r)
    (by positivity : 0 < 1+2*c^2)) hd]
end Profile
end Sun
