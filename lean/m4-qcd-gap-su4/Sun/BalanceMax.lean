module
public import Sun.Balance

@[expose] public noncomputable section
namespace Sun
namespace Profile
open Real Set Filter Topology

abbrev Triple := ℝ × ℝ × ℝ
def feasible (x y z : ℝ) :=
  x ∈ Icc (-(π/2)) (π/2) ∧ y ∈ Icc (-(π/2)) (π/2) ∧ z ∈ Icc (-(π/2)) (π/2) ∧
  1/4 ≤ cos x ∧ 1/4 ≤ cos y ∧ 1/4 ≤ cos z ∧ triad (cos x) (cos y) (cos z)

theorem feasible_rot {x y z : ℝ} (h : feasible x y z) : feasible y z x := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨b,c,a,e,f,d,triad_rot g⟩

theorem compact (s : ℝ) :
    IsCompact {p : Triple | feasible p.1 p.2.1 p.2.2 ∧ p.1+p.2.1+p.2.2 = s} := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_ ?_
    (s := (Icc (-(π/2)) (π/2)) ×ˢ ((Icc (-(π/2)) (π/2)) ×ˢ (Icc (-(π/2)) (π/2))))
  · simp only [feasible,mem_Icc,triad,ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq | fun_prop
  · rintro p ⟨⟨a,b,c,_⟩,_⟩
    exact ⟨a,b,c⟩

theorem near {x y z : ℝ} (h : feasible x y z) (hs : 2 < score (cos x) (cos y) (cos z))
    (X Y : ℝ → ℝ) (hx : Continuous X) (hy : Continuous Y) (ex : X 0 = x) (ey : Y 0 = y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), feasible (X t) (Y t) z := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have A : 0 < cos x := by linarith
  have B : 0 < cos y := by linarith
  have C : 0 < cos z := by linarith
  obtain ⟨dx,u⟩ := interior A B C (cos_le_one _) (cos_le_one _) g hs
  rw [score_rot] at hs
  obtain ⟨dy,v⟩ := interior B C A (cos_le_one _) (cos_le_one _) (triad_rot g) hs
  rw [score_rot] at hs
  obtain ⟨_,w⟩ := interior C A B (cos_le_one _) (cos_le_one _) (triad_rot (triad_rot g)) hs
  have inner (r : ℝ) (hr : r ∈ Icc (-(π/2)) (π/2)) (p : 0 < cos r) :
      -(π/2) < r ∧ r < π/2 := by
    refine ⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩ <;> intro H <;> subst r <;> simp at p
  have i := inner x a A
  have j := inner y b B
  have ev (l r : ℝ → ℝ) (hl : Continuous l) (hr : Continuous r) (h0 : l 0 < r 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), l t ≤ r t :=
    (hl.continuousAt.eventually_lt hr.continuousAt h0).mono fun _ ht => ht.le
  simp only [feasible,mem_Icc,triad,eventually_and]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨Eventually.of_forall fun _ => c.1,Eventually.of_forall fun _ => c.2⟩,
    ?_,?_,Eventually.of_forall fun _ => f,?_,?_,?_⟩ <;>
    apply ev <;> first | fun_prop | simp only [ex,ey]; tauto

theorem prod_cos (x y : ℝ) : 2*cos x*cos y = cos (x+y)+cos (x-y) := by
  rw [cos_add,cos_sub]; ring

theorem peak_eq {x y z : ℝ} (h : feasible x y z) (hs : 2 < score (cos x) (cos y) (cos z))
    (hm : ∀ a b c, feasible a b c → a+b+c = x+y+z →
      score (cos a) (cos b) (cos c) ≤ score (cos x) (cos y) (cos z)) : x = y := by
  by_contra hn
  let X (t : ℝ) := x+t*(x-y)
  let Y (t : ℝ) := y-t*(x-y)
  have ex : Continuous X := by unfold X; fun_prop
  have ey : Continuous Y := by unfold Y; fun_prop
  have q := near h hs X Y ex ey (by simp [X]) (by simp [Y])
  have q' : ∀ᶠ t in 𝓝 (0:ℝ), feasible (X (-t)) (Y (-t)) z :=
    near h hs _ _ (by fun_prop) (by fun_prop) (by simp [X]) (by simp [Y])
  obtain ⟨t,ht,l,r,hb⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)
    ((q.and (q'.and (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)))).filter_mono
      nhdsWithin_le_nhds)).exists
  have pos {a b c} (hf : feasible a b c) : 0 < cos a ∧ 0 < cos b ∧ 0 < cos c := by
    obtain ⟨_,_,_,ha,hb,hc,_⟩ := hf
    exact ⟨by linarith,by linarith,by linarith⟩
  have comp (u : ℝ) (hf : feasible (X u) (Y u) z) :
      slice (cos (x+y)) (cos z) (cos (X u)*cos (Y u)) ≤
      slice (cos (x+y)) (cos z) (cos x*cos y) := by
    have e : X u + Y u = x+y := by unfold X Y; ring
    have a := hm _ _ _ hf (by rw [e])
    obtain ⟨a₁,a₂,a₃⟩ := pos hf
    obtain ⟨b₁,b₂,_⟩ := pos h
    rwa [slice_eq _ _ _ a₁ a₂ a₃,slice_eq _ _ _ b₁ b₂ a₃,e] at a
  have bd {a b c} (hf : feasible a b c) : |a-b| ≤ π :=
    abs_le.mpr ⟨by linarith [hf.1.1,hf.2.1.2],by linarith [hf.1.2,hf.2.1.1]⟩
  have mag (u : ℝ) (hu : 0 < 1+2*u) : |X u-Y u| = (1+2*u)*|x-y| := by
    rw [show X u-Y u = (1+2*u)*(x-y) by unfold X Y; ring,abs_mul,abs_of_pos hu]
  have k := mul_pos ht (abs_pos.mpr (sub_ne_zero.mpr hn))
  have al : |x-y| < |X t-Y t| := by rw [mag _ (by linarith)]; linarith
  have ar : |X (-t)-Y (-t)| < |x-y| := by rw [mag _ (by linarith)]; linarith
  have left := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (bd l) al
  have right := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (bd h) ar
  simp only [cos_abs] at left right
  have e (u : ℝ) := prod_cos (X u) (Y u)
  have E (u : ℝ) : X u + Y u = x+y := by unfold X Y; ring
  simp only [E] at e
  exact slice_exclude (pos h).2.2 (mul_pos (pos l).1 (pos l).2.1)
    (by linarith only [e t,prod_cos x y,left]) (by linarith only [e (-t),prod_cos x y,right])
    (comp t l) (comp (-t) r)

theorem attain {x y z : ℝ} (h : feasible x y z) :
    ∃ a b c, feasible a b c ∧ a+b+c = x+y+z ∧ ∀ u v w, feasible u v w → u+v+w = x+y+z →
      score (cos u) (cos v) (cos w) ≤ score (cos a) (cos b) (cos c) := by
  let f (p : Triple) := score (cos p.1) (cos p.2.1) (cos p.2.2)
  have hc : ContinuousOn f {p : Triple | feasible p.1 p.2.1 p.2.2 ∧
      p.1+p.2.1+p.2.2 = x+y+z} := by
    intro p hp
    obtain ⟨⟨_,_,_,a,b,c,_⟩,_⟩ := hp
    have d : 0 < cos p.1 := by linarith
    have e : 0 < cos p.2.1 := by linarith
    have g : 0 < cos p.2.2 := by linarith
    unfold f score
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨⟨a,b,c⟩,⟨ha,he⟩,hm⟩ := (compact (x+y+z)).exists_isMaxOn ⟨(x,y,z),h,rfl⟩ hc
  change feasible a b c at ha
  change a+b+c = x+y+z at he
  have E (u v w : ℝ) (hu : feasible u v w) (huw : u+v+w = x+y+z) :
      score (cos u) (cos v) (cos w) ≤ score (cos a) (cos b) (cos c) :=
    @hm (u,v,w) ⟨hu,huw⟩
  exact ⟨a,b,c,ha,he,E⟩

theorem on_diag {x : ℝ} (hx : 0 < x) : score x x x = 3/2*x + x^3 := by
  unfold score
  field_simp
  ring

theorem equalize {x y z : ℝ} (h : feasible x y z) (hs : 2 < score (cos x) (cos y) (cos z)) :
    ∃ r : ℝ, |r| ≤ π/2 ∧ 3*r = x+y+z ∧ score (cos x) (cos y) (cos z) ≤
      3/2*cos r + cos r^3 := by
  obtain ⟨a,b,c,ha,he,E⟩ := attain h
  have l := E x y z h rfl
  have m := hs.trans_le l
  have ab := peak_eq ha m (fun u v w hu e => E _ _ _ hu (e.trans he))
  have bc : b = c := by
    rw [score_rot] at m
    apply peak_eq (feasible_rot ha) m
    intro u v w hu e
    rw [← score_rot (cos a) (cos b) (cos c)]
    exact E _ _ _ hu (by linarith only [he,e])
  subst b c
  have p : 0 < cos a := by linarith only [ha.2.2.2.1]
  refine ⟨a,abs_le.mpr ha.1,by linarith only [he],l.trans_eq (on_diag p)⟩

theorem balanced {x y z u v w : ℝ}
    (a : x ∈ Icc (-(π/2)) (π/2)) (b : y ∈ Icc (-(π/2)) (π/2))
    (c : z ∈ Icc (-(π/2)) (π/2)) (he : cos (u+v+w) = -1)
    (hs : 2 < cos x*cos u + cos y*cos v + cos z*cos w + cos x*cos y*cos z) :
    ∃ r : ℝ, |r| ≤ π/2 ∧ 3*r = x+y+z ∧
      cos x*cos u + cos y*cos v + cos z*cos w + cos x*cos y*cos z ≤
      3/2*cos r + cos r^3 := by
  have A := cos_nonneg_of_neg_pi_div_two_le_of_le a.1 a.2
  have B := cos_nonneg_of_neg_pi_div_two_le_of_le b.1 b.2
  have C := cos_nonneg_of_neg_pi_div_two_le_of_le c.1 c.2
  obtain ⟨ha,p⟩ := phase_tri A B C (cos_le_one _) (cos_le_one _) he hs
  obtain ⟨hb,q⟩ := phase_tri (x := v) (y := w) (z := u) B C A (cos_le_one _) (cos_le_one _)
    (by rw [show v+w+u = u+v+w by ring,he]) (by linarith)
  obtain ⟨hc,t⟩ := phase_tri (x := w) (y := u) (z := v) C A B (cos_le_one _) (cos_le_one _)
    (by rw [show w+u+v = u+v+w by ring,he]) (by linarith)
  have g : triad (cos x) (cos y) (cos z) := ⟨p,q,t⟩
  have e := phase_score ha hb hc he
  have h := hs.trans_le e
  have d := (interior ha hb hc (cos_le_one _) (cos_le_one _) g h).1.le
  have h' := h
  rw [score_rot] at h'
  have f := (interior hb hc ha (cos_le_one _) (cos_le_one _) (triad_rot g) h').1.le
  rw [score_rot] at h'
  have j := (interior hc ha hb (cos_le_one _) (cos_le_one _) (triad_rot (triad_rot g)) h').1.le
  obtain ⟨r,l,m,n⟩ := equalize ⟨a,b,c,d,f,j,g⟩ h
  exact ⟨r,l,m,e.trans n⟩
end Profile
end Sun
