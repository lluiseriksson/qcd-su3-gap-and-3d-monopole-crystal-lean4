module
public import Sun.BalanceMax

@[expose] public noncomputable section
namespace Sun
namespace Profile
open Real Set

def poly (s : ℝ) := 2*s^3+3*s-4
def branch (θ : ℝ) := 2 * poly (cos ((π-θ)/3))
def value (θ : ℝ) := max 0 (branch θ)

theorem poly_mono : StrictMono poly := by
  intro a b h
  unfold poly
  linarith only [h,mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ a^2+a*b+b^2 by
    nlinarith [sq_nonneg (a+b)])]

theorem branch_mono : StrictMonoOn branch (Icc 0 π) := by
  intro a ha b hb h
  apply mul_lt_mul_of_pos_left (poly_mono (cos_lt_cos_of_nonneg_of_le_pi
    (by linarith [hb.2]) (by linarith [ha.1,pi_pos]) (by linarith))) (by norm_num)

theorem trig (θ : ℝ) : branch θ =
    3*(1-cos ((2*π+θ)/3)) + (1-cos θ) - 6*(1-cos ((2*π-θ)/3)) - 6*(1-cos (θ/3)) := by
  let t := (π-θ)/3
  have a : cos ((2*π+θ)/3) = -cos t := by
    rw [show (2*π+θ)/3 = π-t by unfold t; ring,cos_pi_sub]
  have b : cos ((2*π-θ)/3)+cos (θ/3) = cos t := by
    rw [cos_add_cos,show ((2*π-θ)/3+θ/3)/2 = π/3 by ring,cos_pi_div_three,
      show ((2*π-θ)/3-θ/3)/2 = t by unfold t; ring]
    ring
  have c : cos θ = -(4*cos t^3-3*cos t) := by
    rw [← cos_three_mul,show 3*t = π-θ by unfold t; ring,cos_pi_sub,neg_neg]
  change 2*poly (cos t) = _
  unfold poly
  linarith only [a,b,c]

theorem critical :
    ∃! θ : ℝ, θ ∈ Ioo (π/2) (2*π/3) ∧ poly (cos ((π-θ)/3)) = 0 ∧
      ∀ t ∈ Icc 0 π, (value t = 0 ↔ t ≤ θ) ∧ (0 < value t ↔ θ < t) := by
  have lo : branch (π/2) < 0 := by
    unfold branch poly
    rw [show (π-π/2)/3 = π/6 by ring,cos_pi_div_six]
    have h : √3 < 7/4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h,congrArg (fun x => x*√3) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have hi : 0 < branch (2*π/3) := by
    let x := (π-2*π/3)/3
    have e : 4*cos x^3 - 3*cos x = 1/2 := by
      rw [← cos_three_mul,show 3*x = π/3 by unfold x; ring,cos_pi_div_three]
    have l : 5/6 < cos x := by
      have u : x ≤ 1/2 := by unfold x; linarith [pi_lt_d2]
      have v : 0 ≤ x := by unfold x; linarith [pi_pos]
      nlinarith [one_sub_sq_div_two_le_cos (x := x)]
    change 0 < 2*poly (cos x)
    unfold poly
    linarith only [e,l]
  have cf : Continuous branch := by unfold branch poly; fun_prop
  have h := intermediate_value_Icc (by linarith [pi_pos] : π/2 ≤ 2*π/3) cf.continuousOn
  obtain ⟨θ,hθ,e⟩ := h (show (0:ℝ) ∈ _ from ⟨lo.le,hi.le⟩)
  have m : θ ∈ Icc 0 π := ⟨by linarith [hθ.1,pi_pos],by linarith [hθ.2,pi_pos]⟩
  have p : θ ∈ Ioo (π/2) (2*π/3) :=
    ⟨hθ.1.lt_of_ne (by intro a; rw [a,e] at lo; exact lt_irrefl _ lo),
     hθ.2.lt_of_ne (by intro a; rw [← a,e] at hi; exact lt_irrefl _ hi)⟩
  refine ⟨θ,⟨p,by unfold branch at e; linarith,?_⟩,?_⟩
  · intro t ht
    have a := branch_mono.le_iff_le ht m
    have b := branch_mono.lt_iff_lt m ht
    rw [e] at a b
    unfold value
    rw [max_eq_left_iff,lt_max_iff]; simp [a,b]
  · rintro t ⟨ht,he,_⟩
    apply branch_mono.injOn (show t ∈ Icc 0 π from
      ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩) m
    rw [e,branch,he,mul_zero]

theorem wrap (x y : ℝ) :
    ∃ a b : ℝ, ∃ n : ℤ, a ∈ Icc (-(π/2)) (π/2) ∧
      a+b = x ∧ a-b = y-n*(2*π) := by
  obtain ⟨n,⟨l,u⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos ((x+y)/2) (-(π/2))
  rw [zsmul_eq_mul] at l u
  exact ⟨(x+y)/2-n*π,(x-y)/2+n*π,n,⟨l,by linarith⟩,by ring,by ring⟩

theorem sum_cos (x y z : ℝ) :
    cos (x+y+z)+cos (x+y+z-2*x)+cos (x+y+z-2*y)+cos (x+y+z-2*z) =
      4*cos x*cos y*cos z := by
  rw [show x+y+z-2*x = -(x-y-z) by ring,cos_neg,
    show x+y+z-2*y = x-y+z by ring,show x+y+z-2*z = x+y-z by ring]
  simp only [cos_add,cos_sub,sin_add,sin_sub]
  ring

theorem even_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ua : a ≤ 1) (ub : b ≤ 1) (uc : c ≤ 1) (x y z : ℝ) :
    a*cos x+b*cos y+c*cos z-a*b*c ≤ 2 := by
  linarith only [mul_le_of_le_one_right ha (cos_le_one x),mul_le_of_le_one_right hb (cos_le_one y),
    mul_le_of_le_one_right hc (cos_le_one z),mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub),
    mul_nonneg (show 0 ≤ 1-a*b by nlinarith) (sub_nonneg.mpr uc)]

theorem odd_bound {x y z u v w θ : ℝ} (ht : θ ∈ Icc 0 π)
    (a : x ∈ Icc (-(π/2)) (π/2)) (b : y ∈ Icc (-(π/2)) (π/2))
    (c : z ∈ Icc (-(π/2)) (π/2)) (he : cos (u+v+w) = -1)
    (hθ : cos θ = -cos (x+y+z)) :
    4*(cos x*cos u + cos y*cos v + cos z*cos w + cos x*cos y*cos z - 2) ≤ value θ := by
  rcases le_or_gt (cos x*cos u + cos y*cos v + cos z*cos w + cos x*cos y*cos z) 2 with l|l
  · exact le_max_of_le_left (by linarith)
  obtain ⟨r,hr,er,m⟩ := balanced a b c he l
  have e : π-θ ≤ 3*|r| := by
    by_contra! h
    have k := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [ht.1]) h
    rw [cos_pi_sub,hθ,← er,show 3*|r| = |3*r| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)],
      cos_abs] at k
    linarith
  have t := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.2] : 0 ≤ (π-θ)/3)
    (by linarith [pi_pos] : |r| ≤ π) (by linarith)
  rw [cos_abs] at t
  apply le_max_of_le_right
  unfold branch
  have f := poly_mono.monotone t
  unfold poly at *
  linarith only [m,f]

theorem faces_bound {θ s A B C D E F : ℝ} (ht : θ ∈ Icc 0 π)
    (hθ : cos θ = cos s) (h₁ : s = A+B+C) (h₂ : s = D+E+F) :
    2*(cos A+cos B+cos C+cos D+cos E+cos F) - 8 -
      (cos s + cos (s-A-D)+cos (s-B-E)+cos (s-C-F)) ≤ value θ := by
  obtain ⟨x,u,i,a,ax,au⟩ := wrap A D
  obtain ⟨y,v,j,b,by',bv⟩ := wrap B E
  obtain ⟨z,w,k,c,cz,cw⟩ := wrap C F
  have vs : u+v+w = (↑(i+j+k : ℤ) : ℝ)*π := by
    push_cast
    linarith
  have si : sin (u+v+w) = 0 := by rw [vs,sin_int_mul_pi]
  have cases : cos (u+v+w) = 1 ∨ cos (u+v+w) = -1 := by
    have e := sin_sq_add_cos_sq (u+v+w)
    rw [si] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : cos (u+v+w)^2 = (1:ℝ)^2)
  have ss : s = x+y+z+(u+v+w) := by linarith
  have cs : cos s = cos (x+y+z)*cos (u+v+w) := by rw [ss,cos_add,si,mul_zero,sub_zero]
  have pair (p q d e : ℝ) (n : ℤ) (hp : p+q=d) (hq : p-q=e-n*(2*π)) :
      cos d+cos e = 2*cos p*cos q ∧
      cos (s-d-e) = cos (x+y+z-2*p)*cos (u+v+w) := by
    constructor
    · rw [prod_cos,hp,hq,cos_sub_int_mul_two_pi]
    · rw [show s-d-e = ((x+y+z-2*p)+(u+v+w))-n*(2*π) by linarith only [ss,hp,hq],
        cos_sub_int_mul_two_pi,cos_add,si,mul_zero,sub_zero]
  obtain ⟨p,q⟩ := pair _ _ _ _ _ ax au
  obtain ⟨r,t⟩ := pair _ _ _ _ _ by' bv
  obtain ⟨m,n⟩ := pair _ _ _ _ _ cz cw
  rw [cs,q,t,n]
  rw [cs] at hθ
  rcases cases with h|h <;> rw [h] at hθ ⊢
  · have e := even_bound (cos_nonneg_of_neg_pi_div_two_le_of_le a.1 a.2)
      (cos_nonneg_of_neg_pi_div_two_le_of_le b.1 b.2)
      (cos_nonneg_of_neg_pi_div_two_le_of_le c.1 c.2)
      (cos_le_one _) (cos_le_one _) (cos_le_one _) u v w
    linarith only [p,r,m,e,sum_cos x y z,show 0 ≤ value θ from le_max_left ..]
  · have e := odd_bound ht a b c h (by linarith only [hθ])
    linarith only [p,r,m,e,sum_cos x y z]
end Profile
end Sun
