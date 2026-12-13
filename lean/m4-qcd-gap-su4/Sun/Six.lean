module
public import Sun.Winding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
@[expose] public noncomputable section
namespace Sun
open Real Matrix
namespace Six
abbrev I6 := Fin 1 ⊕ Fin 5
def q (t : ℝ) : G I6 := join (ph 1 (5*t)) (ph 5 (-t))
def L (t : ℝ) := 1-cos (5*t) + 5*(1-cos t)
def shape (t u : ℝ) : Hex I6 := ⟨q (-t),q 0,q t,q u,q u,q u⟩

theorem su (t : ℝ) : special (q t) := by
  change (block (ph 1 (5*t)).val (ph 5 (-t)).val).det = 1
  rw [block,det_fromBlocks_zero₂₁,ph_det,ph_det,cis_add]
  convert cis_zero using 2
  norm_num

theorem qcost (s t : ℝ) : cost (q s) (q t) = L (s-t) := by
  rw [q,q,join_cost,ph_cost,ph_cost,L, mul_sub 5 s t,show -s - -t = -(s-t) by ring,cos_neg]
  norm_num

theorem qtri (x y z : ℝ) : tri (q x) (q y) (q z) = (q (x-y+z)).val := by
  have aux (n : ℕ) (a b c : ℝ) : tri (ph n a) (ph n b) (ph n c) = (ph n (a-b+c)).val := by
    simp only [tri,ph,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      Pi.star_apply,cis_star,cis_add,sub_eq_add_neg]
  simp only [q,tri,join,block_star,block_mul]
  rw [show ∀ (n : ℕ) (a b c : ℝ), (ph n a).val * star (ph n b).val * (ph n c).val =
    (ph n (a-b+c)).val from aux]
  rw [show ∀ (n : ℕ) (a b c : ℝ), (ph n a).val * star (ph n b).val * (ph n c).val =
    (ph n (a-b+c)).val from aux]
  rw [mul_add,mul_sub,neg_add,neg_sub,sub_eq_add_neg y]
  ring_nf

theorem formula (t u : ℝ) :
    (shape t u).R = 2*(2*L u + L (2*t) - 2*L t - (L (u+t)+L (u-t))) ∧
    (shape t u).P^2 = 16*L t^2*(L (u+t)+L (u-t)) := by
  have even (v) : L (-v) = L v := by simp [L]
  have z : ns (shape t u).z = 2*(2*L t - L (2*t) + L (u+t) - L u + L (u-t)) := by
    have e : (shape t u).z = (q (-t)).val - (q 0).val + (q t).val - (q u).val := by
      unfold Hex.z shape; dsimp; abel
    have d (a b) : dot (q a).val (q b).val = dim I6 - L (a-b) := by
      rw [← qcost,cost]; ring
    rw [e]
    simp only [ns,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,d,sub_self,
      sub_zero,zero_sub,show -t-t = -(2*t) by ring,show t- -t = 2*t by ring,
      show -t-u = -(u+t) by ring, show u- -t = u+t by ring,show t-u = -(u-t) by ring,
      even,show L 0 = 0 by simp [L]]
    ring
  constructor
  · rw [Hex.R,Hex.W_split,z]
    simp only [shape,qtri,sub_zero,neg_add_cancel,sub_self,zero_add]
    have d := qcost 0 u
    rw [zero_sub,even,cost] at d
    linarith only [d]
  · rw [Hex.P,mul_pow,mul_pow,mul_pow,Hex.N0_sq,Hex.N1_sq,Hex.N2_sq]
    simp only [shape,qcost,sub_self,sub_zero,zero_sub,show u- -t = u+t by ring,
      show t-u = -(u-t) by ring,even,show L 0 = 0 by simp [L]]
    ring

def T (x : ℝ) := 16*x^5 - 20*x^3 + 5*x
theorem five (x : ℝ) : cos (5*x) = T (cos x) := by
  have e := cos_add_cos (5*x) x
  rw [show (5*x+x)/2 = 3*x by ring,show (5*x-x)/2 = 2*x by ring,
    cos_three_mul,cos_two_mul] at e
  unfold T
  linarith

theorem counterexample :
    ∃ h : Hex I6, h.SU ∧ 0 < h.R ∧ h.P^2 < 2*h.R^2 := by
  let t := arccos (9999999/10000000)
  let u := arccos (21/25)
  have ht : cos t = 9999999/10000000 := cos_arccos (by norm_num) (by norm_num)
  have hu : cos u = 21/25 := cos_arccos (by norm_num) (by norm_num)
  have ea : L (u+t)+L (u-t) =
      2*(1-cos (5*u)*cos (5*t)) + 10*(1-cos u*cos t) := by
    unfold L
    rw [mul_add,mul_sub 5 u t,cos_add,cos_sub,cos_add,cos_sub]
    ring
  have eb : L (2*t) = 1-(2*cos (5*t)^2-1)+5*(1-(2*cos t^2-1)) := by
    unfold L
    rw [show 5*(2*t) = 2*(5*t) by ring,cos_two_mul,cos_two_mul]
  refine ⟨shape t u,⟨su _,su _,su _,su _,su _,su _⟩,?_⟩
  rw [(formula ..).1,(formula ..).2,ea,eb,L,L,five,five,ht,hu]
  norm_num [T]
end Six
end Sun
