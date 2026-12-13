module
public import Sun.QCDGap
public import Sun.Exponential

/-! A diagonal maximizer, using opposite windings in two channels. -/
@[expose] public noncomputable section
namespace Sun
namespace QCD
open Singular Real Matrix

def channel (t : ℝ) : Group3 := diagU ![t,-t,0]

theorem channel_su (t : ℝ) : special (channel t) := by
  rw [special,channel,diag_det]
  simp [Fin.sum_univ_succ,cis_zero]

theorem channel_word (x y z : ℝ) :
    tri (channel x) (channel y) (channel z) = (channel (x-y+z)).val := by
  simp only [tri,channel,diagU,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add]
  apply congrArg diagonal
  funext i
  fin_cases i <;> simp <;> congr 1; ring

theorem channel_cost (x y : ℝ) :
    cost (channel x) (channel y) = 2*(1-cos (x-y)) := by
  simp only [cost,dot,channel,diagU,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,tr,trace_diagonal,
    Complex.re_sum,cis_re,dim,Fintype.card_fin]
  simp [Fin.sum_univ_succ]
  rw [show -x+y = -(x-y) by ring,cos_neg,sub_eq_add_neg x y]
  ring

def diagonalHex (h : Hex (Fin 3)) : Prop :=
  ∀ x ∈ [h.a,h.b,h.c,h.d,h.e,h.f], ∀ i j, i ≠ j → x.val i j = 0

def torus (t : ℝ) : Hex (Fin 3) :=
  ⟨channel 0,channel t,channel (2*t),channel (3*t),channel (4*t),channel (5*t)⟩

theorem torus_diag (t : ℝ) : diagonalHex (torus t) := by
  intro x hx i j h
  simp [torus] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [channel,diagU,h]

theorem torus_actions (t : ℝ) : (torus t).Sf = 2*F t ∧ (torus t).Sh = 2*H t := by
  have hw : dim (Fin 3) - tr (torus t).W = 2*(1-cos (3*t)) := by
    rw [Hex.W_split]
    simp only [torus,channel_word]
    change cost (channel _) (channel _) = _
    rw [channel_cost,show 0-t+2*t-(5*t-4*t+3*t) = -(3*t) by ring,cos_neg]
  rw [Hex.Sh,hw,Hex.Sf]
  simp only [torus,channel_cost,F,H]
  ring_nf
  simp only [cos_neg]
  constructor <;> ring

theorem diagonal_maximum :
    IsGreatest {r : ℝ | ∃ h : Hex (Fin 3), h.SU ∧ diagonalHex h ∧ h.equators-2*h.faces = r}
      (4/3) := by
  constructor
  · refine ⟨torus (π/3),⟨channel_su _,channel_su _,channel_su _,channel_su _,channel_su _,
      channel_su _⟩,torus_diag _,?_⟩
    rw [Hex.equators,Hex.faces,(torus_actions _).1,(torus_actions _).2,sixth.1,sixth.2]
    norm_num [dim]
  · rintro _ ⟨h,hs,_,rfl⟩
    exact qcd_gap (Fintype.card_fin _) h hs
end QCD
end Sun
