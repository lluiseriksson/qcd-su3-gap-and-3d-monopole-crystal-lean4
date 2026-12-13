module
public import Sun.Special
@[expose] public noncomputable section
namespace Sun
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def action (x : G ι) : ℝ := dim ι - tr x.val

theorem action_inv (x : G ι) : action x⁻¹ = action x :=
  congrArg (fun r : ℝ => dim ι - r) (tr_star (x : M ι))

theorem action_cyc (x y : G ι) : action (x*y) = action (y*x) :=
  congrArg (fun r : ℝ => dim ι - r) (re_cyc (x : M ι) (y : M ι))

theorem action_conj (x y : G ι) : action (x*y*x⁻¹) = action y := by
  rw [action_cyc, inv_mul_cancel_left]

theorem cost_action (x y : G ι) : cost x y = action (x*y⁻¹) := rfl

theorem Hex.word_action (h : Hex ι) :
    dim ι - tr h.W = action (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹) := rfl

/-- Uij is the link from i to j. Vertices are numbered 4X+2Y+Z. -/
structure Cube (ι : Type) [Fintype ι] [DecidableEq ι] where
  U01 : G ι
  U02 : G ι
  U04 : G ι
  U13 : G ι
  U15 : G ι
  U23 : G ι
  U26 : G ι
  U45 : G ι
  U46 : G ι
  U37 : G ι
  U57 : G ι
  U67 : G ι

namespace Cube
variable (U : Cube ι)

def Sf : ℝ :=
  action (U.U02*U.U26*U.U46⁻¹*U.U04⁻¹) +
  action (U.U15*U.U57*U.U37⁻¹*U.U13⁻¹) +
  action (U.U04*U.U45*U.U15⁻¹*U.U01⁻¹) +
  action (U.U23*U.U37*U.U67⁻¹*U.U26⁻¹) +
  action (U.U01*U.U13*U.U23⁻¹*U.U02⁻¹) +
  action (U.U46*U.U67*U.U57⁻¹*U.U45⁻¹)

def Sh : ℝ :=
  action (U.U04*U.U46*U.U67*U.U37⁻¹*U.U13⁻¹*U.U01⁻¹) +
  action (U.U02*U.U26*U.U67*U.U57⁻¹*U.U15⁻¹*U.U01⁻¹) +
  action (U.U04*U.U45*U.U57*U.U37⁻¹*U.U23⁻¹*U.U02⁻¹) +
  action (U.U46*U.U26⁻¹*U.U23*U.U13⁻¹*U.U15*U.U45⁻¹)

/-- Products on the six shortest paths from the first pole to the second. -/
def hex : Hex ι :=
  ⟨U.U01*U.U13*U.U37, U.U02*U.U23*U.U37, U.U02*U.U26*U.U67,
   U.U04*U.U46*U.U67, U.U04*U.U45*U.U57, U.U01*U.U15*U.U57⟩

theorem faces : U.Sf = U.hex.Sf := by
  have t₁ : cost U.hex.a U.hex.b = action (U.U01*U.U13*U.U23⁻¹*U.U02⁻¹) := by
    rw [cost_action]; apply congrArg action; simp only [hex]; group
  have t₂ : cost U.hex.b U.hex.c = action (U.U23*U.U37*U.U67⁻¹*U.U26⁻¹) := by
    rw [cost_action, ← action_conj U.U02 (U.U23*_ * _ * _)]; apply congrArg action; simp only [hex]; group
  have t₃ : cost U.hex.c U.hex.d = action (U.U02*U.U26*U.U46⁻¹*U.U04⁻¹) := by
    rw [cost_action]; apply congrArg action; simp only [hex]; group
  have t₄ : cost U.hex.d U.hex.e = action (U.U46*U.U67*U.U57⁻¹*U.U45⁻¹) := by
    rw [cost_action, ← action_conj U.U04 (U.U46*_ * _ * _)]; apply congrArg action; simp only [hex]; group
  have t₅ : cost U.hex.e U.hex.f = action (U.U04*U.U45*U.U15⁻¹*U.U01⁻¹) := by
    rw [cost_action]; apply congrArg action; simp only [hex]; group
  have t₆ : cost U.hex.f U.hex.a = action (U.U15*U.U57*U.U37⁻¹*U.U13⁻¹) := by
    rw [cost_action, ← action_conj U.U01 (U.U15*_ * _ * _)]; apply congrArg action; simp only [hex]; group
  rw [Hex.Sf, t₁,t₂,t₃,t₄,t₅,t₆, Sf]
  ring

set_option maxHeartbeats 1600000 in
theorem equators : U.Sh = U.hex.Sh := by
  have t₁ : cost U.hex.a U.hex.d = action (U.U04*U.U46*U.U67*U.U37⁻¹*U.U13⁻¹*U.U01⁻¹) := by
    rw [cost_comm, cost_action]; apply congrArg action; simp only [hex]; group
  have t₂ : cost U.hex.b U.hex.e = action (U.U04*U.U45*U.U57*U.U37⁻¹*U.U23⁻¹*U.U02⁻¹) := by
    rw [cost_comm, cost_action]; apply congrArg action; simp only [hex]; group
  have t₃ : cost U.hex.c U.hex.f = action (U.U02*U.U26*U.U67*U.U57⁻¹*U.U15⁻¹*U.U01⁻¹) := by
    rw [cost_action]; apply congrArg action; simp only [hex]; group
  have t₄ : dim ι - tr U.hex.W = action (U.U46*U.U26⁻¹*U.U23*U.U13⁻¹*U.U15*U.U45⁻¹) := by
    rw [Hex.word_action, ← action_inv, ← action_conj (U.U01*U.U15*U.U45⁻¹) (U.U46*_ * _ * _ * _ * _)]
    apply congrArg action
    simp only [hex]
    group
  rw [Hex.Sh, t₁,t₂,t₃,t₄, Sh]
  ring

theorem p1 : 4*U.Sf - 2*U.Sh = U.hex.Q - U.hex.R := by
  rw [faces, equators, Hex.p1]

/-- The two three-edge stars have identity links. -/
def realize (h : Hex ι) : Cube ι := ⟨1,1,1,h.a,h.f,h.b,h.c,h.e,h.d,1,1,1⟩

theorem hex_realize (h : Hex ι) : (realize h).hex = h := by
  simp only [hex, realize, one_mul, mul_one]


theorem global (U : Cube ι) : 3*U.Sh ≤ 8*U.Sf ∧ U.Sh-2*U.Sf ≤ 2*dim ι := by
  rw [faces,equators]
  exact ⟨U.hex.linear,U.hex.gap⟩

theorem special_mul {a b : G ι} (ha : special a) (hb : special b) : special (a*b) := by
  change (a.val*b.val).det = 1
  rw [Matrix.det_mul,ha,hb,one_mul]

def SU := special U.U01 ∧ special U.U02 ∧ special U.U04 ∧ special U.U13 ∧ special U.U15 ∧
  special U.U23 ∧ special U.U26 ∧ special U.U45 ∧ special U.U46 ∧ special U.U37 ∧
  special U.U57 ∧ special U.U67

theorem hex_SU (hs : U.SU) : U.hex.SU := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := hs
  unfold Hex.SU hex
  dsimp only
  repeat' first | constructor | assumption | apply special_mul

theorem realize_SU {h : Hex ι} (hs : h.SU) : (realize h).SU := by
  have one : special (1 : G ι) := Matrix.det_one
  obtain ⟨a,b,c,d,e,f⟩ := hs
  exact ⟨one,one,one,a,f,b,c,e,d,one,one,one⟩
end Cube
end Sun
