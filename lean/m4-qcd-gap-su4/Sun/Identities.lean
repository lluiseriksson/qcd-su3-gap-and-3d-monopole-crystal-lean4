module
public import Sun.Basic
@[expose] public noncomputable section
namespace Sun
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem unit_inner (p : G ι) : ⟪(p : M ι), (p : M ι)⟫  = dim ι := unit_sq p
theorem tri_inner (a b c : G ι) : ⟪tri a b c, tri a b c⟫  = dim ι := tri_unit a b c

theorem strip_right (a b : M ι) (x : G ι) :
    ⟪a * (x : M ι), b * (x : M ι)⟫ = ⟪a,b⟫ := by
  simp only [dot, star_mul, mul_assoc]
  rw [← mul_assoc (x : M ι), x.property.2, one_mul]

theorem strip_left (x : G ι) (a b : M ι) :
    ⟪(x : M ι) * a, (x : M ι) * b⟫ = ⟪a,b⟫ := by
  rw [dot, star_mul, mul_assoc, re_cyc]
  simp only [mul_assoc, x.property.1, mul_one, dot]

theorem tri_first (x y z : G ι) : ⟪tri x y z, (x : M ι)⟫ = ⟪(z : M ι), (y : M ι)⟫ := by
  rw [tri, mul_assoc, dot, mul_assoc, re_cyc, mul_assoc, x.property.1,
    mul_one, re_cyc, dot]

theorem tri_last (x y z : G ι) : ⟪tri x y z, (z : M ι)⟫ = ⟪(x : M ι), (y : M ι)⟫ := by
  rw [tri, dot, mul_assoc, z.property.2, mul_one, dot]

theorem tri_rev (a b c d : G ι) : ⟪tri a b c, (d : M ι)⟫ = ⟪tri d c b, (a : M ι)⟫ := by
  rw [real_inner_comm]
  simp only [tri, dot, star_mul, star_star, mul_assoc]

theorem tri_turn (a b c d : G ι) : ⟪tri a b c, (d : M ι)⟫ = ⟪tri c d a, (b : M ι)⟫ := by
  simp only [tri, dot]
  rw [mul_assoc _ (c : M ι), mul_assoc _ (a : M ι) (star (b : M ι)), re_cyc]

theorem tri_strip_end (a b c d e : G ι) :
    ⟪tri a b e, tri c d e⟫ = ⟪tri d c a, (b : M ι)⟫ := by
  unfold tri
  rw [strip_right, dot, star_mul, star_star, re_cyc]
  simp only [dot, mul_assoc]

theorem tri_strip_start (a b c d e : G ι) :
    ⟪tri e a b, tri e c d⟫ = ⟪tri b d c, (a : M ι)⟫ := by
  unfold tri
  rw [mul_assoc, mul_assoc (e : M ι), strip_left, dot, star_mul, star_star,
    mul_assoc, re_cyc]
  simp only [dot, mul_assoc]

namespace Hex
variable (h : Hex ι)

/-- The two chords of the third pair of opposite faces. -/
def v : M ι := (h.c : M ι) - h.d
def m : M ι := (h.a : M ι) - h.f
def A : M ι := h.v + h.m
def B : M ι := h.v - h.m

def D : M ι := tri h.a h.b h.c - tri h.f h.e h.d - h.z
def S : M ι := tri h.c h.d h.e - h.e + (tri h.b h.a h.f - h.b)
def E : M ι := tri h.b h.a h.e - tri h.b h.a h.f - h.e + h.f +
    ((h.c : M ι) - tri h.c h.d h.e - h.b + tri h.b h.d h.e)
def delta : ℝ := (ns h.S - ns h.B) / 2

theorem D_factor :
    h.D = ((h.a : M ι) - h.b) * star (h.b : M ι) * ((h.c : M ι) - h.b) -
          ((h.e : M ι) - h.f) * star (h.e : M ι) * ((h.e : M ι) - h.d) := by
  rw [D, tri_expand, tri_expand, z]
  noncomm_ring

theorem E_factor :
    h.E = (h.b : M ι) * star ((h.a : M ι) - h.b) * ((h.e : M ι) - h.f) +
          ((h.c : M ι) - h.b) * star ((h.e : M ι) - h.d) * h.e := by
  simp only [E, tri, star_sub, mul_sub, sub_mul, h.b.property.2, one_mul]
  simp only [mul_assoc, h.e.property.1, mul_one]
  abel

theorem R_cubic : h.R = 2 * ⟪h.z, h.D⟫ + ns h.D := by
  have heq : h.z + h.D = tri h.a h.b h.c - tri h.f h.e h.d := by unfold D; abel
  have he := congrArg (ns : M ι → ℝ) heq
  rw [ns_add, sq_sub, tri_unit, tri_unit, ← W_split] at he
  unfold R
  linarith

theorem W_other : ⟪tri h.c h.d h.e, tri h.b h.a h.f⟫ = tr h.W :=
  h.rot.W_split.symm.trans h.W_rot

theorem delta_expand :
    h.delta = tr h.W - ⟪tri h.c h.d h.e, (h.b : M ι)⟫ -
      ⟪tri h.b h.a h.f, (h.e : M ι)⟫ + ⟪(h.b : M ι), (h.e : M ι)⟫ + ⟪h.v,h.m⟫ := by
  have h₁ : ns (tri h.c h.d h.e - (h.e : M ι)) = ns h.v := by
    rw [v, sq_sub, tri_unit, tri_last, sq_sub, unit_sq, unit_sq, unit_sq]
  have h₂ : ns (tri h.b h.a h.f - (h.b : M ι)) = ns h.m := by
    rw [m, sq_sub, tri_unit, tri_first, sq_sub, unit_sq, unit_sq, unit_sq, real_inner_comm]
  rw [delta, S, B, ns_add, h₁, h₂, sq_sub]
  simp only [inner_sub_left, inner_sub_right, W_other]
  simp only [real_inner_comm]
  ring

set_option maxHeartbeats 800000 in
theorem D_dot : ⟪h.D,h.A⟫ = h.R + h.rot.delta + h.rot.rot.delta := by
  rw [D, A, R, delta_expand, delta_expand, W_rot, W_rot, W_rot]
  simp only [z, v, m, rot, ns, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, tri_first, tri_last, unit_inner,
    tri_rev h.a h.b h.c h.d, tri_rev h.f h.e h.d h.a, tri_turn h.a h.d h.e h.f]
  simp only [real_inner_comm]
  ring

set_option maxHeartbeats 800000 in
theorem E_dot : ⟪h.E,h.S⟫ = -h.rot.delta - h.rot.rot.delta := by
  rw [E, S, delta_expand, delta_expand, W_rot, W_rot, W_rot]
  simp only [v, m, rot, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    tri_inner, unit_inner, tri_strip_end, tri_strip_start, tri_first, tri_last,
    real_inner_comm (tri _ _ _) ((↑(_ : G ι)) : M ι)]
  rw [← W_other, tri_rev h.c h.d h.e h.f, tri_rev h.b h.a h.f h.c, tri_turn h.c h.f h.a h.b]
  simp only [real_inner_comm]
  ring

end Hex
end Sun
