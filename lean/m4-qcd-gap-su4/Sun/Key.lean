module
public import Sun.Identities

@[expose] public noncomputable section
namespace Sun
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ}

def Flat (k : ℝ) (x : M ι) := ‖x * star x‖ ≤ k * ns x

theorem flat_one (x : M ι) : Flat 1 x := by
  unfold Flat
  rw [ns_eq, one_mul, sq]
  simpa only [norm_star] using Matrix.frobenius_norm_mul x (star x)

theorem Flat.adj {x : M ι} (hx : Flat k x) : Flat k (star x) := by
  have he : ns (star x * x) = ns (x * star x) := by
    simp only [ns, dot, star_mul, star_star]
    rw [mul_assoc, re_cyc (star x)]
    simp only [mul_assoc]
  rw [ns_eq, ns_eq] at he
  unfold Flat
  rw [star_star, ns_star, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he]
  exact hx

theorem flat_right (x : M ι) (u : G ι) : Flat k (x * (u : M ι)) ↔ Flat k x := by
  unfold Flat ns
  rw [strip_right, star_mul, mul_assoc, ← mul_assoc (u : M ι), u.property.2, one_mul]

theorem Flat.prod {x y : M ι} (hx : Flat k x) (hy : Flat k y) :
    ns (x*y) ≤ k^2 * ns x * ns y := by
  have e : ns (x*y) = dot (star x * x) (y * star y) := by
    simp only [ns, dot, star_mul, star_star]
    rw [mul_assoc, re_cyc x]
    simp only [mul_assoc]
    rw [re_cyc y]
    rw [mul_assoc (star y), re_cyc (star y)]
    simp only [mul_assoc]
  have h := hx.adj
  unfold Flat at h hy
  rw [star_star, ns_star] at h
  rw [e]
  apply (dot_le _ _).trans
  exact (mul_le_mul h hy (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)

omit [DecidableEq ι] in
theorem cross (u t w l b e : M ι) :
    ⟪u * star b * t, w * star e * l⟫ = ⟪b * star u * w, t * star l * e⟫ := by
  rw [real_inner_comm (t * star l * e), dot, dot]
  rw [mul_assoc (u * star b), re_cyc]
  simp only [star_mul, star_star, mul_assoc]

theorem composition {u t w l : M ι} (b e : G ι)
    (hu : Flat k u) (ht : Flat k t) (hw : Flat k w) (hl : Flat k l) :
    ns (u * star (b : M ι) * t - w * star (e : M ι) * l) +
    ns ((b : M ι) * star u * w + t * star l * (e : M ι)) ≤
    k^2 * (ns u + ns l) * (ns t + ns w) := by
  have h₁ := ((flat_right u b⁻¹).mpr hu).prod ht
  have h₂ := ((flat_right w e⁻¹).mpr hw).prod hl
  have h₃ := hu.adj.prod hw
  have h₄ := ht.prod hl.adj
  have r (x : M ι) (y : G ι) : ns (x * (y : M ι)) = ns x := strip_right x x y
  have s (y : G ι) (x : M ι) : ns ((y : M ι) * x) = ns x := strip_left y x x
  rw [r] at h₁ h₂
  rw [ns_star] at h₃ h₄
  rw [sq_sub, ns_add, cross, mul_assoc (b : M ι), s, r]
  change ns (u * (↑b⁻¹ : M ι) * t) + ns (w * (↑e⁻¹ : M ι) * l) - _ + _ ≤ _
  linarith only [h₁,h₂,h₃,h₄]

namespace Hex
variable (h : Hex ι)
def Good (k : ℝ) : Prop :=
  Flat k ((h.a : M ι)-(h.b : M ι)) ∧ Flat k ((h.c : M ι)-(h.b : M ι)) ∧
  Flat k ((h.c : M ι)-(h.d : M ι)) ∧ Flat k ((h.e : M ι)-(h.d : M ι)) ∧
  Flat k ((h.e : M ι)-(h.f : M ι)) ∧ Flat k ((h.a : M ι)-(h.f : M ι))

theorem good_rot (g : h.Good k) : h.rot.Good k :=
  ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,g.1,g.2.1⟩

theorem DE_norm (g : h.Good k) : ns h.D + ns h.E ≤ k^2 * 4 * h.N0^2 * h.N1^2 := by
  rw [D_factor, E_factor, N0_sq, N1_sq]
  apply (composition h.b h.e g.1 g.2.1 g.2.2.2.2.1 g.2.2.2.1).trans_eq
  simp only [chord]
  rw [cost_comm h.e h.d, cost_comm h.c h.b]
  ring

theorem AB_norm : ns h.A + ns h.B = 4 * h.N2^2 := by
  rw [A, B, ns_add, sq_sub, N2_sq, v, m, chord, chord, cost_comm h.a h.f]
  ring

def P := 4 * h.N0 * h.N1 * h.N2

theorem product_rot : h.rot.P = h.P := by
  simp only [P,N0,N1,N2,rot]
  rw [add_comm (cost h.d h.e), add_comm (cost h.e h.f)]
  ring

theorem pair_bound (hk : 0 ≤ k) (g : h.Good k) (T : M ι) (ht : ns T ≤ ns h.B) :
    ⟪h.D,h.A⟫ + ⟪h.E,T⟫ ≤ k * h.P := by
  refine (add_le_add (dot_le h.D h.A) (dot_le h.E T)).trans ?_
  have hp : 0 ≤ h.P := by unfold P N0 N1 N2; positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ (ns h.D + ns h.E) * (ns h.A + ns T) := by
      simp only [ns_eq]
      nlinarith only [sq_nonneg (‖h.D‖ * ‖T‖ - ‖h.E‖ * ‖h.A‖)]
    _ ≤ (k^2 * 4 * h.N0^2 * h.N1^2) * (ns h.A + ns h.B) :=
      mul_le_mul (h.DE_norm g) (add_le_add le_rfl ht) (add_nonneg ns_nonneg ns_nonneg)
        (by positivity)
    _ = _ := by rw [AB_norm,P]; ring

theorem good_delta (hk : 0 ≤ k) (g : h.Good k) (hd : h.delta ≤ 0) : h.R ≤ k*h.P := by
  unfold delta at hd
  linarith only [h.pair_bound hk g h.S (by linarith), h.D_dot, h.E_dot]

theorem key (hk : 0 ≤ k) (g : h.Good k) : h.R ≤ k*h.P := by
  rcases le_or_gt h.rot.delta 0 with h₁ | h₁
  · rw [← h.R_rot, ← h.product_rot]
    exact h.rot.good_delta hk (h.good_rot g) h₁
  rcases le_or_gt h.rot.rot.delta 0 with h₂ | h₂
  · rw [← h.R_rot, ← h.product_rot, ← h.rot.R_rot, ← h.rot.product_rot]
    exact h.rot.rot.good_delta hk (h.rot.good_rot (h.good_rot g)) h₂
  have t := h.pair_bound hk g 0 (by simp [ns,dot,tr]; exact ns_nonneg)
  rw [show dot h.E 0 = 0 by simp [dot,tr], D_dot] at t
  linarith only [t, h₁, h₂]

theorem good_one : h.Good 1 := ⟨flat_one _,flat_one _,flat_one _,flat_one _,flat_one _,flat_one _⟩

theorem key_U : h.R ≤ h.P := by simpa using h.key zero_le_one h.good_one
end Hex
end Sun
