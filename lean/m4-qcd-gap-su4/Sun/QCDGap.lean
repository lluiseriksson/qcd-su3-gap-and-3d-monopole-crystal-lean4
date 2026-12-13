module
public import Sun.Adj3

/-! The exact gap in rank three. Work with unnormalized traces. -/
@[expose] public noncomputable section
namespace Sun
namespace QCD
open Matrix
open scoped Matrix.Norms.Frobenius

theorem two_pairs {x y u v : Group3} (hx : special x) (hy : special y)
    (hu : special u) (hv : special v) (hc : 4 ≤ cost x y) (hd : 4 ≤ cost u v) :
    ‖(x.val-y.val).det • (x.val-y.val) - (u.val-v.val).det • (u.val-v.val)‖ ≤
      27 * ‖(x.val+y.val) - (u.val+v.val)‖ := by
  obtain ⟨a,_,b,_⟩ := pair_bounds x y hx hy hc
  obtain ⟨c,_,d,_⟩ := pair_bounds u v hu hv hd
  let X := x.val+y.val
  let Y := u.val+v.val
  have eq (p q : Group3) (hp : special p) (hq : special q) :
      (p.val-q.val).adjugate = (star (p.val+q.val)+star (p.val+q.val)) -
      (p.val+q.val).adjugate := by
    rw [eq_sub_iff_add_eq,adj_pair,adj_su p hp,adj_su q hq,star_add]
    abel
  have hi : ‖(x.val-y.val).adjugate - (u.val-v.val).adjugate‖ ≤ 13/3 * ‖X-Y‖ := by
    rw [eq x y hx hy,eq u v hu hv]
    change ‖(star X + star X - X.adjugate) - (star Y + star Y - Y.adjugate)‖ ≤ _
    rw [show (star X + star X - X.adjugate) - (star Y + star Y - Y.adjugate) =
      (star (X-Y) + star (X-Y)) - (X.adjugate-Y.adjugate) by rw [star_sub]; abel]
    refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..)
      (adj_lip X Y 2 (by norm_num) a c)).trans ?_)
    rw [norm_star]
    exact le_of_eq (by ring)
  have bd (T : Mat) (h : ns T ≤ 9) : ‖T.adjugate‖ ≤ 21/4 :=
    (adj_bound T).trans (by linarith)
  have he := adj_lip _ _ _ (by norm_num : (0:ℝ) < 21/4) (bd _ b) (bd _ d)
  norm_num only [adjugate_adjugate',Fintype.card_fin,Nat.reduceSub,pow_one] at he
  refine he.trans ?_
  change _ ≤ 27 * ‖X-Y‖
  linarith only [hi,norm_nonneg (X-Y)]

theorem weighted (T U : Mat) (hT : T.det.re = 0) (hU : U.det.re = 0)
    (hs : 0 ≤ T.det.im * U.det.im) (hn : dot T U ≤ 0) (r : ℝ)
    (ht : r ≤ T.det.im ^ 2) (hu : r ≤ U.det.im ^ 2) :
    r * ns (T-U) ≤ ns (T.det • T - U.det • U) := by
  have e (Z : Mat) (hz : Z.det.re = 0) :
      Z.det • Z = Complex.I • (Z.det.im • Z) := by
    apply Matrix.ext; intro i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc]
    congr 1
    apply Complex.ext <;> simp [hz]
  have hm : r ≤ T.det.im * U.det.im := by
    rcases le_or_gt 0 r with h|h
    · apply (sq_le_sq₀ h hs).mp
      rw [mul_pow,sq r]
      exact mul_le_mul ht hu h (h.trans ht)
    · exact h.le.trans hs
  rw [e T hT,e U hU,← smul_sub,ns_eq (Complex.I • _),norm_smul,Complex.norm_I,
    one_mul,← ns_eq,sq_sub,sq_sub,inner_smul,real_inner_comm (U.det.im • U) T,inner_smul,real_inner_comm T,
    ns_eq (_ • _),ns_eq (_ • _),norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,← ns_eq,← ns_eq]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ ns T from ns_nonneg),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ ns U from ns_nonneg),
    mul_le_mul_of_nonpos_right hm hn]

theorem spread (X Y Z : Mat) :
    3 * ns (X-Y) ≤ 2*(ns (X-Y)+ns (Y-Z)+ns (Z-X)) := by
  have e : 0 ≤ ns (X+Y-(Z+Z)) := ns_nonneg
  simp only [ns,inner_add_right,inner_sub_right,real_inner_comm] at e ⊢
  linarith only [e]

theorem separate (T U V : Mat) (ht : 8 ≤ ns T) (hu : 8 ≤ ns U) (hv : ns V ≤ 9)
    (hz : ns (T+U+V) ≤ 1) :
    dot T U ≤ 0 ∧ 22 - 10 * ns (T+U+V) ≤ ns (T-U) := by
  have h : ‖T+U‖ ≤ ‖T+U+V‖ + ‖V‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (T+U+V) V
  have hb : ‖V‖ ≤ 3 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [← ns_eq]; linarith)
  rw [ns_eq] at hz
  have ha : ‖T+U+V‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hc : ns (T+U) ≤ 16 := by
    rw [ns_eq]
    nlinarith only [h,ha,hb,norm_nonneg (T+U)]
  have hd : ns (T+U) ≤ 10 + 10 * ns (T+U+V) := by
    rw [ns_eq,ns_eq]
    have e := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖T+U+V‖+3)).mpr
      (h.trans (by linarith))
    linarith only [e,sq_nonneg (3*‖T+U+V‖-1)]
  rw [ns_add] at hc hd
  rw [sq_sub]
  constructor <;> linarith

theorem exclude {x y u v p q : Group3}
    (hx : special x) (hy : special y) (hu : special u) (hv : special v)
    (hp : special p) (hq : special q) {δ : ℝ} (hδ : 0 < δ) (hmax : δ ≤ 1/2)
    (ha : 4+δ ≤ cost x y) (hb : 4+δ ≤ cost u v) (hc : 4+δ ≤ cost p q)
    (hs : 0 ≤ (x.val-y.val).det.im * (u.val-v.val).det.im)
    (h : 3 * ns ((x.val+y.val) - (u.val+v.val)) +
      2 * ns (x.val-y.val+(u.val-v.val)+(p.val-q.val)) < 4*δ) : False := by
  let T := x.val-y.val
  let U := u.val-v.val
  let V := p.val-q.val
  let D := x.val+y.val - (u.val+v.val)
  change 3*ns D + 2*ns (T+U+V) < 4*δ at h
  obtain ⟨_,at',_,bt⟩ := pair_bounds x y hx hy (by linarith)
  obtain ⟨_,au,_,bu⟩ := pair_bounds u v hu hv (by linarith)
  have av := (pair_bounds p q hp hq (by linarith)).2.2.1
  obtain ⟨hn,hs'⟩ := separate T U V at' au av (by linarith [show 0 ≤ ns D from ns_nonneg])
  have hw := weighted T U (det_pair x y hx hy).2 (det_pair u v hu hv).2 hs hn (50*δ)
    (by unfold T; linarith) (by unfold U; linarith)
  have hl := two_pairs hx hy hu hv (by linarith) (by linarith)
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hl
  rw [mul_pow,← ns_eq,← ns_eq] at hh
  have he : 50*δ*ns (T-U) ≤ 27^2 * ns D := hw.trans hh
  have hz : 0 ≤ ns (T+U+V) := ns_nonneg
  linarith only [h,he,mul_le_mul_of_nonneg_left hs' hδ.le,
    mul_le_mul_of_nonneg_right hmax hz,hz,hδ]

theorem signs (a b c : ℝ) : 0 ≤ a*b ∨ 0 ≤ b*c ∨ 0 ≤ c*a := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;>
    first | exact .inl (mul_nonneg ha hb) | exact .inl (mul_nonneg_of_nonpos_of_nonpos ha hb)
          | exact .inr (.inl (mul_nonneg hb hc))
          | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos hb hc))
          | exact .inr (.inr (mul_nonneg hc ha))
          | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos hc ha))

end QCD
theorem special_inv {ι : Type} [Fintype ι] [DecidableEq ι] {x : G ι} (hx : special x) :
    special x⁻¹ := by
  change (star x.val).det = 1
  rw [Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,hx,star_one]

namespace Hex
variable {ι : Type} [Fintype ι] [DecidableEq ι] (h : Hex ι)

theorem rot_SU (hs : h.SU) : h.rot.SU := by
  obtain ⟨a,b,c,d,e,f⟩ := hs
  exact ⟨c,d,e,f,a,b⟩

theorem repole_SU (hs : h.SU) : h.repole.SU := by
  obtain ⟨a,b,c,d,e,f⟩ := hs
  exact ⟨c,Cube.special_mul (Cube.special_mul a (special_inv b)) c,a,f,
    Cube.special_mul (Cube.special_mul f (special_inv e)) d,d⟩

theorem rot_Sh : h.rot.Sh = h.Sh := by
  rw [Sh,W_rot,Sh]
  simp only [rot,cost_comm]
  ring

theorem repole_actions :
    h.repole.Sf = h.Sf ∧ h.repole.Sh = h.Sh ∧
    dim ι - tr h.repole.W = cost h.b h.e ∧
    cost h.repole.b h.repole.e = dim ι - tr h.W := by
  have he : dim ι - tr h.repole.W = cost h.b h.e := by
    rw [word_action,cost_action]
    apply congrArg action
    simp only [repole]
    group
  have hb : cost h.repole.b h.repole.e = dim ι - tr h.W := by rw [W_split]; rfl
  refine ⟨?_,?_,he,hb⟩
  · have first (x y z : G ι) : cost (x*y⁻¹*z) x = cost z y :=
      congrArg (dim ι - ·) (tri_first x y z)
    have last (x y z : G ι) : cost (x*y⁻¹*z) z = cost x y :=
      congrArg (dim ι - ·) (tri_last x y z)
    simp only [Sf,repole]
    rw [cost_comm h.c (h.a*h.b⁻¹*h.c), last, first, cost_comm h.f (h.f*h.e⁻¹*h.d), first, last]
    simp only [cost_comm]
    ring
  · rw [Sh,he,hb,Sh]
    simp only [repole]
    ring

/-- Move a least costly equator to the word position. -/
theorem least_word (hs : h.SU) :
    ∃ k : Hex ι, k.SU ∧ k.Sf = h.Sf ∧ k.Sh = h.Sh ∧
      dim ι - tr k.W ≤ cost k.a k.d ∧ dim ι - tr k.W ≤ cost k.b k.e ∧
      dim ι - tr k.W ≤ cost k.c k.f := by
  have aux (k : Hex ι) (hk : k.SU) (hf : k.Sf = h.Sf) (hh : k.Sh = h.Sh)
      (a : cost k.b k.e ≤ cost k.a k.d) (b : cost k.b k.e ≤ dim ι - tr k.W)
      (c : cost k.b k.e ≤ cost k.c k.f) :
      k.repole.SU ∧ k.repole.Sf = h.Sf ∧ k.repole.Sh = h.Sh ∧
      dim ι - tr k.repole.W ≤ cost k.repole.a k.repole.d ∧
      dim ι - tr k.repole.W ≤ cost k.repole.b k.repole.e ∧
      dim ι - tr k.repole.W ≤ cost k.repole.c k.repole.f := by
    obtain ⟨u,v,w,z⟩ := k.repole_actions
    rw [u,v,w,z]
    exact ⟨k.repole_SU hk,hf,hh,c,b,a⟩
  have order (a b c w : ℝ) :
      (w ≤ a ∧ w ≤ b ∧ w ≤ c) ∨ (b ≤ a ∧ b ≤ w ∧ b ≤ c) ∨
      (a ≤ c ∧ a ≤ w ∧ a ≤ b) ∨ (c ≤ b ∧ c ≤ w ∧ c ≤ a) := by
    by_cases h : w ≤ min a (min b c)
    · left; simpa using h
    right
    have e : min a (min b c) ≤ w := le_of_not_ge h
    rcases le_total b c with bc|cb
    · rw [min_eq_left bc] at e
      rcases le_total a b with ab|ba
      · rw [min_eq_left ab] at e; exact .inr (.inl ⟨ab.trans bc,e,ab⟩)
      · rw [min_eq_right ba] at e; exact .inl ⟨ba,e,bc⟩
    · rw [min_eq_right cb] at e
      rcases le_total a c with ac|ca
      · rw [min_eq_left ac] at e; exact .inr (.inl ⟨ac,e,ac.trans cb⟩)
      · rw [min_eq_right ca] at e; exact .inr (.inr ⟨cb,e,ca⟩)
  rcases order (cost h.a h.d) (cost h.b h.e) (cost h.c h.f) (dim ι - tr h.W)
    with t|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨h,hs,rfl,rfl,t⟩
  · exact ⟨_,aux h hs rfl rfl a b c⟩
  · refine ⟨_,aux h.rot (h.rot_SU hs) h.sf_rot h.rot_Sh ?_ ?_ ?_⟩ <;>
      (try simp only [W_rot]) <;> simp only [rot,cost_comm] at a b c ⊢ <;> assumption
  · refine ⟨_,aux h.rot.rot (h.rot.rot_SU (h.rot_SU hs)) (by rw [sf_rot,sf_rot])
      (by rw [rot_Sh,rot_Sh]) ?_ ?_ ?_⟩ <;>
      (try simp only [W_rot]) <;> simp only [rot,cost_comm] at a b c ⊢ <;> assumption
end Hex

namespace QCD
theorem raw (h : Hex (Fin 3)) (hs : h.SU) : h.Sh - 2*h.Sf ≤ 4 := by
  obtain ⟨k,hk,hf,hh,ha,hb,hc⟩ := h.least_word hs
  rw [← hh,← hf]
  by_contra! contra
  let δ := dim (Fin 3) - tr k.W - 4
  have tight : k.Q + ns k.z < 2 * δ := by
    have e := k.p1
    unfold Hex.R at e
    unfold δ
    linarith only [e,contra]
  have pos : 0 < δ := by linarith only [tight,k.Q_nonneg,show 0 ≤ ns k.z from ns_nonneg]
  have a : 4+δ ≤ cost k.a k.d := by unfold δ; linarith only [ha]
  have b : 4+δ ≤ cost k.b k.e := by unfold δ; linarith only [hb]
  have c : 4+δ ≤ cost k.c k.f := by unfold δ; linarith only [hc]
  obtain ⟨sa,sb,sc,sd,se,sf⟩ := hk
  have hi := (pair_bounds _ _ sa sd (by linarith only [a,pos])).2.2.1
  rw [chord] at hi
  have lim : δ ≤ 1/2 := by linarith only [hi,a]
  let X := k.a.val + k.d.val
  let Y := k.b.val + k.e.val
  let Z := k.c.val + k.f.val
  let T := k.a.val - k.d.val
  let U := k.b.val - k.e.val
  let V := k.c.val - k.f.val
  have zz : k.z = T - U + V := by unfold T U V Hex.z; abel
  rw [zz] at tight
  change ns (X-Y) + ns (Y-Z) + ns (Z-X) + ns (T-U+V) < 2*δ at tight
  rw [cost_comm] at b
  rcases signs T.det.im (k.e.val-k.b.val).det.im V.det.im with s|s|s
  · apply exclude sa sd se sb sc sf pos lim a b c s
    rw [add_comm k.e.val,← neg_sub k.b.val k.e.val,← sub_eq_add_neg]
    linarith only [tight,spread X Y Z]
  · apply exclude se sb sc sf sa sd pos lim b c a s
    rw [add_comm k.e.val,show k.e.val-k.b.val+(k.c.val-k.f.val)+(k.a.val-k.d.val) =
      T-U+V by unfold T U V; abel]
    linarith only [tight,spread Y Z X]
  · apply exclude sc sf sa sd se sb pos lim c a b s
    rw [show k.c.val-k.f.val+(k.a.val-k.d.val)+(k.e.val-k.b.val) =
      T-U+V by unfold T U V; abel]
    linarith only [tight,spread Z X Y]
end QCD

theorem qcd_gap {ι : Type} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = 3)
    (h : Hex ι) (hs : h.SU) : h.equators - 2*h.faces ≤ 4/3 := by
  let e : ι ≃ Fin 3 := Fintype.equivOfCardEq (by rw [hn,Fintype.card_fin])
  have g := QCD.raw (h.renamed e) (h.renamed_su e hs)
  rw [(h.rename_actions e).1,(h.rename_actions e).2] at g
  norm_num [Hex.equators,Hex.faces,dim,hn]
  linarith

theorem qcd_maximum :
    IsGreatest {r : ℝ | ∃ h : Hex (Fin 3), h.SU ∧ h.equators - 2*h.faces = r} (4/3) := by
  constructor
  · obtain ⟨h,hs,he⟩ := monopole (ι := Fin 3)
    exact ⟨h,hs,he.trans (by norm_num [dim])⟩
  · rintro _ ⟨h,hs,rfl⟩
    exact qcd_gap (Fintype.card_fin _) h hs

theorem Cube.qcd_maximum :
    IsGreatest {r : ℝ | ∃ c : Cube (Fin 3), c.SU ∧ (c.Sh - 2*c.Sf)/3 = r} (4/3) := by
  constructor
  · obtain ⟨h,hs,he⟩ := Sun.qcd_maximum.1
    refine ⟨realize h,realize_SU hs,?_⟩
    rw [faces,equators,hex_realize]
    norm_num [Hex.equators,Hex.faces,dim] at he
    linarith
  · rintro _ ⟨c,hs,rfl⟩
    rw [faces,equators]
    linarith [QCD.raw c.hex (c.hex_SU hs)]
end Sun
