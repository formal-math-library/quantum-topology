/-
The page of an open book whose outer circle is a hole of the surface.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedQuotient

/-!
# The hole of the axis

A surface `X` from some circles to one circle which is homeomorphic to the page of an open book
gets one hole more when it is glued into the second leg of a pair of pants whose waist is capped.
The first leg, the cap and the pair of pants make a ring about the page, so the new surface is
again homeomorphic to the page, and the circle of the first leg is the outer circle of the page.
A diffeomorphism of `X` which is the identity near its outgoing circle is the same map of the page
before and after.

## Main definitions

* `PlanarBook.ringPoint r w`: the points of the circles about the centre of the page.
* `PlanarBook.inset n`: the page pressed into a smaller disc.
* `PlanarBook.axisSurface X m e`: the surface `X` in the second leg of the pair of pants `m` with
  the cap `e`.
* `PlanarBook.axisDiffeo m e L`: a diffeomorphism of `X` on that surface.

## Main results

* `PlanarBook.exists_axis`: the surface with the hole of the axis is the page.
* `PlanarBook.exists_page`: the product of circles with a capped waist is the page.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB BordismB.TwoBordism DefectTQFT.SurgeryHQFT.OpenBook
open BordismPresentation.Model

noncomputable section

namespace FurtherProofs.PlanarBook

variable {n : ℕ}

/-! ### The inset -/

/-- The point `w` of the circle of centre `-9` and radius `r`. -/
def ringPoint (r : ℝ) (w : Circle) : ℂ :=
  -9 + r * (w : ℂ)

theorem ringPoint_add (r : ℝ) (w : Circle) : ringPoint r w + 9 = r * (w : ℂ) := by
  rw [ringPoint]
  ring

theorem norm_ringPoint_add {r : ℝ} (h : 0 ≤ r) (w : Circle) : ‖ringPoint r w + 9‖ = r := by
  rw [ringPoint_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h]

theorem continuous_ringPoint {Y : Type*} [TopologicalSpace Y] {r : Y → ℝ} {w : Y → Circle}
    (hr : Continuous r) (hw : Continuous w) : Continuous fun y => ringPoint (r y) (w y) :=
  continuous_const.add ((Complex.continuous_ofReal.comp hr).mul (continuous_subtype_val.comp hw))

theorem ringPoint_inj {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {w v : Circle}
    (h : ringPoint r w = ringPoint s v) : r = s ∧ w = v := by
  have e := congrArg (fun z => ‖z + 9‖) h
  simp only [norm_ringPoint_add hr.le, norm_ringPoint_add hs.le] at e
  subst e
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h))⟩

theorem exists_eq_ringPoint (z : ℂ) : ∃ w, ringPoint ‖z + 9‖ w = z := by
  refine ⟨Circle.exp (z + 9).arg, ?_⟩
  rw [ringPoint, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  ring

/-- **The inset**: it presses the disc of centre `-9` and radius `n + 9` into the disc of radius
`n + 71 / 8`, and is the identity on the disc of radius `n + 35 / 4`. -/
def inset (n : ℕ) (p : ℂ) : ℂ :=
  -9 + ((1 + (n + 35 / 4) / max ‖p + 9‖ (n + 35 / 4)) / 2 : ℝ) * (p + 9)

theorem inset_of_le {p : ℂ} (h : ‖p + 9‖ ≤ n + 35 / 4) : inset n p = p := by
  rw [inset, max_eq_right h, div_self (by positivity)]
  push_cast
  ring

theorem inset_ringPoint {r : ℝ} (h : n + 35 / 4 ≤ r) (w : Circle) :
    inset n (ringPoint r w) = ringPoint ((r + (n + 35 / 4)) / 2) w := by
  have h₀ : 0 < r := lt_of_lt_of_le (by positivity) h
  rw [inset, norm_ringPoint_add h₀.le, max_eq_left h, ringPoint_add, ← mul_assoc,
    ← Complex.ofReal_mul, ringPoint]
  congr 3
  field_simp

theorem norm_inset_add (p : ℂ) :
    ‖inset n p + 9‖ = min ‖p + 9‖ ((‖p + 9‖ + (n + 35 / 4)) / 2) := by
  rcases le_total ‖p + 9‖ (n + 35 / 4) with h | h
  · rw [inset_of_le h, min_eq_left (by linarith)]
  · obtain ⟨w, hw⟩ := exists_eq_ringPoint p
    have e := inset_ringPoint h w
    rw [hw] at e
    rw [e, norm_ringPoint_add (by positivity), min_eq_right (by linarith)]

theorem continuous_inset : Continuous (inset n) := by
  have h : Continuous fun p : ℂ => (1 + (n + 35 / 4) / max ‖p + 9‖ (n + 35 / 4)) / 2 :=
    (continuous_const.add (continuous_const.div (by fun_prop) fun p =>
      (lt_max_of_lt_right (by positivity)).ne')).div_const 2
  exact continuous_const.add ((Complex.continuous_ofReal.comp h).mul (by fun_prop))

theorem inset_injective : Injective (inset n) := by
  intro p q e
  have hn : ‖p + 9‖ = ‖q + 9‖ := by
    have h := congrArg (fun z => ‖z + 9‖) e
    simp only [norm_inset_add] at h
    rcases lt_trichotomy ‖p + 9‖ ‖q + 9‖ with h' | h' | h'
    · exact absurd h (min_lt_min h' (by linarith)).ne
    · exact h'
    · exact absurd h (min_lt_min h' (by linarith)).ne'
  rw [inset, inset, hn] at e
  have h0 : ((1 + (n + 35 / 4) / max ‖q + 9‖ (n + 35 / 4)) / 2 : ℝ) ≠ 0 := by positivity
  exact add_right_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) (add_left_cancel e))

theorem exists_inset_eq {z : ℂ} (h : ‖z + 9‖ ≤ n + 71 / 8) :
    ∃ p, ‖p + 9‖ ≤ n + 9 ∧ inset n p = z := by
  rcases le_total ‖z + 9‖ (n + 35 / 4) with h' | h'
  · exact ⟨z, by linarith, inset_of_le h'⟩
  · obtain ⟨w, hw⟩ := exists_eq_ringPoint z
    refine ⟨ringPoint (2 * ‖z + 9‖ - (n + 35 / 4)) w, ?_, ?_⟩
    · rw [norm_ringPoint_add (by linarith [norm_nonneg (z + 9)])]
      linarith
    · rw [inset_ringPoint (by linarith), sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero, hw]

/-- Points near the outer circle are far from the slots. -/
theorem lt_norm_sub_slot {p : ℂ} (h : n + 35 / 4 ≤ ‖p + 9‖) (k : Fin n) :
    1 / 2 < ‖p - k.val‖ := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h₁ : ‖(k.val : ℂ) + 9‖ = k.val + 9 := by
    rw [show (k.val : ℂ) + 9 = ((k.val + 9 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rfl
  have h₂ := norm_add_le (p - k.val) (k.val + 9)
  rw [← add_assoc, sub_add_cancel, h₁] at h₂
  linarith

theorem inset_of_near {p : ℂ} {k : Fin n} (h : ‖p - k.val‖ ≤ 1 / 2) : inset n p = p :=
  inset_of_le (not_lt.1 fun h' => h.not_gt (lt_norm_sub_slot h'.le k))

theorem inset_eq_of_near {p : ℂ} {k : Fin n} (h : ‖inset n p - k.val‖ ≤ 1 / 2) :
    inset n p = p := by
  refine inset_of_le (not_lt.1 fun h' => h.not_gt (lt_norm_sub_slot ?_ k))
  rw [norm_inset_add]
  exact le_min h'.le (by linarith)

/-- The ring about the page has no slots. -/
theorem mem_page_of_ge {p : ℂ} (h : n + 35 / 4 ≤ ‖p + 9‖) (h' : ‖p + 9‖ ≤ n + 9) : p ∈ page n :=
  ⟨h', fun k => le_trans (by norm_num) (lt_norm_sub_slot h k).le⟩

theorem ringPoint_mem_page {r : ℝ} (h : n + 35 / 4 ≤ r) (h' : r ≤ n + 9) (w : Circle) :
    ringPoint r w ∈ page n := by
  have e := norm_ringPoint_add (le_trans (by positivity) h) w
  exact ⟨e.trans_le h', fun k =>
    le_trans (by norm_num) (lt_norm_sub_slot (h.trans_eq e.symm) k).le⟩

theorem inset_mem_page_iff {p : ℂ} (h : ‖p + 9‖ ≤ n + 9) : inset n p ∈ page n ↔ p ∈ page n := by
  rcases le_total ‖p + 9‖ (n + 35 / 4) with h' | h'
  · rw [inset_of_le h']
  · obtain ⟨w, hw⟩ := exists_eq_ringPoint p
    refine iff_of_true ?_ (hw ▸ ringPoint_mem_page h' h w)
    rw [← hw, inset_ringPoint h']
    exact ringPoint_mem_page (by linarith) (by linarith) w

/-! ### The homeomorphism -/

/-- Continuous injections of the two pieces of a gluing which agree on the seam and meet nowhere
else make a homeomorphism onto the union of the images. -/
theorem exists_homeomorph_of_isGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {f₁ : W₁.carrier → Y} {f₂ : W₂.carrier → Y} (c₁ : Continuous f₁)
    (c₂ : Continuous f₂) (i₁ : Injective f₁) (i₂ : Injective f₂)
    (hs : ∀ y, f₁ (W₁.outCollar (halfLineMk 0, y)) = f₂ (W₂.inCollar (halfLineMk 0, y)))
    (hm : ∀ a b, f₁ a = f₂ b → ∃ y, b = W₂.inCollar (halfLineMk 0, y)) {s : Set Y}
    (hr : range f₁ ∪ range f₂ = s) :
    ∃ e : X.carrier ≃ₜ s, (∀ a, (e (j₁ a) : Y) = f₁ a) ∧ ∀ b, (e (j₂ b) : Y) = f₂ b := by
  have hi : Injective (h.desc f₁ f₂) := h.injective_desc hs i₁ i₂ fun a b e => by
    obtain ⟨y, rfl⟩ := hm a b e
    exact ⟨y, i₁ (e.trans (hs y).symm), rfl⟩
  exact ⟨((h.continuous_desc hs c₁ c₂).isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((h.range_desc hs).trans hr)), h.desc_left f₁ f₂, h.desc_right hs⟩

section Bent

variable {M : ClosedOrientedManifold 1} {X : BordismB M circle}

/-- The height and the angle of a point of the cylinder over the circle. -/
def cylCoord (c : (cylinder circle).carrier) : Icc (0 : ℝ) 1 × Circle :=
  cylinderDiffeomorph circle c

theorem continuous_cylCoord : Continuous cylCoord :=
  (cylinderDiffeomorph circle).continuous

theorem bijective_cylCoord : Bijective cylCoord :=
  (cylinderDiffeomorph circle).bijective

theorem cylCoord_inCollar (w : Circle) :
    cylCoord ((cylinder circle).inCollar (halfLineMk 0, w)) = (⟨0, by simp⟩, w) :=
  cylinderDiffeomorph_inCollar_zero (M := circle) w

theorem cylCoord_outCollar (w : Circle) :
    cylCoord ((cylinder circle).outCollar (halfLineMk 0, w)) = (⟨1, by simp⟩, w) :=
  cylinderDiffeomorph_outCollar_zero (M := circle) w

/-- The cylinder as the ring between the circles of the radii `a`, at the height `0`, and `b`, read
through the homeomorphism `σ` of the circle. -/
def ringMap (a b : ℝ) (σ : Circle ≃ₜ Circle) (c : (cylinder circle).carrier) : ℂ :=
  ringPoint (a + (b - a) * (cylCoord c).1) (σ (cylCoord c).2)

variable {a b : ℝ} {σ : Circle ≃ₜ Circle}

theorem ringMap_inCollar (w : Circle) :
    ringMap a b σ ((cylinder circle).inCollar (halfLineMk 0, w)) = ringPoint a (σ w) := by
  rw [ringMap, cylCoord_inCollar, mul_zero, add_zero]

theorem ringMap_outCollar (w : Circle) :
    ringMap a b σ ((cylinder circle).outCollar (halfLineMk 0, w)) = ringPoint b (σ w) := by
  rw [ringMap, cylCoord_outCollar, mul_one, add_sub_cancel]

theorem continuous_ringMap : Continuous (ringMap a b σ) :=
  continuous_ringPoint
    (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_cylCoord.fst)))
    (σ.continuous.comp continuous_cylCoord.snd)

theorem radius_mem_uIcc (u : Icc (0 : ℝ) 1) : a + (b - a) * u ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [u.2.1, u.2.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [u.2.1, u.2.2]

theorem norm_ringMap_add (ha : 0 < a) (hb : 0 < b) (c : (cylinder circle).carrier) :
    ‖ringMap a b σ c + 9‖ = a + (b - a) * (cylCoord c).1 :=
  norm_ringPoint_add ((lt_min ha hb).le.trans (radius_mem_uIcc _).1) _

theorem injective_ringMap (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) : Injective (ringMap a b σ) :=
  fun c d e => by
    obtain ⟨e₁, e₂⟩ := ringPoint_inj ((lt_min ha hb).trans_le (radius_mem_uIcc _).1)
      ((lt_min ha hb).trans_le (radius_mem_uIcc _).1) e
    exact bijective_cylCoord.1 (Prod.ext (Subtype.ext
      (mul_left_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel e₁))) (σ.injective e₂))

/-- The ring is a planar model of the cylinder. -/
theorem isPlanarEmbedding_ringMap (ha : 0 < a) (h : a < b) :
    (cylinder circle).IsPlanarEmbedding (ringMap a b (Homeomorph.refl Circle)) := by
  have hb : 0 < b := ha.trans h
  have hd : ∀ u : ℝ, HasDerivAt (fun u => (a + (b - a) * u) / b) ((b - a) / b) u := fun u => by
    simpa using (((hasDerivAt_id u).const_mul (b - a)).const_add a).div_const b
  have := (IsCircleSystem.circle (a := -9) (by simp [Complex.conj_ofNat]) hb).isPlanarEmbedding
    (fun u => (a + (b - a) * u) / b) (by fun_prop)
    (fun u => (hd u).deriv ▸ div_pos (sub_pos.2 h) hb) (by simpa using div_pos ha hb)
    (by simp [hb.ne'])
  convert this using 1
  funext c
  simp only [ringMap, ringPoint, annuliMap, PlanarDomain.annulusMap, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hb.ne']
  rfl

theorem exists_ringMap_eq (h : a ≠ b) {z : ℂ} (hz : ‖z + 9‖ ∈ uIcc a b) :
    ∃ c, ringMap a b σ c = z := by
  obtain ⟨w, hw⟩ := exists_eq_ringPoint z
  have h₀ : b - a ≠ 0 := sub_ne_zero.2 h.symm
  have hu : (‖z + 9‖ - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
    rcases h.lt_or_gt with h' | h'
    · rw [uIcc_of_le h'.le] at hz
      exact ⟨div_nonneg (by linarith [hz.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hz.2])⟩
    · rw [uIcc_of_ge h'.le] at hz
      exact ⟨div_nonneg_of_nonpos (by linarith [hz.2]) (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith [hz.1])⟩
  obtain ⟨c, hc⟩ := bijective_cylCoord.2 (⟨_, hu⟩, σ.symm w)
  refine ⟨c, ?_⟩
  rw [ringMap, hc, σ.apply_symm_apply, mul_div_cancel₀ _ h₀, add_sub_cancel, hw]

theorem isLocalDiffeomorphAt_ringMap (ha : 0 < a) (h : a < b) {c : (cylinder circle).carrier}
    (h0 : 0 < ((cylCoord c).1 : ℝ)) (h1 : ((cylCoord c).1 : ℝ) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ (ringMap a b (Homeomorph.refl Circle)) c := by
  have hc : Continuous fun z : ℂ => ‖z + 9‖ := by fun_prop
  refine (isPlanarEmbedding_ringMap ha h).isLocalDiffeomorphAt (V := {z | ‖z + 9‖ ∈ Ioo a b})
    (isOpen_Ioo.preimage hc) (fun z hz => exists_ringMap_eq h.ne ?_) ?_
  · rw [uIcc_of_le h.le]
    exact Ioo_subset_Icc_self hz
  · change ‖ringMap a b _ c + 9‖ ∈ Ioo a b
    rw [norm_ringMap_add ha (ha.trans h)]
    constructor <;> nlinarith

/-- **The surface with the axis hole**, with a bent cylinder in the place of the capped pair of
pants, is the page. -/
theorem exists_homeomorph_bent (χ : X.carrier ≃ₜ page n)
    (hχ : ∀ w : Circle, (χ (X.outCollar (halfLineMk 0, w)) : ℂ) = ringPoint (n + 9) w) :
    ∃ h : (glue ((cylinder circle).sum X) Ribbon.bentCircle).carrier ≃ₜ page n,
      (∀ a, (h (glueL _ _ a) : ℂ) = Sum.elim
        (ringMap (n + 9) (n + 143 / 16) (Homeomorph.inv Circle)) (fun x => inset n (χ x)) a) ∧
      ∀ c : (cylinder circle).carrier, (h (glueR _ Ribbon.bentCircle c) : ℂ) =
        ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle) c := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set f := ringMap (n + 9) (n + 143 / 16) (Homeomorph.inv Circle) with hf
  set g := ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle) with hg
  have h₀ : (0 : ℝ) < n + 9 := by linarith
  have h₁ : (0 : ℝ) < n + 143 / 16 := by linarith
  have h₂ : (0 : ℝ) < n + 71 / 8 := by linarith
  have hfn : ∀ c, ‖f c + 9‖ ∈ Icc (n + 143 / 16 : ℝ) (n + 9) := fun c => by
    rw [hf, norm_ringMap_add h₀ h₁, ← uIcc_of_ge (by linarith)]
    exact radius_mem_uIcc _
  have hgn : ∀ c, ‖g c + 9‖ ∈ Icc (n + 71 / 8 : ℝ) (n + 143 / 16) := fun c => by
    rw [hg, norm_ringMap_add h₂ h₁, ← uIcc_of_le (by linarith)]
    exact radius_mem_uIcc _
  have hi : ∀ x, ‖inset n (χ x) + 9‖ ≤ n + 71 / 8 := fun x => by
    rw [norm_inset_add]
    exact (min_le_right _ _).trans (by linarith [(χ x).2.1])
  refine exists_homeomorph_of_isGluing
    (isGluing_glueL_glueR ((cylinder circle).sum X) Ribbon.bentCircle)
    (f₁ := Sum.elim f fun x => inset n (χ x)) (f₂ := g)
    (continuous_ringMap.sumElim (continuous_inset.comp (continuous_subtype_val.comp χ.continuous)))
    continuous_ringMap ?_ (injective_ringMap h₂ h₁ (by norm_num)) ?_ ?_ ?_
  · rintro (c | x) (c' | x') e
    · exact congrArg Sum.inl (injective_ringMap h₀ h₁ (by norm_num) e)
    · have e' : f c = inset n (χ x') := e
      linarith [(hfn c).1, e' ▸ hi x']
    · have e' : inset n (χ x) = f c' := e
      linarith [(hfn c').1, e' ▸ hi x]
    · exact congrArg Sum.inr (χ.injective (Subtype.ext (inset_injective e)))
  · rintro (w | w)
    · change Circle at w
      change f ((cylinder circle).outCollar (halfLineMk 0, w)) =
        g ((cylinder circle).outCollar (halfLineMk 0, (w⁻¹ : Circle)))
      rw [hf, hg, ringMap_outCollar, ringMap_outCollar]
      rfl
    · change Circle at w
      change inset n (χ (X.outCollar (halfLineMk 0, w))) =
        g ((cylinder circle).inCollar (halfLineMk 0, w))
      rw [hg, hχ, inset_ringPoint (by linarith), ringMap_inCollar]
      congr 1
      ring
  · intro a c e
    have hc : n + 71 / 8 + (n + 143 / 16 - (n + 71 / 8)) * ((cylCoord c).1 : ℝ) = ‖g c + 9‖ :=
      (norm_ringMap_add h₂ h₁ c).symm
    rcases a with d | x
    · have e' : n + 143 / 16 ≤ ‖g c + 9‖ := (hfn d).1.trans_eq (congrArg (‖· + 9‖) e)
      have hu : (cylCoord c).1 = (⟨1, by simp⟩ : Icc (0 : ℝ) 1) :=
        Subtype.ext (by linarith [(hgn c).2])
      refine ⟨Sum.inl ((cylCoord c).2⁻¹ : Circle), bijective_cylCoord.1 ?_⟩
      refine Eq.trans ?_ (cylCoord_outCollar (((cylCoord c).2⁻¹)⁻¹ : Circle)).symm
      rw [inv_inv, ← hu]
    · have e' : ‖g c + 9‖ ≤ n + 71 / 8 := (congrArg (‖· + 9‖) e).symm.trans_le (hi x)
      have hu : (cylCoord c).1 = (⟨0, by simp⟩ : Icc (0 : ℝ) 1) :=
        Subtype.ext (by linarith [(hgn c).1])
      refine ⟨Sum.inr ((cylCoord c).2 : Circle), bijective_cylCoord.1 ?_⟩
      refine Eq.trans ?_ (cylCoord_inCollar ((cylCoord c).2 : Circle)).symm
      rw [← hu]
  · refine subset_antisymm (union_subset ?_ ?_) fun z hz => ?_
    · rintro _ ⟨c | x, rfl⟩
      · exact mem_page_of_ge (le_trans (by linarith) (hfn c).1) (hfn c).2
      · exact (inset_mem_page_iff (χ x).2.1).2 (χ x).2
    · rintro _ ⟨c, rfl⟩
      exact mem_page_of_ge (by linarith [(hgn c).1]) (by linarith [(hgn c).2])
    · by_cases h₃ : ‖z + 9‖ ≤ n + 71 / 8
      · obtain ⟨p, hp, rfl⟩ := exists_inset_eq h₃
        refine Or.inl ⟨Sum.inr (χ.symm ⟨p, (inset_mem_page_iff hp).1 hz⟩), ?_⟩
        rw [Sum.elim_inr, χ.apply_symm_apply]
      by_cases h₄ : ‖z + 9‖ ≤ n + 143 / 16
      · exact Or.inr (exists_ringMap_eq (by norm_num) (by
          rw [uIcc_of_le (by linarith)]
          exact ⟨by linarith, h₄⟩))
      · obtain ⟨c, hc⟩ := exists_ringMap_eq (σ := Homeomorph.inv Circle) (a := n + 9)
          (b := n + 143 / 16) (by norm_num) (z := z) (by
            rw [uIcc_of_ge (by linarith)]
            exact ⟨by linarith, hz.1⟩)
        exact Or.inl ⟨Sum.inl c, hc⟩

variable {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}
  {e : BordismB circle (ClosedOrientedManifold.empty 1)} {κ : e.carrier → ℂ}

variable (X m e) in
/-- The surface `X` in the second leg of a pair of pants whose waist is capped. -/
def axisSurface : BordismB (circle.sum M) (ClosedOrientedManifold.empty 1) :=
  glue (glue ((cylinder circle).sum X) m) e

variable (X m e) in
/-- The cylinder of the first leg. -/
def axisLeg (c : (cylinder circle).carrier) : (axisSurface X m e).carrier :=
  glueL _ e (glueL ((cylinder circle).sum X) m (Sum.inl c))

variable (m e) in
/-- The surface `X` in the surface with the axis hole. -/
def axisPage (x : X.carrier) : (axisSurface X m e).carrier :=
  glueL _ e (glueL ((cylinder circle).sum X) m (Sum.inr x))

variable (m e) in
/-- A diffeomorphism of `X` on the surface with the axis hole. -/
def axisDiffeo (L : CollarDiffeo X X) : CollarDiffeo (axisSurface X m e) (axisSurface X m e) :=
  glueDiffeo (glueDiffeo ((CollarDiffeo.refl (cylinder circle)).sum L) (CollarDiffeo.refl m))
    (CollarDiffeo.refl e)

theorem axisDiffeo_leg (L : CollarDiffeo X X) (c : (cylinder circle).carrier) :
    axisDiffeo m e L (axisLeg X m e c) = axisLeg X m e c :=
  (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _))

theorem axisDiffeo_page (L : CollarDiffeo X X) (x : X.carrier) :
    axisDiffeo m e L (axisPage m e x) = axisPage m e (L x) :=
  (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _))

theorem axisSurface_inCollar (y : (circle.sum M).carrier) :
    (axisSurface X m e).inCollar (halfLineMk 0, y) = glueL (glue ((cylinder circle).sum X) m) e
      (glueL ((cylinder circle).sum X) m (((cylinder circle).sum X).inCollar (halfLineMk 0, y))) :=
  ((isGluing_glueL_glueR (glue ((cylinder circle).sum X) m) e).inCollar_zero y).symm.trans
    (congrArg _ ((isGluing_glueL_glueR ((cylinder circle).sum X) m).inCollar_zero y).symm)

theorem axisSurface_inCollar_inl (w : Circle) :
    (axisSurface X m e).inCollar (halfLineMk 0, Sum.inl w) =
      axisLeg X m e ((cylinder circle).inCollar (halfLineMk 0, w)) :=
  axisSurface_inCollar (Sum.inl w)

theorem axisSurface_inCollar_inr (y : M.carrier) :
    (axisSurface X m e).inCollar (halfLineMk 0, Sum.inr y) =
      axisPage m e (X.inCollar (halfLineMk 0, y)) :=
  axisSurface_inCollar (Sum.inr y)

/-- The inclusion of `X` is an orientation-preserving local diffeomorphism off the outgoing
circle. -/
theorem isLocalDiffeomorphAt_axisPage {x : X.carrier}
    (hx : x ∉ X.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ (axisPage m e) x ∧
      X.orientation.PreservesAt (axisSurface X m e).orientation (axisPage m e) x := by
  have g₁ := isGluing_glueL_glueR ((cylinder circle).sum X) m
  have g₂ := isGluing_glueL_glueR (glue ((cylinder circle).sum X) m) e
  have hx' : (Sum.inr x : ((cylinder circle).sum X).carrier) ∉
      ((cylinder circle).sum X).outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨⟨t, y | y⟩, ht, h⟩
    · exact nomatch h
    · exact hx ⟨(t, y), ht, Sum.inr_injective h⟩
  have h₀ := g₁.left_not_mem_outSeam (Sum.inr x)
  have l₀ : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞
      (Sum.inr : X.carrier → ((cylinder circle).sum X).carrier) x := isLocalDiffeomorphAt_inr x
  have l₁ := l₀.comp _ _ (g₁.isLocalDiffeomorphAt_left _ hx')
  have l₂ := l₁.comp _ _ (g₂.isLocalDiffeomorphAt_left _ h₀)
  have p₁ : X.orientation.PreservesAt (glue ((cylinder circle).sum X) m).orientation
      (glueL ((cylinder circle).sum X) m ∘ Sum.inr) x :=
    (g₁.preservesAt_left _ hx').comp
      (Manifold.Orientation.preserves_inr (cylinder circle).orientation X.orientation x)
      ((g₁.isLocalDiffeomorphAt_left _ hx').mdifferentiableAt (by simp))
      (l₀.mdifferentiableAt (by simp))
  exact ⟨l₂, Manifold.Orientation.PreservesAt.comp
    (f := glueL ((cylinder circle).sum X) m ∘ Sum.inr) (g₂.preservesAt_left _ h₀) p₁
    ((g₂.isLocalDiffeomorphAt_left _ h₀).mdifferentiableAt (by simp))
    (l₁.mdifferentiableAt (by simp))⟩

/-- The pair of pants with the cap is a bent cylinder. -/
theorem exists_bentDiffeo (hm : IsStandardPants m ι) (he : IsStandardDisc e.reverse κ) :
    ∃ D : CollarDiffeo (axisSurface X m e) (glue ((cylinder circle).sum X) Ribbon.bentCircle),
      (∀ c, D (axisLeg X m e c) = glueL _ Ribbon.bentCircle (Sum.inl c)) ∧
      (∀ x, D (axisPage m e x) = glueL _ Ribbon.bentCircle (Sum.inr x)) ∧
      ∀ s, (∃ c, s = axisLeg X m e c) ∨ (∃ x, s = axisPage m e x) ∨
        ((∃ c : (cylinder circle).carrier, D s = glueR _ Ribbon.bentCircle c) ∧
          ∀ L, axisDiffeo m e L s = s) := by
  obtain ⟨r⟩ := Ribbon.nonempty_homeomorph_glue_cap_annulus hm he
  obtain ⟨ψ, hψ, hin, hout⟩ :=
    equiv_of_homeomorph_annulus (glue m e) Ribbon.bentCircle r Ribbon.homeomorphBentCircle
  let Φ : CollarDiffeo (glue m e) Ribbon.bentCircle := ⟨ψ, hψ, hin, hout⟩
  let C := (cylinder circle).sum X
  have hl : ∀ a, glueDiffeo (CollarDiffeo.refl C) Φ (assocDiffeo C m e (glueL _ e (glueL C m a))) =
      glueL C Ribbon.bentCircle a := fun a => by
    rw [assocDiffeo_left, glueDiffeo_glueL]
    rfl
  refine ⟨(assocDiffeo C m e).trans (glueDiffeo (CollarDiffeo.refl C) Φ), fun c => hl (Sum.inl c),
    fun x => hl (Sum.inr x), fun s => ?_⟩
  rcases glue_cases (glue C m) e s with ⟨t, rfl⟩ | ⟨z, rfl⟩
  · rcases glue_cases C m t with ⟨c | x, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (Or.inl ⟨x, rfl⟩)
    · refine Or.inr (Or.inr ⟨⟨Φ (glueL m e z), ?_⟩, fun L =>
        (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueR _ _ _))⟩)
      change glueDiffeo (CollarDiffeo.refl C) Φ (assocDiffeo C m e _) = _
      rw [assocDiffeo_middle, glueDiffeo_glueR]
  · refine Or.inr (Or.inr ⟨⟨Φ (glueR m e z), ?_⟩, fun L => glueDiffeo_glueR _ _ _⟩)
    change glueDiffeo (CollarDiffeo.refl C) Φ (assocDiffeo C m e _) = _
    rw [assocDiffeo_right, glueDiffeo_glueR]

/-- Between the bent cylinder and the page there are points at which the homeomorphism is smooth and
preserves orientation. -/
theorem exists_smooth_bent
    {h : (glue ((cylinder circle).sum X) Ribbon.bentCircle).carrier ≃ₜ page n}
    (hh : ∀ c : (cylinder circle).carrier, (h (glueR _ Ribbon.bentCircle c) : ℂ) =
      ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle) c) :
    ∃ s, (∀ a, s ≠ glueL _ Ribbon.bentCircle a) ∧
      ‖(h s : ℂ) + 9‖ ∈ Ioo (n + 71 / 8 : ℝ) (n + 143 / 16) ∧
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ (fun s => (h s : ℂ)) s ∧
      (glue ((cylinder circle).sum X) Ribbon.bentCircle).orientation.PreservesAt
        PlanarDomain.planeOrientation (fun s => (h s : ℂ)) s := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨c, hc⟩ := bijective_cylCoord.2 (⟨1 / 2, by norm_num⟩, 1)
  have hu : ((cylCoord c).1 : ℝ) = 1 / 2 := by rw [hc]
  have g := isGluing_glueL_glueR ((cylinder circle).sum X) Ribbon.bentCircle
  have hc' : ∀ y, c ≠ Ribbon.bentCircle.inCollar (halfLineMk 0, y) := by
    rintro (w | w) e
    · change Circle at w
      have e' : c = (cylinder circle).outCollar (halfLineMk 0, (w⁻¹ : Circle)) := e
      rw [e', cylCoord_outCollar] at hu
      norm_num at hu
    · change Circle at w
      have e' : c = (cylinder circle).inCollar (halfLineMk 0, w) := e
      rw [e', cylCoord_inCollar] at hu
      norm_num at hu
  have hcb : c ∉ Ribbon.bentCircle.inCollar '' {p | p.1.1 0 = 0} := fun h' => by
    obtain ⟨y, hy⟩ := (mem_image_halfLine_zero_iff Ribbon.bentCircle.inCollar c).1 h'
    exact hc' y hy
  have e : ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle) =
      (fun s => (h s : ℂ)) ∘ glueR _ Ribbon.bentCircle := funext fun c => (hh c).symm
  have hl : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞
      ((fun s => (h s : ℂ)) ∘ glueR ((cylinder circle).sum X) Ribbon.bentCircle) c :=
    e ▸ isLocalDiffeomorphAt_ringMap (by linarith) (by linarith) (by rw [hu]; norm_num)
      (by rw [hu]; norm_num)
  have ho : Ribbon.bentCircle.orientation.PreservesAt PlanarDomain.planeOrientation
      (ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle)) c :=
    (isPlanarEmbedding_ringMap (by linarith) (by linarith)).preserves c
  have hd := isLocalDiffeomorphAt_of_comp_right (g.isLocalDiffeomorphAt_right c hcb) hl
  refine ⟨glueR _ Ribbon.bentCircle c, fun a e => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := (g.eq_iff _ _).1 e.symm
    exact hc' y hy
  · rw [hh, norm_ringMap_add (by linarith) (by linarith), hu]
    constructor <;> linarith
  · exact hd
  · exact (g.preservesAt_right c hcb).of_comp_right (e ▸ ho) (hd.mdifferentiableAt (by simp))
      ((g.isLocalDiffeomorphAt_right c hcb).mdifferentiableAt (by simp))

/-- A map of the page which is the identity near the outer circle commutes with the inset. -/
theorem inset_comm {χ : X.carrier ≃ₜ page n} {L : CollarDiffeo X X} {φ : ℂ → ℂ}
    (hφ : ∀ p, n + 35 / 4 ≤ ‖p + 9‖ → φ p = p) (hL : ∀ x, (χ (L x) : ℂ) = φ (χ x))
    (x : X.carrier) : inset n (χ (L x)) = φ (inset n (χ x)) := by
  rcases le_total (n + 35 / 4 : ℝ) ‖(χ x : ℂ) + 9‖ with h | h
  · rw [hL, hφ _ h, hφ]
    rw [norm_inset_add]
    exact le_min h (by linarith)
  · rw [inset_of_le h, ← hL, inset_of_le]
    by_contra h'
    have e : L (L x) = L x := χ.injective (Subtype.ext ((hL _).trans (hφ _ (not_le.1 h').le)))
    rw [L.toDiffeomorph.injective e] at h'
    exact h' h

/-- **The hole of the axis**: a page `χ` of the surface `X` gives a page `h` of the surface with the
axis hole.  The first incoming circle is the outer circle, the other ones are those of `χ`, a
diffeomorphism of `X` which is the identity near the outer circle is the same map of the page, and
in the ring about the page there is a point at which `h` is a chart. -/
theorem exists_axis (χ : X.carrier ≃ₜ page n)
    (hχ : ∀ w : Circle, (χ (X.outCollar (halfLineMk 0, w)) : ℂ) = ringPoint (n + 9) w)
    (hin : ∀ x, (∃ k : Fin n, ‖(χ x : ℂ) - k.val‖ = 1 / 20) ↔
      ∃ y, x = X.inCollar (halfLineMk 0, y))
    (hm : IsStandardPants m ι) (he : IsStandardDisc e.reverse κ) :
    ∃ h : (axisSurface X m e).carrier ≃ₜ page n,
      (∀ w : Circle, (h ((axisSurface X m e).inCollar (halfLineMk 0, Sum.inl w)) : ℂ) =
        ringPoint (n + 9) w⁻¹) ∧
      (∀ y, h ((axisSurface X m e).inCollar (halfLineMk 0, Sum.inr y)) =
        χ (X.inCollar (halfLineMk 0, y))) ∧
      (∀ s, (h s : ℂ) ∉ pageInterior n →
        ∃ y, s = (axisSurface X m e).inCollar (halfLineMk 0, y)) ∧
      (∀ (L : CollarDiffeo X X) (φ : ℂ → ℂ), (∀ p, n + 35 / 4 ≤ ‖p + 9‖ → φ p = p) →
        (∀ x, (χ (L x) : ℂ) = φ (χ x)) → ∀ s, (h (axisDiffeo m e L s) : ℂ) = φ (h s)) ∧
      (∃ p ∉ range (axisSurface X m e).inCollar, ‖(h p : ℂ) + 9‖ ∈ Ioo (n + 71 / 8 : ℝ) (n + 9) ∧
        IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ (fun s => (h s : ℂ)) p ∧
        (axisSurface X m e).orientation.PreservesAt PlanarDomain.planeOrientation
          (fun s => (h s : ℂ)) p) ∧
      ∀ x, ‖(χ x : ℂ) + 9‖ < n + 35 / 4 →
        MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) (fun x => (χ x : ℂ)) x →
        X.orientation.PreservesAt PlanarDomain.planeOrientation (fun x => (χ x : ℂ)) x →
        MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) (fun s => (h s : ℂ)) (h.symm (χ x)) ∧
        (axisSurface X m e).orientation.PreservesAt PlanarDomain.planeOrientation
          (fun s => (h s : ℂ)) (h.symm (χ x)) := by
  obtain ⟨h₀, i₁, i₂⟩ := exists_homeomorph_bent χ hχ
  obtain ⟨D, d₁, d₂, d₃⟩ := exists_bentDiffeo (X := X) hm he
  set h := D.toDiffeomorph.toHomeomorph.trans h₀ with hh
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h₁ : ∀ c, (h (axisLeg X m e c) : ℂ) =
      ringMap (n + 9) (n + 143 / 16) (Homeomorph.inv Circle) c := fun c =>
    (congrArg (fun s => (h₀ s : ℂ)) (d₁ c)).trans (i₁ (Sum.inl c))
  have h₂ : ∀ x, (h (axisPage m e x) : ℂ) = inset n (χ x) := fun x =>
    (congrArg (fun s => (h₀ s : ℂ)) (d₂ x)).trans (i₁ (Sum.inr x))
  have h₃ : ∀ s, (∃ c, s = axisLeg X m e c) ∨ (∃ x, s = axisPage m e x) ∨
      ((‖(h s : ℂ) + 9‖ ∈ Icc (n + 71 / 8 : ℝ) (n + 143 / 16)) ∧
        ∀ L, axisDiffeo m e L s = s) := fun s =>
    (d₃ s).imp_right (Or.imp_right fun ⟨⟨c, hc⟩, hL⟩ => ⟨by
      have e₁ : (h s : ℂ) = ringMap (n + 71 / 8) (n + 143 / 16) (Homeomorph.refl Circle) c :=
        (congrArg (fun s => (h₀ s : ℂ)) hc).trans (i₂ c)
      rw [e₁, norm_ringMap_add (by linarith) (by linarith), ← uIcc_of_le (by linarith)]
      exact radius_mem_uIcc _, hL⟩)
  have hu : ∀ c, ‖(h (axisLeg X m e c) : ℂ) + 9‖ =
      n + 9 + (n + 143 / 16 - (n + 9)) * (cylCoord c).1 := fun c => by
    rw [h₁, norm_ringMap_add (by linarith) (by linarith)]
  have key : ∀ {p : ℂ}, n + 71 / 8 ≤ ‖p + 9‖ → ‖p + 9‖ < n + 9 → p ∈ pageInterior n :=
    fun h₄ h₅ => ⟨h₅, fun k => lt_trans (by norm_num) (lt_norm_sub_slot (by linarith) k)⟩
  refine ⟨h, fun w => ?_, fun y => ?_, fun s hs => ?_, fun L φ hφ hL s => ?_, ?_,
    fun x hx hd ho => ?_⟩
  · rw [axisSurface_inCollar_inl, h₁, ringMap_inCollar]
    rfl
  · obtain ⟨k, hk⟩ := (hin _).2 ⟨y, rfl⟩
    rw [axisSurface_inCollar_inr, Subtype.ext_iff, h₂, inset_of_near (hk.trans_le (by norm_num))]
  · rcases h₃ s with ⟨c, rfl⟩ | ⟨x, rfl⟩ | ⟨h₄, -⟩
    · have e₂ := not_lt.1 fun h' => hs (key (by rw [hu]; linarith [(cylCoord c).1.2.2]) h')
      rw [hu] at e₂
      have e₃ : (cylCoord c).1 = (⟨0, by simp⟩ : Icc (0 : ℝ) 1) :=
        Subtype.ext (le_antisymm (by linarith) (cylCoord c).1.2.1)
      refine ⟨Sum.inl (cylCoord c).2, ?_⟩
      rw [axisSurface_inCollar_inl]
      refine congrArg _ (bijective_cylCoord.1 ?_)
      rw [cylCoord_inCollar, ← e₃]
    · have e₂ : ‖inset n (χ x) + 9‖ < n + 9 := by
        rw [norm_inset_add]
        exact (min_le_right _ _).trans_lt (by linarith [(χ x).2.1])
      rw [h₂] at hs
      obtain ⟨k, hk⟩ := not_forall.1 fun h' => hs ⟨e₂, h'⟩
      rw [not_lt] at hk
      rw [inset_eq_of_near (hk.trans (by norm_num))] at hk
      obtain ⟨y, rfl⟩ := (hin x).1 ⟨k, hk.antisymm ((χ x).2.2 k)⟩
      exact ⟨Sum.inr y, (axisSurface_inCollar_inr y).symm⟩
    · exact absurd (key h₄.1 (by linarith [h₄.2])) hs
  · rcases h₃ s with ⟨c, rfl⟩ | ⟨x, rfl⟩ | ⟨h₄, h₅⟩
    · rw [axisDiffeo_leg, hφ]
      rw [hu]
      linarith [(cylCoord c).1.2.2]
    · rw [axisDiffeo_page, h₂, h₂, inset_comm hφ hL]
    · rw [h₅, hφ _ (by linarith [h₄.1])]
  · obtain ⟨s, hs, hn, hd, ho⟩ := exists_smooth_bent i₂
    obtain ⟨p, rfl⟩ := D.toDiffeomorph.surjective s
    refine ⟨p, ?_, ⟨hn.1, hn.2.trans (by linarith)⟩, IsLocalDiffeomorphAt.comp _ _
      (D.toDiffeomorph.isLocalDiffeomorph p) hd, ho.comp (D.preserves p)
        (hd.mdifferentiableAt (by simp)) (D.toDiffeomorph.mdifferentiable (by simp) p)⟩
    rintro ⟨⟨t, w | y⟩, rfl⟩
    · exact hs _ (d₁ ((cylinder circle).inCollar (t, w)))
    · exact hs _ (d₂ (X.inCollar (t, y)))
  · have e₁ : h.symm (χ x) = axisPage m e x := by
      rw [Homeomorph.symm_apply_eq, Subtype.ext_iff, h₂, inset_of_le hx.le]
    have hX : x ∉ X.outCollar '' {p | p.1.1 0 = 0} := by
      intro hx'
      obtain ⟨w, rfl⟩ := (mem_image_halfLine_zero_iff X.outCollar x).1 hx'
      have e₂ := (congrArg (‖· + 9‖) (hχ w)).trans (norm_ringPoint_add (by linarith) w)
      exact absurd (e₂.symm.trans_lt hx) (by linarith)
    obtain ⟨l, p⟩ := isLocalDiffeomorphAt_axisPage (m := m) (e := e) hX
    have ev : (fun x => (χ x : ℂ)) =ᶠ[𝓝 x] (fun s => (h s : ℂ)) ∘ axisPage m e := by
      have hc : Continuous fun x => ‖(χ x : ℂ) + 9‖ := by fun_prop
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact ((h₂ y).trans (inset_of_le hy.le)).symm
    have hi := l.localInverse_left_inv l.localInverse_mem_target
    have hc := l.localInverse_mdifferentiableAt (by simp)
    have ev' : (fun s => (h s : ℂ)) =ᶠ[𝓝 (axisPage m e x)]
        (fun x => (χ x : ℂ)) ∘ l.localInverse := by
      filter_upwards [l.localInverse_eventuallyEq_right,
        hc.continuousAt.eventually (p := fun y => (χ y : ℂ) = h (axisPage m e y)) (hi.symm ▸ ev)]
        with s hs hs'
      exact (congrArg (fun s => (h s : ℂ)) hs).symm.trans hs'.symm
    have hl := (MDifferentiableAt.comp _ (g := fun x => (χ x : ℂ)) (hi.symm ▸ hd)
      hc).congr_of_eventuallyEq ev'
    rw [e₁]
    exact ⟨hl, p.of_comp_right (ho.congr_of_eventuallyEq ev) hl (l.mdifferentiableAt (by simp))⟩

end Bent

/-! ### The page of the product -/

section Product

open CategoryTheory Bicategory ReshetikhinTuraev.BookValue

/-- The monodromy of a framed pure braid is the identity near the outer circle of the page. -/
theorem framedMonodromy_of_ge (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) {p : ℂ}
    (h : n + 35 / 4 ≤ ‖p + 9‖) : framedMonodromy w κ p = p := by
  rw [framedMonodromy, holeTurn_of_far κ fun k =>
    le_trans (by norm_num) (lt_norm_sub_slot h k).le, monodromy, turn_of_notMem_box]
  intro hb
  refine h.not_gt (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have him : p.im ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hb.2.2.le
  simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
  nlinarith [hb.1, hb.2.1]

variable {I : BuildInput}

variable (I) in
/-- The surface of the product of `k` factors of the circle. -/
abbrev productSurface (k : ℕ) : BordismB (power I.data k).as circle :=
  product I.data k

variable (I) in
/-- The surface of the product of `k + 1` factors of the circle, with a capped waist. -/
abbrev cappedSurface (k : ℕ) :
    BordismB (power I.data (k + 1)).as (ClosedOrientedManifold.empty 1) :=
  glue (productSurface I (k + 1)) I.data.counit

/-- **The product with a capped waist is a page**: a page `χ` of the product of `k` factors gives a
page `ξ` of the product of `k + 1` factors with a capped waist, and the monodromies of the two pages
are the same. -/
theorem exists_page (hI : I.IsCircleInput) {k : ℕ} (χ : (productSurface I k).carrier ≃ₜ page n)
    (hχ : ∀ w : Circle, (χ ((productSurface I k).outCollar (halfLineMk 0, w)) : ℂ) =
      ringPoint (n + 9) w)
    (hin : ∀ x, (∃ j : Fin n, ‖(χ x : ℂ) - j.val‖ = 1 / 20) ↔
      ∃ y, x = (productSurface I k).inCollar (halfLineMk 0, y)) :
    ∃ ξ : (cappedSurface I k).carrier → ℂ, Continuous ξ ∧ Injective ξ ∧ range ξ = page n ∧
      (∀ p, ξ p ∈ pageInterior n ↔ ∀ x, (cappedSurface I k).inCollar (halfLineMk 0, x) ≠ p) ∧
      (∃ p ∉ range (cappedSurface I k).inCollar, (∀ j : Fin n, 1 / 12 < ‖ξ p - j.val‖) ∧
        (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ ξ q) ∧
        (cappedSurface I k).orientation.PreservesAt PlanarDomain.planeOrientation ξ p) ∧
      (∀ x, ‖(χ x : ℂ) + 9‖ < n + 35 / 4 →
        MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) (fun x => (χ x : ℂ)) x →
        (productSurface I k).orientation.PreservesAt PlanarDomain.planeOrientation
          (fun x => (χ x : ℂ)) x →
        ∃ p, ξ p = χ x ∧ MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ξ p ∧
          (cappedSurface I k).orientation.PreservesAt PlanarDomain.planeOrientation ξ p) ∧
      ∀ (b : product I.data k ≅ product I.data k)
        (L : CollarDiffeo (productSurface I k) (productSurface I k))
        (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ), b.hom = Class.ofDiffeo L →
        (∀ x, (χ (L x) : ℂ) = framedMonodromy w κ (χ x)) →
        ∃ L' : CollarDiffeo (productSurface I (k + 1)) (productSurface I (k + 1)),
          (lift I.data b).hom = Class.ofDiffeo L' ∧
          ∀ p, ξ (glueDiffeo L' (CollarDiffeo.refl I.data.counit) p) =
            framedMonodromy w κ (ξ p) := by
  obtain ⟨-, -, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, D, κ₀, hD, hDD, hκκ⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hDD
  have hD' : IsStandardDisc (BordismB.reverse (BordismB.reverse I.unit)) κ₀ :=
    cast (by congr 1; exact (BordismB.reverse_reverse I.unit).symm) hD
  obtain ⟨h, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_axis χ hχ hin hW hD'
  refine ⟨fun s => h s, continuous_subtype_val.comp h.continuous,
    Subtype.val_injective.comp h.injective, ?_, fun p => ?_, ?_, fun x hx hd ho =>
      ⟨_, congrArg Subtype.val (h.apply_symm_apply (χ x)), h₆ x hx hd ho⟩, fun b L w κ hb hL =>
      ⟨glueDiffeo ((CollarDiffeo.refl (cylinder circle)).sum L) (CollarDiffeo.refl I.mul), ?_,
        h₄ L _ (fun p => framedMonodromy_of_ge w κ) hL⟩⟩
  · exact (h.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · refine ⟨?_, fun hp => by_contra fun h' => ?_⟩
    · rintro hp (w | y) rfl
      · exact ((norm_ringPoint_add (by positivity) w⁻¹).symm.trans
          (congrArg (‖· + 9‖) (h₁ w)).symm).not_gt hp.1
      · obtain ⟨j, hj⟩ := (hin _).2 ⟨y, rfl⟩
        exact ((congrArg (fun z : page n => ‖(z : ℂ) - j.val‖) (h₂ y)).trans hj).not_gt (hp.2 j)
    · obtain ⟨y, rfl⟩ := h₃ p h'
      exact hp y rfl
  · obtain ⟨p, hp, hn, ⟨Φ, hΦ, e⟩, ho⟩ := h₅
    refine ⟨p, hp, fun j => lt_trans (by norm_num) (lt_norm_sub_slot (by linarith [hn.1]) j), ?_,
      ho⟩
    filter_upwards [Φ.open_source.mem_nhds hΦ] with q hq
    exact (Φ.contMDiffOn_toFun.congr e).contMDiffAt (Φ.open_source.mem_nhds hq)
  · exact (congrArg₂ Class.hglue ((congrArg₂ Class.sum (Class.ofDiffeo_refl (cylinder circle)).symm
      hb).trans (Class.sum_ofDiffeo _ _)) (Class.ofDiffeo_refl I.mul).symm).trans
      (Class.hglue_ofDiffeo _ _)

end Product

end FurtherProofs.PlanarBook
