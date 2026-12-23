/-
Tests for links of a marked surface.
-/
import Canon.Skein.MarkedLink
import Canon.Skein.MarkedLink.Witnesses.MobiusBand
import Canon.Lemmas.Skein.HalfTwistBand
import Canon.Lemmas.Skein.TangleStack
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for links of a marked surface

The surface of the examples is the closed half-plane `EuclideanHalfSpace 2`, the points `(x, y)`
of the plane with `x ≥ 0`, with marked points on its boundary line `x = 0`.  The example link is
a semicircular band joining the marked points `(0, -1)` and `(0, 1)`; the example of a band
which is not allowed is the same band with a half twist.  Both are written out below
(`semicircle`, `halfTwist`), as are the semicircular band turned about its core by a variable
angle (`turned`), a band with a curl (`curl`), the same band pressed down to one height
(`flatCurl`), the semicircular band moved into the interior of the half-plane (`inner`) and the
sets of marked points (`twoPoints`, `threePoints`, `fourPoints`).

* Examples: the empty link; every framed link of the thickened surface; the semicircular band.
* Non-examples: the semicircular band when no point, or only one of its two end points, is
  marked; the band with tilted ends; the band when a third marked point lies under one of its
  ends; the half-twisted band, which meets every other requirement, and the set it sweeps out,
  whatever the parametrisation; two bands at the same height which meet; the band moved into
  the interior of the half-plane, whose ends are not on the boundary; the band with a curl
  pressed down to one height, which meets itself.
* Without marked points the links are exactly the framed links of the thickened surface,
  their isotopies are the isotopies of bands of framed links, and their isotopy classes are
  the isotopy classes of framed links; marked points in the interior of the surface play no
  role; only the order of the heights matters, and every link is isotopic to one with heights
  in `(0, 1)`.
* Flat and untwisted bands: the semicircular band is flat, hence untwisted; no rectangle with
  the ends of the half-twisted band is flat; an untwisted band is embedded; over a Möbius band a
  half-twisted band can have the ends of a flat one, and is not untwisted.
* Stacking: the union of two disjoint links is a link, and two links can be stacked, the first
  at negative heights and the second, on top of it, at positive heights; stacking is compatible
  with isotopy, so it defines a product on the isotopy classes, with the class of the empty
  link as unit; up to isotopy the stack is the union of the two links placed in `F × (0, 1/2)`
  and in `F × (1/2, 1)`, which is the product of the source.
* Heights over a marked point: two components may end over the same marked point, at different
  heights; along a family of links two ends over the same marked point keep the order of their
  heights; two semicircular bands ending over the same marked point give isotopic links, and
  links with the same isotopy class, exactly when they arrive there in the same order; hence
  their stacks in the two orders have different classes: the product is not commutative.
* Turned bands: the semicircular band turned by an angle which vanishes at both ends is a link,
  isotopic to the semicircular band, although it is not flat when it is upright somewhere; the
  half-twisted band is the band turned by the angle `π t`.
* A band with a curl (`curl`): a component with end points may cross itself over the surface;
  a flat band projects to the surface by an immersion, which need not be injective.
* Isotopy: a link is isotopic to itself, isotopy is symmetric, raising the semicircular band is
  an isotopy, no isotopy joins the empty link to a nonempty one, and isotopic links end at the
  same marked points, as do links with the same isotopy class; two semicircular bands ending
  at different marked points are not isotopic and have different classes.
-/

namespace Skein.MarkedLinkSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F] (B : Set F)

/-- A family of closed bands, with no rectangle, parametrises a link of any marked surface. -/
theorem isMarkedLinkParam_of_isBandFamily {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    IsMarkedLinkParam I B c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) :=
  ⟨isBandSystem_elim0_right hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- The empty set is a link of any marked surface. -/
theorem isMarkedLink_empty : IsMarkedLink I B (∅ : Set (F × ℝ)) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, isMarkedLinkParam_of_isBandFamily I B isBandFamily_elim0, by
    rw [bandSystemSet_elim0_right, bandSet_elim0]⟩

/-- Every framed link of the thickened surface is a link of the marked surface, whatever the
marked points. -/
theorem isMarkedLink_framedLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    IsMarkedLink I B (K : Set (F × ℝ)) := by
  obtain ⟨n, c, hc, hK⟩ := K.exists_bands
  exact ⟨n, 0, c, Fin.elim0, isMarkedLinkParam_of_isBandFamily I B hc, by
    rw [bandSystemSet_elim0_right]; exact hK⟩

/-- Without marked points a link has no component with end points. -/
theorem eq_zero_of_isMarkedLinkParam_empty {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I (∅ : Set F) c a) : m = 0 := by
  by_contra hm
  obtain ⟨p, hp, -⟩ := h.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ 0 (by simp)
  exact hp.2.2

/-- Without marked points the links of the marked surface are exactly the framed links of the
thickened surface. -/
theorem isMarkedLink_empty_iff_framedLink [T2Space F] [IsManifold I ∞ F] {L : Set (F × ℝ)} :
    IsMarkedLink I (∅ : Set F) L ↔
      ∃ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (K : Set (F × ℝ)) = L := by
  constructor
  · rintro ⟨n, m, c, a, h, rfl⟩
    obtain rfl := eq_zero_of_isMarkedLinkParam_empty I h
    obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
    exact ⟨⟨bandSet c, n, c, h.1.1, rfl⟩, (bandSystemSet_elim0_right c).symm⟩
  · rintro ⟨K, rfl⟩
    exact isMarkedLink_framedLink I ∅ K

/-- Without marked points, two links of the marked surface are joined by an isotopy exactly
when the framed links of the thickened surface with the same points are joined by an isotopy of
bands. -/
theorem isotopic_iff_bandIsotopic {L L' : MarkedLink I (∅ : Set F)}
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : (K : Set (F × ℝ)) = L.1)
    (h' : (K' : Set (F × ℝ)) = L'.1) : L.IsotopicB L' ↔ K.BandIsotopic K' := by
  constructor
  · rintro ⟨n, m, c, a, hsm, hu, h0, h1⟩
    obtain rfl := eq_zero_of_isMarkedLinkParam_empty I (hu 0 ⟨le_rfl, zero_le_one⟩)
    have ha : ∀ u, a u = Fin.elim0 := fun u => funext fun j => j.elim0
    refine ⟨n, c, hsm.1, fun u hu' => (hu u hu').1.1, ?_, ?_⟩
    · rw [h, h0, ha 0, bandSystemSet_elim0_right]
    · rw [h', h1, ha 1, bandSystemSet_elim0_right]
  · rintro ⟨n, c, hsm, hfam, h0, h1⟩
    refine ⟨n, 0, c, fun _ => Fin.elim0, ⟨hsm, fun j => j.elim0⟩,
      fun u hu => isMarkedLinkParam_of_isBandFamily I ∅ (hfam u hu), ?_, ?_⟩
    · rw [bandSystemSet_elim0_right, ← h]
      exact h0
    · rw [bandSystemSet_elim0_right, ← h']
      exact h1

/-- Without marked points, the isotopy classes of links of the marked surface are the isotopy
classes of framed links of the thickened surface: the class of a link corresponds to the class
of the framed link with the same points. -/
theorem exists_equiv_linkClass [T2Space F] [IsManifold I ∞ F] :
    ∃ e : MarkedLinkClass I (∅ : Set F) ≃ LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      ∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          e (MarkedLinkClass.mk L) =
            Quotient.mk (FramedLink.isotopySetoid (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) K := by
  -- the framed link with the points of a link, and the link with the points of a framed link
  let toK : MarkedLink I (∅ : Set F) → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := fun L =>
    ⟨L.1, by
      obtain ⟨n, m, c, a, hP, hL⟩ := L.2
      obtain rfl := eq_zero_of_isMarkedLinkParam_empty I hP
      obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
      exact ⟨n, c, hP.1.1, by rw [hL, bandSystemSet_elim0_right]⟩⟩
  let toL : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → MarkedLink I (∅ : Set F) := fun K =>
    ⟨K, isMarkedLink_framedLink I ∅ K⟩
  have hK : ∀ K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), K.IsotopicB K' →
      @Eq (MarkedLinkClass I (∅ : Set F)) (Quot.mk _ (toL K)) (Quot.mk _ (toL K')) := by
    intro K K' hKK'
    induction hKK' with
    | rel K K' h => exact Quot.sound ((isotopic_iff_bandIsotopic I rfl rfl).2 h)
    | refl K => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨⟨Quot.lift (fun L => Quotient.mk _ (toK L)) fun L L' hLL' =>
      Quotient.sound (Relation.EqvGen.rel _ _ ((isotopic_iff_bandIsotopic I rfl rfl).1 hLL')),
    Quotient.lift (fun K => Quot.mk _ (toL K)) hK, ?_, ?_⟩, fun L K h => ?_⟩
  · intro x
    induction x using Quot.ind with | _ L => rfl
  · intro x
    induction x using Quotient.ind with | _ K => rfl
  · show Quotient.mk _ (toK L) = Quotient.mk _ K
    rw [show toK L = K from FramedLink.ext h.symm]

/-- A link is isotopic to itself. -/
theorem isotopic_refl (L : MarkedLink I B) : L.IsotopicB L := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  exact ⟨n, m, fun _ => c, fun _ => a, isSmoothBandDeformation_const h.1.1.1 h.1.2.1,
    fun _ _ => h, hL, hL⟩

/-- Isotopy of links is symmetric. -/
theorem isotopic_symm {L L' : MarkedLink I B} (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨n, m, c, a, hsm, hu, h0, h1⟩ := h
  refine ⟨n, m, fun u => c (1 - u), fun u => a (1 - u), isSmoothBandDeformation_reverse hsm,
    fun u hu' => hu (1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩, ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- A link isotopic to the empty link is empty, and conversely. -/
theorem eq_empty_iff_of_isotopic {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    L.1 = ∅ ↔ L'.1 = ∅ := by
  obtain ⟨n, m, c, a, -, -, h0, h1⟩ := h
  rw [h0, h1, bandSystemSet_eq_empty_iff, bandSystemSet_eq_empty_iff]

/-- The class of the empty link contains only the empty link. -/
theorem eq_empty_of_class_eq_empty (L : MarkedLink I B)
    (h : MarkedLinkClass.mk L = MarkedLinkClass.mk ⟨∅, isMarkedLink_empty I B⟩) :
    L.1 = ∅ := by
  have key : ∀ x y : MarkedLink I B, x.IsotopicB y → (x.1 = ∅) = (y.1 = ∅) :=
    fun x y hxy => propext (eq_empty_iff_of_isotopic I B hxy)
  have := congrArg (Quot.lift (fun x : MarkedLink I B => x.1 = ∅) key) h
  exact this.mpr rfl

/-- Marked points in the interior of the surface play no role: only the marked points on the
boundary matter, as in the source, where the marked points lie on the boundary. -/
theorem isMarkedLinkParam_inter_boundary_iff {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} :
    IsMarkedLinkParam I (B ∩ I.boundary F) c a ↔ IsMarkedLinkParam I B c a := by
  have key : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a → ∀ (j : Fin m) (t : ℝ),
      t ∈ ({0, 1} : Set ℝ) → ∀ p : ℝ × ℝ,
      (p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 ∈ B ∩ I.boundary F) ↔
        (p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 ∈ B) := by
    intro h j t ht p
    constructor
    · rintro ⟨hp, hpt, hB⟩
      exact ⟨hp, hpt, hB.1⟩
    · rintro ⟨hp, hpt, hB⟩
      have hbd : a j p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) :=
        (h.2.2.2.2.1 j p hp).2 (by rw [hpt]; exact ht)
      exact ⟨hp, hpt, hB, TangleStack.mem_boundary_prod_real_iff.1 hbd⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j t ht => (existsUnique_congr (key h1 j t ht)).1 (h3 j t ht), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j t ht => (existsUnique_congr (key h1 j t ht)).2 (h3 j t ht), h4⟩

/-- The links of a marked surface are the links of the surface marked only at the marked
points on its boundary. -/
theorem isMarkedLink_inter_boundary_iff {L : Set (F × ℝ)} :
    IsMarkedLink I (B ∩ I.boundary F) L ↔ IsMarkedLink I B L := by
  constructor
  · rintro ⟨n, m, c, a, h, hL⟩
    exact ⟨n, m, c, a, (isMarkedLinkParam_inter_boundary_iff I B).1 h, hL⟩
  · rintro ⟨n, m, c, a, h, hL⟩
    exact ⟨n, m, c, a, (isMarkedLinkParam_inter_boundary_iff I B).2 h, hL⟩

/-- An untwisted band is an embedded rectangle which meets the boundary exactly in its two ends,
as the rectangles of its deformation are. -/
theorem isBandSystem_of_isUntwistedBand {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) fun _ : Fin 1 => g := by
  obtain ⟨G, -, hG, -, h, -⟩ := hg
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hG 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨h1, fun _ => (h2 0).congr fun p hp => (h p hp).symm, fun _ p hp => ?_,
    fun i j p hp q hq e => ?_, fun _ p hp => ?_, ?_⟩
  · rw [mfderivWithin_congr (fun q hq => (h q hq).symm) (h p hp).symm]
    exact h3 0 p hp
  · exact ⟨Subsingleton.elim i j, (h4 0 0 p hp q hq ((h p hp).trans (e.trans (h q hq).symm))).2⟩
  · show g p ∈ _ ↔ _
    exact h p hp ▸ h5 0 p hp
  · rw [bandSet_elim0]
    exact empty_disjoint _

/-- A change of heights with positive derivative keeps an untwisted band untwisted. -/
theorem isUntwistedBand_prodMap_id {g : ℝ × ℝ → F × ℝ} (hg : IsUntwistedBand I g) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsUntwistedBand I (Prod.map id k ∘ g) := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := hg
  have e : ∀ f : Fin 0 → ℝ × ℝ → F × ℝ, f = Fin.elim0 := fun f => funext fun i => i.elim0
  refine ⟨fun u j => Prod.map id k ∘ G u j, ?_, fun u hu => ?_, fun u hu p hp hp' => ?_,
    fun p hp => ?_, h5⟩
  · have h := TangleStack.isSmoothBandDeformation_push h1 (Hf := fun _ => k)
      (hk.comp contDiff_snd)
    have e' : (fun (_ : ℝ) (i : Fin 0) => Prod.map id k ∘ (Fin.elim0 i : ℝ × ℝ → F × ℝ)) =
        fun _ => Fin.elim0 := funext fun _ => e _
    rwa [e'] at h
  · have h := TangleStack.isBandSystem_push (h2 u hu) hk hd
    rwa [e fun i => Prod.map id k ∘ (Fin.elim0 i : ℝ × ℝ → F × ℝ)] at h
  · simp only [Function.comp_apply, h3 u hu p hp hp']
  · simp only [Function.comp_apply, h4 p hp]

/-- A change of heights with positive derivative carries a parametrised link to a parametrised
link: only the order of the heights matters. -/
theorem isMarkedLinkParam_prodMap_id {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam I B c a) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsMarkedLinkParam I B (fun i => Prod.map id k ∘ c i) (fun j => Prod.map id k ∘ a j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨TangleStack.isBandSystem_push h1 hk hd,
    fun j p hp q hq e e' => congrArg k (h2 j p hp q hq e e'), fun j t ht => h3 j t ht,
    fun j => isUntwistedBand_prodMap_id I (h4 j) hk hd⟩

/-- The image of a link under a change of heights with positive derivative is a link. -/
theorem isMarkedLink_image_prodMap_id {L : Set (F × ℝ)} (h : IsMarkedLink I B L) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hd : ∀ t, 0 < deriv k t) :
    IsMarkedLink I B (Prod.map id k '' L) := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  exact ⟨n, m, _, _, isMarkedLinkParam_prodMap_id I B hP hk hd,
    (TangleStack.bandSystemSet_comp _ c a).symm⟩

/-- A link and its image under a change of heights with positive derivative are isotopic. -/
theorem isotopic_image_prodMap_id (L : MarkedLink I B) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hd : ∀ t, 0 < deriv k t) (hL' : IsMarkedLink I B (Prod.map id k '' L.1)) :
    L.IsotopicB ⟨_, hL'⟩ := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * q.2 + q.1 * k q.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hk.comp contDiff_snd))
  have hsm := TangleStack.isSmoothBandDeformation_push
    (isSmoothBandDeformation_const hP.1.1.1 hP.1.2.1)
    (Hf := fun u t => (1 - u) * t + u * k t) hH
  refine ⟨n, m, _, _, hsm, fun u hu => ?_, ?_, ?_⟩
  · have hku : ContDiff ℝ ∞ fun t => (1 - u) * t + u * k t :=
      (contDiff_const.mul contDiff_id).add (contDiff_const.mul hk)
    refine isMarkedLinkParam_prodMap_id I B hP hku fun t => ?_
    have hder : HasDerivAt (fun t => (1 - u) * t + u * k t) ((1 - u) * 1 + u * deriv k t) t :=
      ((hasDerivAt_id t).const_mul (1 - u)).add
        (((hk.differentiable (by simp)) t).hasDerivAt.const_mul u)
    rw [hder.deriv]
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1]
      simpa using hd t
    · have := mul_nonneg hu.1 (hd t).le
      linarith
  · have e0 : (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) = id := by
      funext t
      simp
    rw [hL]
    show bandSystemSet c a = bandSystemSet
      (fun i => Prod.map id (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) ∘ c i)
      (fun j => Prod.map id (fun t : ℝ => (1 - (0 : ℝ)) * t + 0 * k t) ∘ a j)
    rw [TangleStack.bandSystemSet_comp, e0, Prod.map_id, image_id]
  · have e1 : (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) = k := by
      funext t
      simp
    show Prod.map id k '' L.1 = bandSystemSet
      (fun i => Prod.map id (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) ∘ c i)
      (fun j => Prod.map id (fun t : ℝ => (1 - (1 : ℝ)) * t + 1 * k t) ∘ a j)
    rw [TangleStack.bandSystemSet_comp, e1, hL]

/-- Every link is isotopic to a link all of whose heights lie strictly between `0` and `1`:
up to isotopy the links in `F × ℝ` are the links in `F × (0, 1)`, as in the source. -/
theorem exists_isotopic_heights_in_unitInterval (L : MarkedLink I B) :
    ∃ L' : MarkedLink I B, L.IsotopicB L' ∧ ∀ q ∈ L'.1, q.2 ∈ Ioo (0 : ℝ) 1 := by
  have hk : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  have hL' := isMarkedLink_image_prodMap_id I B L.2 hk hd
  refine ⟨⟨_, hL'⟩, isotopic_image_prodMap_id I B L hk hd hL', ?_⟩
  rintro _ ⟨q, -, rfl⟩
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Isotopic links end at the same marked points, when the set of marked points is finite: the
marked points under the points of the link on the boundary of the thickened surface are the
same for both. -/
theorem markedEnds_eq_of_isotopic [T1Space F] (hB : B.Finite) {L L' : MarkedLink I B}
    (h : L.IsotopicB L') :
    {b | b ∈ B ∧ ∃ q ∈ L.1, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b} =
      {b | b ∈ B ∧ ∃ q ∈ L'.1, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b} := by
  obtain ⟨n, m, c, a, hsm, hu, h0, h1⟩ := h
  rw [h0, h1]
  exact markedEnds_eq_of_deformation hB hsm (fun u hu' => (hu u hu').1)
    fun u hu' => (hu u hu').2.2.1

/-- Links with the same isotopy class end at the same marked points, when the set of marked
points is finite. -/
theorem markedEnds_eq_of_class_eq [T1Space F] (hB : B.Finite) {L L' : MarkedLink I B}
    (h : @Eq (MarkedLinkClass I B) (MarkedLinkClass.mk L) (MarkedLinkClass.mk L')) :
    {b | b ∈ B ∧ ∃ q ∈ L.1, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b} =
      {b | b ∈ B ∧ ∃ q ∈ L'.1, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b} :=
  congrArg (Quot.lift
    (fun L : MarkedLink I B =>
      {b | b ∈ B ∧ ∃ q ∈ L.1, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧ q.1 = b})
    fun _ _ hLL' => markedEnds_eq_of_isotopic I B hB hLL') h

/-- Two parametrised links which sweep out disjoint sets form, put side by side, a parametrised
link. -/
theorem isMarkedLinkParam_append {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam I B c a) (h' : IsMarkedLinkParam I B c' a')
    (hdisj : Disjoint (bandSystemSet c a) (bandSystemSet c' a')) :
    IsMarkedLinkParam I B (Fin.append c c') (Fin.append a a') := by
  refine ⟨TangleStack.isBandSystem_append h.1 h'.1 hdisj, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h.2.1 j
    | right j => rw [Fin.append_right]; exact h'.2.1 j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h.2.2.1 j
    | right j => rw [Fin.append_right]; exact h'.2.2.1 j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h.2.2.2 j
    | right j => rw [Fin.append_right]; exact h'.2.2.2 j

/-- The union of two disjoint links of a marked surface is a link. -/
theorem isMarkedLink_union {L L' : Set (F × ℝ)} (h : IsMarkedLink I B L)
    (h' : IsMarkedLink I B L') (hdisj : Disjoint L L') : IsMarkedLink I B (L ∪ L') := by
  obtain ⟨n, m, c, a, hP, rfl⟩ := h
  obtain ⟨n', m', c', a', hP', rfl⟩ := h'
  exact ⟨n + n', m + m', _, _, isMarkedLinkParam_append I B hP hP' hdisj,
    (TangleStack.bandSystemSet_append c a c' a').symm⟩

private theorem deriv_exp_pos (t : ℝ) : 0 < deriv Real.exp t := by
  rw [Real.deriv_exp]
  exact Real.exp_pos t

private theorem contDiff_neg_exp_neg : ContDiff ℝ ∞ fun t : ℝ => -Real.exp (-t) :=
  (Real.contDiff_exp.comp contDiff_neg).neg

private theorem deriv_neg_exp_neg_pos (t : ℝ) : 0 < deriv (fun t : ℝ => -Real.exp (-t)) t := by
  have hder : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-t) * -1)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
  rw [hder.deriv]
  have := Real.exp_pos (-t)
  linarith

/-- Two links can be stacked, the second on top of the first: the first pushed to the negative
heights by `t ↦ -exp (-t)` and the second pushed to the positive heights by `exp` form a
link. -/
theorem isMarkedLink_stack {L L' : Set (F × ℝ)} (h : IsMarkedLink I B L)
    (h' : IsMarkedLink I B L') :
    IsMarkedLink I B
      (Prod.map id Real.exp '' L' ∪ Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L) :=
  isMarkedLink_union I B
    (isMarkedLink_image_prodMap_id I B h' Real.contDiff_exp deriv_exp_pos)
    (isMarkedLink_image_prodMap_id I B h contDiff_neg_exp_neg deriv_neg_exp_neg_pos)
    (Height.disjoint_image_up_down L' L)

/-- Stacking is compatible with isotopy in the first link. -/
theorem isotopic_stack_left {L₁ L₁' : MarkedLink I B} (h : L₁.IsotopicB L₁')
    (L₂ : MarkedLink I B) :
    MarkedLink.IsotopicB (⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩ : MarkedLink I B)
      ⟨_, isMarkedLink_stack I B L₁'.2 L₂.2⟩ := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  obtain ⟨n₂, m₂, c₂, a₂, hP₂, e₂⟩ := L₂.2
  have hP₂' := isMarkedLinkParam_prodMap_id I B hP₂ Real.contDiff_exp deriv_exp_pos
  refine ⟨n₂ + n, m₂ + m,
    fun u => Fin.append (fun i => Prod.map id Real.exp ∘ c₂ i)
      (fun i => Prod.map id (fun t : ℝ => -Real.exp (-t)) ∘ c u i),
    fun u => Fin.append (fun j => Prod.map id Real.exp ∘ a₂ j)
      (fun j => Prod.map id (fun t : ℝ => -Real.exp (-t)) ∘ a u j), ?_, fun u hu => ?_, ?_, ?_⟩
  · exact TangleStack.isSmoothBandDeformation_append
      (TangleStack.isSmoothBandDeformation_const hP₂'.1)
      (TangleStack.isSmoothBandDeformation_push hs (Hf := fun _ t => -Real.exp (-t))
        (contDiff_neg_exp_neg.comp contDiff_snd))
  · refine isMarkedLinkParam_append I B hP₂'
      (isMarkedLinkParam_prodMap_id I B (hP u hu) contDiff_neg_exp_neg deriv_neg_exp_neg_pos) ?_
    rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    exact Height.disjoint_image_up_down _ _
  · show Prod.map id Real.exp '' L₂.1 ∪ Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e0, ← e₂]
  · show Prod.map id Real.exp '' L₂.1 ∪ Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁'.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e1, ← e₂]

/-- Stacking is compatible with isotopy in the second link. -/
theorem isotopic_stack_right (L₁ : MarkedLink I B) {L₂ L₂' : MarkedLink I B}
    (h : L₂.IsotopicB L₂') :
    MarkedLink.IsotopicB (⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩ : MarkedLink I B)
      ⟨_, isMarkedLink_stack I B L₁.2 L₂'.2⟩ := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  obtain ⟨n₁, m₁, c₁, a₁, hP₁, e₁⟩ := L₁.2
  have hP₁' := isMarkedLinkParam_prodMap_id I B hP₁ contDiff_neg_exp_neg deriv_neg_exp_neg_pos
  refine ⟨n + n₁, m + m₁,
    fun u => Fin.append (fun i => Prod.map id Real.exp ∘ c u i)
      (fun i => Prod.map id (fun t : ℝ => -Real.exp (-t)) ∘ c₁ i),
    fun u => Fin.append (fun j => Prod.map id Real.exp ∘ a u j)
      (fun j => Prod.map id (fun t : ℝ => -Real.exp (-t)) ∘ a₁ j), ?_, fun u hu => ?_, ?_, ?_⟩
  · exact TangleStack.isSmoothBandDeformation_append
      (TangleStack.isSmoothBandDeformation_push hs (Hf := fun _ => Real.exp)
        (Real.contDiff_exp.comp contDiff_snd))
      (TangleStack.isSmoothBandDeformation_const hP₁'.1)
  · refine isMarkedLinkParam_append I B
      (isMarkedLinkParam_prodMap_id I B (hP u hu) Real.contDiff_exp deriv_exp_pos) hP₁' ?_
    rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    exact Height.disjoint_image_up_down _ _
  · show Prod.map id Real.exp '' L₂.1 ∪ Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e0, ← e₁]
  · show Prod.map id Real.exp '' L₂'.1 ∪ Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e1, ← e₁]

/-- Stacking defines a product on the isotopy classes of links: the class of the stack of two
links depends only on their classes.  The second link lies on top of the first, as in the
product of the source. -/
theorem exists_mul_class :
    ∃ mul : MarkedLinkClass I B → MarkedLinkClass I B → MarkedLinkClass I B,
      ∀ L₁ L₂ : MarkedLink I B, mul (MarkedLinkClass.mk L₁) (MarkedLinkClass.mk L₂) =
        MarkedLinkClass.mk ⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩ :=
  ⟨Quot.map₂ (fun L₁ L₂ => ⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩)
    (fun L₁ _ _ h => isotopic_stack_right I B L₁ h) (fun _ _ L₂ h => isotopic_stack_left I B h L₂),
    fun _ _ => rfl⟩

/-- The class of the empty link is a unit, on both sides, for the product of classes defined
by stacking: a link stacked with the empty link has the class of the link. -/
theorem class_stack_empty (L : MarkedLink I B) :
    MarkedLinkClass.mk
          (⟨_, isMarkedLink_stack I B L.2 (isMarkedLink_empty I B)⟩ : MarkedLink I B) =
        MarkedLinkClass.mk L ∧
      MarkedLinkClass.mk
          (⟨_, isMarkedLink_stack I B (isMarkedLink_empty I B) L.2⟩ : MarkedLink I B) =
        MarkedLinkClass.mk L := by
  have h1 := isMarkedLink_image_prodMap_id I B L.2 Real.contDiff_exp deriv_exp_pos
  have h2 := isMarkedLink_image_prodMap_id I B L.2 contDiff_neg_exp_neg deriv_neg_exp_neg_pos
  have e1 : (⟨_, isMarkedLink_stack I B L.2 (isMarkedLink_empty I B)⟩ : MarkedLink I B) =
      ⟨_, h2⟩ := Subtype.ext (by simp)
  have e2 : (⟨_, isMarkedLink_stack I B (isMarkedLink_empty I B) L.2⟩ : MarkedLink I B) =
      ⟨_, h1⟩ := Subtype.ext (by simp)
  rw [e1, e2]
  exact ⟨(Quot.sound
      (isotopic_image_prodMap_id I B L contDiff_neg_exp_neg deriv_neg_exp_neg_pos h2)).symm,
    (Quot.sound (isotopic_image_prodMap_id I B L Real.contDiff_exp deriv_exp_pos h1)).symm⟩

/-- The product as the source describes it.  The stack of `L₂` on top of `L₁` is isotopic to a
link which is the union of a copy of `L₁` in `F × (0, 1/2)` and a copy of `L₂` in
`F × (1/2, 1)`, each copy being the image of the link under an increasing change of heights:
this is the product `L₁ · L₂` of the source. -/
theorem exists_isotopic_stack_halves (L₁ L₂ : MarkedLink I B) :
    ∃ (L : MarkedLink I B) (k₁ k₂ : ℝ → ℝ),
      MarkedLink.IsotopicB (⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩ : MarkedLink I B) L ∧
        L.1 = Prod.map id k₁ '' L₁.1 ∪ Prod.map id k₂ '' L₂.1 ∧
        StrictMono k₁ ∧ StrictMono k₂ ∧
        (∀ t, k₁ t ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ∀ t, k₂ t ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hk : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  have h0 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero]; norm_num
  have hL' := isMarkedLink_image_prodMap_id I B (isMarkedLink_stack I B L₁.2 L₂.2) hk hd
  refine ⟨⟨_, hL'⟩, fun t => Real.sigmoid (-Real.exp (-t)), fun t => Real.sigmoid (Real.exp t),
    isotopic_image_prodMap_id I B ⟨_, isMarkedLink_stack I B L₁.2 L₂.2⟩ hk hd hL', ?_,
    Real.sigmoid_strictMono.comp fun a b h => neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg h)),
    Real.sigmoid_strictMono.comp Real.exp_strictMono,
    fun t => ⟨Real.sigmoid_pos _, ?_⟩, fun t => ⟨?_, Real.sigmoid_lt_one _⟩⟩
  · show Prod.map id Real.sigmoid '' (Prod.map id Real.exp '' L₂.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁.1) = _
    rw [image_union, image_image, image_image, union_comm]
    rfl
  · rw [← h0]
    exact Real.sigmoid_lt (neg_lt_zero.2 (Real.exp_pos _))
  · rw [← h0]
    exact Real.sigmoid_lt (Real.exp_pos t)

/-- Along a smooth family of parametrised links, two different ends over the same marked point
keep the order of their heights, when the set of marked points is finite: if the first lies
below the second at time `0`, it does at time `1`.  Here the end `t` of the component `j` is
the segment of the points `a u j (t, s)`, which all have the same height. -/
theorem end_height_lt_of_isMarkedLinkParam [T1Space F] (hB : B.Finite) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam I B (c u) (a u))
    {b : F} (hb : b ∈ B) {j j' : Fin m} {t t' : ℝ} (ht : t ∈ ({0, 1} : Set ℝ))
    (ht' : t' ∈ ({0, 1} : Set ℝ)) (hne : j ≠ j' ∨ t ≠ t')
    (h0 : ∃ p ∈ bandRect, p.1 = t ∧ (a 0 j p).1 = b)
    (h0' : ∃ p ∈ bandRect, p.1 = t' ∧ (a 0 j' p).1 = b)
    (hlt : (a 0 j (t, 1 / 2)).2 < (a 0 j' (t', 1 / 2)).2) :
    (a 1 j (t, 1 / 2)).2 < (a 1 j' (t', 1 / 2)).2 :=
  end_height_lt_of_deformation hB hsm (fun u hu' => (hu u hu').1) (fun u hu' => (hu u hu').2.1)
    (fun u hu' => (hu u hu').2.2.1) hb ht ht' hne h0 h0' hlt

end General

section HalfPlane

/-! ### The fixtures -/

/-- The point `(x, y)` of the closed half-plane `x ≥ 0`; for `x < 0` it is the point `(0, y)`
of the boundary line. -/
noncomputable def point (x y : ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[x, y]

/-- The two marked points `(0, -1)` and `(0, 1)` on the boundary line of the half-plane. -/
noncomputable def twoPoints : Set (EuclideanHalfSpace 2) :=
  {point 0 (-1), point 0 1}

/-- The four marked points `(0, -1)`, `(0, 1)`, `(0, -2)` and `(0, 2)` on the boundary line of
the half-plane. -/
noncomputable def fourPoints : Set (EuclideanHalfSpace 2) :=
  {point 0 (-1), point 0 1, point 0 (-2), point 0 2}

/-- The three marked points `(0, -3/4)`, `(0, -3/2)` and `(0, 1)` on the boundary line of the
half-plane. -/
noncomputable def threePoints : Set (EuclideanHalfSpace 2) :=
  {point 0 (-(3 / 4)), point 0 (-(3 / 2)), point 0 1}

/-- The semicircular band of scale `lam` with heights `ζ`.  The point with parameters `(t, s)`
lies over the point of the half-plane at distance `lam * (7 / 8 + s / 4)` from the origin, in
the direction `(sin (π t), -cos (π t))`, and has height `ζ (t, s)`.  Over the rectangle
`[0, 1] × [-1, 1]` of parameters this is half of an annulus around the origin; its two ends
`t = 0` and `t = 1` are segments of the boundary line, around the points `(0, -lam)` and
`(0, lam)`, which are the points with `s = 1 / 2`. -/
noncomputable def semicircle (lam : ℝ) (ζ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (point (lam * Real.sin (Real.pi * p.1) * (7 / 8 + p.2 / 4))
    (-(lam * Real.cos (Real.pi * p.1)) * (7 / 8 + p.2 / 4)), ζ p)

/-- The semicircular band of scale `1` turned about its core by the angle `θ t` at the
parameter `t`.  Its points with `s = 1 / 2` are the points `(sin (π t), -cos (π t))` of the unit
semicircle, at height `0`; the point with parameters `(t, s)` is obtained from that one by
moving `s / 4 - 1 / 8` times the vector
`cos (θ t) • (sin (π t), -cos (π t), 0) + sin (θ t) • (0, 0, 1)`.  So across its core the band
makes the angle `θ t` with the half-plane: where `θ t = 0` it lies as the semicircular band
does, and where `cos (θ t) = 0` it is upright. -/
noncomputable def turned (θ : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (point
    (Real.sin (Real.pi * p.1) +
      Real.cos (θ p.1) * Real.sin (Real.pi * p.1) * (7 / 8 + p.2 / 4 - 1))
    (-Real.cos (Real.pi * p.1) +
      -Real.cos (θ p.1) * Real.cos (Real.pi * p.1) * (7 / 8 + p.2 / 4 - 1)),
    Real.sin (θ p.1) * (7 / 8 + p.2 / 4 - 1))

/-- The half-twisted band: the semicircular band turned by the angle `π t`.  It starts, at
`t = 0`, as the semicircular band does, is upright half way, and arrives at `t = 1` turned
over: it makes half a turn around its core. -/
noncomputable def halfTwist : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  turned fun t => Real.pi * t

/-- The band with a curl.  The point with parameters `(t, s)` lies over the point
`(7/4 sin² (π t), 0) + (7 / 8 + s / 4) • (sin (3π t), -cos (3π t))` of the half-plane, at height
`t`.  Like the semicircular band of scale `1` it runs from the marked point `(0, -1)` to the
marked point `(0, 1)`, which are its points with `s = 1 / 2` at `t = 0` and `t = 1`; on its way
it turns one and a half times instead of half a time, so that over the half-plane it crosses
itself, the two branches lying at different heights. -/
noncomputable def curl (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (point
    (7 / 4 * Real.sin (Real.pi * p.1) ^ 2 + Real.sin (3 * (Real.pi * p.1)) * (7 / 8 + p.2 / 4))
    (-Real.cos (3 * (Real.pi * p.1)) * (7 / 8 + p.2 / 4)), p.1)

/-- The band with a curl pressed down to height `0`: it lies over the same points of the
half-plane as `curl`, and its two branches, which `curl` keeps at different heights, meet. -/
noncomputable def flatCurl (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  ((curl p).1, 0)

/-- The semicircular band of scale `lam`, at height `0`, moved by `lam` into the half-plane.  The
point with parameters `(t, s)` lies over the point
`(lam, 0) + lam * (7 / 8 + s / 4) • (sin (π t), -cos (π t))`.  For `lam > 0` the band lies in
the interior of the half-plane; its two ends `t = 0` and `t = 1` are segments of the line
`x = lam`, around the points `(lam, -lam)` and `(lam, lam)`, which are the points with
`s = 1 / 2`. -/
noncomputable def inner (lam : ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (point (lam + lam * Real.sin (Real.pi * p.1) * (7 / 8 + p.2 / 4))
    (-(lam * Real.cos (Real.pi * p.1)) * (7 / 8 + p.2 / 4)), 0)

/-- The first coordinate of `point x y` is `max x 0`, the second one is `y`. -/
theorem point_val (x y : ℝ) : (point x y).val = !₂[max x 0, y] :=
  pt_val x y

/-- A point of the half-plane lies on its boundary exactly when its first coordinate is `0`. -/
theorem point_mem_boundary_iff (x y : ℝ) :
    point x y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x ≤ 0 :=
  pt_mem_boundary_iff

/-! ### The semicircular band -/

/-- The semicircular band joining the marked points `(0, -1)` and `(0, 1)` of the closed
half-plane, at any constant height, parametrises a link of that marked surface. -/
theorem isMarkedLinkParam_semicircle (h : ℝ) :
    IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => semicircle 1 fun _ => h) :=
  show IsMarkedLinkParam (𝓡∂ 2) markedPair Fin.elim0 (fun _ : Fin 1 => arcBand 1 fun _ => h) from
  ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
    fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩

/-- The set swept out by the semicircular band is a link of the closed half-plane with the two
marked points `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLink_semicircle (h : ℝ) :
    IsMarkedLink (𝓡∂ 2) twoPoints ((semicircle 1 fun _ => h) '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => semicircle 1 fun _ => h, isMarkedLinkParam_semicircle h,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band has a point on the boundary of the thickened half-plane: a link of a
marked surface may have end points. -/
theorem semicircle_mem_boundary :
    semicircle 1 (fun _ => 0) (0, 1 / 2) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  show arcBand 1 (fun _ => 0) (0, 1 / 2) ∈ _
  rw [arcBand, band_mem_boundary_iff, arcX]
  simp

/-- The semicircular band is not a link when no point is marked: without marked points a link
has no end points. -/
theorem not_isMarkedLink_semicircle_no_marked_point :
    ¬ IsMarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))
      ((semicircle 1 fun _ => 0) '' bandRect) := by
  rintro ⟨n, m, c, a, h, hL⟩
  have hm : 0 < m := by
    refine pos_of_mem_boundary (a := a) h.1.1 (q := semicircle 1 (fun _ => 0) (0, 1 / 2)) ?_
      semicircle_mem_boundary
    rw [← hL]
    exact ⟨_, mk_half_mem_bandRect (by simp), rfl⟩
  exact hm.ne' (eq_zero_of_isMarkedLinkParam_empty _ h)

/-- The semicircular band is not a link when only one of its two end points is marked: both
ends of a component with end points lie over marked points. -/
theorem not_isMarkedLink_semicircle_one_marked_point :
    ¬ IsMarkedLink (𝓡∂ 2) {point 0 (-1)} ((semicircle 1 fun _ => 0) '' bandRect) := by
  rintro ⟨n, m, c, a, h, hL⟩
  have hm : 0 < m := by
    refine pos_of_mem_boundary (a := a) h.1.1 (q := semicircle 1 (fun _ => 0) (0, 1 / 2)) ?_
      semicircle_mem_boundary
    rw [← hL]
    exact ⟨_, mk_half_mem_bandRect (by simp), rfl⟩
  refine false_of_ends_over_point h.1 ⟨0, hm⟩ (b := pt 0 (-1)) (h0 := 0) (fun t ht => ?_) ?_
  · obtain ⟨p, hp, -⟩ := h.2.2.1 ⟨0, hm⟩ t ht
    exact ⟨p, hp.1, hp.2.1, hp.2.2⟩
  · rw [← hL]
    rintro _ ⟨p, -, rfl⟩
    rfl

/-- The semicircular band with tilted ends, where the height varies across the band, does not
parametrise a link: the framing at the end points has to run along the boundary. -/
theorem not_isMarkedLinkParam_semicircle_tilted :
    ¬ IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => semicircle 1 Prod.snd) := by
  intro h
  have := h.2.1 0 (0, 1 / 2) (mk_half_mem_bandRect (by simp)) (0, 1)
    (mk_one_mem_bandRect (by simp)) rfl (Or.inl rfl)
  have e : ∀ p : ℝ × ℝ, (semicircle 1 Prod.snd p).2 = p.2 := fun _ => rfl
  rw [e, e] at this
  norm_num at this

/-- The semicircular band does not parametrise a link when a third marked point lies under one
of its ends: a component ends over one marked point. -/
theorem not_isMarkedLinkParam_semicircle_wide_end :
    ¬ IsMarkedLinkParam (𝓡∂ 2) (insert (point 0 (-(9 / 8))) twoPoints)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => semicircle 1 fun _ => 0) := by
  show ¬ IsMarkedLinkParam (𝓡∂ 2) (insert (pt 0 (-(9 / 8))) markedPair) Fin.elim0
    (fun _ : Fin 1 => arcBand 1 fun _ => 0)
  intro h
  have hu := (h.2.2.1 0 0 (by simp)).unique
    (y₁ := (0, 1 / 2)) (y₂ := (0, 1))
    ⟨mk_half_mem_bandRect (by simp), rfl, by
      rw [arcBand_zero_fst, rho_half, mul_one]
      exact Or.inr (Or.inl rfl)⟩
    ⟨mk_one_mem_bandRect (by simp), rfl, by
      rw [arcBand_zero_fst, rho_one, one_mul]
      exact Or.inl rfl⟩
  have := congrArg Prod.snd hu
  norm_num at this

/-! ### Isotopies of the semicircular band -/

/-- Raising the semicircular band from height `0` to height `1` is an isotopy of links. -/
theorem isotopic_semicircle_raise :
    MarkedLink.IsotopicB (⟨_, isMarkedLink_semicircle 0⟩ : MarkedLink (𝓡∂ 2) twoPoints)
      ⟨_, isMarkedLink_semicircle 1⟩ :=
  ⟨0, 1, fun _ => Fin.elim0, fun u _ => semicircle 1 fun _ => u,
    isSmoothBandDeformation_arcBand (Λ := fun _ => 1) (Z := Prod.fst) contDiff_const
      (fun _ => one_pos) contDiff_fst.contDiffOn,
    fun u _ => isMarkedLinkParam_semicircle u, (bandSystemSet_single _).symm,
    (bandSystemSet_single _).symm⟩

/-- No isotopy joins the semicircular band to the empty link. -/
theorem not_isotopic_semicircle_empty :
    ¬ MarkedLink.IsotopicB (⟨_, isMarkedLink_semicircle 0⟩ : MarkedLink (𝓡∂ 2) twoPoints)
      ⟨∅, isMarkedLink_empty _ _⟩ := fun h =>
  (Set.Nonempty.image _ ⟨_, mk_half_mem_bandRect (t := 0) (by simp)⟩).ne_empty
    ((eq_empty_iff_of_isotopic _ _ h).2 rfl)

/-- The semicircular band at height `0` and the one at height `1` have the same isotopy
class. -/
theorem class_semicircle_raise :
    @Eq (MarkedLinkClass (𝓡∂ 2) twoPoints) (MarkedLinkClass.mk ⟨_, isMarkedLink_semicircle 0⟩)
      (MarkedLinkClass.mk ⟨_, isMarkedLink_semicircle 1⟩) :=
  Quot.sound isotopic_semicircle_raise

/-- The class of the semicircular band is not the class of the empty link. -/
theorem class_semicircle_ne_class_empty :
    @Ne (MarkedLinkClass (𝓡∂ 2) twoPoints) (MarkedLinkClass.mk ⟨_, isMarkedLink_semicircle 0⟩)
      (MarkedLinkClass.mk ⟨∅, isMarkedLink_empty _ _⟩) := by
  intro h
  have := eq_empty_of_class_eq_empty (𝓡∂ 2) twoPoints ⟨_, isMarkedLink_semicircle 0⟩ h
  exact (Set.Nonempty.image _ ⟨_, mk_half_mem_bandRect (t := 0) (by simp)⟩).ne_empty this

/-- The links of the half-plane with two marked points fall into more than one isotopy
class. -/
theorem not_subsingleton_markedLinkClass :
    ¬ Subsingleton (MarkedLinkClass (𝓡∂ 2) twoPoints) := fun _ =>
  class_semicircle_ne_class_empty (Subsingleton.elim _ _)

/-- The semicircular band of scale `1` is a link of the half-plane with the four marked points
`(0, ±1)` and `(0, ±2)`; it ends at `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLink_semicircle_one_fourPoints :
    IsMarkedLink (𝓡∂ 2) fourPoints ((semicircle 1 fun _ => 0) '' bandRect) :=
  show IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 1 fun _ => 0) '' bandRect) from
  ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => 0,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_one_end_markedFour _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band of scale `2` is a link of the half-plane with the four marked points
`(0, ±1)` and `(0, ±2)`; it ends at `(0, -2)` and `(0, 2)`. -/
theorem isMarkedLink_semicircle_two_fourPoints :
    IsMarkedLink (𝓡∂ 2) fourPoints ((semicircle 2 fun _ => 0) '' bandRect) :=
  show IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect) from
  ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => 0,
    ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
      fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band of scale `1` ends at the marked point `(0, 1)`; the one of scale `2`
does not. -/
private theorem markedEnds_semicircle_one_ne_two :
    markedEnds (𝓡∂ 2) markedFour ((arcBand 1 fun _ => 0) '' bandRect) ≠
      markedEnds (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect) := by
  intro e
  have hbd : arcBand 1 (fun _ => 0) (1, 1 / 2) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    rw [arcBand, band_mem_boundary_iff, arcX]
    simp
  have hmem : pt 0 1 ∈ markedEnds (𝓡∂ 2) markedFour ((arcBand 1 fun _ => 0) '' bandRect) :=
    ⟨Or.inr (Or.inl rfl), _, ⟨_, mk_half_mem_bandRect (by simp), rfl⟩, hbd,
      arcBand_one_fst_half _⟩
  rw [e] at hmem
  obtain ⟨-, q, ⟨p, hp, rfl⟩, -, hq⟩ := hmem
  exact arcBand_two_fst_ne _ hp hq

/-- The semicircular bands of scales `1` and `2` are not isotopic as links of the half-plane
with four marked points, although one can be deformed into the other through bands with ends
on the boundary: an isotopy runs through links of the marked surface, so the end points cannot
leave their marked points. -/
theorem not_isotopic_semicircle_one_two (L L' : MarkedLink (𝓡∂ 2) fourPoints)
    (hL : L.1 = (semicircle 1 fun _ => 0) '' bandRect)
    (hL' : L'.1 = (semicircle 2 fun _ => 0) '' bandRect) : ¬ L.IsotopicB L' := by
  intro h
  have := t2Space_euclideanHalfSpace 2
  have e := markedEnds_eq_of_isotopic (𝓡∂ 2) fourPoints finite_markedFour h
  rw [hL, hL'] at e
  exact markedEnds_semicircle_one_ne_two e

/-- The semicircular bands of scales `1` and `2` have different isotopy classes as links of the
half-plane with four marked points: no chain of isotopies joins them, for the classes remember
the marked points at which a link ends. -/
theorem class_semicircle_one_ne_class_semicircle_two (L L' : MarkedLink (𝓡∂ 2) fourPoints)
    (hL : L.1 = (semicircle 1 fun _ => 0) '' bandRect)
    (hL' : L'.1 = (semicircle 2 fun _ => 0) '' bandRect) :
    @Ne (MarkedLinkClass (𝓡∂ 2) fourPoints) (MarkedLinkClass.mk L) (MarkedLinkClass.mk L') := by
  intro h
  have := t2Space_euclideanHalfSpace 2
  have e := markedEnds_eq_of_class_eq (𝓡∂ 2) fourPoints finite_markedFour h
  rw [hL, hL'] at e
  exact markedEnds_semicircle_one_ne_two e

/-! ### Two bands ending over the same marked point -/

/-- The semicircular band of scale `1` is a link of the half-plane with the three marked points
`(0, -3/4)`, `(0, -3/2)` and `(0, 1)`: it runs from `(0, -3/4)` to `(0, 1)`. -/
theorem isMarkedLink_semicircle_one_threePoints (h : ℝ) :
    IsMarkedLink (𝓡∂ 2) threePoints ((semicircle 1 fun _ => h) '' bandRect) :=
  show IsMarkedLink (𝓡∂ 2) markedThree ((arcBand 1 fun _ => h) '' bandRect) from
  ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => h,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_one_end_markedThree _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band of scale `3/2` is a link of the half-plane with the three marked
points: it runs from `(0, -3/2)` to `(0, 1)`. -/
theorem isMarkedLink_semicircle_three_halves_threePoints (k : ℝ) :
    IsMarkedLink (𝓡∂ 2) threePoints ((semicircle (3 / 2) fun _ => k) '' bandRect) :=
  show IsMarkedLink (𝓡∂ 2) markedThree ((arcBand (3 / 2) fun _ => k) '' bandRect) from
  ⟨0, 1, Fin.elim0, fun _ => arcBand (3 / 2) fun _ => k,
    ⟨isBandSystem_arcBand (by norm_num) contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_three_halves_end_markedThree _ ht,
      fun _ => exists_flat_deformation_arcBand (by norm_num) contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- Two components of a link may end over the same marked point, at different heights: the
semicircular bands of scales `1` and `3/2`, which both end over `(0, 1)`, form a link of the
half-plane with the three marked points when their heights differ. -/
theorem isMarkedLink_two_semicircles {h k : ℝ} (hne : h ≠ k) :
    IsMarkedLink (𝓡∂ 2) threePoints
      ((semicircle 1 fun _ => h) '' bandRect ∪ (semicircle (3 / 2) fun _ => k) '' bandRect) := by
  refine isMarkedLink_union _ _ (isMarkedLink_semicircle_one_threePoints h)
    (isMarkedLink_semicircle_three_halves_threePoints k) (disjoint_left.2 ?_)
  rintro _ ⟨p, -, rfl⟩ ⟨p', -, e⟩
  exact hne (congrArg Prod.snd e).symm

/-- The order of the heights over a marked point cannot be exchanged: the link in which the
band of scale `1` arrives at `(0, 1)` below the band of scale `3/2` is not isotopic to a link
in which it arrives above. -/
theorem not_isotopic_two_semicircles_swap {h k h' k' : ℝ} (hlt : h < k) (hlt' : k' < h')
    (L L' : MarkedLink (𝓡∂ 2) threePoints)
    (hL : L.1 =
      (semicircle 1 fun _ => h) '' bandRect ∪ (semicircle (3 / 2) fun _ => k) '' bandRect)
    (hL' : L'.1 =
      (semicircle 1 fun _ => h') '' bandRect ∪ (semicircle (3 / 2) fun _ => k') '' bandRect) :
    ¬ L.IsotopicB L' := by
  rintro ⟨n, m, c, a, hsm, hu, h0, h1⟩
  exact false_of_deformation_swap hsm (fun u hu' => (hu u hu').1) (fun u hu' => (hu u hu').2.1)
    (fun u hu' => (hu u hu').2.2.1) hlt hlt' (h0.symm.trans hL) (h1.symm.trans hL')

/-- Only the order of the heights matters: two links in which the bands of scales `1` and
`3/2` arrive at `(0, 1)` in the same order are isotopic. -/
theorem isotopic_two_semicircles {h k h' k' : ℝ} (hne : h ≠ k) (hne' : h' ≠ k')
    (hord : h < k ↔ h' < k') (L L' : MarkedLink (𝓡∂ 2) threePoints)
    (hL : L.1 =
      (semicircle 1 fun _ => h) '' bandRect ∪ (semicircle (3 / 2) fun _ => k) '' bandRect)
    (hL' : L'.1 =
      (semicircle 1 fun _ => h') '' bandRect ∪ (semicircle (3 / 2) fun _ => k') '' bandRect) :
    L.IsotopicB L' := by
  have hkh : k - h ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hpos : 0 < (k' - h') / (k - h) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact div_pos (sub_pos.2 (hord.1 hlt)) (sub_pos.2 hlt)
    · have hlt' : k' < h' := lt_of_le_of_ne (not_lt.1 fun e => lt_asymm hlt (hord.2 e)) hne'.symm
      exact div_pos_of_neg_of_neg (sub_neg.2 hlt') (sub_neg.2 hlt)
  -- the affine change of heights which sends `h` to `h'` and `k` to `k'`
  have hφ : ContDiff ℝ ∞ fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h)) := by fun_prop
  have hd : ∀ z : ℝ, 0 < deriv (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h))) z := by
    intro z
    have hder : HasDerivAt (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h)))
        (1 * ((k' - h') / (k - h))) z :=
      (((hasDerivAt_id z).sub_const h).mul_const _).const_add h'
    rw [hder.deriv, one_mul]
    exact hpos
  have himg : Prod.map id (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h))) '' L.1 = L'.1 := by
    rw [hL, hL', image_union, image_image, image_image]
    have e1 : h' + (h - h) * ((k' - h') / (k - h)) = h' := by rw [sub_self, zero_mul, add_zero]
    have e2 : h' + (k - h) * ((k' - h') / (k - h)) = k' := by
      rw [mul_div_cancel₀ _ hkh]
      ring
    have e3 : (fun p : ℝ × ℝ => Prod.map id (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h)))
        (semicircle 1 (fun _ => h) p)) = semicircle 1 fun _ => h' := by
      funext p
      exact Prod.ext rfl e1
    have e4 : (fun p : ℝ × ℝ => Prod.map id (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h)))
        (semicircle (3 / 2) (fun _ => k) p)) = semicircle (3 / 2) fun _ => k' := by
      funext p
      exact Prod.ext rfl e2
    rw [e3, e4]
  have hL'' : IsMarkedLink (𝓡∂ 2) threePoints
      (Prod.map id (fun z : ℝ => h' + (z - h) * ((k' - h') / (k - h))) '' L.1) := by
    rw [himg]
    exact L'.2
  have hiso := isotopic_image_prodMap_id (𝓡∂ 2) threePoints L hφ hd hL''
  rwa [show (⟨_, hL''⟩ : MarkedLink (𝓡∂ 2) threePoints) = L' from Subtype.ext himg] at hiso

/-- The isotopy classes remember the order of the heights over a marked point, and nothing
else about two such bands: two links made of the bands of scales `1` and `3/2` have the same
isotopy class exactly when the bands arrive at `(0, 1)` in the same order. -/
theorem class_two_semicircles_eq_iff {h k h' k' : ℝ} (hne : h ≠ k) (hne' : h' ≠ k')
    (L L' : MarkedLink (𝓡∂ 2) threePoints)
    (hL : L.1 =
      (semicircle 1 fun _ => h) '' bandRect ∪ (semicircle (3 / 2) fun _ => k) '' bandRect)
    (hL' : L'.1 =
      (semicircle 1 fun _ => h') '' bandRect ∪ (semicircle (3 / 2) fun _ => k') '' bandRect) :
    @Eq (MarkedLinkClass (𝓡∂ 2) threePoints) (MarkedLinkClass.mk L) (MarkedLinkClass.mk L') ↔
      (h < k ↔ h' < k') := by
  have e1 : ArrivesBelow L.1 ↔ h < k := by
    rw [hL]
    exact arrivesBelow_two_arcs_iff
  have e2 : ArrivesBelow L'.1 ↔ h' < k' := by
    rw [hL']
    exact arrivesBelow_two_arcs_iff
  constructor
  · intro heq
    -- the order of arrival can be read off the set of points, and isotopic links have the same
    have key : ∀ x y : MarkedLink (𝓡∂ 2) threePoints, x.IsotopicB y →
        ArrivesBelow x.1 = ArrivesBelow y.1 := by
      rintro x y ⟨n, m, c, a, hsm, hu, h0, h1⟩
      rw [h0, h1]
      exact propext (arrivesBelow_iff_of_deformation hsm (fun u hu' => (hu u hu').1)
        (fun u hu' => (hu u hu').2.1) fun u hu' => (hu u hu').2.2.1)
    have hq := congrArg (Quot.lift (fun x : MarkedLink (𝓡∂ 2) threePoints => ArrivesBelow x.1)
      key) heq
    exact e1.symm.trans ((iff_of_eq hq).trans e2)
  · intro hord
    exact Quot.sound (isotopic_two_semicircles hne hne' hord L L' hL hL')

/-- The order of a stack matters up to isotopy: the stack of the band of scale `3/2` on top of
the band of scale `1` and the stack of the band of scale `1` on top of the band of scale `3/2`
have different isotopy classes.  So the product of classes defined by stacking is not
commutative. -/
theorem class_stack_two_semicircles_ne :
    @Ne (MarkedLinkClass (𝓡∂ 2) threePoints)
      (MarkedLinkClass.mk ⟨_, isMarkedLink_stack _ _ (isMarkedLink_semicircle_one_threePoints 0)
        (isMarkedLink_semicircle_three_halves_threePoints 0)⟩)
      (MarkedLinkClass.mk ⟨_, isMarkedLink_stack _ _
        (isMarkedLink_semicircle_three_halves_threePoints 0)
        (isMarkedLink_semicircle_one_threePoints 0)⟩) := by
  have h1 := Real.exp_pos (0 : ℝ)
  have h2 := Real.exp_pos (-(0 : ℝ))
  have e1 : Prod.map id Real.exp '' ((semicircle (3 / 2) fun _ => 0) '' bandRect) ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' ((semicircle 1 fun _ => 0) '' bandRect) =
      (semicircle 1 fun _ => -Real.exp (-0)) '' bandRect ∪
        (semicircle (3 / 2) fun _ => Real.exp 0) '' bandRect := by
    rw [image_image, image_image, union_comm]
    rfl
  have e2 : Prod.map id Real.exp '' ((semicircle 1 fun _ => 0) '' bandRect) ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' ((semicircle (3 / 2) fun _ => 0) '' bandRect) =
      (semicircle 1 fun _ => Real.exp 0) '' bandRect ∪
        (semicircle (3 / 2) fun _ => -Real.exp (-0)) '' bandRect := by
    rw [image_image, image_image]
    rfl
  intro h
  have key := (class_two_semicircles_eq_iff (h := -Real.exp (-0)) (k := Real.exp 0)
    (h' := Real.exp 0) (k' := -Real.exp (-0)) (by linarith) (by linarith) _ _ e1 e2).1 h
  linarith [key.1 (by linarith)]

/-! ### Flat and untwisted bands; the half-twisted band -/

/-- The semicircular band is flat: its projection to the half-plane is an immersion. -/
theorem isFlatBand_semicircle (ζ : ℝ × ℝ → ℝ) : IsFlatBand (𝓡∂ 2) (semicircle 1 ζ) :=
  show IsFlatBand (𝓡∂ 2) (arcBand 1 ζ) from fun p hp =>
  injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
    (hasFDerivAt_arcX 1 p).hasFDerivWithinAt (hasFDerivAt_arcY 1 p).hasFDerivWithinAt
    (fun _ hq => arcX_nonneg_of_mem one_pos hq)
    fun v h1 h2 => arc_deriv_injective one_ne_zero (rho_pos (bandRect_snd hp).1).ne' v h1 h2

/-- The semicircular band is untwisted. -/
theorem isUntwistedBand_semicircle (h : ℝ) :
    IsUntwistedBand (𝓡∂ 2) (semicircle 1 fun _ => h) :=
  show IsUntwistedBand (𝓡∂ 2) (arcBand 1 fun _ => h) from
  exists_flat_deformation_arcBand one_pos contDiffOn_const

/-- No smooth rectangle with the two ends of the half-twisted band is flat. -/
theorem not_isFlatBand_of_ends_halfTwist {g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g bandRect)
    (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → g p = halfTwist p) :
    ¬ IsFlatBand (𝓡∂ 2) g := fun h => by
  obtain ⟨p, hp, hnot⟩ := exists_not_injective_of_ends_twistBand hg hends
  exact hnot (h p hp)

/-- The half-twisted band is not untwisted: no deformation fixing its ends makes it flat. -/
theorem not_isUntwistedBand_halfTwist : ¬ IsUntwistedBand (𝓡∂ 2) halfTwist := by
  rintro ⟨G, -, hsys, hends, -, hflat⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact not_isFlatBand_of_ends_halfTwist ((hsys 1 h1).2.1 0) (hends 1 h1) hflat

/-- **The deformation is a smooth family.**  In a thickened surface which is not orientable, a
half-twisted band may have the ends of a flat band, and it is not untwisted for that. -/
theorem exists_flat_not_isUntwistedBand :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F) (f g : ℝ × ℝ → F × ℝ),
      IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
          (fun _ : Fin 1 => f) ∧
        IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
          (fun _ : Fin 1 => g) ∧
        (∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → f p = g p) ∧
        IsFlatBand (𝓡∂ 2) f ∧ ¬ IsUntwistedBand (𝓡∂ 2) g :=
  ⟨Canon.Models.ClosedMobiusBand.ClosedBand, inferInstance, inferInstance, inferInstance,
    MobiusBand.straight, MobiusBand.twisted, MobiusBand.isBandSystem_straight,
    MobiusBand.isBandSystem_twisted, fun _ => MobiusBand.straight_eq_twisted,
    MobiusBand.isFlatBand_straight, MobiusBand.not_isUntwistedBand_twisted⟩

/-- The half-twisted band joining the two marked points does not parametrise a link: a
component with end points may not carry a half twist. -/
theorem not_isMarkedLinkParam_halfTwist :
    ¬ IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => halfTwist) :=
  fun h => not_isUntwistedBand_halfTwist (h.2.2.2 0)

/-- The half-twisted band fails to parametrise a link of the half-plane with the two marked
points only because of its twist: it is an embedded rectangle meeting the boundary in its two
ends, its ends are horizontal, and each end has exactly one point over the marked points. -/
theorem halfTwist_conditions :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => halfTwist) ∧
      (∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
        (halfTwist p).2 = (halfTwist q).2) ∧
      (∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (halfTwist p).1 ∈ twoPoints) ∧
      ¬ IsMarkedLinkParam (𝓡∂ 2) twoPoints
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => halfTwist) :=
  ⟨isBandSystem_twistBand, fun _ _ _ _ hpq hp =>
      (twistBand_snd_of_end hp).trans (twistBand_snd_of_end (hpq ▸ hp)).symm,
    fun _ ht => existsUnique_twistBand_end_markedPair ht, not_isMarkedLinkParam_halfTwist⟩

/-- The set swept out by the half-twisted band is not a link of the half-plane with the two
marked points, whatever the parametrisation: adding a half twist to an arc is not allowed. -/
theorem not_isMarkedLink_halfTwist :
    ¬ IsMarkedLink (𝓡∂ 2) twoPoints (halfTwist '' bandRect) := by
  show ¬ IsMarkedLink (𝓡∂ 2) markedPair (twistBand '' bandRect)
  rintro ⟨n, m, c, a, hP, hL⟩
  have hb : twistBand (0, 1 / 2) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) :=
    (isBandSystem_twistBand.2.2.2.2.1 0 _ (mk_half_mem_bandRect (by simp))).2 (Or.inl rfl)
  have hm : 0 < m := by
    refine pos_of_mem_boundary (a := a) hP.1.1 (q := twistBand (0, 1 / 2)) ?_ hb
    rw [← hL]
    exact ⟨_, mk_half_mem_bandRect (by simp), rfl⟩
  obtain ⟨G, -, hG, hGe, -, hflat⟩ := hP.2.2.2 ⟨0, hm⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine false_of_flat_of_subset_twistBand hP.1 ⟨0, hm⟩ (fun p hp => ?_) (fun t ht => ?_)
    ((hG 1 h1).2.1 0) (fun p hp he => hGe 1 h1 p hp he) hflat
  · rw [hL]
    exact arc_mem_bandSystemSet c a _ hp
  · obtain ⟨p, hp, -⟩ := hP.2.2.1 ⟨0, hm⟩ t ht
    exact ⟨p, hp.1, hp.2.1, hp.2.2⟩

/-! ### Turned bands -/

/-- The semicircular band turned about its core by an angle which vanishes at both ends
parametrises a link of the half-plane with the two marked points. -/
theorem isMarkedLinkParam_turned {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0)
    (h1 : θ 1 = 0) :
    IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => turned θ) :=
  show IsMarkedLinkParam (𝓡∂ 2) markedPair Fin.elim0 (fun _ : Fin 1 => turnBand θ) from
  ⟨isBandSystem_turnBand hθ, fun _ _ _ _ _ hpq hp =>
      (turnBand_snd_of_end h0 h1 hp).trans (turnBand_snd_of_end h0 h1 (hpq ▸ hp)).symm,
    fun _ _ ht => existsUnique_turnBand_end_markedPair h0 h1 ht,
    fun _ => exists_flat_deformation_turnBand hθ h0 h1⟩

/-- The set swept out by a band turned by an angle which vanishes at both ends is a link of
the half-plane with the two marked points. -/
theorem isMarkedLink_turned {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0) (h1 : θ 1 = 0) :
    IsMarkedLink (𝓡∂ 2) twoPoints (turned θ '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => turned θ, isMarkedLinkParam_turned hθ h0 h1,
    (bandSystemSet_single _).symm⟩

/-- A turned band is not flat when it is upright somewhere. -/
theorem not_isFlatBand_turned {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hc : Real.cos (θ t) = 0) : ¬ IsFlatBand (𝓡∂ 2) (turned θ) :=
  fun h => not_injective_mfderivWithin_turnBand hθ (p := (t, 1 / 2)) (mk_half_mem_bandRect ht) hc
    (h _ (mk_half_mem_bandRect ht))

/-- A component with end points need not be flat, only untwisted: the band turned by the angle
`2π t (1 - t)`, which is upright half way, parametrises a link although it is not flat. -/
theorem isMarkedLinkParam_turned_not_isFlatBand :
    IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => turned fun t => 2 * Real.pi * t * (1 - t)) ∧
      ¬ IsFlatBand (𝓡∂ 2) (turned fun t => 2 * Real.pi * t * (1 - t)) := by
  have hθ : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t * (1 - t) := by fun_prop
  refine ⟨isMarkedLinkParam_turned hθ (by simp) (by simp),
    not_isFlatBand_turned hθ (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_⟩
  have e : 2 * Real.pi * (1 / 2) * (1 - 1 / 2) = Real.pi / 2 := by ring
  rw [e, Real.cos_pi_div_two]

/-- Turning a band back is an isotopy: the band turned by an angle which vanishes at both ends
is isotopic to the semicircular band. -/
theorem isotopic_turned_semicircle {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0)
    (h1 : θ 1 = 0) (L L' : MarkedLink (𝓡∂ 2) twoPoints) (hL : L.1 = turned θ '' bandRect)
    (hL' : L'.1 = (semicircle 1 fun _ => 0) '' bandRect) : L.IsotopicB L' := by
  have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * θ q.2 :=
    (contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)
  refine ⟨0, 1, fun _ => Fin.elim0, fun u _ => turned fun t => (1 - u) * θ t,
    isSmoothBandDeformation_turnBand (Θ := fun u t => (1 - u) * θ t) hΘ,
    fun u _ => isMarkedLinkParam_turned (contDiff_const.mul hθ) (by rw [h0, mul_zero])
      (by rw [h1, mul_zero]), ?_, ?_⟩
  · rw [hL]
    show turned θ '' bandRect = bandSystemSet Fin.elim0 fun _ : Fin 1 =>
      turned fun t => (1 - 0) * θ t
    simp only [sub_zero, one_mul]
    exact (bandSystemSet_single _).symm
  · rw [hL']
    show arcBand 1 (fun _ => 0) '' bandRect = bandSystemSet Fin.elim0 fun _ : Fin 1 =>
      turnBand fun t => (1 - 1) * θ t
    simp only [sub_self, zero_mul]
    rw [turnBand_zero_angle]
    exact (bandSystemSet_single _).symm

/-- The band turned by an angle which vanishes at both ends and the semicircular band have the
same isotopy class. -/
theorem class_turned_eq_class_semicircle {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0)
    (h1 : θ 1 = 0) :
    @Eq (MarkedLinkClass (𝓡∂ 2) twoPoints) (MarkedLinkClass.mk ⟨_, isMarkedLink_turned hθ h0 h1⟩)
      (MarkedLinkClass.mk ⟨_, isMarkedLink_semicircle 0⟩) :=
  Quot.sound (isotopic_turned_semicircle hθ h0 h1 _ _ rfl rfl)

/-! ### A band with a curl -/

/-- A component with end points may cross itself over the surface.  The band with a curl
parametrises a link of the half-plane with the two marked points; it is flat, for its
projection to the half-plane is an immersion; and this projection is not injective.  So a
flat band is one whose projection is an immersion, not an embedding. -/
theorem isMarkedLinkParam_curl :
    IsMarkedLinkParam (𝓡∂ 2) twoPoints (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => curl) ∧
      IsFlatBand (𝓡∂ 2) curl ∧ ¬ InjOn (fun p => (curl p).1) bandRect := by
  refine ⟨?_, fun _ hp => injective_mfderivWithin_fst_curlBand hp, fun h => ?_⟩
  · show IsMarkedLinkParam (𝓡∂ 2) markedPair Fin.elim0 (fun _ : Fin 1 => curlBand)
    exact ⟨isBandSystem_curlBand, fun _ _ _ _ _ hpq _ => hpq,
      fun _ _ ht => existsUnique_curlBand_end_markedPair ht,
      fun _ => exists_flat_deformation_curlBand⟩
  · have e := h (x₁ := (1 / 6, 0)) (x₂ := (5 / 6, 0)) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
      ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (curlBand_fst_one_sixth 0)
    norm_num [Prod.ext_iff] at e

/-- The points of parameters `(1/6, s)` and `(5/6, s)` of the band with a curl lie over the same
point of the half-plane, at the heights `1/6` and `5/6`. -/
theorem curl_one_sixth (s : ℝ) :
    (curl (1 / 6, s)).1 = (curl (5 / 6, s)).1 ∧ (curl (1 / 6, s)).2 = 1 / 6 ∧
      (curl (5 / 6, s)).2 = 5 / 6 :=
  ⟨curlBand_fst_one_sixth s, rfl, rfl⟩

/-- The set swept out by the band with a curl is a link of the half-plane with the two marked
points. -/
theorem isMarkedLink_curl : IsMarkedLink (𝓡∂ 2) twoPoints (curl '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => curl, isMarkedLinkParam_curl.1, (bandSystemSet_single _).symm⟩

/-! ### Bands which meet, which do not end on the boundary, or which are not embedded -/

/-- At the same height the semicircular bands of scales `1` and `3/2` meet, in the point over
`(9/8, 0)`, and they do not parametrise a link: the components of a link are pairwise disjoint.
At different heights the two bands form a link (`isMarkedLink_two_semicircles`). -/
theorem not_isMarkedLinkParam_two_semicircles_same_height (h : ℝ) :
    ¬ IsMarkedLinkParam (𝓡∂ 2) threePoints
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![semicircle 1 fun _ => h, semicircle (3 / 2) fun _ => h] := by
  intro hP
  have e : semicircle 1 (fun _ => h) (1 / 2, 1) =
      semicircle (3 / 2) (fun _ => h) (1 / 2, -(1 / 2)) := by
    have e1 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    simp only [semicircle, e1, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have := (hP.1.2.2.2.1 0 1 (1 / 2, 1) (mk_one_mem_bandRect ⟨by norm_num, by norm_num⟩)
    (1 / 2, -(1 / 2)) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ e).1
  exact absurd this (by decide)

/-- The semicircular band moved into the interior of the half-plane does not parametrise a
link, even when the two points under the middles of its ends are marked: a component with end
points ends on the boundary of the surface. -/
theorem not_isMarkedLinkParam_inner :
    ¬ IsMarkedLinkParam (𝓡∂ 2) {point 1 (-1), point 1 1}
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => inner 1) := by
  intro hP
  have hbd := (hP.1.2.2.2.2.1 0 (0, 1 / 2) (mk_half_mem_bandRect ⟨le_rfl, zero_le_one⟩)).2
    (Or.inl rfl)
  have hbd' : HalfPlaneBand.band (fun p : ℝ × ℝ => 1 + arcX 1 p) (arcY 1) (fun _ => 0)
      ((0 : ℝ), (1 / 2 : ℝ)) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := hbd
  rw [band_mem_boundary_iff, arcX] at hbd'
  norm_num at hbd'

/-- The band with a curl pressed down to height `0` does not parametrise a link: its two
branches meet, the points of parameters `(1/6, s)` and `(5/6, s)` being equal.  A component of
a link is embedded, although its projection to the surface need not be
(`isMarkedLinkParam_curl`). -/
theorem not_isMarkedLinkParam_flatCurl :
    ¬ IsMarkedLinkParam (𝓡∂ 2) twoPoints
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => flatCurl) := by
  intro hP
  have e : flatCurl (1 / 6, 0) = flatCurl (5 / 6, 0) :=
    Prod.ext (curlBand_fst_one_sixth 0) rfl
  have := (hP.1.2.2.2.1 0 0 (1 / 6, 0) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    (5 / 6, 0) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ e).2
  norm_num [Prod.ext_iff] at this

end HalfPlane

end Skein.MarkedLinkSanity
