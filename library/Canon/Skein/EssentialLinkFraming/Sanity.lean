/-
Tests for the framed links `B(F)` of a surface in an `I`-bundle over it.
-/
import Canon.Skein.EssentialLinkFraming
import Canon.Lemmas.Skein.Fibred.SectionedBasis
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Surface.SmoothIsotopyRound
import Canon.Lemmas.Surface.SmoothMulticurveExamples

/-!
# Tests for `Skein.IsEssentialLinkFraming`

* Link with Przytycki's theorem: over an `I`-bundle with zero section the notion is the
  hypothesis of `Skein.skeinModule_iBundle_basis` on the family of framed links.
* Existence: every three-dimensional `I`-bundle with zero section over a surface, twisted or
  not, has such a family.
* The theorem for which the set `B(F)` is made: for an oriented total space the classes of the
  members of the family form a basis of the Kauffman bracket skein module, over every
  commutative ring and at every unit.  So the family is injective, and more: a framed link
  frames links of one isotopy class only.
* The empty link: the member at the class of the empty link is the empty framed link, and no
  other member is empty.
* The framings are arbitrary: the member at one class may be replaced by any framing of any
  link of that class.  The blackboard framing is admissible: annuli of the surface around the
  curves of a link, placed in the zero section, may be taken as its member; thinner annuli
  give another family.
* Example: the product of the punctured half-plane with the interval.  The flat annulus between
  the circles of radii `4 / 11` and `4 / 3` about the puncture, at the height `1 / 2`, is the
  member at the class of the unit circle about the puncture in some family.
* What fails: a constant family, unless the surface has no link but the empty one; the family
  obtained by exchanging the members at the empty class and at another class; a pair of maps
  that is no `I`-bundle with zero section, such as a constant map with the level `1 / 2` of the
  product.
-/

namespace Skein.EssentialLinkFramingSanity

open Set Surface
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : M → F} {s : F → M}
  {L : SmoothMulticurveClass F → FramedLink I M}

/-! ### The link with Przytycki's theorem, and existence -/

omit [T2Space M] [IsManifold I ∞ M] in
/-- **Link with the basis theorem.**  Over a smooth `I`-bundle with zero section, a family of
framed links is a framing of the links of the surface exactly when it satisfies the hypothesis
of Przytycki's theorem `Skein.skeinModule_iBundle_basis`: each member is a framing of the copy
in the zero section of a multicurve of its class. -/
theorem isEssentialLinkFraming_iff (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) :
    IsEssentialLinkFraming p s L ↔ ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C) :=
  ⟨fun h => h.2, fun h => ⟨hps, h⟩⟩

omit [T2Space M] [IsManifold I ∞ M] in
/-- The zero section of a framing of the links of a surface is a section of the projection. -/
theorem proj_section (h : IsEssentialLinkFraming p s L) (y : F) : p (s y) = y :=
  h.1.proj_section y

/-- **Existence.**  Every smooth `I`-bundle with zero section over a surface, with a total space
of dimension three, has a framing of the links of the surface.  The surface need not be
orientable and the bundle may be twisted. -/
theorem exists_isEssentialLinkFraming (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) :
    ∃ L : SmoothMulticurveClass F → FramedLink I M, IsEssentialLinkFraming p s L := by
  have h : ∀ c : SmoothMulticurveClass F, ∃ L : FramedLink I M, ∃ C ∈ c,
      L.IsFramingOf (s '' C) := fun c => by
    obtain ⟨C, hC⟩ := c.exists_mem
    obtain ⟨L, hL⟩ := Fibred.exists_framedLink_isFramingOf hE hps.isSectioned
      (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC)
    exact ⟨L, C, hC, hL⟩
  choose L hL using h
  exact ⟨L, hps, hL⟩

/-! ### The basis of the skein module -/

/-- **The members of the family form a basis of the skein module.**  Let `M` be oriented.  For
every commutative ring `R` and every unit `A` of `R`, the classes of the framed links of a
framing of the links of the surface form a basis of the Kauffman bracket skein module of `M`,
indexed by the isotopy classes of the links in the surface without trivial components. -/
theorem exists_basis (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] (A : Rˣ) (h : IsEssentialLinkFraming p s L) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (SkeinModule o R A),
      ∀ c, b c = SkeinModule.mk o R A (L c) :=
  Fibred.exists_basis_mk_of_isSectioned hE h.1.isSectioned o
    (Fibred.isFibred_of_isIBundleWithZeroSection hE (by simp) h.1 o) R A h.2

/-- Over a nontrivial ring the class of each member of the family in the skein module is not
zero: the class of the empty link, in particular, and the class of each link of the surface
without trivial components, with any framing. -/
theorem mk_ne_zero (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) (h : IsEssentialLinkFraming p s L)
    (c : SmoothMulticurveClass F) : SkeinModule.mk o R A (L c) ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis hE o R A h
  rw [← hb]
  exact b.ne_zero c

omit [T2Space M] [IsManifold I ∞ M] in
/-- The members of a framing of the links of a surface may be chosen one class at a time: the
member at a class `c` may be replaced by any framing of the copy in the zero section of any
multicurve of the class `c`. -/
theorem isEssentialLinkFraming_update [DecidableEq (SmoothMulticurveClass F)]
    (h : IsEssentialLinkFraming p s L) {c : SmoothMulticurveClass F} {C : Set F} (hC : C ∈ c)
    {B : FramedLink I M} (hB : B.IsFramingOf (s '' C)) :
    IsEssentialLinkFraming p s (Function.update L c B) := by
  refine ⟨h.1, fun d => ?_⟩
  by_cases hd : d = c
  · subst hd
    exact ⟨C, hC, by rwa [Function.update_self]⟩
  · obtain ⟨D, hD, hfr⟩ := h.2 d
    exact ⟨D, hD, by rwa [Function.update_of_ne hd]⟩

/-- **A framed link frames links of one class only.**  In an oriented three-manifold which is an
`I`-bundle over a surface, let a framed link be a framing of the copies in the zero section of
two multicurves of the surface.  Then the two multicurves have the same isotopy class. -/
theorem eq_of_isFramingOf (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {B : FramedLink I M}
    {c c' : SmoothMulticurveClass F} {C C' : Set F} (hC : C ∈ c) (hC' : C' ∈ c')
    (h : B.IsFramingOf (s '' C)) (h' : B.IsFramingOf (s '' C')) : c = c' := by
  classical
  obtain ⟨L, hL⟩ := exists_isEssentialLinkFraming hE hps
  have hL' := isEssentialLinkFraming_update (isEssentialLinkFraming_update hL hC h) hC' h'
  obtain ⟨b, hb⟩ := exists_basis hE o ℤ 1 hL'
  by_contra hne
  refine hne (b.injective ?_)
  rw [hb, hb, Function.update_self, Function.update_of_ne hne, Function.update_self]

/-- **The family is injective.**  In an oriented total space the members of a framing of the
links of a surface at two different classes are different framed links. -/
theorem injective (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (h : IsEssentialLinkFraming p s L) : Function.Injective L := fun c c' hcc' => by
  obtain ⟨C, hC, hfr⟩ := h.2 c
  obtain ⟨C', hC', hfr'⟩ := h.2 c'
  exact eq_of_isFramingOf hE o h.1 hC hC' hfr (hcc' ▸ hfr')

/-- Two framings of the links of a surface, in an oriented total space, have a member in common
only at one and the same class. -/
theorem eq_of_apply_eq (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {L' : SmoothMulticurveClass F → FramedLink I M} (h : IsEssentialLinkFraming p s L)
    (h' : IsEssentialLinkFraming p s L') {c c' : SmoothMulticurveClass F} (hcc' : L c = L' c') :
    c = c' := by
  obtain ⟨C, hC, hfr⟩ := h.2 c
  obtain ⟨C', hC', hfr'⟩ := h'.2 c'
  exact eq_of_isFramingOf hE o h.1 hC hC' hfr (hcc' ▸ hfr')

/-! ### The empty link -/

omit [T2Space M] [IsManifold I ∞ M] in
/-- Each member of the family contains the copy in the zero section of a multicurve of its
class. -/
theorem exists_mem_image_subset (h : IsEssentialLinkFraming p s L) (c : SmoothMulticurveClass F) :
    ∃ C ∈ c, s '' C ⊆ (L c : Set M) := by
  obtain ⟨C, hC, -, -, n, b, -, hL, hK⟩ := h.2 c
  refine ⟨C, hC, ?_⟩
  rw [hK, hL]
  rintro x ⟨i, t, rfl⟩
  exact ⟨i, t, 0, by simp, rfl⟩

/-- **The empty link.**  The member of the family at the class of the empty link is the empty
framed link. -/
theorem apply_mk_empty (h : IsEssentialLinkFraming p s L)
    (h0 : IsSmoothMulticurve (∅ : Set F)) : L (SmoothMulticurveClass.mk ∅ h0) = ∅ := by
  obtain ⟨C, hC, -, -, n, b, -, hL, hK⟩ := h.2 (SmoothMulticurveClass.mk ∅ h0)
  have hC0 : C = ∅ :=
    smoothIsotopic_empty_right_iff.1 ((SmoothMulticurveClass.mem_mk_iff h0).1 hC).2
  subst hC0
  apply FramedLink.ext
  rw [hL, FramedLink.coe_empty, eq_empty_iff_forall_notMem]
  rintro x ⟨i, t, u, -, rfl⟩
  have hx : b i (0, 0) ∈ s '' (∅ : Set F) := by
    rw [hK]
    exact ⟨i, 0, rfl⟩
  rw [image_empty] at hx
  exact hx

/-- The member of the family at a class is the empty framed link only for the class of the empty
link. -/
theorem apply_eq_empty_iff (h : IsEssentialLinkFraming p s L)
    (h0 : IsSmoothMulticurve (∅ : Set F)) (c : SmoothMulticurveClass F) :
    L c = ∅ ↔ c = SmoothMulticurveClass.mk ∅ h0 := by
  constructor
  · intro hc
    obtain ⟨C, hC, hsub⟩ := exists_mem_image_subset h c
    rw [hc, FramedLink.coe_empty, subset_empty_iff, image_eq_empty] at hsub
    subst hsub
    exact SmoothMulticurveClass.eq_of_mem hC ⟨h0, rfl⟩
  · rintro rfl
    exact apply_mk_empty h h0

/-- A constant family is a framing of the links of a surface only if the surface has no link
without trivial components but the empty one. -/
theorem eq_mk_empty_of_forall_eq (h : IsEssentialLinkFraming p s L) (hconst : ∀ c c', L c = L c')
    (h0 : IsSmoothMulticurve (∅ : Set F)) (c : SmoothMulticurveClass F) :
    c = SmoothMulticurveClass.mk ∅ h0 :=
  (apply_eq_empty_iff h h0 c).1 ((hconst c _).trans (apply_mk_empty h h0))

/-- Exchanging the members at the class of the empty link and at another class destroys a
framing of the links of a surface. -/
theorem not_isEssentialLinkFraming_comp_swap [DecidableEq (SmoothMulticurveClass F)]
    (h : IsEssentialLinkFraming p s L) (h0 : IsSmoothMulticurve (∅ : Set F))
    {c : SmoothMulticurveClass F} (hc : c ≠ SmoothMulticurveClass.mk ∅ h0) :
    ¬ IsEssentialLinkFraming p s (L ∘ Equiv.swap c (SmoothMulticurveClass.mk ∅ h0)) := by
  intro h'
  have h1 := apply_mk_empty h' h0
  rw [Function.comp_apply, Equiv.swap_apply_right] at h1
  exact hc ((apply_eq_empty_iff h h0 c).1 h1)

/-! ### The blackboard framing -/

/-- **The blackboard framing.**  Let `τ` be a family of pairwise disjoint annuli in the surface
whose centre lines form a link without trivial components, of class `c`.  In every `I`-bundle
with zero section over the surface, of dimension three, these annuli, placed in the zero
section, are the member at `c` of some framing of the links of the surface. -/
theorem exists_isEssentialLinkFraming_blackboard (hE : Module.finrank ℝ E = 3)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {n : ℕ} {τ : Fin n → ℝ × ℝ → F}
    (hτ : IsBandFamily (𝓡∂ 2) τ) {c : SmoothMulticurveClass F}
    (hc : {x | ∃ i t, τ i (t, 0) = x} ∈ c) :
    ∃ L : SmoothMulticurveClass F → FramedLink I M, IsEssentialLinkFraming p s L ∧
      (L c : Set M) = s '' bandSet τ := by
  classical
  have hsec := hps.isSectioned
  have hb : IsBandFamily I (fun i x => s (τ i x)) := by
    refine hτ.comp_of_injOn hsec.contMDiff_section
      (fun x _ y _ hxy => ?_) (fun x _ => ?_) (fun x hx => ?_)
    · rw [← hsec.proj_section x, ← hsec.proj_section y, hxy]
    · exact injective_mfderiv_of_leftInverse (hsec.contMDiff_section.mdifferentiableAt (by simp))
        (hsec.contMDiff_proj.mdifferentiableAt (by simp)) hsec.proj_section
    · obtain ⟨i, t, u, hu, rfl⟩ := hx
      exact hsec.isInteriorPoint_section (hτ.2.2.2.2 i t u hu)
  have hset : s '' bandSet τ = bandSet (fun i x => s (τ i x)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, t, u, hu, rfl⟩, rfl⟩
      exact ⟨i, t, u, hu, rfl⟩
    · rintro ⟨i, t, u, hu, rfl⟩
      exact ⟨_, ⟨i, t, u, hu, rfl⟩, rfl⟩
  obtain ⟨L, hL⟩ := exists_isEssentialLinkFraming hE hps
  refine ⟨Function.update L c ⟨s '' bandSet τ, n, _, hb, hset⟩,
    isEssentialLinkFraming_update hL hc ⟨inferInstance, inferInstance, n, _, hb, hset, ?_⟩,
    by rw [Function.update_self]; rfl⟩
  ext x
  constructor
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, rfl⟩

omit [T2Space M] [IsManifold I ∞ M] in
/-- A pair of maps in which `s` is not a section of `p` has no framing of the links of the
surface: the notion asks for an `I`-bundle with zero section. -/
theorem not_isEssentialLinkFraming_of_ne {y : F} (hy : p (s y) ≠ y) :
    ¬ IsEssentialLinkFraming p s L := fun h => hy (proj_section h y)

end General

/-! ### The thickened punctured half-plane -/

section PuncturedPlane

open Skein.SurfaceDiagram Skein.SurfaceDiagram.PuncturedPlane

/-- The product of the punctured half-plane with the interval `[0, 1]`, with the level `1 / 2`
as zero section, is an `I`-bundle with zero section. -/
theorem isIBundleWithZeroSection_thickening :
    Manifold.IsIBundleWithZeroSection ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡∂ 2)
      (Prod.fst : surface × unitInterval → surface) (fun y => (y, unitInterval.half)) := fun b =>
  ⟨Bundle.Trivialization.prodFst surface unitInterval, mem_univ b, contMDiffOn_id, contMDiffOn_id,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- The band `roundBand` of the punctured half-plane sweeps out the annulus between the circles
of radii `4 / 11` and `4 / 3` about the puncture. -/
theorem bandSet_roundBand :
    bandSet (fun _ : Fin 1 => roundBand) =
      {x : surface | (4 / 11 : ℝ) ^ 2 ≤ (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 ∧
        (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 ≤ (4 / 3) ^ 2} := by
  have hlevel : ∀ (t : ℝ) (x : surface), (∃ s, roundBand (s, t) = x) ↔
      (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = levelRadius (t + 1 / 2) ^ 2 := fun t x => by
    have h := range_roundBand t
    rw [Set.ext_iff] at h
    exact h x
  have hbound : ∀ t : ℝ, |t| ≤ 1 →
      4 / 11 ≤ levelRadius (t + 1 / 2) ∧ levelRadius (t + 1 / 2) ≤ 4 / 3 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    have hden := levelRadius_den_pos (t + 1 / 2)
    unfold levelRadius
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith
    · rw [div_le_iff₀ hden]
      nlinarith
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have h := (hlevel t (roundBand (s, t))).1 ⟨s, rfl⟩
    obtain ⟨h1, h2⟩ := hbound t ht
    show (4 / 11 : ℝ) ^ 2 ≤ ((roundBand (s, t)).1.1 0 - 2) ^ 2 + (roundBand (s, t)).1.1 1 ^ 2 ∧
      ((roundBand (s, t)).1.1 0 - 2) ^ 2 + (roundBand (s, t)).1.1 1 ^ 2 ≤ (4 / 3) ^ 2
    rw [h]
    exact ⟨pow_le_pow_left₀ (by norm_num) h1 2, pow_le_pow_left₀ (levelRadius_pos _).le h2 2⟩
  · rintro ⟨h1, h2⟩
    have hcont : ContinuousOn (fun t : ℝ => levelRadius (t + 1 / 2) ^ 2) (Icc (-1 : ℝ) 1) :=
      ((contDiff_levelRadius.continuous.comp (continuous_id.add continuous_const)).pow
        2).continuousOn
    have hmem : (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 ∈
        Icc (levelRadius ((1 : ℝ) + 1 / 2) ^ 2) (levelRadius ((-1 : ℝ) + 1 / 2) ^ 2) := by
      have e1 : levelRadius ((1 : ℝ) + 1 / 2) = 4 / 11 := by
        unfold levelRadius
        norm_num
      have e2 : levelRadius ((-1 : ℝ) + 1 / 2) = 4 / 3 := by
        unfold levelRadius
        norm_num
      rw [e1, e2]
      exact ⟨h1, h2⟩
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hcont hmem
    obtain ⟨s, hs⟩ := (hlevel t x).2 hxt.symm
    exact ⟨0, s, t, abs_le.2 ht, hs⟩

/-- **Example: the blackboard framing of the circle about the puncture.**  In the product of the
punctured half-plane with the interval, some framing of the links of the surface has, as its
member at the class of the unit circle about the puncture, the flat annulus between the circles
of radii `4 / 11` and `4 / 3` about the puncture at the height `1 / 2`; its member at the class
of the empty link is the empty framed link. -/
theorem exists_isEssentialLinkFraming_flat_annulus :
    ∃ L : SmoothMulticurveClass surface →
        FramedLink ((𝓡∂ 2).prod (𝓡∂ 1)) (surface × unitInterval),
      IsEssentialLinkFraming Prod.fst (fun y => (y, unitInterval.half)) L ∧
      (L (SmoothMulticurveClass.mk _ isSmoothMulticurve_core) : Set (surface × unitInterval)) =
        {x | ((4 / 11 : ℝ) ^ 2 ≤ (x.1.1.1 0 - 2) ^ 2 + x.1.1.1 1 ^ 2 ∧
          (x.1.1.1 0 - 2) ^ 2 + x.1.1.1 1 ^ 2 ≤ (4 / 3) ^ 2) ∧ (x.2 : ℝ) = 1 / 2} ∧
      L (SmoothMulticurveClass.mk ∅ isSmoothMulticurve_empty) = ∅ := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp
  have hcore : (range fun s : ℝ => roundBand (s, -(1 / 2))) =
      (Subtype.val ⁻¹' Circle.circle 0 : Set surface) := by
    rw [range_roundBand, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, levelRadius_zero]
    ext x
    show (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = 1 ^ 2 ↔ (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - 0) ^ 2 = 1
    rw [sub_zero, one_pow]
  have hset : {x : surface | ∃ (_ : Fin 1) (t : ℝ), roundBand (t, 0) = x} =
      range fun s : ℝ => roundBand (s, 0) := by
    ext x
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hiso : SmoothIsotopic {x : surface | ∃ (_ : Fin 1) (t : ℝ), roundBand (t, 0) = x}
      (Subtype.val ⁻¹' Circle.circle 0) := by
    obtain ⟨Φ, h1, h0, hΦ⟩ := isBandFamily_roundBand.exists_isotopy_level
      (fun _ => 0) (fun _ => -(1 / 2)) (fun _ => by norm_num) (fun _ => by norm_num [abs_lt])
    refine ⟨Φ, h1, h0, ?_⟩
    rw [hset, ← hcore]
    exact hΦ 0
  have hc : {x : surface | ∃ (_ : Fin 1) (t : ℝ), roundBand (t, 0) = x} ∈
      SmoothMulticurveClass.mk _ isSmoothMulticurve_core :=
    (SmoothMulticurveClass.mem_mk_iff _).2 ⟨hiso.symm.isSmoothMulticurve isSmoothMulticurve_core,
      hiso⟩
  obtain ⟨L, hL, hLc⟩ := exists_isEssentialLinkFraming_blackboard hE
    isIBundleWithZeroSection_thickening isBandFamily_roundBand hc
  refine ⟨L, hL, ?_, apply_mk_empty hL isSmoothMulticurve_empty⟩
  rw [hLc, bandSet_roundBand]
  ext ⟨y, u⟩
  constructor
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
    exact ⟨hz, rfl⟩
  · rintro ⟨hy, hu⟩
    exact ⟨y, hy, Prod.ext rfl (Subtype.ext hu.symm)⟩

/-- **Non-example.**  In the product of the punctured half-plane with the interval no constant
family is a framing of the links of the surface: the class of the circle about the puncture is
not the class of the empty link. -/
theorem not_isEssentialLinkFraming_const
    (B : FramedLink ((𝓡∂ 2).prod (𝓡∂ 1)) (surface × unitInterval)) :
    ¬ IsEssentialLinkFraming (Prod.fst : surface × unitInterval → surface)
      (fun y => (y, unitInterval.half)) (fun _ => B) := fun h =>
  mk_empty_ne_mk_core isSmoothMulticurve_empty isSmoothMulticurve_core
    (eq_mk_empty_of_forall_eq h (fun _ _ => rfl) isSmoothMulticurve_empty _).symm

/-- **Non-example.**  With a constant map in the place of the projection, the product of the
punctured half-plane with the interval has no framing of the links of the surface: the level
`1 / 2` is not a section of a constant map. -/
theorem not_isEssentialLinkFraming_const_proj (y₀ : surface)
    (L : SmoothMulticurveClass surface →
      FramedLink ((𝓡∂ 2).prod (𝓡∂ 1)) (surface × unitInterval)) :
    ¬ IsEssentialLinkFraming (fun _ : surface × unitInterval => y₀)
      (fun y => (y, unitInterval.half)) L := by
  intro h
  have h1 : y₀ = roundBand (0, 0) := proj_section h _
  have h2 : y₀ = roundBand (0, 1 / 2) := proj_section h _
  have h3 := (eq_of_roundBand_eq (by norm_num) (by norm_num) (h1.symm.trans h2)).1
  norm_num at h3

end PuncturedPlane

end Skein.EssentialLinkFramingSanity
