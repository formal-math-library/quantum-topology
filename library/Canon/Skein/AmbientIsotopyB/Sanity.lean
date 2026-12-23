/-
Tests for ambient isotopy of subsets of a manifold.
-/
import Canon.Skein.AmbientIsotopyB
import Canon.Knot.Ambient
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Curl
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FamilyProduct
import Canon.Lemmas.AdditionalLemmas.AnnulusRotation
import Canon.Manifold.CompactIsotopy
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.FigureEightTwist
import Canon.Lemmas.Knot.AmbientWitnesses
import Canon.Lemmas.Skein.AmbientTranslation

/-!
# Tests for ambient isotopy with compact support

* The relation is an equivalence; ambient isotopic subsets are homeomorphic, with homeomorphic
  complements, and only the empty set is ambient isotopic to the empty set.
* Comparison with the other ambient relations of the library: the stages of an ambient isotopy
  form a smooth family of diffeomorphisms, a compactly supported isotopy in the sense of
  `Manifold.IsCompactlySupportedIsotopy`, so ambient isotopic subsets are ambient isotopic in
  the topological sense of `Knot.AmbientIsotopic`, and a map with image `S` is smoothly ambient
  isotopic (`Knot.SmoothAmbientIsotopic`) to a map with image `T`.  On a manifold without boundary
  the converse holds: a smooth family of diffeomorphisms with compact support is an ambient isotopy,
  and only the times between `0` and `1` matter.
* Links: isotopic links of a finite-dimensional normed space have ambient isotopic images, also
  when the isotopy is given by a smooth family of diffeomorphisms without compact support.  The
  curl is ambient isotopic to the round circle in Euclidean `3`-space, the trefoils on tori of
  different radii to each other and the figure-eight knot to its mirror image; the trefoil is not
  ambient isotopic to the round circle, nor one round circle to two.
* Translates: a compact subset of a finite-dimensional normed space is ambient isotopic to its
  translates, for example the unit circle of Euclidean `3`-space, by translations which are cut off
  far away.
* The compact support matters for subsets which are not compact: translations carry the integers
  to the half-integers and a line of the plane to a parallel line, but no ambient isotopy with
  compact support does.
* The boundary may move: any two points of a boundary circle of the annulus are ambient isotopic.
-/

namespace Skein

namespace AmbientIsotopicSanity

open scoped Manifold ContDiff
open Set

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Ambient isotopy is an equivalence relation on the subsets of a manifold. -/
theorem equivalence_ambientIsotopic : Equivalence (AmbientIsotopic I (M := M)) :=
  ⟨AmbientIsotopic.refl, AmbientIsotopic.symm, AmbientIsotopic.trans⟩

/-- The stages of an ambient isotopy: a smooth family of diffeomorphisms of the manifold, starting
at the identity, all equal to the identity outside one compact set, whose stage at time `1`
carries the first subset onto the second. -/
theorem exists_diffeomorph_family {S T : Set M} (h : AmbientIsotopic I S T) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 '' S = T ∧
      ∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x := by
  obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, rfl⟩ := h
  have hsymm : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have key : ∀ t x, (t, (Φ (t, x)).2) = Φ (t, x) := fun t x => Prod.ext (h1 (t, x)).symm rfl
  have keys : ∀ t y, (t, (Φ.symm (t, y)).2) = Φ.symm (t, y) := fun t y =>
    Prod.ext (hsymm (t, y)).symm rfl
  refine ⟨fun t =>
    { toFun := fun x => (Φ (t, x)).2
      invFun := fun y => (Φ.symm (t, y)).2
      left_inv := fun x => by
        change (Φ.symm (t, (Φ (t, x)).2)).2 = x
        rw [key, Φ.symm_apply_apply]
      right_inv := fun y => by
        change (Φ (t, (Φ.symm (t, y)).2)).2 = y
        rw [keys, Φ.apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun :=
        contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) },
    contMDiff_snd.comp Φ.contMDiff, ?_, rfl, K, hK, fun t x hx => ?_⟩
  · ext x
    change (Φ (0, x)).2 = x
    rw [h0]
  · change (Φ (t, x)).2 = x
    rw [hKΦ t x hx]

/-- The stages of an ambient isotopy form a compactly supported isotopy of the manifold, in the
sense of `Manifold.IsCompactlySupportedIsotopy`, whose stage at time `1` carries the first subset
onto the second. -/
theorem exists_isCompactlySupportedIsotopy {S T : Set M} (h : AmbientIsotopic I S T) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, Manifold.IsCompactlySupportedIsotopy I ψ ∧ ψ 1 '' S = T := by
  obtain ⟨ψ, hψ, h0, h1, hK⟩ := exists_diffeomorph_family h
  exact ⟨ψ, ⟨hψ, h0, hK⟩, h1⟩

/-- Ambient isotopic subsets are ambient isotopic in the topological sense of
`Knot.AmbientIsotopic`: the stages of the isotopy between the times `0` and `1` form a continuous
family of homeomorphisms. -/
theorem knotAmbientIsotopic_of_ambientIsotopic {S T : Set M} (h : AmbientIsotopic I S T) :
    Knot.AmbientIsotopic S T := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_diffeomorph_family h
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, hψ1⟩
  · exact hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · ext x
    change ψ 0 x = x
    rw [hψ0]
    rfl

/-- A map into a Hausdorff smooth manifold whose image is ambient isotopic to a subset `T` is
smoothly ambient isotopic, in the sense of `Knot.SmoothAmbientIsotopic`, to a map with image
`T`. -/
theorem exists_smoothAmbientIsotopic [IsManifold I ∞ M] [T2Space M] {X : Type*} {f : X → M}
    {T : Set M} (h : AmbientIsotopic I (range f) T) :
    ∃ g : X → M, Knot.SmoothAmbientIsotopic I f g ∧ range g = T := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_diffeomorph_family h
  exact ⟨ψ 1 ∘ f, ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩, by rw [range_comp, hψ1]⟩

/-- Ambient isotopic subsets are homeomorphic, and so are their complements. -/
theorem nonempty_homeomorph {S T : Set M} (h : AmbientIsotopic I S T) :
    Nonempty (S ≃ₜ T) ∧ Nonempty ((Sᶜ : Set M) ≃ₜ (Tᶜ : Set M)) := by
  obtain ⟨ψ, -, -, rfl, -⟩ := exists_diffeomorph_family h
  refine ⟨⟨(ψ 1).toHomeomorph.image S⟩, ⟨((ψ 1).toHomeomorph.image Sᶜ).trans
    (Homeomorph.setCongr ?_)⟩⟩
  exact image_compl_eq (ψ 1).bijective

/-- Only the empty set is ambient isotopic to the empty set. -/
theorem ambientIsotopic_empty_iff {T : Set M} : AmbientIsotopic I ∅ T ↔ T = ∅ := by
  constructor
  · rintro ⟨Φ, -, -, -, rfl⟩
    exact image_empty _
  · rintro rfl
    exact AmbientIsotopic.refl ∅

end General

section Boundaryless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- On a manifold without boundary, a smooth family of diffeomorphisms which starts at the identity
and whose members are the identity outside one compact set is an ambient isotopy: every subset is
ambient isotopic to its image under the member of the family at time `1`.  The inverses of the
members depend smoothly on the time by the inverse function theorem. -/
theorem ambientIsotopic_image_of_family (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) {K : Set M} (hK : IsCompact K)
    (hψK : ∀ t, ∀ x ∉ K, ψ t x = x) (S : Set M) : AmbientIsotopic I S (ψ 1 '' S) := by
  obtain ⟨Φ, hΦ⟩ := FurtherNotions.KirbyIsotopy.exists_diffeomorph_prod ψ hψ
  exact ⟨Φ, fun p => by rw [hΦ], fun x => by rw [hΦ, h0]; rfl,
    ⟨K, hK, fun t x hx => by rw [hΦ, hψK t x hx]⟩, image_congr fun x _ => by rw [hΦ]⟩

/-- On a manifold without boundary, two subsets are ambient isotopic exactly when a smooth family of
diffeomorphisms of the manifold, starting at the identity and with all members equal to the identity
outside one compact set, carries at time `1` the first onto the second: the diffeomorphism of the
product with the line of times and the family of its stages are the same datum. -/
theorem ambientIsotopic_iff_exists_family {S T : Set M} :
    AmbientIsotopic I S T ↔
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 '' S = T ∧
        ∃ K : Set M, IsCompact K ∧ ∀ t, ∀ x ∉ K, ψ t x = x := by
  constructor
  · exact exists_diffeomorph_family
  · rintro ⟨ψ, hψ, h0, rfl, K, hK, hψK⟩
    exact ambientIsotopic_image_of_family ψ hψ h0 hK hψK S

/-- On a manifold without boundary, ambient isotopy is the relation given by the compactly supported
isotopies of `Manifold.IsCompactlySupportedIsotopy`: two subsets are ambient isotopic exactly when
the stage at time `1` of such an isotopy carries the first onto the second. -/
theorem ambientIsotopic_iff_exists_isCompactlySupportedIsotopy {S T : Set M} :
    AmbientIsotopic I S T ↔
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, Manifold.IsCompactlySupportedIsotopy I ψ ∧ ψ 1 '' S = T := by
  rw [ambientIsotopic_iff_exists_family]
  exact ⟨fun ⟨ψ, hψ, h0, h1, hK⟩ => ⟨ψ, ⟨hψ, h0, hK⟩, h1⟩,
    fun ⟨ψ, ⟨hψ, h0, hK⟩, h1⟩ => ⟨ψ, hψ, h0, h1, hK⟩⟩

/-- Only the times between `0` and `1` matter.  On a manifold without boundary, two subsets are
ambient isotopic exactly when there are diffeomorphisms `ψ t` of the manifold, with
`(t, x) ↦ ψ t x` smooth for `0 ≤ t ≤ 1`, which start at the identity, are the identity outside one
compact set for `0 ≤ t ≤ 1`, and carry at time `1` the first subset onto the second. -/
theorem ambientIsotopic_iff_exists_family_Icc {S T : Set M} :
    AmbientIsotopic I S T ↔
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2)
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) ∧
        ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 '' S = T ∧
        ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, ψ t x = x := by
  rw [ambientIsotopic_iff_exists_family]
  constructor
  · rintro ⟨ψ, hψ, h0, h1, K, hK, hψK⟩
    exact ⟨ψ, hψ.contMDiffOn, h0, h1, K, hK, fun t _ => hψK t⟩
  · rintro ⟨ψ, hψ, h0, h1, K, hK, hψK⟩
    have hσ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        fun p : ℝ × M => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hmem : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    refine ⟨fun t => ψ (Real.smoothTransition t),
      hψ.comp_contMDiff hσ fun p => ⟨hmem p.1, mem_univ _⟩, ?_, ?_,
      K, hK, fun t x hx => hψK _ (hmem t) x hx⟩
    · simpa using h0
    · simpa using h1

end Boundaryless

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Isotopic links have ambient isotopic images.**  If two links of a finite-dimensional normed
space are joined by a smooth family of links, an ambient isotopy with compact support carries the
image of the first onto the image of the second: this is the isotopy extension theorem. -/
theorem ambientIsotopic_carrier_of_isotopic {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, E) E n}
    (h : L.IsotopicB L') : AmbientIsotopic 𝓘(ℝ, E) L.carrier L'.carrier := by
  obtain ⟨ψ, hψ, hψ0, hψ1, K, hK, hψK⟩ := h.exists_diffeomorph_family
  rw [← Knot.Link.image_carrier_eq_of_forall hψ1]
  exact ambientIsotopic_image_of_family ψ hψ hψ0 hK hψK _

/-- For links of a finite-dimensional normed space the compact support costs nothing: if a smooth
family of diffeomorphisms of the space starting at the identity, with no condition of support,
carries the first link to the second, parameter by parameter, then the images of the links are
ambient isotopic. -/
theorem ambientIsotopic_carrier_of_smoothAmbientIsotopic {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, E) E n}
    (h : Knot.SmoothAmbientIsotopic 𝓘(ℝ, E) (fun p : Fin n × ℝ => L p.1 p.2)
      fun p => L' p.1 p.2) :
    AmbientIsotopic 𝓘(ℝ, E) L.carrier L'.carrier :=
  ambientIsotopic_carrier_of_isotopic (Knot.Link.isotopic_of_smoothAmbientIsotopic h)

/-- Isotopy extension with the hypotheses spelled out: let `γ u t` be smooth in `(u, t)` and, for
every `0 ≤ u ≤ 1`, let the curve `γ u` be a knot, that is, have period `2π`, nowhere vanishing
velocity and be injective modulo the period.  Then the images of `γ 0` and of `γ 1` are ambient
isotopic. -/
theorem ambientIsotopic_range_of_curveFamily {γ : ℝ → ℝ → E}
    (hγ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2))
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (γ u) (2 * Real.pi))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (γ u) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, γ u s = γ u t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    AmbientIsotopic 𝓘(ℝ, E) (range (γ 0)) (range (γ 1)) := by
  obtain ⟨ψ, hψ, h0, h1, K, hK, hψK⟩ := Knot.exists_diffeomorph_family_of_curveFamily_Icc
    (ι := Unit) (F := fun u _ => γ u) (fun _ => hγ) (fun u hu _ => hper u hu)
    (fun u hu _ => hderiv u hu) (fun u hu _ _ s t h => ⟨rfl, hinj u hu s t h⟩)
  have e : ψ 1 '' range (γ 0) = range (γ 1) := by
    rw [← range_comp]
    exact congrArg range (funext fun t => h1 () t)
  rw [← e]
  exact ambientIsotopic_image_of_family ψ (Knot.Link.contMDiff_prod_self_iff_contDiff.mpr hψ) h0
    hK hψK _

/-- A compact subset of a finite-dimensional normed space is ambient isotopic to its translates. -/
theorem ambientIsotopic_translate {S : Set E} (hS : IsCompact S) (v : E) :
    AmbientIsotopic 𝓘(ℝ, E) S ((· + v) '' S) :=
  exists_isotopy_image_add hS v

end NormedSpace

section Examples

/-- A real example with an explicit isotopy: the unit circle `t ↦ (cos t, sin t, 0)` of Euclidean
`3`-space is ambient isotopic to its translate by any vector, by translations which are cut off far
away from the circle. -/
theorem ambientIsotopic_circle_translate (v : EuclideanSpace ℝ (Fin 3)) :
    AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] + v : EuclideanSpace ℝ (Fin 3))) := by
  have h := ambientIsotopic_translate isCompact_circle v
  rwa [← range_comp] at h

/-- A real example in Euclidean `3`-space: the curl `t ↦ (cos t, sin 2t, sin t)`, a closed curve
which is not plane, is ambient isotopic to the unit circle `t ↦ (cos t, sin t, 0)` of the
horizontal plane. -/
theorem ambientIsotopic_curl_circle :
    AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin (2 * t), Real.sin t] : EuclideanSpace ℝ (Fin 3)))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  have h := ambientIsotopic_carrier_of_isotopic Knot.curl_isotopic_unknot
  rw [Knot.carrier_unknot_eq_range] at h
  have hc : Knot.curl.carrier = range Knot.curlCurve := by
    ext x
    simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  rw [hc] at h
  exact h

/-- A knotted curve is not ambient isotopic to a round circle: the trefoil
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` on a torus of revolution in Euclidean
`3`-space is not ambient isotopic to the unit circle of the horizontal plane, although the two
sets are homeomorphic. -/
theorem not_ambientIsotopic_trefoil_circle :
    ¬ AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h' := knotAmbientIsotopic_of_ambientIsotopic h
  refine Knot.not_ambientIsotopic_leftTrefoil_unknot ?_
  rw [Knot.carrier_leftTrefoil_eq_range, Knot.carrier_unknot_eq_range]
  exact h'

/-- The compact support is a restriction for subsets which are not compact.  On the real line the
translations `x ↦ x + t / 2` form a smooth family of diffeomorphisms starting at the identity
which carries the integers to the half-integers, so the two inclusions are smoothly ambient
isotopic in the sense of `Knot.SmoothAmbientIsotopic`; but no ambient isotopy with compact
support carries the set of integers onto the set of half-integers, because it fixes all large
integers. -/
theorem smoothAmbientIsotopic_and_not_ambientIsotopic_integers :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, ℝ) (fun n : ℤ => (n : ℝ)) (fun n : ℤ => (n : ℝ) + 1 / 2) ∧
      ¬ AmbientIsotopic 𝓘(ℝ, ℝ) (range fun n : ℤ => (n : ℝ))
        (range fun n : ℤ => (n : ℝ) + 1 / 2) := by
  constructor
  · refine ⟨inferInstance, inferInstance, fun t =>
      { toFun := fun x => x + t / 2
        invFun := fun x => x - t / 2
        left_inv := fun x => by ring
        right_inv := fun x => by ring
        contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
        contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const) },
      ?_, ?_, ?_⟩
    · exact Knot.Link.contMDiff_prod_self_iff_contDiff.mpr
        (contDiff_snd.add (contDiff_fst.div_const 2))
    · ext x
      change x + 0 / 2 = x
      ring
    · funext n
      change (n : ℝ) + 1 / 2 = (n : ℝ) + 1 / 2
      rfl
  · rintro ⟨Φ, -, -, ⟨K, hK, hKΦ⟩, hT⟩
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    have hn : ((⌈r⌉ + 1 : ℤ) : ℝ) ∉ K := by
      intro hmem
      have h1 := hr _ hmem
      have h2 : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
      have h3 : (0 : ℝ) ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := by
        have : (0 : ℝ) ≤ r := le_trans (norm_nonneg _) h1
        push_cast
        linarith
      rw [Real.norm_of_nonneg h3] at h1
      push_cast at h1
      linarith
    have hmem : ((⌈r⌉ + 1 : ℤ) : ℝ) ∈ range fun n : ℤ => (n : ℝ) + 1 / 2 := by
      rw [← hT]
      refine ⟨((⌈r⌉ + 1 : ℤ) : ℝ), ⟨⌈r⌉ + 1, rfl⟩, ?_⟩
      change (Φ (1, ((⌈r⌉ + 1 : ℤ) : ℝ))).2 = _
      rw [hKΦ 1 _ hn]
    obtain ⟨m, hm⟩ := hmem
    have h2 : (2 * m + 1 : ℤ) = 2 * (⌈r⌉ + 1) := by
      have : ((2 * m + 1 : ℤ) : ℝ) = ((2 * (⌈r⌉ + 1) : ℤ) : ℝ) := by
        push_cast
        push_cast at hm
        linarith
      exact_mod_cast this
    omega

/-- A family of real examples: the trefoils
`t ↦ ((u + cos 3t) cos 2t, (u + cos 3t) sin 2t, sin 3t)` with `u > 1` are all ambient isotopic to
the trefoil with `u = 2`, the family being an isotopy through knots. -/
theorem ambientIsotopic_trefoils {u : ℝ} (hu : 1 < u) :
    AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
        (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] : EuclideanSpace ℝ (Fin 3)))
      (range fun t : ℝ => (!₂[(u + Real.cos (3 * t)) * Real.cos (2 * t),
        (u + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)] :
          EuclideanSpace ℝ (Fin 3))) := by
  have hmem : ∀ v ∈ Icc (0 : ℝ) 1, 1 < 2 + v * (u - 2) := by
    intro v hv
    have h1 : 0 ≤ v * (u - 1) := mul_nonneg hv.1 (sub_nonneg.2 hu.le)
    rcases hv.2.lt_or_eq with h | rfl
    · linarith
    · linarith
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 + p.1 * (u - 2), p.2) :=
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
  have h := ambientIsotopic_range_of_curveFamily
    (γ := fun v t => Knot.trefoilFamily (2 + v * (u - 2)) t)
    (Knot.contDiff_trefoilFamily_uncurry.comp hc)
    (fun v _ => Knot.periodic_trefoilFamily _)
    (fun v hv t => Knot.deriv_trefoilFamily_ne_zero (hmem v hv) t)
    (fun v hv s t h => Knot.trefoilFamily_injective (hmem v hv) h)
  simpa [Knot.trefoilFamily] using h

/-- A knotted real example: the figure-eight knot
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is ambient isotopic to its mirror image
in the horizontal plane, an explicit family of knots joining the two. -/
theorem ambientIsotopic_figureEight_mirror :
    AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)] : EuclideanSpace ℝ (Fin 3)))
      (range fun t : ℝ => (!₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
        (2 + Real.cos (2 * t)) * Real.sin (3 * t), -Real.sin (4 * t)] :
          EuclideanSpace ℝ (Fin 3))) := by
  have h := ambientIsotopic_range_of_curveFamily (γ := Knot.figureEightTwist)
    Knot.contDiff_figureEightTwist (fun u _ => Knot.periodic_figureEightTwist u)
    (fun u _ t => Knot.deriv_figureEightTwist_ne_zero u t)
    (fun u _ s t h => Knot.figureEightTwist_injective u h)
  have e0 : Knot.figureEightTwist 0 = fun t : ℝ => (!₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
      (2 + Real.cos (2 * t)) * Real.sin (3 * t), Real.sin (4 * t)] : EuclideanSpace ℝ (Fin 3)) :=
    funext fun t => Knot.figureEightTwist_zero t
  have e1 : Knot.figureEightTwist 1 = fun t : ℝ => (!₂[(2 + Real.cos (2 * t)) * Real.cos (3 * t),
      (2 + Real.cos (2 * t)) * Real.sin (3 * t), -Real.sin (4 * t)] :
        EuclideanSpace ℝ (Fin 3)) :=
    funext fun t => (Knot.figureEightTwist_one t).trans (by ext i; fin_cases i <;> rfl)
  rw [e0, e1] at h
  exact h

/-- A knot is not ambient isotopic to a link of two components: the round circle
`t ↦ (cos t, sin t, 0)` is not ambient isotopic to its union with the round circle
`t ↦ (5 + cos t, sin t, 0)`, the first set being connected and the second not. -/
theorem not_ambientIsotopic_circle_two_circles :
    ¬ AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (range fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (range (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) ∪
        range fun t : ℝ => (!₂[5 + Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [← Knot.AmbientWitness.roundCircle_zero_one, ← Knot.AmbientWitness.roundCircle_five_one]
  intro h
  obtain ⟨ψ, -, -, h1, -⟩ := exists_diffeomorph_family h
  exact Knot.AmbientWitness.not_isConnected_two_circles
    (h1 ▸ (Knot.AmbientWitness.isConnected_roundCircle 0 1).image (ψ 1)
      (ψ 1).continuous.continuousOn)

/-- The compact support also matters for curves of a surface which are not compact: in the plane
the lines `y = 0` and `y = 1` are not ambient isotopic, although the translations
`(x, y) ↦ (x, y + t)` form a smooth isotopy of the plane moving the first line onto the second.
An ambient isotopy fixes the points outside a compact set, among them points of the first line,
and these do not lie on the second. -/
theorem not_ambientIsotopic_parallel_lines :
    ¬ AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} := by
  rintro ⟨Φ, -, -, ⟨K, hK, hKΦ⟩, h⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hp : (!₂[r + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∉ K := by
    intro hmem
    have h1 := hr hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := (PiLp.norm_apply_le (!₂[r + 1, 0] : EuclideanSpace ℝ (Fin 2)) 0).trans h1
    simp only [Real.norm_eq_abs] at h2
    have h3 : |r + 1| ≤ r := by simpa using h2
    linarith [le_abs_self (r + 1)]
  have hmem : (!₂[r + 1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} := by
    rw [← h]
    exact ⟨!₂[r + 1, 0], by simp, congrArg Prod.snd (hKΦ 1 _ hp)⟩
  simp at hmem

/-- An ambient isotopy may move the boundary of the manifold: in the annulus `S¹ × [0, 1]` any two
points of the boundary circle `S¹ × {0}` are ambient isotopic, by a rotation of the annulus. -/
theorem ambientIsotopic_annulus_boundary_points (z w : Circle) :
    AmbientIsotopic ((𝓡 1).prod (𝓡∂ 1)) ({(z, 0)} : Set (Circle × Icc (0 : ℝ) 1)) {(w, 0)} :=
  AdditionalLemmas.Annulus.ambientIsotopic_boundary_points z w

end Examples

end

end AmbientIsotopicSanity

end Skein
