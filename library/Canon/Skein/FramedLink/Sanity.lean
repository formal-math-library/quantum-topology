/-
Tests and examples for framed links, their isotopy and their isotopy classes.
-/
import Canon.Skein.FramedLink
import Canon.Skein.AmbientIsotopyB
import Canon.Lemmas.SharedLemmasB.SkeinClasses
import Canon.Lemmas.SharedLemmasB.SkeinTubes
import Canon.Lemmas.Manifold.CubicLine
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Lemmas.Skein.AxisCylinders
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.CylinderBands
import Canon.Lemmas.Skein.CylinderSets
import Canon.Lemmas.Skein.EdgeFlatCylinder
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.HalfTwistedBand
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.MoebiusBand
import Canon.Lemmas.Skein.PlanarAnnuli
import Canon.Lemmas.Skein.RoughCylinder
import Canon.Lemmas.Skein.TwistedBand
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Tests for framed links

The examples are round cylinders about the vertical axis of the thickened plane
`(ℝ × ℝ) × ℝ`: `cylinderStack n` is the framed link of `n` unit cylinders stacked along the
axis, and `unitCylinder` is the single cylinder between the heights `-1` and `1`.

* Framed links: the cylinders are framed links with the expected points; every framed link of a
  Hausdorff manifold is compact, lies in the interior and is homeomorphic to a finite disjoint
  union of annuli `Circle × [-1, 1]`, as many as the bands of any family sweeping it out.  The
  whole space, an unbounded cylinder, a single point and the unit circle are not framed links,
  the real line has no framed link but the empty one, and a cylinder parametrised without being
  immersed, in the middle or along an edge, is not a family of bands, nor is a flat torus.  A
  Möbius band in space is not a framed link.
* The ambient space: a charted space has a framed link exactly when it is a Hausdorff smooth
  manifold; the line with two origins and the line with the cubing chart have none, and a framed
  link is closed.
* Isotopy: it is an equivalence relation; cylinders over the unit circle at any two heights are
  isotopic; framed links moved onto each other by an ambient isotopy with compact support are
  isotopic; isotopic framed links have the same number of components, so the stacks of `n` and of
  `m` cylinders are isotopic only for `n = m`, and the empty link is isotopic only to itself.
  The number of components does not decide isotopy, and bands may not cross during an isotopy:
  in the plane `ℂ`, two concentric round annuli are not isotopic to two round annuli side by side.
  Isotopy depends on the manifold: the cylinder around the vertical axis of `ℂ × ℝ` and a cylinder
  beside it are isotopic in `ℂ × ℝ`, but not in the complement of the axis (`axisComplement`).
* Isotopy in a 3-manifold: it is ambient isotopy (the isotopy extension theorem).  In an oriented
  3-manifold the framed links are the annuli of framed links given by tubes (the type `FramedLink`
  outside the namespace `Skein`), isotopic ones those of isotopic ones.
* Curves with a normal field: a framed link in the sense of `Knot.FramedLink` sweeps out framed
  links by its thin bands, isotopic ones when the curves with their fields are isotopic, and
  every framed link of a normed space is isotopic to such a thin band.  The flat annulus around
  the unit circle of a plane of `ℝ³` (the blackboard framing) and the cylinder over it (the
  vertical framing) are isotopic.
* Diagrams: the blackboard bands of a link over a plane diagram are framed links, and their
  isotopy class depends only on the diagram; the figure eight with its crossing is an example.
* The framing: the annuli around the unit circle of `ℝ³` with `k` full twists
  (`twistedAnnulus k`) are framed links with one and the same core, and they are isotopic only
  for equal numbers of twists, so the framing is part of the isotopy class.
* Isotopy classes: two framed links have the same class exactly when they are isotopic; the
  number of components is a function of the class, and not an injective one in the plane; the
  class of the empty link contains no other link; the thickened plane has infinitely many classes
  and the real line exactly one.
-/

namespace Skein

namespace FramedLinkSanity

open scoped Manifold ContDiff Topology
open Set

noncomputable section

/-! ### The cylinders -/

/-- The bands of `n` round cylinders of radius `1` about the vertical axis of the thickened plane:
the `i`-th band wraps the strip once around the unit circle, at the heights from `3 i - 1` to
`3 i + 1`. -/
def cylinderBands (n : ℕ) (i : Fin n) : ℝ × ℝ → (ℝ × ℝ) × ℝ :=
  verticalBand unitCircleCurve (fun _ => 3 * (i : ℝ)) 1

/-- The cylinders are a family of pairwise disjoint embedded annuli. -/
theorem isBandFamily_cylinderBands (n : ℕ) :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (cylinderBands n) :=
  bandConditions_cylinders (fun i : Fin n => 3 * (i : ℝ)) one_ne_zero (W := {t | |t| ≤ 1})
    fun i j t ht t' ht' h => by
      have h1 := abs_le.1 (show |t| ≤ 1 from ht)
      have h2 := abs_le.1 (show |t'| ≤ 1 from ht')
      have h3 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
      have h4 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
      have h5 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h3
      have h6 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h4
      exact Fin.ext (by omega)

/-- The framed link of `n` round cylinders of radius `1` about the vertical axis of the thickened
plane, the `i`-th of them between the heights `3 i - 1` and `3 i + 1`. -/
def cylinderStack (n : ℕ) : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) where
  carrier := bandSet (cylinderBands n)
  exists_bands := ⟨n, cylinderBands n, isBandFamily_cylinderBands n, rfl⟩

/-- The round cylinder of radius `1` about the vertical axis of the thickened plane, between the
heights `-1` and `1`, as a framed link. -/
def unitCylinder : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) :=
  cylinderStack 1

-- inhabitant: FramedLink unitCylinder

/-- The points of the stack of `n` cylinders: the points over the unit circle whose height is
within `1` of one of the heights `0, 3, …, 3 (n - 1)`. -/
theorem coe_cylinderStack (n : ℕ) :
    (cylinderStack n : Set ((ℝ × ℝ) × ℝ)) =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i : Fin n, |x.2 - 3 * (i : ℝ)| ≤ 1} := by
  show bandSet (fun i : Fin n => verticalBand unitCircleCurve (fun _ => 3 * (i : ℝ)) 1) = _
  rw [bandSet_verticalBand_const (fun _ : Fin n => unitCircleCurve) (fun i : Fin n => 3 * (i : ℝ))
    (r := fun _ => 1) fun _ => one_pos, range_unitCircleCurve]
  ext x
  simp only [mem_iUnion, mem_prod, mem_ofPred_eq, mem_Icc, abs_le]
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨h1, i, by linarith, by linarith⟩
  · rintro ⟨h1, i, h2, h3⟩
    exact ⟨i, h1, by linarith, by linarith⟩

/-- The points of the unit cylinder: the points over the unit circle of height between `-1` and
`1`. -/
theorem coe_unitCylinder :
    (unitCylinder : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ |x.2| ≤ 1} := by
  rw [unitCylinder, coe_cylinderStack]
  ext x
  simp

/-- Bands are immersed.  The cylinder with its width coordinate cubed,
`(s, t) ↦ (cos 2πs, sin 2πs, t ^ 3)`, is smooth, injective up to the period, and the set that it
sweeps out is a framed link, the unit cylinder; but it is not a family of bands, because its
differential is not injective along the core `t = 0`. -/
theorem not_isBandFamily_cubicCylinder :
    (∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
        (L : Set ((ℝ × ℝ) × ℝ)) = bandSet fun (_ : Fin 1) (p : ℝ × ℝ) =>
          ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), p.2 ^ 3)) ∧
      ¬IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) (p : ℝ × ℝ) =>
        ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), p.2 ^ 3) :=
  ⟨⟨unitCylinder, coe_unitCylinder.trans setOf_cubicCylinder.symm⟩,
    fun hb => not_injective_mfderiv_cubicCylinder 0 (hb.2.2.1 0 0 0 (by norm_num))⟩

/-- Bands are infinitely differentiable.  The round cylinder with its width coordinate replaced by
`t + t |t|` is periodic, immersed and injective up to the period, but it is only once continuously
differentiable and is not a family of bands. -/
theorem not_isBandFamily_roughCylinder :
    ¬IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) (p : ℝ × ℝ) =>
      ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), p.2 + p.2 * |p.2|) :=
  fun hb => not_contMDiff_roughCylinder (hb.1 0)

/-- Bands are immersed along their edges too.  The round cylinder with width coordinate
`3 t - t ^ 3` is smooth, immersed on the open strip and injective on the closed one up to the
period, but it is not a family of bands, because its differential is not injective at `t = 1`. -/
theorem not_isBandFamily_edgeFlatCylinder :
    ¬IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => edgeFlatCylinder :=
  fun hb => not_injective_mfderiv_edgeFlatCylinder 0 (hb.2.2.1 0 0 1 (by norm_num))

/-- A band `(s, t) ↦ (unitCircleCurve s, g t)` whose width coordinate takes exactly the values in
`[-2, 2]` on `[-1, 1]` sweeps out a framed link, the cylinder between the heights `-2` and `2`. -/
theorem exists_coe_eq_bandSet_of_image {g : ℝ → ℝ} (hg : g '' Icc (-1) 1 = Icc (-2) 2) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) =
        bandSet fun (_ : Fin 1) (p : ℝ × ℝ) => (unitCircleCurve p.1, g p.2) := by
  have hb := bandConditions_cylinders (fun _ : Fin 1 => (0 : ℝ)) two_ne_zero
    (W := {t | |t| ≤ 1}) fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  refine ⟨⟨_, 1, _, hb, rfl⟩, ?_⟩
  show bandSet (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 2) = _
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => unitCircleCurve) 0 two_pos, iUnion_const,
    zero_sub, zero_add, ← hg]
  ext x
  simp [bandSet, Prod.ext_iff, abs_le]
  grind

/-- The set swept out by the rough cylinder is a framed link, and yet the rough cylinder is not a
family of bands: framed links are parametrised by smooth bands. -/
theorem framedLink_roughCylinder_not_isBandFamily :
    (∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
        (L : Set ((ℝ × ℝ) × ℝ)) = bandSet fun (_ : Fin 1) (p : ℝ × ℝ) =>
          ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), p.2 + p.2 * |p.2|)) ∧
      ¬IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) (p : ℝ × ℝ) =>
        ((Real.cos (2 * Real.pi * p.1), Real.sin (2 * Real.pi * p.1)), p.2 + p.2 * |p.2|) := by
  refine ⟨exists_coe_eq_bandSet_of_image (g := fun t => t + t * |t|) ?_,
    not_isBandFamily_roughCylinder⟩
  have hc : Continuous fun t : ℝ => t + t * |t| := by fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (strictMono_add_mul_abs.monotone.monotoneOn _)]
  norm_num

/-- The set swept out by the cylinder flattened at its edges is a framed link, and yet that
cylinder is not a family of bands: framed links are parametrised by bands immersed up to their
edges. -/
theorem framedLink_edgeFlatCylinder_not_isBandFamily :
    (∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
        (L : Set ((ℝ × ℝ) × ℝ)) = bandSet fun _ : Fin 1 => edgeFlatCylinder) ∧
      ¬IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => edgeFlatCylinder := by
  refine ⟨exists_coe_eq_bandSet_of_image (g := fun t => 3 * t - t ^ 3) ?_,
    not_isBandFamily_edgeFlatCylinder⟩
  have hc : Continuous fun t : ℝ => 3 * t - t ^ 3 := by fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn (by norm_num) fun a ha b hb hab => by
    show 3 * a - a ^ 3 ≤ 3 * b - b ^ 3
    have h3 : 0 ≤ 3 - (a ^ 2 + a * b + b ^ 2) := by nlinarith [ha.1, ha.2, hb.1, hb.2]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) h3]]
  norm_num

/-- Bands do not close up across their width.  The flat torus
`(s, t) ↦ (exp 2πis, exp 2πit)` in `ℂ × ℂ` is periodic and immersed, but the points of a strip
with second coordinates `0` and `1` go to the same point: it is not a family of bands. -/
theorem not_isBandFamily_torus :
    ¬IsBandFamily 𝓘(ℝ, ℂ × ℂ) fun (_ : Fin 1) (p : ℝ × ℝ) =>
      (Complex.exp (2 * Real.pi * p.1 * Complex.I), Complex.exp (2 * Real.pi * p.2 * Complex.I)) :=
  fun hb => zero_ne_one (hb.2.2.2.1 0 0 0 0 0 1 (by norm_num) (by norm_num)
    (by simp [Complex.exp_two_pi_mul_I])).2.1

/-- The flat torus in `ℂ × ℂ` does not sweep out a framed link as a band: no framed link is the
band set of the torus map with that map a family of bands. -/
theorem not_exists_framedLink_eq_bandSet_torus :
    ¬∃ (b : Fin 1 → ℝ × ℝ → ℂ × ℂ) (L : FramedLink 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)),
      (b = fun (_ : Fin 1) (p : ℝ × ℝ) =>
        (Complex.exp (2 * Real.pi * p.1 * Complex.I), Complex.exp (2 * Real.pi * p.2 * Complex.I))) ∧
      IsBandFamily 𝓘(ℝ, ℂ × ℂ) b ∧ (L : Set (ℂ × ℂ)) = bandSet b := by
  rintro ⟨b, L, rfl, hb, -⟩
  exact not_isBandFamily_torus hb

/-- **A Möbius band is not a framed link.**  Turn a segment half around while its centre runs once
around the circle of radius `2` in the plane `z = 0` of space: the surface that it sweeps out is
not a union of annuli. -/
theorem coe_ne_moebiusBand (L : FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :
    (L : Set (ℝ × ℝ × ℝ)) ≠ {x | ∃ s t : ℝ, |t| ≤ 1 ∧
      x = ((2 + t * Real.cos (Real.pi * s)) * Real.cos (2 * Real.pi * s),
        (2 + t * Real.cos (Real.pi * s)) * Real.sin (2 * Real.pi * s),
        t * Real.sin (Real.pi * s))} := by
  have h := L.coe_ne_image_of_halfTwist (contMDiff_iff_contDiff.2 contDiff_halfTwistedBand)
    halfTwistedBand_add_one
    (fun s t ht => by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_halfTwistedBand s ht)
    fun s t s' t' => exists_int_of_halfTwistedBand_eq
  convert h using 2
  ext x
  simp [halfTwistedBand, abs_le, eq_comm]

/-- The stack of no cylinders is the empty link. -/
theorem cylinderStack_zero : cylinderStack 0 = ∅ := by
  apply FramedLink.ext
  rw [coe_cylinderStack, FramedLink.coe_empty]
  ext x
  simp

/-! ### Framed links -/

section FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A framed link is a compact subset of the manifold. -/
theorem isCompact_coe (L : FramedLink I M) : IsCompact (L : Set M) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  rw [hL', bandSet_eq_iUnion]
  exact isCompact_iUnion fun i => hb.isCompact_band i

/-- A framed link lies in the interior of the manifold. -/
theorem isInteriorPoint_of_mem (L : FramedLink I M) {x : M} (hx : x ∈ L) :
    I.IsInteriorPoint x := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hx' : x ∈ bandSet b := hL ▸ hx
  obtain ⟨i, s, t, ht, rfl⟩ := hx'
  exact hb.2.2.2.2 i s t ht

/-- A framed link of a Hausdorff manifold swept out by a family of `n` bands has exactly `n`
connected components: the bands of the family are pairwise disjoint and each is connected. -/
theorem card_connectedComponents_eq [T2Space M] (L : FramedLink I M) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    Nat.card (ConnectedComponents (L : Set M)) = n :=
  FramedLink.numComponents_eq hb hL

/-- A framed link of a Hausdorff manifold is homeomorphic to a disjoint union of finitely many
annuli `Circle × [-1, 1]`: it is an embedded union of annuli, not a union of curves, of open
annuli, of immersed annuli or of Möbius bands. -/
theorem exists_homeomorph_annuli [T2Space M] (L : FramedLink I M) :
    ∃ n : ℕ, Nonempty ((L : Set M) ≃ₜ Fin n × Circle × Icc (-1 : ℝ) 1) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  let f : Fin n × Circle × Icc (-1 : ℝ) 1 → M := fun p => hb.annulus p.1 p.2
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (hb.annulus i).continuous
  have hmem : ∀ p : Fin n × Circle × Icc (-1 : ℝ) 1, f p ∈ band b p.1 := fun p => by
    rw [← hb.range_annulus p.1]
    exact ⟨p.2, rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hb.pairwise_disjoint_band hne) (hmem (i, x)) (h ▸ hmem (j, y))
    subst hij
    exact Prod.ext rfl (hb.annulus_injective i h)
  have hrange : range f = (L : Set M) := by
    rw [hL', bandSet_eq_iUnion]
    ext x
    simp only [mem_range, mem_iUnion]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, hmem p⟩
    · rintro ⟨i, hx⟩
      rw [← hb.range_annulus i] at hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨(i, y), rfl⟩
  have hemb : Topology.IsClosedEmbedding f := hf.isClosedEmbedding hinj
  exact ⟨n, ⟨(hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm⟩⟩

/-- No single point is a framed link: a band is wider than a point. -/
theorem coe_ne_singleton (L : FramedLink I M) (x : M) : (L : Set M) ≠ {x} := by
  intro h
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set M) = bandSet b := hL
  have hx : x ∈ bandSet b := by
    rw [← hL', h]
    exact mem_singleton x
  obtain ⟨i, s, t, ht, -⟩ := hx
  have h0 : b i (0, 0) ∈ ({x} : Set M) := by
    rw [← h, hL']
    exact ⟨i, 0, 0, by norm_num, rfl⟩
  have h1 : b i (0, 1) ∈ ({x} : Set M) := by
    rw [← h, hL']
    exact ⟨i, 0, 1, by norm_num, rfl⟩
  have h2 := hb.2.2.2.1 i i 0 0 0 1 (by norm_num) (by norm_num)
    ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm)
  exact zero_ne_one h2.2.1

end FramedLink

/-- The whole thickened plane is not a framed link: it is not compact. -/
theorem coe_ne_univ (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) :
    (L : Set ((ℝ × ℝ) × ℝ)) ≠ univ := by
  intro h
  have h1 := isCompact_coe L
  rw [h] at h1
  exact noncompact_univ _ h1

/-- The cylinder over the unit circle of unbounded height is not a framed link: the annuli of a
framed link are closed annuli. -/
theorem coe_ne_unboundedCylinder
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) :
    (L : Set ((ℝ × ℝ) × ℝ)) ≠ {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1} := by
  intro h
  have h1 := isCompact_coe L
  rw [h] at h1
  have h2 : IsCompact (Prod.snd '' {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1}) :=
    h1.image continuous_snd
  have h3 : Prod.snd '' {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1} = univ := by
    ext z
    simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨((1, 0), z), by norm_num, rfl⟩
  rw [h3] at h2
  exact noncompact_univ _ h2

/-- The real line has no framed link but the empty one: an annulus is a surface, and no surface
is immersed in a line. -/
theorem eq_empty_of_real (L : FramedLink 𝓘(ℝ, ℝ) ℝ) : L = ∅ := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  apply FramedLink.ext
  rw [FramedLink.coe_empty]
  have hL' : (L : Set ℝ) = bandSet b := hL
  rw [hL']
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨i, s, t, ht, -⟩
  have hinj := hb.2.2.1 i s t ht
  have h1 : Module.finrank ℝ (ℝ × ℝ) ≤ Module.finrank ℝ ℝ :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (b i) (s, t)).toLinearMap) hinj
  simp at h1

/-- The unit circle at height `0` of the thickened plane is not a framed link: a framed link is a
union of annuli, and no immersed piece of surface lies on a curve. -/
theorem coe_ne_unitCircle (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) :
    (L : Set ((ℝ × ℝ) × ℝ)) ≠ {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 = 0} := by
  intro h
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL' : (L : Set ((ℝ × ℝ) × ℝ)) = bandSet b := hL
  have hmem : (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ bandSet b := by
    rw [← hL', h]
    norm_num
  obtain ⟨i, -⟩ := hmem
  refine not_injective_mfderiv_of_eventually_mem_unitCircle (β := b i) (p := (0, 0))
    ((hb.1 i).mdifferentiableAt (by simp)) ?_ (hb.2.2.1 i 0 0 (by norm_num))
  have hopen : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |q.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by norm_num)
  filter_upwards [hopen] with q hq
  have hq' : b i q ∈ {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 = 0} := by
    rw [← h, hL']
    exact ⟨i, q.1, q.2, hq.le, rfl⟩
  exact hq'

/-! ### The ambient space of a framed link is a Hausdorff smooth manifold -/

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Framed links are a notion for Hausdorff smooth manifolds: a charted space has a framed link,
if only the empty one, exactly when it is a Hausdorff space with smoothly compatible charts. -/
theorem nonempty_framedLink_iff :
    Nonempty (FramedLink I M) ↔ IsManifold I ∞ M ∧ T2Space M :=
  ⟨fun ⟨L⟩ => ⟨L.isManifold, L.t2Space⟩, fun ⟨_, _⟩ => ⟨∅⟩⟩

/-- Non-example. The line with two origins is smooth but not a Hausdorff space, so it has no
framed link, not even the empty one. -/
theorem isEmpty_framedLink_twoOriginLine :
    IsEmpty (FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) TwoOriginLine) :=
  ⟨fun L => TwoOriginLine.not_t2Space L.t2Space⟩

/-- Non-example. The line with the two charts `x ↦ x` and `x ↦ x ^ 3` is a Hausdorff space, but
the change of charts is not smooth, so it has no framed link. -/
theorem isEmpty_framedLink_cubicLine : IsEmpty (FramedLink 𝓘(ℝ, ℝ) Manifold.CubicLine) :=
  ⟨fun L => Manifold.not_hasGroupoid_cubicLine (r := ∞) (by simp) L.isManifold.toHasGroupoid⟩

/-- An injective band is an embedded one: a framed link is closed in its manifold. -/
theorem isClosed_coe (L : FramedLink I M) : IsClosed (L : Set M) :=
  have := L.t2Space
  (isCompact_coe L).isClosed

end Ambient

/-! ### Isotopy -/

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Isotopy of framed links is an equivalence relation. -/
theorem isotopic_equivalence :
    Equivalence (FramedLink.IsotopicB : FramedLink I M → FramedLink I M → Prop) :=
  Relation.EqvGen.is_equivalence _

/-- Framed links joined by an isotopy of bands in a Hausdorff manifold have the same number of
connected components. -/
theorem card_connectedComponents_eq_of_bandIsotopic [T2Space M] {L L' : FramedLink I M}
    (h : L.BandIsotopic L') :
    Nat.card (ConnectedComponents (L : Set M)) = Nat.card (ConnectedComponents (L' : Set M)) := by
  obtain ⟨n, F, -, hF, h0, h1⟩ := h
  rw [card_connectedComponents_eq L (hF 0 (by simp)) h0,
    card_connectedComponents_eq L' (hF 1 (by simp)) h1]

/-- Isotopic framed links in a Hausdorff manifold have the same number of connected
components. -/
theorem card_connectedComponents_eq_of_isotopic [T2Space M] {L L' : FramedLink I M}
    (h : L.IsotopicB L') :
    Nat.card (ConnectedComponents (L : Set M)) = Nat.card (ConnectedComponents (L' : Set M)) :=
  FramedLink.IsotopicB.of_bandIsotopic_le
    (r := fun L L' : FramedLink I M =>
      Nat.card (ConnectedComponents (L : Set M)) = Nat.card (ConnectedComponents (L' : Set M)))
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun _ _ h => card_connectedComponents_eq_of_bandIsotopic h) h

/-- An isotopy of bands joins the empty link only to itself. -/
theorem eq_empty_iff_of_bandIsotopic [T2Space M] [IsManifold I ∞ M] {L L' : FramedLink I M}
    (h : L.BandIsotopic L') :
    L = ∅ ↔ L' = ∅ := by
  obtain ⟨n, F, -, -, h0, h1⟩ := h
  have key : ∀ (K : FramedLink I M) (u : ℝ), (K : Set M) = bandSet (F u) → (K = ∅ ↔ n = 0) := by
    intro K u hK
    constructor
    · intro hK0
      by_contra hn
      have hmem : F u ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ (K : Set M) := by
        rw [hK]
        exact ⟨_, 0, 0, by norm_num, rfl⟩
      rw [hK0, FramedLink.coe_empty] at hmem
      exact hmem
    · intro hn
      apply FramedLink.ext
      rw [hK, FramedLink.coe_empty]
      ext x
      simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      subst hn
      exact i.elim0
  rw [key L 0 h0, key L' 1 h1]

/-- The empty link is isotopic only to itself. -/
theorem isotopic_empty_iff [T2Space M] [IsManifold I ∞ M] {L : FramedLink I M} : L.IsotopicB ∅ ↔ L =
    ∅ := by
  constructor
  · intro h
    exact (FramedLink.IsotopicB.of_bandIsotopic_le
      (r := fun L L' : FramedLink I M => L = ∅ ↔ L' = ∅)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun _ _ h => eq_empty_iff_of_bandIsotopic h) h).2 rfl
  · rintro rfl
    exact isotopic_equivalence.refl _

/-- Framed links carried onto each other by an ambient isotopy with compact support are joined by
an isotopy of bands, hence isotopic: the bands of the first link, moved along the ambient
isotopy, form the family. -/
theorem isotopic_of_ambientIsotopic {L L' : FramedLink I M}
    (h : AmbientIsotopic I (L : Set M) L') : L.IsotopicB L' := by
  obtain ⟨Φ, h1, h0, -, hL⟩ := h
  have hsymm : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  refine (FramedLink.bandIsotopic_of_inverse_families (L := L) (L₀ := L) (L₁ := L')
    (fun u x => (Φ (u, x)).2) (fun u y => (Φ.symm (u, y)).2) ?_ (fun u _ => ?_)
    (fun u _ x => ?_) (fun u _ y => ?_) ?_ hL.symm).isotopic
  · exact contMDiff_snd.comp Φ.contMDiff
  · exact contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  · have : (u, (Φ (u, x)).2) = Φ (u, x) := Prod.ext (h1 (u, x)).symm rfl
    rw [this, Φ.symm_apply_apply]
  · have : (u, (Φ.symm (u, y)).2) = Φ.symm (u, y) := Prod.ext (hsymm (u, y)).symm rfl
    rw [this, Φ.apply_symm_apply]
  · simp [h0]

/-- **Isotopy extension.** In a 3-manifold two framed links are isotopic exactly when an ambient
isotopy with compact support carries one to the other. -/
theorem isotopic_iff_ambientIsotopic [T2Space M] [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3) {L L' : FramedLink I M} :
    L.IsotopicB L' ↔ AmbientIsotopic I (L : Set M) L' :=
  ⟨fun h => h.ambientIsotopic hE, isotopic_of_ambientIsotopic⟩

/-- The library has a topological notion of framed link as well, annuli in the middle of closed
tubes.  Every framed link of an oriented 3-manifold is the union of the annuli of one of these. -/
theorem exists_tubes_ribbon_eq [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) :
    ∃ T : _root_.FramedLink M, T.ribbon = L :=
  SharedLemmasB.exists_framedLink_ribbon_eq o hE L

/-- Tubes around the annuli of isotopic framed links of a 3-manifold are isotopic. -/
theorem isotopic_tubes [T2Space M] [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    {L L' : FramedLink I M} (h : L.IsotopicB L') {T T' : _root_.FramedLink M} (hT : T.ribbon = L)
    (hT' : T'.ribbon = L') : T.Isotopic T' :=
  SharedLemmasB.isotopic_of_ambientIsotopic (J := I) (by rw [hT, hT']; exact h.ambientIsotopic hE)

end Isotopy

/-- Two cylinders over the unit circle of the thickened plane, between any two pairs of heights,
are isotopic: a cylinder may be slid along the axis and stretched. -/
theorem isotopic_of_coe_eq_cylinder
    {L L' : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)} {a b a' b' : ℝ} (hab : a < b)
    (hab' : a' < b')
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a b})
    (hL' : (L' : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a' b'}) :
    L.IsotopicB L' := by
  have hset : ∀ c d : ℝ, {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc c d} =
      ⋃ _ : Fin 1, range unitCircleCurve ×ˢ Icc c d := by
    intro c d
    rw [range_unitCircleCurve]
    ext x
    simp
  refine (FramedLink.bandIsotopic_of_iUnion_prod_Icc (n := 1) (γ := fun _ => unitCircleCurve)
    (a := fun _ => a) (b := fun _ => b) (a' := fun _ => a') (b' := fun _ => b') (fun _ => hab)
    (fun _ => hab') (fun _ => contMDiff_iff_contDiff.2 contDiff_unitCircleCurve)
    (fun _ => unitCircleCurve_add_one) (fun _ => mfderiv_unitCircleCurve_ne_zero)
    (fun _ t t' e => unitCircleCurve_eq_iff.1 e) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_).isotopic
  · rw [hL, hset]
  · rw [hL', hset]

/-- Every cylinder over the unit circle between two heights `a < b` is a framed link. -/
theorem exists_coe_eq_cylinder {a b : ℝ} (hab : a < b) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a b} := by
  have hr : 0 < (b - a) / 2 := by linarith
  refine ⟨⟨_, 1, fun _ => verticalBand unitCircleCurve (fun _ => (a + b) / 2) ((b - a) / 2),
    bandConditions_cylinders (fun _ : Fin 1 => (a + b) / 2) hr.ne' (W := {t | |t| ≤ 1})
      (fun i j _ _ _ _ _ => Subsingleton.elim i j), rfl⟩, ?_⟩
  show bandSet (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (a + b) / 2)
    ((b - a) / 2)) = _
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => unitCircleCurve) ((a + b) / 2) hr,
    range_unitCircleCurve]
  ext x
  have e1 : (a + b) / 2 - (b - a) / 2 = a := by ring
  have e2 : (a + b) / 2 + (b - a) / 2 = b := by ring
  simp [e1, e2]

/-- The stack of `n` cylinders has `n` connected components. -/
theorem card_connectedComponents_cylinderStack (n : ℕ) :
    Nat.card (ConnectedComponents (cylinderStack n : Set ((ℝ × ℝ) × ℝ))) = n :=
  card_connectedComponents_eq (cylinderStack n) (isBandFamily_cylinderBands n) rfl

/-- The stacks of `n` and of `m` cylinders are isotopic only when `n = m`. -/
theorem cylinderStack_isotopic_iff {n m : ℕ} :
    (cylinderStack n).IsotopicB (cylinderStack m) ↔ n = m := by
  constructor
  · intro h
    have := card_connectedComponents_eq_of_isotopic h
    rwa [card_connectedComponents_cylinderStack, card_connectedComponents_cylinderStack] at this
  · rintro rfl
    exact isotopic_equivalence.refl _

/-- The unit cylinder is not isotopic to the empty link. -/
theorem not_isotopic_unitCylinder_empty : ¬unitCylinder.IsotopicB ∅ := by
  rw [isotopic_empty_iff]
  intro h
  have h1 : (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ (unitCylinder : Set ((ℝ × ℝ) × ℝ)) := by
    rw [coe_unitCylinder]
    norm_num
  rw [h, FramedLink.coe_empty] at h1
  exact h1

/-! ### Framed links as curves with a normal field -/

/-- Round annuli of the plane are framed links: two concentric ones, and two side by side. -/
theorem exists_coe_eq_annuli :
    (∃ L : FramedLink 𝓘(ℝ, ℂ) ℂ,
        (L : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4}) ∧
      ∃ L : FramedLink 𝓘(ℝ, ℂ) ℂ,
        (L : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2} :=
  ⟨⟨⟨_, 2, PlanarAnnuli.concentric, PlanarAnnuli.isBandFamily_concentric, rfl⟩,
      PlanarAnnuli.bandSet_concentric⟩,
    ⟨⟨_, 2, PlanarAnnuli.sideBySide, PlanarAnnuli.isBandFamily_sideBySide, rfl⟩,
      PlanarAnnuli.bandSet_sideBySide⟩⟩

/-- Isotopy sees more than the number of components, and during an isotopy the bands stay
disjoint, so that they cannot pass through one another: in the plane, two concentric annuli and
two annuli side by side have two components each, but they are not isotopic.  (A homotopy of
bands allowed to cross would join them.) -/
theorem not_isotopic_concentric_sideBySide {L L' : FramedLink 𝓘(ℝ, ℂ) ℂ}
    (hL : (L : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4})
    (hL' : (L' : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2}) :
    Nat.card (ConnectedComponents (L : Set ℂ)) = 2 ∧
      Nat.card (ConnectedComponents (L' : Set ℂ)) = 2 ∧ ¬L.IsotopicB L' := by
  refine ⟨card_connectedComponents_eq L PlanarAnnuli.isBandFamily_concentric
      (hL.trans PlanarAnnuli.bandSet_concentric.symm),
    card_connectedComponents_eq L' PlanarAnnuli.isBandFamily_sideBySide
      (hL'.trans PlanarAnnuli.bandSet_sideBySide.symm), fun h => ?_⟩
  have h1 := h.isNested_iff
  rw [hL, hL', ← PlanarAnnuli.bandSet_concentric, ← PlanarAnnuli.bandSet_sideBySide] at h1
  exact PlanarAnnuli.not_isNested_sideBySide (h1.1 PlanarAnnuli.isNested_concentric)

/-- The complement of the vertical axis `z = 0` in the thickened plane `ℂ × ℝ`: a thickened
punctured plane. -/
def axisComplement : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{x | x.1 ≠ 0}, isOpen_ne_fun continuous_fst continuous_const⟩

/-- The cylinder around the vertical axis and the cylinder of centre `3` beside it are framed
links of the complement of the axis. -/
theorem exists_val_image_eq_cylinder_axisComplement :
    (∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) axisComplement,
        Subtype.val '' (L : Set axisComplement) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1}) ∧
      ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) axisComplement,
        Subtype.val '' (L : Set axisComplement) = {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1} := by
  have key : ∀ c : ℂ, ‖c‖ ≠ 1 → ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) axisComplement,
      Subtype.val '' (L : Set axisComplement) = {x : ℂ × ℝ | ‖x.1 - c‖ = 1 ∧ |x.2| ≤ 1} := by
    intro c hc
    obtain ⟨L, hL⟩ := FramedLink.exists_of_forall_mem_opens (U := axisComplement)
      (AxisCylinders.isBandFamily_cylinder c) fun _ p => AxisCylinders.circle_ne_zero hc p.1
    exact ⟨L, hL.trans (AxisCylinders.bandSet_cylinder c)⟩
  obtain ⟨L, hL⟩ := key 0 (by simp)
  exact ⟨⟨L, by simpa using hL⟩, key 3 (by norm_num)⟩

/-- Isotopy depends on the ambient manifold, and sees how a link winds around a hole.  In the
complement of the vertical axis, the cylinder around the axis is not isotopic to the cylinder
beside it, although each has one component. -/
theorem not_isotopic_cylinder_axisComplement
    {L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) axisComplement}
    (hL : Subtype.val '' (L : Set axisComplement) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1})
    (hL' : Subtype.val '' (L' : Set axisComplement) =
      {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1}) :
    ¬L.IsotopicB L' :=
  AxisCylinders.not_isotopic_of_forall_ne (fun _ hx => hx) hL hL'

/-- In the whole thickened plane the same two cylinders are isotopic: translate one onto the
other across the axis. -/
theorem isotopic_cylinder_thickenedPlane {L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)}
    (hL : (L : Set (ℂ × ℝ)) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1})
    (hL' : (L' : Set (ℂ × ℝ)) = {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1}) :
    L.IsotopicB L' :=
  Relation.EqvGen.rel _ _ (AxisCylinders.bandIsotopic_cylinders (c := 0) (by simpa using hL) hL')

section FramedCurves

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The thin band of half-width `w > 0` around a framed link given by curves `L i` with a normal
field: the set swept out by the bands of the family `Knot.FramedLink.bandOfWidth`. -/
theorem bandSet_bandOfWidth (L : Knot.FramedLink F n) {w : ℝ} (hw : 0 < w) :
    bandSet (L.bandOfWidth w) =
      {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ L.toFun i θ + a • L.framing i θ = x} := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, 2 * Real.pi * s, w * t, ?_, rfl⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  · rintro ⟨i, θ, a, ha, rfl⟩
    refine ⟨i, θ / (2 * Real.pi), a / w, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact ha
    · simp only [Knot.FramedLink.bandOfWidth]
      rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hw.ne']

/-- A framed link in the other usual sense, curves with a nowhere tangent vector field
(`Knot.FramedLink`), gives framed links in the sense of this file: for every small enough
`w > 0` the points at distance at most `w` from the curves along the field form a framed
link. -/
theorem exists_coe_eq_band_of_framedCurves (L : Knot.FramedLink F n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → ∃ K : FramedLink 𝓘(ℝ, F) F,
      (K : Set F) =
        {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ L.toFun i θ + a • L.framing i θ = x} := by
  obtain ⟨ε, hε, h⟩ := L.exists_pos_isBandFamily
  exact ⟨ε, hε, fun w hw hwε => ⟨L.bandLink w (h w hw hwε), bandSet_bandOfWidth L hw⟩⟩

/-- Isotopy of curves with a normal field (`Knot.FramedLink.IsotopicB`) gives isotopy of the
framed links swept out by their thin bands. -/
theorem isotopic_of_framedCurves_isotopic {L L' : Knot.FramedLink F n} (h : L.IsotopicB L') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → ∀ K K' : FramedLink 𝓘(ℝ, F) F,
      (K : Set F) =
          {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ L.toFun i θ + a • L.framing i θ = x} →
        (K' : Set F) =
            {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ L'.toFun i θ + a • L'.framing i θ = x} →
          K.IsotopicB K' := by
  obtain ⟨ε, hε, hL⟩ := L.exists_pos_isBandFamily
  obtain ⟨ε', hε', hL'⟩ := L'.exists_pos_isBandFamily
  refine ⟨min ε ε', lt_min hε hε', fun w hw hwε K K' hK hK' => ?_⟩
  have hb := hL w hw (hwε.trans (min_le_left _ _))
  have hb' := hL' w hw (hwε.trans (min_le_right _ _))
  have e : K = L.bandLink w hb := FramedLink.ext (hK.trans (bandSet_bandOfWidth L hw).symm)
  have e' : K' = L'.bandLink w hb' := FramedLink.ext (hK'.trans (bandSet_bandOfWidth L' hw).symm)
  have hcl := h.skeinClass_eq
  rw [L.skeinClass_eq hw hb, L'.skeinClass_eq hw hb'] at hcl
  rw [e, e']
  exact Quotient.exact hcl

/-- Every framed link of a normed space is isotopic to the thin band around some curves with a
normal field: the two notions of framed link have the same isotopy classes. -/
theorem exists_framedCurves_isotopic (K : FramedLink 𝓘(ℝ, F) F) :
    ∃ (n : ℕ) (L : Knot.FramedLink F n) (w : ℝ) (K' : FramedLink 𝓘(ℝ, F) F), 0 < w ∧
      (K' : Set F) =
        {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧ L.toFun i θ + a • L.framing i θ = x} ∧
      K'.IsotopicB K := by
  obtain ⟨n, L, hL⟩ := Knot.FramedLink.exists_skeinClass_eq K
  obtain ⟨ε, hε, h⟩ := L.exists_pos_isBandFamily
  have hb := h ε hε le_rfl
  rw [L.skeinClass_eq hε hb] at hL
  exact ⟨n, L, ε, L.bandLink ε hb, hε, bandSet_bandOfWidth L hε, Quotient.exact hL⟩

end FramedCurves

section Diagrams

variable {n : ℕ}

/-- The blackboard band of half-width `w` around a link `K` of `ℝ³`: the points
`K i θ + a • (-y', x', 0)` with `|a| ≤ w`, where `(x', y', z')` is the velocity of the component
`K i` at `θ`. -/
abbrev blackboardBand (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ (i : Fin n) (θ a : ℝ), |a| ≤ w ∧
    K i θ + a • (!₂[-(deriv (K i) θ 1), deriv (K i) θ 0, 0] : EuclideanSpace ℝ (Fin 3)) = x}

/-- **The band of a link diagram.**  Let `K` be a link of `ℝ³` lying over a plane diagram `D`.
The thin bands around `K` parallel to the plane of the diagram, spanned at each point of `K` by
the horizontal normal `(-y', x', 0)` of the velocity `(x', y', z')` (the blackboard framing), are
framed links for all small widths. -/
theorem exists_coe_eq_band_of_planeDiagram {D : Diagram.PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L : Set (EuclideanSpace ℝ (Fin 3))) = blackboardBand K w :=
  exists_coe_eq_band_of_framedCurves (Diagram.horizontalFramed K h.deriv_horizontal)

/-- **A link diagram determines an isotopy class of framed links.**  Two links of `ℝ³` over the
same plane diagram, which differ only in the heights of their points, have isotopic blackboard
bands. -/
theorem isotopic_band_of_planeDiagram {D : Diagram.PlaneDiagram n}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf K) (h' : D.IsProjectionOf K') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∀ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L : Set (EuclideanSpace ℝ (Fin 3))) = blackboardBand K w →
        (L' : Set (EuclideanSpace ℝ (Fin 3))) = blackboardBand K' w →
        L.IsotopicB L' :=
  isotopic_of_framedCurves_isotopic (h.horizontalFramed_isotopic h')

/-- A diagram with a crossing: the figure eight, over which lies the curl
`t ↦ (cos t, sin 2t, sin t)`.  Its blackboard bands are framed links. -/
theorem exists_coe_eq_band_curl :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        (L : Set (EuclideanSpace ℝ (Fin 3))) = blackboardBand Knot.curl w :=
  exists_coe_eq_band_of_planeDiagram Diagram.curlDiagram_isProjectionOf_curl

end Diagrams

/-- The flat round annulus in the plane `z = 0` of `ℝ³`, a regular neighbourhood of the unit
circle in that plane (the circle with its blackboard framing), and the cylinder over the unit
circle (the circle with its vertical framing) are framed links, different as subsets and
isotopic: the band may be turned by a quarter about its core. -/
theorem exists_isotopic_annulus_cylinder :
    ∃ K K' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (K : Set (EuclideanSpace ℝ (Fin 3))) =
        {p | p 2 = 0 ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 9 / 4} ∧
      (K' : Set (EuclideanSpace ℝ (Fin 3))) = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1 / 2} ∧
      K.IsotopicB K' :=
  Diagram.exists_isotopic_annulus_cylinder

/-! ### The framing -/

/-- The annulus with `k` full twists around the unit circle of the plane `z = 0` of `ℝ³`: the
union, over the angles `θ`, of the segments from the point `(cos θ, sin θ, 0)` of the circle to
the point `(cos θ, sin θ, cos (k θ)) / (√2 - sin (k θ))`.  The second point lies on the circle
of radius `1` about `(√2 cos θ, √2 sin θ, 0)` in the half-plane of angle `θ`, a circle which
goes around the first point, and it runs `k` times around that circle while `θ` runs once
around the unit circle; for `k = 0` the annulus is a piece of a cone. -/
def twistedAnnulus (k : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ θ u : ℝ, u ∈ Icc (0 : ℝ) 1 ∧
    x = !₂[(1 - u + u / (√2 - Real.sin (k * θ))) * Real.cos θ,
      (1 - u + u / (√2 - Real.sin (k * θ))) * Real.sin θ,
      u * Real.cos (k * θ) / (√2 - Real.sin (k * θ))]}

/-- The annulus with `k` full twists is swept out by the band `Skein.twistedBand k`. -/
theorem bandSet_twistedBand (k : ℤ) :
    bandSet (fun _ : Fin 1 => twistedBand k) = twistedAnnulus k := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    rw [abs_le] at ht
    refine ⟨2 * Real.pi * s, (1 - t) / 2, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    ext i
    fin_cases i <;>
      simp [twistedBand, GaussLinking.planeCircle, GaussLinking.parallelCurve] <;> ring
  · rintro ⟨θ, u, hu, rfl⟩
    refine ⟨0, θ / (2 * Real.pi), 1 - 2 * u,
      abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ θ hpi
    ext i
    fin_cases i <;>
      simp [twistedBand, GaussLinking.planeCircle, GaussLinking.parallelCurve, e] <;> ring

/-- The annuli with `k` full twists around the unit circle are framed links of `ℝ³`. -/
theorem exists_coe_eq_twistedAnnulus (k : ℤ) :
    ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k :=
  ⟨⟨_, 1, _, isBandFamily_twistedBand k, rfl⟩, bandSet_twistedBand k⟩

/-- The framing is part of the isotopy class.  Framed knots of `ℝ³` which are annuli around the
same unit circle with `k` and with `k'` full twists are isotopic only if `k = k'`, although
their cores are one and the same circle: the linking number of the two edges of the band is
invariant under isotopy, and it is `k` for the annulus with `k` full twists. -/
theorem isotopic_twistedAnnulus_iff {k k' : ℤ}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k') :
    L.IsotopicB L' ↔ k = k' := by
  have key : ∀ {j : ℤ}
      {K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))},
      (K : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus j → K.framing = j := by
    intro j K hK
    refine K.framing_eq_of_framingIntegral_eq (isBandFamily_twistedBand j)
      (hK.trans (bandSet_twistedBand j).symm) ?_
    simp [framingIntegral, gaussLinking_edgeCurve_twistedBand]
  constructor
  · intro h
    rw [← key hL, ← key hL', h.framing_eq]
  · rintro rfl
    rw [SetLike.coe_injective (hL.trans hL'.symm)]
    exact Relation.EqvGen.refl _

/-! ### Isotopy classes -/

section LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two framed links have the same isotopy class exactly when they are isotopic. -/
theorem linkClass_mk_eq_mk_iff {L L' : FramedLink I M} :
    (Quotient.mk (FramedLink.isotopySetoid I M) L : LinkClass I M) =
      Quotient.mk (FramedLink.isotopySetoid I M) L' ↔ L.IsotopicB L' :=
  Quotient.eq

/-- Every isotopy class is the class of a framed link. -/
theorem linkClass_exists_rep (c : LinkClass I M) :
    ∃ L : FramedLink I M, Quotient.mk (FramedLink.isotopySetoid I M) L = c :=
  Quotient.exists_rep c

/-- The number of connected components of a framed link in a Hausdorff manifold depends only on
its isotopy class. -/
theorem linkClass_exists_card_connectedComponents [T2Space M] :
    ∃ f : LinkClass I M → ℕ, ∀ L : FramedLink I M,
      f (Quotient.mk (FramedLink.isotopySetoid I M) L) =
        Nat.card (ConnectedComponents (L : Set M)) :=
  ⟨Quotient.lift (fun L : FramedLink I M => Nat.card (ConnectedComponents (L : Set M)))
    fun _ _ h => card_connectedComponents_eq_of_isotopic h, fun _ => rfl⟩

/-- The class of the empty link contains no other framed link. -/
theorem linkClass_mk_eq_mk_empty_iff [T2Space M] [IsManifold I ∞ M] {L : FramedLink I M} :
    (Quotient.mk (FramedLink.isotopySetoid I M) L : LinkClass I M) =
      Quotient.mk (FramedLink.isotopySetoid I M) ∅ ↔ L = ∅ :=
  linkClass_mk_eq_mk_iff.trans isotopic_empty_iff

end LinkClass

/-- Two cylinders over the unit circle of the thickened plane, between any two pairs of heights,
have the same isotopy class. -/
theorem linkClass_mk_eq_mk_of_coe_eq_cylinder
    {L L' : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)} {a b a' b' : ℝ} (hab : a < b)
    (hab' : a' < b')
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a b})
    (hL' : (L' : Set ((ℝ × ℝ) × ℝ)) = {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a' b'}) :
    (Quotient.mk (FramedLink.isotopySetoid _ _) L :
      LinkClass (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) =
        Quotient.mk (FramedLink.isotopySetoid _ _) L' :=
  linkClass_mk_eq_mk_iff.2 (isotopic_of_coe_eq_cylinder hab hab' hL hL')

/-- The classes of the stacks of cylinders are pairwise different: the thickened plane has
infinitely many isotopy classes of framed links. -/
theorem linkClass_mk_cylinderStack_injective :
    Function.Injective fun n : ℕ =>
      (Quotient.mk (FramedLink.isotopySetoid _ _) (cylinderStack n) :
        LinkClass (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) :=
  fun _ _ h => cylinderStack_isotopic_iff.1 (linkClass_mk_eq_mk_iff.1 h)

/-- The isotopy classes of the plane are not told apart by the number of components: the class of
two concentric annuli is not the class of two annuli side by side. -/
theorem linkClass_mk_ne_mk_of_concentric_sideBySide {L L' : FramedLink 𝓘(ℝ, ℂ) ℂ}
    (hL : (L : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 4})
    (hL' : (L' : Set ℂ) = {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ {z | 1 ≤ ‖z - 10‖ ∧ ‖z - 10‖ ≤ 2}) :
    (⟦L⟧ : LinkClass 𝓘(ℝ, ℂ) ℂ) ≠ ⟦L'⟧ := fun h =>
  (not_isotopic_concentric_sideBySide hL hL').2.2 (linkClass_mk_eq_mk_iff.1 h)

/-- Isotopy classes are finer than classes up to a symmetry of the manifold.  Let `U` be the
complement of the two vertical axes `z = 0` and `z = 3` in the thickened plane `ℂ × ℝ`.  The
cylinder around the first axis and the cylinder around the second are framed links of `U`, and a
homeomorphism of `U` onto itself, the half-turn `(z, h) ↦ (3 - z, h)`, carries the first onto the
second; but their isotopy classes are different. -/
theorem exists_homeomorph_image_eq_linkClass_mk_ne {U : TopologicalSpace.Opens (ℂ × ℝ)}
    (hU : ∀ x, x ∈ U ↔ x.1 ≠ 0 ∧ x.1 ≠ 3) :
    ∃ L L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U,
      Subtype.val '' (L : Set U) = {x : ℂ × ℝ | ‖x.1‖ = 1 ∧ |x.2| ≤ 1} ∧
      Subtype.val '' (L' : Set U) = {x : ℂ × ℝ | ‖x.1 - 3‖ = 1 ∧ |x.2| ≤ 1} ∧
      (∃ φ : U ≃ₜ U, φ '' (L : Set U) = L') ∧
      Ne (α := LinkClass (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) U) (Quotient.mk (FramedLink.isotopySetoid _ _) L)
        (Quotient.mk (FramedLink.isotopySetoid _ _) L') := by
  obtain ⟨L, L', hL, hL', hφ, h⟩ := AxisCylinders.exists_homeomorph_image_eq_not_isotopic hU
  exact ⟨L, L', hL, hL', hφ, fun h' => h (linkClass_mk_eq_mk_iff.1 h')⟩

/-- The annuli around the unit circle of `ℝ³` with different numbers of full twists have
different isotopy classes: `ℝ³` has infinitely many classes of framed knots with the same
core. -/
theorem linkClass_mk_eq_mk_twistedAnnulus_iff {k k' : ℤ}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k') :
    (⟦L⟧ : LinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) = ⟦L'⟧ ↔
      k = k' :=
  linkClass_mk_eq_mk_iff.trans (isotopic_twistedAnnulus_iff hL hL')

/-- The real line has a single isotopy class of framed links, the class of the empty link. -/
theorem linkClass_eq_mk_empty_of_real (c : LinkClass 𝓘(ℝ, ℝ) ℝ) :
    c = Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, ℝ) ℝ) ∅ := by
  obtain ⟨L, rfl⟩ := linkClass_exists_rep c
  rw [eq_empty_of_real L]

/-- The real line has exactly one isotopy class of framed links. -/
theorem card_linkClass_real : Nat.card (LinkClass 𝓘(ℝ, ℝ) ℝ) = 1 := by
  have : Unique (LinkClass 𝓘(ℝ, ℝ) ℝ) :=
    ⟨⟨Quotient.mk (FramedLink.isotopySetoid 𝓘(ℝ, ℝ) ℝ) ∅⟩, linkClass_eq_mk_empty_of_real⟩
  exact Nat.card_unique

/-- The thickened plane has infinitely many isotopy classes of framed links. -/
theorem infinite_linkClass_thickenedPlane :
    Infinite (LinkClass (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) :=
  Infinite.of_injective _ linkClass_mk_cylinderStack_injective

/-- On the isotopy classes of framed links of the thickened plane there is a function that gives
the number of connected components of every representative, and it takes every natural number as
a value. -/
theorem exists_surjective_card_connectedComponents_linkClass :
    ∃ f : LinkClass (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) → ℕ,
      (∀ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
        f (Quotient.mk (FramedLink.isotopySetoid _ _) L) =
          Nat.card (ConnectedComponents (L : Set ((ℝ × ℝ) × ℝ)))) ∧
      Function.Surjective f := by
  obtain ⟨f, hf⟩ := linkClass_exists_card_connectedComponents
    (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M := (ℝ × ℝ) × ℝ)
  exact ⟨f, hf, fun n => ⟨_, (hf (cylinderStack n)).trans
    (card_connectedComponents_cylinderStack n)⟩⟩

/-- In the plane the number of components is not a complete invariant of the isotopy class: no
function on the classes that gives the number of connected components of every representative is
injective. -/
theorem not_injective_card_connectedComponents_linkClass (f : LinkClass 𝓘(ℝ, ℂ) ℂ → ℕ)
    (hf : ∀ L : FramedLink 𝓘(ℝ, ℂ) ℂ, f (Quotient.mk (FramedLink.isotopySetoid _ _) L) =
      Nat.card (ConnectedComponents (L : Set ℂ))) :
    ¬Function.Injective f := by
  obtain ⟨⟨L, hL⟩, L', hL'⟩ := exists_coe_eq_annuli
  obtain ⟨h1, h2, h3⟩ := not_isotopic_concentric_sideBySide hL hL'
  intro hinj
  exact h3 (linkClass_mk_eq_mk_iff.1 (hinj (by rw [hf, hf, h1, h2])))

/-- In `ℝ³` there is an injective map from the integers to the isotopy classes of framed links
that sends each `k` to the class of a framed link whose set of points is the annulus
`twistedAnnulus k` with `k` full twists. -/
theorem exists_injective_linkClass_twistedAnnulus :
    ∃ f : ℤ → LinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      Function.Injective f ∧ ∀ k : ℤ,
        ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
          (L : Set (EuclideanSpace ℝ (Fin 3))) = twistedAnnulus k ∧
            f k = Quotient.mk (FramedLink.isotopySetoid _ _) L := by
  choose L hL using exists_coe_eq_twistedAnnulus
  exact ⟨fun k => Quotient.mk (FramedLink.isotopySetoid _ _) (L k),
    fun k k' h => (linkClass_mk_eq_mk_twistedAnnulus_iff (hL k) (hL k')).1 h,
    fun k => ⟨L k, hL k, rfl⟩⟩

end

end FramedLinkSanity

end Skein
