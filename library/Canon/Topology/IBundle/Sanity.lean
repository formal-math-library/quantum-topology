import Canon.Topology.IBundle
import Canon.Lemmas.Topology.IBundle
import Canon.Lemmas.Topology.UnitInterval
import Canon.Lemmas.Topology.CompactMoebiusBand

/-!
# Tests for `IsIBundle`

* Examples: product bundles (the annulus over the circle, the thickened torus over the torus),
  the Möbius band over the circle, and its product with a circle, a twisted `I`-bundle over the
  torus; the last two are proved not to be products.
* Non-examples: the identity (fibres are points), the open annulus (fibres are lines), the
  torus over the circle (fibres are circles), a bundle over only a part of the base, and a strip
  cut in two (all fibres are arcs, but it is not locally trivial).
* Properties: the projection is a continuous, open, closed and proper surjection and a quotient
  map, the fibres are arcs, invariance under homeomorphisms, restriction to subsets of the base,
  locality over the base, products with a space, compactness and connectedness of the total space
  and of the base, the total space over a surface is a 3-manifold with boundary, and the
  comparison with Mathlib's fibre bundles and trivial bundles.

The examples are written out as explicit maps, so that each statement can be read on its own.
-/

namespace IsIBundle

open Bundle Topology Set

section Properties

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- The projection of an `I`-bundle is continuous. -/
theorem projection_continuous (h : IsIBundle p) : Continuous p :=
  h.continuous

/-- The projection of an `I`-bundle is onto. -/
theorem projection_surjective (h : IsIBundle p) : Function.Surjective p :=
  h.surjective

/-- The projection of an `I`-bundle is an open map. -/
theorem projection_isOpenMap (h : IsIBundle p) : IsOpenMap p :=
  h.isOpenMap

/-- The projection of an `I`-bundle is a closed map. -/
theorem projection_isClosedMap (h : IsIBundle p) : IsClosedMap p :=
  h.isClosedMap

/-- The projection of an `I`-bundle is a proper map. -/
theorem projection_isProperMap (h : IsIBundle p) : IsProperMap p :=
  h.isProperMap

/-- The base of an `I`-bundle carries the quotient topology of the total space. -/
theorem projection_isQuotientMap (h : IsIBundle p) : IsQuotientMap p :=
  h.isQuotientMap

/-- Every fibre of an `I`-bundle is an arc. -/
theorem fiber_homeomorph_unitInterval (h : IsIBundle p) (b : B) :
    Nonempty (p ⁻¹' {b} ≃ₜ unitInterval) :=
  h.nonempty_fiber_homeomorph b

/-- Invariance under a homeomorphism of the total space. -/
theorem of_homeomorph_total (h : IsIBundle p) {E' : Type*} [TopologicalSpace E'] (f : E' ≃ₜ E) :
    IsIBundle (p ∘ f) :=
  h.comp_homeomorph f

/-- Invariance under a homeomorphism of the base. -/
theorem of_homeomorph_base (h : IsIBundle p) {B' : Type*} [TopologicalSpace B'] (g : B ≃ₜ B') :
    IsIBundle (g ∘ p) :=
  h.homeomorph_comp g

/-- The part of an `I`-bundle over any subset of the base is an `I`-bundle. -/
theorem restrict_base (h : IsIBundle p) (s : Set B) : IsIBundle (s.restrictPreimage p) :=
  h.restrictPreimage s

/-- Locality: a continuous map is an `I`-bundle as soon as it is one over the members of an
open cover of the base, and conversely. -/
theorem iff_locally :
    IsIBundle p ↔ Continuous p ∧
      ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ IsIBundle (U.restrictPreimage p) :=
  isIBundle_iff_continuous_and_forall_exists_isOpen

/-- The product of an `I`-bundle with a space is an `I`-bundle over the product of the base
with that space. -/
theorem prod_space (h : IsIBundle p) (C : Type*) [TopologicalSpace C] :
    IsIBundle (Prod.map p (id : C → C)) :=
  h.prodMap C

/-- A compact total space has a compact base. -/
theorem compact_base (h : IsIBundle p) [CompactSpace E] : CompactSpace B :=
  h.compactSpace_base

/-- The total space of an `I`-bundle over a compact base is compact. -/
theorem compact_total (h : IsIBundle p) [CompactSpace B] : CompactSpace E :=
  h.compactSpace

/-- The total space of an `I`-bundle over a Hausdorff base is Hausdorff. -/
theorem hausdorff_total (h : IsIBundle p) [T2Space B] : T2Space E :=
  h.t2Space

/-- The total space of an `I`-bundle over a second countable base is second countable. -/
theorem secondCountable_total (h : IsIBundle p) [SecondCountableTopology B] :
    SecondCountableTopology E :=
  h.secondCountableTopology

/-- Over a surface the total space of an `I`-bundle is a 3-manifold with boundary: if the base
has an atlas modelled on the plane, then the total space has an atlas modelled on the closed
half-space of dimension three. -/
theorem total_chartedSpace_of_surface (h : IsIBundle p)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] :
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) E) :=
  h.nonempty_chartedSpace 2

/-- The total space of an `I`-bundle over a connected base is connected. -/
theorem connected_total (h : IsIBundle p) [ConnectedSpace B] : ConnectedSpace E :=
  h.connectedSpace

/-- The base of a connected `I`-bundle is connected. -/
theorem connected_base (h : IsIBundle p) [ConnectedSpace E] : ConnectedSpace B :=
  h.connectedSpace_base

/-- Over a one-point base an `I`-bundle is just an arc. -/
theorem iff_of_unit {p : E → Unit} : IsIBundle p ↔ Nonempty (E ≃ₜ unitInterval) := by
  constructor
  · intro h
    obtain ⟨f⟩ := h.nonempty_fiber_homeomorph ()
    have hu : p ⁻¹' {()} = univ := by
      ext x
      simp
    exact ⟨((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ E)).symm.trans f⟩
  · rintro ⟨f⟩
    apply IsHomeomorphicTrivialFiberBundle.isIBundle
    exact ⟨f.trans (Homeomorph.punitProd unitInterval).symm, fun x => rfl⟩

/-- Comparison with Mathlib: a globally trivial bundle with fibre `[0, 1]` is an `I`-bundle. -/
theorem of_isHomeomorphicTrivialFiberBundle
    (h : IsHomeomorphicTrivialFiberBundle unitInterval p) : IsIBundle p :=
  h.isIBundle

/-- Comparison with Mathlib: the projection of a `FiberBundle` with model fibre `[0, 1]` is an
`I`-bundle. -/
theorem of_fiberBundle (F : B → Type*) [TopologicalSpace (TotalSpace unitInterval F)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle unitInterval F] :
    IsIBundle (π unitInterval F) :=
  FiberBundle.isIBundle_proj F

end Properties

section Examples

/-- Example: the product `B × [0, 1]` over `B`. -/
theorem product (B : Type*) [TopologicalSpace B] :
    IsIBundle (fun x : B × unitInterval => x.1) :=
  isIBundle_fst B

/-- Example: the annulus `S¹ × [0, 1]` over the circle. -/
theorem annulus : IsIBundle (fun x : Circle × unitInterval => x.1) :=
  isIBundle_fst Circle

/-- Example: the thickened torus `T² × [0, 1]` over the torus. -/
theorem thickenedTorus : IsIBundle (fun x : (Circle × Circle) × unitInterval => x.1) :=
  isIBundle_fst (Circle × Circle)

/-- Example: the Möbius band over its core circle.  The band is the set of pairs `(z, v)` in
`S¹ × ℂ` with `v ^ 2 = s z` for some `0 ≤ s ≤ 1`; its fibre over `z` is the segment joining the
two square roots of `z`, which makes a half turn as `z` runs once around the circle. -/
theorem moebiusBand :
    IsIBundle (fun x : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} => x.1.1) :=
  CompactMoebiusBand.exists_trivialization

/-- The Möbius band is a twisted `I`-bundle: it is an `I`-bundle over the circle and not a
product. -/
theorem moebiusBand_not_product :
    IsIBundle (fun x : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} => x.1.1) ∧
      ¬ IsHomeomorphicTrivialFiberBundle unitInterval
        (fun x : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} => x.1.1) :=
  ⟨moebiusBand, CompactMoebiusBand.not_isHomeomorphicTrivialFiberBundle⟩

/-- Example: the Möbius band times a circle, an `I`-bundle over the torus. -/
theorem moebiusBand_prod_circle :
    IsIBundle
      (fun y : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} × Circle =>
        (y.1.1.1, y.2)) :=
  moebiusBand.prodMap Circle

/-- The Möbius band times a circle is a twisted `I`-bundle over the torus: it is an `I`-bundle
and not a product, because its part over a circle of the torus is the Möbius band. -/
theorem moebiusBand_prod_circle_not_product :
    IsIBundle
        (fun y : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} × Circle =>
          (y.1.1.1, y.2)) ∧
      ¬ IsHomeomorphicTrivialFiberBundle unitInterval
        (fun y : {x : Circle × ℂ // ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x.2 ^ 2 = s * x.1} × Circle =>
          (y.1.1.1, y.2)) :=
  ⟨moebiusBand_prod_circle, CompactMoebiusBand.not_isHomeomorphicTrivialFiberBundle_prodMap⟩

end Examples

section NonExamples

/-- Non-example: the identity of the circle, whose fibres are points. -/
theorem not_id : ¬ IsIBundle (fun x : Circle => x) := by
  intro h
  obtain ⟨f⟩ := h.nonempty_fiber_homeomorph 1
  have : Subsingleton ((fun x : Circle => x) ⁻¹' {1}) :=
    ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
  exact not_nonempty_homeomorph_unitInterval_of_subsingleton _ ⟨f⟩

/-- Non-example: the open annulus `S¹ × ℝ` over the circle, whose fibres are lines. -/
theorem not_openAnnulus : ¬ IsIBundle (fun x : Circle × ℝ => x.1) := by
  intro h
  obtain ⟨e, he⟩ := h 1
  exact not_nonempty_homeomorph_real_unitInterval (e.nonempty_homeomorph_of_fst he)

/-- Non-example: the torus `S¹ × S¹` over the circle, whose fibres are circles. -/
theorem not_torus : ¬ IsIBundle (fun x : Circle × Circle => x.1) := by
  intro h
  obtain ⟨e, he⟩ := h 1
  exact not_nonempty_homeomorph_circle_unitInterval (e.nonempty_homeomorph_of_fst he)

/-- Non-example: a strip `(0, 1) × [0, 1]` mapped to the whole line.  It is an `I`-bundle over
the open interval `(0, 1)` only; over the other points of the line the fibre is empty. -/
theorem not_strip_over_line :
    ¬ IsIBundle (fun x : Ioo (0 : ℝ) 1 × unitInterval => (x.1 : ℝ)) := by
  intro h
  obtain ⟨x, hx⟩ := h.surjective 2
  have := x.1.2.2
  simp only at hx
  linarith

/-- Non-example: the strip `ℝ × [0, 1]` cut along the fibre over `0`, that is, the half-strips
`(-∞, 0] × [0, 1]` and `(0, ∞) × [0, 1]` set apart, mapped to the line.  It is not locally
trivial at `0`, although the map is continuous and every fibre is an arc
(`halfStrips_continuous_and_fibers`). -/
theorem not_halfStrips :
    ¬ IsIBundle (Sum.elim (fun x : Iic (0 : ℝ) × unitInterval => (x.1 : ℝ))
      (fun x : Ioi (0 : ℝ) × unitInterval => (x.1 : ℝ))) := by
  intro h
  have : Nonempty (Iic (0 : ℝ) × unitInterval) := ⟨(⟨0, mem_Iic.2 le_rfl⟩, 0)⟩
  have : Nonempty (Ioi (0 : ℝ) × unitInterval) := ⟨(⟨1, mem_Ioi.2 one_pos⟩, 0)⟩
  exact not_connectedSpace_sum _ _ h.connectedSpace

/-- The map of `not_halfStrips` is continuous and each of its fibres is an arc: arcs as fibres
do not make an `I`-bundle without local triviality. -/
theorem halfStrips_continuous_and_fibers :
    Continuous (Sum.elim (fun x : Iic (0 : ℝ) × unitInterval => (x.1 : ℝ))
      (fun x : Ioi (0 : ℝ) × unitInterval => (x.1 : ℝ))) ∧
    ∀ b : ℝ, Nonempty (Sum.elim (fun x : Iic (0 : ℝ) × unitInterval => (x.1 : ℝ))
      (fun x : Ioi (0 : ℝ) × unitInterval => (x.1 : ℝ)) ⁻¹' {b} ≃ₜ unitInterval) :=
  ⟨continuous_sumElim_prod_fst,
    nonempty_fiber_sumElim_prod_fst_homeomorph (compl_Iic (a := (0 : ℝ)) ▸ isCompl_compl)⟩

/-- Degenerate case: the empty space is not an `I`-bundle over a nonempty base. -/
theorem not_of_isEmpty {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [IsEmpty E]
    [Nonempty B] (p : E → B) : ¬ IsIBundle p := by
  intro h
  obtain ⟨x, -⟩ := h.surjective (Classical.arbitrary B)
  exact isEmptyElim x

/-- Degenerate case: every map to the empty space is an `I`-bundle, with empty total space. -/
theorem of_isEmpty_base {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [IsEmpty B]
    (p : E → B) : IsIBundle p :=
  fun b => isEmptyElim b

end NonExamples

end IsIBundle
