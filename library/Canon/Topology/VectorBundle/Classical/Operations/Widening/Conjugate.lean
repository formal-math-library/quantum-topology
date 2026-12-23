import Canon.Topology.VectorBundle.Classical.Operations

open Bundle

namespace ConjugateBundleWidening

/-- The family with fibre `ℂ` over every point of `Bool`.

Catalogue: ht-def-conjugate-bundle. -/
abbrev complexLineFamily : Bool → Type := fun _ => ℂ

/-- The indiscrete topology on the total space of `complexLineFamily`: no set but `∅` and the
whole space is open.

Catalogue: ht-def-conjugate-bundle. -/
abbrev indiscreteTotal : TopologicalSpace (TotalSpace ℂ complexLineFamily) := ⊤

attribute [local instance] indiscreteTotal

/-- In a fibre of the conjugate of the family, `i` acts by `i̅ = -i`: `i · 1 = -i`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-conjugate-bundle. -/
theorem smul_toConj_one (b : Bool) :
    (Complex.I • ConjugateSpace.toConj (1 : ℂ) : ConjugateBundle complexLineFamily b) =
      ConjugateSpace.toConj (-Complex.I) := by
  change ConjugateSpace.toConj (starRingEnd ℂ Complex.I * 1) = ConjugateSpace.toConj (-Complex.I)
  rw [Complex.conj_I, mul_one]

/-- The conjugate's total space carries the topology of the total space of the family, here the
indiscrete one.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-conjugate-bundle. -/
theorem conjugate_topology_eq_top :
    (ConjugateBundle.TotalSpace.topologicalSpace :
      TopologicalSpace (TotalSpace (ConjugateSpace ℂ) (ConjugateBundle complexLineFamily))) = ⊤ :=
  rfl

/-- The projection from an indiscrete total space over `Bool`, every fibre inhabited (`z`), is not
continuous: the preimage of
`{true}` is neither empty nor everything.

Catalogue: ht-def-conjugate-bundle. -/
theorem not_continuous_proj_of_top {F : Type*} {E : Bool → Type*}
    [TopologicalSpace (TotalSpace F E)] (htop : ‹TopologicalSpace (TotalSpace F E)› = ⊤) (z : ∀ b, E b) :
    ¬ Continuous (π F E) := by
  intro hc
  have ho : IsOpen (π F E ⁻¹' {true}) := (isOpen_discrete _).preimage hc
  rw [htop, TopologicalSpace.isOpen_top_iff] at ho
  rcases ho with h | h
  · have hm : (⟨true, z true⟩ : TotalSpace F E) ∈ π F E ⁻¹' {true} := rfl
    rw [h] at hm
    exact hm
  · have hm : (⟨false, z false⟩ : TotalSpace F E) ∈ π F E ⁻¹' {true} := h ▸ Set.mem_univ _
    exact Bool.false_ne_true hm

/-- The usual assumption fails at this instance: the family is no fibre bundle with fibre `ℂ`
(so no complex vector bundle), since its projection is not continuous.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Crainic, Differential Geometry lecture notes, Chapter 1; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-conjugate-bundle. -/
theorem isEmpty_fiberBundle : IsEmpty (FiberBundle ℂ complexLineFamily) :=
  ⟨fun h => not_continuous_proj_of_top rfl (fun _ => (0 : ℂ))
    (by have := h; exact FiberBundle.continuous_proj ℂ complexLineFamily)⟩

/-- Nor is its conjugate a fibre bundle with fibre `ℂ̄`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Crainic, Differential Geometry lecture notes, Chapter 1; Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-conjugate-bundle. -/
theorem isEmpty_fiberBundle_conjugate :
    IsEmpty (FiberBundle (ConjugateSpace ℂ) (ConjugateBundle complexLineFamily)) :=
  ⟨fun h => by
    have := h
    exact not_continuous_proj_of_top rfl (fun _ => ConjugateSpace.toConj (0 : ℂ))
      (FiberBundle.continuous_proj (ConjugateSpace ℂ) (ConjugateBundle complexLineFamily))⟩

end ConjugateBundleWidening
