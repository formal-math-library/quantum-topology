import Canon.Topology.VectorBundle.Classical.Operations

open Bundle

namespace StablyEquivalentWidening

/-- The family with fibre `ℝ` over every point of `Bool`.

Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
abbrev realLineFamily : Bool → Type := fun _ => ℝ

/-- The indiscrete topology on the total space of `realLineFamily`.

Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
abbrev indiscreteTotal : TopologicalSpace (TotalSpace ℝ realLineFamily) := ⊤

attribute [local instance] indiscreteTotal

/-- The family is stably equivalent to itself, by the identity of `E ⊕ ε⁰`. The family is not
degenerate (nonempty base, fibres `ℝ`).
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.14.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem realLineFamily_refl : StablyEquivalent ℝ ℝ realLineFamily ℝ realLineFamily :=
  ⟨0, 0, ⟨{ fiberEquiv := fun _ => LinearEquiv.refl ℝ _
            continuous_toFun := continuous_id
            continuous_invFun := continuous_id }⟩⟩

/-- The projection of the family is not continuous: the preimage of `{true}` is neither empty
nor everything, in an indiscrete space.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem not_continuous_proj : ¬ Continuous (π ℝ realLineFamily) := by
  intro hc
  have ho : IsOpen (π ℝ realLineFamily ⁻¹' {true}) := (isOpen_discrete _).preimage hc
  rw [TopologicalSpace.isOpen_top_iff] at ho
  rcases ho with h | h
  · have hm : (⟨true, (0 : ℝ)⟩ : TotalSpace ℝ realLineFamily) ∈ π ℝ realLineFamily ⁻¹' {true} :=
      rfl
    rw [h] at hm
    exact hm
  · have hm : (⟨false, (0 : ℝ)⟩ : TotalSpace ℝ realLineFamily) ∈
        π ℝ realLineFamily ⁻¹' {true} := h ▸ Set.mem_univ _
    exact Bool.false_ne_true hm

/-- The sources' assumption fails at this instance: the family is no fibre bundle with fibre
`ℝ`, so no vector bundle.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem isEmpty_fiberBundle : IsEmpty (FiberBundle ℝ realLineFamily) :=
  ⟨fun h => by
    have := h
    exact not_continuous_proj (FiberBundle.continuous_proj ℝ realLineFamily)⟩

/-- The standard case: over `Bool`, the real product bundles `ε¹` and `ε⁰` are stably
equivalent, `ε¹ ⊕ ε⁰ ≈ ε⁰ ⊕ ε¹` by the swap of the summands.
Original citation: Hatcher, Vector Bundles and K-Theory.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
theorem trivial_one_zero :
    StablyEquivalent ℝ (EuclideanSpace ℝ (Fin 1)) (TrivialOfRank ℝ Bool 1)
      (EuclideanSpace ℝ (Fin 0)) (TrivialOfRank ℝ Bool 0) := by
  let F₁ := EuclideanSpace ℝ (Fin 1)
  let F₀ := EuclideanSpace ℝ (Fin 0)
  refine ⟨0, 1, ⟨{ fiberEquiv := fun x => LinearEquiv.prodComm ℝ _ _,
                    continuous_toFun := ?_,
                    continuous_invFun := ?_ }⟩⟩
  · exact (FiberBundle.Prod.isInducing_diag F₀ (TrivialOfRank ℝ Bool 0) F₁
      (TrivialOfRank ℝ Bool 1)).continuous_iff.2 (continuous_swap.comp
      (FiberBundle.Prod.isInducing_diag F₁ (TrivialOfRank ℝ Bool 1) F₀
        (TrivialOfRank ℝ Bool 0)).continuous)
  · exact (FiberBundle.Prod.isInducing_diag F₁ (TrivialOfRank ℝ Bool 1) F₀
      (TrivialOfRank ℝ Bool 0)).continuous_iff.2 (continuous_swap.comp
      (FiberBundle.Prod.isInducing_diag F₀ (TrivialOfRank ℝ Bool 0) F₁
        (TrivialOfRank ℝ Bool 1)).continuous)

end StablyEquivalentWidening
