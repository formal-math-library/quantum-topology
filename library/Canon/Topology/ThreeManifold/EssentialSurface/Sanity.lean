import Canon.Topology.ThreeManifold.EssentialSurface
import Canon.Topology.ThreeManifold.Incompressible

open Set Topology
open scoped Manifold

namespace IsEssentialSurfaceTests

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]

/-- A connected essential surface that is two-sided is incompressible.

An earlier form of this statement did not ask for two-sidedness. `IsIncompressibleSurface`
asks its surface to be two-sided (field `twoSided`: one bicollar `F × [-1, 1] → M` through `f`).
`IsEssentialSurface` admits one-sided surfaces, such as the core torus `S¹ × {core}` of
`S¹ ×` (a closed Möbius band), so the statement without that hypothesis is false. This was
argued informally.

The extra hypothesis `h₂` is the statement of the field `twoSided`; only the proofs that the
bicollar passes through `f` at `0` differ. The other five fields come from connectedness and
from the four clauses shared with `IsEssentialSurface`. -/
theorem isIncompressibleSurface_of_connected_of_twoSided {f : C(F, M)} [ConnectedSpace F]
    (h : IsEssentialSurface f)
    (h₂ : ∃ C : C(F × Icc (-1 : ℝ) 1, M), IsEmbedding C ∧
      (∀ y, C (y, ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩) = f y) ∧
      ∀ y ∈ (𝓡∂ 2).boundary F, ∀ t, C (y, t) ∈ (𝓡∂ 3).boundary M) :
    IsIncompressibleSurface f :=
  ⟨inferInstance, h.isClosedEmbedding, h.preimage_boundary, h.locallyBicollared, h.injective_map,
    h₂⟩

theorem compactSpace {f : C(F, M)} (h : IsEssentialSurface f) : CompactSpace F :=
  h.isClosedEmbedding.compactSpace

theorem of_isEmpty [IsEmpty F] (f : C(F, M)) : IsEssentialSurface f where
  isClosedEmbedding :=
    .of_continuous_injective_isClosedMap f.continuous (fun x => isEmptyElim x) fun s _ => by
      rw [Subsingleton.elim s ∅, image_empty]
      exact isClosed_empty
  preimage_boundary := Subsingleton.elim _ _
  locallyBicollared x := isEmptyElim x
  injective_map x := isEmptyElim x
  boundaryIncompressible α := isEmptyElim (α 0)

/-- A surface sending an interior point of `F` into `∂M` is not essential: it is not proper. -/
theorem not_of_interior_to_boundary {f : C(F, M)} {x : F} (hx : x ∉ (𝓡∂ 2).boundary F)
    (hfx : f x ∈ (𝓡∂ 3).boundary M) : ¬ IsEssentialSurface f := fun h => by
  rw [← h.preimage_boundary] at hx
  exact hx hfx

/-- A surface not injective on `π₁` at some point is not essential. -/
theorem not_of_not_injective {f : C(F, M)} {x : F}
    (hx : ¬ Function.Injective (FundamentalGroup.map f x)) : ¬ IsEssentialSurface f :=
  fun h => hx (h.injective_map x)

/-- A surface with a `∂`-compressing arc is not essential: an arc `α` of `F` with ends on `∂F`,
homotopic relative ends in `M` to a path `β` in `∂M`, and homotopic relative ends in `F` to no
path in `∂F`. -/
theorem not_of_boundaryCompressing_arc {f : C(F, M)} (α : C(unitInterval, F))
    (h0 : α 0 ∈ (𝓡∂ 2).boundary F) (h1 : α 1 ∈ (𝓡∂ 2).boundary F) (β : C(unitInterval, M))
    (hβ : range β ⊆ (𝓡∂ 3).boundary M) (hαβ : (f.comp α).HomotopicRel β {0, 1})
    (hno : ∀ γ : C(unitInterval, F), range γ ⊆ (𝓡∂ 2).boundary F → ¬ α.HomotopicRel γ {0, 1}) :
    ¬ IsEssentialSurface f := fun h => by
  obtain ⟨γ, hγ, hαγ⟩ := h.boundaryIncompressible α h0 h1 ⟨β, hβ, hαβ⟩
  exact hno γ hγ hαγ

end IsEssentialSurfaceTests

