/-
Tests for the Harish-Chandra projection of the h-adic quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.HarishChandra
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Published3.QuantumGroup.HarishChandraProjection
import Mathlib.Data.Complex.Basic

/-!
# Tests for `Published3.QuantumGroup.harishChandraProjection`

For a datum of finite type over a field of characteristic zero and a series `t` with nonzero
constant coefficient the projection exists and is unique, it is the identity on the Cartan piece,
it vanishes on `F_i U_h` and on `U_h E_i`, and it is multiplicative on the elements of weight zero,
in particular on the centre.  Its value at `E_i F_i` is the commutator of `E_i` and `F_i`.  In a PBW
basis it keeps the terms without root vectors.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

section FiniteType

variable {I : Type*} [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- Property: for a datum of finite type and `t` with nonzero constant coefficient exactly one
linear map to the Cartan piece takes the outer factors of a triangular product to their counits. -/
theorem existsUnique_harishChandraProjection (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    ∃! p : UhB k C t →ₗ[k⟦X⟧] triangularPieces.hadic k C t .zero,
      ∀ y ∈ triangularPieces.hadic k C t .neg, ∀ u : triangularPieces.hadic k C t .zero,
        ∀ x ∈ triangularPieces.hadic k C t .pos,
          p (y * u * x) = (UhB.counit k C t y * UhB.counit k C t x) • u :=
  Links.HarishChandra.existsUnique_projection hC ht

/-- Property: the projection takes the outer factors of a triangular product to their counits. -/
theorem harishChandraProjection_mul_mul (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    ∀ y ∈ triangularPieces.hadic k C t .neg, ∀ u : triangularPieces.hadic k C t .zero,
      ∀ x ∈ triangularPieces.hadic k C t .pos, harishChandraProjection k C t (y * u * x) =
        (UhB.counit k C t y * UhB.counit k C t x) • u := by
  have h := existsUnique_harishChandraProjection hC ht
  rw [harishChandraProjection, dif_pos h]
  exact h.choose_spec.1

/-- Value: the projection is the identity on the Cartan piece. -/
theorem harishChandraProjection_coe (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (u : triangularPieces.hadic k C t .zero) : harishChandraProjection k C t u = u := by
  have h := harishChandraProjection_mul_mul hC ht 1 (one_mem _) u 1 (one_mem _)
  rwa [one_mul, mul_one, map_one, mul_one, one_smul] at h

/-- Value: the projection vanishes on the right multiples of the generators `F_i`. -/
theorem harishChandraProjection_F_mul (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (z : UhB k C t) : harishChandraProjection k C t (UhB.F k C t i * z) = 0 :=
  Links.HarishChandra.projection_F_mul (harishChandraProjection_mul_mul hC ht) hC ht i z

/-- Value: the projection vanishes on the left multiples of the generators `E_i`. -/
theorem harishChandraProjection_mul_E (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I)
    (z : UhB k C t) : harishChandraProjection k C t (z * UhB.E k C t i) = 0 :=
  Links.HarishChandra.projection_mul_E (harishChandraProjection_mul_mul hC ht) hC ht i z

/-- Value: the projection takes `E_i F_i` to the commutator of `E_i` and `F_i`, which is
`(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem harishChandraProjection_E_mul_F (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) (i : I) :
    (harishChandraProjection k C t (UhB.E k C t i * UhB.F k C t i) : UhB k C t) =
      UhB.E k C t i * UhB.F k C t i - UhB.F k C t i * UhB.E k C t i := by
  have h1 : UhB.E k C t i * UhB.F k C t i - UhB.F k C t i * UhB.E k C t i ∈
      triangularPieces.hadic k C t .zero := by
    rw [UhB.E_mul_F_sub]
    exact UhB.cartan_mem_closure_adjoin_H k C t i _
  have h2 := harishChandraProjection_coe hC ht ⟨_, h1⟩
  rw [map_sub, harishChandraProjection_F_mul hC ht, sub_zero] at h2
  rw [h2]

/-- Property: the projection is multiplicative when the second factor has weight zero, so it
restricts to a homomorphism of algebras on the centre, the Harish-Chandra homomorphism. -/
theorem harishChandraProjection_mul (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    {y : UhB k C t} (hy : ∀ i, Commute (UhB.H k C t i) y) (z : UhB k C t) :
    harishChandraProjection k C t (z * y) =
      harishChandraProjection k C t z * harishChandraProjection k C t y :=
  Links.HarishChandra.projection_mul (harishChandraProjection_mul_mul hC ht) hC ht hy z

/-- Link: in the topological PBW basis `F^(m) K_m H^κ E^(n)` of a reduced word the projection keeps
the terms with `m = 0` and `n = 0`. -/
theorem hasSum_harishChandraProjection [DecidableEq I] (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsReducedWord w)
    (he : Hadic.IsTopologicalBasis k (UhB.pbwFamily k C t w)) (z : UhB k C t) :
    Hadic.HasSum k (fun κ => he.coord z (0, 0, κ) • UhB.cartanMonomial k C t κ)
      (harishChandraProjection k C t z : UhB k C t) :=
  Links.HarishChandra.hasSum_projection (harishChandraProjection_mul_mul hC ht) hC ht hw he z

end FiniteType

/-- Example: for quantum `𝔰𝔩₂` over `ℂ⟦h⟧` with `q = e^{h / 2}` the projection vanishes at `F E` and
not at `E F`, so the order of the factors matters and the projection is not multiplicative. -/
theorem harishChandraProjection_typeA_one :
    harishChandraProjection ℂ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2))
        (UhB.F ℂ _ _ 0 * UhB.E ℂ _ _ 0) = 0 ∧
      harishChandraProjection ℂ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2))
        (UhB.E ℂ _ _ 0 * UhB.F ℂ _ _ 0) ≠ 0 := by
  have hC : (CartanDatum.typeA 1).IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have ht : constantCoeff (PowerSeries.C (1 / 2 : ℂ)) ≠ 0 := by simp
  refine ⟨harishChandraProjection_F_mul hC ht 0 _, fun h => ?_⟩
  have h1 := harishChandraProjection_E_mul_F hC ht 0
  rw [h, ZeroMemClass.coe_zero] at h1
  have h2 := congrArg (UhB.rankOneRep ℂ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2))) h1
  rw [map_zero, map_sub, map_mul, map_mul, UhB.rankOneRep_E, UhB.rankOneRep_F] at h2
  simpa using congrFun (congrFun h2 0) 0

end Published3.QuantumGroup
