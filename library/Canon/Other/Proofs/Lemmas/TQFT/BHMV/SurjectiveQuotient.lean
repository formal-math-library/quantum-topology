import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeColour
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Surjectivity
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.VacuumPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# The state space is a quotient representation of the skein algebra

At a primitive `2p`-th root of unity, `p ≥ 3`, the skeins of a collar act onto all endomorphisms of
a finite-dimensional state space of the standard handlebodies.

## Main results

* `Canon.BHMVPlanar.exists_surjective_algHom_isTQFTOperator`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {genera : List ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [CompactSpace F] {o : ManifoldOrientation I F} {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
  {A : 𝕜ˣ} {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- At a primitive `2p`-th root of unity the skein algebra of a collared surface maps onto the
endomorphisms of a finite-dimensional state space. -/
theorem exists_surjective_algHom_isTQFTOperator {p : ℕ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : 𝕜) (2 * p)) [Module.Finite 𝕜 (bhmvStateSpace 𝕜 A genera)]
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c) :
    ∃ Φ : SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera),
      Function.Surjective Φ ∧ ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o 𝕜 A L)) := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := 𝕜) (A := A) hc
  set M := (p - 1) / 2 with hMdef
  have h2 : orderOf (A ^ 2) = p := by
    rw [orderOf_pow' A two_ne_zero, ← (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf,
      Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ two_pos]
  have hM : 1 ≤ M := by omega
  have hq : orderOf (A ^ 2) = 2 * M + 1 ∨ orderOf (A ^ 2) = 2 * M + 2 := by
    rw [h2]; omega
  obtain ⟨t, ht, hP⟩ := SolidTorus.exists_threadEach_coreMeridian_vacuum hM hq
  obtain ⟨-, z, -, hz⟩ := exists_adds_meridians_longitudes hΦ
  refine ⟨Φ, surjective_of_meridians_vacuum (spanSpace 𝕜 A) hΦ ht hP
    (Finset.nodup_toList Finset.univ) fun T hT v =>
    prod_meridians_mem_vacuum_line hM hq (fun ho q => ⟨Φ (z q), hz q, ?_⟩)
      (Finset.nodup_toList Finset.univ) (fun q => Finset.mem_toList.2 (Finset.mem_univ q)) hT v, hΦ⟩
  rw [← ho, h2]
  exact aeval_longitude_eq_one ⟨M, by omega⟩ hp hA (hz q)

end Canon.BHMVPlanar
