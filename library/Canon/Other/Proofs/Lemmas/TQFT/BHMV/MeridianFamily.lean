import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianEigen
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The operators of disjoint meridians

The skeins of a collar act on the state space by an algebra homomorphism, so the curves of a
diagram give commuting operators. A curve that bounds a meridian disc multiplies the nonzero
vector of the empty link by `-(A² + A⁻²)`, and at a root of unity of odd order the space is finite
dimensional.

## Main results

* `Canon.BHMVPlanar.vector_empty_ne_zero`
* `Canon.BHMVPlanar.finite_bhmvStateSpace_of_odd`
* `Canon.BHMVPlanar.exists_meridianFamily`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {genera : List ℕ}

/-- The vector of the empty link is not zero. -/
theorem vector_empty_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (A : Rˣ) :
    bhmvStateSpace.vector R A (FramedLink.emptyLink (𝓡 3)
        (standardHandlebodyUnion genera)) ≠ 0 := by
  intro h
  have h0 := congrArg (emptyPairing R A genera) h
  rw [emptyPairing_vector, map_zero] at h0
  refine Skein.SpaceBracket.mk_empty_ne_zero A ((SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_)).trans h0)
  simp [inSpace, FramedLink.support, FramedLink.emptyLink, FramedLink.map]

/-- At a root of unity of odd order at least three the state spaces are finite dimensional. -/
theorem finite_bhmvStateSpace_of_odd {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N)
    (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N) (genera : List ℕ) :
    Module.Finite K (bhmvStateSpace K A genera) := by
  have hA' := IsPrimitiveRoot.coe_units_iff.1 hA
  refine finite_bhmvStateSpace (orderOf_pos_iff.1 (by rw [← hA'.eq_orderOf]; omega)) (fun h => ?_)
    genera
  have h2 : N ∣ 2 ^ 2 := hA'.dvd_of_pow_eq_one 4 h
  have := Nat.le_of_dvd one_pos ((Nat.Coprime.pow_right 2
    (Nat.coprime_two_right.2 hN)).dvd_of_dvd_mul_right (by simpa using h2 : N ∣ 1 * 2 ^ 2))
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {F : Type*}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F} {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The curves of a diagram that bound meridian discs give commuting operators with the vector of
the empty link as a common eigenvector, and they are values of one homomorphism of algebras, for
which that vector is cyclic. -/
theorem exists_meridianFamily {R : Type*} [CommRing R] {A : Rˣ}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    (P : SimpleDiagram I F)
    (d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera)
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) :
    ∃ (Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera))
      (T : Fin P.numComponents → Module.End R (bhmvStateSpace R A genera)),
      (∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L))) ∧
      (∀ i, IsTQFTOperator hc (P.component i).flatLift (T i)) ∧
      (∀ i, T i = Φ (SkeinAlgebra.mk o R A (P.component i).flatLift)) ∧
      (∀ i j, Commute (T i) (T j)) ∧
      (∀ i, T i (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _)) =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • bhmvStateSpace.vector R A (FramedLink.emptyLink _ _)) ∧
      (∀ i x, T i (Φ x (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _))) =
        Φ (SkeinAlgebra.mk o R A (P.component i).flatLift * x)
          (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _))) ∧
      ∀ v, ∃ x, Φ x (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _)) = v := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := R) (A := A) hc
  refine ⟨Φ, fun i => Φ (SkeinAlgebra.mk o R A (P.component i).flatLift), hΦ, fun i => hΦ _,
    fun i => rfl, fun i j => ?_,
    fun i => MeridianEigen.isTQFTOperator_apply_empty A hc (hd i) (hΦ _),
    fun i x => by rw [map_mul, Module.End.mul_apply], exists_apply_vector_empty_eq hΦ⟩
  rcases eq_or_ne i j with rfl | h
  exacts [Commute.refl _, (commute_mk_flatLift o R A (P.disjoint h)).map Φ]

end Canon.BHMVPlanar
