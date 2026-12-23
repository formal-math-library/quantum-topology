import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SurjectiveQuotient
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.TQFT.BHMV.StateSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Proofs: the skein algebra acts on the Kauffman bracket TQFT space, as all endomorphisms
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- Every closed oriented surface has a boundary collar in standard handlebodies, and the operators
of skeins form a homomorphism of complex algebras from the skein algebra at `ζ_k` to the
endomorphisms of the space of the surface.

Route: the source cites Blanchet–Habegger–Masbaum–Vogel for the morphism and gives no argument;
the operator of a skein and its descent to the quotient by the radical are
`exists_linearMap_isTQFTOperator`, its independence of the height of the collar is
`IsTQFTOperator.unique`, and the product law is `exists_algHom_isTQFTOperator`; the collar exists
by the classification of surfaces, component by component
(`StandardCollar.exists_isBoundaryCollar_closedSurface`); departures: the morphism is built from
the skein module of the handlebodies (skeins are pushed below a collar by `exists_handlebodyPush`
and `IsBoundaryCollar.exists_push`) rather than from the functor of the TQFT, so it holds at every
invertible parameter and the value of `ζ_k` is not used. -/
theorem exists_skeinAlgebra_hom_bhmvStateSpace_proved (k : ℕ) (_hk : 2 ≤ k) (A : ℂˣ)
    (_hA : (A : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k : ℕ)))
    (F : ClosedOrientedManifold 2) :
    (∃ (genera : List ℕ) (c : F.carrier × openUnitInterval → standardHandlebodyUnion genera),
      IsBoundaryCollar (Skein.thickeningOrientation F.orientation)
        (standardHandlebodyOrientation genera) c) ∧
    ∀ (genera : List ℕ) (c : F.carrier × openUnitInterval → standardHandlebodyUnion genera)
      (hc : IsBoundaryCollar (Skein.thickeningOrientation F.orientation)
        (standardHandlebodyOrientation genera) c),
    ∃ Φ : SkeinAlgebra F.orientation ℂ A →ₐ[ℂ] Module.End ℂ (bhmvStateSpace ℂ A genera),
      ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk F.orientation ℂ A L)) :=
  ⟨StandardCollar.exists_isBoundaryCollar_closedSurface F,
    fun _ _ hc => exists_algHom_isTQFTOperator hc⟩

/-- At a primitive `2p`-th root of unity, `p ≥ 3`, every closed oriented surface has a collar in
standard handlebodies, and the skein algebra maps onto the endomorphisms of the space of the
surface by the operators of skeins, which so form a quotient algebra.

Route: the source cites Blanchet–Habegger–Masbaum–Vogel and gives no argument. The morphism is
`exists_algHom_isTQFTOperator`, the collar
`StandardCollar.exists_isBoundaryCollar_closedSurface`;
the finite dimension of the space is `BHMVPlanar.finite_bhmvStateSpace`; surjectivity is
`BHMVPlanar.surjective_of_meridians_vacuum`: the product of the vacuum polynomials in the meridians
of the holes projects onto the line of the empty link
(`BHMVPlanar.prod_meridians_mem_vacuum_line`) and, below it, the longitudes detect every nonzero
vector, as their polynomials take a nonzero value on the core and a meridian
(`SolidTorus.exists_threadEach_coreMeridian_vacuum`). Departures: no functor, modular category or
basis of coloured trivalent graphs is used; the space is reduced at the cuts through the holes. -/
theorem exists_surjective_skeinAlgebra_hom_bhmvStateSpace_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : ClosedOrientedManifold 2) :
    (∃ (genera : List ℕ) (c : F.carrier × openUnitInterval → standardHandlebodyUnion genera),
      IsBoundaryCollar (Skein.thickeningOrientation F.orientation)
        (standardHandlebodyOrientation genera) c) ∧
    ∀ (genera : List ℕ) (c : F.carrier × openUnitInterval → standardHandlebodyUnion genera)
      (hc : IsBoundaryCollar (Skein.thickeningOrientation F.orientation)
        (standardHandlebodyOrientation genera) c),
    ∃ Φ : SkeinAlgebra F.orientation ℂ A →ₐ[ℂ] Module.End ℂ (bhmvStateSpace ℂ A genera),
      Function.Surjective Φ ∧ (∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk F.orientation ℂ A L))) ∧
        Nonempty ((SkeinAlgebra F.orientation ℂ A ⧸ RingHom.ker Φ) ≃ₐ[ℂ]
          Module.End ℂ (bhmvStateSpace ℂ A genera)) := by
  have h2p : orderOf A = 2 * p := (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm
  have : ∀ genera, Module.Finite ℂ (bhmvStateSpace ℂ A genera) := fun genera =>
    BHMVPlanar.finite_bhmvStateSpace (orderOf_pos_iff.1 (by omega))
      (fun h => by
        have := Nat.le_of_dvd (by norm_num) (h2p ▸ orderOf_dvd_of_pow_eq_one h)
        omega) genera
  refine ⟨StandardCollar.exists_isBoundaryCollar_closedSurface F, fun genera c hc => ?_⟩
  obtain ⟨Φ, hΦ, hop⟩ := BHMVPlanar.exists_surjective_algHom_isTQFTOperator hp hA hc
  exact ⟨Φ, hΦ, hop, ⟨Ideal.quotientKerAlgEquivOfSurjective hΦ⟩⟩

end Canon
