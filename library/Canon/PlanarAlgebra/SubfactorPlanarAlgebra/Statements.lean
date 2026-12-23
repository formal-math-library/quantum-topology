import Canon.PlanarAlgebra.PlanarHom
import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# Statement: every subfactor planar algebra comes from an extremal subfactor
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

/-- **Every subfactor planar algebra comes from an extremal subfactor** (Jones, Planar algebras I,
Theorem 4.3.1). Let `Φ` present `P` as a subfactor planar algebra with loop parameter `δ > 0`.
There are an extremal inclusion `N ≤ M` of factors of type II₁ of index `δ ^ 2`, its Jones
tower `T`, `e`, `tr` and star-algebra isomorphisms `Ω i` of `(T 0)' ∩ T i` onto `P i` with

* (i) `Ω` compatible with the inclusions;
* (ii) `Φ.normalizedTrace i (Ω i x) = tr x`;
* (iii) `Ω i` carries `(T 1)' ∩ T i` onto the span of the tangles with straight first string;
* (iv) `Ω` sends `e i` to `δ⁻¹` times the image of the tangle `E i`;

and `Ω` is an isomorphism of planar star-algebras between `P` and the planar algebra `Ψ` of the
tower: its inverse is a bijective homomorphism of planar algebras from `Φ` to `Ψ`.

Catalogue: qt-thm-w-every-subfactor-planar-algebra-arises-from-an-ex
First proved or stated (we believe): Popa (1995), An axiomatization of the lattice of higher relative commutants of a subfactor; Jones (1999), Planar algebras, I. -/
theorem exists_extremal_subfactor_of_isSubfactorPlanarAlgebra {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hΦ : Φ.IsSubfactorPlanarAlgebra) (δ : ℝ) (hδ : 0 < δ)
    (hloop : ∀ s : Bool, Φ.loopParameter s = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (inclT : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) inclT)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃⋆ₐ[ℂ] P i),
      IsExtremal N M ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      IsJonesTower N M T e tr ∧
      -- (i)
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      -- (ii)
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.normalizedTrace i (Ω i x) = tr x) ∧
      -- (iii)
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      -- (iv)
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      -- the planar algebra of the subfactor, isomorphic to the given one through `Ω`
      IsTowerPlanarAlgebra N M δ T e tr Ψ ∧
      Φ.IsPlanarHom Ψ fun i => (Ω i).symm.toAlgEquiv.toLinearMap := sorry

end PlanarAlgebraB
