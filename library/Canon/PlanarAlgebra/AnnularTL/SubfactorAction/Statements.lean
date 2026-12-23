import Canon.PlanarAlgebra.AnnularTL.SubfactorAction
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra
import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.TraceExpectation

/-!
# Statement: subfactor planar algebras split into irreducible annular Temperley–Lieb modules
-/

open scoped ENNReal
open Subfactor AnnularTL

universe u v w t

namespace PlanarAlgebraB

/-- **Subfactor planar algebras split into irreducible annular Temperley–Lieb modules.**

First part. Let `Φ` present a subfactor planar algebra with loop parameter `δ > 0`: every level
is finite-dimensional, the spaces without marked points are lines, the partition function is
positive and spherical (all these are clauses of `IsSubfactorPlanarAlgebra`, the first by
`IsCStar`), and both contractible loops have the value `δ`. Then, on the spaces `Φ.levelSpace a` of the objects `a` of
the shaded annular category:
* the maps `Z_T` of annular Temperley–Lieb tangles are linear, independent of the presenting
  combination and unchanged by isotopy; radial tangles act as identities, gluing as composition,
  and a contractible circle, in whatever region, as the factor `δ`;
* every space is finite-dimensional, those of the two empty boundaries of dimension one, and
  `⟨x, y⟩ = Z(y* x)` is an inner product, linear in `x`, for which `Z_{T*}` is adjoint to `Z_T`,
  `T*` being the annulus inverted at fixed angle, so that its part above the hole is that of `T`
  read upside down;
* there is a family of irreducible submodules that are pairwise orthogonal, together span every
  space,
  and of which only finitely many are non-zero at each boundary.

Second part. An extremal inclusion `N ≤ M` of factors of type II₁ with `[M : N] = δ ^ 2` has a
Jones tower, and for each of its Jones towers the relative commutants `(T 0)' ∩ T k` carry such a
subfactor planar algebra: boxes and the Jones projections are evaluated in the tower, the
shaded empty level is `(T 1)' ∩ T 1`, the inner product is `δ ^ k * tr (y* x)`, and closing the
first string of `x` in `(T 0)' ∩ T (k + 1)` around the left gives `δ` times the conditional
expectation of `x` onto `(T 1)' ∩ T (k + 1)` that preserves `tr`; so it decomposes in the same
way. As in Jones's corollary,
`(T 1)' ∩ T (k + 1)` and `(T 0)' ∩ T k` have the same dimension, and so have the ranges on
`(T 0)' ∩ T (k + 1)` of the maps of all the `2 * (k + 1)` annular tangles `F_i`: left and right
multiplication by each `e i` with `1 ≤ i ≤ k`, which are multiples of those of the tangles in which
two neighbouring end points of one edge are capped off, and the maps that close the last and the
first string.

Convention: finite dimension of every level is part of a subfactor planar algebra, by the clause `IsCStar` of `IsSubfactorPlanarAlgebra`, so it is no separate hypothesis.

Catalogue: qt-thm-w-subfactor-planar-algebras-split-into-irreducible
First proved or stated (we believe): Jones (1999), Planar algebras, I [planar algebra and annular action]; Jones (2001), The annular structure of subfactors [splitting into irreducible modules]. -/
theorem exists_orthogonal_decomposition_annularTL :
    (∀ (L : ℕ → Type u) (P : ℕ → Type v) [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)]
      [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)]
      (incl : ∀ k, P k →ₐ[ℂ] P (k + 1)) (Φ : Presentation ℂ L P incl) (δ : ℝ),
      Φ.IsSubfactorPlanarAlgebra → 0 < δ → (∀ s, Φ.loopParameter s = (δ : ℂ)) →
      ((∀ (a b : ShadedObj) (T : AnnularTLTangle a b),
          IsLinearMap ℂ (Φ.annularMap T) ∧
          ∀ y, Φ.annularMap T ⟨Φ.levelMap a y, Φ.levelMap_mem a y⟩ =
            ⟨Φ.levelMap b (MonoidAlgebra.mapDomain T.insert y), Φ.levelMap_mem b _⟩) ∧
        (∀ (a b : ShadedObj) (T T' : AnnularTLTangle a b),
          T.IsIsotopic T' → Φ.annularMap T = Φ.annularMap T') ∧
        (∀ (a : ShadedObj) (x : Φ.levelSpace a),
          Φ.annularMap (AnnularTLTangle.id a) x = x) ∧
        (∀ (a b c : ShadedObj) (S : AnnularTLTangle b c) (T : AnnularTLTangle a b)
          (x : Φ.levelSpace a),
          Φ.annularMap (S.comp T) x = Φ.annularMap S (Φ.annularMap T x)) ∧
        (∀ (a b : ShadedObj) (T T' : AnnularTLTangle a b) (x : Φ.levelSpace a),
          T.IsCircleRemoval T' → Φ.annularMap T x = (δ : ℂ) • Φ.annularMap T' x)) ∧
      ((∀ a : ShadedObj, Module.Finite ℂ (Φ.levelSpace a) ∧
          (∀ y : Φ.levelSpace a, IsLinearMap ℂ fun x => Φ.levelForm x y) ∧
          (∀ x y : Φ.levelSpace a, Φ.levelForm y x = star (Φ.levelForm x y)) ∧
          ∀ x : Φ.levelSpace a, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ Φ.levelForm x x = (r : ℂ)) ∧
        (∀ s : Bool, Module.finrank ℂ (Φ.levelSpace (.empty s)) = 1) ∧
        ∀ (a b : ShadedObj) (T : AnnularTLTangle a b) (x : Φ.levelSpace a) (y : Φ.levelSpace b),
          Φ.levelForm (Φ.annularMap T x) y = Φ.levelForm x (Φ.annularMap T.adjoint y)) ∧
      ∃ (J : Type) (W : J → ∀ a, Submodule ℂ (Φ.levelSpace a)),
        (∀ j, Φ.IsIrreducibleAnnularSubmodule (W j)) ∧
        (∀ i j, i ≠ j → ∀ (a : ShadedObj), ∀ x ∈ W i a, ∀ y ∈ W j a, Φ.levelForm x y = 0) ∧
        ∀ a : ShadedObj, {j | W j a ≠ ⊥}.Finite ∧ ⊤ ≤ ⨆ j, W j a) ∧
    ∀ (H : Type t) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M → IsExtremal N M →
      ∀ δ : ℝ, 0 < δ → VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) →
      (∃ (B : Type t) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr) ∧
      ∀ (B : Type w) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
        (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr →
      ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
        (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
          (fun k => relativeCommutant (T 0) (T k)) incl),
        Φ.IsSubfactorPlanarAlgebra ∧ (∀ s, Φ.loopParameter s = (δ : ℂ)) ∧
        (∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)), (incl k x : B) = x ∧
          Φ.toFun k (MonoidAlgebra.single (TangleB.box x) 1) = x) ∧
        (∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
          (Φ.toFun k (MonoidAlgebra.single (TangleB.jonesE k i) 1) : B) = (δ : ℂ) • e i) ∧
        (∀ x : relativeCommutant (T 0) (T (levelIndex (.empty true))),
          x ∈ Φ.levelSpace (.empty true) ↔ (x : B) ∈ relativeCommutant (T 1) (T 1)) ∧
        (∀ (a : ShadedObj) (x y : Φ.levelSpace a),
          Φ.levelForm x y = (δ : ℂ) ^ a.weight *
            tr (star ((y : relativeCommutant (T 0) (T (levelIndex a))) : B) *
              ((x : relativeCommutant (T 0) (T (levelIndex a))) : B))) ∧
        (∀ k : ℕ, ∃ E' : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 1)))
            (relativeCommutant (T 0) (T (k + 1))) E' ∧
          ∀ x : relativeCommutant (T 0) (T (k + 1)), (Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).capLeft 1) : B) =
              (δ : ℂ) • E' x) ∧
        (∀ k : ℕ, ∃ d : ℕ, Module.finrank ℂ (relativeCommutant (T 0) (T k)) = d ∧
          Module.finrank ℂ (relativeCommutant (T 1) (T (k + 1))) = d ∧
          Set.finrank ℂ (Set.range fun x => Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).closeRight.addStrand 1)) = d ∧
          Set.finrank ℂ (Set.range fun x => Φ.toFun (k + 1)
            (MonoidAlgebra.single (TangleB.box (k := k + 1) x).capLeft 1)) = d ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ k →
            Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
                (LinearMap.mulLeft ℂ (e i))) = d ∧
            Module.finrank ℂ ((relativeCommutant (T 0) (T (k + 1))).toSubalgebra.toSubmodule.map
                (LinearMap.mulRight ℂ (e i))) = d) ∧
        ∃ (J : Type) (W : J → ∀ a, Submodule ℂ (Φ.levelSpace a)),
          (∀ j, Φ.IsIrreducibleAnnularSubmodule (W j)) ∧
          (∀ i j, i ≠ j → ∀ (a : ShadedObj), ∀ x ∈ W i a, ∀ y ∈ W j a, Φ.levelForm x y = 0) ∧
          ∀ a : ShadedObj, {j | W j a ≠ ⊥}.Finite ∧ ⊤ ≤ ⨆ j, W j a := sorry

end PlanarAlgebraB
