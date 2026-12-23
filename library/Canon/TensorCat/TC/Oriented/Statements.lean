/-
Spherical fusion categories as homotopy fixed points of the rotation group, and their
oriented field theories: statements.
-/
import Canon.Bordism.Higher.ClosedManifold
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularCompHom
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.Pivotal
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TC.Presentation.MoritaTC
import Canon.TensorCat.TC.ScalarValue
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Oriented field theories of spherical fusion categories

The orthogonal group `O(3)` acts on the 3-framed fully extended field theories with values in
a symmetric monoidal 3-category by changing the framings. By the cobordism hypothesis these
field theories are the fully dualizable objects, through their values at the point, and the
field theories on bordisms with an orientation are the homotopy fixed points of the rotation
group `SO(3)`.

* `TensorCat.exists_homotopyFixedPoint_of_isSpherical`: the conjecture of Douglas,
  Schommer-Pries and Snyder that a spherical fusion category over a field of characteristic
  zero is the object of a homotopy fixed point of `SO(3)`, and so of an oriented field
  theory.
* `TensorCat.exists_homotopyFixedPoint_isScalar_isManifoldInvariant`: their conjecture that,
  over an algebraically closed field, the oriented field theory can be taken with the state
  sum invariants of Turaev–Viro and Barrett–Westbury as its values on closed oriented
  3-manifolds. The value on a closed manifold is a 3-dimensional endomorphism of the unit,
  a scalar, and enters through `TensorCat.TCPresentation.IsScalarValue`.

The rotation group is `Matrix.rotationGroup 3`, with its inclusion
`Matrix.rotationGroup.inclusion 3` in Mathlib's `Matrix.orthogonalGroup`; the symmetric
monoidal 3-category of finite tensor categories is `ComparisonTheorems.TCPresentation.IsTC`, and a finite
tensor category is one of its objects through a presentation `TensorCat.TCPresentation`. The
oriented field theory of a homotopy fixed point enters through
`HigherBord.PBordStrGamma.IsTheoryOfFixedPoint`: for a classifying pair of the inclusion of the
rotation group, a field theory `Z` on bordisms with an orientation is a field theory of the
homotopy fixed point `h` when the map of the cobordism hypothesis for manifolds with a structure
group, the restriction along the frames of the classifying pair, sends `Z` into the path component
of `h`.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat
open ComparisonTheorems.TCPresentation (IsTC)
open scoped Manifold ContDiff

/-- **Conjecture of Douglas, Schommer-Pries and Snyder** (Conjecture 15). Let `k` be a field
of characteristic zero and `C` a fusion category over `k` with a spherical structure; the
endomorphisms of its unit are the scalars, the unit being absolutely simple wherever the
source speaks of a spherical structure. The symmetric monoidal 3-category `TC` of finite tensor
categories over `k` exists, and there is a classifying pair of the inclusion of `SO(3)` in `O(3)`:
a CW complex `X` with a vector bundle of rank 3 with inner product and a weakly contractible
principal `SO(3)`-bundle `Q` over `X` mapping equivariantly to its orthonormal frames. Let `A` be
`TC`. Its cells have a presentation by finite tensor categories, bimodule categories, functors and
transformations; for every such presentation `P`, the category `C` is regarded as the object of `A`
with the label `C`. The rotation group `SO(3)` acts through its inclusion in `O(3)` on the space of
3-framed field theories with values in `A`. Then:

* the object of `C` is fully dualizable in `A`;
* there is a homotopy fixed point of `SO(3)` in that space whose underlying framed field
  theory has, at the point, a value equivalent to the object of `C`;
* for every such homotopy fixed point `h` and every classifying pair of the inclusion of
  `SO(3)`, with its space `X`, its vector bundle `ζ` and its principal bundle `Q`, there is a
  field theory `Z` on the bordisms with an orientation, in the form of an `(X, ζ)`-structure,
  with values in `A`, that is a field theory of `h`: the map of the cobordism hypothesis for
  oriented manifolds, the restriction along the frames of `Q`, sends `Z` into the path
  component of `h`; and the value of `Z` at the point framed by the image of any point of `Q`
  is equivalent to the object of `C`.

Catalogue: qt-prop-spherical-fusion-categories-admit-so-3-homotopy-fixed-point

First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories [conjecture]; Freed, Scheimbauer, Teleman (2026), Fully local Reshetikhin–Turaev theories [spherical structures and SO(3)-invariance data].
See more: dsps-dualizable-tensor-categories p.18

Convention: `C` is an object of `TC` by any labelling of the cells of `TC` that respects identities, composites and products; spherical structures need an absolutely simple unit (p. 10): End(1) = k; K(TC) with O(3)-action: 3-framed theories; orientations: (X, ζ)-structures for SO(3) -/
theorem exists_homotopyFixedPoint_of_isSpherical (k : Type) [Field k] [CharZero k]
    (C : FinTensorCat.{0, 0, 1} k) [RightRigidCategory C.carrier] [PivotalCategoryB C.carrier]
    [IsSpherical C.carrier] [IsFusion k C.carrier] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
          (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A →
        Nonempty (TCPresentation k A) ∧ ∀ P : TCPresentation k A,
        letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
          (Matrix.rotationGroup.inclusion 3)
        IsFullyDualizable A (P.obj C) ∧
        (∃ h : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
              (P.obj C)) ∧
          ∀ h : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
            IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                  ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
                (P.obj C) →
              ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
                [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
                [MulAction (Matrix.rotationGroup 3) Q]
                [ContinuousSMul (Matrix.rotationGroup 3) Q]
                (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
                [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
                [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
                [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
                [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
                (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace)
                (hφ : Bundle.IsClassifyingReduction
                  (Matrix.rotationGroup.inclusion 3 :
                    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ),
                  ∃ Z : (symmMonoidalFun
                      (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
                    HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                        (Matrix.rotationGroup.inclusion 3) E hφ Z h ∧
                      ∀ q : Q,
                        IsEquivalentObj (A.obj (1 : ℕ))
                          ((HigherBord.PBordStrGamma.evalPoint
                            ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                            (op ⦋0⦌) Z)
                          (P.obj C) :=
  sorry

/-- **Conjecture of Douglas, Schommer-Pries and Snyder**: the oriented field theory of a
spherical fusion category is the state sum. Let `k` be an algebraically closed field of
characteristic zero and `C` a fusion category over `k` with a spherical structure. The symmetric
monoidal 3-category `TC` of finite tensor categories over `k` exists, and there is a classifying
pair of the inclusion of `SO(3)` in `O(3)`: a CW complex with a vector bundle of rank 3 with inner
product and a weakly contractible principal `SO(3)`-bundle over it mapping equivariantly to its
orthonormal frames. Let `A` be `TC`. Its cells have a presentation by finite tensor categories,
bimodule categories, functors and transformations; for every such presentation `P`, the category
`C` is regarded as the object of `A` with the label `C`. Let `SO(3)` act through its inclusion in
`O(3)` on the space of 3-framed field theories with values in `A`. Then the object of `C` is fully
dualizable in `A`, and there is a homotopy fixed point `h` of `SO(3)` in that space with these
properties:

* it is a fixed-point structure on `C`: its underlying framed field theory has, at the
  point, a value equivalent to the object of `C`;
* for every classifying pair of the inclusion of `SO(3)`, with its principal bundle `Q`, there
  is a field theory `Z` on the bordisms with an orientation, with values in `A`, that is a
  field theory of `h`, the map of the cobordism hypothesis for oriented manifolds, the
  restriction along the frames of `Q`, sending `Z` into the path component of `h`, and whose
  value on every closed oriented 3-manifold is its state sum invariant:
  every closed 3-manifold `M` with an orientation `o` is some 3-morphism of the bordism
  category, the manifold `(M, o)` has exactly one state sum invariant `z` for `C`, computed
  with one simple object from each isomorphism class, and the value of `Z` at every
  3-morphism `p` that is `(M, o)` is the scalar `z`: the closed 3-morphism `p` goes to the
  3-morphism of `z` times the identity transformation of the identity functor of the category
  of finite-dimensional vector spaces, a 3-endomorphism of the identity 2-morphism of the
  identity 1-morphism of the unit object, read as a loop at the unit along the equivalences of
  the presentation.

Catalogue: qt-thm-newst-046

Convention: TC is `IsTC`, and C its object by any presentation (cells, identities, composites, products), so also the source's; that these fix A is neither proved nor used; all classifying pairs of SO(3), both claimed to exist; dualizables with SO(3)-action: 3-framed theories, by value at the point; scalars: up to equivalences of P.
First proved or stated (we believe): Douglas, Schommer-Pries, Snyder (2013), Dualizable tensor categories [fixed point part, as a conjecture]; Freed, Scheimbauer, Teleman (2026), Fully local Reshetikhin–Turaev theories [fixed point part]. -/
theorem exists_homotopyFixedPoint_isScalar_isManifoldInvariant (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{0, 0, 1} k) [RightRigidCategory C.carrier] [PivotalCategoryB C.carrier]
    [IsSpherical C.carrier] [IsFusion k C.carrier] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
          (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsTC k A →
        Nonempty (TCPresentation k A) ∧ ∀ P : TCPresentation k A,
        letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
          (Matrix.rotationGroup.inclusion 3)
        IsFullyDualizable A (P.obj C) ∧
        ∃ h : (homotopyFixedPoints
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
          IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
              (P.obj C) ∧
            ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
              [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
              [MulAction (Matrix.rotationGroup 3) Q]
              [ContinuousSMul (Matrix.rotationGroup 3) Q]
              (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
              [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
              [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
              [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
              [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
              (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace)
              (hφ : Bundle.IsClassifyingReduction
                (Matrix.rotationGroup.inclusion 3 :
                  Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ),
                ∃ Z : (symmMonoidalFun
                    (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
                  HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                      (Matrix.rotationGroup.inclusion 3) E hφ Z h ∧
                    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                      [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
                      (o : Manifold.Orientation (𝓡∂ 3) M),
                      (∃ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj
                          (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
                          HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) ∧
                        ∃ z : k,
                          (∀ z' : k,
                              StateSum.IsManifoldInvariant k C.carrier M o z' ↔ z' = z) ∧
                            ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3
                                3).obj (1 : ℕ)).obj
                                  (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
                              HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
                                P.IsScalarValue Z p z :=
  sorry

end TensorCat
