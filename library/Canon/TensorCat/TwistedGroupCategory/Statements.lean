/-
The gauge theory of a finite group in dimension three, as a fully extended field theory:
statement.
-/
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.MonoidalFun
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TwistedGroupCategory
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The twisted gauge theory of a finite group in dimension three

For a finite group `G` and a level `τ`, a 2-cocycle on `G` with values in hermitian lines,
there is a fully extended oriented field theory in dimension three, with values in the
symmetric monoidal 3-category of finite tensor categories over `ℂ`, whose value at the point
is the twisted group category of `τ`.

* `TensorCat.exists_oriented_fieldTheory_twistedGroupCategory`: the statement.

The 3-category of finite tensor categories enters through a presentation
`TensorCat.TCPresentation`, and the oriented bordisms are the bordisms with an
`(X, ζ)`-structure for a classifying pair of the inclusion `Matrix.rotationGroup.inclusion 3`
of the rotation group `SO(3)` in Mathlib's `Matrix.orthogonalGroup`.
-/

namespace TensorCat

open CategoryTheory Simplicial Opposite HigherCat

/-- **Dijkgraaf–Witten theory** (Freed, Hopkins, Lurie and Teleman, §4.2). Let `G` be a
finite group and `τ` a 2-cocycle on `G` with values in hermitian lines. There is a fully
extended oriented field theory in dimension three with values in the 3-category of finite
tensor categories over `ℂ` whose value at the point is the twisted group category of `τ`:

* there is a symmetric monoidal complete 3-fold Segal space with a presentation as the
  3-category of finite tensor categories over `ℂ`;
* the inclusion of the rotation group `SO(3)` in `O(3)` has a classifying pair:
  a CW complex `X` with a vector bundle of rank 3 with inner product and a weakly
  contractible principal `SO(3)`-bundle `Q` over `X` mapping equivariantly to its
  orthonormal frames;
* for every such space `A` with a presentation `P` and every such classifying pair, one
  symmetric monoidal functor `Z` from the bordisms with an orientation, in the form of an
  `(X, ζ)`-structure, to `A` has, at the point framed by the image of any point of `Q`, a
  value equivalent to the object of the twisted group category of `τ`.

Catalogue: qt-thm-dijkgraaf-witten-theory

Convention: orientations are (X, ζ)-structures for any classifying pair of SO(3), the point carrying any frame from Q; the target is any symmetric monoidal complete 3-fold Segal space presented as the 3-category of finite tensor categories, and equality of the value at the point is equivalence of objects.
First proved or stated (we believe): Dijkgraaf, Witten (1990), Topological gauge theories and group cohomology; Freed (1994), Higher algebraic structures and quantization; Freed, Hopkins, Lurie, Teleman (2010), Topological quantum field theories from compact Lie groups [statement in this form]. -/
theorem exists_oriented_fieldTheory_twistedGroupCategory (G : Type) [Group G] [Finite G]
    (τ : groupCohomology.HermitianLineCocycle G) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
          Nonempty (TCPresentation ℂ A)) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation ℂ A,
        ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
          [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
          [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
          (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
          [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
              (Matrix.rotationGroup.inclusion 3 :
                Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ →
            ∃ Z : (symmMonoidalFun
                (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
              ∀ q : Q,
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordStrGamma.evalPoint
                    ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                    (op ⦋0⦌) Z)
                  (P.obj (twistedGroupCategory τ)) :=
  sorry

end TensorCat
