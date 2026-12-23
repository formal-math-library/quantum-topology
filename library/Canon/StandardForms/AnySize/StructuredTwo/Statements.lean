import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two, for targets of any size

The form of the cobordism hypothesis for manifolds with a structure given by a plane bundle with
inner product, for a target in an arbitrary universe. The bordisms, the group `O(2)` and the frames
are small and are lifted to the universe of the target.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds in dimension two, for targets of any size.**
Let `C` be a symmetric monoidal `(∞, 2)`-category with duals, of whatever universe, `X` a small CW
complex and `E` a plane bundle with inner product on `X`. Evaluation at the point is a weak homotopy
equivalence from the space of theories on the lifted framed bordisms onto the space of objects
of `C`; the theories on the lifted bordisms with an `(X, E)`-structure form an `∞`-groupoid, and
restriction along the frames is a weak homotopy equivalence onto the space of `O(2)`-equivariant
maps from the frames to the space of framed theories.

Catalogue: qt-thm-w-std-anysize-structured-dimension-two

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C is a symmetric monoidal complete 2-fold Segal space in any universe; small bordisms (not completed), O(2) and frames are lifted to it; C∼ with its O(2)-action is the space of framed theories; equivariant maps are strict maps from the free space of singular frames, as in the general statement. -/
theorem structured_dimension_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] :
    IsWeakEquivalence (liftedEvalPoint 2 C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2)) C) ∧
      IsWeakEquivalence (liftedEvalFrames 2 E C) :=
  sorry

end StandardForms.AnySize
