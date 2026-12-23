import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for `(X, ζ)`-manifolds, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe.  The bordisms, the orthogonal group and the
frames of the bundle are small and are lifted to that universe.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, for targets of any size.** Let `C` be a
symmetric monoidal `(∞, n)`-category with duals, of whatever universe, let `X` be a CW complex and
let `E` be a real vector bundle of rank `n` on `X` with an inner product.

1. The symmetric monoidal functors from the lifted bordisms with an `(X, E)`-structure to `C` form
   an `∞`-groupoid.
2. Evaluation at the framed point is a weak homotopy equivalence from the space of symmetric
   monoidal functors on the lifted framed bordisms, on which `O(n)` acts by changing the framings,
   to the underlying `∞`-groupoid of `C`, which thereby carries an action of `O(n)`.
3. The space of the functors of part 1 is weakly equivalent to the space of `O(n)`-equivariant maps
   from the orthonormal frames of `E` to the space of functors of part 2.

Catalogue: qt-thm-w-std-anysize-structured-cobordism-hypothesis

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C is a symmetric monoidal complete n-fold Segal space in any universe, to which the small bordisms, frames and O(n) are lifted; C∼ with its O(n)-action is the space of framed theories (Corollary 2.4.10), which part 2 compares with C∼; spaces enter by singular complexes. -/
theorem structured_cobordism_hypothesis (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalPoint n C) ∧
      ∃ f : (symmMonoidalFun
            (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
          (equivariantHom
            (liftSSet.{w}
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
            (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
              (Bundle.orthonormalFrameBundle n E).TotalSpace))
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet,
        IsWeakEquivalence f :=
  sorry

end StandardForms.AnySize
