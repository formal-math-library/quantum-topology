import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for manifolds over a space with a vector bundle, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe, to which the small bordisms with an
`(X, ζ)`-structure, the orthogonal group and the frames of `ζ` are lifted.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, with its map, for targets of any size.** Let
`C` be a symmetric monoidal `(∞, n)`-category with duals, of whatever universe, where `n = 0` is
allowed, let `X` be a small CW complex and `E` a vector bundle of rank `n` with inner product
on `X`. The field theories on the lifted bordisms with an `(X, E)`-structure form an
`∞`-groupoid; restriction to the lifted framed bordisms along each frame is a weak homotopy
equivalence from their space to the space of `O(n)`-equivariant maps from the frames to the framed
field theories; and this map, followed by evaluation at a frame and then at the framed point, is
evaluation at the point whose structure is that frame, on simplices of field theories of every
dimension.

Catalogue: qt-thm-w-std-anysize-tangential-cobordism-hypothesis

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: bordisms as in Calaque–Scheimbauer, not completed; they, X, E and O(n) are small and lifted to the universe of C; C∼ with its O(n)-action is the space of framed theories; spaces enter by singular complexes on extended simplices, and the value at a frame is taken at its constant simplices. -/
theorem tangential_cobordism_hypothesis (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalFrames n E C) ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
        (T : (symmMonoidalFun
          (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k),
        (liftedEvalPoint n C).app k
            (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
              (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
          (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point x b))).app k T :=
  sorry

end StandardForms.AnySize
