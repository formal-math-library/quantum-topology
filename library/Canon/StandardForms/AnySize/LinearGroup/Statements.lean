import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.StructurePresheaf
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.DerivedShape
import Canon.HigherCat.Duals
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherCat.GammaComplete
import Canon.StandardForms.AnySize.LinearGroup
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for the general linear group, and Lurie's form, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe. The bordisms, the frames, the orthogonal
and the general linear group and the shape of the structures are small and are lifted to that
universe where they meet the target.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for the general linear group recovers the cobordism hypothesis
for `(X, ζ)`-manifolds, for targets of any size** (Grady–Pavlov, Remark 4.1.29). Let `C` be a
symmetric monoidal `(∞, n)`-category with duals, of whatever universe, let `X` be a CW complex and
let `ζ` be a real vector bundle of rank `n` on `X` with an inner product, with bundle of
orthonormal frames `X̃`. Let `S` be the presheaf of `(X, ζ)`-structures on cartesian spaces. The
space `LB∫ S` with an action of the general linear group is formed as the Borel homotopy colimit
of `S`. Then:

* its image in the homotopy category of spaces with an action is the left derived shape of `S`;
* the inclusion of the orthogonal group into the general linear group is a weak equivalence
  of simplicial groups;
* the action of the general linear group on the space of theories on the lifted framed bordisms
  with values in `C`, restricted along the lift of this inclusion, is the action of the orthogonal
  group;
* evaluation at the point is an equivalence from the space of these framed theories to the
  underlying `∞`-groupoid of `C`, which thereby carries both actions;
* the `(∞, n)`-category of theories on the lifted bordisms with an `(X, ζ)`-structure is an
  `∞`-groupoid;
* restriction to the points with an `(X, ζ)`-structure is an equivalence `f` from that
  `∞`-groupoid to the space of maps from the lift of `X̃` to the framed theories that are
  equivariant for the orthogonal group: for every simplex of theories, its image at a frame,
  evaluated at the point, is its value at the point with the structure of that frame;
* the comparison map `g` of the cobordism hypothesis for the general linear group, from the
  `∞`-groupoid to the space of maps from the lift of `LB∫ S` to the framed theories that are
  equivariant for that group, is an equivalence, and both legs `p`, `q` of the span from the
  frames and `LB∫ S` are weak equivalences of spaces with an action of the orthogonal group;
  `g` followed by restriction along the lift of `q` is `f` followed by restriction along the lift
  of `p`: so `g` specialises to the evaluation `f`.

Catalogue: qt-thm-w-std-anysize-lurie-formulation

See more: grady-pavlov-geometric-cobordism-hypothesis p.31
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C, constant in smooth parameters, lies in any universe; all else is lifted to it. C× with its GL(n)- and O(n)-actions is the framed theories; LB∫(S) and X̃ being free, homotopy fixed points are equivariant maps; two spaces are equivalent when equivariant equivalences from a third reach both. -/
theorem lurie_formulation (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Nonempty ((CartesianSpace.leftDerivedShape n).obj ((CartesianSpace.cechWeakEquivalences
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).Q.obj
            (structurePresheaf n E)) ≅
        (MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))).Q.obj
            ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E))) ∧
      IsWeakEquivalence (orthogonalToGL n) ∧
      Mod.scalarRestriction
          (A := liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          (B := liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
          (SSet.uliftFunctor.{w, 0}.map (orthogonalToGL n))
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
        liftedFramedAction n C ∧
      IsWeakEquivalence (liftedEvalPoint n C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      IsWeakEquivalence (liftedEvalFrames n E C) ∧
      (∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
          (T : (symmMonoidalFun
            (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj k),
          (liftedEvalPoint n C).app k
              (((liftedEvalFrames n E C).app k T).1.app k (𝟙 k)
                (ULift.up (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                  (Bundle.orthonormalFrameBundle n E).TotalSpace)))) =
            (symmMonoidalFun.evalObj C (ULift.up (PBordStrGamma.point x b))).app k T) ∧
      IsWeakEquivalence (liftedEvalShape n E C) ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.1 ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.2 ∧
      liftedEvalShape n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.2.hom)).app
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core =
        liftedEvalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (SSet.uliftFunctor.{w, 0}.map (frameShapeSpan n E).2.1.hom)).app
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  sorry

end StandardForms.AnySize
