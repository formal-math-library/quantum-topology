import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.WeakEquivalence
import Canon.Topology.ClassifyingReduction
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for a structure group, for targets of any size

A symmetric monoidal `(∞, n)`-category is presented by a symmetric monoidal complete `n`-fold
Segal space whose levels lie in an arbitrary universe. The bordisms, the orthogonal group and the
structure group are small and are lifted to that universe.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for bordisms with a structure group, for targets of any size.**
Let `C` be a symmetric monoidal `(∞, n)`-category with duals, of whatever universe, and let
`χ : G → O(n)` be a continuous homomorphism of topological groups. Evaluation at the point with
its standard framing is an equivalence from the `∞`-groupoid of theories on the lifted framed
bordisms with values in `C` to the underlying `∞`-groupoid of `C`, on which the orthogonal group
therefore acts, as it acts on the framed theories through the framings. The homomorphism `χ` has a
classifying pair: a CW complex `X` with a vector bundle `ζ` of rank `n` with inner product that
is a classifying space of `G` with the bundle determined by `χ`. For every such pair, the
bordisms with an `(X, ζ)`-structure being the bordisms with a `G`-structure, the
`(∞, n)`-category of theories on the lifted ones with values in `C` is an `∞`-groupoid, and it is
equivalent to the homotopy fixed points of `G`, acting through `χ`, on the space of framed
theories.

Catalogue: qt-thm-w-std-anysize-structuregroup-cobordism-hypothesis

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: freed-cobordism-hypothesis p.28
Convention: C is a symmetric monoidal complete n-fold Segal space in any universe, to which small bordisms and groups are lifted; a G-structure is an (X, ζ)-structure for a classifying pair of χ (Notation 2.4.21), which exists, any pair being allowed; C∼ with its O(n)-action is the space of framed theories. -/
theorem structureGroup_cobordism_hypothesis (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    IsWeakEquivalence (liftedEvalPoint n C) ∧
      (∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
          (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
          Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) ∧
      ∀ {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        [TopologicalSpace P] [MulAction G P]
        (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
        (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
        Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ →
        letI := liftedCompHom C χ
        IsEssentiallyConstant
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          ∃ f : (symmMonoidalFun
                (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
              homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
                (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core,
            IsWeakEquivalence f :=
  sorry

end StandardForms.AnySize
