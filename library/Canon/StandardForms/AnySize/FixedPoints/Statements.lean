import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.FixedPointsPullback
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Structure groups with the map named, for targets of any size

For a classifying pair of a homomorphism to the orthogonal group, the field theories with that
structure and with values in a target of any universe are the homotopy fixed points of the group
on the framed field theories, by an explicit map that depends on one choice only up to homotopy.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

/-- **The cobordism hypothesis for a structure group, with its map, for targets of any size.** Let
`C` be a symmetric monoidal `(∞, n)`-category with duals, of whatever universe, `χ : G → O(n)` a
continuous homomorphism and `pr : P → X` a principal `G`-bundle over a CW complex with weakly
contractible total space, with a map `φ` over `X` to the frames of a rank `n` bundle `E` with
inner product that is equivariant along `χ`. The bordisms, `G` and `P` are small and are lifted to
the universe of `C`; the case `n = 0`, in which `O(n)` is trivial, is included.

* The field theories on bordisms with an `(X, E)`-structure form an `∞`-groupoid.
* Equivariant maps `u` from the universal space of `Sing G` to the singular complex of `P` exist.
* For every such `u` the composite of restriction along the frames, pullback along `φ` and
  precomposition with `u` is a weak homotopy equivalence to the homotopy fixed points of `G` on
  framed field theories.
* Any two choices of `u` give homotopic maps.

Catalogue: qt-thm-w-std-anysize-structuregroup-fixed-points

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: C is a symmetric monoidal complete n-fold Segal space, n = 0 included; C∼ with its O(n)-action is the space of framed theories; bordisms as in Calaque–Scheimbauer, not completed; X, E, G, P are small; a principal bundle's action is continuous; homotopic means joined by one simplicial homotopy. -/
theorem structureGroup_fixed_points (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedCompHom C χ
    IsEssentiallyConstant
        (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
      Nonempty ((homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) ∧
      (∀ u, IsWeakEquivalence
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)) ∧
      ∀ u u', Nonempty (SSet.Homotopy
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)
        (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u' _)) :=
  sorry

end StandardForms.AnySize
