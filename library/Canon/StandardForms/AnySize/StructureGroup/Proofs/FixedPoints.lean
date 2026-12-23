import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories

/-!
# Lifted structured theories are homotopy fixed points

For a classifying pair of a homomorphism from a structure group to the orthogonal group, the
theories on the lifted bordisms with that structure, with values in a target with duals of any
universe, form an `∞`-groupoid that is equivalent to the homotopy fixed points of the group on the
space of lifted framed theories.

## Main results

* `StandardForms.AnySize.exists_isWeakEquivalence_liftedHomotopyFixedPoints`
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

/-- With duals, the theories on the lifted bordisms with the structure of a classifying pair of
`χ : G → O(n)` are the homotopy fixed points of `G` on the space of lifted framed theories: there
is an equivariant map from the universal space of `G` to the total space of the pair, and the
restriction of theories along the frames, followed by the pullbacks to that total space and to the
universal space, is a weak equivalence. -/
theorem exists_isWeakEquivalence_liftedHomotopyFixedPoints {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (h : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedCompHom C χ
    ∃ f : (symmMonoidalFun
            (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
          homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
            (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core,
        IsWeakEquivalence f := by
  have := h.1.continuousSMul
  obtain ⟨u⟩ := nonempty_homotopyFixedPoints_liftSSet.{w} (G := G) h.2.1.1 h.2.1.2
  exact ⟨_, isWeakEquivalence_liftedTheoriesToFixedPoints E C
    (isWeakEquivalence_liftedEvalFrames E hC hd) χ h u⟩

end StandardForms.AnySize
