import Canon.CobordismProgram.CalabiYau.Proofs
import Canon.StandardForms.AnySize.DiscPairs
import Canon.StandardForms.AnySize.Proofs.CoherentAlong
import Canon.StandardForms.AnySize.Proofs.DualizableFamily
import Canon.StandardForms.AnySize.Proofs.DualizablePieces
import Canon.StandardForms.AnySize.Proofs.PairsReduction
import Canon.StandardForms.AnySize.Proofs.Parts

/-!
# Oriented one-dimensional theories and dualizable objects, any size

Evaluation at an oriented point is a weak equivalence from the theories on the lifted 0- and
1-manifolds to the dualizable objects of the target, a symmetric monoidal complete 2-fold Segal
space of any universe.

## Main results

* `StandardForms.AnySize.exists_equivalence_orientedPoint`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle CobordismProgram
open CobordismLow (IsDualizable dualizableCore)
open CobordismLow.DualLink (isDualizable_objMap)
open CobordismLurie (liftGamma)
open CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (truncation objMap)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- Evaluation of one-dimensional theories at an oriented point, natural in the target. -/
def evalOrientedPointNat (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    coherentAlong lowIndex (objectsDiagram (liftGamma.{w} (oneDimensional E))) ⟶
      levelOf (1 : ℕ) (op ((appendZeroFunctor 1 1).obj (zeroIndex 1))) where
  app C := liftedEvalOrientedPoint E C x b
  naturality C C' g := (congrArg (_ ≫ ·)
    (symmMonoidalFun.evalObj_eq (C' ⋙ truncation 1 1) _)).trans
      ((coherentNat.postcomp_evalAt (Functor.whiskerLeft lowIndex (Functor.uncurry.map g)) _
        _).trans (congrArg (· ≫ _) (symmMonoidalFun.evalObj_eq (C ⋙ truncation 1 1) _).symm))

variable {E} [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- **Oriented one-dimensional theories are dualizable objects**, for targets of any size. -/
theorem exists_equivalence_orientedPoint (hE : IsOrientationBundle 2 E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} (hC : IsSymmetricMonoidalComplete C) (x : X)
    (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ∃ ψ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core ⟶
        (dualizableCore (isSymmetricMonoidalComplete_truncationOne hC) : SSet.{w}),
      ψ ≫ (dualizableCore (isSymmetricMonoidalComplete_truncationOne hC)).ι =
          liftedEvalOrientedPoint E C x b ∧ IsWeakEquivalence ψ := by
  have hlift : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete Z →
      IsSymmetricMonoidal (liftGamma.{w} Z ⋙ truncation 1 1) := fun Z hZ =>
    (isSymmetricMonoidalComplete_truncationOne (isSymmetricMonoidalComplete_liftGamma_iff.2 hZ)).1
  refine HasSmallSupport.exists_equivalence_fullOn
    (.coherentAlong _ (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma (oneDimensional E))
      (zeroIndex 1))) (.levelOf (1 : ℕ) _) (evalOrientedPointNat E x b) hC
    (IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1)
    (fun Z hZ => IsDualizable (hlift Z hZ)) ?_ ?_ ?_ ?_
  · exact fun Z hZ _ _ => CobordismLow.nonempty_hasRightDual_hoSymmMonoidal_iff (hlift Z hZ)
  · intro Z hZ
    have hk : HasKanLevels Z := fun m k => (hZ.2 m).2.1 k.unop
    refine ⟨KeepsKan.coherentAlong _ _ _ (hasKanLevels_liftGamma hk),
      hasKanLevels_liftGamma hk (1 : ℕ) _, ?_⟩
    obtain ⟨-, -, -, h⟩ := noncompact_cobordism_hypothesis_proved hE Z hZ
    exact exists_equivalence_fullOn_lift
      (P₀ := IsDualizable (isSymmetricMonoidalComplete_truncationOne hZ).1) (h x b)
      ((symmMonoidalFunLiftIso (oneDimensional E) (Z ⋙ truncation 1 1)).app (op (zeroIndex 1)))
      (Iso.refl _) (symmMonoidalFunLiftIso_evalObj _) fun z => isDualizable_liftGamma _ _ z
  · exact fun Z hZ g z => isDualizable_objMap _ _ (Functor.whiskerRight g (truncation 1 1))
  · intro z hz
    refine ⟨⊥, fun c => inferInstanceAs (Small.{0} (∅ : Set _)), fun Y _ hY Z hZ e z' hz' => ?_⟩
    have hX : IsSymmetricMonoidalComplete (Functor.curry.obj (Functor.uncurry.obj C)) :=
      (Functor.curry_obj_uncurry_obj C).symm ▸ hC
    have h := isDualizable_objMap _ (isSymmetricMonoidalComplete_truncationOne hX).1
      (Functor.whiskerRight (Functor.currying.unitIso.hom.app C) (truncation 1 1)) hz
    rw [← hz'] at h
    have h' := isDualizable_objMap _ (hlift Z hZ) (Functor.whiskerRight e.inv (truncation 1 1))
      (isDualizable_of_incl hY (isSymmetricMonoidalComplete_truncationOne hX).1
        (isSymmetricMonoidalComplete_truncationOne (hY.isSymmetricMonoidalComplete_curried hC)).1
        (z := objMap ((Functor.whiskerRight e.hom (truncation 1 1)).app (1 : ℕ)) z') h)
    exact (congrArg (IsDualizable (hlift Z hZ)) (congrArg (fun t : liftGamma.{w} Z ⟶ _ =>
      objMap ((Functor.whiskerRight t (truncation 1 1)).app (1 : ℕ)) z') e.hom_inv_id)).mp h'

end StandardForms.AnySize
