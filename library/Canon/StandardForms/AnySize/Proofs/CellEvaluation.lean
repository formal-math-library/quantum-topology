import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.StandardForms.AnySize.Proofs.SmallSupport

/-!
# Functors out of a lifted source and their values at a cell, from small targets

Let `A` be a small `Γ`-object in n-uple simplicial spaces.  The symmetric monoidal functors from
the lift of `A` to a symmetric monoidal complete target of any universe form an `∞`-groupoid, and
evaluation at the lift of a cell of `A` of any multi-index is a weak equivalence, as soon as this
is so for all small targets.  The small targets may be taken to have duals if the large one has.

## Main results

* `StandardForms.AnySize.isEssentiallyConstant_symmMonoidalFun_of_small`
* `StandardForms.AnySize.isWeakEquivalence_evalAt_of_small`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- Evaluation of homotopy coherent maps at a vertex of a level of their source, natural in the
target. -/
def coherentFromEvalAt {P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}} (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (x : (P.obj (m, k)) _⦋0⦌) :
    coherentFrom P ⟶ levelOf m k where
  app _ := coherentNat.evalAt (m, k) x
  naturality _ _ i := coherentNat.postcomp_evalAt (Functor.uncurry.map i) (m, k) x

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **Functors out of a lifted source form an `∞`-groupoid** when they do for small targets. -/
theorem isEssentiallyConstant_symmMonoidalFun_of_small (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsEssentiallyConstant (symmMonoidalFun A Z)) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} A) C) := by
  refine isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma A)
    (hasKanLevels_of_complete hC) fun T hT => ?_
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY,
    isEssentiallyConstant_of_iso e.hom (isEssentiallyConstant_liftGamma (h Z hZ hdZ))⟩

/-- The functors from a lifted source to a lifted target are the lifted functors, compatibly with
evaluation at a cell of any multi-index. -/
theorem symmMonoidalFunLiftIso_evalAt (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFunLiftIso A Z).hom.app (op (zeroIndex n)) ≫
        symmMonoidalFun.evalAt (A := liftGamma.{w} A) (liftGamma.{w} Z) k (ULift.up p) =
      SSet.uliftFunctor.{w, 0}.map (symmMonoidalFun.evalAt Z k p) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- **Evaluation at a lifted cell is a weak equivalence** when it is one for small targets. -/
theorem isWeakEquivalence_evalAt_of_small (hC : IsSymmetricMonoidalComplete C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsWeakEquivalence (symmMonoidalFun.evalAt Z k p)) :
    IsWeakEquivalence (symmMonoidalFun.evalAt (A := liftGamma.{w} A) C k (ULift.up p)) := by
  refine HasSmallSupport.isWeakEquivalence_app
    (.coherentFrom (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma A) (zeroIndex n)))
    (.levelOf _ _) (coherentFromEvalAt (1 : ℕ) k _) hC fun Z hZ hd => ?_
  have hK := hasKanLevels_liftGamma.{w} (hasKanLevels_of_complete hZ)
  refine ⟨KeepsKan.coherentFrom _ _ hK, KeepsKan.levelOf _ _ _ hK, ?_⟩
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((symmMonoidalFunLiftIso A Z).hom.app (op (zeroIndex n)))) ?_
  exact (congrArg IsWeakEquivalence (symmMonoidalFunLiftIso_evalAt Z k p)).mpr
    (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (h Z hZ hd))

end StandardForms.AnySize
