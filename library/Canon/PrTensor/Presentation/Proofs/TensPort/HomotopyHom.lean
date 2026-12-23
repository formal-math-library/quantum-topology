import Canon.PrTensor.Presentation.Proofs.TensPort.VertexFibre
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Spaces of morphisms as homotopy fibres

The homotopy fibres over tuples of objects are strictly functorial in `[a]` and in the simplicial
space. For an `(n + 1)`-uple simplicial space and two objects, the fibres at `a = 1` of the slices
in the first index form the `n`-uple simplicial space of morphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace SimplicialSpace

open Canon.SimplicialSpace

variable {X : SimplicialSpace}

namespace vertexFibre



variable {a b : SimplexCategory} {x : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌}

theorem const_map_apply (θ : a ⟶ b) (i : Fin (a.len + 1)) (l : SimplexCategoryᵒᵖ)
    (σ : (X.obj (op b)).obj l) :
    (X.map (SimplexCategory.const ⦋0⦌ a i).op).app l ((X.map θ.op).app l σ) =
      (X.map (SimplexCategory.const ⦋0⦌ b (θ.toOrderHom i)).op).app l σ := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
  congr 4

/-- Restriction of homotopy fibres along an operator. -/
def reindex (θ : a ⟶ b) {x' : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (h : ∀ i, x' i = x (θ.toOrderHom i)) : (vertexFibre X) x ⟶ (vertexFibre X) x' where
  app l := ↾fun s ↦
    { simplex := (X.map θ.op).app l s.simplex
      path := fun i ↦ s.path (θ.toOrderHom i)
      path_zero := fun i ↦ by rw [s.path_zero, h i]
      path_one := fun i ↦ by rw [s.path_one, const_map_apply] }
  naturality l l' g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ ?_
    · exact NatTrans.naturality_apply (X.map θ.op) g _
    · rfl

variable {Y : SimplicialSpace}

/-- The map of homotopy fibres induced by a map of simplicial spaces. -/
def map (F : X ⟶ Y) {y : Fin (b.len + 1) → (Y _⦋0⦌) _⦋0⦌}
    (h : ∀ i, y i = (F.app (op ⦋0⦌)).app _ (x i)) : (vertexFibre X) x ⟶ (vertexFibre Y) y where
  app l := ↾fun s ↦
    { simplex := (F.app (op b)).app l s.simplex
      path := fun i ↦ s.path i ≫ F.app (op ⦋0⦌)
      path_zero := fun i ↦ by
        simp [h i, ← SSet.const_comp, ← Category.assoc, s.path_zero]
      path_one := fun i ↦ by
        rw [← Category.assoc, s.path_one, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom
          (NatTrans.congr_app (F.naturality (SimplexCategory.const ⦋0⦌ b i).op) l) _) }
  naturality l l' g := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ VertexFibreSimplex.ext ?_ (funext fun i ↦ ?_)
    · exact NatTrans.naturality_apply (F.app (op b)) g _
    · exact Category.assoc _ _ _

/-- The point of the homotopy fibre given by a simplex over its own vertices. -/
noncomputable def ofSimplex (σ : (X.obj (op b)) _⦋0⦌)
    (h : ∀ i, x i = (X.map (SimplexCategory.const ⦋0⦌ b i).op).app _ σ) :
    ((vertexFibre X) x) _⦋0⦌ where
  simplex := σ
  path i := CartesianMonoidalCategory.fst _ _ ≫ SSet.const (x i)
  path_zero i := by simp
  path_one i := by
    rw [h i]
    simp only [SSet.ι₁_fst_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]

end vertexFibre

end SimplicialSpace

namespace MultiSimplicialSpace

open Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- The simplicial space `[a] ↦ X_{a, k}`. -/
def sliceAt (X : MultiSimplicialSpace (n + 1)) (k : (MultiSimplex n)ᵒᵖ) : SimplicialSpace :=
  X.slice ⋙ (evaluation _ _).obj k

end MultiSimplicialSpace

end BraidedDualizability.BrTensModel.Universe
