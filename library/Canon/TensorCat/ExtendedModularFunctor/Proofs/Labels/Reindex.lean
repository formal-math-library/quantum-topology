/-
Extended spaces along a bijection of index sets.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Space

/-!
# Extended spaces along a bijection of index sets

Isomorphisms of the spaces of simple labels along a bijection of index sets give isomorphisms of
the extended spaces, and over the empty index set the extended space is the space of the one
labelling.

## Main results

* `BordismPresentation.ModularFunctor.Labels.Ext.reindex`,
  `BordismPresentation.ModularFunctor.Labels.Ext.emptyEquiv`: the isomorphisms.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels.Ext

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

section Reindex

variable {ι κ : Type} (e : ι ≃ κ) {V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ}
  {W : (κ → SimpleClass C) → FGModuleCat.{0} ℂ} (u : ∀ lab, V (fun i => lab (e i)) ≃ₗ[ℂ] W lab)
  (l : κ → C)

/-- An element with labels pulled back along the bijection as one of the other index set. -/
def ofReindex : Ext V (fun i => l (e i)) →ₗ[ℂ] Ext W l where
  toFun F lab :=
    { toFun := fun φ => u lab (F _ fun i => φ (e i))
      map_update_add' := fun φ k x y => by
        classical
        obtain ⟨i, rfl⟩ := e.surjective k
        simp [Function.update_comp_eq_of_injective' φ e.injective i]
      map_update_smul' := fun φ k z x => by
        classical
        obtain ⟨i, rfl⟩ := e.surjective k
        simp [Function.update_comp_eq_of_injective' φ e.injective i] }
  map_add' F F' := funext fun lab => MultilinearMap.ext fun φ => by simp
  map_smul' z F := funext fun lab => MultilinearMap.ext fun φ => by simp

variable [MonoidalCategory C] [IsFusion ℂ C] [Fintype ι] [Fintype κ]

/-- Reindexing is bijective. -/
theorem ofReindex_bijective : Function.Bijective (ofReindex e u l) := by
  have D := fun k => (nonempty_decomposition (l k)).some
  let r : Coord D ≃ Coord fun i => D (e i) := Equiv.piCongrLeft' _ e.symm
  let Φ : (∀ c : Coord fun i => D (e i), V (coordLab (fun i => D (e i)) c)) ≃ₗ[ℂ]
      ∀ c : Coord D, W (coordLab D c) :=
    (LinearEquiv.piCongrLeft' ℂ (fun c => V (coordLab (fun i => D (e i)) c)) r.symm).trans
      (LinearEquiv.piCongrRight fun c => u (coordLab D c))
  have h : ∀ F, coordEquiv W D (ofReindex e u l F) =
      Φ (coordEquiv V (fun i => D (e i)) F) := fun F => rfl
  have h' : (ofReindex e u l : Ext V (fun i => l (e i)) → Ext W l) =
      ((coordEquiv V fun i => D (e i)).trans (Φ.trans (coordEquiv W D).symm)) :=
    funext fun F => (coordEquiv W D).injective (by rw [h]; simp)
  rw [h']
  exact LinearEquiv.bijective _

/-- Isomorphisms of the spaces of simple labels along a bijection of the index sets, extended. -/
def reindex : Ext V (fun i => l (e i)) ≃ₗ[ℂ] Ext W l :=
  LinearEquiv.ofBijective (ofReindex e u l) (ofReindex_bijective e u l)

end Reindex

variable {ι : Type} [IsEmpty ι] {V : (ι → SimpleClass C) → FGModuleCat.{0} ℂ}

/-- Over the empty index set the extended space is the space of the one labelling. -/
def emptyEquiv (lab₀ : ι → SimpleClass C) (l : ι → C) : Ext V l ≃ₗ[ℂ] V lab₀ where
  toFun F := F lab₀ isEmptyElim
  invFun x lab := MultilinearMap.constOfIsEmpty ℂ _ (congrLab V (Subsingleton.elim lab₀ lab) x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv F := funext fun lab => MultilinearMap.ext fun φ => by
    obtain rfl := Subsingleton.elim lab₀ lab
    simp [Subsingleton.elim φ isEmptyElim]
  right_inv x := by simp

/-- The value over the empty index set. -/
theorem emptyEquiv_apply (lab₀ : ι → SimpleClass C) (l : ι → C) (F : Ext V l)
    (φ : ∀ i, l i ⟶ (lab₀ i).out) : emptyEquiv lab₀ l F = F lab₀ φ :=
  congrArg (F lab₀) (Subsingleton.elim _ _)

end BordismPresentation.ModularFunctor.Labels.Ext

end
