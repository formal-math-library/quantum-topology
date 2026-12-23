import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLinear
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The action of arc diagrams on cobordisms

An arc diagram turns smoothings placed in its holes into a smoothing, and cobordisms placed in the
cylinders over its holes into a cobordism, multilinearly modulo the local relations: a functor of
several variables between the categories of cobordisms.
-/

namespace Canon.ArcCode

open CategoryTheory BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (R : Type*) [CommRing R]

/-- The operation of an arc diagram on the categories `Cob³/l`: smoothings are placed in its holes,
and combinations of undotted cobordisms in the cylinders over them, extended multilinearly.



-/
noncomputable def cobFunctor : (∀ i, UndottedCob R (k i)) ⥤ UndottedCob R l where
  obj X := ⟨D.fillSmoothing fun i => (X i).smoothing⟩
  map f := ⟨D.fillLocal (localRelations R) fun i => (f i).1,
    D.fillLocal_mem_undottedHom fun i => (f i).2⟩
  map_id _ := Subtype.ext D.fillLocal_id
  map_comp f g := Subtype.ext (D.fillLocal_localComp (fun i => (f i).1) fun i => (g i).1)

theorem cobFunctor_obj (X : ∀ i, UndottedCob R (k i)) :
    ((D.cobFunctor R).obj X).smoothing = D.fillSmoothing fun i => (X i).smoothing :=
  rfl

variable {R}

theorem cobFunctor_map_ofCobordism {X Y : ∀ i, UndottedCob R (k i)}
    (f : ∀ i, Cobordism (X i).smoothing (Y i).smoothing) (hf : ∀ i, (f i).IsUndotted) :
    (D.cobFunctor R).map (fun i => UndottedCob.ofCobordism (f i) (hf i) : X ⟶ Y) =
      UndottedCob.ofCobordism (D.fillCobordism f) (D.isUndotted_fillCobordism hf) :=
  Subtype.ext (D.fillLocal_localClass f)

theorem cobFunctor_map_update_add {X Y : ∀ i, UndottedCob R (k i)} (f : X ⟶ Y) (i : Fin d)
    (g g' : X i ⟶ Y i) :
    (D.cobFunctor R).map (Function.update f i (g + g') : X ⟶ Y) =
      (D.cobFunctor R).map (Function.update f i g : X ⟶ Y) +
        (D.cobFunctor R).map (Function.update f i g' : X ⟶ Y) := by
  refine Subtype.ext ?_
  have h : ∀ a : X i ⟶ Y i, (fun j => ((Function.update f i a : X ⟶ Y) j).1) =
      Function.update (fun j => (f j).1) i a.1 := fun a => by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  show D.fillLocal (localRelations R) _ = D.fillLocal _ _ + D.fillLocal _ _
  rw [h, h, h]
  exact (D.fillLocal (localRelations R)).map_update_add _ _ _ _

end Canon.ArcCode
