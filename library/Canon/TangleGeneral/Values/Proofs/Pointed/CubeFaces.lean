import Canon.TangleGeneral.Values.Proofs.Pointed.EndPlane

/-!
# Faces of cubes over faces

The index of a cube over a multi-index in two directions has an edge in every earlier direction,
and a map of the two entries gives a map of indices which keeps the vertices of these edges.  The
identifications of cubes over corepresented diagrams are natural in it.

## Main results

* `TangleGeneral.Values.len_planeIndex`: the lengths of the index of a cube.
* `TangleGeneral.Values.val_planeIndex_map_far`, `val_planeIndex_map`: the values of its maps.
* `TangleGeneral.Values.cube_map_corepMap`: naturality.
-/

open CategoryTheory Simplicial Opposite
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The lengths of the index of a cube. -/
theorem len_planeIndex (j : ℕ) (K : Fin 2 → SimplexCategory) :
    ∀ i : Fin (j + 2), ((planeIndex j).obj K i).len =
      if (i : ℕ) < j then 1 else if (i : ℕ) = j then (K 0).len else (K 1).len := by
  induction j with
  | zero => intro i; fin_cases i <;> rfl
  | succ j ih =>
    intro i
    induction i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos j)).symm
    | succ i =>
      refine (ih i).trans ?_
      simp only [Fin.val_succ, add_lt_add_iff_right, add_left_inj]

variable {K K' : Fin 2 → SimplexCategory}

/-- The maps of cubes keep the vertices of the edges. -/
theorem val_planeIndex_map_far (j : ℕ) (θ : K' ⟶ K) :
    ∀ (i : Fin (j + 2)), (i : ℕ) < j → ∀ x,
      (((planeIndex j).map θ i).toOrderHom x : ℕ) = x := by
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h
    induction i using Fin.cases with
    | zero => exact fun _ ↦ rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

/-- The maps of cubes are the given ones in the last two directions. -/
theorem val_planeIndex_map (j : ℕ) (θ : K' ⟶ K) :
    ∀ (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
      ∀ (x : Fin (((planeIndex j).obj K' i).len + 1)) (y : Fin ((K' r).len + 1)), (y : ℕ) = x →
        (((planeIndex j).map θ i).toOrderHom x : ℕ) = ((θ r).toOrderHom y : ℕ) := by
  induction j with
  | zero =>
    intro i r h x y e
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    obtain rfl : y = x := Fin.ext e
    rfl
  | succ j ih =>
    intro i r h
    induction i using Fin.cases with
    | zero => exact absurd h (by simp only [Fin.val_zero]; omega)
    | succ i => exact ih i r (by simp only [Fin.val_succ] at h; omega)

/-- An equality of indices keeps the vertices. -/
theorem val_eqToHom {A B : SimplexCategory} (e : A = B) (x : Fin (A.len + 1)) :
    ((eqToHom e).toOrderHom x : ℕ) = x := by
  subst e
  rfl

/-- **Cubes over corepresented diagrams are natural in the index.** -/
theorem cube_map_corepMap (j : ℕ) (φ : op K ⟶ op K') :
    (cube j).map (mapSpace.corepMap φ) ≫ (cubeCorep j K).hom =
      (cubeCorep j K').hom ≫ mapSpace.corepMap ((planeIndex j).op.map φ) := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    ext d l z
    apply Quiver.Hom.unop_inj
    funext i
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ih ((tailPart (j + 2)).obj d)) l) z.2
    induction i using Fin.cases with
    | zero => exact (Category.comp_id _).symm
    | succ i => exact congrFun (congrArg Quiver.Hom.unop e) i

end TangleGeneral.Values
