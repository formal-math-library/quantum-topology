import Canon.PrTensor.Presentation.Proofs.Model.MoritaCondition
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalTupling
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridExt

/-!
# Grids with canonical units

A grid has canonical units when its planes at the empty colours are trivial and the level diagrams
of all its rows and columns have canonical units. Restriction preserves this. Such a grid on one
colour is determined by its plane at that colour and, if it is Morita, the one on no colour is
unique.

## Main definitions

* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits`: canonical units.

## Main results

* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.ext_plane`: equality on one colour.
* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.eq_of_isMorita`: equality on no
  colour.
* `BraidedDualizability.BrTensModel.PlaneTupling.IsCanonical.hasCanonicalUnits_grid`: grids of
  canonical tuplings.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridData

/-- The unit data of a grid is canonical: its planes at empty colours are trivial and the unit data
of every row and every column is canonical. -/
structure HasCanonicalUnits (L : GridData k m P Q) : Prop where
  /-- The planes at empty colours are trivial. -/
  plane_empty : ∀ {S : Fin m → Bool}, IsColourEmpty S → L.plane S = trivialPlane k P Q
  /-- The rows have canonical units. -/
  level : ∀ p q g, (L.level p q g).HasCanonicalUnits
  /-- The columns have canonical units. -/
  colLevel : ∀ i j h, (L.colLevel i j h).HasCanonicalUnits

namespace HasCanonicalUnits

variable {L : GridData k m P Q}

/-- Restriction preserves canonical units. -/
theorem pullback {m' : ℕ} {P' Q' : Type} [Preorder P'] [Preorder Q'] (hL : L.HasCanonicalUnits)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) : (L.pullback φ f e).HasCanonicalUnits where
  plane_empty {S} hS := by
    change (L.plane (φ.toFun S)).restrict f e = _
    rw [hL.plane_empty (φ.map_empty hS)]
    rfl
  level p q g := by
    rw [L.level_pullback φ f e p q g]
    exact (hL.level _ _ (e.monotone g)).pullback φ f
  colLevel i j h := by
    rw [L.colLevel_pullback φ f e i j h]
    exact (hL.colLevel _ _ (f.monotone h)).pullback φ e

/-- The level of a row on one colour is that of the row of the plane. -/
theorem level_eq {L : GridData k 1 P Q} (hL : L.HasCanonicalUnits) (p q : Q) (g : p ≤ q) :
    L.level p q g = LevelData.ofCollage ((L.plane (fullColour 1)).row p q g) :=
  (L.level p q g).pullback_self.symm.trans (hL.level p q g (ColourMap.id 1))

/-- The level of a column on one colour is that of the column of the plane. -/
theorem colLevel_eq {L : GridData k 1 P Q} (hL : L.HasCanonicalUnits) (i j : P) (h : i ≤ j) :
    L.colLevel i j h = LevelData.ofCollage ((L.plane (fullColour 1)).col i j h) :=
  (L.colLevel i j h).pullback_self.symm.trans (hL.colLevel i j h (ColourMap.id 1))

/-- On one colour grids with canonical units and the same plane at it are equal. -/
theorem ext_plane {L L' : GridData k 1 P Q} (hL : L.HasCanonicalUnits) (hL' : L'.HasCanonicalUnits)
    (h : L.plane (fullColour 1) = L'.plane (fullColour 1)) : L = L' := by
  refine ext_of_levels (fun S ↦ ?_) (fun p q g ↦ ?_) fun i j g ↦ ?_
  · rcases IsColourEmpty.or_eq_const S with hS | rfl
    · exact (hL.plane_empty hS).trans (hL'.plane_empty hS).symm
    · exact h
  · rw [hL.level_eq, hL'.level_eq, h]
  · rw [hL.colLevel_eq, hL'.colLevel_eq, h]

/-- Over no colour two Morita grids with canonical units are equal. -/
theorem eq_of_isMorita {L L' : GridData k 0 P Q} (hL : L.HasCanonicalUnits) (hM : L.IsMorita)
    (hL' : L'.HasCanonicalUnits) (hM' : L'.IsMorita) : L = L' :=
  ext_of_levels
    (fun _ ↦ (hL.plane_empty fun i ↦ i.elim0).trans (hL'.plane_empty fun i ↦ i.elim0).symm)
    (fun p q g ↦ (moritaCondition.eq_empty ⟨_, hM.level p q g, hL.level p q g⟩).trans
      (moritaCondition.eq_empty ⟨_, hM'.level p q g, hL'.level p q g⟩).symm)
    fun i j h ↦ (moritaCondition.eq_empty ⟨_, hM.colLevel i j h, hL.colLevel i j h⟩).trans
      (moritaCondition.eq_empty ⟨_, hM'.colLevel i j h, hL'.colLevel i j h⟩).symm

end HasCanonicalUnits

end GridData

namespace PlaneTupling.IsCanonical

variable {B : Fin m → Plane k P Q} {M : PlaneTupling B}

/-- The grid of a canonical tupling has canonical units. -/
theorem hasCanonicalUnits_grid (hM : M.IsCanonical) : M.grid.HasCanonicalUnits where
  plane_empty := hM.plane_empty
  level p q g φ :=
    (M.grid.level_pullback φ OrderHom.id OrderHom.id p q g).symm.trans (hM.pullback_level φ p q g)
  colLevel i j h φ :=
    (M.grid.colLevel_pullback φ OrderHom.id OrderHom.id i j h).symm.trans
      (hM.pullback_colLevel φ i j h)

end PlaneTupling.IsCanonical

end BraidedDualizability.BrTensModel

end
