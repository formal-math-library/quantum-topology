import Canon.TangleGeneral.Values.Proofs.Pointed.Plane
import Canon.TangleGeneral.Values.Proofs.Three

/-!
# The based solid

Taking based fibres over the earlier directions leaves the loops at an object in the last three
directions.  They form a solid, whose 2-morphisms have adjoints when the cells of the target one
below the last dimension do.  The based plane is its based fibre.

## Main definitions

* `TangleGeneral.Values.basedSolid j X x`, `basedSolidPoint j X x`: the solid and its base object.
* `TangleGeneral.Values.basedPlaneToEdgePlane j X x`: the based plane in the edge plane.

## Main results

* `TangleGeneral.Values.isSolid_basedSolid`
* `TangleGeneral.Values.admitsAdjoints_basedSolid`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- **The based solid**: the loops at an object over the earlier directions, in the last three. -/
def basedSolid (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    Local.Diagram 3 :=
  match j, X, x with
  | 0, X, _ => (X)
  | j + 1, X, x => basedSolid j (loopFibre X x) (loopPoint X x)

/-- The base object of the based solid. -/
def basedSolidPoint (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    NUpleSimplicialSpace.Obj (basedSolid j X x) :=
  match j, X, x with
  | 0, _, x => (x)
  | j + 1, X, x => basedSolidPoint j (loopFibre X x) (loopPoint X x)

open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart

/-- A diagram all whose edges are adjointable admits adjoints for its 1-morphisms. -/
theorem admitsAdjoints_one_of_isAdjointable {N : ℕ} {Y : Local.Diagram N}
    (hY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f) : AdmitsAdjoints 1 Y :=
  AdmitsAdjointCells.admitsAdjoints hY fun f ↦ by
    obtain ⟨ω, hω, e, -⟩ := (h f).exists_right
    obtain ⟨ω', hω', e', -⟩ := (h f).exists_left
    exact ⟨⟨ω, hω, e⟩, ⟨ω', hω', e'⟩⟩

/-- Three directions admit adjoints for their 2-morphisms when their edge plane does for its
edges. -/
theorem admitsAdjoints_two_of_edgePlane {Y : Local.Diagram 3}
    (h : AdmitsAdjoints 1 (edgePlane Y)) : AdmitsAdjoints 2 Y := by
  unfold AdmitsAdjoints at h ⊢
  rw [CobordismGeneral.Values.cells_fixFirst Nat.one_pos] at h
  exact h

/-- The based plane is the based fibre of the based solid. -/
theorem basedPlane_succ (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    basedPlane (j + 1) X x = loopFibre (basedSolid j X x) (basedSolidPoint j X x) := by
  induction j
  case zero => rfl
  case succ j ih => exact ih (loopFibre X x) (loopPoint X x)

/-- The based plane in the edge plane of the based solid. -/
def basedPlaneToEdgePlane (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) : basedPlane (j + 1) X x ⟶ edgePlane (basedSolid j X x) :=
  eqToHom (basedPlane_succ j X x) ≫ (loopSub (basedSolid j X x) (basedSolidPoint j X x)).ι

/-- **The based solid is a solid.** -/
theorem isSolid_basedSolid (j : ℕ) {X : Local.Diagram (j + 3)} (x : NUpleSimplicialSpace.Obj X)
    (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : ∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS X i) :
    IsSolid (basedSolid j X x) := by
  induction j
  case zero => exact isSolid_solid (j := 0) hf hS hC
  case succ j ih =>
    exact ih (loopPoint X x) (isInjectivelyFibrant_loopFibre X x hf)
      (isNFoldSegal_loopFibre x hf hS) fun i hi ↦
        satisfiesCSS_loopFibre x hf (hC i.succ (by rw [Fin.val_succ]; omega))

/-- Every edge of the edge plane of the based solid is adjointable when every edge of the plane
of the target is. -/
theorem isAdjointable_edgePlane_basedSolid (j : ℕ) {X : Local.Diagram (j + 3)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : ∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS X i)
    (hA : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 (plane (j + 1) X)) f)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane (basedSolid j X x))) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (edgePlane (basedSolid j X x))) f := by
  induction j
  case zero => exact hA f
  case succ j ih =>
    exact ih (loopPoint X x) (isInjectivelyFibrant_loopFibre X x hf)
      (isNFoldSegal_loopFibre x hf hS)
      (fun i hi ↦ satisfiesCSS_loopFibre x hf (hC i.succ (by rw [Fin.val_succ]; omega)))
      (isAdjointable_plane_loopFibre x hf hS (hC _ (by simp)) hA) f

/-- **The 2-morphisms of the based solid have adjoints** when the cells of the target one below
the last dimension do. -/
theorem admitsAdjoints_basedSolid (j : ℕ) {X : Local.Diagram (j + 3)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : ∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS X i)
    (hA : AdmitsAdjoints (j + 2) X) : AdmitsAdjoints 2 (basedSolid j X x) :=
  admitsAdjoints_two_of_edgePlane <| admitsAdjoints_one_of_isAdjointable
    (fun _ ↦ (isSolid_basedSolid j x hf hS hC).fibrant.kanComplex_obj _)
    fun f ↦ isAdjointable_edgePlane_basedSolid j x hf hS hC
      (fun g ↦ isAdjointable_plane hA
        (satisfiesCSS_plane_one (j + 1) (hC (Fin.last (j + 2)) (by simp))) g) f

end TangleGeneral.Values

end
