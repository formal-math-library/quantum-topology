/-
Tests for the map from closed to open Jacobi diagrams.
-/
import Canon.Jacobi.Symmetrization.Sanity
import Canon.Published3.Jacobi.ClosedToOpen
import Canon.Published3.Jacobi.SymmetrizationEquiv
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts

/-!
# Tests for `Published3.Jacobi.closedToOpen`

The map is the inverse of the symmetrization map, on both sides, and keeps the degree.  It sends a
chord to a strut, two chords side by side to two struts plus one sixth of the wheel with two spokes,
and two crossing chords to two struts minus one third of this wheel; so it is not multiplicative.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi TangleSpace SmallDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization map, from open to closed diagrams. -/
def chi : OpenSpace k →ₗ[k] ClosedSpace k :=
  symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) fun t ht => absurd (Subsingleton.elim t ()) ht

/-- The map takes the average of the diagrams with the legs on the Wilson loop back to the open
diagram. -/
theorem closedToOpen_chi (x : OpenSpace k) : closedToOpen k (chi k x) = x :=
  LinearEquiv.symm_apply_apply _ x

/-- The symmetrization map takes the image of a closed diagram back to it. -/
theorem chi_closedToOpen (y : ClosedSpace k) : chi k (closedToOpen k y) = y :=
  (closedToOpen k).injective (closedToOpen_chi k _)

/-- The map undoes the symmetrization isomorphism onto the diagrams on an interval, followed by the
closure of the interval to the Wilson loop. -/
theorem closedToOpen_closeIntervalAt (x : OpenSpace k) :
    closedToOpen k (closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (symmetrizationEquiv k [()] (fun _ : Unit => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (List.nodup_singleton ()) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_singleton.mpr (Subsingleton.elim t ())) ht)
        (fun _ => nofun) x)) = x :=
  (congrArg (closedToOpen k) (SymmetrizationSanity.closeIntervalAt_symmetrization_singleton
    rfl rfl rfl
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht) x)).trans (closedToOpen_chi k x)

/-- The map keeps the degree. -/
theorem closedToOpen_mem_degreePart {n : ℕ} {y : ClosedSpace k}
    (hy : y ∈ degreePart k (fun _ : Unit => SiteKind.circle) n) :
    closedToOpen k y ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n :=
  mem_degreePart_of_map_mem (chi k)
    (fun n x hx => symmetrizationAt_mem_degreePart_of_mem _ _ n x hx)
    (Function.LeftInverse.injective (closedToOpen_chi k)) ((chi_closedToOpen k y).symm ▸ hy)

/-- A chord goes to a strut. -/
theorem closedToOpen_strut : closedToOpen k (of k _ strut) = of k _ strut := by
  rw [← symmetrizationAt_of_strut]
  exact closedToOpen_chi k _

/-- Two chords side by side go to two struts plus one sixth of the wheel with two spokes. -/
theorem closedToOpen_parallelChords :
    closedToOpen k (of k _ parallelChords) = of k _ parallelChords + (1 / 6 : k) • wheel k 2 := by
  rw [← closedToOpen_chi k (of k _ parallelChords + (1 / 6 : k) • wheel k 2), map_add, map_smul,
    chi, symmetrizationAt_of_parallelChords, symmetrizationAt_wheel_two]
  congr 1
  module

/-- Two crossing chords go to two struts minus one third of the wheel with two spokes. -/
theorem closedToOpen_crossedChords :
    closedToOpen k (of k _ crossedChords) = of k _ parallelChords - (1 / 3 : k) • wheel k 2 := by
  rw [← closedToOpen_chi k (of k _ parallelChords - (1 / 3 : k) • wheel k 2), map_sub, map_smul,
    chi, symmetrizationAt_of_parallelChords, symmetrizationAt_wheel_two]
  congr 1
  module

/-- The map is not multiplicative. -/
theorem closedToOpen_mul_ne :
    closedToOpen k ((of k _ strut : ClosedSpace k) * of k _ strut) ≠
      closedToOpen k (of k _ strut) * closedToOpen k (of k _ strut) := by
  rw [ClosedSpace.of_strut_mul_of_strut, closedToOpen_parallelChords, closedToOpen_strut,
    OpenSpace.of_strut_mul_of_strut, Ne, add_eq_left, smul_eq_zero_iff_right (by norm_num)]
  intro h
  have h1 := symmetrizationAt_wheel_two k
  rw [h, map_zero, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h1
  exact of_parallelChords_sub_of_crossedChords_ne_zero k h1

end Published3.Jacobi

end
