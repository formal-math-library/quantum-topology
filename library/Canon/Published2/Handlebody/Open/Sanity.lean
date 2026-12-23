/-
Tests for the open standard handlebodies.
-/
import Canon.Lemmas.Links2.Handlebody.OpenHomotopy
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.HandlebodyInterior
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Published2.Handlebody.Open
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Tests for `Published2.Handlebody.openHandlebody`

The points of the open handlebody in closed form, its closure and its boundary surface, genus zero
as a three-space and genus one as an open solid torus, its fundamental group and the genus as an
invariant of its homeomorphism type, and the comparison with the smooth model of a handlebody.
-/

namespace Published2.Handlebody.OpenTests

open Set Metric Manifold3

/-- The open handlebody consists of the points over the open disc of radius `g + 1`, off the closed
discs of radius `1 / 4` about `0, …, g - 1`, at a height strictly between zero and one. -/
theorem mem_openHandlebody_iff (g : ℕ) (z : ℂ) (t : ℝ) :
    (z, t) ∈ openHandlebody g ↔
      (‖z‖ < g + 1 ∧ ∀ k : ℕ, k < g → 1 / 4 < ‖z - k‖) ∧ 0 < t ∧ t < 1 := by
  show (z, t) ∈ interior (handlebody g) ↔ _
  rw [interior_handlebody, interior_discWithHoles]
  exact Iff.rfl

/-- A point over the middle of the material of the annulus lies in the open handlebody of genus
one. -/
theorem one_mem_openHandlebody_one : ((1 : ℂ), (1 / 2 : ℝ)) ∈ openHandlebody 1 := by
  rw [mem_openHandlebody_iff]
  norm_num

/-- The centre of a hole does not lie in the open handlebody. -/
theorem centre_notMem_openHandlebody {g k : ℕ} (hk : k < g) (t : ℝ) :
    ((k : ℂ), t) ∉ openHandlebody g := by
  rw [mem_openHandlebody_iff]
  rintro ⟨⟨-, h⟩, -⟩
  have := h k hk
  norm_num at this

/-- No point at height zero lies in the open handlebody. -/
theorem bottom_notMem_openHandlebody (g : ℕ) (z : ℂ) : (z, (0 : ℝ)) ∉ openHandlebody g := by
  rw [mem_openHandlebody_iff]
  exact fun h => lt_irrefl _ h.2.1

/-- The closure of the open handlebody is the standard handlebody. -/
theorem closure_openHandlebody (g : ℕ) :
    closure (openHandlebody g : Set (ℂ × ℝ)) = handlebody g :=
  closure_interior_handlebody g

/-- The frontier of the open handlebody is the boundary surface of the standard handlebody. -/
theorem frontier_openHandlebody (g : ℕ) :
    frontier (openHandlebody g : Set (ℂ × ℝ)) = frontier (handlebody g) := by
  rw [(openHandlebody g).isOpen.frontier_eq, closure_openHandlebody,
    (isClosed_handlebody g).frontier_eq]
  rfl

/-- The open handlebody of genus `g` is bounded by a closed surface of genus `g`. -/
theorem isOfType_frontier_openHandlebody (g : ℕ) :
    Surface.IsOfType (frontier (openHandlebody g : Set (ℂ × ℝ))) g 0 0 := by
  rw [frontier_openHandlebody]
  exact isOfType_frontier_handlebody g

/-- The open handlebody is not compact. -/
theorem not_isCompact_openHandlebody (g : ℕ) : ¬ IsCompact (openHandlebody g : Set (ℂ × ℝ)) := by
  intro h
  have h1 := h.isClosed.closure_eq
  rw [closure_openHandlebody] at h1
  refine (frontier_handlebody_nonempty g).ne_empty ?_
  rw [← frontier_openHandlebody, ← h1, (isClosed_handlebody g).frontier_eq]
  have : interior (handlebody g) = handlebody g := h1.symm
  rw [this, sdiff_self]

/-- A point of the standard handlebody lies in the open handlebody unless it lies on the boundary
surface. -/
theorem mem_openHandlebody_iff_notMem_frontier {g : ℕ} (x : handlebody g) :
    (x : ℂ × ℝ) ∈ (openHandlebody g : Set (ℂ × ℝ)) ↔ (x : ℂ × ℝ) ∉ frontier (handlebody g) := by
  rw [(isClosed_handlebody g).frontier_eq, mem_sdiff, not_and_not_right]
  exact ⟨fun h _ => h, fun h => h x.2⟩

/-- The open handlebody of genus zero is homeomorphic to three-space. -/
theorem openHandlebody_zero_homeomorph :
    Nonempty (openHandlebody 0 ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_zero
  obtain ⟨e', -⟩ := exists_homeomorph_subset (D := (openHandlebody 0 : Set (ℂ × ℝ)))
    (D' := ball (0 : EuclideanSpace ℝ (Fin 3)) 1) interior_subset ball_subset_closedBall e
    fun x => by
      rw [mem_openHandlebody_iff_notMem_frontier, he, mem_ball_zero_iff,
        (mem_closedBall_zero_iff.1 (e x).2).lt_iff_ne]
  exact ⟨e'.trans Homeomorph.unitBall.symm⟩

/-- The open handlebody of genus one is an open solid torus. -/
theorem openHandlebody_one_homeomorph :
    Nonempty (openHandlebody 1 ≃ₜ ball (0 : ℂ) 1 × Circle) := by
  obtain ⟨e, he⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e', -⟩ := exists_homeomorph_subset (D := (openHandlebody 1 : Set (ℂ × ℝ)))
    (T := closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle)) (D' := ball (0 : ℂ) 1 ×ˢ univ)
    interior_subset (prod_mono_left ball_subset_closedBall)
    (e.trans (((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Circle).symm).trans
      (Homeomorph.Set.prod _ _).symm)) fun x => by
        rw [mem_openHandlebody_iff_notMem_frontier, he]
        refine (mem_closedBall_zero_iff.1 (e x).1.2).lt_iff_ne.symm.trans ?_
        rw [← mem_ball_zero_iff]
        exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  exact ⟨e'.trans ((Homeomorph.Set.prod _ _).trans
    ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Circle)))⟩

/-- The fundamental group of the open handlebody of genus `g` is free on `g` generators, at every
base point. -/
theorem fundamentalGroup_openHandlebody (g : ℕ) (x : openHandlebody g) :
    Nonempty (FundamentalGroup (openHandlebody g) x ≃* FreeGroup (Fin g)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv g
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  have : PathConnectedSpace (handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv e x).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)).trans ψ⟩

/-- The genus is an invariant of the homeomorphism type of the open handlebody. -/
theorem openHandlebody_homeomorph_iff (g g' : ℕ) :
    Nonempty (openHandlebody g ≃ₜ openHandlebody g') ↔ g = g' := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Homeomorph.refl _⟩⟩
  obtain ⟨p, hp⟩ := interior_handlebody_nonempty g
  obtain ⟨a⟩ := fundamentalGroup_openHandlebody g ⟨p, hp⟩
  obtain ⟨b⟩ := fundamentalGroup_openHandlebody g' (e ⟨p, hp⟩)
  simpa using Fintype.card_congr (Equiv.ofFreeGroupEquiv ((a.symm.trans
    (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv ⟨p, hp⟩)).trans b))

/-- The open handlebody is homeomorphic to the interior of the smooth model of a handlebody. -/
theorem interior_smoothHandlebody_homeomorph (g : ℕ) :
    Nonempty (interior (smoothHandlebody g) ≃ₜ openHandlebody g) := by
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  obtain ⟨e', -⟩ := exists_homeomorph_subset (D := interior (smoothHandlebody g))
    (D' := (openHandlebody g : Set (ℂ × ℝ))) interior_subset interior_subset e fun x => by
      rw [mem_openHandlebody_iff_notMem_frontier, ← he, (isClosed_smoothHandlebody g).frontier_eq,
        mem_sdiff, not_and_not_right]
      exact ⟨fun h _ => h, fun h => h x.2⟩
  exact ⟨e'⟩

end Published2.Handlebody.OpenTests
