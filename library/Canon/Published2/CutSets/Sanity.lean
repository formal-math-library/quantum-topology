import Canon.Published2.CutSets
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tests for the simplicial spaces of cut sets
-/

namespace Published2.CutSets.Tests

open CategoryTheory Simplicial

universe u

variable {X : Type u} {k : ℕ}

section Compatible

/-- A vector is compatible with itself when it is not critical. -/
theorem isCompatible_self (Z : Set (Fin k → ℝ)) (a : Fin k → ℝ) : IsCompatible Z a a ↔ a ∉ Z :=
  ⟨fun h => h a fun _ => Or.inl rfl, fun h c hc => by
    rwa [show c = a from funext fun i => (or_self_iff.1 (hc i))]⟩

/-- On the real line two numbers are compatible when neither is critical. -/
theorem isCompatible_line (Z : Set (Fin 1 → ℝ)) (a b : Fin 1 → ℝ) :
    IsCompatible Z a b ↔ a ∉ Z ∧ b ∉ Z := by
  refine ⟨fun h => ⟨h a fun _ => Or.inl rfl, h b fun _ => Or.inr rfl⟩, fun h c hc => ?_⟩
  rcases hc 0 with e | e
  · rw [show c = a from funext fun i => by rw [Subsingleton.elim i 0, e]]
    exact h.1
  · rw [show c = b from funext fun i => by rw [Subsingleton.elim i 0, e]]
    exact h.2

/-- In the plane the corners `(0, 0)` and `(1, 1)` of a square are not compatible with a set that
contains the corner `(1, 0)`. -/
theorem not_isCompatible_square : ¬ IsCompatible {![1, 0]} ![0, 0] ![1, 1] := fun h =>
  h ![1, 0] (by simp [Fin.forall_fin_two]) rfl

end Compatible

section CutSets

/-- On the real line a cut set is a point with a chain of levels that are not critical. -/
theorem mem_cutSets_line (Z : Set (X × (Fin 1 → ℝ))) {q : ℕ}
    (p : X × (Fin (q + 1) → Fin 1 → ℝ)) :
    p ∈ cutSets Z q ↔ Monotone p.2 ∧ ∀ i, (p.1, p.2 i) ∉ Z :=
  and_congr_right fun _ => ⟨fun h i => ((isCompatible_line _ _ _).1 (h i i)).1,
    fun h i j => (isCompatible_line _ _ _).2 ⟨h i, h j⟩⟩

/-- In the plane, let only the corner `(1, 0)` be critical. Then `(0, 0)` and `(1, 1)` are two cut
sets with one level each. -/
theorem mem_cutSets_corner :
    ((), ![![0, 0]]) ∈ cutSets {p : Unit × (Fin 2 → ℝ) | p.2 = ![1, 0]} 0 ∧
      ((), ![![1, 1]]) ∈ cutSets {p : Unit × (Fin 2 → ℝ) | p.2 = ![1, 0]} 0 := by
  refine ⟨⟨Subsingleton.monotone (α := Fin 1) _, fun i j => ?_⟩,
    ⟨Subsingleton.monotone (α := Fin 1) _, fun i j => ?_⟩⟩ <;>
  · rw [Subsingleton.elim (α := Fin 1) i 0, Subsingleton.elim (α := Fin 1) j 0]
    exact (isCompatible_self _ _).2 (by simp)

/-- The two levels `(0, 0)` and `(1, 1)` together do not form a cut set, since the corner between
them is critical. -/
theorem not_mem_cutSets_square :
    ((), ![![0, 0], ![1, 1]]) ∉ cutSets {p : Unit × (Fin 2 → ℝ) | p.2 = ![1, 0]} 1 := fun h =>
  h.2 0 1 ![1, 0] (by simp [Fin.forall_fin_two]) rfl

/-- In a critical pair the cut sets are an open subset of the points with a chain of levels. -/
theorem exists_isOpen_inter [TopologicalSpace X] {Z : Set (X × (Fin k → ℝ))} (hZ : IsClosed Z)
    (q : ℕ) : ∃ U : Set (X × (Fin (q + 1) → Fin k → ℝ)), IsOpen U ∧
      cutSets Z q = {p | Monotone p.2} ∩ U := by
  let corner (i j : Fin (q + 1)) (s : Fin k → Prop) [DecidablePred s]
    (p : X × (Fin (q + 1) → Fin k → ℝ)) : Fin k → ℝ := fun l => if s l then p.2 i l else p.2 j l
  have hcorner (i j : Fin (q + 1)) (s : Fin k → Prop) [DecidablePred s] :
      Continuous (corner i j s) := continuous_pi fun l => by
    by_cases h : s l
    · simp only [corner, if_pos h]
      fun_prop
    · simp only [corner, if_neg h]
      fun_prop
  classical
  refine ⟨⋂ (i : Fin (q + 1)) (j : Fin (q + 1)) (s : Fin k → Prop),
    {p | (p.1, corner i j s p) ∉ Z}, isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite
      fun j => isOpen_iInter_of_finite fun s =>
        hZ.isOpen_compl.preimage (continuous_fst.prodMk (hcorner i j s)), Set.ext fun p => ?_⟩
  refine and_congr_right fun _ => ?_
  simp only [Set.mem_iInter]
  refine ⟨fun h i j s => h i j _ fun l => ite_eq_or_eq _ _ _, fun h i j c hc => ?_⟩
  have e : corner i j (fun l => c l = p.2 i l) p = c := funext fun l => by
    by_cases e : c l = p.2 i l
    · exact (if_pos e).trans e.symm
    · exact (if_neg e).trans ((hc l).resolve_left e).symm
  exact e ▸ h i j fun l => c l = p.2 i l

end CutSets

section Simplicial

variable [TopologicalSpace X] (Z : Set (X × (Fin k → ℝ))) (q : ℕ)

/-- The faces of a cut set omit a level. -/
theorem δ_cutSpace (i : Fin (q + 2)) (p : cutSets Z (q + 1)) :
    ((cutSpace Z).δ i p : cutSets Z q).1 = (p.1.1, fun j => p.1.2 (i.succAbove j)) :=
  rfl

/-- The point of `X` depends continuously on a discrete cut set. -/
theorem continuous_point :
    Continuous fun p : (discreteCutSpace Z) _⦋q⦌ => (show cutSets Z q from p).1.1 := by
  let _ : TopologicalSpace (Fin k → ℝ) := ⊥
  exact continuous_fst.comp continuous_subtype_val

/-- The levels are locally constant on the space of discrete cut sets. -/
theorem isLocallyConstant_levels :
    IsLocallyConstant fun p : (discreteCutSpace Z) _⦋q⦌ => (show cutSets Z q from p).1.2 := by
  let _ : TopologicalSpace (Fin k → ℝ) := ⊥
  have : DiscreteTopology (Fin k → ℝ) := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2 (continuous_snd.comp continuous_subtype_val)

/-- The identity from the discrete cut sets to the cut sets is continuous. -/
theorem continuous_discreteCutSpace_to_cutSpace :
    Continuous fun p : (discreteCutSpace Z) _⦋q⦌ => (show cutSets Z q from p) :=
  continuous_induced_rng.2
    ((continuous_point Z q).prodMk (isLocallyConstant_levels Z q).continuous)

end Simplicial

section PointInLine

/-- A point of the real line is a manifold of dimension zero. Its critical levels are those that it
meets; with them the line of points is a critical pair. -/
theorem isClosed_pointInLine : IsClosed {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1} :=
  isClosed_eq (by fun_prop) continuous_fst

/-- The point `x` with the level `x + 1` is a cut set. -/
theorem mem_cutSets_pointInLine (x : ℝ) :
    (x, fun _ _ => x + 1) ∈ cutSets {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1} 0 :=
  (mem_cutSets_line _ _).2 ⟨monotone_const, fun _ h => by simp at h⟩

/-- When the point moves along the line with the level above it, the cut set moves continuously. -/
theorem continuous_moving_level
    (h : ∀ x : ℝ, (x, fun _ _ => x + 1) ∈ cutSets {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1} 0) :
    Continuous fun x : ℝ => (show (cutSpace {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1}) _⦋0⦌ from
      ⟨(x, fun _ _ => x + 1), h x⟩) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The same family is not continuous as a family of discrete cut sets. -/
theorem not_continuous_moving_level
    (h : ∀ x : ℝ, (x, fun _ _ => x + 1) ∈ cutSets {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1} 0) :
    ¬ Continuous fun x : ℝ => (show (discreteCutSpace {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1}) _⦋0⦌ from
      ⟨(x, fun _ _ => x + 1), h x⟩) := fun hc => by
  have e := ((isLocallyConstant_levels {p : ℝ × (Fin 1 → ℝ) | p.2 0 = p.1} 0).comp_continuous
    hc).apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
  have e' : (0 : ℝ) + 1 = 1 + 1 := congrFun₂ e 0 0
  norm_num at e'

end PointInLine

end Published2.CutSets.Tests
