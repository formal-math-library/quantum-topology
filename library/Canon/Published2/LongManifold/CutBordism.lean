import Canon.Lemmas.Links2.LongManifold.CutBordism

/-!
# Cutting long manifolds into bordisms

A long manifold with cuts that is a product near each of them is cut into a chain of morphisms of
the cobordism category. This is the functor by which Galatius, Madsen, Tillmann and Weiss compare
long manifolds with the cobordism category.

## Main definitions

* `Published2.LongManifold.LongCuts.cutObject`: the object of the cobordism category at a cut.
* `Published2.LongManifold.LongCuts.cutBordism`: the bordism between two cuts.
-/

open Bundle CobordismProgram HigherBord

namespace Published2.LongManifold.LongCuts

variable {X : Type} {F : Type} {E : X → Type} {d p l : ℕ} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- The **object of the cobordism category at a cut** of a straight family of long manifolds: the
time of the cut with the closed manifolds in which the members meet it. The product of the line
with these consists of the triples whose translation to the time of the cut lies in the graph.

See more: gmtw-homotopy-type-cobordism p.16
See more: gmtw-homotopy-type-cobordism p.11 -/
def cutObject (W : LongCuts F E d p l) (hW : W.IsStraight) (i : Fin (p + 1)) : CobObj F E d l where
  time := W.cut i
  isSmooth_time := W.isSmooth_cut i
  cylinder := {z | graphTranslate (W.cut i (graphParam z) - graphTime z) z ∈ W.graph}
  translate_mem c z hz := (congrArg (· ∈ W.graph) (graphTranslate_graphTranslate _ c z)).mpr hz
  isFamily := (hW i).isStructuredFamily (W.isSmooth_cut i) W.isFamily

/-- The **bordism between two cuts** of a straight family of long manifolds, the first strictly
before the second: the part of the members between the times of the cuts.

See more: gmtw-homotopy-type-cobordism p.16
See more: gmtw-homotopy-type-cobordism p.10 -/
def cutBordism (W : LongCuts F E d p l) (hW : W.IsStraight) {i j : Fin (p + 1)}
    (h : ∀ s, W.cut i s < W.cut j s) : Bordism (W.cutObject hW i) (W.cutObject hW j) where
  graph := {z ∈ W.graph | W.cut i (graphParam z) ≤ graphTime z ∧
    graphTime z ≤ W.cut j (graphParam z)}
  time_lt := h
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := by
    obtain ⟨ε, hε, hpos, hiff⟩ := (hW i).exists_mem_iff
    refine ⟨fun s => min (ε s) (W.cut j s - W.cut i s),
      hε.min ((W.continuous_cut j).sub (W.continuous_cut i)),
      fun s => lt_min (hpos s) (sub_pos.2 (h s)), fun z h₁ h₂ => ?_⟩
    have h₃ := lt_min_iff.1 (sub_lt_iff_lt_add'.2 h₂)
    exact (and_iff_left ⟨h₁, ((sub_lt_sub_iff_right _).1 h₃.2).le⟩).trans
      (hiff z ((abs_of_nonneg (sub_nonneg.2 h₁)).trans_lt h₃.1))
  collar_right := by
    obtain ⟨ε, hε, hpos, hiff⟩ := (hW j).exists_mem_iff
    refine ⟨fun s => min (ε s) (W.cut j s - W.cut i s),
      hε.min ((W.continuous_cut j).sub (W.continuous_cut i)),
      fun s => lt_min (hpos s) (sub_pos.2 (h s)), fun z h₁ h₂ => ?_⟩
    have h₃ := lt_min_iff.1 (sub_lt_comm.1 h₂)
    exact (and_iff_left ⟨((sub_lt_sub_iff_left _).1 h₃.2).le, h₁⟩).trans
      (hiff z ((abs_sub_comm _ _).trans_lt ((abs_of_nonneg (sub_nonneg.2 h₁)).trans_lt h₃.1)))
  isFamily := by
    have hG := W.isFamily.restrict (isOpen_timeSlab (W.continuous_cut i) (W.continuous_cut j))
      (Set.subset_univ _)
    refine (congrArg (IsStructuredFamily F E d _) (Set.ext fun z => ?_)).mp hG
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

end Published2.LongManifold.LongCuts
