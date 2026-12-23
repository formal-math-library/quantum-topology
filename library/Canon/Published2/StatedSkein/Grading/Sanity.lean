/-
Tests for the grading of a stated skein algebra by state sums.
-/
import Canon.Lemmas.Links2.StatedSkein.Grading
import Canon.Lemmas.Skein.BigonBadArcs
import Canon.Published2.StatedSkein.Grading
import Canon.Skein.LeadingTerm

/-!
# Tests for the grading by state sums

For a union `C` of boundary edges the submodules of given state sum over `C` are the parts of a
grading of the stated skein algebra, and the projections of this grading are computed on stated
tangles.  Over one edge they are the submodules with which leading terms are defined.

The example is the arc across the bigon `[0, 1] × ℝ`.  If both its ends have the state `s`, it lies
over the left edge in the part of degree `s` and in no other part, while its two ends together give
the degree `2 s`.
-/

namespace Published2.StatedSkein.GradingSanity

open scoped Manifold ContDiff
open Set Skein Published2.StatedSkein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- Over one boundary edge the parts are those of the grading along this edge that defines leading
terms. -/
theorem stateSumSubmodule_edge (b : ConnectedComponents (I.boundary S)) (m : ℤ) :
    stateSumSubmodule o R r (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) m =
      Skein.StatedSkein.edgeGradedPiece o R r b m := by
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩

/-- Over no point every stated tangle has the state sum `0`. -/
theorem stateSumSubmodule_empty : stateSumSubmodule o R r ∅ 0 = ⊤ := by
  refine eq_top_iff.2 ((iSup_stateSumSubmodule o R r ∅).ge.trans (iSup_le fun m => ?_))
  refine Submodule.span_mono (Set.image_mono fun T _ => ?_)
  have h (l : ℤˣ) : Nat.card (ConnectedComponents ↥(T.1.2 l ∩ Prod.fst ⁻¹' ∅)) = 0 := by
    have : IsEmpty (ConnectedComponents ↥(T.1.2 l ∩ Prod.fst ⁻¹' ∅)) :=
      ⟨fun c => by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; exact x.2.2⟩
    exact Nat.card_of_isEmpty
  rw [mem_ofPred_eq, Export.endStateSum, h, h, sub_self]

variable [T2Space S] {C : Set S}
  (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)

include hC in
/-- Over a union of boundary edges the stated skein algebra is the direct sum of its parts. -/
theorem isInternal_stateSumSubmodule : DirectSum.IsInternal (stateSumSubmodule o R r C) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_stateSumSubmodule o R r hC, iSup_stateSumSubmodule o R r C⟩

include hC in
/-- Over a union of boundary edges the parts make the stated skein algebra a graded algebra. -/
theorem nonempty_gradedAlgebra : Nonempty (GradedAlgebra (stateSumSubmodule o R r C)) :=
  ⟨gradedAlgebra o R r hC⟩

omit [T2Space S] in
open Classical in
/-- The projection of the graded algebra to the part of degree `k` keeps the stated tangles with the
state sum `k` and kills the others. -/
theorem proj_mk [GradedAlgebra (stateSumSubmodule o R r C)] (k : ℤ) (T : StatedSurfaceTangle I S) :
    GradedAlgebra.proj (stateSumSubmodule o R r C) k (Skein.StatedSkein.mk o R r T) =
      if Export.endStateSum T C = k then Skein.StatedSkein.mk o R r T else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · exact DirectSum.decompose_of_mem_same _ (h ▸ mk_mem_stateSumSubmodule o R r C T)
  · exact DirectSum.decompose_of_mem_ne _ (mk_mem_stateSumSubmodule o R r C T) h

end General

section Bigon

open Skein.Bigon

variable {R : Type*} [CommRing R] (r : Rˣ)

/-- The arc across the bigon with the state `s` at its end on the left edge has the state sum `s`
over this edge. -/
theorem endStateSum_stripTangle (s t : ℤˣ) :
    Export.endStateSum (stripTangle 0 1 (1 / 4) (by norm_num) s t) {z | (z.1 : ℝ) = 0} = s := by
  classical
  refine (StatedTangle.card_sub_card_eq_stateSum _ _).trans ((stateSum_arcTangle _ s t _).trans ?_)
  have h0 : ((stripPath 0).1 : ℝ) = 0 := stripPath_fst_coe (left_mem_Icc.2 zero_le_one)
  have h1 : ((stripPath 1).1 : ℝ) ≠ 0 := by
    rw [stripPath_fst_coe (right_mem_Icc.2 zero_le_one)]
    exact one_ne_zero
  exact (congrArg₂ (· + ·) (if_pos h0) (if_neg h1)).trans (add_zero _)

/-- Over the whole surface the arc has the sum of its two states. -/
theorem endStateSum_univ_stripTangle (s t : ℤˣ) :
    Export.endStateSum (stripTangle 0 1 (1 / 4) (by norm_num) s t) univ = s + t := by
  classical
  refine (StatedTangle.card_sub_card_eq_stateSum _ _).trans ((stateSum_arcTangle _ s t _).trans ?_)
  simp

/-- The arc across the bigon with the state `s` at both ends is not zero. -/
theorem mk_stripTangle_ne_zero [Nontrivial R] (s : ℤˣ) :
    Skein.StatedSkein.mk orientation R r (stripTangle 0 1 (1 / 4) (by norm_num) s s) ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_counit R r
  intro h
  have h1 := hε 1 ![s] ![s]
  rw [← mk_stripTangle_eq_arcs_single, h, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

/-- Over the left edge the arc with the state `s` at both ends has the degree `s` and no other. -/
theorem mk_stripTangle_mem_iff [Nontrivial R] (s : ℤˣ) (m : ℤ) :
    Skein.StatedSkein.mk orientation R r (stripTangle 0 1 (1 / 4) (by norm_num) s s) ∈
      stateSumSubmodule orientation R r {z | (z.1 : ℝ) = 0} m ↔ m = s := by
  have hC : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      x ∈ {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x ⊆
        {z | (z.1 : ℝ) = 0} := by
    intro x hx h
    rw [connectedComponentIn_boundary_strip hx, show (x.1 : ℝ) = 0 from h]
  have hs := mk_mem_stateSumSubmodule orientation R r {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}
    (stripTangle 0 1 (1 / 4) (by norm_num) s s)
  rw [endStateSum_stripTangle] at hs
  refine ⟨fun h => ?_, fun h => h ▸ hs⟩
  by_contra hm
  exact mk_stripTangle_ne_zero r s (Submodule.disjoint_def.1
    ((iSupIndep_stateSumSubmodule orientation R r hC).pairwiseDisjoint hm) _ h hs)

end Bigon

end Published2.StatedSkein.GradingSanity
