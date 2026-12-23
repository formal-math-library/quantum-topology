import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Variation
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Levels in the middle of the slabs of a graph model

For each edge of a graph model there is a smooth function on the manifold which is the first
coordinate of the slab on its middle part. So in any interval of the middle part some level is
crossed by a link only transversally and at most as often as the variation of this function
divided by the length of the interval.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The first coordinate of space, cut off outside the cube of half side two. -/
def cutFirstCoord (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 * (evenCutoff 1 2 (p 0) * evenCutoff 1 2 (p 1) * evenCutoff 1 2 (p 2))

/-- The cut off coordinate is smooth. -/
lemma contDiff_cutFirstCoord : ContDiff ℝ ∞ cutFirstCoord := by
  have h : ∀ k, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => evenCutoff 1 2 (p k) := fun k =>
    (contDiff_evenCutoff 1 2).comp (contDiff_piLp_apply (p := 2) (i := k))
  exact (contDiff_piLp_apply (p := 2) (i := 0)).mul (((h 0).mul (h 1)).mul (h 2))

/-- The cut off coordinate vanishes outside the ball of radius four. -/
lemma cutFirstCoord_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ Metric.closedBall 0 4) : cutFirstCoord p = 0 := by
  by_contra hne
  have h : ∀ k, |p k| < 2 := fun k => by
    by_contra hk
    have := evenCutoff_of_le_abs zero_le_one one_lt_two (not_lt.1 hk)
    fin_cases k <;> simp_all [cutFirstCoord]
  refine hp (mem_closedBall_zero_iff.2 ?_)
  have hsq : ‖p‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), h 0, h 1, h 2]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- On the middle part of the slab the cut off coordinate is the coordinate. -/
lemma cutFirstCoord_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab)
    (h0 : |p 0| ≤ 1) : cutFirstCoord p = p 0 := by
  simp [cutFirstCoord, evenCutoff_of_abs_le zero_le_one one_lt_two, h0, hp.2.1, hp.2.2]

namespace GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The function of an edge which is the first coordinate on the middle part of its slab. -/
def slabLevel (e : Γ.Edge) : M → ℝ := extend (Γ.tube e) cutFirstCoord 0

/-- On the middle part of a slab its function is the first coordinate. -/
lemma slabLevel_tube (e : Γ.Edge) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab)
    (h0 : |p 0| ≤ 1) : Γ.slabLevel e (Γ.tube e p) = p 0 := by
  rw [slabLevel, (Γ.isPositiveEmbedding_tube e).1.injective.extend_apply,
    cutFirstCoord_of_mem hp h0]

/-- The functions of the edges are smooth. -/
theorem contMDiff_slabLevel [T2Space M] (e : Γ.Edge) : ContMDiff I 𝓘(ℝ) ∞ (Γ.slabLevel e) := by
  have hem := Γ.isPositiveEmbedding_tube e
  intro x
  by_cases h : x ∈ range (Γ.tube e)
  · obtain ⟨q, rfl⟩ := h
    refine (contDiff_cutFirstCoord.contMDiff.contMDiffAt.comp _
      (contMDiffAt_invFun hem.2.1 hem.1 (hem.bijective_mfderiv q))).congr_of_eventuallyEq ?_
    filter_upwards [hem.1.isOpen_range.mem_nhds ⟨q, rfl⟩] with y hy
    obtain ⟨r, rfl⟩ := hy
    rw [slabLevel, hem.1.injective.extend_apply, comp_apply, leftInverse_invFun hem.1.injective r]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4).image
      hem.1.continuous).isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')]
      with y hy
    by_cases hr : y ∈ range (Γ.tube e)
    · obtain ⟨r, rfl⟩ := hr
      rw [slabLevel, hem.1.injective.extend_apply,
        cutFirstCoord_of_notMem fun hr => hy ⟨r, hr, rfl⟩]
    · rw [slabLevel, extend_apply' _ _ _ hr, Pi.zero_apply]

/-- The slice of a closed slab at a level of its first coordinate. -/
def levelSlice (e : Γ.Edge) (t : ℝ) : Set M := Γ.tube e '' {p ∈ closedSlab | p 0 = t}

/-- On a middle slice the function of its edge takes the value of the level. -/
lemma slabLevel_of_mem_levelSlice {e : Γ.Edge} {t : ℝ} (ht : |t| ≤ 1) {x : M}
    (hx : x ∈ Γ.levelSlice e t) : Γ.slabLevel e x = t := by
  obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := hx
  exact Γ.slabLevel_tube e hp ht

/-- Every interval of the middle part of a slab has a level whose slice a link meets only
transversally and at most as often as the variation of the slab function divided by the length of
the interval. -/
theorem exists_regular_slice [T2Space M] (L : FramedLink I M) (e : Γ.Edge) {a b : ℝ} (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b,
      (∀ i, {x ∈ Icc (0 : ℝ) 1 | (L.band i x).proj ∈ Γ.levelSlice e t}.Finite) ∧
      (∀ i, ∀ x ∈ Icc (0 : ℝ) 1, (L.band i x).proj ∈ Γ.levelSlice e t →
        deriv (fun s => Γ.slabLevel e (L.band i s).proj) x ≠ 0) ∧
      (∑ i, {x ∈ Icc (0 : ℝ) 1 | (L.band i x).proj ∈ Γ.levelSlice e t}.ncard : ℝ) * (b - a) ≤
        L.variation (Γ.slabLevel e) := by
  obtain ⟨t, ht, hfin, hreg, hle⟩ := exists_regular_level_ncard_le
    (f := fun i s => Γ.slabLevel e (L.band i s).proj) (fun i =>
      (contMDiff_iff_contDiff.1 ((Γ.contMDiff_slabLevel e).comp (L.contMDiff_curve i))).of_le
        (by simp)) hab
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : ∀ i, {x ∈ Icc (0 : ℝ) 1 | (L.band i x).proj ∈ Γ.levelSlice e t} ⊆
      {x ∈ Icc (0 : ℝ) 1 | Γ.slabLevel e (L.band i x).proj = t} := fun i x hx =>
    ⟨hx.1, Γ.slabLevel_of_mem_levelSlice ht1 hx.2⟩
  refine ⟨t, ht, fun i => (hfin i).subset (hsub i),
    fun i x hx hxt => hreg i x hx (Γ.slabLevel_of_mem_levelSlice ht1 hxt), le_trans ?_ hle⟩
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Nat.cast_le.2 (ncard_le_ncard (hsub i) (hfin i))) (by linarith)

end GraphModel

end Canon.Skein
