import Canon.TangleGeneral.Higher.Proofs.Pairs.Configuration
import Canon.TangleGeneral.Higher.Proofs.Pairs.IdleSubmersive
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedMirrored

/-!
# The members of a configuration over its idle edges

Where the graph of the profile over the span of the axis misses that of the last direction, a flat
aligned birth member stays placed when the intervals of the axis are widened to their span.  So it
is submersive onto the axis and the last direction at every point, without turns, though it need
not be empty: this holds on the bottom and top edges of the configuration of a pair, and of the
mirrored one.

## Main results

* `TangleGeneral.Higher.IsPairPlaced.wholeSpan`: the widened intervals are placed.
* `TangleGeneral.Higher.IsPairPlaced.isSubmersiveOnAt_axis`: **no turns from the axis on.**
* `TangleGeneral.Higher.notMem_span_pairIntervals`, `notMem_span_mirrorGrid`: the idle edges.
-/

open CategoryTheory Opposite Set HigherBord
open CobordismGeneral.Generation (cubePairIndex lastFace)
open CobordismGeneral.Values (revMap)
open TangleGeneral.Generation (faceIntervals pairIntervals mirrorGrid axisIndex spannedFace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

section Widen

variable {j : ℕ} {kk : Fin (j + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **Where the profile leaves the last span, the intervals of the axis may be widened.** -/
theorem IsPairPlaced.wholeSpan (h : IsPairPlaced I μ)
    (hmiss : ∀ (s : ExtSimplex l) X,
      X ∈ Ioo ((I (Fin.last j).castSucc).a 0 s) ((I (Fin.last j).castSucc).b (Fin.last _) s) →
        μ (X, s.1) ∉ Ioo ((I (Fin.last (j + 1))).a 0 s)
          ((I (Fin.last (j + 1))).b (Fin.last _) s)) :
    IsPairPlaced (widenAt (Fin.last j).castSucc I fun _ ↦ 1) μ := by
  have hne : Fin.last (j + 1) ≠ (Fin.last j).castSucc := (Fin.castSucc_lt_last _).ne'
  have hlt : ∀ i : Fin (j + 2), (i : ℕ) < j → i ≠ (Fin.last j).castSucc :=
    fun i hi e ↦ by simp [e] at hi
  refine ⟨fun i hi x s ↦ ?_, fun i hi x s ↦ ?_, fun x y s ↦ ?_, h.bound,
    fun s X hX hh ↦ ?_, fun s X hX hh ↦ ?_⟩
  · rw [widenAt, Function.update_of_ne (hlt i hi)]
    exact h.outside i hi x s
  · rw [widenAt, Function.update_of_ne (hlt i hi)]
    exact h.within i hi x s
  · rw [widenAt, Function.update_self, Function.update_of_ne hne, widenInterval_one]
    exact ⟨⟨(h.within_last 0 y s).1.1, (h.within_last _ y s).1.2⟩, (h.within_last 0 y s).2⟩
  all_goals
    rw [widenAt, Function.update_of_ne hne] at hh
    rw [widenAt, Function.update_self, widenInterval_one] at hX
    exact absurd hh (hmiss s X hX)

end Widen

variable {kk : Fin (k + n + 2) → ℕ} {I : ∀ i, IntSimplex (kk i) l} {M : Member k (n + 1) l}
  {p : Fin (n + 2)} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **A member over an idle edge has no turns from the axis on.** -/
theorem IsPairPlaced.isSubmersiveOnAt_axis (h : IsPairPlaced I μ)
    (hmiss : ∀ (s : ExtSimplex l) X,
      X ∈ Ioo ((I (Fin.last (k + n)).castSucc).a 0 s)
          ((I (Fin.last (k + n)).castSucc).b (Fin.last _) s) →
        μ (X, s.1) ∉ Ioo ((I (Fin.last (k + n + 1))).a 0 s)
          ((I (Fin.last (k + n + 1))).b (Fin.last _) s))
    (hp : M.IsAligned p) (hf : M.IsFlat p) (hμ : ContDiff ℝ ∞ μ)
    (hheight : M.height = birthHeight p μ)
    {x : Total 0 (k + (n + 2)) l} (hx : x ∈ M.sheet.carrier I) :
    IsSubmersiveOnAt (n + 2 + l) (Total.toAmbient '' M.sheet.carrier I)
      (cutProj 0 (k + (n + 2)) l (Fin.last (k + n)).castSucc)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  have hP := ((h.wholeSpan hmiss).isBirthPlaced hp hf hheight).isPlaced_sheet hμ hp hheight
  have hbox : boxFamily (widenAt (Fin.last (k + n)).castSucc I fun _ ↦ 1) = boxFamily I :=
    boxFamily_widenAt ..
  have hM : M.sheet.carrier (widenAt (Fin.last (k + n)).castSucc I fun _ ↦ 1) =
      M.sheet.carrier I := by
    rw [Sheet.carrier, Sheet.carrier, hbox]
  have hmem : x ∈ M.sheet.carrier (widenAt (Fin.last (k + n)).castSucc I fun _ ↦ 1) := hM ▸ hx
  have hb := hx.1 (Fin.last (k + n)).castSucc
  have := (M.sheet.bordism hP).cut_submersive (Fin.last (k + n)).castSucc 0 x hmem ?_ ?_
  · rwa [show (M.sheet.bordism hP).M = M.sheet.carrier I from hM] at this
  · show (widenAt _ I (fun _ ↦ 1) (Fin.last (k + n)).castSucc).a 0 _ ≤ _
    rw [widenAt, Function.update_self, widenInterval_one]
    exact hb.1.le
  · show _ ≤ (widenAt _ I (fun _ ↦ 1) (Fin.last (k + n)).castSucc).b 0 _
    rw [widenAt, Function.update_self, widenInterval_one]
    exact hb.2.le

variable {j : ℕ} {K : Fin (j + 2) → SimplexCategory}

/-- The bottom edge after the first cut and the top edge before the last of the configuration of a
pair. -/
theorem notMem_span_pairIntervals (g : K ⟶ cubePairIndex j)
    (hg : ((∀ x ∈ (lastFace j (spannedFace g)).1 0, x ≠ (0 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace g)).1 1, y = (0 : Fin 3)) ∨
      ((∀ x ∈ (lastFace j (spannedFace g)).1 0, x ≠ (3 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace g)).1 1, y = (2 : Fin 3))) (s : ExtSimplex l) (X : ℝ)
    (hX : X ∈ Ioo ((pairIntervals g l (Fin.last j).castSucc).a 0 s)
      ((pairIntervals g l (Fin.last j).castSucc).b (Fin.last _) s)) :
    pairAxisProfile true (fun _ ↦ 0) (X, s.1) ∉
      Ioo ((pairIntervals g l (Fin.last (j + 1))).a 0 s)
        ((pairIntervals g l (Fin.last (j + 1))).b (Fin.last _) s) := by
  simpa [pairAxisProfile, Generation.chirality] using Values.notMem_span_edge g hg s X hX

/-- The bottom edge before the last cut and the top edge after the first of the mirrored
configuration. -/
theorem notMem_span_mirrorGrid (g : K ⟶ cubePairIndex j)
    (hg : ((∀ x ∈ (lastFace j (spannedFace g)).1 0, x ≠ (3 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace g)).1 1, y = (0 : Fin 3)) ∨
      ((∀ x ∈ (lastFace j (spannedFace g)).1 0, x ≠ (0 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace g)).1 1, y = (2 : Fin 3))) (s : ExtSimplex l) (X : ℝ)
    (hX : X ∈ Ioo ((faceIntervals (mirrorGrid j) g l (Fin.last j).castSucc).a 0 s)
      ((faceIntervals (mirrorGrid j) g l (Fin.last j).castSucc).b (Fin.last _) s)) :
    pairAxisProfile false (fun _ ↦ 0) (X, s.1) ∉
      Ioo ((faceIntervals (mirrorGrid j) g l (Fin.last (j + 1))).a 0 s)
        ((faceIntervals (mirrorGrid j) g l (Fin.last (j + 1))).b (Fin.last _) s) := by
  have e := fun i x ↦ Generation.mirrorGrid_faceIntervals g i x s
  have hne : Fin.last (j + 1) ≠ axisIndex j := (Fin.castSucc_lt_last _).ne'
  rw [(e _ _).1, (e _ _).2, if_pos rfl, if_pos rfl, Fin.rev_zero, Fin.rev_last] at hX
  rw [(e _ _).1, (e _ _).2, if_neg hne, if_neg hne]
  have hg' : ((∀ x ∈ (lastFace j (spannedFace (revMap (axisIndex j) g))).1 0, x ≠ (0 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace (revMap (axisIndex j) g))).1 1, y = (0 : Fin 3)) ∨
      ((∀ x ∈ (lastFace j (spannedFace (revMap (axisIndex j) g))).1 0, x ≠ (3 : Fin 4)) ∧
        ∀ y ∈ (lastFace j (spannedFace (revMap (axisIndex j) g))).1 1, y = (2 : Fin 3)) := by
    rw [Values.lastFace_spannedFace_revMap]
    have h₀ : ∀ x ∈ (Values.reflectFace 0 (lastFace j (spannedFace g))).1 0,
        x.rev ∈ (lastFace j (spannedFace g)).1 0 := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (show x ∈ Finset.image Fin.rev
        ((lastFace j (spannedFace g)).1 0) from hx)
      rwa [Fin.rev_rev]
    rcases hg with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨fun x hx' e' ↦ hx _ (h₀ x hx') (by rw [e']; rfl), hy⟩
    · exact Or.inr ⟨fun x hx' e' ↦ hx _ (h₀ x hx') (by rw [e']; rfl), hy⟩
  simpa [pairAxisProfile, Generation.chirality] using
    Values.notMem_span_edge (revMap (axisIndex j) g) hg' s (-X)
      ⟨by linarith [hX.2], by linarith [hX.1]⟩

end TangleGeneral.Higher

end
