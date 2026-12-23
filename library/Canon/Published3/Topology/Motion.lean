import Canon.Manifold.CompactIsotopy

/-!
# Motions of a manifold

A motion of a manifold `M`, for instance of the plane, moves the whole of `M` during the unit
interval of time, only a compact part of `M` being moved. Two motions can be carried out one after
the other, and a motion can be undone by running it backwards.

## Main definitions

* `Published3.Motion I M`: the motions of `M`.
* `Published3.Motion.rest`, `Published3.Motion.trans`, `Published3.Motion.reverse`: the motion in
  which no point moves, the composite of two motions and the reverse of a motion.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A *motion* of the manifold `M`: a smooth family of diffeomorphisms `φ.stage t` of `M`, all of
them the identity outside one compact set, which starts at the identity at the time `0` and ends at
the time `1`.

See more: garoufalidis-kricker-rational-noncommutative-invariant p.38
See more: standard notion (D. L. Goldsmith, The theory of motion groups, where a motion starts at the identity)
Convention: the family is extended to all times, by the identity before the time `0` and by the last diffeomorphism after the time `1`, so that motions can be put one after the other smoothly; no submanifold that has to come back is singled out. -/
@[ext]
structure Motion (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The diffeomorphism at the time `t`. -/
  stage : ℝ → M ≃ₘ⟮I, I⟯ M
  /-- The diffeomorphisms form a smooth family with compact support that starts at the identity. -/
  isCompactlySupportedIsotopy : Manifold.IsCompactlySupportedIsotopy I stage
  /-- Nothing has moved before the time `0`. -/
  stage_of_le_zero : ∀ t ≤ 0, stage t = Diffeomorph.refl I M ∞
  /-- Nothing moves after the time `1`. -/
  stage_of_one_le : ∀ t, 1 ≤ t → stage t = stage 1

namespace Motion

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant motion: no point ever moves.

See more: standard textbooks -/
def rest (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    Motion I M where
  stage _ := Diffeomorph.refl I M ∞
  isCompactlySupportedIsotopy :=
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩
  stage_of_le_zero _ _ := rfl
  stage_of_one_le _ _ := rfl

/-- The motion `φ` followed by the motion `ψ`, each at double speed: until the time `1 / 2` the
points move by `φ`, and afterwards by `ψ`.

See more: standard textbooks -/
def trans (φ ψ : Motion I M) : Motion I M where
  stage t := (φ.stage (2 * t)).trans (ψ.stage (2 * t - 1))
  isCompactlySupportedIsotopy := by
    obtain ⟨hφ, hφ0, K, hK, hφK⟩ := φ.isCompactlySupportedIsotopy
    obtain ⟨hψ, hψ0, L, hL, hψL⟩ := ψ.isCompactlySupportedIsotopy
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 2 * p.1 :=
      (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 2 * p.1 - 1 :=
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp contMDiff_fst
    refine ⟨hψ.comp (h3.prodMk (hφ.comp (h2.prodMk contMDiff_snd))), ?_, K ∪ L, hK.union hL,
      fun t x hx => ?_⟩
    · beta_reduce
      rw [φ.stage_of_le_zero (2 * 0) (by norm_num), ψ.stage_of_le_zero (2 * 0 - 1) (by norm_num)]
      rfl
    · rw [Set.mem_union, not_or] at hx
      rw [Diffeomorph.coe_trans, Function.comp_apply, hφK _ x hx.1, hψL _ x hx.2]
  stage_of_le_zero t ht := by
    rw [φ.stage_of_le_zero _ (by linarith), ψ.stage_of_le_zero _ (by linarith)]
    rfl
  stage_of_one_le t ht := by
    rw [φ.stage_of_one_le (2 * t) (by linarith), ψ.stage_of_one_le (2 * t - 1) (by linarith),
      φ.stage_of_one_le (2 * 1) (by norm_num), ψ.stage_of_one_le (2 * 1 - 1) (by norm_num)]

/-- The motion `φ` run backwards: it starts at the identity and takes every point, from where `φ`
has brought it, back to where it was.

See more: standard textbooks -/
def reverse (φ : Motion I M) : Motion I M where
  stage t := (φ.stage 1).symm.trans (φ.stage (1 - t))
  isCompactlySupportedIsotopy := by
    obtain ⟨hφ, -, K, hK, hφK⟩ := φ.isCompactlySupportedIsotopy
    have h : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 1 - p.1 :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    refine ⟨hφ.comp (h.prodMk ((φ.stage 1).symm.contMDiff.comp contMDiff_snd)), ?_, K, hK,
      fun t x hx => ?_⟩
    · beta_reduce
      rw [sub_zero]
      exact (φ.stage 1).symm_trans_self
    · have h1 : (φ.stage 1).symm x = x :=
        (φ.stage 1).toEquiv.symm_apply_eq.2 (hφK 1 x hx).symm
      rw [Diffeomorph.coe_trans, Function.comp_apply, h1, hφK _ x hx]
  stage_of_le_zero t ht := by
    rw [φ.stage_of_one_le (1 - t) (by linarith)]
    exact (φ.stage 1).symm_trans_self
  stage_of_one_le t ht := by
    rw [φ.stage_of_le_zero (1 - t) (by linarith), φ.stage_of_le_zero (1 - 1) (by norm_num)]

end Motion

end Published3
