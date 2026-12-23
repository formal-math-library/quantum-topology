import Canon.TangleGeneral.Generation.Proofs.Pair.DataCentre
import Canon.TangleGeneral.Generation.Proofs.Pair.DataMoves

/-!
# Deforming the heights of pair data to the standard cubic

The height of pair data is deformed linearly to the standard cubic of their centre and excess,
over the same times, horizontal parts and turns, with the velocities as marks. The cubic is
outside the outer levels beyond the two crossings, so the blended heights are in the boxes only
at times at which the given ones are; hence the deformation depends on the data up to agreement.

## Main definitions

* `TangleGeneral.Generation.PairData.targetHeight`, `blendedHeight`: the heights.
* `TangleGeneral.Generation.PairData.heighten`: the data of the blended height.
* `TangleGeneral.Generation.heightDeformation`: the deformation.

## Main results

* `TangleGeneral.Generation.PairData.heighten_zero`: at `0` it is the data marked by velocities.
* `TangleGeneral.Generation.PairData.height_heighten_one`, `path_heighten_castSucc`: the end.
* `TangleGeneral.Generation.PairData.boxedTimes_heighten_subset`: the times in the boxes.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

namespace PairData

/-- Equal times and curves give equal times in the boxes. -/
theorem boxedTimes_eq_of_path_eq {D D' : PairData kk c l} (hI : D.I = D'.I) (s : ExtSimplex l)
    (htimes : D.arc.times s = D'.arc.times s)
    (hpath : ∀ v ∈ D.arc.times s, D.arc.path (v, s.1) = D'.arc.path (v, s.1)) :
    D.boxedTimes s = D'.boxedTimes s := by
  ext v
  simp only [boxedTimes, mem_ofPred_eq, ← htimes, ← hI]
  exact and_congr_right fun hv ↦ by rw [hpath v hv]

variable (D : PairData kk c l) (c₀ : ℝ) (w : Fin (l + 1) → ℝ)

/-- The standard cubic of the data, as a function of times and parameters. -/
def targetHeight (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  standardHeight D.I c D.centre D.excess c₀ (OpenCurve.simplexPoint q.2) q.1

/-- The height blended with the standard cubic. -/
def blendedHeight (q : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  (1 - vertexRamp w q.2) * D.arc.path q (Fin.last k) + vertexRamp w q.2 * D.targetHeight c₀ q

/-- Over the extended simplex it blends the two profiles. -/
theorem blendedHeight_val (v : ℝ) (s : ExtSimplex l) :
    D.blendedHeight c₀ w (v, s.1) = (1 - vertexRamp w s.1) * D.arc.height s v +
      vertexRamp w s.1 * standardHeight D.I c D.centre D.excess c₀ s v := by
  simp only [blendedHeight, targetHeight, OpenCurve.simplexPoint_val, PairArc.height]

/-- The blended height is smooth. -/
theorem contDiffOn_blendedHeight :
    ContDiffOn ℝ ∞ (D.blendedHeight c₀ w) D.arc.domain := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦ vertexRamp w q.2 :=
    (contDiff_vertexRamp w).comp contDiff_snd
  exact ((contDiff_const.sub hw).contDiffOn.mul (contDiffOn_pi.1 D.arc.smooth _)).add
    (hw.contDiffOn.mul (contDiff_standardHeight D.isSmooth_centre D.inCell_centre
      D.isSmooth_excess fun s ↦ (D.excess_pos s).le).contDiffOn)

/-- The half width is a time on both sides. -/
theorem halfWidth_mem_times (s : ExtSimplex l) :
    -halfWidth D.I c D.centre D.excess s ∈ D.arc.times s ∧
      halfWidth D.I c D.centre D.excess s ∈ D.arc.times s := by
  obtain ⟨hl, hr⟩ := D.halfWidth_le_crossings s
  have hd := (halfWidth_bounds (D.inCell_centre s) (D.excess_pos s).le).1
  exact ⟨(D.arc.ordConnected s).out (D.leftCrossing_spec s).1 (D.arc.zero_mem s)
      ⟨hl, (neg_neg_of_pos hd).le⟩,
    (D.arc.ordConnected s).out (D.arc.zero_mem s) (D.rightCrossing_spec s).1 ⟨hd.le, hr⟩⟩

/-- The standard cubic of the data is a pair profile on their times. -/
theorem isPairProfile_target (s : ExtSimplex l) :
    IsPairProfile (D.arc.times s) (botLevel D.I s) (gapLo D.I c s (Fin.last k))
      (gapHi D.I c s (Fin.last k)) (topLevel D.I s)
      (standardHeight D.I c D.centre D.excess c₀ s) :=
  isPairProfile_standardHeight (D.inCell_centre s) (D.excess_pos s).le (D.gapLo_lt_gapHi s)
    (D.halfWidth_mem_times s).1 (D.halfWidth_mem_times s).2

/-- The blended height is a pair profile. -/
theorem isPairProfile_blendedHeight (s : ExtSimplex l) :
    IsPairProfile (D.arc.times s) ((D.I (Fin.last k)).a 0 s)
      ((D.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
      ((D.I (Fin.last k)).a (c (Fin.last k)).succ s)
      ((D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s)
      fun v ↦ D.blendedHeight c₀ w (v, s.1) := by
  simp only [blendedHeight_val]
  exact (D.profile s).convexCombination (D.isPairProfile_target c₀ s) (D.arc.isOpen_times s)
    (D.arc.ordConnected s) (D.arc.zero_mem s) (sub_nonneg.2 (vertexRamp_mem w s.1).2)
    (vertexRamp_mem w s.1).1 (sub_add_cancel _ _)

/-- **The data of the blended height**, marked by the velocities. -/
def heighten : PairData kk c l :=
  (D.withHeight (D.blendedHeight c₀ w) (D.contDiffOn_blendedHeight c₀ w)
    (D.isPairProfile_blendedHeight c₀ w)).velocityMarked

/-- The horizontal part is kept. -/
theorem path_heighten_castSucc (q : ℝ × (Fin (l + 1) → ℝ)) (i : Fin k) :
    (D.heighten c₀ w).arc.path q i.castSucc = D.arc.path q i.castSucc := by
  simp [heighten, velocityMarked, withHeight, PairArc.withHeight, PairArc.horizontal]

/-- The last coordinate is the blended height. -/
theorem path_heighten_last (q : ℝ × (Fin (l + 1) → ℝ)) :
    (D.heighten c₀ w).arc.path q (Fin.last k) = D.blendedHeight c₀ w q := by
  simp [heighten, velocityMarked, withHeight, PairArc.withHeight]

/-- The height over the extended simplex. -/
theorem height_heighten (s : ExtSimplex l) (v : ℝ) :
    (D.heighten c₀ w).arc.height s v = (1 - vertexRamp w s.1) * D.arc.height s v +
      vertexRamp w s.1 * standardHeight D.I c D.centre D.excess c₀ s v := by
  rw [PairArc.height, D.path_heighten_last, D.blendedHeight_val]

/-- At `1` the height is the standard cubic. -/
theorem height_heighten_one (s : ExtSimplex l) :
    (D.heighten c₀ fun _ ↦ 1).arc.height s = standardHeight D.I c D.centre D.excess c₀ s :=
  funext fun v ↦ by simp [height_heighten]

/-- **The blended height is in the boxes only where the given one is.** -/
theorem boxedTimes_heighten_subset (s : ExtSimplex l) :
    (D.heighten c₀ w).boxedTimes s ⊆ D.boxedTimes s := by
  intro v hv
  obtain ⟨ht, hb, htop⟩ := (D.heighten c₀ w).mem_boxedTimes_iff.1 hv
  rw [height_heighten] at hb htop
  have hv' : v ∈ D.arc.times s := ht
  obtain ⟨hl, hr⟩ := D.halfWidth_le_crossings s
  obtain ⟨hlo, hhi⟩ := levels_lt (I := D.I) (c := c) (s := s)
  have hd := standardHeight_outside (c₀ := c₀) (v := v) (D.inCell_centre s) (D.excess_pos s).le
    (D.gapLo_lt_gapHi s)
  obtain ⟨ha, ha'⟩ := vertexRamp_mem w s.1
  refine D.mem_boxedTimes_iff.2 ⟨hv', lt_of_not_ge fun h ↦ hb.not_ge ?_,
    lt_of_not_ge fun h ↦ htop.not_ge ?_⟩
  · have hvl : v < D.leftCrossing s :=
      (D.arc.height_lt_iff_lt_leftMark (bot := botLevel D.I)
        (lo := fun s ↦ gapLo D.I c s (Fin.last k)) (hi := fun s ↦ gapHi D.I c s (Fin.last k))
        (top := topLevel D.I) D.profile (fun _ ↦ levels_lt.1) hv').1
          (h.trans_lt (by change botLevel D.I s < _; linarith))
    exact (Convex.combo_le_max _ _ (sub_nonneg.2 ha') ha (sub_add_cancel _ _)).trans
      (max_le h (hd.2 (hvl.le.trans hl)))
  · have hvr : D.rightCrossing s < v :=
      (D.arc.lt_height_iff_rightMark_lt (bot := botLevel D.I)
        (lo := fun s ↦ gapLo D.I c s (Fin.last k)) (hi := fun s ↦ gapHi D.I c s (Fin.last k))
        (top := topLevel D.I) D.profile (fun _ ↦ levels_lt.2) hv').1
          (lt_of_lt_of_le (by change _ < topLevel D.I s; linarith) h)
    exact (le_min h (hd.1 (hr.trans hvr.le))).trans
      (Convex.min_le_combo _ _ (sub_nonneg.2 ha') ha (sub_add_cancel _ _))

/-- Agreeing data have one standard cubic. -/
theorem Agree.standardHeight_eq {D D' : PairData kk c l} (h : D.Agree D') (s : ExtSimplex l) :
    standardHeight D.I c D.centre D.excess c₀ s =
      standardHeight D'.I c D'.centre D'.excess c₀ s := by
  funext v
  simp only [standardHeight, stiffness, tiltTerm, halfWidth, cellRadius, h.centre_eq s,
    h.excess_eq s, h.I_eq]

/-- **The blended data depend on the data up to agreement.** -/
theorem Agree.heighten {D D' : PairData kk c l} (h : D.Agree D') :
    (D.heighten c₀ w).Agree (D'.heighten c₀ w) := by
  have key : ∀ {D D' : PairData kk c l}, D.Agree D' → ∀ s, ∀ v ∈ (D.heighten c₀ w).boxedTimes s,
      v ∈ (D'.heighten c₀ w).boxedTimes s ∧
        (D.heighten c₀ w).arc.path (v, s.1) = (D'.heighten c₀ w).arc.path (v, s.1) := by
    intro D D' h s v hv
    have hv₀ := D.boxedTimes_heighten_subset c₀ w s hv
    have he : (D.heighten c₀ w).arc.path (v, s.1) = (D'.heighten c₀ w).arc.path (v, s.1) :=
      funext <| Fin.lastCases
        (by
          rw [D.path_heighten_last, D'.path_heighten_last, blendedHeight_val, blendedHeight_val,
            h.standardHeight_eq c₀ s, PairArc.height, PairArc.height, h.path_eq s v hv₀])
        fun i ↦ by rw [D.path_heighten_castSucc, D'.path_heighten_castSucc, h.path_eq s v hv₀]
    refine ⟨⟨((h.times_eq s).subset hv₀).1, ?_⟩, he⟩
    have hb := hv.2
    rw [he] at hb
    rwa [show (D'.heighten c₀ w).I = (D.heighten c₀ w).I from h.I_eq.symm]
  exact agree_velocityMarked h.I_eq h.up_eq
    (fun s ↦ Subset.antisymm (fun v hv ↦ (key h s v hv).1) fun v hv ↦ (key h.symm s v hv).1)
    (fun s v hv ↦ (key h s v hv).2)
    fun s v hv ↦ h.turn_eq s v (D.boxedTimes_heighten_subset c₀ w s hv)

/-- **Blending commutes with maps of vertices.** -/
theorem heighten_comap (f : Fin (m + 1) → Fin (l + 1)) :
    ((D.heighten c₀ w).comap f).Agree ((D.comap f).heighten c₀ (w ∘ f)) := by
  have hpath : ∀ (s : ExtSimplex m) (v : ℝ), ((D.heighten c₀ w).comap f).arc.path (v, s.1) =
      ((D.comap f).heighten c₀ (w ∘ f)).arc.path (v, s.1) := fun s v ↦ by
    funext i
    cases i using Fin.lastCases with
    | last =>
      refine (D.path_heighten_last c₀ w _).trans ?_
      rw [path_heighten_last, blendedHeight_val, vertexRamp_comp]
      exact D.blendedHeight_val c₀ w v (ExtSimplex.map f s)
    | cast i =>
      refine (D.path_heighten_castSucc c₀ w _ i).trans ?_
      rw [path_heighten_castSucc]
      rfl
  exact agree_velocityMarked (D := ((D.heighten c₀ w).comap f))
    (D' := (D.comap f).heighten c₀ (w ∘ f)) rfl rfl
    (fun s ↦
      have h : ((D.heighten c₀ w).comap f).arc.times s = D.arc.times (ExtSimplex.map f s) := rfl
      have h' : ((D.comap f).heighten c₀ (w ∘ f)).arc.times s =
        D.arc.times (ExtSimplex.map f s) := rfl
      boxedTimes_eq_of_path_eq (D := (D.heighten c₀ w).comap f)
        (D' := (D.comap f).heighten c₀ (w ∘ f)) rfl s (h.trans h'.symm) fun v _ ↦ hpath s v)
    (fun s v _ ↦ hpath s v) fun s v _ t ↦ ⟨1, one_pos, (one_smul _ _).symm⟩

/-- **At `0` the data are those marked by the velocities.** -/
theorem heighten_zero : (D.heighten c₀ fun _ ↦ 0).Agree D.velocityMarked := by
  have hpath : ∀ (s : ExtSimplex l) (v : ℝ),
      (D.heighten c₀ fun _ ↦ 0).arc.path (v, s.1) = D.arc.path (v, s.1) := fun s v ↦ by
    funext i
    cases i using Fin.lastCases with
    | last => simp [path_heighten_last, blendedHeight]
    | cast i => rw [path_heighten_castSucc]
  exact agree_velocityMarked (D := D.heighten c₀ fun _ ↦ 0) (D' := D) rfl rfl
    (fun s ↦ boxedTimes_eq_of_path_eq (D := D.heighten c₀ fun _ ↦ 0) (D' := D) rfl s rfl
      fun v _ ↦ hpath s v)
    (fun s v _ ↦ hpath s v) fun s v _ t ↦ ⟨1, one_pos, (one_smul _ _).symm⟩

/-- The least slopes stay in a convex cone that contains those of the data and the given one. -/
theorem hasSlopes_heighten {J : Set ℝ} (hJ : Convex ℝ J)
    (hcone : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) (hc₀ : c₀ ∈ J) (hD : D.HasSlopes J) :
    (D.heighten c₀ w).HasSlopes J := fun s ↦ by
  have h0 : (0 : ℝ) ∈ D.arc.times s := D.arc.zero_mem s
  have hq := (D.isPairProfile_target c₀ s).smooth
  rw [show (D.heighten c₀ w).arc.height s = fun v ↦ (1 - vertexRamp w s.1) * D.arc.height s v +
      vertexRamp w s.1 * standardHeight D.I c D.centre D.excess c₀ s v from
    funext fun v ↦ D.height_heighten c₀ w s v,
    deriv_linearCombination (D.arc.isOpen_times s) (D.profile s).smooth hq _ _ (eqOn_refl _ _) h0]
  exact hJ (hD s) (deriv_standardHeight_mem (D.inCell_centre s) (D.excess_pos s).le
    (D.gapLo_lt_gapHi s) hcone hc₀) (sub_nonneg.2 (vertexRamp_mem w s.1).2)
      (vertexRamp_mem w s.1).1 (sub_add_cancel _ _)

end PairData

variable (kk c) in
/-- **The deformation of the heights to the standard cubic** with least slope in a convex cone. -/
def heightDeformation {J : Set ℝ} (hJ : Convex ℝ J)
    (hcone : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) {c₀ : ℝ} (hc₀ : c₀ ∈ J) :
    PairDeformation kk c J where
  deform w D := D.heighten c₀ w
  agree w _ _ _ h := h.heighten c₀ w
  comap f w D _ := D.heighten_comap c₀ w f
  slopes w D hD := D.hasSlopes_heighten c₀ w hJ hcone hc₀ hD

end TangleGeneral.Generation
