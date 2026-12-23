import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.View

/-!
# The straight ends of the arcs and their images under the moves

Near its spheres each arc of the round pants runs along the radius of a marked point, its field
being the distance from the centre times the vector of that point, and each move of the nestings
carries such radii to radii with the same property.

## Main definitions

* `Canon.RoundPants.markDir`, `Canon.RoundPants.markVector`: the radius and the vector of a
  marked point.
* `Canon.RoundPants.endParam`: the parameter of an arc at a radius near one of its spheres.
* `Canon.RoundPants.nestMove`: the move of either nesting.

## Main results

* `Canon.RoundPants.core_end`, `Canon.RoundPants.exists_end_of_near`;
* `Canon.RoundPants.nestMove_inner_spoke`, `Canon.RoundPants.nestMove_outer_spoke`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem planePoint_add (x z x' z' : ℝ) :
    planePoint x z + planePoint x' z' = planePoint (x + x') (z + z') := by
  ext j
  fin_cases j <;> simp [planePoint]

theorem neg_planePoint (x z : ℝ) : -planePoint x z = planePoint (-x) (-z) := by
  ext j
  fin_cases j <;> simp [planePoint]

/-- The unit vector of a marked point. -/
def markDir (m : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (![-4 / 5, 0, 4 / 5] m) (![3 / 5, 1, 3 / 5] m)

/-- One where a ribbon at a marked point runs away from the centre, minus one where it runs
towards it. -/
def markSign : Fin 3 → ℝ := ![-1, -1, 1]

/-- The signed vector of a marked point in space. -/
def markVector (m : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (![24 / 25, 2, -24 / 25] m) (![32 / 25, 0, 32 / 25] m)

theorem markDir_eq (m : Fin 3) :
    markDir m = ((DecoratedSurface.gradingPoint m).proj : EuclideanSpace ℝ (Fin 3)) :=
  (gradingPoint_plane m).1.symm

theorem markVector_eq (m : Fin 3) :
    markVector m = (if ![true, true, false] m then (1 : ℝ) else -1) •
      sphereIncl (DecoratedSurface.gradingPoint m).proj (DecoratedSurface.gradingPoint m).2 := by
  rw [(gradingPoint_plane m).2, markVector, smul_planePoint]
  fin_cases m <;> simp [planePoint_inj] <;> norm_num

theorem norm_markDir (m : Fin 3) : ‖markDir m‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, markDir, norm_sq_planePoint]
  fin_cases m <;> norm_num

theorem inner_markDir_markVector (m : Fin 3) : inner ℝ (markDir m) (markVector m) = 0 := by
  simp only [markDir, markVector, PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases m <;> simp [planePoint] <;> norm_num

theorem markDir_one_pos (m : Fin 3) : 3 / 5 ≤ markDir m 2 ∧ markDir m 2 ≤ 1 := by
  fin_cases m <;> simp [markDir] <;> norm_num

theorem centre_add_markDir (x ρ : ℝ) (m : Fin 3) :
    planePoint x 0 + ρ • markDir m =
      planePoint (x + ρ * ![-4 / 5, 0, 4 / 5] m) (ρ * ![3 / 5, 1, 3 / 5] m) := by
  ext j
  fin_cases j <;> simp [markDir, planePoint]

/-! ### The ends of the arcs -/

/-- The abscissa of the centre of the left, the right and the large sphere. -/
def sphereAbscissa : Fin 3 → ℝ := ![-2, 2, 0]

/-- The parameter at which the arc to a marked point of a sphere has a distance from its centre. -/
def endParam : Fin 3 → Fin 3 → ℝ → ℝ :=
  ![![fun ρ ↦ 3 - 2 * ρ, fun ρ ↦ 4 / 5 * (9 / 4 - ρ), fun ρ ↦ (ρ - 1) / 3],
    ![fun ρ ↦ (4 - ρ) / 3, fun ρ ↦ 4 / 5 * (9 / 4 - ρ), fun ρ ↦ 2 * (ρ - 1)],
    ![fun ρ ↦ 2 * (4 - ρ), fun ρ ↦ 4 / 5 * (4 - ρ), fun ρ ↦ 2 * (ρ - 7 / 2)]]

/-- The distances from the centre at which the arcs are straight. -/
def endRange : Fin 3 → Fin 3 → Set ℝ :=
  ![![Icc 1 (57 / 50), Icc 1 (57 / 50), Icc 1 (57 / 50)],
    ![Icc 1 (57 / 50), Icc 1 (57 / 50), Icc 1 (57 / 50)],
    ![Icc (193 / 50) 4, Icc (11 / 4) 4, Icc (193 / 50) 4]]

theorem endRange_pos {s m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange s m) : 0 < ρ := by
  obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three m <;>
    simp [endRange] at h <;> linarith [h.1]

theorem endParam_mem {s m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange s m) :
    endParam s m ρ ∈ Icc (0 : ℝ) 1 := by
  obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three m <;>
    simp [endRange, endParam] at h ⊢ <;> constructor <;> linarith [h.1, h.2]

variable (δ : ℝ)

/-- At such a distance the arc is on the radius of the marked point, along which it runs with its
field the distance times the vector of the point. -/
theorem core_end {s m : Fin 3} {ρ : ℝ} (h : ρ ∈ endRange s m) :
    core δ (sphereEnd (s, m)).1 (endParam s m ρ) =
        planePoint (sphereAbscissa s) 0 + ρ • markDir m ∧
      (∃ a, 0 < a ∧ speed δ (sphereEnd (s, m)).1 (endParam s m ρ) =
        (a * markSign m) • markDir m) ∧
      field δ (sphereEnd (s, m)).1 (endParam s m ρ) = ρ • markVector m := by
  have hp := endParam_mem h
  have low : ∀ t : ℝ, t < 3 / 10 → step t = 0 ∧ deriv step t = 0 ∧ bend t = t := fun t h ↦
    ⟨step_of_le h.le, deriv_step_of_mem (.inl h), bend_of_le h.le⟩
  have high : ∀ t : ℝ, 7 / 10 < t → step t = 1 ∧ deriv step t = 0 ∧ bend t = 1 - t := fun t h ↦
    ⟨step_of_ge h.le, deriv_step_of_mem (.inr h), bend_of_ge h.le⟩
  obtain rfl | rfl | rfl := fin_three s <;> obtain rfl | rfl | rfl := fin_three m <;>
    simp [endRange] at h <;> simp [endParam] at hp <;>
    simp [sphereEnd, endParam, sphereAbscissa, core, speed, field, markVector, markSign,
      markDir, planeFraming_planePoint, smul_planePoint, planePoint_add, neg_planePoint,
      planePoint_inj,
      coreX, coreZ, speedX, speedZ, bandScale, squareHalf]
  all_goals
    obtain ⟨hl, hr⟩ := h
  · obtain ⟨e1, e2, e3⟩ := high (3 - 2 * ρ) (by linarith)
    simp [e1, e2]
    refine ⟨⟨?_, ?_⟩, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := high (4 / 5 * (9 / 4 - ρ)) (by linarith)
    simp [e1, e2]
    refine ⟨⟨?_, ?_⟩, ⟨5 / 4, ?_⟩, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := low ((ρ - 1) / 3) (by linarith)
    simp [e1, e2, e3]
    refine ⟨⟨?_, ?_⟩, ⟨3, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := high ((4 - ρ) / 3) (by linarith)
    simp [e1, e2, e3]
    refine ⟨⟨?_, ?_⟩, ⟨3, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring_nf
  · obtain ⟨e1, e2, e3⟩ := high (4 / 5 * (9 / 4 - ρ)) (by linarith)
    simp [e1, e2]
    refine ⟨?_, ⟨5 / 4, ?_⟩, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := low (2 * (ρ - 1)) (by linarith)
    simp [e1, e2]
    refine ⟨⟨?_, ?_⟩, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := low (2 * (4 - ρ)) (by linarith)
    simp [e1, e2]
    refine ⟨⟨?_, ?_⟩, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring
  · refine ⟨?_, ⟨5 / 4, ?_⟩, ?_⟩ <;> norm_num <;> ring
  · obtain ⟨e1, e2, e3⟩ := high (2 * (ρ - 7 / 2)) (by linarith)
    simp [e1, e2]
    refine ⟨⟨?_, ?_⟩, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num <;> ring

variable {δ} {i : Fin 6} {t : ℝ}

private theorem le_sum_sq {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : c ≤ |a|) (hb : d ≤ |b|) :
    c ^ 2 + d ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rw [← sq_abs a, ← sq_abs b]
  exact add_le_add (pow_le_pow_left₀ hc ha 2) (pow_le_pow_left₀ hd hb 2)

/-- A point of an arc next to the left or the right sphere is at one of the straight ends. -/
theorem exists_end_of_near (hδ : δ ∈ Icc 0 portOffset) (ht : t ∈ Icc (0 : ℝ) 1) {s : Fin 3}
    (hs : s ≠ 2)
    (h : (coreX δ i t - sphereAbscissa s) ^ 2 + coreZ i t ^ 2 < (57 / 50) ^ 2) :
    ∃ m, i = (sphereEnd (s, m)).1 ∧ ∃ ρ ∈ endRange s m, t = endParam s m ρ ∧ ρ < 57 / 50 := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have hd := hδ.1
  obtain ⟨hs0, hs1⟩ := step_mem t
  obtain ⟨h0, h1⟩ := ht
  -- away from the straight ends the distance is too large
  have hfar : ∀ {a b c d : ℝ}, 0 ≤ c → 0 ≤ d → c ≤ |a| → d ≤ |b| →
      (57 / 50) ^ 2 ≤ c ^ 2 + d ^ 2 → a ^ 2 + b ^ 2 < (57 / 50) ^ 2 → False :=
    fun hc hd ha hb he hlt ↦ absurd (he.trans (le_sum_sq hc hd ha hb)) hlt.not_ge
  have hlt : ∀ {a b ρ : ℝ}, 0 ≤ ρ → a ^ 2 + b ^ 2 = ρ ^ 2 →
      a ^ 2 + b ^ 2 < (57 / 50) ^ 2 → ρ < 57 / 50 := fun hρ e hlt ↦
    (sq_lt_sq₀ hρ (by norm_num)).1 (e ▸ hlt)
  obtain rfl | rfl | rfl := fin_three s
  case inr.inr => exact absurd rfl hs
  · obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
      simp only [show sphereAbscissa 0 = -2 from rfl, sub_neg_eq_add] at h
    · have ht' : 7 / 10 < t := by
        by_contra hc
        refine hfar (c := 23 / 25) (d := 69 / 100) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) h
          <;> rw [le_abs] <;> simp [coreX, coreZ]
        · right; linarith
        · left; linarith
      have hb := hlt (ρ := 3 / 2 - t / 2) (by linarith)
        (by simp [coreX, coreZ, step_of_ge ht'.le]; ring) h
      exact ⟨0, rfl, 3 / 2 - t / 2, ⟨by linarith, hb.le⟩, by simp [endParam]; ring, hb⟩
    · have ht' : t < 3 / 10 := by
        by_contra hc
        refine hfar (c := 38 / 25) (d := 0) (by norm_num) le_rfl ?_ (abs_nonneg _) (by norm_num) h
        rw [le_abs]; simp [coreX]; left; linarith
      have hb := hlt (ρ := 1 + 3 * t) (by linarith)
        (by simp [coreX, coreZ, bend_of_le ht'.le]; ring) h
      exact ⟨2, rfl, 1 + 3 * t, ⟨by linarith, hb.le⟩, by simp [endParam], hb⟩
    · exact (hfar (c := 24 / 5) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; left; linarith)
        (abs_nonneg _) (by norm_num) h).elim
    · exact (hfar (c := 2) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; left; linarith)
        (abs_nonneg _) (by norm_num) h).elim
    · have ht' : 7 / 10 < t := by
        by_contra hc
        refine hfar (c := 0) (d := 11 / 8) le_rfl (by norm_num) (abs_nonneg _) ?_ (by norm_num) h
        rw [le_abs]; simp [coreZ, squareHalf]; left; linarith
      have hb := hlt (ρ := 9 / 4 - 5 / 4 * t) (by linarith)
        (by simp [coreX, coreZ, squareHalf, step_of_ge ht'.le]; ring) h
      exact ⟨1, rfl, 9 / 4 - 5 / 4 * t, ⟨by linarith, hb.le⟩, by simp [endParam]; ring, hb⟩
    · exact (hfar (c := 2) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; left; linarith)
        (abs_nonneg _) (by norm_num) h).elim
  · obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;>
      simp only [show sphereAbscissa 1 = 2 from rfl] at h
    · exact (hfar (c := 24 / 5) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; right; linarith)
        (abs_nonneg _) (by norm_num) h).elim
    · have ht' : 7 / 10 < t := by
        by_contra hc
        refine hfar (c := 38 / 25) (d := 0) (by norm_num) le_rfl ?_ (abs_nonneg _) (by norm_num) h
        rw [le_abs]; simp [coreX]; right; linarith
      have hb := hlt (ρ := 4 - 3 * t) (by linarith)
        (by simp [coreX, coreZ, bend_of_ge ht'.le]; ring) h
      exact ⟨0, rfl, 4 - 3 * t, ⟨by linarith, hb.le⟩, by simp [endParam], hb⟩
    · have ht' : t < 3 / 10 := by
        by_contra hc
        refine hfar (c := 23 / 25) (d := 69 / 100) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) h
          <;> rw [le_abs] <;> simp [coreX, coreZ]
        · left; linarith
        · left; linarith
      have hb := hlt (ρ := 1 + t / 2) (by linarith)
        (by simp [coreX, coreZ, step_of_le ht'.le]; ring) h
      exact ⟨2, rfl, 1 + t / 2, ⟨by linarith, hb.le⟩, by simp [endParam]; ring, hb⟩
    · exact (hfar (c := 2) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; right; linarith)
        (abs_nonneg _) (by norm_num) h).elim
    · exact (hfar (c := 2) (d := 0) (by norm_num) le_rfl (by rw [le_abs]; right; linarith)
        (abs_nonneg _) (by norm_num) h).elim
    · have ht' : 7 / 10 < t := by
        by_contra hc
        refine hfar (c := 0) (d := 11 / 8) le_rfl (by norm_num) (abs_nonneg _) ?_ (by norm_num) h
        rw [le_abs]; simp [coreZ, squareHalf]; left; linarith
      have hb := hlt (ρ := 9 / 4 - 5 / 4 * t) (by linarith)
        (by simp [coreX, coreZ, squareHalf, step_of_ge ht'.le]; ring) h
      exact ⟨1, rfl, 9 / 4 - 5 / 4 * t, ⟨by linarith, hb.le⟩, by simp [endParam]; ring, hb⟩

/-- A point of an arc next to the large sphere is at one of the straight ends. -/
theorem exists_end_of_far (hδ : δ ∈ Icc 0 portOffset) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (97 / 25) ^ 2 ≤ coreX δ i t ^ 2 + coreZ i t ^ 2) :
    ∃ m, i = (sphereEnd (2, m)).1 ∧ ∃ ρ ∈ endRange 2 m, t = endParam 2 m ρ ∧ 97 / 25 ≤ ρ := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨c1, c2⟩, c3, c4⟩, d1, d3, d4⟩ :=
    core_bounds δ ht
  obtain ⟨⟨e1, e2⟩, f1, f3, ⟨e3, e4⟩, -⟩ := leg_bounds hδ ht
  have hd := hδ.1
  obtain ⟨hs0, hs1⟩ := step_mem t
  obtain ⟨h0, h1⟩ := ht
  have hnear : ∀ {a b c d : ℝ}, |a| ≤ c → |b| ≤ d → c ^ 2 + d ^ 2 < (97 / 25) ^ 2 →
      (97 / 25) ^ 2 ≤ a ^ 2 + b ^ 2 → False := fun {a b c d} ha hb he hle ↦ by
    rw [← sq_abs a, ← sq_abs b] at hle
    linarith [pow_le_pow_left₀ (abs_nonneg a) ha 2, pow_le_pow_left₀ (abs_nonneg b) hb 2]
  have hge : ∀ {a b ρ : ℝ}, 0 ≤ ρ → a ^ 2 + b ^ 2 = ρ ^ 2 →
      (97 / 25) ^ 2 ≤ a ^ 2 + b ^ 2 → 97 / 25 ≤ ρ := fun hρ e hle ↦
    (sq_le_sq₀ (by norm_num) hρ).1 (e ▸ hle)
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
  · have ht' : t < 3 / 10 := by
      by_contra hc
      refine hnear (c := 77 / 25) (d := 231 / 100) ?_ ?_ (by norm_num) h <;>
        rw [abs_le] <;> simp [coreX, coreZ] <;> constructor <;> linarith
    have hb := hge (ρ := 4 - t / 2) (by linarith)
      (by simp [coreX, coreZ, step_of_le ht'.le]; ring) h
    exact ⟨0, rfl, 4 - t / 2, ⟨by linarith, by linarith⟩, by simp [endParam]; ring, hb⟩
  · exact (hnear (c := 6 / 5) (d := 3 / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num) h).elim
  · have ht' : 7 / 10 < t := by
      by_contra hc
      refine hnear (c := 77 / 25) (d := 231 / 100) ?_ ?_ (by norm_num) h <;>
        rw [abs_le] <;> simp [coreX, coreZ] <;> constructor <;> linarith
    have hb := hge (ρ := 7 / 2 + t / 2) (by linarith)
      (by simp [coreX, coreZ, step_of_ge ht'.le]; ring) h
    exact ⟨2, rfl, 7 / 2 + t / 2, ⟨by linarith, by linarith⟩, by simp [endParam]; ring, hb⟩
  · have hb := hge (ρ := 4 - 5 / 4 * t) (by linarith) (by simp [coreX, coreZ, squareHalf]; ring) h
    exact ⟨1, rfl, 4 - 5 / 4 * t, ⟨by linarith, by linarith⟩, by simp [endParam]; ring, hb⟩
  · exact (hnear (c := 2) (d := 5 / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith [squareHalf_pos]⟩) (by norm_num) h).elim
  · exact (hnear (c := 2) (d := 5 / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith [squareHalf_pos]⟩) (by norm_num) h).elim

/-! ### The moves on radii -/

variable (σ : Bool)

/-- The move of either nesting, the shrunk pants on the left for `true`. -/
def nestMove : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  bif σ then leftMove else rightMove

theorem nestMove_centre_add (i : Fin 3) {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ ≤ 29 / 100) :
    nestMove σ (planePoint (holeAbscissas σ i) 0 + w) =
      nestCentre i + nestScale (‖w‖ ^ 2) • w := by
  cases σ
  exacts [rightMove_centre_add i hw, leftMove_centre_add i hw]

theorem nestMove_of_far {v : EuclideanSpace ℝ (Fin 3)} (h : 77 / 20 ≤ ‖v‖) :
    nestMove σ v = outerScale (‖v‖ ^ 2) • v := by
  cases σ
  exacts [rightMove_of_far h, leftMove_of_far h]

/-- Away from the compressions a move is the shift of its nesting. -/
theorem nestMove_of_between {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ≤ 97 / 25)
    (hc : ∀ i, 7 / 25 ≤ ‖v - planePoint (holeAbscissas σ i) 0‖) :
    nestMove σ v = nestSlide σ v := by
  cases σ
  exacts [rightMove_of_between h hc, leftMove_of_between h hc]

theorem exists_pos_nestMove (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, 0 < a ∧ nestMove σ v 1 = a * v 1 ∧ nestMove σ v 2 = a * v 2 := by
  cases σ
  exacts [exists_pos_rightMove v, exists_pos_leftMove v]

theorem isOrientationPreserving_nestMove :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (nestMove σ) := by
  cases σ
  exacts [isOrientationPreserving_rightMove, isOrientationPreserving_leftMove]

/-- The distance after a compression about a small centre. -/
def innerStretch (ρ : ℝ) : ℝ := nestScale (ρ ^ 2) * ρ

/-- The distance after the dilation about the origin. -/
def outerStretch (ρ : ℝ) : ℝ := outerScale (ρ ^ 2) * ρ

/-- A distance scaled by an increasing positive factor of its square has a positive derivative. -/
theorem exists_pos_deriv_scale {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ u, 0 < f u)
    (hm : Monotone f) (ρ : ℝ) :
    ∃ b, 0 < b ∧ HasDerivAt (fun ρ ↦ f (ρ ^ 2) * ρ) b ρ := by
  have h2 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  refine ⟨f (ρ ^ 2) + deriv f (ρ ^ 2) * (2 * ρ) * ρ,
    add_pos_of_pos_of_nonneg (hp _) (by nlinarith [hm.deriv_nonneg (x := ρ ^ 2), sq_nonneg ρ]),
    ((HasDerivAt.comp ρ (hf.differentiable (by simp) _).hasDerivAt h2).mul
      (hasDerivAt_id ρ)).congr_deriv (by simp; ring)⟩

theorem exists_deriv_innerStretch (ρ : ℝ) : ∃ b, 0 < b ∧ HasDerivAt innerStretch b ρ :=
  exists_pos_deriv_scale contDiff_nestScale nestScale_pos monotone_nestScale ρ

theorem exists_deriv_outerStretch (ρ : ℝ) : ∃ b, 0 < b ∧ HasDerivAt outerStretch b ρ :=
  exists_pos_deriv_scale contDiff_outerScale
    (fun u ↦ zero_lt_one.trans_le (one_le_outerScale u)) monotone_outerScale ρ

/-- Where a map is a radial scaling it carries a radius with its vector of the length of the
distance to one. -/
theorem spoke_of_radial {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {c n : EuclideanSpace ℝ (Fin 3)} (m : Fin 3) {ρ b : ℝ}
      (hb : HasDerivAt (fun ρ ↦ f (ρ ^ 2) * ρ) b ρ)
    (hΦ : ∀ᶠ w in 𝓝 (ρ • markDir m), Φ (c + w) = n + f (‖w‖ ^ 2) • w)
    (hd : DifferentiableAt ℝ Φ (c + ρ • markDir m)) :
    Φ (c + ρ • markDir m) = n + (f (ρ ^ 2) * ρ) • markDir m ∧
      fderiv ℝ Φ (c + ρ • markDir m) (markDir m) = b • markDir m ∧
      fderiv ℝ Φ (c + ρ • markDir m) (ρ • markVector m) =
        (f (ρ ^ 2) * ρ) • markVector m := by
  have hn : ∀ s : ℝ, ‖s • markDir m‖ ^ 2 = s ^ 2 := fun s ↦ by
    rw [norm_smul, norm_markDir, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨hΦ.self_of_nhds.trans (by rw [hn, smul_smul]), ?_, ?_⟩
  · have hline := hd.hasFDerivAt.hasLineDerivAt (markDir m)
    have hb0 : HasDerivAt (fun ρ ↦ f (ρ ^ 2) * ρ) b (ρ + 0) := by rwa [add_zero]
    refine (HasDerivAt.congr_of_eventuallyEq ((hb0.comp_const_add ρ 0).smul_const (markDir m)
      |>.const_add n) ?_).unique hline |>.symm
    have hcont : Continuous fun t : ℝ ↦ (ρ + t) • markDir m := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (p := fun w ↦ Φ (c + w) = n + f (‖w‖ ^ 2) • w)
      (by simpa using hΦ)] with t ht
    rw [add_assoc, ← add_smul, ht, hn, smul_smul]
  · have hw : HasFDerivAt (fun w ↦ n + f (‖w‖ ^ 2) • w) _ (ρ • markDir m) :=
      (((hf.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt (ρ • markDir m)
        (hasStrictFDerivAt_norm_sq (ρ • markDir m)).hasFDerivAt).smul
          (hasFDerivAt_id (ρ • markDir m))).const_add n
    have hc : HasFDerivAt (fun w ↦ Φ (c + w)) (fderiv ℝ Φ (c + ρ • markDir m))
        (ρ • markDir m) :=
      (hd.hasFDerivAt.comp (ρ • markDir m)
        ((hasFDerivAt_id (ρ • markDir m)).const_add c)).congr_fderiv (by simp)
    rw [← hc.fderiv, Filter.EventuallyEq.fderiv_eq hΦ, hw.fderiv]
    simp [hn, inner_markDir_markVector, smul_smul, mul_comm]

/-- A move carries the radii next to a small centre, with their vectors, to radii. -/
theorem nestMove_inner_spoke (i m : Fin 3) {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ < 29 / 100) :
    nestMove σ (planePoint (holeAbscissas σ i) 0 + ρ • markDir m) =
        nestCentre i + innerStretch ρ • markDir m ∧
      ∃ b, 0 < b ∧ HasDerivAt innerStretch b ρ ∧
        fderiv ℝ (nestMove σ) (planePoint (holeAbscissas σ i) 0 + ρ • markDir m) (markDir m) =
          b • markDir m ∧
        fderiv ℝ (nestMove σ) (planePoint (holeAbscissas σ i) 0 + ρ • markDir m)
          (ρ • markVector m) = innerStretch ρ • markVector m := by
  obtain ⟨b, hb, hb'⟩ := exists_deriv_innerStretch ρ
  have hev : ∀ᶠ w in 𝓝 (ρ • markDir m), nestMove σ (planePoint (holeAbscissas σ i) 0 + w) =
      nestCentre i + nestScale (‖w‖ ^ 2) • w := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖ρ • markDir m‖ < 29 / 100 by
        rwa [norm_smul, norm_markDir, mul_one, Real.norm_of_nonneg h0])] with w hw
    exact nestMove_centre_add σ i (le_of_lt hw)
  obtain ⟨e1, e2, e3⟩ := spoke_of_radial contDiff_nestScale m hb' hev
    (((nestMove σ).contMDiff.contDiff.differentiable (by simp)) _)
  exact ⟨e1, b, hb, hb', e2, e3⟩

/-- A move carries the radii next to the large sphere, and the one that is upright from the
square on, with their vectors, to radii. -/
theorem nestMove_outer_spoke (m : Fin 3) {ρ : ℝ}
    (h : 77 / 20 < ρ ∨ m = 1 ∧ 11 / 4 ≤ ρ) :
    nestMove σ (ρ • markDir m) = outerStretch ρ • markDir m ∧
      ∃ b, 0 < b ∧ HasDerivAt outerStretch b ρ ∧
        fderiv ℝ (nestMove σ) (ρ • markDir m) (markDir m) = b • markDir m ∧
        fderiv ℝ (nestMove σ) (ρ • markDir m) (ρ • markVector m) =
          outerStretch ρ • markVector m := by
  obtain ⟨b, hb, hb'⟩ := exists_deriv_outerStretch ρ
  have hρ : 11 / 4 ≤ ρ := by rcases h with h | ⟨-, h⟩ <;> linarith
  have hv : ‖ρ • markDir m‖ = ρ := by
    rw [norm_smul, norm_markDir, mul_one, Real.norm_of_nonneg (by linarith)]
  have hev : ∀ᶠ w in 𝓝 (ρ • markDir m), nestMove σ (0 + w) =
      0 + outerScale (‖w‖ ^ 2) • w := by
    rcases lt_or_ge (77 / 20) ρ with h' | h'
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 77 / 20 < ‖ρ • markDir m‖ by rwa [hv])] with w hw
      simp [nestMove_of_far σ (le_of_lt hw)]
    · obtain rfl : m = 1 := (h.resolve_left h'.not_gt).1
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖ρ • markDir 1‖ < 97 / 25 by rw [hv]; linarith),
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
        (show 6 / 5 < (ρ • markDir 1) 2 by simp [markDir]; linarith)] with w hw hw2
      have hw2 : 6 / 5 < w 2 := hw2
      have hc : ∀ i, 7 / 25 ≤ ‖w - planePoint (holeAbscissas σ i) 0‖ := fun i ↦ by
        have := PiLp.norm_apply_le (w - planePoint (holeAbscissas σ i) 0) (2 : Fin 3)
        simp [Real.norm_eq_abs] at this
        linarith [le_abs_self (w 2)]
      rw [zero_add, zero_add, nestMove_of_between σ (le_of_lt hw) hc,
        outerScale_of_le (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw) 2), one_smul]
      ext j
      fin_cases j <;> simp [nestSlide]
      exact .inl (shiftWidth_of_ge (by nlinarith [sq_nonneg (w 1)]))
  obtain ⟨e1, e2, e3⟩ := spoke_of_radial contDiff_outerScale m hb' hev
    (((nestMove σ).contMDiff.contDiff.differentiable (by simp)) _)
  simp only [zero_add] at e1 e2 e3
  exact ⟨e1, b, hb, hb', e2, e3⟩

end Canon.RoundPants
