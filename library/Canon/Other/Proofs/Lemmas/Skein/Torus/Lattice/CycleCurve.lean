import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Cycle
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Geometry
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing

/-!
# The curve of a lattice cycle

A cycle of the `n` by `n` lattice, rounded by a ramp, is a strand of one tile at each of its
vertices. So it gives a simple closed curve of the torus, and for odd `n` one of the punctured
torus, as the puncture is then the centre of a square.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus.Lattice

open Mosaic (latticePoint scale)

/-- The periods of the square lattice of side `n`. -/
def sidePeriods (n : ℕ) : ℤ × ℤ := (n, n)

/-- The doubled centre of the square that holds the puncture. -/
def punctureCell (n : ℕ) : ℤ × ℤ := (n, n)

/-- The side with a given step. -/
def sideOf (d : ℤ × ℤ) : Side :=
  (decide (d.1 = 0), decide (d.1 < 0 ∨ d.2 < 0))

/-- The step across the side of a step is that step. -/
lemma vec_sideOf {d : ℤ × ℤ} (hd : IsStep d) : (sideOf d).vec = d := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [sideOf, Side.vec]

/-- Two sides are joined by a strand of some tile without crossing. -/
lemma exists_partner_eq_some {a b : Side} (h : a ≠ b) :
    ∃ t : Tile, t.partner a = some b ∧ ∀ c, t.bump c = 0 := by
  obtain ⟨_ | _, ua⟩ := a <;> obtain ⟨_ | _, ub⟩ := b
  · exact ⟨.straight false, by cases ua <;> cases ub <;> simp_all [Tile.partner, Side.opp],
      fun _ => rfl⟩
  · exact ⟨.corner ua ub, by simp [Tile.partner], fun _ => rfl⟩
  · exact ⟨.corner ub ua, by simp [Tile.partner], fun _ => rfl⟩
  · exact ⟨.straight true, by cases ua <;> cases ub <;> simp_all [Tile.partner, Side.opp],
      fun _ => rfl⟩

/-- A lattice point in the plane of a difference. -/
lemma latticePoint_sub (v w : ℤ × ℤ) :
    latticePoint (v - w) = latticePoint v - latticePoint w := by
  simp [latticePoint]

/-- The angles of a point of the lattice plane repeat with the periods. -/
lemma angleMap_scale_eq_iff {n : ℕ} (hn : n ≠ 0) {x y : ℝ × ℝ} :
    angleMap 1 (scale n • x) = angleMap 1 (scale n • y) ↔
      ∃ v : ℤ × ℤ, Cong (sidePeriods n) v 0 ∧ x = y + latticePoint v := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : ∀ (a b : ℝ) (m : ℤ),
      scale n * a = scale n * b + m * (2 * π) ↔ a = b + ((m * n : ℤ) : ℝ) := fun a b m => by
    rw [show scale n * b + m * (2 * π) = scale n * (b + ((m * n : ℤ) : ℝ)) by
      simp only [scale]; push_cast; field_simp]
    exact mul_right_inj' (div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hn')
  simp only [angleMap_one_eq_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hc]
  refine ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨(a * n, b * n), ⟨?_, ?_⟩, Prod.ext ha hb⟩, ?_⟩
  · simp [sidePeriods]
  · simp [sidePeriods]
  · rintro ⟨v, ⟨⟨a, ha⟩, b, hb⟩, rfl⟩
    simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at ha hb
    exact ⟨⟨a, by simp [latticePoint, ha, mul_comm]⟩, b, by simp [latticePoint, hb, mul_comm]⟩

namespace Cycle

variable {n : ℕ} (C : Cycle (sidePeriods n)) {r : ℝ → ℝ}

/-- The rounded curve of a cycle in the lattice plane, at unit time per step. -/
def rounded (r : ℝ → ℝ) : ℝ → ℝ × ℝ := cornerPath r (latticePoint ∘ C.point)

/-- The side at which the cycle enters the tile of a vertex. -/
def entry (k : ℤ) : Side := sideOf (C.point (k - 1) - C.point k)

/-- The side at which the cycle leaves the tile of a vertex. -/
def leave (k : ℤ) : Side := sideOf (C.point (k + 1) - C.point k)

/-- The step into a vertex, reversed. -/
lemma vec_entry (k : ℤ) : (C.entry k).vec = C.point (k - 1) - C.point k := by
  refine vec_sideOf ?_
  rw [← neg_sub]
  simpa using (C.step (k - 1)).neg

/-- The step out of a vertex. -/
lemma vec_leave (k : ℤ) : (C.leave k).vec = C.point (k + 1) - C.point k := vec_sideOf (C.step k)

/-- A cycle leaves a vertex at another side than that where it entered. -/
lemma entry_ne_leave (k : ℤ) : C.entry k ≠ C.leave k := fun e => C.no_backtrack (k - 1) <| by
  have := congrArg Side.vec e
  rw [C.vec_entry, C.vec_leave, sub_left_inj] at this
  rw [show k - 1 + 2 = k + 1 by ring, this]

/-- Near a vertex the curve is the strand of its tile. -/
lemma rounded_eq_tilePoint (hr : IsRamp r) (k : ℤ) {t : ℝ} (ht : |t - k| ≤ 3 / 4) :
    C.rounded r t =
      latticePoint (C.point k) + tilePoint r (C.entry k) (C.leave k) (t - k) := by
  have hd : ∀ a : Side, a.dir = latticePoint a.vec := fun a => rfl
  rw [rounded, cornerPath_eq hr ht, cornerPiece, tilePoint, hd, hd, C.vec_entry, C.vec_leave]
  simp only [Function.comp_apply, latticePoint_sub]
  module

/-- The offset from the nearest vertex. -/
lemma sub_round_mem (t : ℝ) : t - round t ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  rw [round_eq]
  constructor <;> linarith [Int.floor_le (t + 1 / 2), Int.lt_floor_add_one (t + 1 / 2)]

/-- The curve at a time is the strand of the nearest vertex. -/
lemma rounded_eq_round (hr : IsRamp r) (t : ℝ) :
    C.rounded r t = latticePoint (C.point (round t)) +
      tilePoint r (C.entry (round t)) (C.leave (round t)) (t - round t) :=
  C.rounded_eq_tilePoint hr _ ((abs_sub_round t).trans (by norm_num))

/-- The curve repeats after the length up to the shift. -/
lemma rounded_add_length (t : ℝ) :
    C.rounded r (t + C.length) = C.rounded r t + latticePoint C.shift := by
  have := cornerPath_add_period (r := r) (P := latticePoint ∘ C.point) (L := (C.length : ℤ))
    (v := latticePoint C.shift) (fun k => by simp [C.periodic, Mosaic.latticePoint_add]) t
  rwa [Int.cast_natCast] at this

/-- Congruent points of the curve differ by whole periods in time. -/
theorem rounded_injective (hr : IsRamp r) {t u : ℝ} {v : ℤ × ℤ}
    (hv : Cong (sidePeriods n) v 0) (e : C.rounded r u = C.rounded r t + latticePoint v) :
    ∃ q : ℤ, u = t + q * C.length := by
  rw [C.rounded_eq_round hr, C.rounded_eq_round hr] at e
  set k := round t
  set j := round u
  set s := t - k with hs
  set s' := u - j with hs'
  have hsI : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := sub_round_mem t
  have hs'I : s' ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := sub_round_mem u
  obtain ⟨T, hT, hbump⟩ := exists_partner_eq_some (C.entry_ne_leave k)
  obtain ⟨T', hT', -⟩ := exists_partner_eq_some (C.entry_ne_leave j)
  have hle := abs_tilePoint_le hr.isStrandRamp hT (abs_le.2 ⟨hsI.1, hsI.2.le⟩)
  have hle' := abs_tilePoint_le hr.isStrandRamp hT' (abs_le.2 ⟨hs'I.1, hs'I.2.le⟩)
  have e' : latticePoint (C.point j) + tilePoint r (C.entry j) (C.leave j) s' =
      latticePoint (C.point k + v) + tilePoint r (C.entry k) (C.leave k) s := by
    rw [e, Mosaic.latticePoint_add]; abel
  have hsame : C.point j = C.point k + v → ∃ q : ℤ, u = t + q * C.length := fun hd => by
    have hc : Cong (sidePeriods n) (C.point j) (C.point k) := by
      rw [hd]; simpa using (Cong.refl (N := sidePeriods n) (C.point k)).add hv
    obtain ⟨q, hq⟩ := C.injective _ _ hc
    have hentry : C.entry j = C.entry k := by
      have := C.step_congr hc (-1)
      simp only [← sub_eq_add_neg] at this
      rw [entry, entry, this]
    have hleave : C.leave j = C.leave k := by rw [leave, leave, C.step_congr hc 1]
    rw [hd, hentry, hleave] at e'
    rcases strand_eq_of_point_eq hr.isStrandRamp hT hT (add_left_cancel e').symm
        (by simp [hbump, tileHeight]) with ⟨-, -, h⟩ | h
    · refine ⟨q, ?_⟩
      have hq' : (j : ℝ) = k + q * C.length := by exact_mod_cast hq
      simp only [hs, hs'] at h
      linarith
    · exact absurd h.symm (C.entry_ne_leave k).symm
  rcases hsI.1.eq_or_lt with h1 | h1
  · rcases hs'I.1.eq_or_lt with h2 | h2
    · -- two middles of edges: they are one edge, run in one direction
      rw [← h1, ← h2, tilePoint_start hr.isStrandRamp, tilePoint_start hr.isStrandRamp] at e'
      have hd : ∀ a : Side, a.dir = latticePoint a.vec := fun a => rfl
      rw [hd, hd, C.vec_entry, C.vec_entry] at e'
      have hsum : C.point (j - 1) + C.point j = C.point (k - 1) + C.point k + (v + v) := by
        simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_add]
          at e' ⊢
        refine ⟨?_, ?_⟩ <;> rw [← Int.cast_inj (α := ℝ)] <;> push_cast <;> linarith [e'.1, e'.2]
      have h3 := C.step (k - 1)
      have h4 := C.step (j - 1)
      simp only [sub_add_cancel] at h3 h4
      have hcase : C.point j = C.point k + v ∨
          (C.point j = C.point (k - 1) + v ∧ C.point (j - 1) = C.point k + v) := by
        simp only [IsStep, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          at h3 h4 hsum ⊢
        omega
      rcases hcase with hd' | ⟨hd1, hd2⟩
      · exact hsame hd'
      · exfalso
        have hv' : ∀ p : ℤ × ℤ, Cong (sidePeriods n) (p + v) p := fun p => by
          simpa using (Cong.refl (N := sidePeriods n) p).add hv
        have c1 : Cong (sidePeriods n) (C.point j) (C.point (k - 1)) := by rw [hd1]; exact hv' _
        have c2 : Cong (sidePeriods n) (C.point (j - 1)) (C.point k) := by rw [hd2]; exact hv' _
        have h5 := C.step_congr c1 (-1)
        simp only [← sub_eq_add_neg] at h5
        have h6 : C.point (k - 1 - 1) = C.point k := by
          have : C.point (k - 1 - 1) - C.point (k - 1) = C.point k - C.point (k - 1) := by
            rw [← h5, hd1, hd2]; abel
          exact sub_left_injective this
        refine C.no_backtrack (k - 2) ?_
        rw [show k - 2 + 2 = k by ring, show k - 2 = k - 1 - 1 by ring, h6]
    · have hlt := abs_tilePoint_lt hr.isStrandRamp hT' ⟨h2, hs'I.2⟩
      exact hsame (Mosaic.eq_of_latticePoint e' (by linarith [hle.1, hlt.1])
        (by linarith [hle.2, hlt.2]))
  · have hlt := abs_tilePoint_lt hr.isStrandRamp hT ⟨h1, hsI.2⟩
    exact hsame (Mosaic.eq_of_latticePoint e' (by linarith [hle'.1, hlt.1])
      (by linarith [hle'.2, hlt.2]))

/-- The curve of a cycle is immersed. -/
theorem deriv_rounded_ne_zero (hr : IsRamp r) (t : ℝ) : deriv (C.rounded r) t ≠ 0 := by
  refine deriv_cornerPath_ne_zero hr (fun k a b hab he => ?_) t
  have h1 := C.step (k - 1)
  rw [sub_add_cancel] at h1
  have h2 := C.step k
  have h3 := C.no_backtrack (k - 1)
  rw [show k - 1 + 2 = k + 1 by ring] at h3
  simp only [Function.comp_apply, ← latticePoint_sub] at he
  simp only [latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at he
  obtain ⟨x, hx⟩ : ∃ x, C.point k - C.point (k - 1) = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, C.point (k + 1) - C.point k = y := ⟨_, rfl⟩
  have hne : x + y ≠ 0 := fun h0 => h3 <| by
    rw [← sub_eq_zero, ← h0, ← hx, ← hy]; abel
  rw [hx] at h1 he
  rw [hy] at h2 he
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp at hne he <;> linarith

/-- The curve keeps to open cells except at the middles of edges, so it never meets a point with
two half integral coordinates. -/
theorem rounded_ne_centre (hr : IsRamp r) (t : ℝ) {c : ℤ × ℤ} (hc₁ : Odd c.1) (hc₂ : Odd c.2) :
    (2 : ℝ) • C.rounded r t ≠ latticePoint c := fun e => by
  rw [C.rounded_eq_round hr] at e
  set k := round t
  obtain ⟨T, hT, -⟩ := exists_partner_eq_some (C.entry_ne_leave k)
  obtain ⟨m, hm⟩ := hc₁
  obtain ⟨l, hl⟩ := hc₂
  simp only [latticePoint, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, hm, hl] at e
  rcases (sub_round_mem t).1.eq_or_lt with h1 | h1
  · rw [← h1, tilePoint_start hr.isStrandRamp] at e
    simp only [Side.dir, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, C.vec_entry, Prod.fst_sub,
      Prod.snd_sub] at e
    have h2 := C.step (k - 1)
    rw [sub_add_cancel] at h2
    simp only [IsStep, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h2
    have e1 : (C.point k).1 + (C.point (k - 1)).1 = 2 * m + 1 := by
      rw [← Int.cast_inj (α := ℝ)]; push_cast; push_cast at e; linarith [e.1]
    have e2 : (C.point k).2 + (C.point (k - 1)).2 = 2 * l + 1 := by
      rw [← Int.cast_inj (α := ℝ)]; push_cast; push_cast at e; linarith [e.2]
    omega
  · obtain ⟨hl1, -⟩ := abs_tilePoint_lt hr.isStrandRamp hT ⟨h1, (sub_round_mem t).2⟩
    push_cast at e
    have hb := abs_lt.1 hl1
    have u : ((C.point k).1 : ℝ) < m + 1 := by linarith [e.1, hb.1]
    have l' : (m : ℝ) < (C.point k).1 := by linarith [e.1, hb.2]
    have u' : (C.point k).1 < m + 1 := by exact_mod_cast u
    have l'' : m < (C.point k).1 := by exact_mod_cast l'
    omega

/-- The angles along a cycle, with period one. -/
def angles (r : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := scale n • C.rounded r (C.length * t)

/-- The angles are smooth. -/
lemma contDiff_angles (hr : IsRamp r) : ContDiff ℝ ∞ (C.angles r) :=
  ((contDiff_cornerPath_curve hr _).comp (contDiff_const.mul contDiff_id)).const_smul _

/-- The angles repeat after one unit of time. -/
lemma periodic_angles (hn : n ≠ 0) (t : ℝ) :
    angleMap 1 (C.angles r (t + 1)) = angleMap 1 (C.angles r t) :=
  (angleMap_scale_eq_iff hn).2 ⟨C.shift, C.shift_cong, by
    rw [mul_add, mul_one, C.rounded_add_length]⟩

/-- The angles along a cycle are injective modulo the periods. -/
lemma angles_injective (hn : n ≠ 0) (hr : IsRamp r) {s t : ℝ}
    (h : angleMap 1 (C.angles r s) = angleMap 1 (C.angles r t)) : ∃ q : ℤ, t = s + q := by
  obtain ⟨v, hv, e⟩ := (angleMap_scale_eq_iff hn).1 h.symm
  obtain ⟨q, hq⟩ := C.rounded_injective hr hv e
  refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.2 C.length_pos.ne' : (C.length : ℝ) ≠ 0) ?_⟩
  rw [hq]; ring

/-- The angles along a cycle are immersed. -/
lemma deriv_angles_ne_zero (hn : n ≠ 0) (hr : IsRamp r) (t : ℝ) :
    deriv (C.angles r) t ≠ 0 := by
  have hl : (C.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.length_pos.ne'
  have hd : HasDerivAt (C.angles r) (scale n • (C.length : ℝ) • deriv (C.rounded r)
      (C.length * t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (C.length : ℝ) * x) C.length t := by
      simpa using (hasDerivAt_id t).const_mul (C.length : ℝ)
    exact (((contDiff_cornerPath_curve hr _).differentiable (by simp)
      ((C.length : ℝ) * t)).hasDerivAt.scomp t h1).const_smul (scale n)
  rw [hd.deriv]
  refine smul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) ?_)
    (smul_ne_zero hl (C.deriv_rounded_ne_zero hr _))
  exact_mod_cast hn

/-- The angles along a cycle at a constant height form a link in angle coordinates. -/
lemma isAngleLink (hn : n ≠ 0) (hr : IsRamp r) :
    IsAngleLink (fun _ : Fin 1 => C.angles r) fun _ _ => (1 / 2 : ℝ) :=
  ⟨fun _ => C.contDiff_angles hr, fun _ => contDiff_const, fun _ _ => by norm_num,
    fun _ t => C.periodic_angles hn t, fun _ _ => rfl,
    fun i j s t h _ => ⟨Subsingleton.elim i j, C.angles_injective hn hr h⟩,
    fun _ t => C.deriv_angles_ne_zero hn hr t⟩

/-- For an odd side the curve of a cycle avoids the puncture. -/
lemma angles_mem_punctured (hn : Odd n) (hr : IsRamp r) (t : ℝ) :
    angleMap 1 (C.angles r t) ∈ punctured := fun he => by
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hp : puncture = angleMap 1 (scale n • ((n / 2, n / 2) : ℝ × ℝ)) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have : scale n * ((n : ℝ) / 2) = π := by simp only [scale]; field_simp
    simp [puncture, angleMap, this]
  rw [hp] at he
  obtain ⟨v, -, e⟩ := (angleMap_scale_eq_iff hn0).1 he
  have ho : ∀ a : ℤ, Odd ((n : ℤ) + 2 * a) := fun a =>
    Int.odd_add.2 (iff_of_true (by exact_mod_cast hn) (even_two_mul a))
  refine C.rounded_ne_centre hr (C.length * t)
    (c := (punctureCell n + (v + v))) ?_ ?_ ?_
  · simpa [punctureCell, two_mul] using ho v.1
  · simpa [punctureCell, two_mul] using ho v.2
  · rw [e]
    simp [latticePoint, punctureCell, Prod.ext_iff]
    constructor <;> ring

/-- The simple closed curve of the torus along a cycle. -/
def torusCurve (hn : n ≠ 0) (hr : IsRamp r) : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus where
  toFun t := angleMap 1 (C.angles r t)
  contMDiff_toFun := (contMDiff_angleMap 1).comp (C.contDiff_angles hr).contMDiff
  periodic t := C.periodic_angles hn t
  injective_mod _ _ h := C.angles_injective hn hr h
  immersion t h0 := C.deriv_angles_ne_zero hn hr t <| by
    rw [show (fun u => angleMap 1 (C.angles r u)) = angleMap 1 ∘ C.angles r from rfl,
      mfderiv_comp t ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
        ((C.contDiff_angles hr).differentiable (by simp) t).mdifferentiableAt] at h0
    have h1 : differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (C.angles r t)
        (fderiv ℝ (C.angles r) t 1) = 0 := by
      refine Eq.trans ?_ h0
      rw [← mfderiv_eq_fderiv]
      rfl
    rw [differential_angleMap_eq, fderiv_apply_one_eq_deriv] at h1
    exact (differential_angleMap_bijective _).injective (h1.trans (map_zero _).symm)

/-- The simple closed curve of the punctured torus along a cycle. -/
def puncturedCurve (hn : Odd n) (hr : IsRamp r) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (C.torusCurve (fun h => by simp [h] at hn) hr)
    fun t => C.angles_mem_punctured hn hr t

/-- The angles of a point of the curve. -/
lemma coe_puncturedCurve (hn : Odd n) (hr : IsRamp r) (t : ℝ) :
    (C.puncturedCurve hn hr t : Torus) = angleMap 1 (C.angles r t) := rfl

end Cycle

end Canon.Skein.Torus.Lattice
