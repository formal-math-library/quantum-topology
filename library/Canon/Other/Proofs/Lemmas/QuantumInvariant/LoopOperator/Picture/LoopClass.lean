import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.LoopSpace
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop

/-!
# The free homotopy classes of the loops of the picture

For each hole a loop at the point below the origin runs out just after the hole on one side,
round beyond it and back on the other side. These loops generate the fundamental group of the
handlebody, and a loop of the picture represents the inverse of their product over the holes it
passes beyond, in the order in which it meets them.

## Main results

* `Canon.LoopOperator.closure_range_generator`: the generators;
* `Canon.LoopOperator.loopRepresents_loopLink`: the classes of the loops.
-/

noncomputable section

open Finset
open scoped Manifold ContDiff Real unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.LoopOperator

open BraidSchedule DiscPolar Picture

variable {g k : ℕ}

namespace Picture

/-- The distance to the real axis along a ray, cut off at the reach of a hole. -/
def axisLane (e : Fin g) (t : ℝ) : ℝ :=
  axisDepth g / max (Real.sin (2 * π * t)) (axisDepth g / reach e)

/-- The radius of the standard excursion beyond a hole: out to the axis, on beyond the hole, back
to the axis and in. -/
def archRadius (e : Fin g) (t : ℝ) : ℝ :=
  pulse (cut e (3 / 2)) (cut e (147 / 100)) (cut e (-(147 / 100))) (cut e (-(3 / 2))) t *
      axisLane e t +
    pulse (cut e (147 / 100)) (cut e (29 / 20)) (cut e (-(29 / 20))) (cut e (-(147 / 100))) t *
      (reach e - axisLane e t)

lemma reach_pos (e : Fin g) : 0 < reach e := by
  have := (holeDistance_mem e.rev).1
  rw [reach]; linarith

lemma axisLane_mem (e : Fin g) (t : ℝ) : axisLane e t ∈ Set.Ioc 0 (reach e) := by
  have hD := axisDepth_pos g
  have hR := reach_pos e
  have hmax : 0 < max (Real.sin (2 * π * t)) (axisDepth g / reach e) :=
    (div_pos hD hR).trans_le (le_max_right _ _)
  refine ⟨div_pos hD hmax, ?_⟩
  rw [axisLane, div_le_iff₀ hmax, ← div_le_iff₀' hR]
  exact le_max_right _ _

lemma continuous_axisLane (e : Fin g) : Continuous (axisLane e) :=
  continuous_const.div (by fun_prop) fun _ =>
    ((div_pos (axisDepth_pos g) (reach_pos e)).trans_le (le_max_right _ _)).ne'

lemma continuous_archRadius (e : Fin g) : Continuous (archRadius e) := by
  have := continuous_axisLane e
  unfold archRadius
  fun_prop

/-- The order of the times of an excursion. -/
lemma cut_chain (e : Fin g) : cut e (3 / 2) < cut e (147 / 100) ∧
    cut e (147 / 100) < cut e (29 / 20) ∧ cut e (29 / 20) < cut e (-(29 / 20)) ∧
    cut e (-(29 / 20)) < cut e (-(147 / 100)) ∧ cut e (-(147 / 100)) < cut e (-(3 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact cut_lt_cut e (by norm_num)

lemma archRadius_eq_zero {e : Fin g} {t : ℝ}
    (ht : t ≤ cut e (3 / 2) ∨ cut e (-(3 / 2)) ≤ t) : archRadius e t = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cut_chain e
  rw [archRadius, pulse_eq_zero h1 (by linarith) h5 _ ht,
    pulse_eq_zero h2 h3.le h4 _ (ht.imp (fun h => by linarith) fun h => by linarith)]
  simp

lemma archRadius_mem (e : Fin g) (t : ℝ) : archRadius e t ∈ Set.Icc 0 (reach e) ∧
    (t ∈ Set.Icc (cut e (29 / 20)) (cut e (-(29 / 20))) → archRadius e t = reach e) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cut_chain e
  obtain ⟨hm0, hm1⟩ := axisLane_mem e t
  obtain ⟨hP0, hP1⟩ := pulse_mem h1 (by linarith : cut e (147 / 100) ≤ _) h5 t
  obtain ⟨hQ0, hQ1⟩ := pulse_mem h2 h3.le h4 t
  refine ⟨?_, fun ht => ?_⟩
  · rw [archRadius]
    by_cases ht : t ∈ Set.Icc (cut e (147 / 100)) (cut e (-(147 / 100)))
    · rw [pulse_eq_one h1 ht h5, one_mul]
      constructor <;> nlinarith
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rw [pulse_eq_zero h2 h3.le h4 _ (ht.imp le_of_lt le_of_lt), zero_mul, add_zero]
      constructor <;> nlinarith
  · rw [archRadius, pulse_eq_one h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩ h5,
      pulse_eq_one h2 ht h4]
    ring

/-- Standard excursions beyond some holes keep their sides. -/
lemma near_sum_archRadius (S : Finset (Fin g)) (t : ℝ) :
    Near S t (∑ e ∈ S, archRadius e t) := by
  rw [← zero_add (∑ e ∈ S, archRadius e t)]
  refine near_add_sum ⟨le_rfl, by norm_num⟩ _ (fun e _ ht => archRadius_eq_zero ?_) fun e _ _ => ?_
  · rcases le_or_gt t (cut e (3 / 2)) with h | h
    exacts [.inl h, .inr (not_lt.1 fun h' => ht ⟨h, h'⟩)]
  · rw [zero_add]
    refine ⟨(archRadius_mem e t).1, fun hm => ?_⟩
    rw [(archRadius_mem e t).2 hm, reach]
    linarith

/-- A point of space in polar coordinates about the axis. -/
def spacePoint (g : ℕ) (r t z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t) - axisDepth g, z]

lemma spacePoint_mem {r t z : ℝ} (h : polar g r t ∈ interior (discWithHoles g))
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) : spacePoint g r t z ∈ standardHandlebodyUnion [g] := by
  rw [mem_standardHandlebodyUnion_singleton]
  simpa [spacePoint, spaceToPlaneTimesLine, polar] using And.intro h hz

lemma spacePoint_fract (r t z : ℝ) : spacePoint g r (Int.fract t) z = spacePoint g r t z := by
  simp only [spacePoint, Int.fract, mul_sub, mul_comm (2 * π) (⌊t⌋ : ℝ),
    Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma continuous_spacePoint {X : Type*} [TopologicalSpace X] {r t z : X → ℝ} (hr : Continuous r)
    (ht : Continuous t) (hz : Continuous z) :
    Continuous fun x => spacePoint g (r x) (t x) (z x) := by
  unfold spacePoint; fun_prop

/-- The standard loop beyond some holes at a time. -/
def archPoint (S : Finset (Fin g)) (t : ℝ) : standardHandlebodyUnion [g] :=
  ⟨spacePoint g (∑ e ∈ S, archRadius e t) t (1 / 2),
    spacePoint_mem (near_sum_archRadius S t).mem (by norm_num)⟩

lemma continuous_archPoint (S : Finset (Fin g)) : Continuous (archPoint S) :=
  (continuous_spacePoint (continuous_finsetSum _ fun e _ => continuous_archRadius e)
    continuous_id continuous_const).subtype_mk _

lemma archPoint_eq_mark {S : Finset (Fin g)} {t : ℝ}
    (h : ∑ e ∈ S, archRadius e t = 0) : archPoint S t = HandlebodyGates.mark g 0 := by
  refine Subtype.ext ?_
  show spacePoint g _ t (1 / 2) = !₂[(0 : ℝ), -(3 * (g : ℝ) + 3 / 2), 1 / 2]
  rw [h]
  simp [spacePoint, axisDepth]

lemma sum_archRadius_eq_zero (S : Finset (Fin g)) {t : ℝ}
    (ht : ∀ e ∈ S, t ≤ cut e (3 / 2) ∨ cut e (-(3 / 2)) ≤ t) :
    ∑ e ∈ S, archRadius e t = 0 :=
  Finset.sum_eq_zero fun e he => archRadius_eq_zero (ht e he)

/-- The standard loop beyond some holes. -/
def archPath (S : Finset (Fin g)) :
    Path (HandlebodyGates.mark g 0) (HandlebodyGates.mark g 0) where
  toFun t := archPoint S t
  continuous_toFun := (continuous_archPoint S).comp continuous_subtype_val
  source' := archPoint_eq_mark (sum_archRadius_eq_zero S fun e _ =>
    .inl (cut_mem e _).1.le)
  target' := archPoint_eq_mark (sum_archRadius_eq_zero S fun e _ =>
    .inr ((cut_mem e _).2.trans (by norm_num)).le)

/-- The class of the standard loop. -/
def archClass (S : Finset (Fin g)) :
    FundamentalGroup (standardHandlebodyUnion [g]) (HandlebodyGates.mark g 0) :=
  FundamentalGroup.fromPath (mk (archPath S))

lemma archClass_empty : archClass (∅ : Finset (Fin g)) = 1 := by
  have : archPath (∅ : Finset (Fin g)) = Path.refl (HandlebodyGates.mark g 0) :=
    Path.ext (funext fun t => archPoint_eq_mark Finset.sum_empty)
  rw [archClass, this]
  rfl

/-- A hole beyond all others comes last. -/
lemma archClass_insert {S : Finset (Fin g)} {e : Fin g} (h : ∀ e' ∈ S, e' < e) :
    archClass (insert e S) = archClass {e} * archClass S := by
  have he : e ∉ S := fun he => lt_irrefl e (h e he)
  set b := cut e (3 / 2)
  have hb := cut_mem e (3 / 2)
  let φ : I → I := fun t => ⟨min (2 * (t : ℝ)) b + max (2 * (t : ℝ) - 1 - b) 0, by
    obtain ⟨h0, h1⟩ := t.2
    constructor
    · exact add_nonneg (le_min (by linarith) hb.1.le) (le_max_right _ _)
    · rcases le_total (2 * (t : ℝ) - 1 - b) 0 with hc | hc
      · rw [max_eq_right hc]; linarith [min_le_right (2 * (t : ℝ)) b, hb.2]
      · rw [max_eq_left hc]; linarith [min_le_right (2 * (t : ℝ)) b]⟩
  have hφ : Continuous φ := by fun_prop
  have h0 : φ 0 = 0 := Subtype.ext (by
    simp only [φ, Set.Icc.coe_zero, mul_zero, zero_sub]
    rw [min_eq_left hb.1.le, max_eq_right (by linarith [hb.1]), add_zero])
  have h1 : φ 1 = 1 := by
    refine Subtype.ext ?_
    simp only [φ, Set.Icc.coe_one]
    rw [min_eq_right (by linarith [hb.2]), max_eq_left (by linarith [hb.2])]
    ring
  have hlate : ∀ t, b ≤ t → ∑ e' ∈ S, archRadius e' t = 0 := fun t ht =>
    sum_archRadius_eq_zero S fun e' he' => .inr ((cut_le_of_lt (h e' he')).trans ht)
  have key : (archPath S).trans (archPath {e}) = (archPath (insert e S)).reparam φ hφ h0 h1 := by
    refine Path.ext (funext fun t => ?_)
    rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply]
    obtain ⟨ht0, ht1⟩ := t.2
    have hsum : ∀ u, ∑ e' ∈ insert e S, archRadius e' u =
        archRadius e u + ∑ e' ∈ S, archRadius e' u := fun u => Finset.sum_insert he
    split_ifs with ht
    · show archPoint S (2 * (t : ℝ)) = archPoint (insert e S) (φ t : ℝ)
      have e' : ((φ t : I) : ℝ) = min (2 * (t : ℝ)) b := by
        simp only [φ]
        rw [max_eq_right (by linarith [hb.1]), add_zero]
      rw [e']
      rcases le_total (2 * (t : ℝ)) b with hc | hc
      · rw [min_eq_left hc]
        refine Subtype.ext ?_
        simp [archPoint, hsum, archRadius_eq_zero (e := e) (.inl hc)]
      · rw [min_eq_right hc, archPoint_eq_mark (hlate _ hc), archPoint_eq_mark
          (by rw [hsum, hlate b le_rfl, archRadius_eq_zero (.inl le_rfl), add_zero])]
    · show archPoint {e} (2 * (t : ℝ) - 1) = archPoint (insert e S) (φ t : ℝ)
      have e' : ((φ t : I) : ℝ) = max (2 * (t : ℝ) - 1) b := by
        simp only [φ]
        rw [min_eq_right (by linarith [hb.2, not_le.1 ht])]
        rcases le_total (2 * (t : ℝ) - 1) b with hc | hc
        · rw [max_eq_right hc, max_eq_right (by linarith)]; ring
        · rw [max_eq_left hc, max_eq_left (by linarith)]; ring
      rw [e']
      rcases le_total (2 * (t : ℝ) - 1) b with hc | hc
      · rw [max_eq_right hc, archPoint_eq_mark
          (by rw [Finset.sum_singleton, archRadius_eq_zero (.inl hc)]), archPoint_eq_mark
          (by rw [hsum, hlate b le_rfl, archRadius_eq_zero (.inl le_rfl), add_zero])]
      · rw [max_eq_left hc]
        refine Subtype.ext ?_
        simp [archPoint, hsum, hlate _ hc]
  rw [FundamentalGroup.mul_def, archClass, archClass, archClass]
  show mk (archPath (insert e S)) = (mk (archPath S)).trans (mk (archPath {e}))
  rw [← Path.Homotopic.Quotient.mk_trans, key, Path.Homotopic.Quotient.eq]
  exact ⟨Path.Homotopy.reparam _ φ hφ h0 h1⟩

/-- A point in polar coordinates at a ray of a window is in a slit piece if it is on that side,
except on the part of the axis under the hole. -/
lemma spacePoint_mem_piece {ε r u : ℝ} (hε : ε ≠ 0) (e : Fin g) (hu : |u| ≤ 3 / 2)
    (hside : 0 ≤ ε * (r * Real.sin (2 * π * cut e u) - axisDepth g))
    (hoff : r * Real.sin (2 * π * cut e u) = axisDepth g → 1 < |u|)
    (p : standardHandlebodyUnion [g]) (hp : p.1 = spacePoint g r (cut e u) (1 / 2)) :
    p ∈ HandlebodyGates.piece g ε := by
  intro i hi
  simp only [hp, spacePoint, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
  refine hside.lt_of_ne fun h0 => ?_
  have hy : r * Real.sin (2 * π * cut e u) = axisDepth g :=
    sub_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left hε)
  obtain ⟨hc, hs⟩ := cos_sin_sectorTime g (holeCentre e + u)
  have hD := axisDepth_pos g
  set v := √((holeCentre e + u) ^ 2 + axisDepth g ^ 2)
  have hv : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hr : r = v := by
    rw [cut, hs] at hy
    field_simp at hy
    linarith
  have hX : r * Real.cos (2 * π * cut e u) = holeCentre e + u := by
    rw [cut, hc, hr]; field_simp
  rw [hX, holeCentre] at hi
  have h1 := hoff hy
  obtain ⟨hi1, hi2⟩ := abs_le.1 hi
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  rcases lt_trichotomy (i : ℕ) e.rev with hlt | heq | hlt
  · have : ((i : ℕ) : ℝ) + 1 ≤ (e.rev : ℕ) := by exact_mod_cast hlt
    linarith
  · rw [heq] at hi1 hi2
    rcases lt_abs.1 h1 with h | h <;> linarith
  · have : ((e.rev : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
    linarith

/-- The ray at most `147/100` after the centre of a hole meets the axis within the reach. -/
lemma sqrt_le_reach (e : Fin g) {u : ℝ} (hu : u ∈ Set.Icc (-(147 / 100)) (147 / 100 : ℝ)) :
    √((holeCentre e + u) ^ 2 + axisDepth g ^ 2) ≤ reach e := by
  obtain ⟨hc3, hc⟩ := hole_bounds e.rev
  have hd : holeDistance g e.rev ^ 2 = (3 * ((e.rev : ℝ) + 1)) ^ 2 + axisDepth g ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ holeDistance g e.rev := Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff, reach, holeCentre]
  refine ⟨by linarith, ?_⟩
  have hD : 3 * ((e.rev : ℝ) + 1) + 3 / 2 ≤ axisDepth g := by rw [axisDepth]; linarith
  set c := 3 * ((e.rev : ℝ) + 1)
  have hd2 : 294 / 210 * c + 51 / 100 ≤ holeDistance g e.rev := by
    refine abs_le_of_sq_le_sq' ?_ hd0 |>.2
    rw [hd]
    nlinarith [pow_le_pow_left₀ (by linarith) hD 2]
  nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left hu.2 (by linarith : (0 : ℝ) ≤ c),
    mul_nonneg (sub_nonneg.2 hu.2) (by linarith [hu.1] : (0 : ℝ) ≤ u + 147 / 100)]

end Picture

open Picture

/-- The generator of a hole: the inverse of the standard loop beyond it. -/
def generator (e : Fin g) :
    FundamentalGroup (standardHandlebodyUnion [g]) (HandlebodyGates.mark g 0) :=
  (archClass {e})⁻¹

/-- A standard loop runs below the holes to the strip after its hole, above them to the strip
before it, and below them back. -/
lemma exists_archClass_eq (i : Fin g) :
    ∃ (q q' : standardHandlebodyUnion [g]) (u : Path (HandlebodyGates.mark g 0) q)
      (v : Path q q') (w : Path q' (HandlebodyGates.mark g 0)),
      q ∈ HandlebodyGates.strip g i.succ ∧ q' ∈ HandlebodyGates.strip g i.castSucc ∧
        Set.range u ⊆ HandlebodyGates.piece g (-1) ∧ Set.range v ⊆ HandlebodyGates.piece g 1 ∧
        Set.range w ⊆ HandlebodyGates.piece g (-1) ∧
        archClass ({i.rev} : Finset (Fin g)) =
          FundamentalGroup.fromPath (mk ((u.trans v).trans w)) := by
  set e := i.rev
  obtain ⟨h1, h2, h3, h4, h5⟩ := cut_chain e
  set γ := archPath ({e} : Finset (Fin g))
  let M : I := ⟨cut e (147 / 100), (cut_mem e _).1.le, by linarith [(cut_mem e (147 / 100)).2]⟩
  let M' : I := ⟨cut e (-(147 / 100)), (cut_mem e _).1.le,
    by linarith [(cut_mem e (-(147 / 100))).2]⟩
  have hMM : M ≤ M' :=
    show cut e (147 / 100) ≤ cut e (-(147 / 100)) from cut_le_cut e (by norm_num)
  have hval : ∀ t : I, (γ t).1 = spacePoint g (archRadius e t) t (1 / 2) := fun t => by
    show (archPoint {e} t).1 = _
    simp [archPoint]
  have hray : ∀ u : ℝ, |u| ≤ 3 / 2 → axisLane e (cut e u) *
      Real.sin (2 * π * cut e u) ≤ axisDepth g ∧ (|u| ≤ 147 / 100 →
      axisLane e (cut e u) * Real.sin (2 * π * cut e u) = axisDepth g) := fun u _ => by
    have hD := axisDepth_pos g
    obtain ⟨-, hs⟩ := cos_sin_sectorTime g (holeCentre e + u)
    have hs0 : 0 < Real.sin (2 * π * cut e u) := by
      rw [cut, hs]; exact div_pos hD (Real.sqrt_pos.2 (by positivity))
    refine ⟨?_, fun hu => ?_⟩
    · rw [axisLane, div_mul_eq_mul_div,
        div_le_iff₀ (hs0.trans_le (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
    · rw [axisLane, max_eq_left, div_mul_cancel₀ _ hs0.ne']
      rw [cut, hs]
      exact div_le_div_of_nonneg_left hD.le (Real.sqrt_pos.2 (by positivity))
        (sqrt_le_reach e (abs_le.1 hu))
  have hlow : ∀ t : I, (t : ℝ) ≤ M ∨ (M' : ℝ) ≤ t → γ t ∈ HandlebodyGates.piece g (-1) := by
    intro t ht
    by_cases hout : (t : ℝ) ≤ cut e (3 / 2) ∨ cut e (-(3 / 2)) ≤ t
    · intro i hi
      rw [hval, archRadius_eq_zero hout] at hi ⊢
      simp [spacePoint, axisDepth_pos]
    · simp only [not_or, not_le] at hout
      obtain ⟨u, hu, hut⟩ := exists_cut_eq (e := e) ⟨hout.1.le, hout.2.le⟩
      have hu' : |u| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
      have h147 : 147 / 100 ≤ |u| := by
        rcases ht with ht | ht
        · refine le_trans ?_ (le_abs_self u)
          by_contra hc
          have := cut_lt_cut e (not_le.1 hc)
          simp only [M] at ht
          linarith
        · refine le_trans ?_ (neg_le_abs u)
          by_contra hc
          have := cut_lt_cut e (show -(147 / 100) < u by linarith [not_le.1 hc])
          simp only [M'] at ht
          linarith
      refine spacePoint_mem_piece (r := archRadius e t) (by norm_num) e hu' ?_
        (fun _ => by linarith) (γ t) (by rw [hval, hut])
      have hP := pulse_mem h1 (by linarith : cut e (147 / 100) ≤ _) h5 (t : ℝ)
      rw [archRadius, pulse_eq_zero h2 h3.le h4 _ ht, zero_mul, add_zero, ← hut]
      rw [← hut] at hP
      have := (hray u hu').1
      have hm := (axisLane_mem e (cut e u)).1
      rcases le_or_gt 0 (Real.sin (2 * π * cut e u)) with hs | hs <;>
        nlinarith [hP.1, hP.2, axisDepth_pos g, mul_pos hm hm]
  have hup : ∀ t : I, M ≤ t → t ≤ M' → γ t ∈ HandlebodyGates.piece g 1 := by
    intro t ht ht'
    have ht₁ : cut e (147 / 100) ≤ (t : ℝ) := ht
    have ht₂ : (t : ℝ) ≤ cut e (-(147 / 100)) := ht'
    obtain ⟨u, hu, hut⟩ := exists_cut_eq (e := e) ⟨ht₁, ht₂⟩
    have hu' : |u| ≤ 147 / 100 := abs_le.2 ⟨hu.1, hu.2⟩
    obtain ⟨-, hs⟩ := cos_sin_sectorTime g (holeCentre e + u)
    have hD := axisDepth_pos g
    set v := √((holeCentre e + u) ^ 2 + axisDepth g ^ 2) with hv
    have hv0 : 0 < v := Real.sqrt_pos.2 (by positivity)
    have hs' : Real.sin (2 * π * cut e u) = axisDepth g / v := hs
    have hlane := (hray u (by linarith)).2 hu'
    obtain ⟨hm0, hm1⟩ := axisLane_mem e (cut e u)
    obtain ⟨hQ0, -⟩ := pulse_mem h2 h3.le h4 (t : ℝ)
    have hr : archRadius e t = axisLane e t + pulse (cut e (147 / 100)) (cut e (29 / 20))
        (cut e (-(29 / 20))) (cut e (-(147 / 100))) t * (reach e - axisLane e t) := by
      rw [archRadius, pulse_eq_one h1 ⟨ht₁, ht₂⟩ h5, one_mul]
    refine spacePoint_mem_piece (r := archRadius e t) (u := u) one_ne_zero e (by linarith) ?_
      (fun hy => ?_) (γ t) (by rw [hval, hut])
    · rw [one_mul, sub_nonneg, ← hlane, hr, hut]
      have : 0 ≤ Real.sin (2 * π * cut e u) := by rw [hs']; positivity
      rw [hut] at this
      have : axisLane e (t : ℝ) ≤ reach e := hut ▸ hm1
      nlinarith [mul_nonneg hQ0 (sub_nonneg.2 this)]
    · by_contra hu1
      have hu2 := abs_le.1 (not_lt.1 hu1)
      have hmid : (t : ℝ) ∈ Set.Icc (cut e (29 / 20)) (cut e (-(29 / 20))) :=
        hut ▸ ⟨cut_le_cut e (by linarith), cut_le_cut e (by linarith)⟩
      rw [(archRadius_mem e t).2 hmid, hs', mul_div_assoc', div_eq_iff hv0.ne',
        mul_comm (axisDepth g)] at hy
      have hvR : reach e = v := mul_right_cancel₀ hD.ne' hy
      obtain ⟨hc3, -⟩ := hole_bounds e.rev
      have hd : holeDistance g e.rev ^ 2 = (3 * ((e.rev : ℝ) + 1)) ^ 2 + axisDepth g ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hd0 : 0 ≤ holeDistance g e.rev := Real.sqrt_nonneg _
      have hvle : v ≤ holeDistance g e.rev + 1 := by
        rw [hv, Real.sqrt_le_iff, holeCentre]
        refine ⟨by linarith, ?_⟩
        have : 3 * ((e.rev : ℝ) + 1) ≤ holeDistance g e.rev :=
          Real.le_sqrt (by positivity) (by positivity) |>.2 (by nlinarith)
        nlinarith
      rw [reach] at hvR
      linarith
  have hstrip : ∀ (t : I) (j : Fin (g + 1)) (u : ℝ), |u| = 147 / 100 → cut e u = t →
      (∀ l : Fin g, if (l : ℕ) < j then 3 * ((l : ℝ) + 1) + 1 < holeCentre e + u
        else holeCentre e + u < 3 * ((l : ℝ) + 1) - 1) → γ t ∈ HandlebodyGates.strip g j := by
    intro t j u hu hut hj
    have hr : archRadius e t = axisLane e t := by
      have htI : (t : ℝ) ∈ Set.Icc (cut e (147 / 100)) (cut e (-(147 / 100))) :=
        hut ▸ ⟨cut_le_cut e (hu ▸ le_abs_self u),
          cut_le_cut e (by linarith [neg_abs_le u, hu.le, hu.ge])⟩
      rw [archRadius, pulse_eq_one h1 htI h5, pulse_eq_zero h2 h3.le h4 _ ?_]
      · ring
      · rcases (abs_eq (by norm_num)).1 hu with rfl | rfl
        exacts [.inl hut.ge, .inr hut.le]
    obtain ⟨hc, hs⟩ := cos_sin_sectorTime g (holeCentre e + u)
    have hlane := (hray u (by linarith)).2 hu.le
    have hX : archRadius e t * Real.cos (2 * π * t) = holeCentre e + u := by
      rw [hr, ← hut]
      rw [cut, hs] at hlane
      rw [cut, hc]
      have hv : (0 : ℝ) < √((holeCentre e + u) ^ 2 + axisDepth g ^ 2) :=
        Real.sqrt_pos.2 (by have := axisDepth_pos g; positivity)
      have e' : axisLane e (sectorTime g (holeCentre e + u)) =
          √((holeCentre e + u) ^ 2 + axisDepth g ^ 2) := by
        rw [mul_div_assoc', div_eq_iff hv.ne', mul_comm (axisDepth g)] at hlane
        exact mul_right_cancel₀ (axisDepth_pos g).ne' hlane
      rw [e', mul_div_cancel₀ _ hv.ne']
    intro l
    have := hj l
    simp only [hval, spacePoint, Matrix.cons_val_zero]
    rwa [hX]
  refine ⟨γ M, γ M', (γ.subpath 0 M).cast γ.source.symm rfl, γ.subpath M M',
    (γ.subpath M' 1).cast rfl γ.target.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hstrip M _ (147 / 100) (by norm_num) rfl fun l => ?_
    simp only [holeCentre, e, Fin.rev_rev, Fin.val_succ]
    split_ifs with hl
    · have : ((l : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 hl
      linarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast Nat.not_lt.1 hl
      linarith
  · refine hstrip M' _ (-(147 / 100)) (by norm_num) rfl fun l => ?_
    simp only [holeCentre, e, Fin.rev_rev, Fin.val_castSucc]
    split_ifs with hl
    · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hl
      linarith
    · have : ((i : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast Nat.not_lt.1 hl
      linarith
  · rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (unitInterval.nonneg' (t := M))]
    rintro _ ⟨t, ht, rfl⟩
    exact hlow t (.inl ht.2)
  · rw [Path.range_subpath_of_le _ _ _ hMM]
    rintro _ ⟨t, ht, rfl⟩
    exact hup t ht.1 ht.2
  · rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (unitInterval.le_one' (t := M'))]
    rintro _ ⟨t, ht, rfl⟩
    exact hlow t (.inr ht.1)
  · refine congrArg FundamentalGroup.fromPath ?_
    have e₁ := Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 M M'⟩
    have e₂ := Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 M' 1⟩
    rw [Path.Homotopic.Quotient.mk_trans] at e₁ e₂
    rw [← e₁, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.subpath_zero_one] at e₂
    have hcast : ∀ {x y : standardHandlebodyUnion [g]} (hx : γ 0 = x) (hy : γ 1 = y)
        (p q : Path (γ 0) (γ 1)), mk p = mk q →
        mk (p.cast hx.symm hy.symm) = mk (q.cast hx.symm hy.symm) := by
      rintro _ _ rfl rfl p q hpq
      exact hpq
    refine Eq.trans ?_ ((hcast γ.source γ.target _ _ e₂).symm.trans
      (congrArg mk (Path.ext rfl)))
    exact congrArg mk (Path.ext rfl)

/-- The generators generate the fundamental group. -/
theorem closure_range_generator : Subgroup.closure (Set.range (generator (g := g))) = ⊤ := by
  have hclosure : Subgroup.closure
      (Set.range fun i : Fin g => archClass ({i.rev} : Finset (Fin g))) = ⊤ :=
    HandlebodyGates.closure_eq_top _ exists_archClass_eq
  refine eq_top_iff.2 (hclosure.ge.trans ((Subgroup.closure_le _).2 ?_))
  rintro _ ⟨i, rfl⟩
  have : (generator i.rev)⁻¹ ∈ Subgroup.closure (Set.range (generator (g := g))) :=
    inv_mem (Subgroup.subset_closure (Set.mem_range_self _))
  simpa [generator] using this

/-- The standard loop beyond some holes is the inverse of their ordered product. -/
lemma archClass_eq (S : Finset (Fin g)) :
    archClass S = ((S.sort (· ≤ ·)).map generator).prod⁻¹ := by
  induction S using Finset.induction_on_max with
  | empty => rw [Finset.sort_empty, List.map_nil, List.prod_nil, inv_one, archClass_empty]
  | insert e S h ih =>
    have hsort : (insert e S).sort (· ≤ ·) = S.sort (· ≤ ·) ++ [e] := by
      refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ ?_ ?_
      · exact Finset.pairwise_sort _ _
      · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _,
          fun x hx y hy => ?_⟩
        rw [List.mem_singleton.1 hy]
        exact (h x ((Finset.mem_sort _).1 hx)).le
      · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun x => ?_
        · exact (Finset.sort_nodup _ _).append (List.nodup_singleton e)
            (by simpa using fun he => lt_irrefl e (h e he))
        · simp [or_comm]
    rw [archClass_insert h, ih, hsort]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_inv_rev,
      generator, inv_inv]

/-- A closed curve that runs like a loop represents the class of that loop. -/
lemma loopRepresents_of_eq {X : Type*} [TopologicalSpace X] {x : X} (f : ℝ → X) (γ : Path x x)
    (h : ∀ t : I, f t = γ t) : LoopRepresents f (FundamentalGroup.fromPath (mk γ)) := by
  have h0 : f 0 = x := (h 0).trans γ.source
  subst h0
  exact ⟨γ, Path.refl _, fun t => (h t).symm, by simp⟩

/-- A loop of the picture represents the inverse of the ordered product of the generators of the
holes beyond which it passes. -/
theorem loopRepresents_loopLink (S : Fin k → Finset (Fin g)) :
    ∃ h : (loopLink S).numComponents = k, ∀ i, LoopRepresents ((loopLink S).curve i)
      ((((S (Fin.cast h i)).sort (· ≤ ·)).map generator).prod⁻¹) := by
  have hcurve : ∀ {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (e : L = L')
      (i : Fin L.numComponents) (t : ℝ),
      L.curve i t = L'.curve (Fin.cast (congrArg FramedLink.numComponents e) i) t := by
    rintro L L' rfl i t; rfl
  have hmap := map_loopLink S 0 []
  refine ⟨congrArg FramedLink.numComponents hmap, fun i => ?_⟩
  set a : Fin k := Fin.cast (congrArg FramedLink.numComponents hmap) i
  rw [← archClass_eq]
  have hsnd : ∀ t, (loopPosition S a t).1 = (graphs S 0 []).radius (Fin.natAdd _ a) t :=
    fun t => (congrArg Prod.fst (graphs_natAdd S 0 [] a t)).symm
  have hr : Continuous fun t => (loopPosition S a t).1 := by
    simp only [hsnd]
    exact ((graphs S 0 []).contDiff_radius _).continuous
  have hnear : ∀ t, Near (S a) (Int.fract t) (loopPosition S a t).1 ∧
      (loopPosition S a t).2 = loopHeight a := fun t => by
    have h := near_loopPosition S a (t := Int.fract t) (Int.fract_fract t)
    have e : loopPosition S a (Int.fract t) = loopPosition S a t := by
      simp [loopPosition, Int.fract_fract]
    rwa [e] at h
  set R : ℝ → ℝ := (fun t => ∑ e ∈ S a, archRadius e t) ∘ Int.fract
  have hR : Continuous R :=
    ContinuousOn.comp_fract''
      (continuous_finsetSum _ fun e _ => continuous_archRadius e).continuousOn
      ((sum_archRadius_eq_zero _ fun e _ => .inl (cut_mem e _).1.le).trans
        (sum_archRadius_eq_zero _ fun e _ => .inr ((cut_mem e _).2.trans (by norm_num)).le).symm)
  have hr' : Continuous fun x : ℝ × ℝ => (loopPosition S a x.2).1 := hr.comp continuous_snd
  have hR' : Continuous fun x : ℝ × ℝ => R x.2 := hR.comp continuous_snd
  have hs : Continuous fun x : ℝ × ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    spacePoint g ((1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ)) * R x.2 +
        (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ) * (loopPosition S a x.2).1) x.2
      ((1 - (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ)) * (1 / 2) +
        (Set.projIcc (0 : ℝ) 1 zero_le_one x.1 : ℝ) * loopHeight a)
  have hF : Continuous F := continuous_spacePoint (by fun_prop) continuous_snd (by fun_prop)
  have hmem : ∀ x, F x ∈ standardHandlebodyUnion [g] := fun x => by
    have hs := (Set.projIcc (0 : ℝ) 1 zero_le_one x.1).2
    simp only [F]
    rw [← spacePoint_fract]
    refine spacePoint_mem ((near_sum_archRadius _ _).segment (hnear x.2).1 hs).mem ?_
    exact convex_Ioo (0 : ℝ) 1 ⟨by norm_num, by norm_num⟩ (loopHeight_mem a)
      (by linarith [hs.2]) hs.1 (by ring)
  let H : C(ℝ × ℝ, standardHandlebodyUnion [g]) := ⟨fun x => ⟨F x, hmem x⟩, hF.subtype_mk hmem⟩
  have hper : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
    refine Subtype.ext ?_
    show spacePoint g _ (t + 1) _ = spacePoint g _ t _
    rw [← spacePoint_fract, ← spacePoint_fract _ t]
    simp only [R, Function.comp_apply, loopPosition, Int.fract_add_one]
  have h0 : ∀ t : I, H (0, (t : ℝ)) = archPath (S a) t := fun t => by
    refine Subtype.ext ?_
    show spacePoint g _ (t : ℝ) _ = (archPoint (S a) (t : ℝ)).1
    simp only [Set.projIcc_left, sub_zero, one_mul, zero_mul, add_zero, archPoint]
    rcases t.2.2.lt_or_eq with ht | ht
    · simp only [R, Function.comp_apply, Int.fract_eq_self.2 ⟨t.2.1, ht⟩]
    · simp only [R, Function.comp_apply, ht, Int.fract_one]
      rw [sum_archRadius_eq_zero _ fun e _ => .inl (cut_mem e _).1.le,
        sum_archRadius_eq_zero _ fun e _ => .inr ((cut_mem e _).2.trans (by norm_num)).le]
  have h1 : (fun t => H (1, t)) = (loopLink S).curve i := by
    funext t
    refine Subtype.ext ?_
    show spacePoint g _ t _ = ((loopLink S).map contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv).curve i t
    refine Eq.trans ?_ (hcurve hmap i t).symm
    show _ = shift g + (graphs S 0 []).spaceCurve (Fin.natAdd _ a) t
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (graphs_natAdd S 0 [] a t)
    simp only at e₁ e₂
    simp only [BraidedGraphs.spaceCurve, e₁, e₂, (hnear t).2, shift, spacePoint, polarPoint,
      Set.projIcc_right, sub_self, zero_mul, zero_add, one_mul]
    ext l
    fin_cases l <;> simp
    ring
  rw [← h1]
  exact (loopRepresents_of_eq _ _ h0).of_homotopy hper

end Canon.LoopOperator
