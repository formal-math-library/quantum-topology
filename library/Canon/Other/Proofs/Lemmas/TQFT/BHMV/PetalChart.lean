import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Boxes round pairs of legs of flat petals

A map of the plane extends to the slab at the middle height of a handlebody, with the heights
scaled about that level. Over a hole there is such a box whose row runs up from the hole to above
the handlebody: near the bottom it crosses vertical legs just left of the hole, near the top such
legs above the handlebody, so that it turns the two bundles of legs into one row of straight
strands, and meridians of this row avoid the handlebody.

## Main results

* `Canon.BHMVPlanar.framed_image_planarLift`
* `Canon.BHMVPlanar.exists_petalBox`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPositiveEmbedding)
open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)

/-- A map of the plane on the first two coordinates, with the heights doubled about one half. -/
def slabMap (G : ℝ × ℝ → ℝ × ℝ) (p : Space) : Space :=
  !₂[(G (p 0, p 1)).1, (G (p 0, p 1)).2, 1 / 2 + 2 * p 2]

variable {G : ℝ × ℝ → ℝ × ℝ}

@[simp] lemma slabMap_zero (p : Space) : slabMap G p 0 = (G (p 0, p 1)).1 := rfl

@[simp] lemma slabMap_one (p : Space) : slabMap G p 1 = (G (p 0, p 1)).2 := rfl

@[simp] lemma slabMap_two (p : Space) : slabMap G p 2 = 1 / 2 + 2 * p 2 := rfl

/-- The two coordinates of the plane of a point of space. -/
private def planeProj : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

lemma contDiff_slabMap (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (slabMap G) := by
  have h : ContDiff ℝ ∞ fun p : Space => G (p 0, p 1) := hG.comp planeProj.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h.fst, h.snd, contDiff_const.add
    (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff)]

lemma fderiv_slabMap (hG : ContDiff ℝ ∞ G) (p v : Space) :
    fderiv ℝ (slabMap G) p v =
      !₂[(fderiv ℝ G (p 0, p 1) (v 0, v 1)).1, (fderiv ℝ G (p 0, p 1) (v 0, v 1)).2, 2 * v 2] := by
  have hd := ((contDiff_slabMap hG).differentiable (by simp) p).hasFDerivAt
  have h := (hG.differentiable (by simp) (p 0, p 1)).hasFDerivAt.comp p planeProj.hasFDerivAt
  have hi : ∀ (i : Fin 3) (D : Space →L[ℝ] ℝ), HasFDerivAt (fun z => slabMap G z i) D p →
      fderiv ℝ (slabMap G) p v i = D v := fun i D hD =>
    congrArg (fun T : Space →L[ℝ] ℝ => T v)
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd).unique hD)
  ext i
  fin_cases i
  · exact hi 0 _ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p h)
  · exact hi 1 _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p h)
  · exact hi 2 _
      (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul 2).const_add
        (1 / 2))

/-- A smooth injective map of the plane of positive determinant gives positive coordinates. -/
theorem isPositiveEmbedding_slabMap (hG : ContDiff ℝ ∞ G) (hinj : Injective G)
    (hdet : ∀ x, 0 < (fderiv ℝ G x (1, 0)).1 * (fderiv ℝ G x (0, 1)).2 -
      (fderiv ℝ G x (0, 1)).1 * (fderiv ℝ G x (1, 0)).2) :
    IsPositiveEmbedding (standardOrientation 3) (slabMap G) := by
  refine (Skein.Closure.isPositiveEmbedding_identity).comp_of_det_pos (contDiff_slabMap hG)
    (fun p q h => ?_) fun p => ?_
  · have h' : G (p 0, p 1) = G (q 0, q 1) := Prod.ext (congrArg (fun v : Space => v 0) h)
      (congrArg (fun v : Space => v 1) h)
    have h2 : slabMap G p 2 = slabMap G q 2 := congrArg (fun v : Space => v 2) h
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (hinj h')
    ext i
    fin_cases i
    exacts [e0, e1, by simpa using h2]
  · refine lt_of_lt_of_eq ?_ (congrArg (fun N => Matrix.det (Matrix.of N)) (funext₂ fun i j =>
      congrArg (fun v : Space => v i) (fderiv_slabMap hG p (EuclideanSpace.single j 1)))).symm
    rw [Matrix.det_fin_three]
    simp
    have := hdet (p 0, p 1)
    linarith

/-- Flat vertically framed points in the coordinates of a map of the plane are the flat ones over
the image. -/
theorem framed_image_planarLift (hG : ContDiff ℝ ∞ G) (T : Set (ℝ × ℝ)) :
    framed (𝓡 3) (slabMap G) '' planarLift T =
      framed (𝓡 3) (slabMap id) '' planarLift (G '' T) := by
  have key : ∀ q : Space × Space, q.1 2 = 0 → q.2 = Skein.vertical →
      framed (𝓡 3) (slabMap G) q = framed (𝓡 3) (slabMap id)
        ((!₂[(G (q.1 0, q.1 1)).1, (G (q.1 0, q.1 1)).2, 0] : Space), q.2) := by
    intro q h2 hv
    rw [framed, framed]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · ext i
      fin_cases i <;> simp [h2]
    · show mfderiv (𝓡 3) (𝓡 3) (slabMap G) q.1 q.2 =
        mfderiv (𝓡 3) (𝓡 3) (slabMap id) _ q.2
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      refine (fderiv_slabMap hG _ _).trans (Eq.trans ?_ (fderiv_slabMap contDiff_id _ _).symm)
      ext i
      fin_cases i <;> simp [hv, Skein.vertical, Prod.mk_zero_zero]
  ext z
  constructor
  · rintro ⟨q, ⟨hT, h2, hv⟩, rfl⟩
    exact ⟨((!₂[(G (q.1 0, q.1 1)).1, (G (q.1 0, q.1 1)).2, 0] : Space), q.2),
      ⟨by simpa using mem_image_of_mem G hT, by simp, hv⟩, (key q h2 hv).symm⟩
  · rintro ⟨q, ⟨⟨x, hx, e⟩, h2, hv⟩, rfl⟩
    refine ⟨((!₂[x.1, x.2, 0] : Space), q.2), ⟨by simpa using hx, by simp, hv⟩,
      (key ((!₂[x.1, x.2, 0] : Space), q.2) (by simp) hv).trans
        (congrArg (framed (𝓡 3) (slabMap id)) ?_)⟩
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [by simpa using congrArg Prod.fst e, by simpa using congrArg Prod.snd e, by simp [h2]]

/-- The place of a leg among `n`, beside its hole. -/
def legPos (n : ℕ) (i : Fin n) : ℝ := 1 / 20 + 3 / 20 * ((i : ℝ) + 1) / (n + 1)

lemma legPos_mem (n : ℕ) (i : Fin n) : legPos n i ∈ Ioo (1 / 20 : ℝ) (1 / 5) := by
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : (0 : ℝ) < 3 / 20 * ((i : ℝ) + 1) / (n + 1) := by positivity
  have h2 : 3 / 20 * ((i : ℝ) + 1) / (n + 1) < 3 / 20 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> simp only [legPos] <;> linarith

lemma legPos_strictMono (n : ℕ) : StrictMono (legPos n) := fun i j h => by
  have : (i : ℝ) < j := by exact_mod_cast (Fin.lt_def.1 h)
  simp only [legPos]
  gcongr

/-- Zero for negative arguments and the identity from `1 / 25` on. -/
private def rampFn (u : ℝ) : ℝ := u * smoothTransition (25 * u)

private lemma rampFn_le (u : ℝ) : rampFn u ≤ max u 0 := by
  rcases le_total u 0 with h | h
  · simp [rampFn, smoothTransition.zero_of_nonpos (show 25 * u ≤ 0 by linarith)]
  · exact le_max_of_le_left (mul_le_of_le_one_right h (smoothTransition.le_one _))

private lemma rampFn_eq {u : ℝ} (h : 1 / 25 ≤ u) : rampFn u = u := by
  simp [rampFn, smoothTransition.one_of_one_le (show 1 ≤ 25 * u by linarith)]

private lemma rampFn_of_nonpos {u : ℝ} (h : u ≤ 0) : rampFn u = 0 := by
  simp [rampFn, smoothTransition.zero_of_nonpos (show 25 * u ≤ 0 by linarith)]

/-- The shift of the band of a box: `-y` below, `y - Y` above, small in between. -/
private def bandShift (Y y : ℝ) : ℝ := rampFn (-y) + rampFn (y - Y)

/-- The slope of the row of a box: one below, minus one above. -/
private def rowSlope (v : ℝ) : ℝ := 1 - 2 * smoothTransition v

/-- The map of the plane of a box over a hole: the row is sheared so as to run left of the legs
in the middle and to cross them at both ends. -/
private def boxPlane (O Y ε : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (O - ε * arctan p.2 + bandShift Y (h p.1 - rowSlope (h p.1) * (ε * arctan p.2)),
    h p.1 - rowSlope (h p.1) * (ε * arctan p.2))

/-- A point of a box near a leg: below, the row is at the height of the leg, and so above. -/
private lemma eq_of_boxPlane_fst {Y ε v s O l : ℝ} (hY : 4 ≤ Y) (hd : |ε * arctan s| ≤ 1 / 250)
    (hl : 1 / 20 ≤ l)
    (hx : O - ε * arctan s + bandShift Y (v - rowSlope v * (ε * arctan s)) = O + l) :
    (v = -l ∧ v - rowSlope v * (ε * arctan s) = -l - ε * arctan s) ∨
      (v = Y + l ∧ v - rowSlope v * (ε * arctan s) = Y + l + ε * arctan s) := by
  set d := ε * arctan s
  set y := v - rowSlope v * d with hy
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  have hσ : |rowSlope v * d| ≤ 1 / 250 := by
    have h0 := smoothTransition.nonneg v
    have h1 := smoothTransition.le_one v
    have hσ1 : |rowSlope v| ≤ 1 := abs_le.2 ⟨by simp only [rowSlope]; linarith,
      by simp only [rowSlope]; linarith⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ1).trans hd
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 hσ
  rcases le_total y (Y / 2) with h | h
  · have hB : rampFn (y - Y) = 0 := rampFn_of_nonpos (by linarith)
    have hy' : y ≤ -(1 / 25) := by
      by_contra hc
      have := (rampFn_le (-y)).trans (max_le (le_of_lt (by linarith [not_le.1 hc])) (by norm_num :
        (0 : ℝ) ≤ 1 / 25))
      rw [bandShift, hB] at hx
      linarith
    rw [bandShift, hB, rampFn_eq (by linarith)] at hx
    have hs : rowSlope v = 1 := by
      rw [rowSlope, smoothTransition.zero_of_nonpos (by linarith)]; ring
    rw [hs] at hy
    exact .inl ⟨by linarith, by linarith⟩
  · have hB : rampFn (-y) = 0 := rampFn_of_nonpos (by linarith)
    have hy' : Y + 1 / 25 ≤ y := by
      by_contra hc
      have := (rampFn_le (y - Y)).trans
        (max_le (le_of_lt (by linarith [not_le.1 hc])) (by norm_num : (0 : ℝ) ≤ 1 / 25))
      rw [bandShift, hB] at hx
      linarith
    rw [bandShift, hB, rampFn_eq (by linarith)] at hx
    have hs : rowSlope v = -1 := by
      rw [rowSlope, smoothTransition.one_of_one_le (by linarith)]; ring
    rw [hs] at hy
    exact .inr ⟨by linarith, by linarith⟩

/-- A box over a hole centred at `O + 5 / 4`: a positive chart of the plane whose outer ends lie
in the hole or above, with, for all `a` and `b`, a row of positions for `a` legs near the bottom and
`b` near the top, which a point of the closed box meets only in its own strand. -/
theorem exists_petalBox (O : ℝ) {Y : ℝ} (hY : 4 ≤ Y) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (ε : ℝ),
      0 < ε ∧ ε ≤ 1 / 500 ∧ ContDiff ℝ ∞ G ∧ Injective G ∧
      (∀ p, 0 < (fderiv ℝ G p (1, 0)).1 * (fderiv ℝ G p (0, 1)).2 -
        (fderiv ℝ G p (0, 1)).1 * (fderiv ℝ G p (1, 0)).2) ∧
      (∀ p, |p.1| ≤ 1 → (G p).1 ∈ Ioo (O - 1 / 100) (O + 5 / 8) ∧
        (G p).2 ∈ Ioo (-(5 / 8)) (Y + 5 / 8)) ∧
      (∀ p, 1 / 20 ≤ (G p).1 - O → (G p).2 < 0 ∨ Y < (G p).2) ∧
      (∀ p, 1 / 2 ≤ |p.1| → |p.1| ≤ 1 →
        ((G p).1 - (O + 5 / 4)) ^ 2 + (G p).2 ^ 2 < 1 ∨ Y < (G p).2) ∧
      ∀ a b : ℕ, ∃ x : Fin a ⊕ Fin b → ℝ,
        (∀ w, |x w| < 1 / 16) ∧
        (∀ i i', (x (.inl i) < x (.inl i') ↔ i' < i)) ∧
        (∀ i j, x (.inl i) < x (.inr j)) ∧
        (∀ j j', (x (.inr j) < x (.inr j') ↔ j < j')) ∧
        (∀ i s, G (x (.inl i), s) = (O + legPos a i, -legPos a i - ε * arctan s)) ∧
        (∀ j s, G (x (.inr j), s) = (O + legPos b j, Y + legPos b j + ε * arctan s)) ∧
        (∀ i p, (G p).1 = O + legPos a i → (G p).2 < Y / 2 → p.1 = x (.inl i)) ∧
        ∀ j p, (G p).1 = O + legPos b j → Y / 2 ≤ (G p).2 → p.1 = x (.inr j) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  have hder : ∀ v, |deriv smoothTransition v| ≤ M := fun v => by
    by_cases hv : v ∈ Icc (-1 : ℝ) 2
    · exact hM v hv
    rw [mem_Icc, not_and_or] at hv
    suffices deriv smoothTransition v = 0 by rw [this, abs_zero]; exact hM0
    rcases hv with hv | hv
    · have e : smoothTransition =ᶠ[nhds v] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show v < 0 by linarith)] with u hu
        exact smoothTransition.zero_of_nonpos hu.le
      rw [e.deriv_eq, deriv_const]
    · have e : smoothTransition =ᶠ[nhds v] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show 1 < v by linarith)] with u hu
        exact smoothTransition.one_of_one_le hu.le
      rw [e.deriv_eq, deriv_const]
  set ε : ℝ := min (1 / 500) (1 / (4 * (M + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 500 := min_le_left _ _
  have hd : ∀ s, |ε * arctan s| ≤ 1 / 250 := fun s => by
    have : |arctan s| ≤ 2 := abs_le.2 ⟨by linarith [neg_pi_div_two_lt_arctan s, pi_le_four],
      by linarith [arctan_lt_pi_div_two s, pi_le_four]⟩
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg (arctan s)]
  have hrow : ∀ v, HasDerivAt rowSlope (-(2 * deriv smoothTransition v)) v := fun v =>
    have hs : DifferentiableAt ℝ smoothTransition v :=
      (smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)
    (hs.hasDerivAt.const_mul 2).const_sub 1
  have hr : ∀ v, HasDerivAt rowSlope (deriv rowSlope v) v := fun v =>
    (hrow v).differentiableAt.hasDerivAt
  have hσd : ∀ v s, |deriv rowSlope v * (ε * arctan s)| < 1 := fun v s => by
    have hds : |deriv rowSlope v| ≤ 2 * M := by
      rw [(hrow v).deriv, abs_neg, abs_mul, abs_two]
      linarith [hder v]
    have hs : |arctan s| ≤ 2 := abs_le.2 ⟨by linarith [neg_pi_div_two_lt_arctan s, pi_le_four],
      by linarith [arctan_lt_pi_div_two s, pi_le_four]⟩
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc |deriv rowSlope v| * (ε * |arctan s|) ≤ 2 * M * (1 / (4 * (M + 1)) * 2) :=
          mul_le_mul hds (mul_le_mul (min_le_right _ _) hs (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ < 1 := by field_simp; linarith
  obtain ⟨h, hh, hh', hhp⟩ := exists_increasing_through 5
    ![-1, -(1 / 2), -(1 / 17), 1 / 17, 1 / 2, 1]
    ![-(3 / 5), -(2 / 5), -(11 / 50), Y + 11 / 50, Y + 2 / 5, Y + 3 / 5]
    (Fin.strictMono_iff_lt_succ.2 fun i => by (fin_cases i <;> norm_num); simp; norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> norm_num <;> (try simp) <;> linarith)
  have h0 := hhp 0; have h1 := hhp 1; have h2 := hhp 2
  have h3 := hhp 3; have h4 := hhp 4; have h5 := hhp 5
  simp at h0 h1 h2 h3 h4 h5
  have hmono := strictMono_of_deriv_pos hh'
  set G := boxPlane O Y ε h with hG
  have hsig : ∀ {v : ℝ}, v ≤ 0 → rowSlope v = 1 := fun h => by
    rw [rowSlope, smoothTransition.zero_of_nonpos h]; ring
  have hsig' : ∀ {v : ℝ}, 1 ≤ v → rowSlope v = -1 := fun h => by
    rw [rowSlope, smoothTransition.one_of_one_le h]; ring
  have hsσ : ∀ v s, |rowSlope v * (ε * arctan s)| ≤ 1 / 250 := fun v s => by
    have h0 := smoothTransition.nonneg v
    have h1 := smoothTransition.le_one v
    have hσ1 : |rowSlope v| ≤ 1 := abs_le.2 ⟨by simp only [rowSlope]; linarith,
      by simp only [rowSlope]; linarith⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ1).trans (hd s)
  have hsmall : ∀ y, 0 ≤ bandShift Y y ∧ bandShift Y y ≤ max (max (-y) (y - Y)) 0 := fun y => by
    have n1 : ∀ u, 0 ≤ rampFn u := fun u => by
      rcases le_total u 0 with h | h
      · rw [rampFn_of_nonpos h]
      · exact mul_nonneg h (smoothTransition.nonneg _)
    refine ⟨add_nonneg (n1 _) (n1 _), ?_⟩
    rcases le_total y 0 with h | h
    · rw [bandShift, rampFn_of_nonpos (show y - Y ≤ 0 by linarith), add_zero]
      exact (rampFn_le _).trans (max_le_max_right 0 (le_max_left _ _))
    · rw [bandShift, rampFn_of_nonpos (show -y ≤ 0 by linarith), zero_add]
      exact (rampFn_le _).trans (max_le_max_right 0 (le_max_right _ _))
  have hsmooth : ContDiff ℝ ∞ G := by
    rw [hG]
    unfold boxPlane bandShift rampFn rowSlope
    have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    have : ContDiff ℝ ∞ arctan := contDiff_arctan
    fun_prop
  have hbound : ∀ t, |t| ≤ 1 → h t ∈ Icc (-(3 / 5)) (Y + 3 / 5) := fun t ht => by
    rw [← h0, ← h5]
    exact ⟨hmono.monotone (abs_le.1 ht).1, hmono.monotone (abs_le.1 ht).2⟩
  refine ⟨G, ε, hε, hε1, hsmooth, ?_, fun p => ?_, ?_, ?_, ?_, fun a b => ?_⟩
  · rintro ⟨u, s⟩ ⟨u', s'⟩ e
    simp only [hG, boxPlane, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [e2] at e1
    have es : arctan s = arctan s' := mul_left_cancel₀ hε.ne' (by linarith)
    have hm : StrictMono fun v => v - rowSlope v * (ε * arctan s) := by
      refine strictMono_of_deriv_pos fun v => ?_
      have hdv : HasDerivAt (fun v => v - rowSlope v * (ε * arctan s))
          (1 - deriv rowSlope v * (ε * arctan s)) v := by
        exact (hasDerivAt_id v).sub ((hr v).mul_const _)
      rw [hdv.deriv]
      linarith [(abs_lt.1 (hσd v s)).2]
    rw [← es] at e2
    exact Prod.ext (hmono.injective (hm.injective e2)) (arctan_injective es)
  · obtain ⟨u, s⟩ := p
    have hf : DifferentiableAt ℝ (bandShift Y) (h u - rowSlope (h u) * (ε * arctan s)) := by
      have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
      have : ContDiff ℝ ∞ (bandShift Y) := by unfold bandShift rampFn; fun_prop
      exact this.differentiable (by simp) _
    have hu := (hh.differentiable (by simp) u).hasDerivAt
    have y0 : HasDerivAt (fun t => h t - rowSlope (h t) * (ε * arctan s))
        (deriv h u - deriv rowSlope (h u) * deriv h u * (ε * arctan s)) u :=
      hu.sub (((hr (h u)).comp u hu).mul_const _)
    have x0 := (hf.hasDerivAt.comp u y0).const_add (O - ε * arctan s)
    have ha : HasDerivAt (fun t => ε * arctan t) (ε * (1 / (1 + s ^ 2))) s :=
      (hasDerivAt_arctan s).const_mul ε
    have y1 : HasDerivAt (fun t => h u - rowSlope (h u) * (ε * arctan t))
        (-(rowSlope (h u) * (ε * (1 / (1 + s ^ 2))))) s := (ha.const_mul _).const_sub _
    have x1 := (ha.const_sub O).add (hf.hasDerivAt.comp s y1)
    have hD := (hsmooth.differentiable (by simp) (u, s)).hasFDerivAt
    have c0 := hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u s))
    have c1 := hD.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
    have e00 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u c0).unique
      (x0 : HasDerivAt (fun t => (G (t, s)).1) _ u)
    have e10 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u c0).unique
      (y0 : HasDerivAt (fun t => (G (t, s)).2) _ u)
    have e01 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s c1).unique
      (x1 : HasDerivAt (fun t => (G (u, t)).1) _ s)
    have e11 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s c1).unique
      (y1 : HasDerivAt (fun t => (G (u, t)).2) _ s)
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e00 e10 e01 e11
    rw [e00, e10, e01, e11]
    have hpos : 0 < deriv h u * (1 - deriv rowSlope (h u) * (ε * arctan s)) :=
      mul_pos (hh' u) (by linarith [(abs_lt.1 (hσd (h u) s)).2])
    have : 0 < ε * (1 / (1 + s ^ 2)) := by positivity
    nlinarith [mul_pos hpos this]
  · intro p hp
    obtain ⟨ht1, ht2⟩ := hbound p.1 hp
    have := abs_le.1 (hd p.2); have := abs_le.1 (hsσ (h p.1) p.2)
    obtain ⟨n0, n1⟩ := hsmall (G p).2
    simp only [hG, boxPlane] at n0 n1 ⊢
    refine ⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩
    have : max (max (-(h p.1 - rowSlope (h p.1) * (ε * arctan p.2)))
        (h p.1 - rowSlope (h p.1) * (ε * arctan p.2) - Y)) 0 ≤ 61 / 100 :=
      max_le (max_le (by linarith) (by linarith)) (by norm_num)
    linarith
  · intro p hp
    simp only [hG, boxPlane] at hp ⊢
    have := abs_le.1 (hd p.2)
    rcases eq_of_boxPlane_fst (O := O) hY (hd p.2) hp (by ring) with ⟨-, e⟩ | ⟨-, e⟩
    · left; linarith
    · right; linarith
  · intro p hp hp'
    obtain ⟨hb1, hb2⟩ := hbound p.1 hp'
    have := abs_le.1 (hd p.2); have := abs_le.1 (hsσ (h p.1) p.2)
    rcases le_abs.1 hp with hu | hu
    · right
      have : h (1 / 2) ≤ h p.1 := hmono.monotone hu
      have h4' : h (1 / 2) = Y + 2 / 5 := by simpa using h4
      simp only [hG, boxPlane]
      linarith
    · left
      have : h p.1 ≤ h (-(1 / 2)) := hmono.monotone (by linarith)
      have h1' : h (-(1 / 2)) = -(2 / 5) := by simpa using h1
      simp only [hG, boxPlane]
      set y := h p.1 - rowSlope (h p.1) * (ε * arctan p.2) with hy
      rw [bandShift, rampFn_eq (show 1 / 25 ≤ -y by linarith),
        rampFn_of_nonpos (show y - Y ≤ 0 by linarith)]
      nlinarith
  · let v : Fin a ⊕ Fin b → ℝ := Sum.elim (fun i => -legPos a i) fun j => Y + legPos b j
    have hx : ∀ w, ∃ t, h t = v w ∧ |t| < 1 / 16 := fun w => by
      have hv : v w ∈ Icc (h (-(1 / 17))) (h (1 / 17)) := by
        have h2' : h (-(1 / 17)) = -(11 / 50) := by simpa using h2
        have h3' : h (1 / 17) = Y + 11 / 50 := by simpa using h3
        rw [h2', h3']
        rcases w with i | j <;> [have := legPos_mem a i; have := legPos_mem b j] <;>
          simp only [v, Sum.elim_inl, Sum.elim_inr, mem_Ioo] at * <;> constructor <;> linarith
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num) hh.continuous.continuousOn hv
      exact ⟨t, e, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    choose x hxv hxs using hx
    have hxlt : ∀ w w', x w < x w' ↔ v w < v w' := fun w w' => by rw [← hmono.lt_iff_lt, hxv, hxv]
    refine ⟨x, hxs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i i' => by simp [hxlt, v, (legPos_strictMono a).lt_iff_lt]
    · intro i j
      rw [hxlt]
      have := legPos_mem a i; have := legPos_mem b j
      simp only [v, Sum.elim_inl, Sum.elim_inr, mem_Ioo] at *
      linarith
    · exact fun j j' => by simp [hxlt, v, (legPos_strictMono b).lt_iff_lt]
    · intro i s
      have hm := legPos_mem a i
      have := abs_le.1 (hd s)
      simp only [hG, boxPlane, hxv, v, Sum.elim_inl, hsig (show -legPos a i ≤ 0 by linarith [hm.1]),
        one_mul]
      rw [bandShift, rampFn_eq (by linarith [hm.1, this.1]),
        rampFn_of_nonpos (by linarith [hm.1, hm.2, this.1, this.2])]
      simp only [Prod.mk.injEq, and_true]
      ring
    · intro j s
      have hm := legPos_mem b j
      have := abs_le.1 (hd s)
      simp only [hG, boxPlane, hxv, v, Sum.elim_inr,
        hsig' (show 1 ≤ Y + legPos b j by linarith [hm.1])]
      rw [bandShift, rampFn_of_nonpos (by linarith [hm.1, this.1, this.2]),
        rampFn_eq (by linarith [hm.1, this.1])]
      simp only [Prod.mk.injEq]
      constructor <;> ring
    · intro i p hp hp2
      have hm := legPos_mem a i
      simp only [hG, boxPlane] at hp hp2
      refine hmono.injective ?_
      rw [hxv]
      rcases eq_of_boxPlane_fst hY (hd p.2) hm.1.le hp with ⟨e, -⟩ | ⟨-, e⟩
      · simpa [v] using e
      · linarith [abs_le.1 (hd p.2), hm.1]
    · intro j p hp hp2
      have hm := legPos_mem b j
      simp only [hG, boxPlane] at hp hp2
      refine hmono.injective ?_
      rw [hxv]
      rcases eq_of_boxPlane_fst hY (hd p.2) hm.1.le hp with ⟨-, e⟩ | ⟨e, -⟩
      · linarith [abs_le.1 (hd p.2), hm.1]
      · simpa [v] using e

end Canon.BHMVPlanar

end
