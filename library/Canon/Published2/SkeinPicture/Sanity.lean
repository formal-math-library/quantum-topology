/-
Tests for the local pictures of the framed skein relations.
-/
import Canon.Published2.SkeinPicture
import Canon.Lemmas.Links2.TorusDrawing

/-!
# Tests for the local pictures of the framed skein relations

The pictures are those of the skein of a ball, and so are the two relations between links and
pictures.  A Hopf link, an unlink and an unknot drawn on a torus show the three pictures in one ball
and are identical outside it.
-/

namespace Published2.SkeinPictureSanity

noncomputable section

open Set SkeinPicture TorusDrawing
open Skein Skein.TorusChart Skein.HopfTriple
open scoped ContDiff Topology

/-! ### The pictures in the skein of a ball -/

/-- The strings of a crossing. -/
theorem string_crossing (s : ℤˣ) : (crossing s).string =
    ![fun t => !₂[6 * t - 3, 0, (s : ℤ) * hill (6 * t - 3)],
      fun t => !₂[0, 6 * t - 3, -(s : ℤ) * hill (6 * t - 3)]] := rfl

/-- The strings of the smoothing. -/
theorem string_smoothing : smoothing.string =
    ![fun t => Homfly.smoothingArc 1 (6 * t - 3),
      fun t => Homfly.smoothingArc (-1) (6 * t - 3)] := rfl

/-- Seen from above, the string along the first axis is the upper one at a positive crossing and the
lower one at a negative crossing. -/
theorem height_crossing (s : ℤˣ) : (crossing s).string 0 (1 / 2) 2 = (s : ℤ) ∧
    (crossing s).string 1 (1 / 2) 2 = -(s : ℤ) := by
  have h : hill (6 * (1 / 2) - 3) = 1 := by norm_num [hill_zero]
  constructor
  · show ((s : ℤ) : ℝ) * hill (6 * (1 / 2) - 3) = (s : ℤ)
    rw [h, mul_one]
  · show -((s : ℤ) : ℝ) * hill (6 * (1 / 2) - 3) = -(s : ℤ)
    rw [h, mul_one]

/-- The strings of the smoothing lead from the beginning of each axis to the end of the other
one. -/
theorem ends_smoothing : smoothing.string 0 0 = !₂[-3, 0, 0] ∧ smoothing.string 0 1 = !₂[0, 3, 0] ∧
    smoothing.string 1 0 = !₂[0, -3, 0] ∧ smoothing.string 1 1 = !₂[3, 0, 0] := by
  have h : smoothAbs 3 = 3 := (smoothAbs_eq_abs (by norm_num)).trans (by norm_num)
  have h' : smoothAbs (-3) = 3 := (smoothAbs_neg 3).trans h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [string_smoothing, Homfly.smoothingArc, h, h']

/-- The parameters of the strings and those of the axes. -/
theorem image_Icc : (fun t : ℝ => 6 * t + -3) '' Icc 0 1 = Icc (-3) 3 := by
  rw [Set.image_affine_Icc' (by norm_num)]
  norm_num

/-- The framed points of a tangle with two strings. -/
theorem points_eq {B : Set (EuclideanSpace ℝ (Fin 3))} (T : StringTangle B 2) :
    tanglePoints T = Homfly.framedPointsOn (T.string 0) (T.framing 0) (Icc 0 1) ∪
      Homfly.framedPointsOn (T.string 1) (T.framing 1) (Icc 0 1) := by
  ext q
  simp [tanglePoints, Fin.exists_fin_two]

/-- A string that runs along a curve with the speed `6`. -/
theorem framedPointsOn_string {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, δ t = γ (6 * t - 3)) (hγ : ∀ t, γ t ∈ Skein.standardBall ↔ |t| ≤ 3) :
    Homfly.framedPointsOn δ (fun _ => Homfly.vertical) (Icc 0 1) =
      Homfly.framedPointsOn γ (fun _ => Homfly.vertical) univ ∩
        Prod.fst ⁻¹' Skein.standardBall := by
  have hδ : δ = fun t => γ (6 * t + -3) := funext h
  rw [hδ, framedPointsOn_comp_mul_add γ (fun _ => Homfly.vertical) (by norm_num : (0 : ℝ) < 6),
    image_Icc, framedPointsOn_inter, univ_inter]
  congr 1
  ext t
  rw [mem_preimage, hγ, abs_le, mem_Icc]

/-- The height of a string in the cube. -/
theorem abs_hill_le (t : ℝ) : |Skein.hill t| ≤ 3 := by
  rw [abs_of_nonneg (Skein.hill_nonneg t)]
  linarith [Skein.hill_le_one t]

/-- The picture of a positive crossing is the one in the skein of a ball. -/
theorem points_crossing_one :
    tanglePoints (crossing 1) = Homfly.positiveCrossing ∩ Prod.fst ⁻¹' Skein.standardBall := by
  rw [points_eq, Homfly.positiveCrossing, union_inter_distrib_right]
  congr 1
  · refine framedPointsOn_string (γ := Knot.overArc) (fun t => ?_) fun t => ?_
    · simp [string_crossing, Knot.overArc]
    · simp [Knot.overArc, mem_standardBall, abs_hill_le]
  · refine framedPointsOn_string (γ := Knot.underArc) (fun t => ?_) fun t => ?_
    · simp [string_crossing, Knot.underArc]
    · simp [Knot.underArc, mem_standardBall, abs_hill_le]

/-- The mirror image in the horizontal plane. -/
theorem mirrorMap_apply (x y z : ℝ) : Knot.mirrorMap !₂[x, y, z] = !₂[x, y, -z] := rfl

/-- The picture of a negative crossing is the one in the skein of a ball. -/
theorem points_crossing_neg_one :
    tanglePoints (crossing (-1)) = Homfly.negativeCrossing ∩ Prod.fst ⁻¹' Skein.standardBall := by
  rw [points_eq, Homfly.negativeCrossing, union_inter_distrib_right]
  congr 1
  · refine framedPointsOn_string (fun t => ?_) fun t => ?_
    · simp [string_crossing, Knot.overArc, mirrorMap_apply]
    · simp [Knot.overArc, mirrorMap_apply, mem_standardBall, abs_hill_le]
  · refine framedPointsOn_string (fun t => ?_) fun t => ?_
    · simp [string_crossing, Knot.underArc, mirrorMap_apply]
    · simp [Knot.underArc, mirrorMap_apply, mem_standardBall, abs_hill_le]

/-- The picture of the smoothing is the one in the skein of a ball. -/
theorem points_smoothing :
    tanglePoints smoothing = Homfly.orientedSmoothing ∩ Prod.fst ⁻¹' Skein.standardBall := by
  rw [points_eq, Homfly.orientedSmoothing, union_inter_distrib_right]
  congr 1
  · exact framedPointsOn_string (fun t => rfl) (smoothingArc_mem (by simp))
  · exact framedPointsOn_string (fun t => rfl) (smoothingArc_mem (by simp))

/-! ### Links and the skein of a ball -/

variable {B : Set (EuclideanSpace ℝ (Fin 3))} {k m n : ℕ}

/-- A string tangle lies in its ball. -/
theorem string_mem_ball (T : StringTangle B k) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.string i t ∈ B := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  · exact T.string_mem i 0 (by simp)
  · exact T.string_mem i 1 (by simp)
  · exact interior_subset (T.string_mem_interior i t h)

/-- The components of a framed link, as curves of period `1`. -/
def curves (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Homfly.FramedCurves :=
  ⟨0, n, Fin.elim0, fun j => (fun t => L.toFun j (2 * Real.pi * t),
    fun t => L.framing j (2 * Real.pi * t))⟩

/-- The framed points of a link are those of the skein of a ball. -/
theorem points_curves (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    (curves L).points = linkPoints L := by
  have h (j : Fin n) : Homfly.framedPointsOn (fun t => L.toFun j (2 * Real.pi * t))
      (fun t => L.framing j (2 * Real.pi * t)) univ =
        Homfly.framedPointsOn (L.toFun j) (L.framing j) univ := by
    have := framedPointsOn_comp_mul_add (L.toFun j) (L.framing j) Real.two_pi_pos 0 univ
    simp only [add_zero] at this
    rw [this, image_univ]
    congr 1
    exact (mul_left_surjective₀ Real.two_pi_pos.ne').range_eq
  simp [Homfly.FramedCurves.points, linkPoints, curves, h]

/-- A link shows a string tangle of the cube if and only if it shows its framed points in the sense
of the skein of a ball. -/
theorem shows_iff_showsPicture {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : StringTangle Skein.standardBall k} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {P : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (h : tanglePoints T = P ∩ Prod.fst ⁻¹' Skein.standardBall) :
    Shows φ T L ↔ Homfly.ShowsPicture φ P (curves L) := by
  rw [Shows, Homfly.ShowsPicture, points_curves, h]

/-- Links are identical outside a ball if and only if they agree there in the sense of the skein of
a ball. -/
theorem agreeOutside_iff_agreeOff {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    AgreeOutside (φ '' Skein.standardBall) L L' ↔ Homfly.AgreeOff φ (curves L) (curves L') := by
  rw [AgreeOutside, Homfly.AgreeOff, points_curves, points_curves]

/-- A framed link shows a tangle if the strings of the tangle are pieces of its components, run in
their direction, and nothing else of it lies in the ball. -/
theorem shows_of_strings {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : Differentiable ℝ φ) {T : StringTangle B k}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (j : Fin k → Fin n) {c b : Fin k → ℝ}
    (hc : ∀ i, 0 < c i)
    (h : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ᶠ s in 𝓝 u, L.toFun (j i) (c i * s + b i) = φ (T.string i s)) ∧
        L.framing (j i) (c i * u + b i) = fderiv ℝ φ (T.string i u) (T.framing i u))
    (hB : ∀ l t, L.toFun l t ∈ φ '' B →
      ∃ i, ∃ u ∈ Icc (0 : ℝ) 1, ∃ a : ℤ, l = j i ∧ t = c i * u + b i + a * (2 * Real.pi)) :
    Shows φ T L := by
  have hT (i : Fin k) : Differentiable ℝ (T.string i) :=
    (T.contDiff_string i).differentiable (by simp)
  ext q
  constructor
  · rintro ⟨hq, hqB⟩
    obtain ⟨l, t, -, hq⟩ := mem_iUnion.1 hq
    have hq1 : q.1 = L.toFun l t := by
      obtain ⟨a, e, b, -, -, rfl⟩ := hq
      rfl
    obtain ⟨i, u, hu, a, rfl, ht⟩ := hB l t (hq1 ▸ hqB)
    have hper (s : ℝ) : L.toFun (j i) (s - a * (2 * Real.pi)) = L.toFun (j i) s :=
      (L.periodic' (j i)).sub_int_mul_eq a
    have hper' (s : ℝ) : L.framing (j i) (s - a * (2 * Real.pi)) = L.framing (j i) s :=
      (L.periodic_framing' (j i)).sub_int_mul_eq a
    have key : q ∈ Homfly.framedPointsOn (fun s => φ (T.string i s))
        (fun s => fderiv ℝ φ (T.string i s) (T.framing i s)) (Icc 0 1) := by
      refine framedPointsOn_subset (γ := L.toFun (j i)) (f := L.framing (j i)) (t := t) (t' := u)
        (inv_pos.2 (hc i)) ?_ ?_ hu ⟨t, rfl, hq⟩
      · have hlim : Filter.Tendsto (fun s => (c i)⁻¹ * (s - t) + u) (𝓝 t) (𝓝 u) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hlim.eventually (h i u hu).1] with s hs
        rw [← hs, ← hper s]
        congr 1
        rw [ht]
        field_simp [(hc i).ne']
        ring
      · rw [← hper' t, ← (h i u hu).2, ht]
        congr 1
        ring
    rw [framedPointsOn_comp hφ (hT i)] at key
    obtain ⟨p, hp, rfl⟩ := key
    exact ⟨p, mem_iUnion.2 ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, u, hu, hp⟩ := mem_iUnion.1 hp
    have hp1 : p.1 = T.string i u := by
      obtain ⟨a, e, b, -, -, rfl⟩ := hp
      rfl
    refine ⟨mem_iUnion.2 ⟨j i, ?_⟩, mem_image_of_mem φ (hp1 ▸ string_mem_ball T i hu)⟩
    refine framedPointsOn_subset (γ := fun s => φ (T.string i s))
      (f := fun s => fderiv ℝ φ (T.string i s) (T.framing i s)) (t := u) (t' := c i * u + b i)
      (hc i) ?_ (h i u hu).2.symm (mem_univ _) ?_
    · filter_upwards [(h i u hu).1] with s hs
      rw [← hs]
      congr 1
      ring
    · rw [framedPointsOn_comp hφ (hT i)]
      exact ⟨p, ⟨u, rfl, hp⟩, rfl⟩

/-! ### A skein triple on a torus -/

/-- In the cube the curves are the strings of a crossing. -/
theorem crossingCurves_eq (s : ℤˣ) (i : Fin 2) {u : ℝ} (hu : |6 * u - 3| ≤ 5) :
    crossingCurves s i ((2 * Real.pi * (6 / 10) * u + 2 * Real.pi * (-3 / 10)) / (2 * Real.pi)) =
      (crossing s).string i u := by
  have h1 : (2 * Real.pi * (6 / 10) * u + 2 * Real.pi * (-3 / 10)) / (2 * Real.pi) =
      (6 * u - 3) / 10 := by
    have := Real.pi_ne_zero
    field_simp
    ring
  have h2 : hillP ((6 * u - 3) / 10) = hill (6 * u - 3) := hillP_div_ten hu
  rw [h1]
  fin_cases i
  · simp [crossingCurves, string_crossing, h2, mul_div_cancel₀]
  · simp [crossingCurves, string_crossing, h2, mul_div_cancel₀]

/-- A link that shows a crossing. -/
theorem shows_crossingLink (s : ℤˣ) : Shows torusChart (crossing s) (crossingLink s) := by
  refine shows_of_strings (fun p => differentiableAt_torusChart p) (L := crossingLink s) id
    (c := fun _ => 2 * Real.pi * (6 / 10)) (b := fun _ => 2 * Real.pi * (-3 / 10))
    (fun _ => by positivity) (fun i u hu => ⟨?_, ?_⟩) fun l t ht => ?_
  · have h1 : ∀ᶠ v : ℝ in 𝓝 u, |6 * v - 3| < 5 := by
      refine Continuous.tendsto (by fun_prop) _ |>.eventually (gt_mem_nhds ?_)
      exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact h1.mono fun v hv => congrArg torusChart (crossingCurves_eq s i hv.le)
  · exact congrArg (fun p => fderiv ℝ torusChart p Homfly.vertical)
      (crossingCurves_eq s i (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  · obtain ⟨p, hp, hpt⟩ := ht
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := torusChart_eq_iff.1 hpt
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    have hpi := Real.pi_ne_zero
    refine ⟨l, ?_⟩
    fin_cases l
    · refine ⟨(p 0 + 3) / 6, ⟨by linarith, by linarith⟩, a, rfl, ?_⟩
      simp [crossingCurves] at ha
      field_simp at ha ⊢
      linarith
    · refine ⟨(p 1 + 3) / 6, ⟨by linarith, by linarith⟩, b, rfl, ?_⟩
      simp [crossingCurves] at hb
      field_simp at hb ⊢
      linarith

/-- Near the cube the curve is a string of the smoothing, or a translate of one. -/
theorem smoothingCurves_eq (i : Fin 2) {u : ℝ} (hu : |6 * u - 3| ≤ 5) :
    smoothingCurves 0 ((2 * Real.pi * (6 / 20) * u + 2 * Real.pi * (![-8, 2] i / 20)) /
      (2 * Real.pi)) = smoothing.string i u + !₂[10 * ((0 : ℤ) : ℝ), 10 * ((i : ℕ) : ℤ), 0] := by
  have h1 : 20 * ((2 * Real.pi * (6 / 20) * u + 2 * Real.pi * (![-8, 2] i / 20)) /
      (2 * Real.pi)) + 5 = 6 * u - 3 + 10 * (i : ℕ) := by
    have := Real.pi_ne_zero
    field_simp
    fin_cases i <;> simp <;> ring
  have h2 : zig (6 * u - 3) = smoothAbs (6 * u - 3) := zig_of_abs_le (hu.trans (by norm_num))
  rw [smoothingCurves, zeroCore]
  simp only [h1]
  fin_cases i
  · ext a
    fin_cases a <;> simp [string_smoothing, Homfly.smoothingArc, h2]
  · ext a
    fin_cases a <;> simp [string_smoothing, Homfly.smoothingArc, h2, zig_add_ten] <;> ring

/-- A link that shows the smoothing. -/
theorem shows_smoothingLink : Shows torusChart smoothing smoothingLink := by
  refine shows_of_strings (fun p => differentiableAt_torusChart p) (L := smoothingLink)
    (fun _ => 0) (c := fun _ => 2 * Real.pi * (6 / 20))
    (b := fun i => 2 * Real.pi * (![-8, 2] i / 20)) (fun _ => by positivity)
    (fun i u hu => ⟨?_, ?_⟩) fun l t ht => ?_
  · have h1 : ∀ᶠ v : ℝ in 𝓝 u, |6 * v - 3| < 5 := by
      refine Continuous.tendsto (by fun_prop) _ |>.eventually (gt_mem_nhds ?_)
      exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact h1.mono fun v hv =>
      (congrArg torusChart (smoothingCurves_eq i hv.le)).trans (torusChart_add _ _ _)
  · exact (congrArg (fun p => fderiv ℝ torusChart p Homfly.vertical)
      (smoothingCurves_eq i (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))).trans
        (congrArg (fun f => f Homfly.vertical) (fderiv_torusChart_add _ _ _))
  · obtain ⟨p, hp, hpt⟩ := ht
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := torusChart_eq_iff.1 hpt
    have hp0 := abs_le.1 (hp 0)
    have hp1 := abs_le.1 (hp 1)
    set U := 20 * (t / (2 * Real.pi)) + 5 with hU
    have ha' : (U - zig U) / 2 = p 0 + 10 * a := by simpa [smoothingCurves, zeroCore] using ha
    have hb' : (U + zig U) / 2 = p 1 + 10 * b := by simpa [smoothingCurves, zeroCore] using hb
    have h2' : p 2 = 0 := by simpa [smoothingCurves, zeroCore] using h2.symm
    set W := p 0 + p 1 with hW
    have hUW : U = W + 10 * ((a + b : ℤ) : ℝ) := by push_cast; linarith
    have hzW : zig W = smoothAbs W :=
      zig_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
    have h1 := one_le_zig W
    have h9 := zig_le_nine W
    have hzU := zig_add_ten_mul W (a + b)
    rw [← hUW] at hzU
    have hpi := Real.pi_ne_zero
    have ht : t = 2 * Real.pi * ((U - 5) / 20) := by
      rw [hU]
      field_simp
      ring
    by_cases hev : Even (a + b)
    · rw [if_pos hev] at hzU
      have hab : b - a = 0 := by
        have e1 : ((b - a : ℤ) : ℝ) < 2 := by push_cast; linarith
        have e2 : (-1 : ℝ) < ((b - a : ℤ) : ℝ) := by push_cast; linarith
        have e1' : b - a < 2 := by exact_mod_cast e1
        have e2' : -1 < b - a := by exact_mod_cast e2
        obtain ⟨c, hc⟩ := hev
        omega
      obtain rfl : b = a := by omega
      have hpW : p = Homfly.smoothingArc 1 W := by
        ext i
        fin_cases i <;> simp [Homfly.smoothingArc, h2', ← hzW] <;> linarith
      have hW3 := abs_le.1 ((smoothingArc_mem (by simp) W).1 (hpW ▸ hp))
      refine ⟨0, (W + 3) / 6, ⟨by linarith, by linarith⟩, b, Subsingleton.elim _ _, ?_⟩
      rw [ht, hUW]
      push_cast
      ring
    · rw [if_neg hev] at hzU
      have hab : b - a = 1 := by
        have e1 : ((b - a : ℤ) : ℝ) < 2 := by push_cast; linarith
        have e2 : (-1 : ℝ) < ((b - a : ℤ) : ℝ) := by push_cast; linarith
        have e1' : b - a < 2 := by exact_mod_cast e1
        have e2' : -1 < b - a := by exact_mod_cast e2
        obtain ⟨c, hc⟩ := Int.not_even_iff_odd.1 hev
        omega
      obtain rfl : b = a + 1 := by omega
      push_cast at hb' hUW
      have hpW : p = Homfly.smoothingArc (-1) W := by
        ext i
        fin_cases i <;> simp [Homfly.smoothingArc, h2', ← hzW] <;> linarith
      have hW3 := abs_le.1 ((smoothingArc_mem (by simp) W).1 (hpW ▸ hp))
      refine ⟨1, (W + 3) / 6, ⟨by linarith, by linarith⟩, a, Subsingleton.elim _ _, ?_⟩
      rw [ht, hUW]
      simp
      ring

/-- Links drawn on the torus whose curves are locally translates of each other. -/
theorem linkPoints_diff_subset {c : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    {c' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {h : IsDrawing c} {h' : IsDrawing c'}
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (H : ∀ i t, torusChart (c i t) ∉ U → ∃ (j : Fin n) (t' κ : ℝ) (a b : ℤ), 0 < κ ∧
      ∀ᶠ s in 𝓝 t, c i s = c' j (κ * (s - t) + t') + !₂[10 * (a : ℝ), 10 * (b : ℝ), 0]) :
    linkPoints (torusLink c h) \ Prod.fst ⁻¹' U ⊆
      linkPoints (torusLink c' h') \ Prod.fst ⁻¹' U := by
  rintro q ⟨hq, hqU⟩
  refine ⟨?_, hqU⟩
  obtain ⟨i, t, -, hq⟩ := mem_iUnion.1 hq
  have hq1 : q.1 = torusChart (c i (t / (2 * Real.pi))) := by
    obtain ⟨a, e, b, -, -, rfl⟩ := hq
    rfl
  obtain ⟨j, t', κ, a, b, hκ, hH⟩ := H i (t / (2 * Real.pi)) (hq1 ▸ hqU)
  have hpi := Real.two_pi_pos.ne'
  refine mem_iUnion.2 ⟨j, framedPointsOn_subset (γ := (torusLink c h).toFun i)
    (f := (torusLink c h).framing i) (t := t) (t' := 2 * Real.pi * t') hκ ?_ ?_ (mem_univ _)
      ⟨t, rfl, hq⟩⟩
  · have hlim : Filter.Tendsto (fun s => s / (2 * Real.pi)) (𝓝 t) (𝓝 (t / (2 * Real.pi))) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [hlim.eventually hH] with s hs
    change torusChart (c i (s / (2 * Real.pi))) = torusChart (c' j (_ / (2 * Real.pi)))
    rw [hs, torusChart_add]
    congr 2
    field_simp
  · change fderiv ℝ torusChart (c i (t / (2 * Real.pi))) _ =
      fderiv ℝ torusChart (c' j (2 * Real.pi * t' / (2 * Real.pi))) _
    rw [hH.self_of_nhds, fderiv_torusChart_add, sub_self, mul_zero, zero_add,
      mul_div_cancel_left₀ _ hpi]

/-- The two links that differ by a crossing change are identical outside the ball. -/
theorem agreeOutside_crossingLink (s s' : ℤˣ) :
    AgreeOutside (torusChart '' standardBall) (crossingLink s) (crossingLink s') := by
  have h (s s' : ℤˣ) : linkPoints (crossingLink s) \ Prod.fst ⁻¹' (torusChart '' standardBall) ⊆
      linkPoints (crossingLink s') \ Prod.fst ⁻¹' (torusChart '' standardBall) := by
    refine linkPoints_diff_subset fun i t ht => ?_
    obtain ⟨r, -, -, hr⟩ := crossingCurves_outside s i ht
    refine ⟨i, t, 1, 0, 0, one_pos, hr.mono fun u hu => ?_⟩
    rw [hu, one_mul, sub_add_cancel, hu]
    ext a
    fin_cases a <;> simp
  exact (h s s').antisymm (h s' s)

/-- A link and its smoothing at the crossing are identical outside the ball. -/
theorem agreeOutside_smoothingLink (s : ℤˣ) :
    AgreeOutside (torusChart '' standardBall) (crossingLink s) smoothingLink := by
  refine Subset.antisymm (linkPoints_diff_subset fun i t ht => ?_)
    (linkPoints_diff_subset fun l t ht => ?_)
  · obtain ⟨r, h3, h5, hr⟩ := crossingCurves_outside s i ht
    obtain ⟨e, he, -⟩ := exists_string i h3
    have hc : Continuous fun u : ℝ => 10 * (u - r) := by fun_prop
    refine ⟨0, (10 * (t - r) - 5 + 10 * (e : ℕ)) / 20, 1 / 2, ![r, 0] i, ![0, r] i - (e : ℕ),
      by norm_num, ?_⟩
    filter_upwards [hr, (hc.tendsto t).eventually (eventually_smoothingArc h3 h5 he)]
      with u hu hu'
    have h1 := smoothingCurves_apply e hu'.2.1 0
    rw [hu'.2.2] at h1
    have h2 : 1 / 2 * (u - t) + (10 * (t - r) - 5 + 10 * ((e : ℕ) : ℝ)) / 20 =
      (10 * (u - r) - 5 + 10 * ((e : ℕ) : ℝ)) / 20 + ((0 : ℤ) : ℝ) := by
        push_cast
        ring
    rw [hu, h2, h1]
    fin_cases i
    · ext a
      fin_cases a <;> simp [axes]
      ring
    · ext a
      fin_cases a <;> simp [axes]
      ring
  · obtain rfl := Subsingleton.elim 0 l
    obtain ⟨k, hk1, hk2⟩ := exists_int_mem (20 * t + 5)
    obtain ⟨e, x, hx5, hxt⟩ : ∃ (e : Fin 2) (x : ℝ), |x| ≤ 5 ∧
        t = (x - 5 + 10 * (e : ℕ)) / 20 + k := by
      rcases le_total (20 * t + 5 - 20 * k) 5 with h | h
      · exact ⟨0, 20 * t + 5 - 20 * k, abs_le.2 ⟨hk1, h⟩, by simp; ring⟩
      · exact ⟨1, 20 * t + 5 - 20 * k - 10, abs_le.2 ⟨by linarith, by linarith⟩, by simp; ring⟩
    have hx3 : 3 < |x| := by
      by_contra! hx3
      refine ht ⟨Homfly.smoothingArc (![1, -1] e) x, (smoothingArc_mem ?_ x).2 hx3, ?_⟩
      · fin_cases e <;> simp
      · rw [hxt, smoothingCurves_apply e (hx5.trans (by norm_num)) k, torusChart_add]
    obtain ⟨i, -, he⟩ := exists_string e hx3
    refine ⟨i, x / 10, 2, k, k + (e : ℕ), by norm_num, ?_⟩
    have hc' : Filter.Tendsto (fun u : ℝ => 20 * (u - t) + x) (𝓝 t) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hc'.eventually (eventually_smoothingArc hx3 hx5 he)] with u hu
    have h1 := smoothingCurves_apply e hu.2.1 k
    rw [hu.2.2] at h1
    have h2 : (20 * (u - t) + x - 5 + 10 * ((e : ℕ) : ℝ)) / 20 + k = u := by
      rw [hxt]
      ring
    rw [h2] at h1
    have h3 : |2 * (u - t) + x / 10| = |20 * (u - t) + x| / 10 := by
      have h10 : |(10 : ℝ)| = 10 := abs_of_pos (by norm_num)
      rw [← h10, ← abs_div, h10]
      congr 1
      ring
    rw [h1, crossingCurves_eq_axes s i (by rw [h3]; linarith [hu.1])
      (by rw [h3]; linarith [hu.2.1])]
    congr 2
    ring

/-- A Hopf link, an unlink and an unknot form a skein triple: they show the three pictures in one
oriented coordinate ball, outside which they are identical. -/
theorem exists_skein_triple :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2)
      (L₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
        Shows φ (crossing 1) L ∧ Shows φ (crossing (-1)) L' ∧ Shows φ smoothing L₀ ∧
          AgreeOutside (φ '' standardBall) L L' ∧ AgreeOutside (φ '' standardBall) L L₀ :=
  ⟨torusChart, crossingLink 1, crossingLink (-1), smoothingLink,
    ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩, shows_crossingLink 1,
    shows_crossingLink (-1), shows_smoothingLink, agreeOutside_crossingLink 1 (-1),
    agreeOutside_smoothingLink 1⟩

/-! ### Links that do not show a picture -/

/-- A link shows the tangle without strings if and only if it misses the ball. -/
theorem shows_zero_iff {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (T : StringTangle B 0) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    Shows φ T L ↔ ∀ i t, L.toFun i t ∉ φ '' B := by
  have h0 : tanglePoints T = ∅ := iUnion_of_empty _
  rw [Shows, h0, image_empty, eq_empty_iff_forall_notMem]
  constructor
  · intro h i t ht
    exact h (L.toFun i t, _, _)
      ⟨mem_iUnion.2 ⟨i, t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩, ht⟩
  · rintro h q ⟨hq, hqB⟩
    obtain ⟨i, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    exact h i t hqB

/-- The coordinates of the velocity of a string. -/
theorem deriv_string_apply (T : StringTangle B k) (i : Fin k) (t : ℝ) (a : Fin 3) :
    deriv (T.string i) t a = deriv (fun u => T.string i u a) t :=
  ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((T.contDiff_string i).differentiable (by simp) t).hasDerivAt).deriv.symm

/-- A link that shows a crossing does not show the opposite crossing in the same ball: where the
upper strings pass over the centre they have different directions. -/
theorem not_shows_crossingLink (s : ℤˣ) : ¬ Shows torusChart (crossing (-s)) (crossingLink s) := by
  intro h
  have h1 := (shows_crossingLink s).symm.trans h
  have hp : (crossing s).string 0 (1 / 2) = !₂[0, 0, ((s : ℤ) : ℝ)] := by
    simp [string_crossing, hill]
    norm_num
  obtain ⟨q, hq, hqp⟩ := h1.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨0, 1 / 2,
    ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos, one_pos, rfl⟩))
  obtain ⟨i, t, ht, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
  simp only [Prod.mk.injEq] at hqp
  have h2 := injOn_torusChart (string_mem_ball _ i ht)
    (string_mem_ball (crossing s) 0 ⟨by norm_num, by norm_num⟩) hqp.1
  have h3 := hqp.2.1
  rw [h2] at h3
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (injective_fderiv_torusChart _ h3)
  rw [hp] at h2
  simp only [PiLp.smul_apply, deriv_string_apply, smul_eq_mul, one_mul] at h4
  fin_cases i
  · have h5 : 6 * t - 3 = 0 := by
      simpa [string_crossing] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
    have h6 : -((s : ℤ) : ℝ) * hill (6 * t - 3) = (s : ℤ) := by
      simpa [string_crossing] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h2
    rw [h5] at h6
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [hill] at h6
  · simp [string_crossing] at h4

/-- The points of a framed link are those of its framed points. -/
theorem image_linkPoints (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    Prod.fst '' linkPoints L = L.carrier := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, mem_iUnion.2 ⟨i, t, mem_univ t, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- The strings of the picture lie on the link. -/
theorem mem_carrier_of_shows {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : StringTangle B k} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : Shows φ T L)
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ (T.string i t) ∈ L.carrier := by
  rw [← image_linkPoints]
  exact ⟨_, (h.superset (mem_image_of_mem _
    (mem_iUnion.2 ⟨i, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩))).1, rfl⟩

/-- Being identical outside a set is a symmetric relation. -/
theorem agreeOutside_symm {U : Set (EuclideanSpace ℝ (Fin 3))}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : AgreeOutside U L L') :
    AgreeOutside U L' L :=
  Eq.symm h

/-- Identical links have the same points. -/
theorem carrier_diff_eq {U : Set (EuclideanSpace ℝ (Fin 3))}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : AgreeOutside U L L') :
    L.carrier \ U = L'.carrier \ U := by
  rw [← image_linkPoints, ← image_linkPoints, ← image_sdiff_preimage, ← image_sdiff_preimage, h]

/-- All links are identical outside the whole space. -/
theorem agreeOutside_univ (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : AgreeOutside univ L L' := by
  simp [AgreeOutside]

/-- Inside the ball a link is not identical to the link with the opposite crossing. -/
theorem not_agreeOutside_empty (s : ℤˣ) :
    ¬ AgreeOutside ∅ (crossingLink s) (crossingLink (-s)) := by
  intro h
  have h1 : linkPoints (crossingLink s) = linkPoints (crossingLink (-s)) := by
    simpa [AgreeOutside] using h
  refine not_shows_crossingLink s ?_
  rw [Shows, h1]
  exact shows_crossingLink (-s)

end

end Published2.SkeinPictureSanity
