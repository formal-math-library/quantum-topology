/-
Tests for the width of a knot and thin position.
-/
import Canon.Published2.ThinPosition
import Canon.Lemmas.Links2.ThinPosition.Circles
import Canon.Lemmas.Links2.ThinPosition.Sphere
import Canon.Lemmas.Links2.ThinPosition.Width
import Canon.Lemmas.Links3.Knot.LastCoordinate
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Tests for thin position

* In `ℝ³` general position is the Morse condition of the library with distinct critical values.
  The hump, with two maxima at one height, is not in general position.
* The width does not depend on the levels, and it is the sum of the numbers of points at the
  critical levels.  It is `2` exactly for a knot with two critical points, and at least twice the
  bridge number.  A knot in general position is in thin position exactly when no isotopic knot in
  general position has a smaller width.
* The round circle of a vertical plane has width `2` and is in thin position.  The wavy circle, a
  trivial knot with critical values `-237/13 < 1 < 21/5 < 15`, has width `2 + 4 + 2 = 8` and is not.
* The critical points of the height on the three-sphere are its two poles.  On `ℝ³ ⊂ S³` general
  position is a condition on the distance from the origin; ellipses show all the ways to violate it.
  A small circle off the poles has width `2` and is in thin position.
-/

namespace Published2.ThinPosition.Sanity

open Set
open scoped Manifold ContDiff

noncomputable section

/-! ### General position -/

/-- The height of `ℝ³` has no critical points. -/
theorem not_isCriticalPoint_height (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ Manifold.IsCriticalPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) height x := by
  rintro ⟨-, h0⟩
  rw [mfderiv_eq_fderiv] at h0
  have h1 : fderiv ℝ height x = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).fderiv
  have h2 : EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (EuclideanSpace.single 2 1) = 0 := by
    rw [← h1, h0]
    rfl
  simp at h2

/-- A knot in `ℝ³` is in general position when it is a Morse knot in the sense of the library and
different critical points are at different heights. -/
theorem isGeneric_height_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGeneric K height ↔ K.IsMorse ∧ InjOn (fun p => p 2) (criticalPoints K height) := by
  constructor
  · intro h
    refine ⟨fun i t => ?_, h.injOn⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.nondegenerate t
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => not_isCriticalPoint_height _, h1 0, h2⟩

/-- The hump has its two maxima at the same height: it is a Morse knot, but not in general
position. -/
theorem not_isGeneric_hump : ¬ IsGeneric Kontsevich.hump height := by
  intro h
  have h1 : Kontsevich.hump 0 (Real.pi / 6) ∈ criticalPoints Kontsevich.hump height :=
    ⟨_, rfl, Kontsevich.isLocalMax_humpHeight_pi_div_six.deriv_eq_zero⟩
  have h2 : Kontsevich.hump 0 (5 * Real.pi / 6) ∈ criticalPoints Kontsevich.hump height :=
    ⟨_, rfl, Kontsevich.isLocalMax_humpHeight_five_pi_div_six.deriv_eq_zero⟩
  have h3 : height (Kontsevich.hump 0 (Real.pi / 6)) =
      height (Kontsevich.hump 0 (5 * Real.pi / 6)) :=
    Kontsevich.humpHeight_pi_div_six.trans Kontsevich.humpHeight_five_pi_div_six.symm
  have h4 : Real.cos (Real.pi / 6) = Real.cos (5 * Real.pi / 6) :=
    congrFun (congrArg WithLp.ofLp (h.injOn h1 h2 h3)) 0
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_six] at h4
  have : (0 : ℝ) < Real.sqrt 3 := by positivity
  linarith

/-! ### First properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K K' : Knot.Link I M 1} {h : C^∞⟮I, M; ℝ⟯}

/-- The width does not depend on the choice of the levels between the critical values. -/
theorem heightWidth_eq_sum (hK : IsGeneric K h) {n : ℕ} {c : Fin (n + 1) → ℝ} {r : Fin n → ℝ}
    (hc : StrictMono c) (hrange : range c = h '' criticalPoints K h)
    (hr : ∀ i, c i.castSucc < r i ∧ r i < c i.succ) :
    heightWidth K h = ∑ i, levelCount K h (r i) :=
  hK.heightWidth_eq_sum hc hrange hr

/-- The width is the sum, over the critical points, of the number of points of the knot at the level
of the critical point. -/
theorem heightWidth_eq_finsum (hK : IsGeneric K h) :
    heightWidth K h = ∑ᶠ p ∈ criticalPoints K h, levelCount K h (h p) :=
  hK.heightWidth_eq_finsum

/-- A knot in general position has at least two critical points, and its width is at least their
number. -/
theorem two_le_ncard_criticalPoints (hK : IsGeneric K h) :
    2 ≤ (criticalPoints K h).ncard ∧ (criticalPoints K h).ncard ≤ heightWidth K h :=
  hK.two_le_ncard_criticalPoints

/-- A knot in general position has width `2` exactly when it has two critical points. -/
theorem heightWidth_eq_two_iff (hK : IsGeneric K h) :
    heightWidth K h = 2 ↔ (criticalPoints K h).ncard = 2 :=
  hK.heightWidth_eq_two_iff

/-- The width of a knot is the least width of the isotopic knots in general position. -/
theorem width_le (hKK' : K.IsotopicB K') (hK' : IsGeneric K' h) : width K h ≤ heightWidth K' h :=
  Nat.sInf_le ⟨K', hKK', hK', rfl⟩

/-- A knot is in thin position exactly when it is in general position and no isotopic knot in
general position has a smaller width. -/
theorem isThin_iff : IsThin K h ↔ IsGeneric K h ∧
    ∀ K' : Knot.Link I M 1, K.IsotopicB K' → IsGeneric K' h → heightWidth K h ≤ heightWidth K' h := by
  refine and_congr_right fun hK => ⟨fun he K' hKK' hK' => he ▸ width_le hKK' hK', fun hle => ?_⟩
  refine le_antisymm ?_ (width_le (Knot.Link.IsotopicB.refl K) hK)
  have hne : {w | ∃ K' : Knot.Link I M 1, K.IsotopicB K' ∧ IsGeneric K' h ∧
      w = heightWidth K' h}.Nonempty := ⟨_, K, Knot.Link.IsotopicB.refl K, hK, rfl⟩
  obtain ⟨K', hKK', hK', he⟩ := Nat.sInf_mem hne
  exact (hle K' hKK' hK').trans he.ge

/-- The width of a knot is an isotopy invariant. -/
theorem width_eq_of_isotopic (hKK' : K.IsotopicB K') : width K h = width K' h := by
  unfold width
  congr 1
  ext w
  exact ⟨fun ⟨L, h1, h2, h3⟩ => ⟨L, hKK'.symm.trans h1, h2, h3⟩,
    fun ⟨L, h1, h2, h3⟩ => ⟨L, hKK'.trans h1, h2, h3⟩⟩

end General

/-- The width of a knot in `ℝ³` in general position is at least twice its bridge number. -/
theorem two_mul_bridgeNumber_le
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsGeneric K height) : 2 * Knot.bridgeNumber K ≤ heightWidth K height := by
  have hM := ((isGeneric_height_iff K).1 hK).1
  obtain ⟨h2, hle⟩ := hK.two_le_ncard_criticalPoints
  have h1 : (criticalPoints K height).encard = 2 * (Knot.heightMaxima K).encard := by
    rw [criticalPoints_eq_image K height 0, zero_add,
      ← Knot.encard_critical_eq_two_mul_encard_heightMaxima hM]
    refine InjOn.encard_image fun s hs t ht => injOn_Ico K 0 ?_ ?_
    · rw [zero_add]
      exact hs.1
    · rw [zero_add]
      exact ht.1
  have hfin : (criticalPoints K height).Finite := finite_of_ncard_ne_zero (by omega)
  have hfin' : (Knot.heightMaxima K).Finite := by
    rw [← encard_ne_top_iff]
    intro htop
    rw [htop] at h1
    exact hfin.encard_lt_top.ne h1
  rw [← hfin.cast_ncard_eq, ← hfin'.cast_ncard_eq] at h1
  have h3 := Knot.bridgeNumber_le_of_isMorse (Knot.Link.IsotopicB.refl K) hM
    hfin'.cast_ncard_eq.symm
  have h4 : (criticalPoints K height).ncard = 2 * (Knot.heightMaxima K).ncard := by exact_mod_cast h1
  omega

/-! ### The round circle -/

/-- The round circle of a vertical plane is in general position. -/
theorem isGeneric_roundUnknot : IsGeneric Kontsevich.roundUnknot height := by
  rw [isGeneric_height_iff]
  refine ⟨Kontsevich.isMorse_roundUnknot, ?_⟩
  rintro p ⟨s, rfl, hs⟩ q ⟨t, rfl, ht⟩ (h : Real.sin s = Real.sin t)
  have hs' : Real.cos s = 0 := by
    have : deriv Real.sin s = 0 := hs
    rwa [Real.deriv_sin] at this
  have ht' : Real.cos t = 0 := by
    have : deriv Real.sin t = 0 := ht
    rwa [Real.deriv_sin] at this
  change Kontsevich.roundCurve s = Kontsevich.roundCurve t
  simp only [Kontsevich.roundCurve, hs', ht', h]

/-- The critical points of the height on the round circle of a vertical plane are its lowest and its
highest point. -/
theorem criticalPoints_roundUnknot :
    criticalPoints Kontsevich.roundUnknot height = {!₂[0, 0, -1], !₂[0, 0, 1]} := by
  have hd : ∀ t, deriv (fun s => height (Kontsevich.roundUnknot 0 s)) t = Real.cos t := fun t =>
    congrFun Real.deriv_sin t
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [hd] at ht
    have e := Real.sin_sq_add_cos_sq t
    rw [ht] at e
    change Kontsevich.roundCurve t ∈ _
    simp only [Kontsevich.roundCurve, ht]
    rcases mul_eq_zero.1 (show (Real.sin t + 1) * (Real.sin t - 1) = 0 by linear_combination e)
      with h | h
    · rw [eq_neg_of_add_eq_zero_left h]
      exact Or.inl rfl
    · rw [sub_eq_zero.1 h]
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨-(Real.pi / 2), ?_, ?_⟩
      · change Kontsevich.roundCurve _ = _
        simp [Kontsevich.roundCurve]
      · rw [hd, Real.cos_neg, Real.cos_pi_div_two]
    · refine ⟨Real.pi / 2, ?_, ?_⟩
      · change Kontsevich.roundCurve _ = _
        simp [Kontsevich.roundCurve]
      · rw [hd, Real.cos_pi_div_two]

/-- The round circle of a vertical plane has width `2`. -/
theorem heightWidth_roundUnknot : heightWidth Kontsevich.roundUnknot height = 2 := by
  rw [isGeneric_roundUnknot.heightWidth_eq_two_iff, criticalPoints_roundUnknot]
  refine ncard_pair fun h => ?_
  have h1 : (-1 : ℝ) = 1 := congrFun (congrArg WithLp.ofLp h) 2
  norm_num at h1

/-- The round circle of a vertical plane is in thin position. -/
theorem isThin_roundUnknot : IsThin Kontsevich.roundUnknot height :=
  isThin_iff.2 ⟨isGeneric_roundUnknot, fun _ _ hK' =>
    heightWidth_roundUnknot ▸ hK'.two_le_heightWidth⟩

/-! ### The wavy circle -/

/-- The height along the wavy circle. -/
theorem height_wavyCircle : (fun s => height (wavyCircle 0 s)) = wave := by
  funext s
  exact one_mul (wave s)

/-- The critical points of the height on the wavy circle. -/
theorem criticalPoints_wavyCircle : criticalPoints wavyCircle height =
    range fun i : Fin 4 => wavyCircle 0 (waveCritical i.castSucc) :=
  criticalPoints_eq_range strictMono_waveCritical rfl
    (by rw [height_wavyCircle]; exact deriv_wave_waveCritical)
    (by rw [height_wavyCircle]; exact deriv_wave_ne_zero)

/-- The wavy circle is in general position. -/
theorem isGeneric_wavyCircle : IsGeneric wavyCircle height := by
  refine ⟨fun t => not_isCriticalPoint_height _, fun t ht => ?_, ?_⟩
  · rw [height_wavyCircle] at ht ⊢
    rw [(hasDerivAt_deriv_wave t).deriv]
    rcases cos_sin_of_deriv_wave_eq_zero ht with h | h | h | h <;>
      · rw [h.1, h.2]
        norm_num
  · rw [criticalPoints_wavyCircle]
    rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ hij
    have hij' : wave (waveCritical i.castSucc) = wave (waveCritical j.castSucc) := by
      have h1 := congrFun height_wavyCircle (waveCritical i.castSucc)
      have h2 := congrFun height_wavyCircle (waveCritical j.castSucc)
      exact h1.symm.trans (hij.trans h2)
    rw [wave_waveCritical, wave_waveCritical] at hij'
    have : i = j := by
      revert hij'
      fin_cases i <;> fin_cases j <;> simp [waveValue] <;> norm_num
    rw [this]

/-- The number of points of the wavy circle at a level. -/
theorem levelCount_wavyCircle (r : ℝ) : levelCount wavyCircle height r =
    {i : Fin 4 | r = waveValue i.castSucc ∨
      r ∈ uIoo (waveValue i.castSucc) (waveValue i.succ)}.ncard := by
  have h : ∀ i, height (wavyCircle 0 (waveCritical i)) = waveValue i := fun i =>
    (congrFun height_wavyCircle (waveCritical i)).trans (wave_waveCritical i)
  rw [levelCount_eq_arcs strictMono_waveCritical rfl
    (by rw [height_wavyCircle]; exact deriv_wave_ne_zero)]
  simp only [h]

/-- The wavy circle has two points at the level `0`, four at the level `2` and two at the level
`5`. -/
theorem levelCount_wavyCircle_levels : levelCount wavyCircle height 0 = 2 ∧
    levelCount wavyCircle height 2 = 4 ∧ levelCount wavyCircle height 5 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [levelCount_wavyCircle, show {i : Fin 4 | (0 : ℝ) = waveValue i.castSucc ∨
      (0 : ℝ) ∈ uIoo (waveValue i.castSucc) (waveValue i.succ)} = {0, 3} from ?_]
    · exact ncard_pair (by decide)
    ext i
    fin_cases i <;> simp [waveValue, uIoo] <;> norm_num
  · rw [levelCount_wavyCircle, show {i : Fin 4 | (2 : ℝ) = waveValue i.castSucc ∨
      (2 : ℝ) ∈ uIoo (waveValue i.castSucc) (waveValue i.succ)} = univ from ?_]
    · rw [ncard_univ, Nat.card_fin]
    ext i
    fin_cases i <;> simp [waveValue, uIoo] <;> norm_num
  · rw [levelCount_wavyCircle, show {i : Fin 4 | (5 : ℝ) = waveValue i.castSucc ∨
      (5 : ℝ) ∈ uIoo (waveValue i.castSucc) (waveValue i.succ)} = {2, 3} from ?_]
    · exact ncard_pair (by decide)
    ext i
    fin_cases i <;> simp [waveValue, uIoo] <;> norm_num

/-- The wavy circle has width `2 + 4 + 2 = 8`. -/
theorem heightWidth_wavyCircle : heightWidth wavyCircle height = 8 := by
  have hmono : StrictMono ![(-237 / 13 : ℝ), 1, 21 / 5, 15] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp <;> norm_num
  have hrange : range ![(-237 / 13 : ℝ), 1, 21 / 5, 15] =
      height '' criticalPoints wavyCircle height := by
    have h : ∀ i, height (wavyCircle 0 (waveCritical i)) = waveValue i := fun i =>
      (congrFun height_wavyCircle (waveCritical i)).trans (wave_waveCritical i)
    rw [criticalPoints_wavyCircle, ← range_comp]
    simp only [Function.comp_def, h]
    ext x
    simp [waveValue, Fin.exists_fin_succ]
    tauto
  rw [isGeneric_wavyCircle.heightWidth_eq_sum (r := ![(0 : ℝ), 2, 5]) hmono hrange fun i => by
    fin_cases i <;> simp <;> norm_num]
  obtain ⟨h0, h1, h2⟩ := levelCount_wavyCircle_levels
  simp only [Fin.sum_univ_three]
  change levelCount wavyCircle height 0 + levelCount wavyCircle height 2 +
    levelCount wavyCircle height 5 = 8
  rw [h0, h1, h2]

/-- The wavy circle is in general position but not in thin position: the round circle is isotopic
to it and has a smaller width. -/
theorem not_isThin_wavyCircle : ¬ IsThin wavyCircle height := by
  intro h
  have h1 := (isThin_iff.1 h).2 Kontsevich.roundUnknot
    (unknot_isotopic_wavyCircle.symm.trans Kontsevich.Invariance.unknot_isotopic_roundUnknot)
    isGeneric_roundUnknot
  rw [heightWidth_wavyCircle, heightWidth_roundUnknot] at h1
  norm_num at h1

/-! ### The three-sphere -/

/-- The critical points of the height on the three-sphere are its two poles. -/
theorem isCriticalPoint_sphereHeight_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold.IsCriticalPoint (𝓡 3) sphereHeight x ↔
      (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 ∨
        (x : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 (-1) :=
  ThinPosition.isCriticalPoint_sphereHeight_iff x

/-- A knot of `ℝ³ ⊂ S³` is in general position exactly when it misses the origin, the critical points
of the square of the distance from the origin along it are non-degenerate, and different ones have
different distances from the origin. -/
theorem isGeneric_toSphere_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsGeneric K.toSphere sphereHeight ↔ (∀ t, K 0 t ≠ 0) ∧
      (∀ t, deriv (fun s => ‖K 0 s‖ ^ 2) t = 0 → deriv (deriv fun s => ‖K 0 s‖ ^ 2) t ≠ 0) ∧
        ∀ s t, deriv (fun r => ‖K 0 r‖ ^ 2) s = 0 → deriv (fun r => ‖K 0 r‖ ^ 2) t = 0 →
          ‖K 0 s‖ = ‖K 0 t‖ → K 0 s = K 0 t := by
  rw [isGeneric_sphereHeight_iff]
  refine and_congr (forall_congr' (Published3.LastCoordinate.apply_ne_iff K 0))
    (and_congr (forall_congr' fun t => ?_) (forall₂_congr fun s t => ?_))
  · refine imp_congr_ctx (Published3.LastCoordinate.deriv_eq_zero_iff K 0 t) fun ht => not_congr ?_
    exact Published3.LastCoordinate.deriv_deriv_eq_zero_iff K 0 t ht
  · exact imp_congr (Published3.LastCoordinate.deriv_eq_zero_iff K 0 s)
      (imp_congr (Published3.LastCoordinate.deriv_eq_zero_iff K 0 t)
        (imp_congr (Published3.LastCoordinate.apply_eq_apply_iff K 0 0 s t) Knot.stereoInv_injective.eq_iff))

/-- In the plane `z = 0` of `ℝ³ ⊂ S³` the ellipse with centre
`(c, 0, 0)` and half axes `a` and `1` is in general position exactly when `|a² - 1| < |a c|` and
`|c| ≠ |a|`.  For `|c| = |a|` it passes through a pole.  For `|a c| < |a² - 1|` two points
`(x, y, 0)` and `(x, -y, 0)` with `y ≠ 0` are critical and at the same height.  For
`|a c| = |a² - 1|` one critical point is degenerate, or the height is constant.  So the unit circle
about the origin is not in general position, while every other unit circle of the plane with its
centre on the axis `y = 0` is, if it misses the origin. -/
theorem exists_ellipse_isGeneric_iff (c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i t, K i t = !₂[c + a * Real.cos t, Real.sin t, 0]) ∧
        (IsGeneric K.toSphere sphereHeight ↔ |a ^ 2 - 1| < |a * c| ∧ |c| ≠ |a|) := by
  obtain ⟨K, hK⟩ := Published3.LastCoordinate.exists_ellipse c ha
  refine ⟨K, hK, ?_⟩
  rw [isGeneric_toSphere_iff]
  simp only [hK, Published3.LastCoordinate.deriv_norm_sq_ellipse, Published3.LastCoordinate.deriv_deriv_norm_sq_ellipse]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨not_le.1 fun h => ?_, fun h => ?_⟩
    · obtain ⟨t, ht⟩ : ∃ t, a * c + (a ^ 2 - 1) * Real.cos t = 0 := by
        by_cases h0 : a ^ 2 - 1 = 0
        · rw [h0, abs_zero] at h
          exact ⟨0, by rw [h0, abs_eq_zero.1 (le_antisymm h (abs_nonneg _))]; ring⟩
        · have h4 := abs_le.1 ((abs_div _ _).trans_le
            (div_le_one_of_le₀ h (abs_nonneg (a ^ 2 - 1))))
          refine ⟨Real.arccos (-(a * c / (a ^ 2 - 1))), ?_⟩
          rw [Real.cos_arccos (by linarith) (by linarith)]
          field_simp
          ring
      have h4 := h3 t (-t) (by rw [ht, mul_zero]) (by rw [Real.cos_neg, ht, mul_zero])
        (by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Published3.LastCoordinate.norm_sq_ellipse,
              Published3.LastCoordinate.norm_sq_ellipse]; simp)
      have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h4
      have h6 : Real.sin t = 0 := by
        simp at h5
        linarith
      exact h2 t (by rw [ht, mul_zero]) (by rw [ht, h6]; ring)
    · rcases abs_eq_abs.1 h with h | h
      · refine h1 Real.pi ?_
        ext i
        fin_cases i <;> simp [h]
      · refine h1 0 ?_
        ext i
        fin_cases i <;> simp [h]
  · rintro ⟨h1, h2⟩
    have hc : ∀ t : ℝ, -2 * Real.sin t * (a * c + (a ^ 2 - 1) * Real.cos t) = 0 →
        Real.sin t = 0 ∧ (Real.cos t = 1 ∨ Real.cos t = -1) := by
      intro t h
      have h3 : Real.sin t = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · simpa using h
        · have h4 : |a * c| ≤ |a ^ 2 - 1| := by
            rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)
          exact absurd h4 (not_le.2 h1)
      exact ⟨h3, Real.sin_eq_zero_iff_cos_eq.1 h3⟩
    refine ⟨fun t h => ?_, fun t h h4 => ?_, fun s t hs ht h => ?_⟩
    · have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp at h3 h4
      rcases Real.sin_eq_zero_iff_cos_eq.1 h4 with h5 | h5
      · exact h2 (by rw [eq_neg_of_add_eq_zero_left h3, h5, mul_one, abs_neg])
      · exact h2 (by rw [eq_neg_of_add_eq_zero_left h3, h5, mul_neg_one, neg_neg])
    · have h5 : a * c + (a ^ 2 - 1) * Real.cos t = 0 := by
        rw [(hc t h).1] at h4
        rcases (hc t h).2 with h6 | h6 <;> rw [h6] at h4 ⊢ <;> linarith
      refine h1.ne' ?_
      rw [eq_neg_of_add_eq_zero_left h5, abs_neg, abs_mul]
      rcases (hc t h).2 with h6 | h6 <;> simp [h6]
    · have h3 : (c + a * Real.cos s) ^ 2 + Real.sin s ^ 2 =
          (c + a * Real.cos t) ^ 2 + Real.sin t ^ 2 := by
        rw [← Published3.LastCoordinate.norm_sq_ellipse, ← Published3.LastCoordinate.norm_sq_ellipse, h]
      rw [(hc s hs).1, (hc t ht).1] at h3
      have h0 : a * c ≠ 0 := abs_pos.1 ((abs_nonneg _).trans_lt h1)
      have h4 : Real.cos s = Real.cos t := by
        rcases (hc s hs).2 with h5 | h5 <;> rcases (hc t ht).2 with h6 | h6 <;> rw [h5, h6] at h3 ⊢
        · exact absurd (by linarith) h0
        · exact absurd (by linarith) h0
      rw [h4, (hc s hs).1, (hc t ht).1]

/-- The height along the small circle. -/
theorem sphereHeight_smallCircle :
    (fun s => sphereHeight (smallCircle 0 s)) = fun s => 4 / 5 * Real.sin s :=
  rfl

/-- The derivative of the height along the small circle. -/
theorem deriv_sphereHeight_smallCircle :
    deriv (fun s => sphereHeight (smallCircle 0 s)) = fun s => 4 / 5 * Real.cos s :=
  funext fun s => ((Real.hasDerivAt_sin s).const_mul _).deriv

/-- The critical points of the height on the small circle are its lowest and its highest point. -/
theorem coe_image_criticalPoints_smallCircle :
    Subtype.val '' criticalPoints smallCircle sphereHeight =
      {!₂[3 / 5, 0, 0, -4 / 5], !₂[3 / 5, 0, 0, 4 / 5]} := by
  ext p
  constructor
  · rintro ⟨-, ⟨t, rfl, ht⟩, rfl⟩
    have hc : Real.cos t = 0 := by
      rw [deriv_sphereHeight_smallCircle] at ht
      linarith
    have e := Real.sin_sq_add_cos_sq t
    rw [hc] at e
    change smallCircleCurve t ∈ _
    simp only [smallCircleCurve, hc]
    rcases mul_self_eq_one_iff.1 (show Real.sin t * Real.sin t = 1 by linarith) with h | h
    · rw [h, mul_zero, mul_one]
      exact Or.inr rfl
    · rw [h, mul_zero, show (4 / 5 * -1 : ℝ) = -4 / 5 by norm_num]
      exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine ⟨_, ⟨-(Real.pi / 2), rfl, ?_⟩, ?_⟩
      · rw [deriv_sphereHeight_smallCircle]
        simp
      · change smallCircleCurve _ = _
        simp [smallCircleCurve, neg_div]
    · refine ⟨_, ⟨Real.pi / 2, rfl, ?_⟩, ?_⟩
      · rw [deriv_sphereHeight_smallCircle]
        simp
      · change smallCircleCurve _ = _
        simp [smallCircleCurve]

/-- The small circle is in general position with respect to the height of the three-sphere. -/
theorem isGeneric_smallCircle : IsGeneric smallCircle sphereHeight := by
  have hcos : ∀ t, deriv (fun s => sphereHeight (smallCircle 0 s)) t = 0 → Real.cos t = 0 := by
    intro t ht
    rw [deriv_sphereHeight_smallCircle] at ht
    linarith
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [isCriticalPoint_sphereHeight_iff] at ht
    rcases ht with h | h <;>
      · have h1 : (3 / 5 : ℝ) = if (0 : Fin 4) = 3 then _ else 0 :=
          (congrFun (congrArg WithLp.ofLp h) 0).trans (PiLp.single_apply ..)
        rw [if_neg (by decide)] at h1
        norm_num at h1
  · have e := Real.sin_sq_add_cos_sq t
    rw [hcos t ht] at e
    rw [deriv_sphereHeight_smallCircle, ((Real.hasDerivAt_cos t).const_mul (4 / 5)).deriv]
    intro h0
    rw [show Real.sin t = 0 by linarith] at e
    norm_num at e
  · rintro - ⟨s, rfl, hs⟩ - ⟨t, rfl, ht⟩ (h : 4 / 5 * Real.sin s = 4 / 5 * Real.sin t)
    apply Subtype.ext
    change smallCircleCurve s = smallCircleCurve t
    simp only [smallCircleCurve, hcos s hs, hcos t ht, h]

/-- The small circle has width `2` and is in thin position. -/
theorem isThin_smallCircle :
    heightWidth smallCircle sphereHeight = 2 ∧ IsThin smallCircle sphereHeight := by
  have h2 : heightWidth smallCircle sphereHeight = 2 := by
    rw [isGeneric_smallCircle.heightWidth_eq_two_iff,
      ← ncard_image_of_injective _ Subtype.val_injective, coe_image_criticalPoints_smallCircle]
    refine ncard_pair fun h => ?_
    have h1 : (-4 / 5 : ℝ) = 4 / 5 := congrFun (congrArg WithLp.ofLp h) 3
    norm_num at h1
  exact ⟨h2, isThin_iff.2 ⟨isGeneric_smallCircle, fun _ _ hK' => h2 ▸ hK'.two_le_heightWidth⟩⟩

end

end Published2.ThinPosition.Sanity
