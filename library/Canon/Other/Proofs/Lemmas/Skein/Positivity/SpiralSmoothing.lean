import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralWindow

/-!
# The resolution of a linear double point of a symmetric loop

In the chart of a band at a linear double point the loop is a pair of crossed lines, the reflected
loop their smoothing to two graphs over the ordinate and the capped halves the other smoothing. So
the class of the loop is that of the reflected loop plus the product of those of the halves.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.SymmetricLoop

open ClassicalSkeinAlgebra Skein.Torus

variable {S : MarkedSurface} {B : LoopBand S} {L M : SymmetricLoop} {v₀ r a η : ℝ} {m : ℤ}

/-- The chart of a band round a linear double point. -/
def crossingMap (B : LoopBand S) (L : SymmetricLoop) (v₀ r a : ℝ) (m : ℤ)
    (z : EuclideanSpace ℝ (Fin 2)) : S.carrier :=
  B.toFun (planePoint (m + a * (r / 4 * squash (z 1))) (L.y (v₀ + r / 4 * squash (z 0))))

lemma IsLinearAt.abs_squash_lt (h : L.IsLinearAt v₀ r a m) (w : ℝ) :
    |r / 4 * squash w| < 3 * r / 4 := by
  rw [abs_mul, abs_of_pos (by linarith [h.pos] : 0 < r / 4)]
  nlinarith [squash_abs_lt w, h.pos]

lemma IsLinearAt.mem_Ioo (h : L.IsLinearAt v₀ r a m) (w : ℝ) :
    v₀ + r / 4 * squash w ∈ Ioo (0 : ℝ) 1 := by
  have := abs_lt.1 (h.abs_squash_lt w)
  exact ⟨by linarith [h.lt, h.pos], by linarith [h.lt_one, h.pos]⟩

lemma IsLinearAt.abs_slope_lt (h : L.IsLinearAt v₀ r a m) (w : ℝ) :
    |a * (r / 4 * squash w)| < 1 / 2 := by
  rw [abs_mul]
  nlinarith [h.slope_small, h.abs_squash_lt w, abs_nonneg a, h.pos]

lemma IsLinearAt.abscissa_sub (h : L.IsLinearAt v₀ r a m) (w : ℝ) :
    L.x (v₀ + r / 4 * squash w) - m = a * (r / 4 * squash w) := by
  rw [h.eq _ (by rw [add_sub_cancel_left]; linarith [h.abs_squash_lt w, h.pos])]; ring

lemma IsLinearAt.abs_eq_of_abs_eq (h : L.IsLinearAt v₀ r a m) {x y : ℝ}
    (e : |a * (r / 4 * squash x)| = |a * (r / 4 * squash y)|) : |x| = |y| := by
  have hr : r / 4 ≠ 0 := by linarith [h.pos]
  rw [abs_mul, abs_mul a, mul_right_inj' (abs_ne_zero.2 h.slope_ne), abs_mul, abs_mul (r / 4),
    mul_right_inj' (abs_ne_zero.2 hr), abs_squash, abs_squash] at e
  exact strictMono_squash.injective e

/-- Two small numbers whose distances from the even numbers agree have one absolute value. -/
lemma abs_eq_of_add_even {x y : ℝ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) {k : ℤ}
    (h : |x + 2 * k| = |y|) : k = 0 ∧ |x| = |y| := by
  rw [abs_lt] at hx
  have h1 := abs_lt.1 (h.trans_lt hy)
  have hk : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [← Int.cast_abs] at hk
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
  exact ⟨rfl, by simpa using h⟩

lemma half_le_abs_squash {x : ℝ} (h : 1 / 2 ≤ |x|) : 1 / 2 ≤ |squash x| := by
  rw [abs_squash]
  calc (1 / 2 : ℝ) = squash (1 / 2) := (squash_eq_self (by norm_num)).symm
    _ ≤ _ := strictMono_squash.monotone h

lemma bendWidth_squash (x : ℝ) : bendWidth (squash x) = squash (bendWidth x) := by
  rcases lt_or_ge |x| (1 / 2) with h | h
  · rw [squash_eq_self (show |x| ≤ 1 by linarith), squash_eq_self (by
      rw [abs_of_pos (bendWidth_pos x)]; linarith [bendWidth_le x])]
  · rw [bendWidth_of_le_abs (by linarith [half_le_abs_squash h]),
      bendWidth_of_le_abs (by linarith), abs_squash]

/-- The parameter of a cap in the chart. -/
lemma capParam_squash (hr : 0 < r) (hη : η = 1 ∨ η = -1) (z : ℝ) :
    capParam v₀ r η bendWidth (v₀ + η * (r / 4 * |squash z|)) =
      v₀ + r / 4 * squash (η * bendWidth z) := by
  have habs : |η * (r / 4 * |squash z|)| = r / 4 * |squash z| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 4 * |squash z|)]
    rcases hη with rfl | rfl <;> simp
  have hneg : squash (η * bendWidth z) = η * squash (bendWidth z) := by
    rcases hη with rfl | rfl <;> simp [squash_neg]
  have hw : bendWidth (4 * (η * (r / 4 * |squash z|)) / r) = bendWidth (squash z) := by
    rw [show 4 * (η * (r / 4 * |squash z|)) / r = η * |squash z| by field_simp]
    rcases abs_choice (squash z) with e | e <;> rcases hη with rfl | rfl <;>
      simp [e, bendWidth_neg]
  rw [hneg, capParam, add_sub_cancel_left, habs, hw]
  rcases lt_or_ge |squash z| (1 / 2) with h | h
  · rw [if_pos (by nlinarith), bendWidth_squash]
    ring
  · rw [if_neg (by nlinarith), ← bendWidth_squash, bendWidth_of_le_abs (by linarith)]
    ring

/-- The chart as coordinates onto the plane. -/
lemma exists_crossing_coords (hL : L.IsIncreasing) (h : L.IsLinearAt v₀ r a m) :
    ∃ κ : PlaneCoords S, κ.target = univ ∧ κ.invFun = crossingMap B L v₀ r a m ∧
      κ.source = range (crossingMap B L v₀ r a m) ∧ κ.source ⊆ S.freePoints := by
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    planePoint (m + a * (r / 4 * squash (z 1))) (L.y (v₀ + r / 4 * squash (z 0)))
  have hc : ∀ k : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.2 fun z => contDiffAt_planePoint
    (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
      (contDiff_squash.comp (hc 1))))).contDiffAt
    (L.contDiff_y.comp (contDiff_const.add (contDiff_const.mul
      (contDiff_squash.comp (hc 0))))).contDiffAt
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (B.toFun ∘ Ψ) := B.contMDiff.comp hΨ.contMDiff
  have hr : r / 4 ≠ 0 := by linarith [h.pos]
  have hinj : Function.Injective (B.toFun ∘ Ψ) := fun z w e => by
    obtain ⟨hy, k, hk⟩ := B.toFun_eq_iff.1 e
    have e0 := hL.strictMonoOn.injOn (Ioo_subset_Icc_self (h.mem_Ioo _))
      (Ioo_subset_Icc_self (h.mem_Ioo _)) hy
    have e1 := strictMono_squash.injective (mul_left_cancel₀ hr (add_left_cancel e0))
    have hk' : |a * (r / 4 * squash (z 1)) + 2 * k| = |a * (r / 4 * squash (w 1))| :=
      congrArg abs (by linarith)
    obtain ⟨rfl, -⟩ := abs_eq_of_add_even (h.abs_slope_lt _) (h.abs_slope_lt _) hk'
    simp only [Int.cast_zero, mul_zero, add_zero, add_right_inj, mul_right_inj' h.slope_ne,
      mul_right_inj' hr] at hk
    exact plane_ext e1 (strictMono_squash.injective hk).symm
  have himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (B.toFun ∘ Ψ) z) := fun z => by
    have hd := (hΨ.differentiable (by simp) z).hasFDerivAt
    have hlin : Function.Injective (fderiv ℝ Ψ z) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hline : ∀ k : Fin 2, HasDerivAt (fun t : ℝ => squash ((z + t • v) k))
          (deriv squash (z k) * v k) 0 := fun k => by
        have h2 : HasDerivAt (fun t : ℝ => (z + t • v) k) (v k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (z k)
        have h3 : HasDerivAt squash (deriv squash (z k)) ((z + (0 : ℝ) • v) k) := by
          simpa using (contDiff_squash.differentiable (by simp) (z k)).hasDerivAt
        exact h3.comp (0 : ℝ) h2
      have h1 : HasDerivAt (fun t : ℝ => Ψ (z + t • v))
          (planePoint (a * (r / 4 * (deriv squash (z 1) * v 1)))
            (deriv L.y (v₀ + r / 4 * squash (z 0)) * (r / 4 * (deriv squash (z 0) * v 0)))) 0 := by
        refine SmoothDisc.hasDerivAt_planePoint
          ((((hline 1).const_mul (r / 4)).const_mul a).const_add _) ?_
        refine HasDerivAt.comp (0 : ℝ) ?_ (((hline 0).const_mul (r / 4)).const_add v₀)
        simpa using (L.contDiff_y.differentiable (by simp) _).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Ψ (z + t • v)) (fderiv ℝ Ψ z v) 0 := by
        have hz : HasFDerivAt Ψ (fderiv ℝ Ψ z) (z + (0 : ℝ) • v) := by simpa using hd
        have hs : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        exact hz.comp_hasDerivAt (f := fun t : ℝ => z + t • v) 0 hs
      have e := h1.unique (hv ▸ h2)
      refine plane_ext ?_ ?_
      · have := congrArg (· 1) e
        simp [hr, (hL _ (h.mem_Ioo (z 0))).ne', (deriv_squash_pos (z 0)).ne'] at this
        simpa using this
      · have := congrArg (· 0) e
        simp [hr, h.slope_ne, (deriv_squash_pos (z 1)).ne'] at this
        simpa using this
    rw [((B.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hasMFDerivAt_iff_hasFDerivAt.2 hd) |>.mfderiv]
    exact (B.injective_differential (Ψ z)).comp hlin
  obtain ⟨κ, hκt, hκi, hκs⟩ :=
    exists_coords_of_immersion hψ hinj himm fun z => B.mem_freePoints _
  exact ⟨κ, hκt, hκi, hκs, hκs.le.trans (range_subset_iff.2 fun z => B.mem_freePoints _)⟩

lemma mem_range_crossingMap {X w₀ w₁ : ℝ} (k : ℤ) (h0 : |w₀| < 1) (h1 : |w₁| < 1)
    (h : |X - m + 2 * k| = |a * (r / 4 * w₁)|) :
    B.toFun (planePoint X (L.y (v₀ + r / 4 * w₀))) ∈ range (crossingMap B L v₀ r a m) := by
  obtain ⟨w, hw, hw'⟩ : ∃ w, |w| < 1 ∧ X - m + 2 * k = a * (r / 4 * w) := by
    rcases abs_eq_abs.1 h with h | h
    · exact ⟨w₁, h1, h⟩
    · exact ⟨-w₁, by rwa [abs_neg], by rw [h]; ring⟩
  refine ⟨planePoint w₀ w, B.toFun_eq_iff.2 ⟨?_, -k, ?_⟩⟩
  · simp [squash_eq_self h0.le]
  · simp [squash_eq_self hw.le]; linarith

lemma crossingMap_mem_iff (M : SymmetricLoop) (z : EuclideanSpace ℝ (Fin 2)) :
    crossingMap B L v₀ r a m z ∈ (M.diagram B).image ↔ ∃ u ∈ Icc (0 : ℝ) 1,
      M.y u = L.y (v₀ + r / 4 * squash (z 0)) ∧
        ∃ k : ℤ, |a * (r / 4 * squash (z 1)) + 2 * k| = |M.x u - m| := by
  rw [crossingMap, mem_image_diagram_iff M B m]
  simp only [add_sub_cancel_left]

/-- In the chart the loop is the pair of crossed diagonals. -/
lemma crossingMap_mem_self (hL : L.IsIncreasing) (h : L.IsLinearAt v₀ r a m)
    (z : EuclideanSpace ℝ (Fin 2)) :
    crossingMap B L v₀ r a m z ∈ (L.diagram B).image ↔ |z 1| = |z 0| := by
  rw [crossingMap_mem_iff]
  constructor
  · rintro ⟨u, hu, hy, k, hk⟩
    obtain rfl := hL.strictMonoOn.injOn hu (Ioo_subset_Icc_self (h.mem_Ioo _)) hy
    rw [h.abscissa_sub] at hk
    exact h.abs_eq_of_abs_eq (abs_eq_of_add_even (h.abs_slope_lt _) (h.abs_slope_lt _) hk).2
  · intro e
    refine ⟨_, Ioo_subset_Icc_self (h.mem_Ioo (z 0)), rfl, 0, ?_⟩
    rw [h.abscissa_sub]
    simp only [Int.cast_zero, mul_zero, add_zero, abs_mul, abs_squash, e]

/-- In the chart the reflected loop is two graphs over the first axis. -/
lemma crossingMap_mem_reflected (hL : L.IsIncreasing) (h : L.IsLinearAt v₀ r a m)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, M.y u = L.y u ∧
      (r / 8 ≤ |u - v₀| → |M.x u - m| = |L.x u - m|) ∧
      (|u - v₀| < r → M.x u - m = -(a * (r / 4 * bendWidth (4 * (u - v₀) / r)))))
    (z : EuclideanSpace ℝ (Fin 2)) :
    crossingMap B L v₀ r a m z ∈ (M.diagram B).image ↔ |z 1| = bendWidth (z 0) := by
  have hr := h.pos
  have hx : M.x (v₀ + r / 4 * squash (z 0)) - m =
      -(a * (r / 4 * squash (bendWidth (z 0)))) := by
    rw [(hM _ (Ioo_subset_Icc_self (h.mem_Ioo _))).2.2
        (by rw [add_sub_cancel_left]; linarith [h.abs_squash_lt (z 0)]),
      show 4 * (v₀ + r / 4 * squash (z 0) - v₀) / r = squash (z 0) by field_simp; ring,
      bendWidth_squash]
  rw [crossingMap_mem_iff]
  constructor
  · rintro ⟨u, hu, hy, k, hk⟩
    rw [(hM u hu).1] at hy
    obtain rfl := hL.strictMonoOn.injOn hu (Ioo_subset_Icc_self (h.mem_Ioo _)) hy
    rw [hx, abs_neg] at hk
    rw [h.abs_eq_of_abs_eq (abs_eq_of_add_even (h.abs_slope_lt _) (h.abs_slope_lt _) hk).2,
      abs_of_pos (bendWidth_pos _)]
  · intro e
    refine ⟨_, Ioo_subset_Icc_self (h.mem_Ioo (z 0)),
      (hM _ (Ioo_subset_Icc_self (h.mem_Ioo _))).1, 0, ?_⟩
    rw [hx]
    simp only [Int.cast_zero, mul_zero, add_zero, abs_neg, abs_mul, abs_squash, e,
      abs_of_pos (bendWidth_pos _)]

/-- A parameter of a cap is one of the loop, strictly on its side of the double point. -/
lemma capParam_mem (h : L.IsLinearAt v₀ r a m) (hη : η = 1 ∨ η = -1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ η * (u - v₀)) :
    capParam v₀ r η bendWidth u ∈ Icc (0 : ℝ) 1 ∧
      0 < η * (capParam v₀ r η bendWidth u - v₀) := by
  have hr := h.pos
  rcases lt_or_ge |u - v₀| (r / 8) with h' | h'
  · have h1 := isCapWidth_bendWidth.lt_half _ (abs_scaled_lt hr h')
    have h2 := bendWidth_pos (4 * (u - v₀) / r)
    rw [capParam, if_pos h']
    refine ⟨?_, ?_⟩
    · rcases hη with rfl | rfl <;> constructor <;> nlinarith [h.lt, h.lt_one]
    · rcases hη with rfl | rfl <;> nlinarith [mul_pos hr h2]
  · rw [capParam, if_neg h'.not_gt]
    refine ⟨hu, lt_of_le_of_ne hs fun e => ?_⟩
    rcases mul_eq_zero.1 e.symm with e | e
    · rcases hη with rfl | rfl <;> norm_num at e
    · rw [e, abs_zero] at h'; linarith

/-- In the chart a capped half is one turned graph over the second axis. -/
lemma crossingMap_mem_capped (hL : L.IsIncreasing) (h : L.IsLinearAt v₀ r a m)
    (hη : η = 1 ∨ η = -1) {p q : ℝ} (hq : 0 < q)
    (hA : ∀ v ∈ Icc (0 : ℝ) 1, p + q * v ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ η * (p + q * v - v₀))
    (hA' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ η * (u - v₀) → (u - p) / q ∈ Icc (0 : ℝ) 1)
    (hM : ∀ v ∈ Icc (0 : ℝ) 1, M.x v = L.x (p + q * v) ∧
      M.y v = L.y (capParam v₀ r η bendWidth (p + q * v)))
    (z : EuclideanSpace ℝ (Fin 2)) :
    crossingMap B L v₀ r a m z ∈ (M.diagram B).image ↔ z 0 = η * bendWidth (z 1) := by
  have hr := h.pos
  rw [crossingMap_mem_iff]
  constructor
  · rintro ⟨v, hv, hy, k, hk⟩
    obtain ⟨hu, hs⟩ := hA v hv
    rw [(hM v hv).1] at hk
    rw [(hM v hv).2] at hy
    set u := p + q * v
    have e := hL.strictMonoOn.injOn (capParam_mem h hη hu hs).1
      (Ioo_subset_Icc_self (h.mem_Ioo _)) hy
    have hsm : |u - v₀| < r := by
      by_contra hge
      rw [capParam, if_neg (by linarith [not_lt.1 hge])] at e
      rw [e, add_sub_cancel_left] at hge
      linarith [h.abs_squash_lt (z 0)]
    rw [h.eq u hsm, add_sub_cancel_left] at hk
    have h2 := (abs_eq_of_add_even (h.abs_slope_lt _) (by
      rw [abs_mul]; nlinarith [h.slope_small, abs_nonneg a]) hk).2
    rw [abs_mul, abs_mul a, mul_right_inj' (abs_ne_zero.2 h.slope_ne), abs_mul,
      abs_of_pos (by linarith : 0 < r / 4)] at h2
    have hu' : u = v₀ + η * (r / 4 * |squash (z 1)|) := by
      rcases hη with rfl | rfl
      · rw [one_mul] at hs; rw [abs_of_nonneg hs] at h2; linarith
      · rw [abs_of_nonpos (show u - v₀ ≤ 0 by linarith)] at h2; linarith
    rw [hu', capParam_squash hr hη] at e
    exact (strictMono_squash.injective
      (mul_left_cancel₀ (by positivity) (add_left_cancel e))).symm
  · intro e
    have hb : |η * (r / 4 * |squash (z 1)|)| < 3 * r / 4 := by
      rw [abs_mul, abs_mul, abs_abs, ← abs_mul (r / 4)]
      rcases hη with rfl | rfl <;> simpa using h.abs_squash_lt (z 1)
    have hb' := abs_lt.1 hb
    have hu : v₀ + η * (r / 4 * |squash (z 1)|) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [h.lt], by linarith [h.lt_one]⟩
    have hs : 0 ≤ η * (v₀ + η * (r / 4 * |squash (z 1)|) - v₀) := by
      rw [add_sub_cancel_left, ← mul_assoc]
      rcases hη with rfl | rfl <;> norm_num <;> positivity
    have hv := hA' _ hu hs
    refine ⟨_, hv, ?_, 0, ?_⟩
    · rw [(hM _ hv).2, mul_div_cancel₀ _ hq.ne', add_sub_cancel, capParam_squash hr hη, ← e]
    · rw [(hM _ hv).1, mul_div_cancel₀ _ hq.ne', add_sub_cancel,
        h.eq _ (by rw [add_sub_cancel_left]; linarith)]
      rcases hη with rfl | rfl <;> simp [abs_mul]

lemma exists_eq_toFun {P : S.carrier} (h : P ∈ (M.diagram B).image) :
    ∃ X Y, P = B.toFun (planePoint X Y) := by
  obtain ⟨u, -, h | h⟩ := (M.mem_image_diagram B).1 h <;> exact ⟨_, _, h.symm⟩

/-- Near the double point the points of the loop lie in the chart. -/
lemma mem_range_of_near (h : L.IsLinearAt v₀ r a m) {X u : ℝ} {k : ℤ} (hu : |u - v₀| < r / 8)
    (hk : |X - m + 2 * k| = |L.x u - m|) :
    B.toFun (planePoint X (L.y u)) ∈ range (crossingMap B L v₀ r a m) := by
  have hr := h.pos
  have hw : |4 * (u - v₀) / r| < 1 := by linarith [abs_scaled_lt hr hu]
  have he : r / 4 * (4 * (u - v₀) / r) = u - v₀ := by field_simp
  rw [show u = v₀ + r / 4 * (4 * (u - v₀) / r) by rw [he]; ring]
  exact mem_range_crossingMap k hw hw (by
    rw [hk, h.eq u (by linarith), he, add_sub_cancel_left])

/-- Outside the chart the reflected loop has the points of the loop. -/
lemma sdiff_reflected (h : L.IsLinearAt v₀ r a m)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, M.y u = L.y u ∧
      (r / 8 ≤ |u - v₀| → |M.x u - m| = |L.x u - m|) ∧
      (|u - v₀| < r → M.x u - m = -(a * (r / 4 * bendWidth (4 * (u - v₀) / r))))) :
    (M.diagram B).image \ range (crossingMap B L v₀ r a m) =
      (L.diagram B).image \ range (crossingMap B L v₀ r a m) := by
  have hr := h.pos
  ext P
  refine ⟨fun ⟨hm, hP⟩ => ⟨?_, hP⟩, fun ⟨hm, hP⟩ => ⟨?_, hP⟩⟩
  · obtain ⟨X, Y, rfl⟩ := exists_eq_toFun hm
    rw [mem_image_diagram_iff _ B m] at hm ⊢
    obtain ⟨u, hu, hy, k, hk⟩ := hm
    obtain ⟨h1, h2, h3⟩ := hM u hu
    rcases lt_or_ge |u - v₀| (r / 8) with hd | hd
    · refine absurd ?_ hP
      have hw := abs_scaled_lt hr hd
      rw [← hy, h1, show u = v₀ + r / 4 * (4 * (u - v₀) / r) by field_simp; ring]
      exact mem_range_crossingMap (w₁ := bendWidth (4 * (u - v₀) / r)) k (by linarith) (by
        rw [abs_of_pos (bendWidth_pos _)]
        linarith [isCapWidth_bendWidth.lt_half _ hw]) (by rw [hk, h3 (by linarith), abs_neg])
    · exact ⟨u, hu, h1 ▸ hy, k, hk.trans (h2 hd)⟩
  · obtain ⟨X, Y, rfl⟩ := exists_eq_toFun hm
    rw [mem_image_diagram_iff _ B m] at hm ⊢
    obtain ⟨u, hu, hy, k, hk⟩ := hm
    rcases lt_or_ge |u - v₀| (r / 8) with hd | hd
    · exact absurd (hy ▸ mem_range_of_near h hd hk) hP
    · exact ⟨u, hu, (hM u hu).1.trans hy, k, hk.trans ((hM u hu).2.1 hd).symm⟩

/-- Outside the chart a capped half lies on the loop, and has its points of that side. -/
lemma capped_outside (h : L.IsLinearAt v₀ r a m) (hη : η = 1 ∨ η = -1) {p q : ℝ} (hq : 0 < q)
    (hA : ∀ v ∈ Icc (0 : ℝ) 1, p + q * v ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ η * (p + q * v - v₀))
    (hA' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ η * (u - v₀) → (u - p) / q ∈ Icc (0 : ℝ) 1)
    (hM : ∀ v ∈ Icc (0 : ℝ) 1, M.x v = L.x (p + q * v) ∧
      M.y v = L.y (capParam v₀ r η bendWidth (p + q * v))) :
    (M.diagram B).image \ range (crossingMap B L v₀ r a m) ⊆ (L.diagram B).image ∧
    ∀ X u : ℝ, u ∈ Icc (0 : ℝ) 1 → 0 ≤ η * (u - v₀) → ∀ k : ℤ, |X - m + 2 * k| = |L.x u - m| →
      r / 8 ≤ |u - v₀| → B.toFun (planePoint X (L.y u)) ∈ (M.diagram B).image := by
  have hr := h.pos
  refine ⟨fun P ⟨hm, hP⟩ => ?_, fun X u hu hs k hk hd => ?_⟩
  · obtain ⟨X, Y, rfl⟩ := exists_eq_toFun hm
    obtain ⟨v, hv, hy, k, hk⟩ := (mem_image_diagram_iff M B m).1 hm
    rw [(hM v hv).1] at hk
    rw [(hM v hv).2] at hy
    obtain ⟨hu, -⟩ := hA v hv
    set u := p + q * v
    subst hy
    rcases lt_or_ge |u - v₀| (r / 8) with hd | hd
    · refine absurd ?_ hP
      have hw := abs_scaled_lt hr hd
      rw [capParam, if_pos hd, show v₀ + η * (r / 4) * bendWidth (4 * (u - v₀) / r) =
        v₀ + r / 4 * (η * bendWidth (4 * (u - v₀) / r)) by ring]
      refine mem_range_crossingMap (w₁ := 4 * (u - v₀) / r) k ?_ (by linarith) ?_
      · rw [abs_mul, abs_of_pos (bendWidth_pos _)]
        rcases hη with rfl | rfl <;> simp <;> linarith [isCapWidth_bendWidth.lt_half _ hw]
      · rw [hk, h.eq u (by linarith), add_sub_cancel_left]
        congr 1; field_simp
    · rw [capParam, if_neg hd.not_gt, mem_image_diagram_iff _ B m]
      exact ⟨u, hu, rfl, k, hk⟩
  · have hv := hA' u hu hs
    rw [mem_image_diagram_iff M B m]
    refine ⟨_, hv, ?_, k, ?_⟩
    · rw [(hM _ hv).2, mul_div_cancel₀ _ hq.ne', add_sub_cancel, capParam, if_neg hd.not_gt]
    · rw [(hM _ hv).1, mul_div_cancel₀ _ hq.ne', add_sub_cancel, hk]

/-- **The resolution of a linear double point**: the class of the loop is that of the reflected
loop plus the product of those of the two halves. -/
theorem exists_resolution (B : LoopBand S) (hL : L.IsIncreasing)
    (hlin : L.IsLinearAt v₀ r a m) :
    ∃ T Lo Up : SymmetricLoop,
      (T.first = L.first ∧ T.last = 2 * m - L.last ∧ T.IsIncreasing ∧
        T.crossingParams = L.crossingParams \ {v₀}) ∧
      (Lo.first = L.first ∧ Lo.last = m ∧ Lo.IsIncreasing ∧
        Lo.crossingParams = {v ∈ Ioo (0 : ℝ) 1 | v₀ * v ∈ L.crossingParams}) ∧
      (Up.first = m ∧ Up.last = L.last ∧ Up.IsIncreasing ∧
        Up.crossingParams =
          {v ∈ Ioo (0 : ℝ) 1 | v₀ + (1 - v₀) * v ∈ L.crossingParams}) ∧
      ClassicalSkeinAlgebra.mk (L.diagram B) = ClassicalSkeinAlgebra.mk (T.diagram B) +
        ClassicalSkeinAlgebra.mk (Lo.diagram B) * ClassicalSkeinAlgebra.mk (Up.diagram B) := by
  have hr := hlin.pos
  have hv0 : 0 < v₀ := hr.trans hlin.lt
  have hv1 : v₀ < 1 := by linarith [hlin.lt_one]
  have hv : |v₀ - v₀| < r := by simpa using hr
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5⟩ := exists_reflected hL hlin
  have hfix : ∀ (η : ℝ) (C : ℝ → ℝ) u, r / 8 ≤ |u - v₀| → capParam v₀ r η C u = u :=
    fun _ _ u h => if_neg h.not_gt
  have hcap : ∀ (η : ℝ) (C : ℝ → ℝ), IsCapWidth C → ∀ s, |s| < r / 128 →
      capParam v₀ r η C (v₀ - s) = capParam v₀ r η C (v₀ + s) := fun η C hC s hs => by
    rw [capParam, if_pos (by simp; linarith), capParam, if_pos (by simp; linarith),
      show 4 * (v₀ - s - v₀) / r = -(4 * (v₀ + s - v₀) / r) by ring, hC.neg]
  obtain ⟨lo, Lo, hLo1, hLo2, -, hlo, hLo3, hLo4, hloeq⟩ :=
    exists_capped_pair (L := L) (ε := -1) B hL hlin (.inr rfl) (p := 0) (q := v₀) hv0 le_rfl
      (by linarith) (fun v hv => by nlinarith [hv.2]) (c := L.first) (d := m)
      (δ := r / (128 * v₀)) (by positivity) (by field_simp; norm_num)
      (Eventually.of_forall fun s => by simp [L.x_neg])
      (by filter_upwards [hlin.eventually_symm] with s hs; rw [zero_add]; linarith)
      (fun C _ s hs => by
        have hs' : |s| < r / 128 := hs.trans_eq (by field_simp)
        obtain ⟨e1, e2⟩ := abs_lt.1 hs'
        rw [zero_sub, zero_add, hfix _ _ (-s) (by
            rw [abs_of_neg (by linarith [hlin.lt])]; linarith [hlin.lt]),
          hfix _ _ s (by rw [abs_of_neg (by linarith [hlin.lt])]; linarith [hlin.lt]), L.y_neg])
      (fun C hC s hs => by rw [zero_add, hcap _ C hC s (hs.trans_eq (by field_simp))])
      L.deriv_zero (by rw [zero_add, hlin.deriv_eq hv]; exact hlin.slope_ne)
  obtain ⟨up, Up, hUp1, hUp2, -, hup, hUp3, hUp4, hupeq⟩ :=
    exists_capped_pair (L := L) (ε := 1) B hL hlin (.inl rfl) (p := v₀) (q := 1 - v₀)
      (sub_pos.2 hv1) hv0.le (by linarith) (fun v hv => by nlinarith [hv.1]) (c := m) (d := L.last)
      (δ := r / (128 * (1 - v₀))) (div_pos hr (mul_pos (by norm_num) (sub_pos.2 hv1)))
      (by field_simp [(sub_pos.2 hv1).ne']; norm_num)
      hlin.eventually_symm
      (Eventually.of_forall fun s => by rw [add_sub_cancel, L.x_one_add])
      (fun C hC s hs => by
        rw [hcap _ C hC s (hs.trans_eq (by field_simp [(sub_pos.2 hv1).ne']))])
      (fun C _ s hs => by
        have hs' : |s| < r / 128 := hs.trans_eq (by field_simp [(sub_pos.2 hv1).ne'])
        obtain ⟨e1, e2⟩ := abs_lt.1 hs'
        rw [add_sub_cancel, hfix _ _ (1 + s) (by
            rw [abs_of_pos (by linarith [hlin.lt_one])]; linarith [hlin.lt_one]),
          hfix _ _ (1 - s) (by
            rw [abs_of_pos (by linarith [hlin.lt_one])]; linarith [hlin.lt_one]), L.y_one_add])
      (by rw [hlin.deriv_eq hv]; exact hlin.slope_ne) (by rw [add_sub_cancel]; exact L.deriv_one)
  refine ⟨T, Lo, Up, ⟨hT1, hT2, hT3, hT4⟩, ⟨hLo1, hLo2, hLo3, by simpa using hLo4⟩,
    ⟨hUp1, hUp2, hUp3, hUp4⟩, ?_⟩
  rw [← hloeq, ← hupeq]
  have hlA : ∀ v ∈ Icc (0 : ℝ) 1,
      0 + v₀ * v ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ -1 * (0 + v₀ * v - v₀) := fun v hv =>
    ⟨⟨by nlinarith [hv.1], by nlinarith [hv.1, hv.2]⟩, by nlinarith [hv.2]⟩
  have hlA' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ -1 * (u - v₀) → (u - 0) / v₀ ∈ Icc (0 : ℝ) 1 :=
    fun u hu hs => ⟨div_nonneg (by linarith [hu.1]) hv0.le, (div_le_one hv0).2 (by linarith)⟩
  have huA : ∀ v ∈ Icc (0 : ℝ) 1,
      v₀ + (1 - v₀) * v ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ 1 * (v₀ + (1 - v₀) * v - v₀) := fun v hv =>
    ⟨⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩, by nlinarith [hv.1]⟩
  have huA' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ 1 * (u - v₀) → (u - v₀) / (1 - v₀) ∈ Icc (0 : ℝ) 1 :=
    fun u hu hs => ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.2])⟩
  have hdisj : Disjoint (lo.diagram B).image (up.diagram B).image := by
    refine disjoint_left.2 fun P h h' => ?_
    obtain ⟨u, hu, h⟩ := (lo.mem_image_diagram B).1 h
    obtain ⟨u', hu', h'⟩ := (up.mem_image_diagram B).1 h'
    have hy : lo.y u = up.y u' := by
      rcases h with h | h <;> rcases h' with h' | h' <;>
        exact (B.toFun_eq_iff.1 (h.trans h'.symm)).1
    rw [(hlo u hu).2, (hup u' hu').2] at hy
    obtain ⟨m1, n1⟩ := capParam_mem hlin (.inr rfl) (hlA u hu).1 (hlA u hu).2
    obtain ⟨m2, n2⟩ := capParam_mem hlin (.inl rfl) (huA u' hu').1 (huA u' hu').2
    linarith [hL.strictMonoOn.injOn m1 m2 hy]
  have hgp : (lo.diagram B).IsInGeneralPosition (up.diagram B) :=
    CurveDiagram.isInGeneralPosition_of_disjoint (fun _ => rfl) (fun _ => rfl) hdisj
  rw [mk_mul_mk_of_isUnion hgp.isUnion]
  obtain ⟨κ, hκt, hκi, hκs, hfree⟩ := exists_crossing_coords (B := B) hL hlin
  set ψ := crossingMap B L v₀ r a m
  have hinter : ∀ {U : Set S.carrier} {X : Set (EuclideanSpace ℝ (Fin 2))},
      (∀ z, ψ z ∈ U ↔ z ∈ X) → U ∩ κ.source = κ.invFun '' X := by
    intro U X h
    rw [hκs, hκi, ← image_preimage_eq_inter_range]
    congr 1
    ext z
    exact h z
  have hid : ∀ z : EuclideanSpace ℝ (Fin 2),
      (|z 0 - 0| < 1 / 4 ∧ z ∈ parallelGraphs id ∨ ¬|z 0 - 0| < 1 / 4 ∧ z ∈ crossedGraphs id ↔
        |z 1| = bendWidth (z 0)) ∧
      (|z 0 - 0| < 1 / 4 ∧ z ∈ turnedGraphs id ∨ ¬|z 0 - 0| < 1 / 4 ∧ z ∈ crossedGraphs id ↔
        |z 0| = bendWidth (z 1)) := fun z => by
    rw [sub_zero]
    by_cases h : |z 0| < 1 / 4
    · simp only [h, not_true, true_and, false_and, or_false]
      simp [parallelGraphs, turnedGraphs]
    · simp only [h, not_false_iff, true_and, false_and, false_or]
      simp [crossedGraphs, parallel_iff_crossed (show 1 / 8 ≤ |z 0| by linarith [not_lt.1 h]),
        turned_iff_crossed (not_lt.1 h)]
  obtain ⟨loSub, loSup⟩ := capped_outside (B := B) hlin (.inr rfl) hv0 hlA hlA' hlo
  obtain ⟨upSub, upSup⟩ :=
    capped_outside (B := B) hlin (.inl rfl) (sub_pos.2 hv1) huA huA' hup
  have oB : hgp.union.image \ range ψ = (L.diagram B).image \ range ψ := by
    rw [hgp.image_union]
    ext P
    refine ⟨fun ⟨h, hP⟩ => ⟨h.elim (fun h => loSub ⟨h, hP⟩) fun h => upSub ⟨h, hP⟩, hP⟩,
      fun ⟨h, hP⟩ => ⟨?_, hP⟩⟩
    obtain ⟨X, Y, rfl⟩ := exists_eq_toFun h
    obtain ⟨u, hu, hy, k, hk⟩ := (mem_image_diagram_iff L B m).1 h
    subst hy
    rcases lt_or_ge |u - v₀| (r / 8) with hd | hd
    · exact absurd (mem_range_of_near hlin hd hk) hP
    rcases le_or_gt u v₀ with hle | hgt
    · exact .inl (loSup X u hu (by linarith) k hk hd)
    · exact .inr (upSup X u hu (by linarith) k hk hd)
  obtain ⟨φ, hφ⟩ := κ.exists_isResolution hκt hfree
    (D := L.diagram B) (DA := T.diagram B) (DB := hgp.union) (m := id) (e := 0) (σ := 1)
    (X := crossedGraphs id) (by norm_num) (fun t _ => by simp) (fun _ _ => Iff.rfl)
    (hinter fun z => by simp [ψ, crossingMap_mem_self hL hlin, crossedGraphs])
    (hinter fun z => (crossingMap_mem_reflected hL hlin hT5 z).trans ((hid z).1).symm)
    (by rw [hκs]; exact sdiff_reflected hlin hT5)
    (hinter fun z => by
      rw [hgp.image_union, mem_union, crossingMap_mem_capped hL hlin (.inr rfl) hv0 hlA hlA' hlo,
        crossingMap_mem_capped hL hlin (.inl rfl) (sub_pos.2 hv1) huA huA' hup]
      refine (Iff.trans ?_ ((hid z).2).symm)
      rw [abs_eq (bendWidth_pos _).le, one_mul, neg_one_mul, or_comm])
    (by rw [hκs]; exact oB)
  exact mk_eq_of_isResolution hφ

end Canon.MarkedSurface.SymmetricLoop

end
