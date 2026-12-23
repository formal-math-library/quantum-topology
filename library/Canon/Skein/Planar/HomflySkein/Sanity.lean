/-
Tests for the HOMFLY skein spaces of the boxes.
-/
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.BoxPlane
import Canon.Lemmas.Homfly.BoxUnknot
import Canon.Skein.Planar.HomflySkein

/-!
# Tests for the HOMFLY skein spaces of the boxes

The marked points at which strings start and end, the relations of `P_k^H`, the empty tangle and
the unknot in `P_0^H`, the string of `P_1^H`, and a linear form that shows that classes are not
zero.  For invertible `x` the space `P_0^H` is one-dimensional, a link going to the value of its
HOMFLY class in three-space, and the Hopf link with two positive crossings has the value
`δ² t⁻² + δ x t⁻¹`.
-/

noncomputable section

namespace PlanarAlgebra.HomflySkeinSanity

open Set Homfly Knot.BallCurve Homfly.AxisStrands Homfly.BoxUnknot
open scoped ContDiff

variable {K : Type*} [Field K] (t : Kˣ) (x : K)

/-! ### The marked points -/

/-- In the `1`-box the string starts in the middle of the lower side and ends in the middle of
the upper side; in the `2`-box strings end over the upper left and the lower right point. -/
theorem boxIns_boxOuts :
    boxIns 1 = {⟨1, 0⟩} ∧ boxOuts 1 = {⟨1, 1⟩} ∧
      boxOuts 2 = {⟨1, 1⟩, ⟨2, 0⟩} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;>
    simp [boxIns, boxOuts, Fin.exists_fin_succ, standardBoxMark, Nat.odd_iff, Nat.even_iff,
      eq_comm] <;> norm_num

/-- The `0`-box has no marked points: its tangles are links. -/
theorem boxIns_zero : boxIns 0 = ∅ ∧ boxOuts 0 = ∅ := by
  constructor <;> ext w <;> simp [boxIns, boxOuts]

/-! ### The relations -/

/-- The skein relation `t L₊ - t⁻¹ L₋ = x L₀` holds in `P_k^H`, in every oriented cube over the
interior of the box. -/
theorem homflySkeinClass_crossing {k : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsChartIn (thickening (standardBox k)) φ) {Tp Tm Tz : BoxTangle k}
    (hp : ShowsPicture φ positiveCrossing Tp) (hm : ShowsPicture φ negativeCrossing Tm)
    (hz : ShowsPicture φ orientedSmoothing Tz) (h : AgreeOff φ Tp Tm) (h' : AgreeOff φ Tp Tz) :
    (t : K) • homflySkeinClass K t x Tp - (↑t⁻¹ : K) • homflySkeinClass K t x Tm =
      x • homflySkeinClass K t x Tz := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
    (Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, h, h', ?_⟩)))
  simp [Finsupp.smul_single]

/-- A full twist of the parallel changes nothing in `P_k^H`: the tangles are not framed. -/
theorem homflySkeinClass_twist {k : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsChartIn (thickening (standardBox k)) φ) {T T' : BoxTangle k}
    (hT : ShowsPicture φ (twistedStrand 1) T) (hT' : ShowsPicture φ (twistedStrand 0) T')
    (h : AgreeOff φ T T') : homflySkeinClass K t x T = homflySkeinClass K t x T' := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
    (Or.inl (Or.inr ⟨φ, T, T', hφ, hT, hT', h, ?_⟩)))
  simp

/-- The trivial loop of the standard cube: the unit circle of the horizontal plane with vertical
parallel. -/
def trivialLoop :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Homfly.framedPointsOn
    (fun s => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0])
    (fun _ => Homfly.vertical) univ

/-- The trivial loop is the trivial circle, run with period `1`. -/
theorem trivialLoop_eq_trivialCircle : trivialLoop = trivialCircle :=
  Eq.trans (by rfl)
    (AnnulusLoop.framedPointsOn_comp_mul (fun t => Knot.unknotCurve t) (fun _ => vertical)
      Real.two_pi_pos)

/-- The trivial-loop relation `x (L ⊔ O) = (t - t⁻¹) L` holds in `P_k^H`. -/
theorem homflySkeinClass_loop {k : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsChartIn (thickening (standardBox k)) φ) {T T' : BoxTangle k}
    (hT : ShowsPicture φ ∅ T) (hT' : ShowsPicture φ trivialLoop T') (h : AgreeOff φ T T') :
    x • homflySkeinClass K t x T' = ((t : K) - (↑t⁻¹ : K)) • homflySkeinClass K t x T := by
  symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span
    (Or.inr ⟨φ, T, T', hφ, hT, trivialLoop_eq_trivialCircle.subst (motive := fun P => ShowsPicture φ P T'.1) hT', h, ?_⟩))
  simp [Finsupp.smul_single]

/-! ### The empty tangle and the unknot in `P_0^H` -/

/-- The unknot of the thickened `0`-box. -/
def boxUnknot : BoxTangle 0 :=
  ⟨unknotCurves, by rw [boxIns_zero.1, boxIns_zero.2]; exact unknot_mem⟩

/-- The empty tangle of the thickened `0`-box. -/
def boxEmpty : BoxTangle 0 :=
  ⟨noCurves, by rw [boxIns_zero.1, boxIns_zero.2]; exact noCurves_mem⟩

/-- The value of the unknot: `x ⟨O⟩ = (t - t⁻¹) ⟨∅⟩` in `P_0^H`. -/
theorem homflySkeinClass_unknot :
    x • homflySkeinClass K t x boxUnknot =
      ((t : K) - (↑t⁻¹ : K)) • homflySkeinClass K t x boxEmpty :=
  homflySkeinClass_loop t x (T := boxEmpty) (T' := boxUnknot) isChartIn_centreChart
    unknotCurves_isLoop.1 unknotCurves_isLoop.2.1 unknotCurves_isLoop.2.2

/-- At `t = 3`, `x = 3/2` the unknot is `16/9` times the empty link. -/
theorem unknot_class : ∀ T₀ T : BoxTangle 0, T₀.1 = noCurves → T.1 = unknotCurves →
    (3 / 2 : ℚ) • homflySkeinClass ℚ (Units.mk0 3 three_ne_zero) (3 / 2) T =
      (8 / 3 : ℚ) • homflySkeinClass ℚ (Units.mk0 3 three_ne_zero) (3 / 2) T₀ := by
  intro T₀ T h₀ h
  obtain rfl : T₀ = boxEmpty := Subtype.ext h₀
  obtain rfl : T = boxUnknot := Subtype.ext h
  rw [homflySkeinClass_unknot]
  norm_num

/-- For `x = 0` and `t ≠ t⁻¹` the relation degenerates: the empty link is zero in `P_0^H`. -/
theorem homflySkeinClass_empty_of_zero (ht : (t : K) ≠ ↑t⁻¹) :
    homflySkeinClass K t 0 boxEmpty = 0 := by
  have h := homflySkeinClass_unknot t (0 : K)
  rw [zero_smul] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 ht)

/-! ### A linear form -/

/-- For `x = t - t⁻¹` the sum of the coefficients is a linear form on `P_k^H`: it takes the
value `1` on the class of every tangle. -/
theorem exists_form_eq_one (k : ℕ) :
    ∃ ε : HomflySkeinSpace K t ((t : K) - (↑t⁻¹ : K)) k →ₗ[K] K,
      ∀ T : BoxTangle k, ε (homflySkeinClass K t ((t : K) - (↑t⁻¹ : K)) T) = 1 := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination K fun _ => (1 : K)) (Submodule.span_le.2 ?_),
    fun T => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩
  rintro w ((⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩) |
    ⟨φ, T, T', -, -, -, -, rfl⟩) <;> simp

/-- The parallel of the trivial loop is vertical. -/
theorem trivialLoop_vertical :
    (vec 1 0 0, vec 0 (2 * Real.pi) 0, vertical) ∈ trivialLoop := by
  refine ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩
  have h := deriv_unitCircle 0
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, neg_zero, one_mul] at h
  rw [show (fun s : ℝ => !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)]) =
    unitCircle from rfl, h]
  simp [unitCircle_eq]

/-! ### The space `P_0^H` -/

/-- The link of a tangle of the `0`-box. -/
def toClosedLink (T : BoxTangle 0) : ClosedLink (standardBox 0) :=
  ⟨T.1, by simpa only [boxIns_zero.1, boxIns_zero.2] using T.2⟩

/-- The Hopf link with two positive crossings in the thickened `0`-box. -/
def boxHopf : BoxTangle 0 :=
  ⟨BoxPlane.hopfCurves, by
    rw [boxIns_zero.1, boxIns_zero.2]; exact BoxPlane.isSurfaceTangle_hopfCurves⟩

/-- The HOMFLY value of links of three-space is a linear form on `P_0^H`, with the value `1` on
the empty link. -/
theorem exists_form_planeInvariant (hx : IsUnit x) :
    ∃ ε : HomflySkeinSpace K t x 0 →ₗ[K] K,
      ∀ T, ε (homflySkeinClass K t x T) = planeInvariant t⁻¹ t⁻¹ hx (toClosedLink T) := by
  let val : Quot (FramedCurves.Isotopic (IsSurfaceTangle (standardBox 0) (boxIns 0) (boxOuts 0))) →
      K :=
    Quot.lift (fun T => planeInvariant t⁻¹ t⁻¹ hx (toClosedLink T)) fun T T' h =>
      planeInvariant_eq_of_isotopic t⁻¹ t⁻¹ hx (by
        obtain ⟨m, n, a, af, c, cf, h1, h2, h3, h4, h5⟩ := h
        exact ⟨m, n, a, af, c, cf, h1, h2,
          fun u hu => by simpa only [boxIns_zero.1, boxIns_zero.2] using h3 u hu, h4, h5⟩)
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination K val) (Submodule.span_le.2 ?_), fun T =>
    (Submodule.liftQ_apply _ _ _).trans (by simp [val])⟩
  rintro w ((⟨φ, Tp, Tm, Tz, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) |
    ⟨φ, T, T', hφ, h, h', ha, rfl⟩) <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      smul_eq_mul, val]
  · have := planeInvariant_skein t⁻¹ t⁻¹ hx (Tp := toClosedLink Tp) (Tm := toClosedLink Tm)
      (T₀ := toClosedLink Tz) hφ.1 hp hm h₀ ham ha₀
    linear_combination this
  · rw [planeInvariant_twistedStrand t⁻¹ t⁻¹ hx (T := toClosedLink T)
      (T' := toClosedLink T') hφ.1 h h' ha, one_mul, sub_self]
  · have := planeInvariant_trivialCircle t⁻¹ t⁻¹ hx (T := toClosedLink T) (T' := toClosedLink T')
      hφ.1 h h' ha
    linear_combination -this

/-- The skein of the box without marked points maps onto `P_0^H`, a link going to its class. -/
theorem exists_map_closedSkein :
    ∃ Φ : ClosedSkein (standardBox 0) t⁻¹ t⁻¹ x →ₗ[K] HomflySkeinSpace K t x 0,
      ∀ T, Φ (ClosedSkein.mk t⁻¹ t⁻¹ x (toClosedLink T)) = homflySkeinClass K t x T := by
  let back : ClosedLink (standardBox 0) → BoxTangle 0 := fun L =>
    ⟨L.1, by rw [boxIns_zero.1, boxIns_zero.2]; exact L.2⟩
  let cls : Quot (α := ClosedLink (standardBox 0)) (FramedCurves.Isotopic _) →
      HomflySkeinSpace K t x 0 :=
    Quot.lift (fun L => homflySkeinClass K t x (back L)) fun L L' h =>
      congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : K)))
        (Quot.sound (r := FramedCurves.Isotopic _) (by
          obtain ⟨m, n, a, af, c, cf, h1, h2, h3, h4, h5⟩ := h
          exact ⟨m, n, a, af, c, cf, h1, h2,
            fun u hu => by rw [boxIns_zero.1, boxIns_zero.2]; exact h3 u hu, h4, h5⟩))
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination K cls) (Submodule.span_le.2 ?_), fun T =>
    (Submodule.liftQ_apply _ _ _).trans (by simp [cls, back, toClosedLink])⟩
  rintro w ((⟨φ, Tp, Tm, Tz, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ |
    ⟨φ, T, T', hφ, h, h', ha, rfl⟩) | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) <;>
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, cls]
  · rw [inv_inv, sub_eq_zero]
    exact homflySkeinClass_crossing t x hφ (Tp := back Tp) (Tm := back Tm) (Tz := back Tz)
      hp hm h₀ ham ha₀
  · rw [Units.mul_inv, one_smul, one_smul, sub_eq_zero]
    exact homflySkeinClass_twist t x hφ (T := back T) (T' := back T') h h' ha
  · rw [inv_inv, sub_eq_zero]
    exact (homflySkeinClass_loop t x hφ (T := back T) (T' := back T') h
      (trivialLoop_eq_trivialCircle.symm ▸ h') ha).symm

/-- For invertible `x` every class of `P_0^H` is a multiple of the class of the empty link. -/
theorem exists_eq_smul_empty (hx : IsUnit x) (T : BoxTangle 0) :
    ∃ c : K, homflySkeinClass K t x T = c • homflySkeinClass K t x boxEmpty := by
  obtain ⟨z', hz'⟩ := hx.exists_left_inv
  obtain ⟨c, hc⟩ := BoxPlane.exists_mk_eq_smul_empty t⁻¹ t⁻¹ x hz' (toClosedLink T)
  obtain ⟨Φ, hΦ⟩ := exists_map_closedSkein t x
  refine ⟨c, ?_⟩
  rw [← hΦ T, hc, map_smul, ← hΦ boxEmpty]
  congr 1

/-- **`P_0^H` is one-dimensional for invertible `x`**: the HOMFLY value of links of three-space is
an isomorphism with the field, which takes the empty link to `1`. -/
theorem exists_linearEquiv_planeInvariant (hx : IsUnit x) :
    ∃ e : HomflySkeinSpace K t x 0 ≃ₗ[K] K, e (homflySkeinClass K t x boxEmpty) = 1 ∧
      ∀ T, e (homflySkeinClass K t x T) = planeInvariant t⁻¹ t⁻¹ hx (toClosedLink T) := by
  obtain ⟨ε, hε⟩ := exists_form_planeInvariant t x hx
  have h1 : ε (homflySkeinClass K t x boxEmpty) = 1 := by
    rw [hε]; exact planeInvariant_empty t⁻¹ t⁻¹ hx
  have hid : (LinearMap.toSpanSingleton K _ (homflySkeinClass K t x boxEmpty)).comp ε =
      LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_)
    obtain ⟨T, rfl⟩ := Quot.exists_rep q
    show ε (homflySkeinClass K t x T) • homflySkeinClass K t x boxEmpty = homflySkeinClass K t x T
    obtain ⟨d, hd⟩ := exists_eq_smul_empty t x hx T
    rw [hd, map_smul, h1, smul_eq_mul, mul_one]
  exact ⟨LinearEquiv.ofLinearMap ε
    (LinearMap.toSpanSingleton K _ (homflySkeinClass K t x boxEmpty))
    (LinearMap.ext_ring (by simp [h1])) hid, h1, hε⟩

/-- **The sign of the crossings.** For `x = s - s⁻¹` invertible, `t² ≠ 1` and
`δ = (t - t⁻¹) / x` every linear form that is `1` on the empty link takes the Hopf link with two
positive crossings to `δ² t⁻² + δ x t⁻¹`. -/
theorem hopf_class (s : Kˣ) (hs : x = (s : K) - (s : K)⁻¹) (hx : IsUnit x)
    (ht : (t : K) ^ 2 ≠ 1) (ε : HomflySkeinSpace K t x 0 →ₗ[K] K)
    (h1 : ε (homflySkeinClass K t x boxEmpty) = 1) :
    ε (homflySkeinClass K t x boxHopf) =
      (((t : K) - (t : K)⁻¹) / x) ^ 2 * ((t : K)⁻¹) ^ 2 +
        ((t : K) - (t : K)⁻¹) / x * (t : K)⁻¹ * x := by
  obtain ⟨e, he1, he⟩ := exists_linearEquiv_planeInvariant t x hx
  obtain ⟨c, hc⟩ := exists_eq_smul_empty t x hx boxHopf
  have h2 := he boxHopf
  rw [hc, map_smul, he1, smul_eq_mul, mul_one] at h2
  rw [hc, map_smul, h1, smul_eq_mul, mul_one, h2]
  subst hs
  have hv : ((t⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := by
    simpa [inv_pow, inv_eq_one] using ht
  refine (BoxPlane.planeInvariant_hopfCurves t⁻¹ s hx hv).trans ?_
  simp [circleValue]

/-- At `t = 3` and `x = 3/2`, so `δ = 16/9`, the Hopf link with two positive crossings has the
value `904/729`; with the crossings exchanged it would be `184/9`. -/
theorem hopf_value :
    ∀ T₀ T : BoxTangle 0, T₀.1 = noCurves → T.1 = BoxPlane.hopfCurves →
      ∀ ε : HomflySkeinSpace ℚ (Units.mk0 3 three_ne_zero) (3 / 2 : ℚ) 0 →ₗ[ℚ] ℚ,
        ε (homflySkeinClass ℚ (Units.mk0 3 three_ne_zero) (3 / 2 : ℚ) T₀) = 1 →
          ε (homflySkeinClass ℚ (Units.mk0 3 three_ne_zero) (3 / 2 : ℚ) T) = 904 / 729 := by
  intro T₀ T h₀ h ε h1
  obtain rfl : T₀ = boxEmpty := Subtype.ext h₀
  obtain rfl : T = boxHopf := Subtype.ext h
  exact (hopf_class _ _ (Units.mk0 2 two_ne_zero) (by norm_num) (IsUnit.mk0 _ (by norm_num))
    (by norm_num) ε h1).trans (by norm_num)

lemma string_mem : IsSurfaceTangle (standardBox 1) (boxIns 1) (boxOuts 1)
    ⟨1, 0, fun _ => (fun s => vec 1 s 0, fun _ => vertical), Fin.elim0⟩ := by
  have hd : ∀ s : ℝ, deriv (fun u : ℝ => vec 1 u 0) s = vec 0 1 0 := fun s =>
    (hasDerivAt_vec (hasDerivAt_const s (1 : ℝ)) (hasDerivAt_id s)
      (hasDerivAt_const s (0 : ℝ))).deriv
  refine ⟨fun _ => ⟨contDiff_vec contDiff_const contDiff_id contDiff_const, contDiff_const,
    fun s _ => ⟨fun h => ?_, fun a h => ?_⟩⟩, fun j => j.elim0,
    fun i i' s _ s' _ e => ⟨Subsingleton.elim (α := Fin 1) i i', (vec_eq_iff.1 e).2.1⟩,
    fun j => j.elim0, fun _ j => j.elim0, fun _ s hs => ?_, fun j => j.elim0, ?_, ?_,
    fun _ => ⟨rfl, rfl⟩⟩
  · rw [hd, ← vec_zero, vec_eq_iff] at h
    norm_num at h
  · rw [hd] at h
    have h2 := congrArg (fun p => p 2) h
    simp [vertical] at h2
  · rw [thickening, mem_preimage, standardBox_eq, Complex.interior_reProdIm, interior_Icc,
      interior_Icc]
    exact ⟨by simp [shadow], by simpa [shadow] using hs⟩
  · show range (fun _ : Fin 1 => vec 1 0 0) = _
    rw [boxIns_boxOuts.1, image_singleton, range_const]
    congr 1
    simp [onPlane, toLp_eq_vec]
  · show range (fun _ : Fin 1 => vec 1 1 0) = _
    rw [boxIns_boxOuts.2.1, image_singleton, range_const]
    congr 1
    simp [onPlane, toLp_eq_vec]

/-- `P_1^H` holds the class of the string that runs straight up the box from the second marked
point to the first, and for `x = t - t⁻¹` it is not zero. -/
theorem string_class_ne_zero :
    homflySkeinClass K t ((t : K) - (↑t⁻¹ : K)) ⟨_, string_mem⟩ ≠ 0 := fun h => by
  obtain ⟨ε, hε⟩ := exists_form_eq_one t 1
  have h1 := hε ⟨_, string_mem⟩
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end PlanarAlgebra.HomflySkeinSanity

end
