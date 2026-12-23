import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rotations that follow a moving unit vector

A half turn about the bisector after a half turn about a first unit vector is a rotation that
carries it to a second one, continuous in both while they are not opposite. Composing such steps,
of a size chosen locally, a homotopy of unit vectors of space over a paracompact space is followed
by rotations. A rotation that fixes the third axis multiplies the horizontal plane by a complex
number.

## Main results

* `Canon.exists_rotation_lift`: homotopies of unit vectors lift to rotations.
* `Canon.planar_apply_of_fixes`: rotations about the third axis act on the plane by
  multiplication.
-/

noncomputable section

open Set Filter Metric
open scoped Topology RealInnerProductSpace unitInterval

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The half turn about the axis of `a` after which comes the half turn about that of `a + b`. -/
def rotationTo (a b : V3) : V3 ≃ₗᵢ[ℝ] V3 :=
  ((ℝ ∙ a).reflection).trans ((ℝ ∙ (a + b)).reflection)

lemma rotationTo_apply (a b x : V3) : rotationTo a b x =
    (2 : ℕ) • (⟪a + b, (2 : ℕ) • (⟪a, x⟫ / ‖a‖ ^ 2) • a - x⟫ / ‖a + b‖ ^ 2) • (a + b) -
      ((2 : ℕ) • (⟪a, x⟫ / ‖a‖ ^ 2) • a - x) := by
  simp [rotationTo, Submodule.reflection_singleton_apply]

lemma rotationTo_self_apply {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : a + b ≠ 0) :
    rotationTo a b a = b := by
  have h1 : (ℝ ∙ a).reflection a = a := by
    rw [Submodule.reflection_eq_self_iff]
    exact Submodule.mem_span_singleton_self a
  show (ℝ ∙ (a + b)).reflection ((ℝ ∙ a).reflection a) = b
  rw [h1, Submodule.reflection_singleton_apply]
  have hn : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have h2 : (2 : ℝ) * (⟪a + b, a⟫ / ‖a + b‖ ^ 2) = 1 := by
    have e : ‖a + b‖ ^ 2 = 2 * ⟪a + b, a⟫ := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm a b, ha,
        hb]
      ring
    field_simp
    linarith
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [show ((RCLike.ofReal ‖a + b‖ : ℝ)) = ‖a + b‖ from rfl, h2]
  simp

lemma det_rotationTo {a b : V3} (ha : a ≠ 0) (h : a + b ≠ 0) :
    LinearMap.det (rotationTo a b).toLinearEquiv.toLinearMap = 1 := by
  have hd : ∀ {c : V3}, c ≠ 0 →
      LinearMap.det (ℝ ∙ c).reflection.toLinearEquiv.toLinearMap = 1 := fun {c} hc => by
    have : Fact (Module.finrank ℝ V3 = 2 + 1) := ⟨by simp⟩
    rw [show LinearMap.det (ℝ ∙ c).reflection.toLinearEquiv.toLinearMap = _ from
      Submodule.det_reflection (K := ℝ ∙ c),
      Submodule.finrank_orthogonal_span_singleton (n := 2) hc]
    norm_num
  show LinearMap.det ((ℝ ∙ (a + b)).reflection.toLinearEquiv.toLinearMap ∘ₗ
    (ℝ ∙ a).reflection.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp, hd ha, hd h, one_mul]

lemma rotationTo_self (a v : V3) : rotationTo a a v = v := by
  have e : (ℝ ∙ (a + a)) = ℝ ∙ a := by
    rw [← two_smul ℝ]
    exact Submodule.span_singleton_smul_eq (by norm_num) _
  show (ℝ ∙ (a + a)).reflection ((ℝ ∙ a).reflection v) = v
  simp only [e, Submodule.reflection_reflection]

lemma continuous_rotationTo {X : Type*} [TopologicalSpace X] {a b x : X → V3} (hca : Continuous a)
    (hcb : Continuous b) (hcx : Continuous x) (ha : ∀ z, a z ≠ 0) (h : ∀ z, a z + b z ≠ 0) :
    Continuous fun z => rotationTo (a z) (b z) (x z) := by
  simp only [rotationTo_apply]
  have h1 : Continuous fun z => (⟪a z, x z⟫ / ‖a z‖ ^ 2) • a z :=
    ((hca.inner hcx).div (hca.norm.pow 2) fun z =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (ha z))).smul hca
  have h2 : Continuous fun z => (2 : ℕ) • (⟪a z, x z⟫ / ‖a z‖ ^ 2) • a z - x z :=
    (h1.const_smul 2).sub hcx
  exact ((((hca.add hcb).inner h2).div ((hca.add hcb).norm.pow 2) fun z =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (h z))).smul (hca.add hcb)).const_smul 2 |>.sub h2

/-- A homotopy of unit vectors of space over a paracompact space is followed by rotations. -/
theorem exists_rotation_lift {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (H : C(I × X, V3)) (hH : ∀ p, ‖H p‖ = 1) :
    ∃ R : X → (V3 ≃ₗᵢ[ℝ] V3), (Continuous fun q : X × V3 => R q.1 q.2) ∧
      (∀ x, LinearMap.det (R x).toLinearEquiv.toLinearMap = 1) ∧
      ∀ x, R x (H (0, x)) = H (1, x) := by
  classical
  have : NormalSpace X := inferInstance
  -- steps short enough near each point
  have hloc : ∀ x, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ {c : ℝ | 0 < c ∧ ∀ s t : I,
      dist s t ≤ c → H (s, y) + H (t, y) ≠ 0} := fun x => by
    have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ s t : I,
        dist s t ≤ c → dist (H (s, y)) (H (t, y)) < 2 := by
      obtain ⟨U, hU, V, hV, hUV⟩ : ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ), ∀ y ∈ U, ∀ s t : I,
          dist s t ≤ δ → dist (H (s, y)) (H (t, y)) < 2 := by
        let G : I × I × X → ℝ := fun p => dist (H (p.1, p.2.2)) (H (p.2.1, p.2.2))
        have hG : Continuous G := by fun_prop
        let O : Set (I × I × X) := {p | G p < 2}
        have hO : IsOpen O := isOpen_lt hG continuous_const
        have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), x), ∀ p ∈ (univ : Set (I × I)),
            dist p.1 p.2 ≤ q.1 → (p.1, p.2, q.2) ∈ O := by
          refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
          by_cases hp : p.1 = p.2
          · have hc : Continuous fun z : (ℝ × X) × I × I => (z.2.1, z.2.2, z.1.2) := by fun_prop
            refine ((hc.continuousAt (x := ((0, x), p))).eventually (hO.mem_nhds ?_)).mono
              fun z hz _ => hz
            show G (p.1, p.2, x) < 2
            simp [G, hp]
          · have hc : Continuous fun z : (ℝ × X) × I × I => dist z.2.1 z.2.2 - z.1.1 := by fun_prop
            refine ((hc.continuousAt (x := ((0, x), p))).eventually
              (Ioi_mem_nhds (show (0 : ℝ) < dist p.1 p.2 - 0 by simpa using hp))).mono
              fun z (hz : 0 < dist z.2.1 z.2.2 - z.1.1) hle => absurd hle (not_le.2 (by linarith))
        obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hev
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hA
        exact ⟨B, hB, δ / 2, half_pos hδ, fun y hy s t hst =>
          hAB (mk_mem_prod (hball (by simp [abs_of_pos hδ, half_lt_self hδ])) hy) (s, t)
            (mem_univ _) hst⟩
      filter_upwards [Iio_mem_nhds hV] with c hc
      filter_upwards [hU] with y hy s t hst
      exact hUV y hy s t (hst.trans (le_of_lt hc))
    obtain ⟨c, hc, hpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨c, hc.mono fun y hy => ⟨hpos, fun s t hst h0 => ?_⟩⟩
    have := hy s t hst
    rw [dist_eq_norm, eq_neg_of_add_eq_zero_right h0, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      hH] at this
    norm_num at this
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun y => {c : ℝ | 0 < c ∧ ∀ s t : I, dist s t ≤ c → H (s, y) + H (t, y) ≠ 0})
    (fun y => convex_iff_ordConnected.2 ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1,
      fun s t hst => hb.2 s t (hst.trans hc.2)⟩⟩) hloc
  let time : ℕ → X → I := fun j y => projIcc 0 1 zero_le_one (j * δ y)
  have hstep : ∀ j y, H (time j y, y) + H (time (j + 1) y, y) ≠ 0 := fun j y => by
    refine (hδ y).2 _ _ ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    refine (abs_projIcc_sub_projIcc zero_le_one).trans_eq ?_
    push_cast
    rw [show (j : ℝ) * δ y - (j + 1) * δ y = -δ y by ring, abs_neg, abs_of_pos (hδ y).1]
  have htime : ∀ j, Continuous (time j) := fun j => by
    simp only [time]; exact continuous_projIcc.comp (by fun_prop)
  -- the product of the steps
  let P : ℕ → X → (V3 ≃ₗᵢ[ℝ] V3) := fun n => n.rec (fun _ => LinearIsometryEquiv.refl ℝ V3)
    fun j Q y => (Q y).trans (rotationTo (H (time j y, y)) (H (time (j + 1) y, y)))
  have hne : ∀ p, H p ≠ 0 := fun p h => by simpa [h] using hH p
  have hPc : ∀ n, Continuous fun q : X × V3 => P n q.1 q.2 := fun n => by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      have hA : ∀ j, Continuous fun q : X × V3 => H (time j q.1, q.1) := fun j =>
        H.continuous.comp (((htime j).comp continuous_fst).prodMk continuous_fst)
      show Continuous fun q : X × V3 =>
        rotationTo (H (time n q.1, q.1)) (H (time (n + 1) q.1, q.1)) (P n q.1 q.2)
      exact continuous_rotationTo (X := X × V3) (hA n) (hA (n + 1)) ih (fun q => hne _)
        fun q => hstep n q.1
  have hPd : ∀ n y, LinearMap.det (P n y).toLinearEquiv.toLinearMap = 1 := fun n y => by
    induction n with
    | zero => exact LinearMap.det_id
    | succ n ih =>
      show LinearMap.det ((rotationTo (H (time n y, y))
        (H (time (n + 1) y, y))).toLinearEquiv.toLinearMap ∘ₗ
          (P n y).toLinearEquiv.toLinearMap) = 1
      rw [LinearMap.det_comp, det_rotationTo (hne _) (hstep n y), ih, one_mul]
  have hPs : ∀ n y v, P (n + 1) y v =
      rotationTo (H (time n y, y)) (H (time (n + 1) y, y)) (P n y v) := fun _ _ _ => rfl
  have hP0 : ∀ n y, P n y (H (0, y)) = H (time n y, y) := fun n y => by
    induction n with
    | zero => exact congrArg (fun s => H (s, y)) (by simp [time])
    | succ n ih =>
      rw [hPs, ih, rotationTo_self_apply (hH _) (hH _) (hstep n y)]
  -- beyond the first time one the steps are trivial
  have hdone : ∀ (n m : ℕ) y, n ≤ m → 1 ≤ (n : ℝ) * δ y → ∀ v, P m y v = P n y v :=
    fun n m y hnm hn v => by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hone : ∀ j : ℕ, n ≤ j → time j y = 1 := fun j hj => Subtype.ext (by
        simp only [time, coe_projIcc, Icc.coe_one]
        have h1 : 1 ≤ (j : ℝ) * δ y :=
          hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hδ y).1.le)
        simp [h1])
      rw [hPs, ih, hone m hm, hone (m + 1) (hm.trans m.le_succ)]
      exact rotationTo_self _ _
  let N : X → ℕ := fun y => ⌈(δ y)⁻¹⌉₊
  have hN : ∀ y, 1 ≤ (N y : ℝ) * δ y := fun y => by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (δ y)⁻¹) (hδ y).1.le
    rwa [inv_mul_cancel₀ (hδ y).1.ne'] at h
  refine ⟨fun y => P (N y) y, continuous_iff_continuousAt.2 fun q => ?_, fun y => hPd _ y,
    fun y => ?_⟩
  · obtain ⟨x, v⟩ := q
    let m := ⌈2 * (δ x)⁻¹⌉₊
    have hnear : ∀ᶠ z in 𝓝 (x, v), P m z.1 z.2 = P (N z.1) z.1 z.2 := by
      have : ∀ᶠ y in 𝓝 x, δ x / 2 < δ y :=
        δ.continuous.continuousAt.eventually (Ioi_mem_nhds (half_lt_self (hδ x).1))
      filter_upwards [continuous_fst.continuousAt.eventually this] with z hz
      have hm : 1 ≤ (m : ℝ) * δ z.1 := by
        have h1 := mul_le_mul (Nat.le_ceil (2 * (δ x)⁻¹)) hz.le (half_pos (hδ x).1).le
          (Nat.cast_nonneg _)
        have hd := (hδ x).1.ne'
        rw [show 2 * (δ x)⁻¹ * (δ x / 2) = 1 by field_simp] at h1
        exact h1
      rcases le_total m (N z.1) with h | h
      · exact (hdone _ _ _ h hm _).symm
      · exact hdone _ _ _ h (hN _) _
    exact ((hPc m).continuousAt).congr hnear
  · rw [hP0]
    refine congrArg (fun s => H (s, y)) (Subtype.ext ?_)
    simp [time, hN y]

/-- A rotation that fixes the third axis multiplies the horizontal part by that of the image of
the first axis, a number of norm one. -/
theorem planar_apply_of_fixes (M : V3 ≃ₗᵢ[ℝ] V3)
    (hdet : LinearMap.det M.toLinearEquiv.toLinearMap = 1)
    (h2 : M (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1) :
    ‖(⟨M (EuclideanSpace.single 0 1) 0, M (EuclideanSpace.single 0 1) 1⟩ : ℂ)‖ = 1 ∧
      ∀ x, (⟨M x 0, M x 1⟩ : ℂ) =
        ⟨M (EuclideanSpace.single 0 1) 0, M (EuclideanSpace.single 0 1) 1⟩ * ⟨x 0, x 1⟩ := by
  set e : Fin 3 → V3 := fun i => EuclideanSpace.single i 1
  have hi : ∀ i j, ⟪M (e i), M (e j)⟫ = if i = j then 1 else 0 := fun i j => by
    rw [M.inner_map_map]
    simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hz : ∀ i, i ≠ 2 → M (e i) 2 = 0 := fun i hne => by
    have := hi i 2
    simp only [e, h2] at this
    simpa [EuclideanSpace.inner_single_right, hne] using this
  have hcoord : ∀ i j, ⟪M (e i), M (e j)⟫ =
      M (e i) 0 * M (e j) 0 + M (e i) 1 * M (e j) 1 + M (e i) 2 * M (e j) 2 := fun i j => by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have a00 := (hcoord 0 0).symm.trans (hi 0 0)
  have a11 := (hcoord 1 1).symm.trans (hi 1 1)
  have a01 := (hcoord 0 1).symm.trans (hi 0 1)
  rw [hz 0 (by decide)] at a00 a01
  rw [hz 1 (by decide)] at a11 a01
  simp only [if_pos, if_neg (show (0 : Fin 3) ≠ 1 by decide), mul_zero, add_zero] at a00 a11 a01
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hdet
  simp only [Matrix.det_fin_three, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      h2] at hdet
  simp [e] at hdet a00 a11 a01
  set c := M (EuclideanSpace.single 0 1) 0
  set s := M (EuclideanSpace.single 0 1) 1
  set a := M (EuclideanSpace.single 1 1) 0
  set b := M (EuclideanSpace.single 1 1) 1
  have hb : b = c := by linear_combination (c * hdet) - b * a00 + s * a01
  have ha : a = -s := by linear_combination -(s * hdet) - a * a00 + c * a01
  refine ⟨?_, fun x => ?_⟩
  · rw [Complex.norm_def, Real.sqrt_eq_one]
    simp only [Complex.normSq_apply]
    linarith
  · have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext i; fin_cases i <;> simp [e]
    have h2' : M (e 2) = e 2 := h2
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, h2']
    refine Complex.ext ?_ ?_ <;>
      simp [e, show M (EuclideanSpace.single 0 1) 0 = c from rfl,
        show M (EuclideanSpace.single 0 1) 1 = s from rfl,
        show M (EuclideanSpace.single 1 1) 0 = a from rfl,
        show M (EuclideanSpace.single 1 1) 1 = b from rfl, ha, hb] <;> ring

/-- A family of isometries, continuous at each vector, is continuous on a continuous vector. -/
theorem continuousAt_isometry_apply {X : Type*} [TopologicalSpace X] {A : X → (V3 ≃ₗᵢ[ℝ] V3)}
    {f : X → V3} {a : X} (hA : ∀ x, ContinuousAt (fun b => A b x) a) (hf : ContinuousAt f a) :
    ContinuousAt (fun b => A b (f b)) a := by
  have e : (fun b => A b (f b)) = fun b => f b 0 • A b (EuclideanSpace.single 0 1) +
      f b 1 • A b (EuclideanSpace.single 1 1) + f b 2 • A b (EuclideanSpace.single 2 1) := by
    funext b
    have hx : f b = f b 0 • EuclideanSpace.single 0 1 + f b 1 • EuclideanSpace.single 1 1 +
        f b 2 • EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul]
  rw [e]
  have h := fun k => ((PiLp.continuous_apply 2 _ k).continuousAt.comp hf).smul
    (hA (EuclideanSpace.single k 1))
  exact ((h 0).add (h 1)).add (h 2)

/-- The inverses of a continuous family of isometries form one. -/
theorem continuousAt_isometry_symm_apply {X : Type*} [TopologicalSpace X]
    {A : X → (V3 ≃ₗᵢ[ℝ] V3)} {f : X → V3} {a : X} (hA : ∀ x, ContinuousAt (fun b => A b x) a)
    (hf : ContinuousAt f a) : ContinuousAt (fun b => (A b).symm (f b)) a := by
  have e : (fun b => (A b).symm (f b)) = fun b =>
      ⟪A b (EuclideanSpace.single 0 1), f b⟫ • (EuclideanSpace.single 0 1 : V3) +
        ⟪A b (EuclideanSpace.single 1 1), f b⟫ • (EuclideanSpace.single 1 1 : V3) +
        ⟪A b (EuclideanSpace.single 2 1), f b⟫ • (EuclideanSpace.single 2 1 : V3) := by
    funext b
    conv_rhs => rw [← (A b).apply_symm_apply (f b), (A b).inner_map_map, (A b).inner_map_map,
      (A b).inner_map_map]
    ext i; fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  rw [e]
  have h := fun k => ((hA (EuclideanSpace.single k 1)).inner (𝕜 := ℝ) hf).smul
    (continuousAt_const (y := (EuclideanSpace.single k 1 : V3)))
  exact ((h 0).add (h 1)).add (h 2)

end Canon

end
