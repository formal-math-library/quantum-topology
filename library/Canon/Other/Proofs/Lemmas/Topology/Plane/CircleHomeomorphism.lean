import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Mathlib.Analysis.Complex.Isometry

/-!
# Homeomorphisms of the circle are isotopic to the identity or to the reflection

A lift of a homeomorphism of the circle to the line is a monotone function which commutes, up to a
sign, with the translation by a full turn, so the straight line joins it to the identity or to its
negative through functions of the same kind. Along rays this is an isotopy of the plane.
-/

noncomputable section

open Complex Set Metric Function Topology
open scoped Real unitInterval

namespace Canon

/-- A lift of a homeomorphism of the circle to the line is strictly monotone, and a full turn adds
a full turn or takes one away. -/
theorem exists_monotone_lift_circle (φ : Circle ≃ₜ Circle) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ x, Circle.exp (θ x) = φ (Circle.exp x)) ∧
      (StrictMono θ ∧ (∀ x, θ (x + 2 * π) = θ x + 2 * π) ∨
        StrictAnti θ ∧ ∀ x, θ (x + 2 * π) = θ x - 2 * π) := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (φ (Circle.exp 0))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x : ℝ ↦ φ (Circle.exp x), φ.continuous.comp Circle.exp.continuous⟩ : C(ℝ, Circle))
    0 e₀ he₀
  have hl : ∀ x, Circle.exp (θ x) = φ (Circle.exp x) := congrFun hθ
  have hsame : ∀ x y, θ x = θ y → ∃ m : ℤ, x = y + m * (2 * π) := fun x y h ↦
    Circle.exp_eq_exp.1 (φ.injective (by rw [← hl, ← hl, h]))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x, θ (x + 2 * π) = θ x + k * (2 * π) := by
    have h : ∀ x, ∃ k : ℤ, θ (x + 2 * π) = θ x + k * (2 * π) := fun x ↦
      Circle.exp_eq_exp.1 (by rw [hl, hl, Circle.periodic_exp])
    choose k hk using h
    have hc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
      refine Continuous.congr (f := fun x ↦ (θ (x + 2 * π) - θ x) / (2 * π)) (by fun_prop)
        fun x ↦ ?_
      have := Real.pi_pos
      simp only [comp_apply, hk x]
      field_simp
      ring
    exact ⟨k 0, fun x ↦ by rw [hk x, (isPreconnected_univ (α := ℝ)).constant hc.continuousOn
      (mem_univ x) (mem_univ 0)]⟩
  have hiter : ∀ (m : ℤ) x, θ (x + m * (2 * π)) = θ x + m * k * (2 * π) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℤ) : ℝ) * (2 * π) = x + (n : ℤ) * (2 * π) + 2 * π by push_cast; ring,
        hk, ih]
      push_cast
      ring
    | pred n ih =>
      intro x
      have := hk (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      rw [show x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = x + (-(n : ℤ) : ℤ) * (2 * π) by
        push_cast; ring, ih] at this
      push_cast at this ⊢
      linarith
  -- an intermediate value would be taken twice in one turn
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hπ := Real.pi_pos
    have h2 : θ (2 * π) = θ 0 := by simpa using hk 0
    have h01 : θ π ≠ θ 0 := fun h ↦ by
      obtain ⟨m, hm⟩ := hsame _ _ h
      have h1 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        nlinarith
      have := Int.cast_injective h1
      omega
    set c := (θ 0 + θ π) / 2 with hc
    have hx : ∃ x ∈ Ioo (0 : ℝ) π, θ x = c := by
      rcases h01.lt_or_gt with h | h
      · exact intermediate_value_Ioo' hπ.le θ.continuous.continuousOn
          ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo hπ.le θ.continuous.continuousOn ⟨by linarith, by linarith⟩
    have hy : ∃ y ∈ Ioo π (2 * π), θ y = c := by
      rcases h01.lt_or_gt with h | h
      · exact intermediate_value_Ioo (by linarith) θ.continuous.continuousOn
          ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo' (by linarith) θ.continuous.continuousOn
          ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, hxc⟩ := hx
    obtain ⟨y, hy, hyc⟩ := hy
    obtain ⟨m, hm⟩ := hsame y x (hyc.trans hxc.symm)
    have hm0 : (0 : ℝ) < m := by nlinarith [hx.2, hy.1]
    have hm1 : (m : ℝ) < 1 := by nlinarith [hx.1, hy.2]
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < 1 := by exact_mod_cast hm1
    omega
  have hinj : Injective θ := fun x y h ↦ by
    obtain ⟨m, rfl⟩ := hsame x y h
    rw [hiter] at h
    have : (m : ℝ) * k = 0 := by nlinarith [Real.pi_pos]
    rcases mul_eq_zero.1 this with h' | h'
    · simp [h']
    · exact absurd (by exact_mod_cast h') hk0
  have hpm : ∀ x ∈ Ioo (0 : ℝ) (2 * π), ∀ j : ℤ, θ x ≠ θ 0 + j * (2 * π) := fun x hx j h ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (φ.injective (by
      rw [← hl, ← hl, h]
      exact Circle.exp_eq_exp.2 ⟨j, rfl⟩) : Circle.exp x = Circle.exp 0)
    have hm0 : (0 : ℝ) < m := by nlinarith [hx.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < 1 := by exact_mod_cast hm1
    omega
  have hπ := Real.two_pi_pos
  have hend : θ (2 * π) = θ 0 + k * (2 * π) := by simpa using hk 0
  refine ⟨θ, θ.continuous, hl, ?_⟩
  rcases θ.continuous.strictMono_of_inj hinj with hm | hm
  · refine Or.inl ⟨hm, fun x ↦ ?_⟩
    have hk1 : 0 < k := by
      have h := hm hπ
      have : (0 : ℝ) < k := by nlinarith
      exact_mod_cast this
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
    · simp [hk, h]
    · have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
      obtain ⟨y, hy, hyc⟩ := intermediate_value_Ioo hπ.le θ.continuous.continuousOn
        (show θ 0 + (1 : ℤ) * (2 * π) ∈ Ioo (θ 0) (θ (2 * π)) by
          push_cast; constructor <;> nlinarith)
      exact absurd hyc (hpm y hy 1)
  · refine Or.inr ⟨hm, fun x ↦ ?_⟩
    have hk1 : k < 0 := by
      have h := hm hπ
      have : (k : ℝ) < 0 := by nlinarith
      exact_mod_cast this
    rcases (show k = -1 ∨ k ≤ -2 by omega) with h | h
    · simp [hk, h, sub_eq_add_neg]
    · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
      obtain ⟨y, hy, hyc⟩ := intermediate_value_Ioo' hπ.le θ.continuous.continuousOn
        (show θ 0 + (-1 : ℤ) * (2 * π) ∈ Ioo (θ (2 * π)) (θ 0) by
          push_cast; constructor <;> nlinarith)
      exact absurd hyc (hpm y hy (-1))

/-- A homeomorphism of the circle is joined to the identity or to the complex conjugation by a
family of norm-preserving bijections of the plane. -/
theorem exists_circle_isotopy (φ : Circle ≃ₜ Circle) :
    ∃ κ : ℂ ≃ₜ ℂ, (κ = Homeomorph.refl ℂ ∨ κ = conjCLE.toHomeomorph) ∧
      ∃ G : I → ℂ → ℂ, Continuous (fun p : I × ℂ ↦ G p.1 p.2) ∧ (∀ t, Bijective (G t)) ∧
        (∀ t z, ‖G t z‖ = ‖z‖) ∧ (∀ (r : ℝ) (u : Circle), 0 ≤ r → G 0 (r * u) = r * φ u) ∧
        ∀ z, G 1 z = κ z := by
  obtain ⟨θ, hθ, hl, hmono⟩ := exists_monotone_lift_circle φ
  obtain ⟨s, κ, hs1, hκ, hs, hκe, hlin⟩ : ∃ (s : ℝ) (κ : ℂ ≃ₜ ℂ), (s = 1 ∨ s = -1) ∧
      (κ = Homeomorph.refl ℂ ∨ κ = conjCLE.toHomeomorph) ∧
        (∀ x, θ (x + 2 * π) = θ x + s * (2 * π)) ∧
      (∀ (r x : ℝ), κ (r * Circle.exp x) = r * Circle.exp (s * x)) ∧
      ∀ t : I, Injective (fun x ↦ (1 - (t : ℝ)) * θ x + t * (s * x)) := by
    rcases hmono with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · refine ⟨1, _, Or.inl rfl, Or.inl rfl, fun x ↦ by simp [hp], fun r x ↦ by simp,
        fun t ↦ (StrictMono.injective fun x y hxy ↦ ?_)⟩
      rcases t.2.1.eq_or_lt with h | h
      · simpa [← h] using hm hxy
      · nlinarith [mul_le_mul_of_nonneg_left (hm hxy).le (sub_nonneg.2 t.2.2)]
    · refine ⟨-1, _, Or.inr rfl, Or.inr rfl, fun x ↦ by simp [hp, sub_eq_add_neg], fun r x ↦ ?_,
        fun t ↦ (StrictAnti.injective fun x y hxy ↦ ?_)⟩
      · simp [Circle.coe_exp, ← Complex.exp_conj, Complex.exp_neg]
      · rcases t.2.1.eq_or_lt with h | h
        · simpa [← h] using hm hxy
        · nlinarith [mul_le_mul_of_nonneg_left (hm hxy).le (sub_nonneg.2 t.2.2)]
  have hperiodic : Periodic (fun x ↦ θ x - s * x) (2 * π) := fun x ↦ by simp [hs]; ring
  let δ : Circle → ℝ := fun u ↦ θ (arg u) - s * arg u
  have hδ : ∀ x, δ (Circle.exp x) = θ x - s * x := by
    intro x
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    show θ (arg (Circle.exp x : ℂ)) - s * arg (Circle.exp x : ℂ) = _
    rw [hm]
    exact hperiodic.int_mul m x
  have hδc : Continuous δ := by
    rw [(Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective).continuous_iff]
    exact (hθ.sub (by fun_prop)).congr fun x ↦ (hδ x).symm
  have hκn : ∀ z, ‖κ z‖ = ‖z‖ := by
    rcases hκ with rfl | rfl <;> simp
  let G : I → ℂ → ℂ := fun t z ↦ κ z * Circle.exp ((1 - (t : ℝ)) * δ (circleDir z))
  have hGn : ∀ t z, ‖G t z‖ = ‖z‖ :=
    fun t z ↦ by simp only [G, norm_mul, hκn, Circle.norm_coe, mul_one]
  have hGexp : ∀ (t : I) {r : ℝ}, 0 < r → ∀ x, G t (r * Circle.exp x) =
      r * Circle.exp ((1 - (t : ℝ)) * θ x + t * (s * x)) := fun t r hr x ↦ by
    show κ _ * _ = _
    rw [circleDir_mul hr, hδ, hκe, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  have hpolar : ∀ z : ℂ, z ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ x : ℝ, z = r * Circle.exp x := fun z hz ↦
    ⟨‖z‖, norm_pos_iff.2 hz, arg z, by rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]⟩
  refine ⟨κ, hκ, G, continuous_iff_continuousAt.2 fun p ↦ ?_, fun t ↦ ⟨fun z w hzw ↦ ?_,
    fun w ↦ ?_⟩,
    hGn, fun r u hr ↦ ?_, fun z ↦ by simp [G]⟩
  · by_cases hp : p.2 = 0
    · rw [ContinuousAt, show G p.1 p.2 = 0 from norm_eq_zero.1 (by rw [hGn, hp, norm_zero])]
      refine squeeze_zero_norm (fun q ↦ (hGn q.1 q.2).le) ?_
      exact Continuous.tendsto' (by fun_prop) p 0 (by simp [hp])
    · have h2 : ContinuousAt (fun q : I × ℂ ↦ δ (circleDir q.2)) p :=
        hδc.continuousAt.comp ((continuousAt_circleDir hp).comp continuousAt_snd)
      exact ((κ.continuous.comp continuous_snd).continuousAt).mul
        ((continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp
          (((continuousAt_const.sub (continuous_subtype_val.comp continuous_fst).continuousAt)).mul
            h2))
  · rcases eq_or_ne z 0 with rfl | hz
    · have : ‖w‖ = 0 := by rw [← hGn t w, ← hzw, hGn, norm_zero]
      exact (norm_eq_zero.1 this).symm
    have hw : w ≠ 0 := fun h ↦ hz (norm_eq_zero.1 (by rw [← hGn t z, hzw, hGn, h, norm_zero]))
    obtain ⟨r, hr, x, rfl⟩ := hpolar z hz
    obtain ⟨r', hr', y, rfl⟩ := hpolar w hw
    have hrr : r = r' := by
      simpa [hGn, abs_of_pos hr, abs_of_pos hr', Circle.norm_coe] using congrArg (‖·‖) hzw
    subst hrr
    rw [hGexp t hr, hGexp t hr] at hzw
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext (mul_left_cancel₀ (by simp [hr.ne']) hzw) :
      Circle.exp _ = Circle.exp _)
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : ℝ) * s = m := by
      rcases hs1 with rfl | rfl
      · exact ⟨m, mul_one _⟩
      · exact ⟨-m, by simp⟩
    have : x = y + j * (2 * π) := hlin t (by
      have := hperiodic.int_mul j y
      simp only at this ⊢
      rw [hm, ← hj]
      linear_combination (-(1 - (t : ℝ))) * this)
    rw [this, show Circle.exp (y + j * (2 * π)) = Circle.exp y from
      Circle.exp_eq_exp.2 ⟨j, rfl⟩]
  · rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, norm_eq_zero.1 (by rw [hGn, norm_zero])⟩
    obtain ⟨r, hr, y, rfl⟩ := hpolar w hw
    let f : ℝ → ℝ := fun x ↦ (1 - (t : ℝ)) * θ x + t * (s * x)
    have hf : Continuous f := by fun_prop
    have hf2 : f (2 * π) = f 0 + s * (2 * π) := by
      have := hs 0
      simp only [zero_add] at this
      simp only [f, this]
      ring
    have hmem : ∃ m : ℤ, y + m * (2 * π) ∈ uIcc (f 0) (f (2 * π)) := by
      obtain ⟨a, ha⟩ : ∃ a, a ∈ uIcc (f 0) (f (2 * π)) ∧ a + 2 * π ∈ uIcc (f 0) (f (2 * π)) := by
        refine ⟨min (f 0) (f (2 * π)), left_mem_Icc.2 min_le_max, ?_⟩
        rcases hs1 with rfl | rfl
        · rw [hf2, one_mul, min_eq_left (by linarith [Real.pi_pos])]
          exact right_mem_uIcc
        · rw [hf2, neg_one_mul, min_eq_right (by linarith [Real.pi_pos]), neg_add_cancel_right]
          exact left_mem_uIcc
      refine ⟨-toIcoDiv Real.two_pi_pos a y, Icc_subset_Icc ha.1.1 ha.2.2 ?_⟩
      have := toIcoMod_mem_Ico Real.two_pi_pos a y
      rw [toIcoMod, zsmul_eq_mul] at this
      push_cast
      constructor <;> linarith [this.1, this.2]
    obtain ⟨m, hm⟩ := hmem
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hf.continuousOn hm
    refine ⟨r * Circle.exp x, ?_⟩
    rw [hGexp t hr]
    show (r : ℂ) * Circle.exp (f x) = _
    rw [hx, show Circle.exp (y + m * (2 * π)) = Circle.exp y from Circle.exp_eq_exp.2 ⟨m, rfl⟩]
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rcases hr.eq_or_lt with rfl | hr'
    · rw [ofReal_zero, zero_mul, zero_mul]
      exact norm_eq_zero.1 (by rw [hGn, norm_zero])
    · rw [hGexp 0 hr' x, ← hl x]
      simp

end Canon

end
