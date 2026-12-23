/-
Tests for height functions restricted to a link.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Links3.Analysis.NondegenerateOnLine
import Canon.Lemmas.Links3.Knot.LastCoordinate
import Canon.Published2.ThinPosition
import Canon.Published3.Analysis.MorseOnLine.Sanity
import Canon.Published3.Knot.HeightFunction
import Canon.Published3.Knot.HeightMaxima

/-!
# Tests for `Published3.IsMorseOn` and `Published3.numMaxima`

* For the third coordinate of `ℝ³` these are the Morse links and the number of maxima of the height;
  for the height of the 3-sphere they are, on links of `ℝ³`, those of the squared distance from the
  origin.
* Values on the round circle: the squared distance from a point off the axis is Morse with one
  maximum, that from a point of the axis is constant; `x₀² + x₀` has two maxima.
* Non-examples: a function with corners along the knot, and one with a flat critical point.
* A Morse function has finitely many maxima, at least one, and as many minima.
-/

namespace Published3.HeightFunctionSanity

open Published2.ThinPosition Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {h : M → ℝ}

/-- For a smooth function the condition is that the second derivative along the link does not vanish
where the first does. -/
theorem isMorseOn_iff_deriv {n : ℕ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (L : Knot.Link I M n) :
    IsMorseOn h L ↔ ∀ i t, deriv (fun s => h (L i s)) t = 0 →
      deriv (deriv fun s => h (L i s)) t ≠ 0 := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun t => h (L i t) := fun i => (hh.comp (L.contMDiff i)).contDiff
  refine forall_congr' fun i => ?_
  rw [and_iff_right (h1 i),
    hasNondegenerateCriticalPoints_iff_deriv ((h1 i).differentiable (by simp))]

/-- The condition is that the restriction of the function to each component, a function of the
parameter, is a Morse function in the usual sense. -/
theorem isMorseOn_iff_isMorseFunction {n : ℕ} (L : Knot.Link I M n) :
    IsMorseOn h L ↔ ∀ i, Export.Manifold.IsMorseFunction 1
      fun x : EuclideanSpace ℝ (Fin 1) => h (L i (x 0)) := by
  refine forall_congr' fun i => ⟨fun h1 => (MorseOnLineSanity.isMorseFunction_iff h1.1).2 h1.2,
    fun h1 => ?_⟩
  have h2 : ContDiff ℝ ∞ fun t => h (L i t) :=
    h1.contMDiff.contDiff.comp (f := fun t : ℝ => (!₂[t] : EuclideanSpace ℝ (Fin 1)))
      (contDiff_euclidean.2 fun i => by fin_cases i; exact contDiff_id)
  exact ⟨h2, (MorseOnLineSanity.isMorseFunction_iff h2).1 h1⟩

variable {K : Knot.Link I M 1}

/-- The values of a function along a knot are periodic. -/
theorem periodic (h : M → ℝ) (K : Knot.Link I M 1) :
    Function.Periodic (fun t => h (K 0 t)) (2 * Real.pi) := fun t => congrArg h (K.periodic 0 t)

/-- A local maximum stays one when the parameter is moved by a multiple of the period. -/
theorem isLocalMax_of_add {t : ℝ} {k : ℤ}
    (ht : IsLocalMax (fun s => h (K 0 s)) (t + k * (2 * Real.pi))) :
    IsLocalMax (fun s => h (K 0 s)) t := by
  have h1 := ht.comp_continuous (g := fun s : ℝ => s + k * (2 * Real.pi))
    (continuous_id.add continuous_const).continuousAt
  have h2 : ((fun s => h (K 0 s)) ∘ fun s : ℝ => s + k * (2 * Real.pi)) = fun s => h (K 0 s) :=
    funext fun s => ((periodic h K).int_mul k) s
  rwa [h2] at h1

/-- The maxima can be counted on one turn of the knot. -/
theorem numMaxima_eq_encard : numMaxima h K =
    {t | t ∈ Ico 0 (0 + 2 * Real.pi) ∧ IsLocalMax (fun s => h (K 0 s)) t}.encard := by
  have hinj : InjOn (K 0) {t | t ∈ Ico 0 (0 + 2 * Real.pi) ∧ IsLocalMax (fun s => h (K 0 s)) t} := by
    intro s hs t ht hst
    obtain ⟨-, k, hk⟩ := K.injective hst
    have h1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2, Real.pi_pos]
    have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa [h2, sub_eq_zero] using hk
  rw [← hinj.encard_image, numMaxima]
  congr 1
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨t₀, ht₀, k, rfl⟩ := Knot.OneBridge.exists_mem_Ico_add_int_mul 0 t
    exact ⟨t₀, ⟨ht₀, isLocalMax_of_add ht⟩, (((K.periodic 0).int_mul k) t₀).symm⟩
  · rintro ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨t, rfl, ht⟩

/-- A continuous function has a maximum on every knot. -/
theorem one_le_numMaxima (hh : Continuous h) : 1 ≤ numMaxima h K := by
  obtain ⟨t, -, ht⟩ := NondegenerateCritical.exists_forall_le_of_periodic
    (hh.comp (K.contMDiff 0).continuous) Real.two_pi_pos (periodic h K) 0
  exact one_le_encard_iff_nonempty.2 ⟨K 0 t, t, rfl, Filter.Eventually.of_forall ht⟩

/-- A constant function has infinitely many maxima. -/
theorem numMaxima_const (c : ℝ) : numMaxima (fun _ => c) K = ⊤ := by
  rw [numMaxima_eq_encard, encard_eq_top_iff]
  refine (Ico_infinite (a := (0 : ℝ)) (b := 0 + 2 * Real.pi) (by linarith [Real.pi_pos])).mono
    fun t ht => ⟨ht, Filter.Eventually.of_forall fun _ => le_rfl⟩

/-- A function that is Morse on a knot has finitely many maxima there. -/
theorem numMaxima_lt_top (hK : IsMorseOn h K) : numMaxima h K < ⊤ := by
  have h1 := (hasNondegenerateCriticalPoints_iff_deriv ((hK 0).1.differentiable (by simp))).1 (hK 0).2
  rw [numMaxima_eq_encard, encard_lt_top_iff]
  exact (NondegenerateCritical.finite_isLocalMax ((hK 0).1.of_le ENat.LEInfty.out) h1 0
    (0 + 2 * Real.pi)).subset fun t ht => ⟨⟨ht.1.1, ht.1.2.le⟩, ht.2⟩

/-- A function that is Morse on a knot has as many minima there as maxima. -/
theorem numMaxima_neg (hK : IsMorseOn h K) : numMaxima (fun x => -h x) K = numMaxima h K := by
  have h1 := (hasNondegenerateCriticalPoints_iff_deriv ((hK 0).1.differentiable (by simp))).1 (hK 0).2
  have h2 : ∀ t, IsLocalMax (fun s => -h (K 0 s)) t ↔ IsLocalMin (fun s => h (K 0 s)) t :=
    fun t => ⟨fun ht => by simpa using ht.neg, fun ht => ht.neg⟩
  simp only [numMaxima_eq_encard, h2]
  exact (NondegenerateCritical.encard_isLocalMax_eq_encard_isLocalMin
    ((hK 0).1.of_le ENat.LEInfty.out) h1 (periodic h K) Real.two_pi_pos 0).symm

end General

section Space

variable {n : ℕ}

/-- For the third coordinate of `ℝ³` the condition is that the link is a Morse link. -/
theorem isMorseOn_thirdCoordinate
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsMorseOn (fun x => x 2) L ↔ L.IsMorse :=
  isMorseOn_iff_deriv (EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff L

/-- For the third coordinate of `ℝ³` one counts the maxima of the height. -/
theorem numMaxima_thirdCoordinate
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    numMaxima (fun x => x 2) K = numHeightMaxima K := rfl

/-- On a link of `ℝ³ ⊂ S³` the height of the 3-sphere is Morse exactly if the squared distance from
the origin is. -/
theorem isMorseOn_sphereHeight (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsMorseOn sphereHeight L.toSphere ↔ IsMorseOn (fun x => ‖x‖ ^ 2) L := by
  refine forall_congr' fun i => ?_
  have hs : ∀ x, sphereHeight x = (x : EuclideanSpace ℝ (Fin 4)) 3 := fun _ => rfl
  have h1 := LastCoordinate.contDiff_norm_sq L i
  have h2 : ContDiff ℝ ∞ fun t => sphereHeight (L.toSphere i t) := by
    simp only [hs, Knot.Link.toSphere_apply, LastCoordinate.stereoInv_apply_three]
    exact (h1.sub contDiff_const).div (h1.add contDiff_const) fun t => by positivity
  rw [and_iff_right h1, and_iff_right h2,
    hasNondegenerateCriticalPoints_iff_deriv (h1.differentiable (by simp)),
    hasNondegenerateCriticalPoints_iff_deriv (h2.differentiable (by simp))]
  refine forall_congr' fun t => ?_
  rw [show deriv (fun t => sphereHeight (L.toSphere i t)) t = 0 ↔ _ from
    LastCoordinate.deriv_eq_zero_iff L i t]
  exact imp_congr_right fun h => not_congr (LastCoordinate.deriv_deriv_eq_zero_iff L i t h)

/-- On a knot of `ℝ³ ⊂ S³` the height of the 3-sphere has as many maxima as the squared distance
from the origin. -/
theorem numMaxima_sphereHeight (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    numMaxima sphereHeight K.toSphere = numMaxima (fun x => ‖x‖ ^ 2) K := by
  have h1 : ∀ s t, sphereHeight (K.toSphere 0 s) ≤ sphereHeight (K.toSphere 0 t) ↔
      ‖K 0 s‖ ^ 2 ≤ ‖K 0 t‖ ^ 2 := by
    intro s t
    have hs : ∀ x, sphereHeight x = (x : EuclideanSpace ℝ (Fin 4)) 3 := fun _ => rfl
    simp only [hs, Knot.Link.toSphere_apply, LastCoordinate.stereoInv_apply_three]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> intro h <;> linarith
  simp only [numMaxima_eq_encard, IsLocalMax, IsMaxFilter, h1]

/-- The squared distance from the point `c` along the round circle. -/
theorem distSq_circle (c : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖Knot.unknot 0 t - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * (c 0 * Real.cos t + c 1 * Real.sin t) := by
  have h : Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl
  have h1 := Real.sin_sq_add_cos_sq t
  simp only [h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  linarith

/-- On the round circle the squared distance from a point is Morse exactly if the point does not lie
on the axis of the circle; from a point of the axis it is constant. -/
theorem isMorseOn_distSq_circle (c : EuclideanSpace ℝ (Fin 3)) :
    IsMorseOn (fun x => ‖x - c‖ ^ 2) Knot.unknot ↔ ¬ (c 0 = 0 ∧ c 1 = 0) := by
  have h1 : (deriv fun t => ‖Knot.unknot 0 t - c‖ ^ 2) =
      fun t => 2 * (c 0 * Real.sin t - c 1 * Real.cos t) := by
    funext t
    simp only [distSq_circle]
    have h := ((((Real.hasDerivAt_cos t).const_mul (c 0)).add
      ((Real.hasDerivAt_sin t).const_mul (c 1))).const_mul 2).const_sub (1 + ‖c‖ ^ 2)
    exact h.deriv.trans (by ring)
  have h2 : ∀ t, deriv (fun t => 2 * (c 0 * Real.sin t - c 1 * Real.cos t)) t =
      2 * (c 0 * Real.cos t + c 1 * Real.sin t) := by
    intro t
    have h := (((Real.hasDerivAt_sin t).const_mul (c 0)).sub
      ((Real.hasDerivAt_cos t).const_mul (c 1))).const_mul 2
    exact h.deriv.trans (by ring)
  have h3 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞ fun x => ‖x - c‖ ^ 2 :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contMDiff
  rw [isMorseOn_iff_deriv h3]
  constructor
  · intro h h0
    refine h 0 0 ?_ ?_
    · rw [h1]
      simp [h0.1, h0.2]
    · rw [h1, h2]
      simp [h0.1, h0.2]
  · intro h i t h3 h4
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [h1] at h3 h4
    rw [h2] at h4
    have h5 := Real.sin_sq_add_cos_sq t
    refine h ⟨?_, ?_⟩
    · linear_combination (Real.sin t / 2) * h3 + (Real.cos t / 2) * h4 - c 0 * h5
    · linear_combination (-Real.cos t / 2) * h3 + (Real.sin t / 2) * h4 - c 1 * h5

/-- On the round circle a horizontal coordinate has one maximum. -/
theorem numMaxima_coordinate_circle : numMaxima (fun x => x 0) Knot.unknot = 1 := by
  have h : ∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := fun _ => rfl
  have h1 : ∀ t, IsLocalMax (fun s => Real.cos s) t ↔ Real.sin t = 0 ∧ 0 < Real.cos t := by
    intro t
    rw [NondegenerateCritical.isLocalMax_iff Real.contDiff_cos fun t h1 h2 => ?_]
    · simp
    · have h3 := Real.sin_sq_add_cos_sq t
      simp at h1 h2
      simp [h1, h2] at h3
  rw [numMaxima, encard_eq_one]
  refine ⟨!₂[1, 0, 0], ext fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨h2, h3⟩ := (h1 t).1 ht
    have h4 : Real.cos t = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    simp [h, h2, h4]
  · rintro rfl
    exact ⟨0, by simp [h], (h1 0).2 (by simp)⟩

/-- On the round circle the function `x₀² + x₀` has two maxima, of different heights. -/
theorem numMaxima_quadratic_circle : numMaxima (fun x => x 0 ^ 2 + x 0) Knot.unknot = 2 := by
  have h : ∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0] := fun _ => rfl
  have h1 : (deriv fun s => Real.cos s ^ 2 + Real.cos s) =
      fun s => -((2 * Real.cos s + 1) * Real.sin s) := by
    funext s
    exact (((Real.hasDerivAt_cos s).pow 2).add (Real.hasDerivAt_cos s)).deriv.trans (by simp; ring)
  have h2 : ∀ t, deriv (fun s => -((2 * Real.cos s + 1) * Real.sin s)) t =
      2 * Real.sin t ^ 2 - (2 * Real.cos t + 1) * Real.cos t := by
    intro t
    have h3 := ((((Real.hasDerivAt_cos t).const_mul 2).add_const 1).mul (Real.hasDerivAt_sin t)).neg
    exact h3.deriv.trans (by ring)
  have hcos : ∀ t, Real.sin t = 0 → Real.cos t = 1 ∨ Real.cos t = -1 := by
    intro t h3
    have h4 := Real.sin_sq_add_cos_sq t
    rw [h3, zero_pow two_ne_zero, zero_add, ← one_pow 2, sq_eq_sq_iff_eq_or_eq_neg] at h4
    exact h4
  have h3 : ∀ t, IsLocalMax (fun s => Real.cos s ^ 2 + Real.cos s) t ↔ Real.sin t = 0 := by
    intro t
    rw [NondegenerateCritical.isLocalMax_iff ((Real.contDiff_cos.pow 2).add Real.contDiff_cos)
      fun t h5 h6 => ?_]
    · rw [h1, h2, neg_eq_zero, mul_eq_zero]
      constructor
      · rintro ⟨h5 | h5, h6⟩
        · rw [h5] at h6
          nlinarith [sq_nonneg (Real.sin t)]
        · exact h5
      · intro h5
        refine ⟨Or.inr h5, ?_⟩
        rcases hcos t h5 with h6 | h6 <;> rw [h5, h6] <;> norm_num
    · rw [h1] at h5 h6
      rw [h2] at h6
      rcases mul_eq_zero.1 (neg_eq_zero.1 h5) with h7 | h7
      · have h8 : Real.cos t = -1 / 2 := by linarith
        rw [h7] at h6
        nlinarith [Real.sin_sq_add_cos_sq t]
      · rcases hcos t h7 with h8 | h8 <;> rw [h7, h8] at h6 <;> norm_num at h6
  have h4 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[-1, 0, 0] := by
    intro h5
    have h6 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h5
    norm_num at h6
  rw [numMaxima, ← encard_pair h4]
  congr 1
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    have h5 := (h3 t).1 ht
    rcases hcos t h5 with h7 | h7
    · exact Or.inl (by rw [h, h5, h7])
    · exact Or.inr (by rw [h, h5, h7]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [h], (h3 0).2 (by simp)⟩
    · exact ⟨Real.pi, by simp [h], (h3 Real.pi).2 (by simp)⟩

/-- The absolute value of a horizontal coordinate has corners on the round circle and is not Morse
there. -/
theorem not_isMorseOn_corner : ¬ IsMorseOn (fun x => |x 0|) Knot.unknot := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t => |Real.cos t|) (Real.pi / 2) :=
    (h 0).1.differentiable (by simp) _
  have h2 : HasDerivAt (fun t => |Real.cos t|) 0 (Real.pi / 2) := by
    have h3 : IsLocalMin (fun t => |Real.cos t|) (Real.pi / 2) :=
      Filter.Eventually.of_forall fun t => by simp
    have h4 := h1.hasDerivAt
    rwa [h3.deriv_eq_zero] at h4
  have h3 : HasDerivAt Real.cos 0 (Real.pi / 2) := by
    rw [hasDerivAt_iff_isLittleO] at h2 ⊢
    simpa using h2
  have h4 := h3.unique (Real.hasDerivAt_cos _)
  simp at h4

/-- The cube of a horizontal coordinate has degenerate critical points on the round circle. -/
theorem not_isMorseOn_cube : ¬ IsMorseOn (fun x => x 0 ^ 3) Knot.unknot := by
  intro h
  have h1 : (deriv fun t => Real.cos t ^ 3) = fun t => -(3 * Real.cos t ^ 2 * Real.sin t) := by
    funext t
    exact ((Real.hasDerivAt_cos t).pow 3).deriv.trans (by simp)
  have h2 := (hasNondegenerateCriticalPoints_iff_deriv ((h 0).1.differentiable (by simp))).1 (h 0).2
    (Real.pi / 2)
  have h3 : (fun t => Knot.unknot 0 t 0 ^ 3) = fun t => Real.cos t ^ 3 := rfl
  rw [h3, h1] at h2
  refine h2 (by simp) ?_
  have h4 := ((((Real.hasDerivAt_cos (Real.pi / 2)).pow 2).const_mul 3).mul
    (Real.hasDerivAt_sin (Real.pi / 2))).neg
  exact h4.deriv.trans (by simp)

end Space

end Published3.HeightFunctionSanity
