/-
Tests for hyperelliptic surfaces in affine coordinates.
-/
import Canon.Lemmas.Links2.Hyperelliptic.Derivative

/-!
# Tests for `Published2.Hyperelliptic.IsModel`

On an affine piece one of the functions `x` and `y` is a local coordinate at each point.  A surface
has a model if and only if it is isomorphic to the hyperelliptic curve.  The punctured plane is the
curve `x y = 1`.  The plane is the curve `y ^ 2 = x`, with `x = t ^ 2` and `y = t`.  It is not the
curve `y ^ 2 = x ^ 3`, which has a cusp.
-/

namespace Published2.Hyperelliptic.ModelSanity

open Polynomial Set Filter Topology Manifold ComplexConjugate

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- A Riemann surface has a model with the equation `E` if and only if it is isomorphic to the
curve of this equation. -/
theorem exists_isModel_iff (E : Equation g) :
    (∃ U V, ∃ x y u v : S → ℂ, IsModel E U V x y u v) ↔
      Nonempty (RiemannSurface.Biholomorph S (Curve E)) := by
  constructor
  · rintro ⟨U, V, x, y, u, v, h⟩
    exact ⟨h.exists_biholomorph.choose⟩
  · rintro ⟨e⟩
    obtain ⟨x, y, u, v, h, -⟩ := exists_isModel_curve E
    exact ⟨_, _, _, _, _, _, h.comp e⟩

/-- On a nonsingular curve `f(x, y) = 0` the function `x` is a local coordinate where `∂f / ∂Y ≠ 0`,
and `y` is one where `∂f / ∂X ≠ 0`. -/
theorem deriv_ne_zero {f : MvPolynomial (Fin 2) ℂ} {U : Set S} {x y : S → ℂ}
    (h : IsAffinePiece f U x y) {z : S} (hz : z ∈ U) :
    ((f.pderiv 1).eval ![x z, y z] ≠ 0 → deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0) ∧
      ((f.pderiv 0).eval ![x z, y z] ≠ 0 → deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0) :=
  ⟨h.deriv_ne_zero hz zero_ne_one, h.deriv_ne_zero hz one_ne_zero⟩

/-- The functions `x` and `y` are the coordinates of a holomorphic bijection to the affine curve,
with its standard coordinates as charts. -/
theorem isAffinePiece_iff {p : ℂ[X]} (hp : p.Separable) {U : Set S} (hU : IsOpen U)
    (F : S → affineCurve p) :
    IsAffinePiece (curvePolynomial p) U (fun z => (F z).1.1) (fun z => (F z).1.2) ↔ BijOn F U univ ∧
      ContinuousOn F U ∧
        ∀ e ∈ coordinates p, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e ∘ F) (U ∩ F ⁻¹' e.source) := by
  constructor
  · intro h
    refine ⟨⟨mapsTo_univ _ _, fun z hz w hw hzw => h.bijOn.injOn hz hw (congrArg Subtype.val hzw),
      fun w _ => (h.bijOn.surjOn w.2).imp fun z hz => ⟨hz.1, Subtype.ext hz.2⟩⟩,
      continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2
        (continuousOn_iff_continuous_domRestrict.1 (h.mdifferentiableOn_x.continuousOn.prodMk
          h.mdifferentiableOn_y.continuousOn))), ?_⟩
    rintro e (he | he)
    · exact (h.mdifferentiableOn_x.mono inter_subset_left).congr fun z hz => (he _ hz.2).1
    · exact (h.mdifferentiableOn_y.mono inter_subset_left).congr fun z hz => (he _ hz.2).1
  · rintro ⟨hb, hc, h⟩
    have hF {G : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G) :
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => G (F z).1) U := fun z hz => by
      obtain ⟨e, he, hze⟩ := exists_mem_coordinates hp (F z)
      have hN : U ∩ F ⁻¹' e.source ∈ 𝓝 z :=
        (hc.isOpen_inter_preimage hU e.open_source).mem_nhds ⟨hz, hze⟩
      have h₁ : DifferentiableAt ℂ (fun t => G (e.symm t).1) (e (F z)) :=
        (hG _).comp _ ((differentiableOn_symm he).differentiableAt
          (e.open_target.mem_nhds (e.map_source hze)))
      have h₂ := h₁.mdifferentiableAt.comp z ((h e he z ⟨hz, hze⟩).mdifferentiableAt hN)
      refine (h₂.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
      filter_upwards [hN] with w hw
      rw [Function.comp_apply, Function.comp_apply, e.left_inv hw.2]
    exact isAffinePiece_curvePolynomial_iff.2 ⟨hp, hU, hF differentiable_fst,
      hF differentiable_snd, fun z _ => (F z).2,
      fun z hz w hw hzw => hb.injOn hz hw (Subtype.ext hzw),
      fun w hw => (hb.surjOn (mem_univ ⟨w, hw⟩)).imp fun z hz => ⟨hz.1, congrArg Subtype.val hz.2⟩⟩

end Surface

/-- The punctured plane is the curve `x y = 1`, by `x = t` and `y = 1 / t`. -/
theorem isAffinePiece_hyperbola :
    IsAffinePiece (S := ℂ) (.X 0 * .X 1 - 1) {0}ᶜ (fun t => t) fun t => t⁻¹ := by
  have h (w : Fin 2 → ℂ) : (MvPolynomial.X 0 * .X 1 - 1 : MvPolynomial (Fin 2) ℂ).eval w = 0 ↔
      w 0 * w 1 = 1 := by simp [sub_eq_zero]
  refine ⟨fun w hw => ⟨0, ?_⟩, isOpen_compl_singleton, mdifferentiable_id.mdifferentiableOn,
    (differentiableOn_inv.mono fun _ h => h).mdifferentiableOn,
    fun t ht => (h _).2 (mul_inv_cancel₀ ht), fun _ _ _ _ h => congrFun h 0, fun w hw => ?_⟩
  · simpa [MvPolynomial.pderiv_X_of_ne] using right_ne_zero_of_mul_eq_one ((h w).1 hw)
  · have hw' := (h w).1 hw
    refine ⟨w 0, left_ne_zero_of_mul_eq_one hw', funext fun i => ?_⟩
    fin_cases i
    exacts [rfl, (eq_inv_of_mul_eq_one_right hw').symm]

/-- The plane is the curve `y ^ 2 = x`, by `x = t ^ 2` and `y = t`. -/
theorem isAffinePiece_plane :
    IsAffinePiece (S := ℂ) (curvePolynomial X) univ (fun t => t ^ 2) fun t => t :=
  isAffinePiece_curvePolynomial_iff.2 ⟨separable_X, isOpen_univ,
    (differentiable_id.pow 2).mdifferentiable.mdifferentiableOn,
    mdifferentiable_id.mdifferentiableOn, fun t _ => by simp [affineCurve],
    fun _ _ _ _ h => congrArg Prod.snd h,
    fun w hw => ⟨w.2, trivial, Prod.ext (hw.trans eval_X) rfl⟩⟩

/-- A constant map to the curve does not identify the plane with it. -/
theorem not_isAffinePiece_const :
    ¬ IsAffinePiece (S := ℂ) (.X 1 ^ 2 - .X 0) univ (fun _ => 1) fun _ => 1 :=
  fun h => zero_ne_one (h.bijOn_curve.injOn (mem_univ 0) (mem_univ 1) rfl)

/-- The punctured plane is not the whole curve `y ^ 2 = x`. -/
theorem not_isAffinePiece_compl :
    ¬ IsAffinePiece (S := ℂ) (.X 1 ^ 2 - .X 0) {0}ᶜ (fun t => t ^ 2) fun t => t := fun h => by
  obtain ⟨t, ht, h₁⟩ := h.bijOn_curve.surjOn (show (0 : Fin 2 → ℂ) ∈ _ by simp)
  exact ht (congrFun h₁ 1)

/-- The coordinates have to be holomorphic. -/
theorem not_isAffinePiece_conj :
    ¬ IsAffinePiece (S := ℂ) (.X 1 ^ 2 - .X 0) univ (fun t => conj t ^ 2) fun t => conj t := by
  intro h
  have h₁ := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableOn_univ.1 h.mdifferentiableOn_y) 0)
  have h₂ := (h₁.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h₃ : fderiv ℂ (fun t : ℂ => conj t) 0 1 = 1 := by simpa using DFunLike.congr_fun h₂ 1
  have h₄ : fderiv ℂ (fun t : ℂ => conj t) 0 Complex.I = -Complex.I := by
    simpa using DFunLike.congr_fun h₂ Complex.I
  rw [← mul_one Complex.I, ← smul_eq_mul, map_smul, h₃] at h₄
  simp [self_eq_neg] at h₄

/-- The function `y` may not jump from one square root to the other. -/
theorem not_isAffinePiece_jump : ¬ IsAffinePiece (S := ℂ) (.X 1 ^ 2 - .X 0) univ
    (fun t => t ^ 2) fun t => if t ^ 2 = 1 then -t else t := by
  intro h
  have h₁ := ((mdifferentiableOn_univ.1 h.mdifferentiableOn_y) 1).continuousAt.continuousWithinAt
    (s := {1}ᶜ)
  have h₂ : (-1 : ℂ) = 1 := by
    refine tendsto_nhds_unique (f := fun t : ℂ => if t ^ 2 = 1 then -t else t) (l := 𝓝[≠] 1) ?_
      ((continuousAt_id.continuousWithinAt (s := {1}ᶜ)).congr' ?_)
    · simpa [ContinuousWithinAt] using h₁
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds
        (by norm_num : (1 : ℂ) ≠ -1))] with t ht ht'
      exact (if_neg fun h => (sq_eq_one_iff.1 h).elim ht ht').symm
  norm_num at h₂

/-- The curve has to be nonsingular: `y ^ 2 = x ^ 3` has a cusp. -/
theorem not_isAffinePiece_cusp :
    ¬ IsAffinePiece (S := ℂ) (.X 1 ^ 2 - .X 0 ^ 3) univ (fun t => t ^ 2) fun t => t ^ 3 := by
  intro h
  obtain ⟨i, hi⟩ := h.nonsingular 0 (by simp)
  fin_cases i <;> simp at hi

end Published2.Hyperelliptic.ModelSanity
