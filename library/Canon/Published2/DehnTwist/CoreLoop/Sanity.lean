/-
Tests for the core loop of an annular band.
-/
import Canon.Published2.DehnTwist.CoreLoop
import Canon.Published2.DehnTwist.Band.Sanity
import Canon.Lemmas.Covering.Annulus

/-!
# Tests for `Published2.DehnTwist.AnnularBand.coreLoop`

The core loop runs through the core of the band once.  In a band of the torus it is not
null-homotopic.
-/

namespace Published2.DehnTwist.CoreLoopSanity

open scoped Manifold ContDiff
open Set BandSanity

/-! ### A band of the torus -/

/-- After a quarter of the time the core loop of a band of the torus is a quarter turn ahead in the
direction of the parametrisation, half-way up the band. -/
theorem coreLoop_quarter (b : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    b.coreLoop ⟨1 / 4, by norm_num, by norm_num⟩ =
      b (Circle.exp (Real.pi / 2), ⟨1 / 2, by norm_num, by norm_num⟩) := by
  change b.core (Circle.exp (2 * Real.pi * (1 / 4))) = b.core (Circle.exp (Real.pi / 2))
  ring_nf

/-- The core loop of the band of the torus is not null-homotopic. -/
theorem not_homotopic_coreLoop_torusBand (a : ℝ) :
    ¬ (torusBand a).coreLoop.Homotopic (Path.refl _) := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he : ∀ t : ℝ, e.symm (Circle.exp (2 * Real.pi * t)) = t := fun t => by
    rw [Homeomorph.symm_apply_eq]
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  have h0 : (torusBand a).core (Circle.exp (2 * Real.pi * 0)) = (torusBand a).core 1 := by simp
  have hc : ∀ {x y : Circle × Circle} (h : x = y) (γ : Path y y), γ.Homotopic (Path.refl y) →
      (γ.cast h h).Homotopic (Path.refl x) := by
    rintro x _ rfl γ h
    exact h
  exact mt (hc h0 _) (Separation.not_homotopic_refl_of_addCircle
    (θ := fun p : Circle × Circle => e.symm p.1) (by fun_prop)
    (c := fun t => (torusBand a).core (Circle.exp (2 * Real.pi * t))) one_ne_zero
    (fun t => by simp [core_torusBand, he]) one_pos
    ((torusBand a).coreLoop.cast h0 h0) fun t => by
      rw [Nat.cast_one, one_mul]
      rfl)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The core loop runs through the whole core of the band. -/
theorem range_coreLoop (b : AnnularBand I S) : range b.coreLoop = range b.core := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, rfl⟩) (range_subset_iff.2 fun z => ?_)
  obtain ⟨t, ht, rfl⟩ : z ∈ Circle.exp '' Ioc 0 (0 + 2 * Real.pi) :=
    (Circle.periodic_exp.image_Ioc Real.two_pi_pos 0).symm ▸ Circle.exp_surjective z
  rw [zero_add] at ht
  have hpi := Real.two_pi_pos
  refine ⟨⟨t / (2 * Real.pi), div_nonneg ht.1.le hpi.le, (div_le_one hpi).2 ht.2⟩, ?_⟩
  change b.core (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = _
  rw [mul_div_cancel₀ _ hpi.ne']

/-- The core loop passes through each point of the core only once before it returns. -/
theorem injOn_coreLoop (b : AnnularBand I S) : InjOn b.coreLoop (Iio 1) := by
  intro s hs t ht h
  have hpi := Real.two_pi_pos
  have h1 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨mul_nonneg hpi.le s.2.1, mul_lt_of_lt_one_right hpi hs⟩
    ⟨mul_nonneg hpi.le t.2.1, mul_lt_of_lt_one_right hpi ht⟩
    (congrArg Prod.fst (b.isEmbedding.injective h))
  exact Subtype.ext (mul_left_cancel₀ hpi.ne' h1)

end General

end Published2.DehnTwist.CoreLoopSanity
