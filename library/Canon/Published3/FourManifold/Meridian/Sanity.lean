import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Published3.FourManifold.Meridian

/-!
# Tests of the meridians of surfaces

The meridian loop is closed. For the plane `ℂ × 0` in `ℂ × ℂ` the meridian loops are not
null-homotopic in the complement of the plane. For the two coordinate planes of `ℂ × ℂ` the circles
in the fibres over the points other than the double point are meridians, and those over the double
point are not.
-/

noncomputable section

open Complex

namespace Published3

namespace MeridianSanity

/-- The meridian loop is closed. -/
theorem meridianLoop_one {S M : Type*} (F : S × ℂ → M) (x : S) (r : ℝ) :
    meridianLoop F x r 1 = meridianLoop F x r 0 := by
  simp [meridianLoop, exp_two_pi_mul_I]

/-- After a quarter of the time the meridian loop of the plane `ℂ × 0` is at the direction `i`. -/
theorem meridianLoop_quarter (x : ℂ) (r : ℝ) :
    meridianLoop (id : ℂ × ℂ → ℂ × ℂ) x r (1 / 4) = (x, r * I) := by
  have h : 2 * (Real.pi : ℂ) * I * ((1 / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℝ) * I := by
    push_cast
    ring
  rw [meridianLoop, h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- A loop in the punctured plane that runs once round the origin is not null-homotopic. -/
theorem not_homotopic_refl_of_exp {z : {z : ℂ // z ≠ 0}} (γ : Path z z) (c : ℂ)
    (h : ∀ t : unitInterval, (γ t : ℂ) = exp (c + 2 * Real.pi * I * (t : ℝ))) :
    ¬ γ.Homotopic (Path.refl z) := by
  rintro ⟨F⟩
  let e : C(unitInterval, ℂ) := ⟨fun t => c + 2 * Real.pi * I * (t : ℝ), by fun_prop⟩
  have h0 : z = ⟨exp c, exp_ne_zero c⟩ := Subtype.ext <| by
    rw [← γ.source, h 0]
    simp
  have H := isCoveringMap_exp.liftHomotopyRel F (f₀' := e) (f₁' := .const _ c)
    ⟨0, Or.inl rfl, by simp [e]⟩ (funext fun t => Subtype.ext (h t).symm)
    (funext fun t => h0.symm)
  have h1 : e 1 = c := (H.eq_fst 0 (Or.inr rfl)).symm.trans (H.eq_snd 0 (Or.inr rfl))
  simp [e] at h1

/-- A meridian loop of the plane `ℂ × 0` is not null-homotopic in the complement of the plane. -/
theorem not_homotopic_refl_of_isMeridianLoop {p : {p : ℂ × ℂ // p.2 ≠ 0}} (γ : Path p p) (x : ℂ)
    (r : ℝ) (h : IsMeridianLoop (id : ℂ × ℂ → ℂ × ℂ) x r (γ.map continuous_subtype_val)) :
    ¬ γ.Homotopic (Path.refl p) := by
  intro hγ
  obtain ⟨a, ha⟩ := h
  have hr : (r : ℂ) ≠ 0 := by
    rintro hr
    have := ha 0
    refine p.2 ?_
    rw [← γ.source]
    exact (congrArg Prod.snd this).trans (by simp [meridianLoop, hr])
  let f : C({p : ℂ × ℂ // p.2 ≠ 0}, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩
  refine not_homotopic_refl_of_exp (γ.map f.continuous) (log r + 2 * Real.pi * I * a)
    (fun t => ?_) (hγ.map f)
  refine (congrArg Prod.snd (ha t)).trans ?_
  rw [add_assoc, exp_add, exp_log hr, ← mul_add]
  simp [meridianLoop]

/-- There is a loop that runs once round a given circle, and it is based at a point of the
circle. -/
theorem exists_isMeridianLoop {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    (F : C(S × ℂ, M)) (x : S) (r : ℝ) :
    ∃ γ : Path (F (x, r)) (F (x, r)), IsMeridianLoop F x r γ := by
  refine ⟨⟨⟨fun t => meridianLoop F x r t, ?_⟩, ?_, ?_⟩, 0, fun t => ?_⟩
  · unfold meridianLoop
    fun_prop
  · simp [meridianLoop]
  · simp [meridianLoop, exp_two_pi_mul_I]
  · exact congrArg (meridianLoop F x r) (zero_add _).symm

/-- A constant loop runs once round no circle of positive radius. -/
theorem not_isMeridianLoop_refl (x : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ × ℂ) :
    ¬ IsMeridianLoop (id : ℂ × ℂ → ℂ × ℂ) x r (Path.refl p) := by
  rintro ⟨a, h⟩
  have h0 := congrArg Prod.snd ((h 0).symm.trans (h ⟨1 / 2, by norm_num, by norm_num⟩))
  have e : 2 * (Real.pi : ℂ) * I * ((a + 1 / 2 : ℝ) : ℂ) =
      2 * Real.pi * I * a + Real.pi * I := by
    push_cast
    ring
  simp only [meridianLoop, id, e, exp_add, exp_pi_mul_I, mul_neg, mul_one, Set.Icc.coe_zero,
    add_zero] at h0
  exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _) (self_eq_neg.mp h0)

/-- The two coordinate planes of `ℂ × ℂ`, which meet in the origin. -/
def coordinatePlanes (b : Bool) : ℂ × ℂ → ℂ × ℂ :=
  if b then Prod.swap else id

/-- The circles in the fibres over the points `x ≠ 0` of the first coordinate plane are meridians
of it, and those over the double point are not. -/
theorem isMeridianCircle_coordinatePlanes (x : ℂ) (r : ℝ) :
    IsMeridianCircle coordinatePlanes ∅ false x r ↔ 0 < r ∧ x ≠ 0 := by
  constructor
  · rintro ⟨hr, -, h⟩
    refine ⟨hr, ?_⟩
    rintro rfl
    have := (h 0 (by simpa using hr.le) true 0 rfl).2
    simp at this
  · rintro ⟨hr, hx⟩
    refine ⟨hr, fun v _ => Set.notMem_empty _, fun v _ j y h => ?_⟩
    cases j
    · simp only [coordinatePlanes, Bool.false_eq_true, if_false, id, Prod.mk.injEq] at h
      exact ⟨h.2.symm, by rw [h.1]⟩
    · simp only [coordinatePlanes, if_true, Bool.false_eq_true, if_false, id, Prod.swap_prod_mk,
        Prod.mk.injEq] at h
      exact absurd h.1.symm hx

/-- In the complement of the point `(0, 1)` the circles over the origin are meridians as long as
their radius is less than one. -/
theorem isMeridianCircle_singleton (r : ℝ) :
    IsMeridianCircle (fun _ : Unit => (id : ℂ × ℂ → ℂ × ℂ)) {((0 : ℂ), (1 : ℂ))} () 0 r ↔
      0 < r ∧ r < 1 := by
  constructor
  · rintro ⟨hr, h, -⟩
    refine ⟨hr, ?_⟩
    by_contra h1
    exact h 1 (by simpa using h1) rfl
  · rintro ⟨hr, h1⟩
    refine ⟨hr, fun v hv h => ?_, fun v _ j y h => ?_⟩
    · obtain rfl : v = 1 := congrArg Prod.snd h
      rw [norm_one] at hv
      exact absurd hv (not_le.mpr h1)
    · have h' := Prod.mk.injEq _ _ _ _ ▸ h
      exact ⟨h'.2.symm, by rw [h'.1]⟩

end MeridianSanity

end Published3

end
