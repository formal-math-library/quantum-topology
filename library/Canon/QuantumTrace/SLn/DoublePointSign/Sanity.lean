/-
Tests for the sign of the double points.
-/
import Canon.QuantumTrace.SLn.DoublePointSign
import Canon.QuantumTrace.SLn.Monodromy.Sanity

/-!
# Tests for the sign of the double points

* A simple curve, as the round circle, has the sign `1` for every `n`.
* The figure eight, generically immersed with one double point, has the sign `(-1)^(n-1)`, so
  `-1` for `n = 2`, and so has a constant curve, which has one point.
* For odd `n` the sign is `1`, and always its square is `1`.
* A double point is one crossing, met at two times in two orders: without triple points the sign
  is `(-1)^((n-1) m)` when `2 m` ordered pairs of different times have one value.
* Neither a homeomorphism of the circle nor an embedding of the surface changes the sign.
-/

noncomputable section

namespace Surface.DoublePointSignSanity

open scoped Manifold ContDiff
open Set Real MonodromySanity

/-- The round circle as a closed curve. -/
def circleCurve : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun a => (AddCircle.toCircle a : ℂ), continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

/-- The figure eight as a closed curve. -/
def eightCurve : C(AddCircle (1 : ℝ), ℂ) :=
  periodicLoop continuous_figureEight periodic_figureEight

/-- A simple curve has the sign `1`. -/
theorem doublePointSign_of_injective {M : Type*} [TopologicalSpace M] (n : ℕ)
    {α : C(AddCircle (1 : ℝ), M)} (h : Function.Injective α) : doublePointSign n α = 1 := by
  have : doublePoints α = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨_, _, hab, ha, hb⟩ => hab (h (ha.trans hb.symm))
  simp [doublePointSign, this]

/-- The round circle has the sign `1`. -/
theorem doublePointSign_circle (n : ℕ) : doublePointSign n circleCurve = 1 :=
  doublePointSign_of_injective n fun _ _ h =>
    AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

/-- A constant curve has one double point, its value. -/
theorem doublePointSign_const :
    doublePointSign 2 (ContinuousMap.const (AddCircle (1 : ℝ)) ()) = -1 := by
  have : doublePoints (ContinuousMap.const (AddCircle (1 : ℝ)) ()) = {()} := by
    refine subset_antisymm (fun _ _ => rfl) ?_
    rintro _ rfl
    exact ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h => by
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simp) (by norm_num)] at h
      norm_num at h, rfl, rfl⟩
  rw [doublePointSign, this]
  simp

/-- A point passed once is not counted: of the curve that is `False` at one time only and `True`
at all others only `True` is a double point. -/
theorem doublePointSign_once
    (h : IsOpen {a : AddCircle (1 : ℝ) | a ≠ 0}) :
    doublePointSign 2 (⟨fun a => a ≠ 0, continuous_Prop.2 h⟩ : C(AddCircle (1 : ℝ), Prop)) = -1 := by
  have hd : doublePoints (⟨fun a => a ≠ 0, continuous_Prop.2 h⟩ : C(AddCircle (1 : ℝ), Prop)) =
      {True} := by
    ext p
    constructor
    · rintro ⟨a, b, hab, rfl, hb⟩
      refine eq_true (fun ha => ?_)
      subst ha
      exact absurd (Eq.mp hb (fun e => hab e.symm)) (not_not_intro rfl)
    · rintro rfl
      have hne : ∀ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → ((r : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun r hr e => by
        rw [← AddCircle.coe_zero,
          AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
            ⟨hr.1.le, by simpa using hr.2⟩ (by simp)] at e
        exact hr.1.ne' e
      refine ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ((1 / 3 : ℝ) : AddCircle (1 : ℝ)), fun e => ?_,
        eq_true (hne _ ⟨by norm_num, by norm_num⟩), eq_true (hne _ ⟨by norm_num, by norm_num⟩)⟩
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by norm_num)
        (by norm_num)] at e
      norm_num at e
  rw [doublePointSign, hd]
  simp

/-- A point passed exactly twice is counted: the curve that is `False` at two times only and
`True` at all others has two double points. -/
theorem doublePointSign_twice
    (h : IsOpen {a : AddCircle (1 : ℝ) | a ≠ 0 ∧ a ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))}) :
    doublePointSign 2 (⟨fun a => a ≠ 0 ∧ a ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
      continuous_Prop.2 h⟩ : C(AddCircle (1 : ℝ), Prop)) = 1 := by
  have hne : ∀ r s : ℝ, r ∈ Ico (0 : ℝ) 1 → s ∈ Ico (0 : ℝ) 1 → r ≠ s →
      (r : AddCircle (1 : ℝ)) ≠ (s : AddCircle (1 : ℝ)) := fun r s hr hs hrs e => hrs (by
    rwa [AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hr)
      (by simpa using hs)] at e)
  have h1 : doublePoints (⟨fun a => a ≠ 0 ∧ a ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
      continuous_Prop.2 h⟩ : C(AddCircle (1 : ℝ), Prop)) = {True, False} := by
    ext p
    constructor
    · intro _
      rcases Classical.propComplete p with hp | hp
      exacts [Or.inl hp, Or.inr hp]
    · have a0 := hne (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
      rintro (rfl | rfl)
      · refine ⟨((1 / 3 : ℝ) : AddCircle (1 : ℝ)), ((1 / 4 : ℝ) : AddCircle (1 : ℝ)),
          hne _ _ (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩ <;>
        · refine eq_true ⟨?_, hne _ _ (by norm_num) (by norm_num) (by norm_num)⟩
          rw [← AddCircle.coe_zero]
          exact hne _ _ (by norm_num) (by norm_num) (by norm_num)
      · exact ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), 0, by simpa using a0,
          eq_false (fun e => e.2 rfl), eq_false (fun e => e.1 rfl)⟩
  rw [doublePointSign, h1, ncard_pair true_ne_false]
  simp

/-- The figure eight has one double point, the origin. -/
theorem doublePoints_eight : doublePoints eightCurve = {0} := by
  have hrep : ∀ a : AddCircle (1 : ℝ), ∃ r ∈ Ico (0 : ℝ) 1, (r : AddCircle (1 : ℝ)) = a ∧
      eightCurve a = figureEight r := by
    intro a
    obtain ⟨r, hr, rfl⟩ : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ a
    exact ⟨r, by simpa using hr, rfl, periodicLoop_coe _ _ r⟩
  have h0 : figureEight 0 = 0 := by simp [figureEight, Complex.ext_iff]
  have h2 : figureEight (1 / 2) = 0 := by
    simp only [figureEight, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    rw [show 2 * π * (1 / 2) = π by ring]
    simp
  ext p
  constructor
  · rintro ⟨a, b, hab, rfl, hb⟩
    obtain ⟨r, hr, rfl, er⟩ := hrep a
    obtain ⟨s, hs, rfl, es⟩ := hrep b
    have hne : r ≠ s := fun e => hab (congrArg _ e)
    rcases (figureEight_eq_iff hr hs (er.symm.trans (hb.symm.trans es))).resolve_left hne with
      ⟨h | h, -⟩ <;> rw [mem_singleton_iff, er, h] <;> assumption
  · rintro rfl
    refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_,
      (periodicLoop_coe _ _ _).trans h0, (periodicLoop_coe _ _ _).trans h2⟩
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := 1 / 2 - 0)).1
      (by rw [AddCircle.coe_sub, ← h, sub_self])
    have h1 : (k : ℝ) = 1 / 2 := by rw [zsmul_one] at hk; linarith
    have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
    omega

/-- The figure eight is generically immersed and has the sign `(-1)^(n-1)`: a kink changes the
sign by `(-1)^(n-1)`. -/
theorem doublePointSign_eight (n : ℕ) :
    IsGenericLoop 𝓘(ℝ, ℂ) eightCurve ∧ doublePointSign n eightCurve = (-1) ^ (n - 1) := by
  refine ⟨isGenericLoop_figureEight, ?_⟩
  rw [doublePointSign, doublePoints_eight]
  simp

/-- For `n = 2` the figure eight and the circle, in one free homotopy class, have different
signs. -/
theorem doublePointSign_two_ne :
    doublePointSign 2 eightCurve ≠ doublePointSign 2 circleCurve := by
  rw [(doublePointSign_eight 2).2, doublePointSign_circle]
  decide

/-- For odd `n` the sign is `1`. -/
theorem doublePointSign_odd {M : Type*} [TopologicalSpace M] {n : ℕ} (hn : Odd n)
    (α : C(AddCircle (1 : ℝ), M)) : doublePointSign n α = 1 := by
  obtain ⟨m, rfl⟩ := hn
  simp [doublePointSign, pow_mul]

/-- Without triple points the sign is read off the pairs of different times with one value: if
there are `2 m` such ordered pairs then `α` has `m` self-crossings and the sign is
`(-1)^((n-1) m)`. -/
theorem doublePointSign_of_pairs {M : Type*} [TopologicalSpace M] (n : ℕ)
    {α : C(AddCircle (1 : ℝ), M)}
    (h3 : ∀ a b c, α a = α b → α b = α c → a = b ∨ b = c ∨ a = c) {m : ℕ}
    (hm : {q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | q.1 ≠ q.2 ∧ α q.1 = α q.2}.ncard = 2 * m) :
    doublePointSign n α = (-1) ^ ((n - 1) * m) := by
  classical
  choose f g hfg hf hg using fun p : doublePoints α => p.2
  let Φ : doublePoints α × Bool → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun x => bif x.2 then (f x.1, g x.1) else (g x.1, f x.1)
  have hΦ : range Φ = {q | q.1 ≠ q.2 ∧ α q.1 = α q.2} := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨p, b⟩, rfl⟩
      cases b
      · exact ⟨(hfg p).symm, (hg p).trans (hf p).symm⟩
      · exact ⟨hfg p, (hf p).trans (hg p).symm⟩
    · rintro ⟨a, b⟩ ⟨hab, he⟩
      let p : doublePoints α := ⟨α a, a, b, hab, rfl, he.symm⟩
      have ea : a = f p ∨ a = g p := by
        rcases h3 a (f p) (g p) (hf p).symm ((hf p).trans (hg p).symm) with h | h | h
        exacts [Or.inl h, absurd h (hfg p), Or.inr h]
      have eb : b = f p ∨ b = g p := by
        rcases h3 b (f p) (g p) (he.symm.trans (hf p).symm) ((hf p).trans (hg p).symm) with
          h | h | h
        exacts [Or.inl h, absurd h (hfg p), Or.inr h]
      rcases ea with ea | ea <;> rcases eb with eb | eb
      exacts [absurd (ea.trans eb.symm) hab, ⟨(p, true), Prod.ext ea.symm eb.symm⟩,
        ⟨(p, false), Prod.ext ea.symm eb.symm⟩, absurd (ea.trans eb.symm) hab]
  have hinj : Function.Injective Φ := by
    rintro ⟨p, b⟩ ⟨p', b'⟩ h
    have hp : p = p' := by
      refine Subtype.ext ?_
      have h1 : ∀ x : doublePoints α × Bool, α (Φ x).1 = x.1.1 := by
        rintro ⟨x, _ | _⟩
        exacts [hg x, hf x]
      exact (h1 (p, b)).symm.trans ((congrArg (fun q => α q.1) h).trans (h1 (p', b')))
    subst hp
    cases b <;> cases b'
    · rfl
    · exact absurd (congrArg Prod.fst h).symm (hfg p)
    · exact absurd (congrArg Prod.fst h) (hfg p)
    · rfl
  rw [← hΦ, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hm
  rw [doublePointSign, show (doublePoints α).ncard = m by omega]

/-- An injective map of the surface and a homeomorphism of the circle do not change the sign. -/
theorem doublePointSign_comp {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (n : ℕ)
    (α : C(AddCircle (1 : ℝ), M)) (e : C(M, N)) (he : Function.Injective e)
    (φ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    doublePointSign n ((e.comp α).comp (φ : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)))) =
      doublePointSign n α := by
  have h : doublePoints ((e.comp α).comp (φ : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)))) =
      e '' doublePoints α := by
    ext p
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      exact ⟨α (φ a), ⟨φ a, φ b, fun h => hab (φ.injective h), rfl,
        he (hb.trans ha.symm)⟩, ha⟩
    · rintro ⟨_, ⟨a, b, hab, rfl, hb⟩, rfl⟩
      refine ⟨φ.symm a, φ.symm b, fun h => hab (φ.symm.injective h), ?_, ?_⟩ <;> simp [hb]
  rw [doublePointSign, doublePointSign, h, ncard_image_of_injective _ he]

end Surface.DoublePointSignSanity

end
