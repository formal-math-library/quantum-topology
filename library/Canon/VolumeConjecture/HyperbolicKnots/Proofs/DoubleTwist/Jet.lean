import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic

/-!
# Mixed derivatives as dual numbers

The value at the origin of a function of two variables and its derivatives in the first variable, in
the second variable and in both are the components of an element of the ring of dual numbers over
dual numbers.  Sums and products of functions go to sums and products in this ring.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.Jet`: the ring of values and derivatives.
* `KashaevVolumeConjecture.DoubleTwist.HasJet`: the value and the derivatives of a function.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.HasJet.mul`: the product rule.
* `KashaevVolumeConjecture.DoubleTwist.HasJet.comp_linear`: a function of a linear form.
-/

noncomputable section

open Filter Topology

namespace KashaevVolumeConjecture.DoubleTwist

/-- The ring of the values and derivatives of functions of two variables: dual numbers over dual
numbers. -/
def Jet : Type := DualNumber (DualNumber ℂ)

namespace Jet

instance : CommRing Jet := inferInstanceAs (CommRing (DualNumber (DualNumber ℂ)))

/-- The element with the given value and derivatives in the first variable, in the second variable
and in both. -/
def of (c c₁ c₂ c₁₂ : ℂ) : Jet := ((c, c₂), (c₁, c₁₂))

variable (r s : Jet) (c c₁ c₂ c₁₂ : ℂ)

/-- The value. -/
def value : ℂ := r.fst.fst

/-- The derivative in the first variable. -/
def left : ℂ := r.snd.fst

/-- The derivative in the second variable. -/
def right : ℂ := r.fst.snd

/-- The derivative in both variables. -/
def mixed : ℂ := r.snd.snd

/-- The value of a jet given by its four parts. -/
@[simp] theorem value_of : (of c c₁ c₂ c₁₂).value = c := rfl

/-- The left derivative of a jet given by its four parts. -/
@[simp] theorem left_of : (of c c₁ c₂ c₁₂).left = c₁ := rfl

/-- The right derivative of a jet given by its four parts. -/
@[simp] theorem right_of : (of c c₁ c₂ c₁₂).right = c₂ := rfl

/-- The mixed derivative of a jet given by its four parts. -/
@[simp] theorem mixed_of : (of c c₁ c₂ c₁₂).mixed = c₁₂ := rfl

/-- All parts of the jet `0` vanish. -/
theorem zero_eq : (0 : Jet) = of 0 0 0 0 := rfl

/-- The jet `1` is the constant `1`. -/
theorem one_eq : (1 : Jet) = of 1 0 0 0 := rfl

/-- The value of a sum of jets. -/
@[simp] theorem value_add : (r + s).value = r.value + s.value := rfl

/-- The left derivative of a sum of jets. -/
@[simp] theorem left_add : (r + s).left = r.left + s.left := rfl

/-- The right derivative of a sum of jets. -/
@[simp] theorem right_add : (r + s).right = r.right + s.right := rfl

/-- The mixed derivative of a sum of jets. -/
@[simp] theorem mixed_add : (r + s).mixed = r.mixed + s.mixed := rfl

/-- The value of a difference of jets. -/
@[simp] theorem value_sub : (r - s).value = r.value - s.value := rfl

/-- The left derivative of a difference of jets. -/
@[simp] theorem left_sub : (r - s).left = r.left - s.left := rfl

/-- The right derivative of a difference of jets. -/
@[simp] theorem right_sub : (r - s).right = r.right - s.right := rfl

/-- The mixed derivative of a difference of jets. -/
@[simp] theorem mixed_sub : (r - s).mixed = r.mixed - s.mixed := rfl

/-- The value of a product of jets. -/
@[simp] theorem value_mul : (r * s).value = r.value * s.value := rfl

/-- The left derivative of a product of jets. -/
@[simp]
theorem left_mul : (r * s).left = r.value * s.left + r.left * s.value :=
  (by simp : ∀ r s : DualNumber (DualNumber ℂ),
    (r * s).snd.fst = r.fst.fst * s.snd.fst + r.snd.fst * s.fst.fst) r s

/-- The right derivative of a product of jets. -/
@[simp]
theorem right_mul : (r * s).right = r.value * s.right + r.right * s.value :=
  (by simp [mul_comm] : ∀ r s : DualNumber (DualNumber ℂ),
    (r * s).fst.snd = r.fst.fst * s.fst.snd + r.fst.snd * s.fst.fst) r s

/-- The mixed derivative of a product of jets. -/
@[simp]
theorem mixed_mul : (r * s).mixed =
    r.value * s.mixed + r.left * s.right + r.right * s.left + r.mixed * s.value :=
  (by intros; simp; ring : ∀ r s : DualNumber (DualNumber ℂ), (r * s).snd.snd =
    r.fst.fst * s.snd.snd + r.snd.fst * s.fst.snd + r.fst.snd * s.snd.fst + r.snd.snd * s.fst.fst)
      r s

variable {r s}

/-- Jets with the same four parts are equal. -/
@[ext]
theorem ext (h : r.value = s.value) (h₁ : r.left = s.left) (h₂ : r.right = s.right)
    (h₃ : r.mixed = s.mixed) : r = s :=
  Prod.ext (Prod.ext h h₂) (Prod.ext h₁ h₃)

/-- The value of a finite sum of jets. -/
theorem value_sum {ι : Type*} (t : Finset ι) (f : ι → Jet) :
    (∑ i ∈ t, f i).value = ∑ i ∈ t, (f i).value :=
  map_sum (AddMonoidHom.mk' value value_add) f t

/-- The mixed derivative of a finite sum of jets. -/
theorem mixed_sum {ι : Type*} (t : Finset ι) (f : ι → Jet) :
    (∑ i ∈ t, f i).mixed = ∑ i ∈ t, (f i).mixed :=
  map_sum (AddMonoidHom.mk' mixed mixed_add) f t

/-- The product of two constant jets. -/
theorem const_mul_const (a b : ℂ) : of a 0 0 0 * of b 0 0 0 = of (a * b) 0 0 0 := by
  ext <;> simp

/-- A jet with nothing but a mixed derivative sees only the value of the other factor. -/
theorem of_mixed_mul (c : ℂ) (r : Jet) : of 0 0 0 c * r = of 0 0 0 (c * r.value) := by
  ext <;> simp

/-- A jet whose value is not zero is invertible. -/
theorem isUnit_of_value_ne_zero (h : r.value ≠ 0) : IsUnit r :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 h.isUnit)

end Jet

/-- The value and the derivatives of the function `φ (c + α x + β y)` of `x` and `y`. -/
def linearJet (φ : ℂ → ℂ) (c α β : ℂ) : Jet :=
  .of (φ c) (α * deriv φ c) (β * deriv φ c) (α * β * deriv (deriv φ) c)

/-- The value of a function of two variables at the origin and its derivatives in each variable and
in both. -/
structure HasJet (f : ℂ → ℂ → ℂ) (r : Jet) : Prop where
  value : f 0 0 = r.value
  left : HasDerivAt (fun x => f x 0) r.left 0
  right : ∃ d : ℂ → ℂ, (∀ᶠ x in 𝓝 0, HasDerivAt (f x) (d x) 0) ∧ d 0 = r.right ∧
    HasDerivAt d r.mixed 0

namespace HasJet

variable {f g : ℂ → ℂ → ℂ} {r s : Jet} {c : ℂ}

/-- The mixed derivative of a function at zero is the mixed part of its jet. -/
theorem deriv_deriv (h : HasJet f r) : deriv (fun x => deriv (f x) 0) 0 = r.mixed := by
  obtain ⟨d, h1, -, h2⟩ := h.right
  rw [EventuallyEq.deriv_eq (h1.mono fun x hx => hx.deriv), h2.deriv]

/-- The jet of a product of functions. -/
theorem mul (hf : HasJet f r) (hg : HasJet g s) : HasJet (fun x y => f x y * g x y) (r * s) := by
  obtain ⟨d, h1, h2, h3⟩ := hf.right
  obtain ⟨e, h4, h5, h6⟩ := hg.right
  refine ⟨by simp [hf.value, hg.value], ?_, fun x => d x * g x 0 + f x 0 * e x, ?_, ?_, ?_⟩
  · refine (hf.left.mul hg.left).congr_deriv ?_
    simp [hf.value, hg.value, add_comm]
  · filter_upwards [h1, h4] with x h1 h4
    exact h1.mul h4
  · simp [hf.value, hg.value, h2, h5, add_comm]
  · refine ((h3.mul hg.left).add (hf.left.mul h6)).congr_deriv ?_
    simp [hf.value, hg.value, h2, h5]
    ring

/-- The jet of a sum of functions. -/
theorem add (hf : HasJet f r) (hg : HasJet g s) : HasJet (fun x y => f x y + g x y) (r + s) := by
  obtain ⟨d, h1, h2, h3⟩ := hf.right
  obtain ⟨e, h4, h5, h6⟩ := hg.right
  refine ⟨by simp [hf.value, hg.value], hf.left.fun_add hg.left, fun x => d x + e x, ?_,
    by simp [h2, h5], h3.fun_add h6⟩
  filter_upwards [h1, h4] with x h1 h4
  exact h1.fun_add h4

/-- The jet of a difference of functions. -/
theorem sub (hf : HasJet f r) (hg : HasJet g s) : HasJet (fun x y => f x y - g x y) (r - s) := by
  obtain ⟨d, h1, h2, h3⟩ := hf.right
  obtain ⟨e, h4, h5, h6⟩ := hg.right
  refine ⟨by simp [hf.value, hg.value], hf.left.fun_sub hg.left, fun x => d x - e x, ?_,
    by simp [h2, h5], h3.fun_sub h6⟩
  filter_upwards [h1, h4] with x h1 h4
  exact h1.fun_sub h4

/-- The jet of a constant function. -/
theorem const (c : ℂ) : HasJet (fun _ _ => c) (.of c 0 0 0) :=
  ⟨rfl, hasDerivAt_const _ _, fun _ => 0, .of_forall fun _ => hasDerivAt_const _ _, rfl,
    hasDerivAt_const _ _⟩

/-- The jet of the constant function `1`. -/
theorem one : HasJet (fun _ _ => 1) 1 := const 1

/-- Functions that agree near zero have the same jets. -/
theorem congr (hf : HasJet f r) (h : ∀ᶠ x in 𝓝 0, g x =ᶠ[𝓝 0] f x) : HasJet g r := by
  have h0 : (fun x => g x 0) =ᶠ[𝓝 0] fun x => f x 0 := h.mono fun x hx => hx.eq_of_nhds
  obtain ⟨d, h1, h2, h3⟩ := hf.right
  refine ⟨h0.eq_of_nhds.trans hf.value, hf.left.congr_of_eventuallyEq h0, d, ?_, h2, h3⟩
  filter_upwards [h, h1] with x hx h1
  exact h1.congr_of_eventuallyEq hx

/-- A function has at most one jet. -/
theorem unique (hf : HasJet f r) (hg : HasJet f s) : r = s := by
  obtain ⟨d, h1, h2, h3⟩ := hf.right
  obtain ⟨e, h4, h5, h6⟩ := hg.right
  have h : d =ᶠ[𝓝 0] e := by
    filter_upwards [h1, h4] with x h1 h4
    exact h1.unique h4
  ext
  · exact hf.value.symm.trans hg.value
  · exact hf.left.unique hg.left
  · exact h2.symm.trans (h.eq_of_nhds.trans h5)
  · exact h3.unique (h6.congr_of_eventuallyEq h)

/-- A function that is constant on both axes has only a mixed derivative. -/
theorem eq_of_eventuallyEq (h : HasJet f r) (h1 : (fun x => f x 0) =ᶠ[𝓝 0] fun _ => c)
    (h2 : f 0 =ᶠ[𝓝 0] fun _ => c) : r = .of c 0 0 r.mixed := by
  obtain ⟨d, h3, h4, -⟩ := h.right
  ext
  · exact h.value.symm.trans h2.eq_of_nhds
  · exact h.left.unique ((hasDerivAt_const _ c).congr_of_eventuallyEq h1)
  · exact h4.symm.trans
      (h3.self_of_nhds.unique ((hasDerivAt_const _ c).congr_of_eventuallyEq h2))
  · rfl

/-- The jet of a finite product of functions. -/
theorem prod {ι : Type*} {t : Finset ι} {f : ι → ℂ → ℂ → ℂ} {r : ι → Jet}
    (h : ∀ i ∈ t, HasJet (f i) (r i)) : HasJet (fun x y => ∏ i ∈ t, f i x y) (∏ i ∈ t, r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The jet of a power of a function. -/
theorem pow (h : HasJet f r) (n : ℕ) : HasJet (fun x y => f x y ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

/-- A holomorphic function of a linear form. -/
theorem comp_linear {φ : ℂ → ℂ} (h : AnalyticAt ℂ φ c) (α β : ℂ) :
    HasJet (fun x y => φ (c + α * x + β * y)) (linearJet φ c α β) := by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), AnalyticAt ℂ φ (c + α * x) :=
    (by fun_prop : Continuous fun x => c + α * x).tendsto' 0 c (by simp) |>.eventually
      h.eventually_analyticAt
  have h2 : ∀ α c : ℂ, HasDerivAt (fun x => c + α * x) α 0 := fun α c => by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul α).const_add c
  refine ⟨by simp [linearJet], ?_, fun x => β * deriv φ (c + α * x), ?_, by simp [linearJet], ?_⟩
  · simp only [mul_zero, add_zero]
    refine (HasDerivAt.comp (h₂ := φ) 0 (h₂' := deriv φ c) (by
      simpa using h.differentiableAt.hasDerivAt) (h2 α c)).congr_deriv (mul_comm _ _)
  · filter_upwards [h1] with x hx
    refine (HasDerivAt.comp (h₂ := φ) 0 (h₂' := deriv φ (c + α * x)) (by
      simpa using hx.differentiableAt.hasDerivAt) (h2 β (c + α * x))).congr_deriv (mul_comm _ _)
  · refine ((HasDerivAt.comp (h₂ := deriv φ) 0 (h₂' := deriv (deriv φ) c) (by
      simpa using h.deriv.differentiableAt.hasDerivAt) (h2 α c)).const_mul β).congr_deriv ?_
    rw [linearJet, Jet.mixed_of]
    ring

end HasJet

end KashaevVolumeConjecture.DoubleTwist

end
