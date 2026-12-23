import Canon.Other.Proofs.Skein.Curves
import Mathlib.Algebra.Ring.Periodic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Values of curves under values on paths

Values in a group on the path classes of a space that multiply along compositions give a value
to each segment of a curve. The values of adjacent segments multiply.

## Main definitions

* `Canon.IsPathValue`: values on path classes that multiply along compositions.
* `Canon.curveValue`: the value of a segment of a curve.
* `Canon.SimpleClosedCurve.curveIn`: a simple closed curve as a map into an open set with it.

## Main results

* `Canon.IsPathValue.curveValue_mul`: values of adjacent segments multiply.
-/

noncomputable section

open Set
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Values on path classes that multiply along compositions, the later path on the left. -/
def IsPathValue (Ψ : ∀ a b : X, Quotient a b → G) : Prop :=
  ∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
    Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ

/-- The value of the segment of a curve from the first parameter to the second. -/
def curveValue (Ψ : ∀ a b : X, Quotient a b → G) (f : C(ℝ, X)) (a b : ℝ) : G :=
  Ψ (f a) (f b) (mk ((Path.segment a b).map f.continuous))

omit [Group G] in
/-- The value of a segment is that of every path of parameters between its ends. -/
theorem curveValue_eq (Ψ : ∀ a b : X, Quotient a b → G) (f : C(ℝ, X)) {a b : ℝ} (γ : Path a b) :
    curveValue Ψ f a b = Ψ (f a) (f b) (mk (γ.map f.continuous)) := by
  exact congrArg (Ψ _ _) (Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic (Path.segment a b) γ).map f))

namespace IsPathValue

variable {Ψ : ∀ a b : X, Quotient a b → G}

/-- A constant path has value one. -/
theorem apply_refl (hΨ : IsPathValue Ψ) (a : X) : Ψ a a (Quotient.refl a) = 1 := by
  have h := hΨ a a a (.refl a) (.refl a)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact mul_eq_left.1 h.symm

/-- A reversed path has the inverse value. -/
theorem apply_symm (hΨ : IsPathValue Ψ) {a b : X} (γ : Quotient a b) :
    Ψ b a γ.symm = (Ψ a b γ)⁻¹ := by
  have h := hΨ a b a γ γ.symm
  rw [Path.Homotopic.Quotient.trans_symm, hΨ.apply_refl] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Values of adjacent segments multiply. -/
theorem curveValue_mul (hΨ : IsPathValue Ψ) (f : C(ℝ, X)) (a b c : ℝ) :
    curveValue Ψ f b c * curveValue Ψ f a b = curveValue Ψ f a c := by
  rw [curveValue_eq Ψ f ((Path.segment a b).trans (Path.segment b c)), Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, hΨ]
  rfl

/-- A segment of one parameter has value one. -/
theorem curveValue_self (hΨ : IsPathValue Ψ) (f : C(ℝ, X)) (a : ℝ) : curveValue Ψ f a a = 1 :=
  mul_eq_left.1 (hΨ.curveValue_mul f a a a)

omit [Group G] in
/-- A periodic curve gives translated segments one value. -/
theorem curveValue_add_period (f : C(ℝ, X)) (hf : Function.Periodic f 1) (a b : ℝ) :
    curveValue Ψ f (a + 1) (b + 1) = curveValue Ψ f a b := by
  let shift : C(ℝ, ℝ) := ⟨(· + 1), by fun_prop⟩
  refine (curveValue_eq Ψ f
    ((Path.segment a b).map shift.continuous : Path (a + 1) (b + 1))).trans ?_
  have hcast : ∀ {u v u' v' : X} (e : u' = u) (e' : v' = v) (c : Path u v),
      Ψ u' v' (mk (c.cast e e')) = Ψ u v (mk c) := by
    rintro u v u' v' rfl rfl c; rfl
  rw [curveValue, ← hcast (hf a) (hf b) ((Path.segment a b).map f.continuous)]
  congr 2
  exact Path.ext (funext fun t => hf _)

end IsPathValue

/-- A simple closed curve as a continuous map into an open set containing it. -/
def SimpleClosedCurve.curveIn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (γ : SimpleClosedCurve J M) (U : TopologicalSpace.Opens M)
    (h : γ.range ⊆ U) : C(ℝ, U) :=
  ⟨fun t => ⟨γ t, h ⟨t, rfl⟩⟩, γ.contMDiff_toFun.continuous.subtype_mk _⟩

end Canon

end
