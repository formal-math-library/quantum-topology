import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous complex logarithms along homotopies

The exponential map is a covering, so continuous logarithms are determined by one value on a
preconnected space and extend along homotopies of nowhere zero functions.
-/

open scoped unitInterval
open Complex (slitPlane)

namespace Canon

/-- Two continuous logarithms of one function on a preconnected space agree if they agree at a
point. -/
theorem eq_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a, Complex.exp (f a) = Complex.exp (g a))
    (a₀ : A) (h₀ : f a₀ = g a₀) : f = g :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hf hg (funext fun a => Subtype.ext (h a)) a₀ h₀

/-- A homotopy of nowhere zero functions has a logarithm with prescribed start. -/
theorem exists_log_homotopy {A : Type*} [TopologicalSpace A] (H : C(I × A, ℂ))
    (hH : ∀ p, H p ≠ 0) (f : C(A, ℂ)) (h₀ : ∀ a, Complex.exp (f a) = H (0, a)) :
    ∃ L : C(I × A, ℂ), (∀ p, Complex.exp (L p) = H p) ∧ ∀ a, L (0, a) = f a := by
  let H' : C(I × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hH p⟩, by fun_prop⟩
  have h0' : ∀ a, H' (0, a) = (⟨Complex.exp (f a), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    fun a => Subtype.ext (h₀ a).symm
  refine ⟨Complex.isCoveringMap_exp.liftHomotopy H' f h0', fun p => ?_, fun a => ?_⟩
  · exact congrArg Subtype.val
      (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' f h0') p)
  · exact Complex.isCoveringMap_exp.liftHomotopy_zero H' f h0' a

theorem slitPlane_one_sub {w : ℂ} (h : ‖w‖ < 1) : 1 - w ∈ slitPlane :=
  sub_eq_add_neg (1 : ℂ) w ▸ Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

theorem exp_add_log {w u : ℂ} (hw : w ≠ 0) (hu : u ≠ 0) :
    Complex.exp (Complex.log w + Complex.log u) = w * u := by
  rw [Complex.exp_add, Complex.exp_log hw, Complex.exp_log hu]

end Canon
