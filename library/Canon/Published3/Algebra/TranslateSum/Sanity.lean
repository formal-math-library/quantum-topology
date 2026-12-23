/-
Tests for the sum of the translates of a function.
-/
import Canon.Published3.Algebra.TranslateSum
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Tests for the sum of the translates of a function

* The sum is equivariant where it converges.
* An equivariant function on a space with an action of a finite group is multiplied by the order of
  the group.
* For the group `{1, -1}`, acting on the line and on the values by the sign, the sum of the
  translates of `f` is `f x - f (-x)`.
* For the group of the non-zero complex numbers, acting on itself and on `ℂ` by multiplication, the
  sum of the translates of the indicator function of `1` is the identity.
-/

namespace Published3.TranslateSumSanity

variable {k G V X : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [TopologicalSpace V] [MulAction G X] {ρ : Representation k G V} {f : X → V} {x : X}

/-- Where it converges the sum of the translates is equivariant. -/
theorem translateSum_smul [T2Space V] (hρ : ∀ γ, Continuous (ρ γ))
    (hf : Summable fun γ => ρ γ (f (γ⁻¹ • x))) (δ : G) :
    translateSum ρ f (δ • x) = ρ δ (translateSum ρ f x) := by
  rw [translateSum, ← (Equiv.mulLeft δ).tsum_eq, translateSum, hf.map_tsum (ρ δ) (hρ δ)]
  exact tsum_congr fun γ => by simp [mul_smul]

/-- For a finite group an equivariant function is multiplied by the order of the group. -/
theorem translateSum_of_equivariant [Fintype G] (hf : ∀ (γ : G) x, f (γ • x) = ρ γ (f x)) :
    translateSum ρ f x = Fintype.card G • f x := by
  simp [translateSum, tsum_fintype, hf]

/-- For the group `{1, -1}`, acting by the sign, the sum of the translates of `f` is
`f x - f (-x)`. -/
theorem translateSum_sign (f : ℝ → ℝ) (x : ℝ) :
    translateSum (DistribMulAction.toModuleEnd ℝ ℝ : Representation ℝ ℤˣ ℝ) f x =
      f x - f (-x) := by
  rw [translateSum, tsum_fintype, UnitsInt.univ, Finset.sum_pair (by decide)]
  simp [Units.smul_def, sub_eq_add_neg]

/-- For the group of the non-zero complex numbers, acting by multiplication, the sum of the
translates of the indicator function of `1` is the identity. -/
theorem translateSum_indicator (x : ℂˣ) :
    translateSum (DistribMulAction.toModuleEnd ℂ ℂ : Representation ℂ ℂˣ ℂ)
      (fun y : ℂˣ => if y = 1 then 1 else 0) x = x := by
  rw [translateSum, tsum_eq_single x fun γ h => by simp [inv_mul_eq_one, h]]
  simp [Units.smul_def]

end Published3.TranslateSumSanity
