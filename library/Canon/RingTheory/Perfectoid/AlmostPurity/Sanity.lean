import Canon.RingTheory.Perfectoid.AlmostPurity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic

open PerfectoidTilt

namespace CompatibleRootsSanity

/-- `((x)^{1/pⁿ})♯ = x⁽ⁿ⁾`, `x ↦ x^{1/p}` shifting the coordinates of the tilt. -/
theorem sharp_iterate_pthRoot {R : Type*} [CommRing R] {p : ℕ} (n : ℕ) (x : PerfectoidTilt R p) :
    sharp ((Perfection.pthRootMonoidHom R p)^[n] x) = coeff n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (Perfection.pthRootMonoidHom R p x)

/-- The zeroth root of a compatible system of `p`-power roots of `ϖ` is `ϖ`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem root_zero {R : Type*} [CommRing R] {p : ℕ} {ϖ : R} (c : CompatibleRoots R p ϖ) :
    c.root 0 = ϖ :=
  c.2

/-- The roots are compatible: `(ϖ^{1/pⁿ⁺¹})ᵖ = ϖ^{1/pⁿ}`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem root_succ_pow {R : Type*} [CommRing R] {p : ℕ} {ϖ : R} (c : CompatibleRoots R p ϖ)
    (n : ℕ) : c.root (n + 1) ^ p = c.root n :=
  Perfection.coeffMonoidHom_pow_p' (M := R) c.flat n

/-- The source's formula: the `pⁿ`-th root of `ϖ` in the system is `((ϖ♭)^{1/pⁿ})♯`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem root_eq_sharp_iterate_pthRoot {R : Type*} [CommRing R] {p : ℕ} {ϖ : R}
    (c : CompatibleRoots R p ϖ) (n : ℕ) :
    c.root n = sharp ((Perfection.pthRootMonoidHom R p)^[n] c.flat) :=
  (sharp_iterate_pthRoot n c.flat).symm

/-- The source's convention: `ϖ♭` in the tilt, with `ϖ := (ϖ♭)♯`, has the roots
`ϖ^{1/pⁿ} = ((ϖ♭)^{1/pⁿ})♯`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem ofFlat_root {R : Type*} [CommRing R] {p : ℕ} (x : PerfectoidTilt R p) (n : ℕ) :
    (CompatibleRoots.ofFlat R p x).root n = sharp ((Perfection.pthRootMonoidHom R p)^[n] x) :=
  (sharp_iterate_pthRoot n x).symm

/-- `-1 ∈ ℤ` has no compatible system of square roots: `x² = -1` has no solution in `ℤ`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem isEmpty_int_two_neg_one : IsEmpty (CompatibleRoots ℤ 2 (-1)) := by
  refine ⟨fun c => ?_⟩
  have h0 : coeff 0 c.1 = -1 := c.2
  have h1 : coeff 1 c.1 ^ 2 = coeff 0 c.1 := Perfection.coeffMonoidHom_pow_p' (M := ℤ) c.1 0
  rw [h0] at h1
  nlinarith [sq_nonneg (coeff 1 c.1)]

/-- `2 ∈ ℝ` has a compatible system of square roots, `(2, √2, √√2, …)`.
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem nonempty_real_two_two : Nonempty (CompatibleRoots ℝ 2 2) := by
  let f : ℕ → ℝ := fun n => Real.sqrt^[n] 2
  have hf : ∀ n, f (n + 1) ^ 2 = f n := by
    intro n
    have hnn : 0 ≤ f n := by
      cases n with
      | zero => norm_num [f]
      | succ n => simp only [f, Function.iterate_succ_apply']; exact Real.sqrt_nonneg _
    simp only [f, Function.iterate_succ_apply'] at hnn ⊢
    exact Real.sq_sqrt hnn
  exact ⟨⟨⟨f, hf⟩, rfl⟩⟩

/-- In `ℤ/p`, where `x ↦ xᵖ` is the identity, the only compatible system of `p`-power roots of `ϖ`
is the constant one (the source's `K♭ = K` in characteristic `p`).
Catalogue: nt-not-compatible-system-of-p-power-roots-of. -/
theorem root_eq_of_zmod {p : ℕ} [Fact p.Prime] {ϖ : ZMod p} (c : CompatibleRoots (ZMod p) p ϖ)
    (n : ℕ) : c.root n = ϖ := by
  induction n with
  | zero => exact c.2
  | succ n ih =>
    calc c.root (n + 1) = c.root (n + 1) ^ p := (ZMod.pow_card _).symm
      _ = c.root n := Perfection.coeffMonoidHom_pow_p' (M := ZMod p) c.flat n
      _ = ϖ := ih

end CompatibleRootsSanity
