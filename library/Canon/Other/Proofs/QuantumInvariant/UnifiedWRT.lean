import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.QuantumInvariant.HabiroRing.Evaluation
import Canon.Other.Proofs.QuantumInvariant.PAdicEvaluation
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The unified invariant and the Ohtsuki series of a homology sphere

Both are characterised by the Witten–Reshetikhin–Turaev invariants: the unified invariant by its
values at all roots of unity, the Ohtsuki series by p-adic convergence at roots of unity of odd
prime power order.
-/

namespace Canon

/-- For every odd prime `p`, every `e ≥ 1` and every primitive `4pᵉ`-th root `ζ₄`, the series
converges p-adically at `ζ₄ ^ 4` to some value in `V (pᵉ) ζ₄`. -/
def ConvergesAtOddPrimePowers (s : PowerSeries ℤ) (V : ℕ → ℂˣ → ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, 0 < e → ∀ ζ₄ : ℂˣ,
    IsPrimitiveRoot (ζ₄ : ℂ) (4 * p ^ e) →
      ∃ x : ℂ, V (p ^ e) ζ₄ x ∧ HasPAdicValueAt s p ((ζ₄ : ℂ) ^ 4) x

namespace ClosedOrientedManifold

lemma isOfFinOrder_pow_four {r : ℕ} (hr : 0 < r) {ζ₄ : ℂˣ}
    (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) : IsOfFinOrder ((ζ₄ : ℂ) ^ 4) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, by rw [← pow_mul, h.pow_eq_one]⟩

/-- For every `r ≥ 1` and every primitive `4r`-th root of unity `ζ₄` the only value in `V r ζ₄` is
the value of `J` at `ζ₄ ^ 4`. -/
def InterpolatesAtRootsOfUnity (J : HabiroRing ℤ) (V : ℕ → ℂˣ → ℂ → Prop) : Prop :=
  ∀ (r : ℕ) (hr : 0 < r) (ζ₄ : ℂˣ) (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) (x : ℂ),
    V r ζ₄ x ↔ x = HabiroRing.eval ((ζ₄ : ℂ) ^ 4) (isOfFinOrder_pow_four hr h) J

/-- `J` is the unified WRT invariant of the integral homology sphere `M`: for every `r ≥ 1` and
every primitive `4r`-th root of unity `ζ₄`, the WRT invariant of `M` at `ζ = ζ₄ ^ 4` has exactly
one value, the value of `J` at `ζ`.



-/
def IsUnifiedWRTInvariant (M : ClosedOrientedManifold 3)
    (_hM : IsIntegralHomologySphere M.carrier) (J : HabiroRing ℤ) : Prop :=
  InterpolatesAtRootsOfUnity J M.IsWRTInvariant

/-- `s` is the Ohtsuki series of the integral homology sphere `M`: a series in `q - 1` with
integer coefficients that converges p-adically, at every root of unity of odd prime power order
`pᵉ` with `e ≥ 1`, to the WRT invariant of `M` there.



-/
def IsOhtsukiSeries (M : ClosedOrientedManifold 3) (_hM : IsIntegralHomologySphere M.carrier)
    (s : PowerSeries ℚ) : Prop :=
  ∃ s₀ : PowerSeries ℤ, s = PowerSeries.map (Int.castRingHom ℚ) s₀ ∧
    ConvergesAtOddPrimePowers s₀ M.IsWRTInvariant

end ClosedOrientedManifold

end Canon
