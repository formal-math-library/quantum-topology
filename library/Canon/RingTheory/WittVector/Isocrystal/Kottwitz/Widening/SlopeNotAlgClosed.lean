import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-!
# Slopes over a perfect field

The isocrystal `E_m` is its own part of slope `m` over every perfect field, in particular over
`𝔽_p`, which is not algebraically closed, and over `𝔽̄_p`.
-/

noncomputable section

namespace SlopeWidening

open WittVector
open scoped Isocrystal

variable (p : ℕ) [Fact p.Prime]

/-- Over any perfect field `k` of characteristic `p`, the operator `p^{-m} Φ` fixes `1` in `E_m`,
and `E_m` is isoclinic of slope `m`: its part of slope `m` is everything. -/
theorem slopeSubspace_standardOneDim (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (m : ℤ) :
    Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) m 1
        (show StandardOneDimIsocrystal p k m from (1 : K(p, k))) =
      (show StandardOneDimIsocrystal p k m from (1 : K(p, k))) ∧
    Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) m = ⊤ := by
  have hp := FractionRing.p_nonzero p k
  have hmem : ∀ (q : ℚ) (v : StandardOneDimIsocrystal p k m),
      Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) q.num q.den v = v →
        v ∈ Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) q := by
    intro q v h
    let : Module (WittVector p k) (StandardOneDimIsocrystal p k m) :=
      Module.compHom _ (algebraMap (WittVector p k) K(p, k))
    refine Submodule.subset_span ?_
    show (Submodule.span (WittVector p k) (Set.range fun n : ℤ =>
      (Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) q.num q.den ^ n) v)).FG
    rw [show (fun n : ℤ =>
        (Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) q.num q.den ^ n) v) =
          fun _ => v from
        funext fun n => Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h n, Set.range_const]
    exact Submodule.fg_span_singleton v
  have hfix : Isocrystal.slopeOperator p k (StandardOneDimIsocrystal p k m) m 1
      (show StandardOneDimIsocrystal p k m from (1 : K(p, k))) =
        (show StandardOneDimIsocrystal p k m from (1 : K(p, k))) := by
    rw [Isocrystal.slopeOperator, Equiv.Perm.mul_apply, pow_one]
    change (p : K(p, k)) ^ (-m) * ((p : K(p, k)) ^ m * φ(p, k) 1) = 1
    rw [map_one, mul_one, ← zpow_add₀ hp, neg_add_cancel, zpow_zero]
  refine ⟨hfix, ?_⟩
  have h1 : (show StandardOneDimIsocrystal p k m from (1 : K(p, k))) ∈
      Isocrystal.slopeSubspace p k (StandardOneDimIsocrystal p k m) m := by
    refine hmem _ _ ?_
    rw [Rat.num_intCast, Rat.den_intCast]
    exact hfix
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x = @id K(p, k) x • @id (StandardOneDimIsocrystal p k m) (1 : K(p, k)) :=
    (mul_one (@id K(p, k) x)).symm
  rw [hx]
  exact Submodule.smul_mem _ _ h1

/-- Outside the source's domain: over `k = 𝔽_p`, which is not algebraically closed, `p^{-m} Φ`
fixes `1` in `E_m` and `E_m` is its own part of slope `m`. -/
theorem slopeSubspace_standardOneDim_zmod (m : ℤ) :
    Isocrystal.slopeOperator p (ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) m 1
        (show StandardOneDimIsocrystal p (ZMod p) m from (1 : K(p, ZMod p))) =
      (show StandardOneDimIsocrystal p (ZMod p) m from (1 : K(p, ZMod p))) ∧
    Isocrystal.slopeSubspace p (ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) m = ⊤ ∧
    ¬ IsAlgClosed (ZMod p) := by
  refine ⟨(slopeSubspace_standardOneDim p (ZMod p) m).1,
    (slopeSubspace_standardOneDim p (ZMod p) m).2, fun h => ?_⟩
  have := h
  exact not_finite (ZMod p)

/-- The printed case back: over `k = 𝔽̄_p` (algebraically closed), `E_m` is its own part of
slope `m`. -/
theorem slopeSubspace_standardOneDim_algebraicClosure (m : ℤ) :
    Isocrystal.slopeSubspace p (AlgebraicClosure (ZMod p))
        (StandardOneDimIsocrystal p (AlgebraicClosure (ZMod p)) m) m = ⊤ ∧
    IsAlgClosed (AlgebraicClosure (ZMod p)) :=
  ⟨(slopeSubspace_standardOneDim p (AlgebraicClosure (ZMod p)) m).2, inferInstance⟩

end SlopeWidening
