import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect

/-!
# The height outside finite dimension

The height of an isocrystal is the dimension of its space, so it is `0` for a space of infinite
dimension over `k = 𝔽_p`, while over `𝔽̄_p` the standard isocrystal `E_0` has height `1`.
-/

noncomputable section

namespace HeightWidening

open WittVector
open scoped Isocrystal

variable (p : ℕ) [Fact p.Prime]

/-- Outside the source's domain: over `k = 𝔽_p`, the isocrystal `ℕ →₀ K(p, 𝔽_p)` with `σ` on
each coordinate has height `0`, yet it is nonzero and not finite-dimensional over `K(p, 𝔽_p)`,
and `𝔽_p` is not algebraically closed (both standing assumptions of the source fail). -/
theorem height_finsupp_zmod :
    (letI : Isocrystal p (ZMod p) (ℕ →₀ K(p, ZMod p)) :=
      { (inferInstance : Module K(p, ZMod p) (ℕ →₀ K(p, ZMod p))) with
        frob :=
          { toFun := Finsupp.mapRange (φ(p, ZMod p)) (map_zero _)
            invFun := Finsupp.mapRange (FractionRing.frobenius p (ZMod p)).symm (map_zero _)
            map_add' := Finsupp.mapRange_add (map_add _)
            map_smul' := fun c v => Finsupp.ext fun i =>
              show φ(p, ZMod p) (c * v i) = φ(p, ZMod p) c * φ(p, ZMod p) (v i) from
                map_mul _ c (v i)
            left_inv := fun v => Finsupp.ext fun i =>
              (FractionRing.frobenius p (ZMod p)).symm_apply_apply (v i)
            right_inv := fun v => Finsupp.ext fun i =>
              (FractionRing.frobenius p (ZMod p)).apply_symm_apply (v i) } };
      Isocrystal.height p (ZMod p) (ℕ →₀ K(p, ZMod p)) = 0 ∧
        Nontrivial (ℕ →₀ K(p, ZMod p)) ∧
        ¬ FiniteDimensional K(p, ZMod p) (ℕ →₀ K(p, ZMod p)) ∧
        ¬ IsAlgClosed (ZMod p)) := by
  have hfin : ¬ FiniteDimensional K(p, ZMod p) (ℕ →₀ K(p, ZMod p)) := by
    intro h
    have hlt := Module.rank_lt_aleph0 K(p, ZMod p) (ℕ →₀ K(p, ZMod p))
    rw [rank_finsupp_self', Cardinal.mk_nat] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Module.finrank_of_not_finite hfin, inferInstance, hfin, fun h => ?_⟩
  have := h
  exact not_finite (ZMod p)

/-- The printed case back: over `k = 𝔽̄_p` (algebraically closed), the finite-dimensional
isocrystal `E_0` has height `1`. -/
theorem height_standardOneDim_algebraicClosure :
    Isocrystal.height p (AlgebraicClosure (ZMod p))
        (StandardOneDimIsocrystal p (AlgebraicClosure (ZMod p)) 0) = 1 ∧
      FiniteDimensional K(p, AlgebraicClosure (ZMod p))
        (StandardOneDimIsocrystal p (AlgebraicClosure (ZMod p)) 0) ∧
      IsAlgClosed (AlgebraicClosure (ZMod p)) :=
  ⟨Module.finrank_self _, Module.Finite.self _, inferInstance⟩

end HeightWidening
