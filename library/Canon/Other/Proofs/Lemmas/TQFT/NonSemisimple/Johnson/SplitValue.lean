import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.TQFT.NonSemisimple.StateSpace

/-!
# The pairing on the halves of a split connected manifold

When a test and a state glue to a connected closed decorated manifold, their pairing is the
invariant of that manifold times constants that are not zero. So it vanishes with the
invariant.

## Main results

* `Canon.IsStatePairing.eq_of_isGluing`
* `Canon.IsStatePairing.eq_zero_iff_of_isGluing`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- The constant `δ ^ w η λ ^ b` of a connected manifold is not zero. -/
theorem connectedConstant_ne_zero (w : ℤ) (b : ℕ) :
    cgpDelta r ^ w * cgpEta r * cgpLambda r ^ b ≠ 0 := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := Nat.AtLeastTwo.prop (n := r); omega)
  have hs : (Real.sqrt (halfOrder r) : ℂ) ≠ 0 := by
    have h : 0 < halfOrder r := by
      have := Nat.AtLeastTwo.prop (n := r)
      rw [halfOrder]
      split_ifs <;> omega
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ ?_) (one_div_ne_zero (mul_ne_zero hr hs)))
    (pow_ne_zero _ (div_ne_zero hs (pow_ne_zero _ hr)))
  simp [cgpDelta, qPow, Complex.exp_ne_zero]

variable {P : StatePairing r} {S : DecoratedSurface r}
  {N : DecoratedCobordism S (DecoratedSurface.empty r)}
  {W W₁ : DecoratedCobordism (DecoratedSurface.empty r) S}
  {C C₁ : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
  {X X₁ : ColouredTriple r} {ι : X.manifold.carrier → C.Carrier}
  {ι₁ : X₁.manifold.carrier → C₁.Carrier} {x x₁ : ℂ}

/-- A test and a state that glue to a connected manifold pair to `δ ^ n η λ ^ b₁` times its
invariant. -/
theorem IsStatePairing.eq_of_isGluing (hP : IsStatePairing P)
    (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
      ∃! x, X.IsExtendedCGPInvariant x)
    (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
      Y.IsExtendedCGPInvariant x)
    (hg : DecoratedCobordism.IsGluing W N C)
    (hX : C.IsComponentDecomposition (n := 1) (fun _ ↦ X) fun _ ↦ ι) (hx : X.IsCGPInvariant x) :
    P S N W = cgpDelta r ^ C.weight * cgpEta r *
      cgpLambda r ^ (bettiNumber ℚ 1 X.manifold.carrier).toNat * x :=
  (DecoratedCobordism.existsUnique_isZValue hE hI C).unique
    ((hP S N W).2 C ⟨W, N, C, W.isDiffeomorphic_refl, N.isDiffeomorphic_refl,
      C.isDiffeomorphic_refl, hg⟩)
    ⟨1, fun _ ↦ X, fun _ ↦ ι, fun _ ↦ x, hX,
      fun i ↦ ⟨hX.connectedSpace i, hX.isAdmissible i, .inl hx⟩, by simp⟩

/-- A test and a state that glue to a connected manifold pair to zero exactly when its invariant is
zero. -/
theorem IsStatePairing.eq_zero_iff_of_isGluing (hP : IsStatePairing P)
    (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
      ∃! x, X.IsExtendedCGPInvariant x)
    (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
      Y.IsExtendedCGPInvariant x)
    (hg : DecoratedCobordism.IsGluing W N C)
    (hX : C.IsComponentDecomposition (n := 1) (fun _ ↦ X) fun _ ↦ ι) (hx : X.IsCGPInvariant x) :
    P S N W = 0 ↔ x = 0 := by
  rw [hP.eq_of_isGluing hE hI hg hX hx, mul_eq_zero,
    or_iff_right (connectedConstant_ne_zero C.weight _)]

end Canon

end
