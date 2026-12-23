/-
Proof of the Turaev–Viro volume conjecture for the compact complement of the Borromean rings.
-/
import Canon.TuraevViro.LinkComplement.Statements
import Canon.TuraevViro.BorromeanGrowth.Proofs

/-!
# The Turaev–Viro volume conjecture for the Borromean rings complement: proof

* `TuraevViro.tendsto_log_invariantSO3_borromeanRingsComplement_proved`
-/

open scoped Manifold Real Topology

open Filter

namespace TuraevViro

/-- **Turaev–Viro volume conjecture for the Borromean rings.**

Route: Theorem 4.2 of Detcherry, Kalfagianni and Yang. Theorem 1.1 for the rings is
`Knot.Link.IsBorromeanRings.invariantSO3_eq`, by the TQFT of the tubes
(`Canon.SpatialFramedLink.exists_tubes_so3TuraevViroSum_eq`), and Habiro's formula is
`Canon.Borromean.qBrace_one_mul_braidValue`. Lemma 4.3, quantum factorials by Lobachevsky's
function, is `VolumeConjecture.abs_oddRootLogFactorial_add_le`, by integrals over stretches where
the sine is monotone and not by the formula of Euler and Maclaurin. Lemma 4.4, the largest rate of
the terms, is `VolumeConjecture.borromean_phase_le`, and for Lemma 4.5 the growth of the whole sum
is `VolumeConjecture.tendsto_log_borromeanTuraevViro`. The volume
(`Knot.Link.IsBorromeanRings.volume_complement`) and an ideal triangulation by eight tetrahedra come
from two regular ideal octahedra; the decimals are those of sixteen times `Λ(π/4)`. -/
theorem tendsto_log_invariantSO3_borromeanRingsComplement_proved
    (B : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (hB : B.IsBorromeanRings) :
    B.IsHyperbolic ∧
      (Hyperbolic.volume ↥B.complement).toReal = 2 * UpperHalfSpace.volRegularIdealOctahedron ∧
      |(Hyperbolic.volume ↥B.complement).toReal - 7.3277| < 0.00005 ∧
      (∃ X, B.IsCompactComplement X ∧ Nonempty (GluedTetrahedra ↥X)) ∧
      ∃ v : ℕ → ℝ,
        (∀ X, B.IsCompactComplement X → ∀ (T : GluedTetrahedra ↥X) (r : ℕ), Odd r → 3 ≤ r →
          T.invariantSO3 r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
        (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
        Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
          (𝓝 (Hyperbolic.volume ↥B.complement).toReal) :=
  have ⟨X, hX, G, _⟩ := hB.exists_isCompactComplement_ideal
  ⟨hB.isHyperbolic, hB.toReal_volume_complement, hB.abs_volume_complement_sub_lt,
    ⟨X, hX, ⟨G⟩⟩, hB.exists_tendsto_invariantSO3⟩

end TuraevViro
