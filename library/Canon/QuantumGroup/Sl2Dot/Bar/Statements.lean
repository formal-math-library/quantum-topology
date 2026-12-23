/-
Bar invariance of the canonical basis of idempotented quantum `sl₂`.
-/
import Canon.QuantumGroup.Sl2Dot.Bar

/-!
# Bar invariance of Lusztig's canonical basis of `U̇(sl₂)`

The statement that the bar involution of the integral form of `U̇(sl₂)` fixes every element of
the canonical basis.
-/

/-- **Bar invariance of the canonical basis.**  The bar involution `ψ` of the integral form of
the idempotented quantum group `U̇(sl₂)` fixes every element of Lusztig's canonical basis `Ḃ`.

Catalogue: qt-lem-bar-invariance-of-the-canonical-basis
First proved or stated (we believe): Lusztig (1992), Canonical bases in tensor products. -/
theorem QuantumGroup.Sl2Dot.bar_canonicalBasis (x : QuantumGroup.Sl2Dot.integralForm)
    (hx : x ∈ QuantumGroup.Sl2Dot.canonicalBasis) : QuantumGroup.Sl2Dot.bar x = x := sorry
