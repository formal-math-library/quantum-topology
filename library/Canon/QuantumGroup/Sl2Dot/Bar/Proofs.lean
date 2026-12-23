/-
Proof of the bar invariance of the canonical basis of idempotented quantum `sl₂`.
-/
import Canon.QuantumGroup.Sl2Dot.Bar.Statements
import Canon.Lemmas.QuantumGroup.Sl2Dot.BarBasic

/-!
# Proof of bar invariance

The bar involution is a ring homomorphism that fixes `E`, `F` and the idempotents, and quantum
factorials are invariant under `q ↦ q⁻¹`; hence divided powers and their products are fixed.
-/

/-- The bar involution `ψ` of the integral form of `U̇(sl₂)` fixes every element of the
canonical basis `Ḃ`.

Route: the source gives no separate proof: it reads the claim off its formula (2.15) for `ψ` on the
elements `q^s E^(a) F^(b) 1_n` and `q^s F^(b) E^(a) 1_n`. Here that formula is proved on the two
families: `barExt` is multiplicative, fixes `E`, `F` and `1_n` (`barExt_E`, `barExt_F`,
`barExt_idem`) and commutes with divided powers (`barExt_divPow`, which rests on
`IdemSl2.map_qFact_of_inv`, the invariance of `[a]!` under `q ↦ q⁻¹`). -/
theorem QuantumGroup.Sl2Dot.bar_canonicalBasis_proved (x : QuantumGroup.Sl2Dot.integralForm)
    (hx : x ∈ QuantumGroup.Sl2Dot.canonicalBasis) : QuantumGroup.Sl2Dot.bar x = x := by
  apply Subtype.ext
  apply QuantumGroup.Sl2Dot.Udot.incl_injective
  rw [QuantumGroup.Sl2Dot.incl_bar]
  rcases hx with ⟨a, b, n, -, hx⟩ | ⟨a, b, n, -, hx⟩
  · rw [hx, map_mul, map_mul, QuantumGroup.Sl2Dot.barExt_divPow,
      QuantumGroup.Sl2Dot.barExt_divPow, QuantumGroup.Sl2Dot.barExt_E,
      QuantumGroup.Sl2Dot.barExt_F, QuantumGroup.Sl2Dot.barExt_idem]
  · rw [hx, map_mul, map_mul, QuantumGroup.Sl2Dot.barExt_divPow,
      QuantumGroup.Sl2Dot.barExt_divPow, QuantumGroup.Sl2Dot.barExt_E,
      QuantumGroup.Sl2Dot.barExt_F, QuantumGroup.Sl2Dot.barExt_idem]
