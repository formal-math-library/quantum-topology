import Canon.NumberTheory.Padics.Fracture
import Canon.RingTheory.FormalGroup.FormalAModule.Curves
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The map `E : W_{p^∞}(ℤ_p) → 𝒞_p(F; ℤ_p)`, `(a₀, a₁, a₂, …) ↦ Σ^F_{i ≥ 0} aᵢ t^{pⁱ}`, the
`F`-sum being taken in the law `F` over `ℤ_p` with logarithm `Σ p⁻ⁱ X^{pⁱ}`. The ring
`W_{p^∞}(ℤ_p)` of p-typical Witt vectors is `ℤ_p^{ℕ ∪ {0}}` (Mathlib's `WittVector p ℤ_[p]`, whose
ring structure is the unique one making every Witt polynomial `w_{p^n}` a ring homomorphism)
with the addition and multiplication of `𝒞_p(F; ℤ_p)` transported along this bijection.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
def wittVectorCurve (a : WittVector p ℤ_[p]) : (hazewinkelLaw p).Curve :=
  (hazewinkelLaw p).wittToCurve (Fact.out : p.Prime).two_le a.coeff

end PadicInt
