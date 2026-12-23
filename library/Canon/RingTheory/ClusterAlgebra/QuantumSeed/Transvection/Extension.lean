import Canon.RingTheory.ClusterAlgebra.QuantumSeed.Transvection
import Canon.RingTheory.OreLocalization.Extension

noncomputable section

open OreLocalization
open scoped nonZeroDivisors

namespace LinearMap.BilinForm.QuantumTorus

universe u v w

section Frac

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] (ω : Rˣ)
  (β : LinearMap.BilinForm ℤ L) [Nontrivial (QuantumTorus R ω β)]
  [NoZeroDivisors (QuantumTorus R ω β)] [OreSet (QuantumTorus R ω β)⁰]

/-- BZ's automorphism `τ_{b,ε}` of the skew field of fractions `F = T[(T⁰)⁻¹]` of the quantum
torus, for skew-symmetric `β`: `s⁻¹ r ↦ τ_{b,ε}(s)⁻¹ τ_{b,ε}(r)`, so that
`τ_{b,ε}(X^e) = X^{e − ε d_b(e) b}`.
Regime: `F` is Mathlib's field of LEFT fractions at the Ore structure passed as an argument, not
the library's `RightFractionRing`; no bridge. BZ's own `F(R)` is the RIGHT fractions `ab⁻¹` (§11,
p. 39), and BZ's (left) Ore condition `aR ∩ bR ≠ 0` is this library's `IsRightOreDomain`; here the
mirror side, no bridge. BZ take `b ∈ L − ker Λ` and
`Q(q^{1/2})`-automorphisms; here any `b` (for `b ∈ ker Λ` this is the identity: not printed),
`R`-linear. `transvectionOf` at that equivalence is then the printed automorphism.
The sign: the displayed formula of p. 9 is kept.
See more: berenstein-zelevinsky-quantum-cluster, §4.2, unnumbered, formula (4.9).
Catalogue: qt-def-the-automorphism-b. -/
def transvectionFrac (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ) :
    OreLocalization (QuantumTorus R ω β)⁰ (QuantumTorus R ω β) ≃ₐ[R]
      OreLocalization (QuantumTorus R ω β)⁰ (QuantumTorus R ω β) :=
  OreExtension.oreMap (transvectionAlgEquiv ω β hβ b ε)

/-- BZ's `τ_{b,ε}` on a division ring `K` identified with `F` by `E`: `E ∘ τ_{b,ε} ∘ E⁻¹`. -/
def transvectionOf {K : Type w} [DivisionRing K] [Algebra R K]
    (E : OreLocalization (QuantumTorus R ω β)⁰ (QuantumTorus R ω β) ≃ₐ[R] K)
    (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ) : K ≃ₐ[R] K :=
  E.symm.trans ((transvectionFrac ω β hβ b ε).trans E)

end Frac

end LinearMap.BilinForm.QuantumTorus
