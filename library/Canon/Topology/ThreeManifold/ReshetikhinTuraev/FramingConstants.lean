import Canon.Topology.ThreeManifold.ReshetikhinTuraev.SurgerySum

noncomputable section

universe w w₂

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RibbonCategory

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] [Preadditive D] [Linear ℂ D]
  [IsAbsolutelySimple ℂ (𝟙_ D)]

/-- Walker's framing-change constant `C₊`: the surgery sum of one unlinked `+1`-framed surgery
unknot, `C₊ = Σ_i s(i) ⟨O^{+1}_i⟩ = Σ_i (d_i / X) tr(θ_i)`. The sum runs over the isomorphism
classes of simple objects of `D`, each read through a chosen representative `S_i`; `d_i` is
`qdim ℂ S_i`, `θ_i` the twist of `S_i`, `tr` the quantum trace `qtrace`, and `X` a chosen square
root of `Σ_i d_i²` (`globalDim D`), carried as data with its equation, as the source chooses it.
The bracket `⟨O^{+1}_i⟩` is read as `tr(θ_i)` (Figure 48 of the source), and the pairing of the
framing `+1` with `θ` is this library's.
Regime: the source's labels are the finitely many irreducibles of a modular Hopf algebra. The
sum is a `finsum`: with infinitely many nonzero terms its value is `0`, a junk value outside the
source's finite regime. The source takes `X ∈ ℂ×`; if `Σ_i d_i² = 0` the only root is `X = 0`
and every term is `0` (division by zero in `ℂ`), again a junk value. Modularity is not assumed
(the formula does not use it); that `C₊ ≠ 0` follows from the source's condition (8.10), and
`C₊ C₋ = 1` is its (8.22): neither is claimed here.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83), where `C₊` is introduced as the surgery sum of a `+1`-framed unknot; the weight
`s(a) = dimq a / X`, `X² = Σ (dimq a)²` (printed p. 78; pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def framingConstantPlus (X : {X : ℂ // X ^ 2 = globalDim D}) : ℂ :=
  ∑ᶠ i : SimpleClass D, qdim ℂ i.1.out / X.1 * qtrace (BalancedCategory.twist i.1.out).hom

/-- Walker's framing-change constant `C₋`: the surgery sum of one unlinked `-1`-framed surgery
unknot, `C₋ = Σ_i s(i) ⟨O^{-1}_i⟩ = Σ_i (d_i / X) tr(θ_i⁻¹)`, with the sum, `d_i`, `tr` and the
chosen root `X` of `Σ_i d_i²` as in `framingConstantPlus`. The bracket `⟨O^{-1}_i⟩` is read as
the quantum trace of the inverse twist (Figure 48 of the source). The pairing of the framing
`-1` with `θ⁻¹` is this library's convention.
Regime: as for `framingConstantPlus` (a `finsum`, junk `0` outside the finite regime or when
`X = 0`; modularity not assumed; (8.10) and (8.22) not claimed).

See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82),
where the constant is introduced as the value of a single `-1`-framed surgery unknot; the weight
`s(a) = dimq a / X`, `X² = Σ (dimq a)²` (printed p. 78).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def framingConstantMinus (X : {X : ℂ // X ^ 2 = globalDim D}) : ℂ :=
  ∑ᶠ i : SimpleClass D, qdim ℂ i.1.out / X.1 * qtrace (BalancedCategory.twist i.1.out).inv

end CategoryTheory.RibbonCategory
