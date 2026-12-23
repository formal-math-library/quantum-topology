/-
The Kohno–Drinfeld representation of the braid groups.
-/
import Canon.Lemmas.StrandChord.KohnoDrinfeld

/-!
# The Kohno–Drinfeld representation

The Knizhnik–Zamolodchikov associator `Φ(A, B)` and the exponentials `exp(Ω_jk / 2)` of the
chords between two strands define a homomorphism from the braid group on `n` strands to the
crossed product of the completed algebra of horizontal chord diagrams on `n` strands with the
symmetric group on the strands.

## Main definitions

* `StrandChord.kohnoDrinfeldRep n`: the Kohno–Drinfeld representation of the braid group on `n`
  strands.
-/

namespace StrandChord

open Braid BraidGroup

namespace kohnoDrinfeldRep

/-- The first component of the image of the generator `σ i` of the braid group on `n` strands
under the Kohno–Drinfeld representation: the element `Φ_i⁻¹ * exp(Ω_{i,i+1} / 2) * s_i(Φ_i)` of
the completed algebra of horizontal chord diagrams on `n` strands.  Here `Ω_{i,i+1}` is the
chord between the strands `i` and `i + 1`, `Φ_i` is the value of the Knizhnik–Zamolodchikov
associator at the sum of the chords from the strands before `i` to the strand `i` and at
`Ω_{i,i+1}`, and `s_i(Φ_i)` is its image under the transposition of the strands `i` and
`i + 1`. -/
noncomputable def gen (n : ℕ) (i : Fin (n - 1)) : CompletedHorizontalAlgebra ℂ (Fin n) :=
  Ring.inverse (KohnoDrinfeld.phiAt n i) *
    GradedCompletion.exp ((2 : ℂ)⁻¹ •
      GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (KohnoDrinfeld.chord n i)) *
    (adjSwap n i • KohnoDrinfeld.phiAt n i)

/-- Read in the completed algebra of all chord diagrams, the element `gen n i` is the first
component of the image of `σ i` under the braid group representation that the
Knizhnik–Zamolodchikov associator defines. -/
theorem toCompleted_gen (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (gen n i) =
      (BraidRep.gen kzAssociator_isAssociator.unit
        (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 2) 1) n i).left.val :=
  KohnoDrinfeld.toCompleted_conj_eq n i

end kohnoDrinfeldRep

/-- The **Kohno–Drinfeld representation** `ρ` of the braid group on `n` strands: the
homomorphism from the braid group to the crossed product of the completed algebra `𝒫_n` of
horizontal chord diagrams on `n` strands, over the complex numbers, with the symmetric group
on the strands.  The crossed product is spanned by the pairs `(D, s)` of an element `D` of
`𝒫_n` and a permutation `s` of the strands, with the product
`(D₁, s₁) (D₂, s₂) = (D₁ * s₁(D₂), s₁ s₂)`, where a permutation acts on `𝒫_n` by moving the
strands.  The generator `σ i` goes to the pair of `Φ_i⁻¹ * exp(Ω_{i,i+1} / 2) * s_i(Φ_i)` and
the transposition `s_i` of the strands `i` and `i + 1`.  Here `Ω_jk` is the diagram with one
chord, joining the strands `j` and `k`, and `Φ_i = Φ(Ω_{1…i-1,i}, Ω_{i,i+1})` is the
Knizhnik–Zamolodchikov associator at the sum of the chords from the strands before `i` to the
strand `i` and at `Ω_{i,i+1}`.  For the first generator `Φ_i = 1`, and its image is the pair of
`exp(Ω / 2)`, for the chord `Ω` between the first two strands, and the transposition of these
strands.  In a product of chord diagrams the first factor is on top.  For `n ≤ 1`, outside the
source's `n ≥ 2`, the braid group is trivial and the value is `1`.

See more: le-murakami-universal-vk p.23
See more: le-murakami-universal-vk p.23
Convention: strands and generators are numbered from 0 (`σ i` is the source's σ_{i+1}); `𝒫_n` is completed from the subalgebra the chords `Ω_jk` generate; `Φ_i` is a unit, so its inverse is never a default; `Φ(A, B)` is `KZ.phi` at `A / (2πi)`, `B / (2πi)`, beginning `1 + [A, B] / 24`; `single s D` is `(D, s)`. -/
noncomputable def kohnoDrinfeldRep (n : ℕ) :
    BraidGroup n →*
      SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n)) :=
  liftMonoid (fun i => SkewMonoidAlgebra.single (adjSwap n i) (kohnoDrinfeldRep.gen n i))
    (KohnoDrinfeld.isUnit_single (kohnoDrinfeldRep.toCompleted_gen n))
    (KohnoDrinfeld.single_comm (kohnoDrinfeldRep.toCompleted_gen n))
    (KohnoDrinfeld.single_braid (kohnoDrinfeldRep.toCompleted_gen n))

end StrandChord
