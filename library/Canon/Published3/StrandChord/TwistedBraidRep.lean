/-
The braid group representation of an associator for a Lie algebra, conjugated by a twist.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeightSeries
import Canon.Published3.LieAlgebra.IteratedTwist
import Canon.Published3.ChordDiagram.StrandGroup

/-!
# The twisted braid representation

An associator represents the braid group by chord diagrams and permutations of the strands, and the
weight system of a Lie algebra `L` turns the chord diagrams into series over the tensor powers of
`U(L)`. This is the braid representation of the quasi-triangular quasi-Hopf algebra `U(L)⟦h⟧` of
Drinfeld. A twist `F` of this algebra changes the representation by conjugation with the iterated
twist.

## Main definitions

* `Published3.twistedBraidRep B hB b hb h F n`: the conjugated representation.
-/

noncomputable section

namespace Published3

open Braid StrandChord UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis κ K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

/-- The weight system on pairs: an invertible formal sum of chord diagrams with a permutation of the
strands goes to its weight with the same permutation of the factors. -/
def twistedBraidRep.weight (n : ℕ) :
    StrandGroup K (Fin n) →* (PowerSeries (⨂[K] _ : Fin n, UniversalEnvelopingAlgebra K L))ˣ
      ⋊[seriesPermAut K L (Fin n)] Equiv.Perm (Fin n) :=
  SemidirectProduct.map (Units.map (strandLieWeightSeries B hB b hb (Fin n)).toMonoidHom)
    (MonoidHom.id _) fun s => MonoidHom.ext fun X => Units.ext
      (strandLieWeightSeries_pull (fun a => some (s.symm a)) X.val)

variable [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}

/-- The **twisted braid representation**: the representation of the braid group on `n` strands that
an associator `Φ` gives for a Lie algebra `L` with an invariant form, conjugated by the iterated
twist `F^(n)` of a twist `F` of `U(L)⟦h⟧`. Its values are pairs of an invertible series over the
`n`-th tensor power of `U(L)` and a permutation of the factors.

Let `Φ_i` be the weight of the associator placed on the strands before `i`, as one block, on the
strand `i` and on the strand `i + 1`, and let `R_i` be the series `exp(h t / 2)` on the factors `i`
and `i + 1`, for the Casimir tensor `t`. With the transposition `s_i` of these factors the generator
`σ i` goes to `F^(n) (Φ_i⁻¹ (R_i s_i) Φ_i) (F^(n))⁻¹`. This is the braid representation of the
twisted algebra, which has the coproduct `F Δ F⁻¹` and the R-matrix `F₂₁ exp(h t / 2) F⁻¹`.

Original citation: Kassel, Quantum Groups.
See more: standard notion (braid group representations of a braided quasi-bialgebra and its gauge
transformations, here of `U(L)⟦h⟧` and `F`; Links, Gould, Zhang, Twisting invariance of link
polynomials derived from ribbon quasi-Hopf algebras, arXiv:math/9904069)
Convention: strands are numbered from 0; `F` is any invertible series. -/
def twistedBraidRep (h : IsAssociator K Φ)
    (F : (PowerSeries (⨂[K] _ : Fin 2, UniversalEnvelopingAlgebra K L))ˣ) (n : ℕ) :
    BraidGroup n →* (PowerSeries (⨂[K] _ : Fin n, UniversalEnvelopingAlgebra K L))ˣ
      ⋊[seriesPermAut K L (Fin n)] Equiv.Perm (Fin n) :=
  (MulAut.conj (SemidirectProduct.inl (iteratedTwist F n))).toMonoidHom.comp
    ((twistedBraidRep.weight B hB b hb n).comp (braidRep h n))

end Published3

end
