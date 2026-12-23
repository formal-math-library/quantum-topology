/-
Tests for the twisted braid representation.
-/
import Canon.Lemmas.Links3.StrandChord.TwistedBraidRep
import Canon.Lemmas.Links3.StrandChord.TwoStrands
import Canon.Lie.LegPair
import Canon.Published3.StrandChord.TwistedBraidRep

/-!
# Tests for `Canon.Published3.StrandChord.TwistedBraidRep`

* `twoStrands`: on two strands the generator goes to the conjugate by `F` of `exp(h t / 2)` times
  the exchange of the factors.
* `conjugate`: every generator goes to the conjugate by the iterated twist of the exchange of two
  neighbouring factors with `exp(h t / 2)`, conjugated by the associator on the block before them.
* `generator`: if the twist trivialises the associator, every generator goes to the twisted
  R-matrix on two neighbouring factors.
-/

noncomputable section

namespace Published3.TwistedBraidRepSanity

open Braid BraidGroup StrandChord SemidirectProduct UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ)
  (F E : (PowerSeries (⨂[K] _ : Fin 2, UniversalEnvelopingAlgebra K L))ˣ)

/-- On two strands a twist `F` conjugates `exp(h t / 2)` times the exchange of the factors, for the
Casimir tensor `t`. -/
theorem twoStrands (hF : PowerSeries.map (counitAt K L 0).toRingHom F.val = 1)
    (hE : E.val = expHalf K L (∑ k, b k ⊗ₜ[K] b k)) :
    twistedBraidRep B hB b hb h F 2 (σ 0) = inl F * (inl E * inr (Equiv.swap 0 1)) * (inl F)⁻¹ := by
  change inl (iteratedTwist F 2) * twistedBraidRep.weight B hB b hb 2 (braidRep h 2 (σ 0)) *
    (inl (iteratedTwist F 2))⁻¹ = _
  rw [iteratedTwist_two hF, braidRep_two_σ, map_mul, twistedBraidRep.weight, map_inl, map_inr]
  congr 4
  exact Units.ext (strandLieWeightSeries_rMatrix.trans hE.symm)

/-- Every generator goes to the conjugate by `F^(n)` of `Φ_i⁻¹ (R_i s_i) Φ_i`, where `Φ_i` is the
weight of the associator on the block of the strands before `i` and on the strands `i` and `i + 1`,
and `R_i` is `exp(h t / 2)` on the factors `i` and `i + 1`. -/
theorem conjugate (hE : E.val = expHalf K L (∑ k, b k ⊗ₜ[K] b k)) (n : ℕ) (i : Fin (n - 1))
    (Ψ : (PowerSeries (⨂[K] _ : Fin n, UniversalEnvelopingAlgebra K L))ˣ)
    (hΨ : Ψ.val = strandLieWeightSeries B hB b hb (Fin n) (blockAssociator h.unit n i).val) :
    twistedBraidRep B hB b hb h F n (σ i) = inl (iteratedTwist F n) *
      ((inl Ψ)⁻¹ * (inl (seriesPullU K L (BraidRep.pair n i.val) E) * inr (adjSwap n i)) * inl Ψ) *
        (inl (iteratedTwist F n))⁻¹ := by
  change inl (iteratedTwist F n) * twistedBraidRep.weight B hB b hb n (braidRep h n (σ i)) *
    (inl (iteratedTwist F n))⁻¹ = _
  have h1 : Units.map (strandLieWeightSeries B hB b hb (Fin n)).toMonoidHom
      (pullU K (BraidRep.cab n i.val) h.unit) = Ψ := Units.ext hΨ.symm
  have h2 : Units.map (strandLieWeightSeries B hB b hb (Fin n)).toMonoidHom
      (pullU K (BraidRep.pair n i.val) (CompletedChordAlgebra.rMatrix K 0 1)) =
        seriesPullU K L (BraidRep.pair n i.val) E := Units.ext <|
    (strandLieWeightSeries_pull _ _).trans (by rw [strandLieWeightSeries_rMatrix, ← hE]; rfl)
  rw [braidRep, braidRepOfPair_σ, BraidRep.gen, map_mul, map_mul, map_mul, map_inv,
    twistedBraidRep.weight, map_inl, map_inl, map_inr, h1, h2]
  rfl

/-- If the twist trivialises the weight of the associator, every generator goes to the exchange of
two neighbouring factors times the twisted R-matrix `F₂₁ exp(h t / 2) F⁻¹` on these factors. -/
theorem generator
    (hΦ : ∀ m, PowerSeries.coeff m (strandLieWeightSeries B hB b hb (Fin 3) Φ) ∈ invariants K L 3)
    (hF : twistedAssociator K L F⁻¹ (strandLieWeightSeries B hB b hb (Fin 3) Φ) = 1)
    (hE : E.val = PowerSeries.map (pull K L ![some 1, some 0]).toRingHom F.val *
      expHalf K L (∑ k, b k ⊗ₜ[K] b k) * (F⁻¹).val) (n : ℕ) (i : Fin (n - 1)) :
    twistedBraidRep B hB b hb h F n (σ i) =
      inr (adjSwap n i) * inl (seriesPullU K L (BraidRep.pair n i.val) E) := by
  have hx := isInvariantFamily_equivFin hB hb
  have hsum := Equiv.sum_comp (Fintype.equivFin κ).symm fun k => b k ⊗ₜ[K] b k
  have ht (z : L) : ⁅z, ∑ k, b k ⊗ₜ[K] b k⁆ = 0 := by
    rw [lie_sum, ← ChordDiagram.sum_bilin_lie_orthonormal B hB b hb (TensorProduct.mk K L L) z]
    rfl
  rw [strandLieWeightSeries_eq_lieWeightSeries _ hx] at hΦ hF
  rw [← hsum] at hE ht
  rw [twistedBraidRep_eq _ hx]
  exact twistedBraidRep_σ hx h hΦ ht hF E hE n i

end Published3.TwistedBraidRepSanity

end
