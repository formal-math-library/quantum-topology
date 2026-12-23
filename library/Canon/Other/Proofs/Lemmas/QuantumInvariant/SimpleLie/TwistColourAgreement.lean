import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistComparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistDimension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistWeights

/-!
# The twist functional agrees with a strong Kirby colour at a root of unity

For an element `f` of the group ring of the weights with exponents in the root lattice, whose
values at the weights of a colour are not changed by the Weyl group at the root, the Gauss
functional `G_ε (Δ f)` is `δ_ε t` for a scalar `t` whose value at the root is, up to the order of
the Weyl group and the value of the curled unknot, the combination of the values of `f` given by
the colour. Only the agreement on the characters is used, and `δ_ε` may vanish at the root.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_twistFunctional_eq_colourSum`
-/

noncomputable section

open AddMonoidAlgebra Finset

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {R : Type*} [CommRing R] {k : Type*} [Field k]
  (φ : R →+* k) (v : Rˣ)

/-- The value at a weight, followed by a map to a field, as a semilinear map on the group ring of
the weights. -/
def weightValueAtRoot (x : I → ℤ) : AddMonoidAlgebra R (I → ℤ) →ₛₗ[φ] k where
  toFun f := φ (D.weightValue (v ^ 2) x (D.rootRestrict f))
  map_add' f g := by simp only [map_add]
  map_smul' c f := by simp only [map_smul, smul_eq_mul, map_mul]

lemma weightValueAtRoot_apply (x : I → ℤ) (f : AddMonoidAlgebra R (I → ℤ)) :
    D.weightValueAtRoot φ v x f = φ (D.weightValue (v ^ 2) x (D.rootRestrict f)) :=
  rfl

namespace IsFiniteType

/-- The twist functional of an element invariant at the root is `δ_ε t` with `u t` the sum of the
values given by the colour times the order of the Weyl group. -/
theorem exists_twistFunctional_eq_colourSum [CharZero k] (h : D.IsFiniteType)
    [Fintype D.weightLattice.weylGroup] [IsDomain R] [CharZero R] {ι : Type*} (s : Finset ι)
    (coef : ι → k) (x : ι → (I → ℤ)) (u : k) (ε : ℤˣ)
    (hslide : ∀ l : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom l) →
      u * ((((Units.map (φ : R →* k) v ^ 2) ^ (-(ε : ℤ) * D.twistExponentOfRoot l) : kˣ) : k) *
          D.weightValue (Units.map (φ : R →* k) v ^ 2) D.weylVector (D.rootCharacter k l)) =
        ∑ i ∈ s, coef i *
          D.weightValue (Units.map (φ : R →* k) v ^ 2) (x i) (D.rootCharacter k l))
    {f : AddMonoidAlgebra R (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) {g : ι → k}
    (hg : ∀ w ∈ D.weightLattice.weylGroup, ∀ i ∈ s,
      D.weightValueAtRoot φ v (x i) (scalarTransport R w f) = g i) :
    ∃ t : R, D.twistFunctional (v ^ 2) ε f = D.twistDenominator (v ^ 2) ε * t ∧
      u * φ t = (Fintype.card D.weightLattice.weylGroup : k) * ∑ i ∈ s, coef i * g i := by
  classical
  obtain ⟨t, ht, ht'⟩ := h.exists_quotient_of_symmetrisation (ev := φ) (s := s) (coef := coef)
    (u := u) (χ := fun i ↦ D.weightValueAtRoot φ v (x i)) (G := D.twistFunctional (v ^ 2) ε)
    (N := (Nat.card D.weightLattice.weylGroup : R) * D.twistDenominator (v ^ 2) ε)
    (fun κ hκ ⟨l, hl⟩ ↦ by
      subst hl
      refine ⟨_, h.twistFunctional_weylCharacter hκ v ε, ?_⟩
      simp only [weightValueAtRoot_apply, h.rootRestrict_weylCharacter hκ, map_mul,
        h.map_weightValue_rootCharacter φ _ _ hκ, map_pow, ← hslide l hκ]
      simp only [← map_pow, ← map_zpow]
      rfl) hf
  have hsum : D.twistFunctional (v ^ 2) ε
      (∑ w : D.weightLattice.weylGroup, scalarTransport R w.1 f) =
      (Fintype.card D.weightLattice.weylGroup : R) * D.twistFunctional (v ^ 2) ε f := by
    rw [map_sum, Finset.sum_congr rfl fun w _ ↦ h.twistFunctional_scalarTransport w.2 _ _ hf,
      sum_const, card_univ, nsmul_eq_mul]
  rw [hsum, Nat.card_eq_fintype_card, mul_assoc] at ht
  refine ⟨t, mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ht, ?_⟩
  rw [ht', Finset.mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [map_sum, Finset.sum_congr rfl fun w _ ↦ hg w.1 w.2 i hi, sum_const, card_univ, nsmul_eq_mul]
  ring

end IsFiniteType

end Canon.CartanDatum

end
