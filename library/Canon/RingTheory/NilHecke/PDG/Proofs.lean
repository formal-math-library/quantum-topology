/-
The p-DG structure on the nilHecke algebras: the proof.
-/
import Canon.Lemmas.NilHecke.StrandPDG
import Canon.RingTheory.NilHecke.PDG.Statements

/-!
# The p-DG structure on the nilHecke algebras: proof

The derivation is the commutator with a twisted derivation of the polynomial representation,
which is faithful; its `p`-th power is the commutator with a `p`-th power, which commutes with
the generators.
-/

open scoped TensorProduct

namespace NilHecke

universe u

-- The type is the statement's, so it names the aux proofs inside that statement.
set_option linter.auxLemma false in
/-- **The p-DG structure on the nilHecke algebras** (Khovanov–Qi).

Route: the book's construction on its pp. 34–35, at `a = 1` and `α_1 = 0`: the derivation is the
commutator with `∂ + g`, `g = ∑ i x_i`, on polynomials (`NilHeckeAlgebra.exists_twist`,
`NilHeckeAlgebra.existsUnique_dotSquareDerivation`), through the isomorphism
`NilHecke.strandEquiv` of the two presentations on `n ≥ 1` strands. Departures: instead of the
isomorphism `NH_n = END_Sym(Pol_n)`, faithfulness of the polynomial representation
(`NilHeckeAlgebra.polynomialRep_injective`, `NilHecke.exists_strandRep`) and closure under the
commutator on generators give the derivation; `∂^p = 0` is got from `ad(e)^p = ad(e^p)` in
characteristic `p` (`iterate_commutator_char`, `NilHeckeAlgebra.dotSquareDerivation_pow_char`);
the grading is a direct sum by the degree map to `AddMonoidAlgebra`
(`NilHecke.isInternal_strandGrading`); the injectivity of the juxtaposition comes from the
faithful action on `k[x] ⊗ k[y]` (`NilHecke.exists_juxtaposition`).  That `∂` is local (p. 36), so
that the juxtaposition commutes with it, is checked on generators
(`Algebra.map_derivation_eq_of_adjoin_eq_top`). -/
theorem exists_unique_pdg_derivation_nilHecke_proved (p : ℕ) [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] :
    (∀ n : ℕ,
      (∃ ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k),
        Function.Injective ρ ∧
          (∀ i, ρ (dot k i) = LinearMap.mulLeft k (MvPolynomial.X i)) ∧
          ∀ j f, (MvPolynomial.X (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 n j a⟩ : Fin n) -
              MvPolynomial.X (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 n j a⟩ : Fin n)) *
              ρ (crossing k j) f =
            f - MvPolynomial.rename (Equiv.swap (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 n j a⟩ : Fin n)
              (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 n j a⟩ : Fin n)) f) ∧
      ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
        (∀ i, D (dot k i) = dot k i ^ 2) ∧
        (∀ j, D (crossing k j) =
            -(dot k (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 n j a⟩ : Fin n) * crossing k j) -
              crossing k j * dot k (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 n j a⟩ : Fin n)) ∧
        PDG.IsPDGAlgebra p 2 (strandGrading k n) D ∧
        ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
          PDG.IsLeibniz D' → (∀ i, D' (dot k i) = dot k i ^ 2) →
          (∀ j, D' (crossing k j) =
            -(dot k (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 n j a⟩ : Fin n) * crossing k j) -
              crossing k j * dot k (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 n j a⟩ : Fin n)) →
          D' = D) ∧
    ∀ n m : ℕ, ∃ ι : StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k]
        StrandAlgebra k (n + m),
      Function.Injective ι ∧
      (∀ i : Fin n, ι (dot k i ⊗ₜ 1) = dot k (Fin.castAdd m i)) ∧
      (∀ j : Fin (n - 1), ι (crossing k j ⊗ₜ 1) = crossing k ⟨j,
        Decidable.byContradiction fun a =>
          exists_unique_pdg_derivation_nilHecke._proof_3 n m j a⟩) ∧
      (∀ i : Fin m, ι (1 ⊗ₜ dot k i) = dot k (Fin.natAdd n i)) ∧
      (∀ j : Fin (m - 1), ι (1 ⊗ₜ crossing k j) = crossing k ⟨n + j,
        Decidable.byContradiction fun a =>
          exists_unique_pdg_derivation_nilHecke._proof_4 n m j a⟩) ∧
      ∀ (Dn : StrandAlgebra k n →ₗ[k] StrandAlgebra k n)
        (Dm : StrandAlgebra k m →ₗ[k] StrandAlgebra k m)
        (Dnm : StrandAlgebra k (n + m) →ₗ[k] StrandAlgebra k (n + m)),
        PDG.IsLeibniz Dn → (∀ i, Dn (dot k i) = dot k i ^ 2) →
        (∀ j, Dn (crossing k j) =
            -(dot k (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 n j a⟩ : Fin n) * crossing k j) -
              crossing k j * dot k (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 n j a⟩ : Fin n)) →
        PDG.IsLeibniz Dm → (∀ i, Dm (dot k i) = dot k i ^ 2) →
        (∀ j, Dm (crossing k j) =
            -(dot k (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_1 m j a⟩ : Fin m) * crossing k j) -
              crossing k j * dot k (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_2 m j a⟩ : Fin m)) →
        PDG.IsLeibniz Dnm → (∀ i, Dnm (dot k i) = dot k i ^ 2) →
        (∀ j, Dnm (crossing k j) =
            -(dot k (⟨j.1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_5 n m j a⟩ : Fin (n + m)) *
                  crossing k j) -
              crossing k j * dot k (⟨j.1 + 1,
              Decidable.byContradiction fun a =>
                exists_unique_pdg_derivation_nilHecke._proof_6 n m j a⟩ : Fin (n + m))) →
        Dnm ∘ₗ ι.toLinearMap =
          ι.toLinearMap ∘ₗ (Dn.rTensor (StrandAlgebra k m) + Dm.lTensor (StrandAlgebra k n)) := by
  refine ⟨fun n => ⟨?_, existsUnique_strandDerivation p k n⟩, fun n m => ?_⟩
  · obtain ⟨ρ, h₁, h₂, h₃⟩ := exists_strandRep k n
    exact ⟨ρ, h₁, h₂, h₃⟩
  obtain ⟨ι, hι, h₁, h₂, h₃, h₄⟩ := exists_juxtaposition k n m
  refine ⟨ι, hι, h₁, h₂, h₃, h₄, fun Dn Dm D hn hnx hnu hm hmx hmu hD hx hu => ?_⟩
  let L := ι.comp Algebra.TensorProduct.includeLeft
  let R := ι.comp Algebra.TensorProduct.includeRight
  have hl : ∀ a, D (L a) = L (Dn a) :=
    Algebra.map_derivation_eq_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) hn hD
      L <| by
    have h₁' : ∀ i, L (dot k i) = dot k (Fin.castAdd m i) := h₁
    have h₂' : ∀ j, L (crossing k j) = crossing k ⟨j, by omega⟩ := h₂
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [hnx, map_pow, h₁', hx]
    · rw [hnu, map_sub, map_neg, map_mul, map_mul, h₁', h₁', h₂', hu]
      rfl
  have hr : ∀ b, D (R b) = R (Dm b) :=
    Algebra.map_derivation_eq_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k m) hm hD
      R <| by
    have h₃' : ∀ i, R (dot k i) = dot k (Fin.natAdd n i) := h₃
    have h₄' : ∀ j, R (crossing k j) = crossing k ⟨n + j, by omega⟩ := h₄
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [hmx, map_pow, h₃', hx]
    · rw [hmu, map_sub, map_neg, map_mul, map_mul, h₃', h₃', h₄', hu]
      rfl
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  rw [show a ⊗ₜ[k] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp, map_mul, hD]
  change D (L a) * R b + L a * D (R b) = _
  rw [hl, hr]
  simp [L, R, ← map_mul]

end NilHecke
