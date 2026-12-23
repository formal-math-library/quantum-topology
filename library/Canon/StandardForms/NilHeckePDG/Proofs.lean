/-
The derivations `∂_a` of the nilHecke algebras: proof.
-/
import Canon.Lemmas.StandardForms.NilHeckePDG.Derivation
import Canon.StandardForms.NilHeckePDG.Statements

/-!
# The family of p-DG structures on the nilHecke algebras: proof

The derivation with parameter `a` is induced on the faithful polynomial representation by the
commutator with `D + g`, `D` squaring the variables and `g = ∑ a i x_i`; the `p`-th power of this
operator is zero in characteristic `p`.

## Main results

* `StandardForms.NilHeckePDG.pdg_structure_proved`: the theorem of Khovanov and Qi.
-/

open scoped TensorProduct

namespace StandardForms.NilHeckePDG

universe u

/-- **The p-DG structures `∂_a` on the nilHecke algebras** (Khovanov–Qi).

Route: the construction of Khovanov–Qi, pp. 34–35 with `α_1 = 0`: `∂_a` is the commutator with
`∂ + g`, `g = ∑ a i x_i`, on polynomials
(`StandardForms.NilHeckePDG.twisted_commutator_dividedDifference`,
`StandardForms.NilHeckePDG.existsUnique_derivation`). Departures: the identification of `NH_n`
with the endomorphisms over symmetric polynomials is replaced by faithfulness of the polynomial
representation (`NilHecke.exists_strandRep`) and closure under the commutator on generators; the
vanishing of the `p`-th power, asserted there, is got from
`(∂ + g)^p = 0` (`StandardForms.NilHeckePDG.twist_pow_char`) and `ad(e)^p = ad(e^p)`
(`iterate_commutator_char`); the injectivity of the juxtaposition comes from the faithful action on
`k[x] ⊗ k[y]` (`NilHecke.exists_juxtaposition`), and the compatibility is checked on generators
(`StandardForms.NilHeckePDG.comp_juxtaposition_eq`). -/
theorem pdg_structure_proved (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (a : ZMod p) :
    (∀ n : ℕ, ∃! D : NilHecke.StrandAlgebra k n →ₗ[k] NilHecke.StrandAlgebra k n,
      PDG.IsLeibniz D ∧ (∀ i, D (NilHecke.dot k i) = NilHecke.dot k i ^ 2) ∧
        ∀ j : Fin (n - 1), D (NilHecke.crossing k j) =
          algebraMap k _ (ZMod.castHom (dvd_refl p) k a) -
            (ZMod.castHom (dvd_refl p) k a + 1) •
              (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
            (ZMod.castHom (dvd_refl p) k a - 1) •
              (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j)) ∧
    (a = 1 → ∀ (n : ℕ) (j : Fin (n - 1)),
      algebraMap k (NilHecke.StrandAlgebra k n) (ZMod.castHom (dvd_refl p) k a) -
          (ZMod.castHom (dvd_refl p) k a + 1) •
            (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
          (ZMod.castHom (dvd_refl p) k a - 1) •
            (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j) =
        -(NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) -
          NilHecke.crossing k j * NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩) ∧
    (∀ n m : ℕ, ∃! ι : NilHecke.StrandAlgebra k n ⊗[k] NilHecke.StrandAlgebra k m →ₐ[k]
        NilHecke.StrandAlgebra k (n + m),
      (∀ i : Fin n, ι (NilHecke.dot k i ⊗ₜ 1) = NilHecke.dot k (Fin.castAdd m i)) ∧
      (∀ j : Fin (n - 1), ι (NilHecke.crossing k j ⊗ₜ 1) =
        NilHecke.crossing k (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n m) 1) j)) ∧
      (∀ i : Fin m, ι (1 ⊗ₜ NilHecke.dot k i) = NilHecke.dot k (Fin.natAdd n i)) ∧
      ∀ j : Fin (m - 1), ι (1 ⊗ₜ NilHecke.crossing k j) =
        NilHecke.crossing k ⟨n + j,
          Nat.lt_sub_of_add_lt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub j.isLt) n)⟩) ∧
    ∀ D : (n : ℕ) → NilHecke.StrandAlgebra k n →ₗ[k] NilHecke.StrandAlgebra k n,
      (∀ n, PDG.IsLeibniz (D n) ∧ (∀ i, D n (NilHecke.dot k i) = NilHecke.dot k i ^ 2) ∧
        ∀ j : Fin (n - 1), D n (NilHecke.crossing k j) =
          algebraMap k _ (ZMod.castHom (dvd_refl p) k a) -
            (ZMod.castHom (dvd_refl p) k a + 1) •
              (NilHecke.dot k (Fin.castLE (Nat.sub_le n 1) j) * NilHecke.crossing k j) +
            (ZMod.castHom (dvd_refl p) k a - 1) •
              (NilHecke.dot k ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩ * NilHecke.crossing k j)) →
      (∀ n, PDG.IsPDGAlgebra p 2 (NilHecke.strandGrading k n) (D n)) ∧
      ∀ (n m : ℕ) (ι : NilHecke.StrandAlgebra k n ⊗[k] NilHecke.StrandAlgebra k m →ₐ[k]
          NilHecke.StrandAlgebra k (n + m)),
        (∀ i : Fin n, ι (NilHecke.dot k i ⊗ₜ 1) = NilHecke.dot k (Fin.castAdd m i)) →
        (∀ j : Fin (n - 1), ι (NilHecke.crossing k j ⊗ₜ 1) =
          NilHecke.crossing k (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n m) 1) j)) →
        (∀ i : Fin m, ι (1 ⊗ₜ NilHecke.dot k i) = NilHecke.dot k (Fin.natAdd n i)) →
        (∀ j : Fin (m - 1), ι (1 ⊗ₜ NilHecke.crossing k j) =
          NilHecke.crossing k ⟨n + j,
            Nat.lt_sub_of_add_lt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub j.isLt) n)⟩) →
        Function.Injective ι ∧
          D (n + m) ∘ₗ ι.toLinearMap =
            ι.toLinearMap ∘ₗ
              ((D n).rTensor (NilHecke.StrandAlgebra k m) +
                (D m).lTensor (NilHecke.StrandAlgebra k n)) := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, (c : ZMod p) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
  simp only [map_natCast (ZMod.castHom (dvd_refl p) k)]
  have huniq : ∀ (n m : ℕ)
      (ι ι' : NilHecke.StrandAlgebra k n ⊗[k] NilHecke.StrandAlgebra k m →ₐ[k]
        NilHecke.StrandAlgebra k (n + m)),
      (∀ i : Fin n, ι (NilHecke.dot k i ⊗ₜ 1) = ι' (NilHecke.dot k i ⊗ₜ 1)) →
      (∀ j : Fin (n - 1), ι (NilHecke.crossing k j ⊗ₜ 1) = ι' (NilHecke.crossing k j ⊗ₜ 1)) →
      (∀ i : Fin m, ι (1 ⊗ₜ NilHecke.dot k i) = ι' (1 ⊗ₜ NilHecke.dot k i)) →
      (∀ j : Fin (m - 1), ι (1 ⊗ₜ NilHecke.crossing k j) = ι' (1 ⊗ₜ NilHecke.crossing k j)) →
      ι = ι' := by
    intro n m ι ι' h₁ h₂ h₃ h₄
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine AlgHom.ext_of_adjoin_eq_top
        (NilHecke.adjoin_range_dot_union_range_crossing k n) ?_
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      exacts [h₁ i, h₂ j]
    · refine AlgHom.ext_of_adjoin_eq_top
        (NilHecke.adjoin_range_dot_union_range_crossing k m) ?_
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      exacts [h₃ i, h₄ j]
  refine ⟨fun n => ?_, fun ha n j => ?_, fun n m => ?_, fun D hD => ⟨fun n => ?_, ?_⟩⟩
  · obtain ⟨D, hx, hu, hpdg, huniq⟩ := existsUnique_derivation p k n c
    exact ⟨D, ⟨hpdg.leibniz, hx, hu⟩, fun D' h => huniq D' h.1 h.2.1 h.2.2⟩
  · have hc : (c : k) = 1 := by simpa using congrArg (ZMod.castHom (dvd_refl p) k) ha
    rw [hc]
    exact crossing_value_one k n j
  · obtain ⟨ι, -, h₁, h₂, h₃, h₄⟩ := NilHecke.exists_juxtaposition k n m
    exact ⟨ι, ⟨h₁, h₂, h₃, h₄⟩, fun ι' h => huniq n m ι' ι
      (fun i => (h.1 i).trans (h₁ i).symm) (fun j => (h.2.1 j).trans (h₂ j).symm)
      (fun i => (h.2.2.1 i).trans (h₃ i).symm) fun j => (h.2.2.2 j).trans (h₄ j).symm⟩
  · obtain ⟨E, -, -, hpdg, huniq⟩ := existsUnique_derivation p k n c
    rw [huniq (D n) (hD n).1 (hD n).2.1 (hD n).2.2]
    exact hpdg
  intro n m ι h₁ h₂ h₃ h₄
  obtain ⟨ι', hι', h₁', h₂', h₃', h₄'⟩ := NilHecke.exists_juxtaposition k n m
  refine ⟨huniq n m ι ι' (fun i => (h₁ i).trans (h₁' i).symm) (fun j => (h₂ j).trans (h₂' j).symm)
    (fun i => (h₃ i).trans (h₃' i).symm) (fun j => (h₄ j).trans (h₄' j).symm) ▸ hι',
    comp_juxtaposition_eq ι (hD n).1 (hD m).1 (hD _).1 ?_ ?_⟩
  · let L := ι.comp Algebra.TensorProduct.includeLeft
    have e₁ : ∀ i, L (NilHecke.dot k i) = NilHecke.dot k (Fin.castAdd m i) := h₁
    have e₂ : ∀ j, L (NilHecke.crossing k j) = NilHecke.crossing k
        (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n m) 1) j) := h₂
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · change D _ (L _) = L _
      rw [(hD n).2.1, map_pow, e₁, (hD _).2.1]
    · change D _ (L _) = L _
      rw [(hD n).2.2, map_add L, map_sub L, map_smul, map_smul, map_mul L, map_mul L, e₁, e₁, e₂,
        AlgHom.commutes, (hD _).2.2]
      rfl
  · let R := ι.comp Algebra.TensorProduct.includeRight
    have e₃ : ∀ i, R (NilHecke.dot k i) = NilHecke.dot k (Fin.natAdd n i) := h₃
    have e₄ : ∀ j, R (NilHecke.crossing k j) = NilHecke.crossing k
        ⟨n + j, Nat.lt_sub_of_add_lt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub j.isLt) n)⟩ := h₄
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · change D _ (R _) = R _
      rw [(hD m).2.1, map_pow, e₃, (hD _).2.1]
    · change D _ (R _) = R _
      rw [(hD m).2.2, map_add R, map_sub R, map_smul, map_smul, map_mul R, map_mul R, e₃, e₃, e₄,
        AlgHom.commutes, (hD _).2.2]
      rfl

end StandardForms.NilHeckePDG
