import Canon.RingTheory.MvPolynomial.Symmetric.Partition

open MvPolynomial Nat.Partition

namespace SymmetricPartitionSanity

/-- The partition `2, 1` of `3`. -/
def p21 : Nat.Partition 3 := ⟨{2, 1}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `1, 1` of `2`. -/
def p11 : Nat.Partition 2 := ⟨{1, 1}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `1, 1, 2` of `4`. -/
def p112 : Nat.Partition 4 := ⟨{1, 1, 2}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `2, 2` of `4`. -/
def p22 : Nat.Partition 4 := ⟨{2, 2}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `3, 3` of `6`. -/
def p33 : Nat.Partition 6 := ⟨{3, 3}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `4, 2` of `6`. -/
def p42 : Nat.Partition 6 := ⟨{4, 2}, by intro i hi; simp at hi; omega, rfl⟩

/-- `a₁(t₁, …, t_n) = t₁ + ⋯ + t_n` and `a_n(t₁, …, t_n) = t₁ ⋯ t_n`. -/
theorem esymm_one_and_esymm_card (n : ℕ) :
    esymm (Fin n) ℤ 1 = ∑ i, X i ∧ esymm (Fin n) ℤ n = ∏ i, X i := by
  refine ⟨esymm_one _ _, ?_⟩
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp [esymm, h]

/-- `a₂(t₁, t₂) = t₁ t₂`. -/
theorem esymm_fin_two_two : esymm (Fin 2) ℤ 2 = X 0 * X 1 := by
  rw [(esymm_one_and_esymm_card 2).2, Fin.prod_univ_two]

/-- `Σ t₁² = t₁² + t₂²` in two variables. -/
theorem msymm_fin_two_indiscrete : msymm (Fin 2) ℤ (indiscrete 2) = X 0 ^ 2 + X 1 ^ 2 := by
  rw [msymm, ← Finset.sum_subtype
    (Finset.univ.filter fun a : Sym (Fin 2) 2 => ofSym a = indiscrete 2)
    (by simp) (fun a : Sym (Fin 2) 2 => (a.1.map X).prod)]
  have : (Finset.univ.filter fun a : Sym (Fin 2) 2 => ofSym a = indiscrete 2) =
      {Sym.replicate 2 0, Sym.replicate 2 1} := by decide
  rw [this, Finset.sum_pair (by decide)]
  simp [Sym.coe_replicate, sq]

/-- `Σ t₁ t₂ = t₁ t₂` in two variables. -/
theorem msymm_fin_two_p11 : msymm (Fin 2) ℤ p11 = X 0 * X 1 := by
  rw [msymm, ← Finset.sum_subtype (Finset.univ.filter fun a : Sym (Fin 2) 2 => ofSym a = p11)
    (by simp) (fun a : Sym (Fin 2) 2 => (a.1.map X).prod)]
  have : (Finset.univ.filter fun a : Sym (Fin 2) 2 => ofSym a = p11) =
      {(0 : Fin 2) ::ₛ (1 : Fin 2) ::ₛ Sym.nil} := by decide
  rw [this, Finset.sum_singleton]
  simp [Sym.coe_cons, Sym.coe_nil]

/-- The source's example: `a₂ = Σ t₁ t₂`, the orbit sum of a squarefree monomial. -/
theorem msymm_p11_eq_esymm_two : msymm (Fin 2) ℤ p11 = esymm (Fin 2) ℤ 2 := by
  rw [msymm_fin_two_p11, esymm_fin_two_two]

/-- The sum of `2, 1` and `1, 1` is `2, 1, 1, 1`. -/
theorem add_p21_p11 : (p21.add p11).parts = {2, 1, 1, 1} := by decide

/-- The vacuous partition of `0` is a left identity for the sum. -/
theorem add_indiscrete_zero {k : ℕ} (I : k.Partition) :
    ((indiscrete 0).add I).parts = I.parts := by
  simp [add, indiscrete]

/-- The sum is commutative on parts. -/
theorem add_parts_comm {k l : ℕ} (I : k.Partition) (J : l.Partition) :
    (I.add J).parts = (J.add I).parts := by
  simp only [add, add_comm]

/-- `1, 1, 2` refines `2, 2`, via the juxtaposition `(1, 1)(2)`. -/
theorem p112_refines_p22 : p112.Refines p22 := ⟨{{1, 1}, {2}}, by decide, by decide⟩

/-- Every partition refines itself. -/
theorem refines_refl {n : ℕ} (I : n.Partition) : I.Refines I :=
  ⟨I.parts.map ({·}), by simp [Multiset.map_map], by
    rw [← Multiset.bind, Multiset.bind_singleton, Multiset.map_id']⟩

/-- A refinement of a partition with `r` parts has at least `r` parts. -/
theorem card_parts_le_of_refines {n : ℕ} {I J : n.Partition} (h : J.Refines I) :
    Multiset.card I.parts ≤ Multiset.card J.parts := by
  obtain ⟨B, hB, hJ⟩ := h
  rw [← hB, ← hJ, Multiset.card_map, Multiset.card_join]
  calc Multiset.card B = (B.map fun _ => 1).sum := by simp
    _ ≤ (B.map Multiset.card).sum := Multiset.sum_map_le_sum_map _ _ fun b hb => by
        have hpos : 0 < b.sum := I.parts_pos (hB ▸ Multiset.mem_map_of_mem _ hb)
        exact Multiset.card_pos.mpr (by rintro rfl; simp at hpos)

/-- Non-instance: `3, 3` does not refine `4, 2` (no block of threes sums to `2`), although it has
as many parts. -/
theorem not_p33_refines_p42 : ¬ p33.Refines p42 := by
  rintro ⟨B, hB, hJ⟩
  have h2 : (2 : ℕ) ∈ B.map Multiset.sum := by rw [hB]; decide
  obtain ⟨b, hb, hb2⟩ := Multiset.mem_map.mp h2
  have h3 : ∀ x ∈ b, x = 3 := by
    intro x hx
    have : x ∈ B.join := Multiset.mem_join.mpr ⟨b, hb, hx⟩
    rw [hJ] at this
    simpa [p33] using this
  rw [Multiset.eq_replicate_card.mpr h3, Multiset.sum_replicate, smul_eq_mul] at hb2
  omega

/-- `s_1 = a₁`. -/
theorem msymmEsymmPoly_indiscrete_one : msymmEsymmPoly ℤ (indiscrete 1) = X 0 := by
  rw [msymmEsymmPoly, AlgEquiv.symm_apply_eq]
  ext1
  simp [esymmAlgHom_apply]

/-- Newton: `s_2 = a₁² - 2 a₂`. -/
theorem msymmEsymmPoly_indiscrete_two : msymmEsymmPoly ℤ (indiscrete 2) = X 0 ^ 2 - 2 * X 1 := by
  rw [msymmEsymmPoly, AlgEquiv.symm_apply_eq]
  ext1
  simp only [esymmAlgEquiv_apply, esymmAlgHom_apply, msymm_fin_two_indiscrete]
  simp [esymm_fin_two_two, Fin.sum_univ_two]
  ring

/-- `s_{1,1} = a₂`. -/
theorem msymmEsymmPoly_p11 : msymmEsymmPoly ℤ p11 = X 1 := by
  rw [msymmEsymmPoly, AlgEquiv.symm_apply_eq]
  ext1
  simp only [esymmAlgEquiv_apply, esymmAlgHom_apply, msymm_fin_two_p11]
  simp [esymm_fin_two_two]

end SymmetricPartitionSanity
