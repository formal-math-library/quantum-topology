import Canon.Other.Proofs.Lemmas.Analysis.CharacterKernel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.BlockAlternant
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.CharacterFamily

/-!
# Characters of the unitary groups of the blocks

The product over blocks of the character families: Pieri's rule in the form of second differences
with the factor that vanishes only at one, polynomial growth, and the values on the torus.

## Main definitions

* `Canon.blockCharacter`, `Canon.blockDimension`, `Canon.blockDefect`, `Canon.blockPairs`

## Main results

* `Canon.blockDefect_mul_blockCharacter`
* `Canon.norm_blockCharacter_le`
* `Canon.eq_one_of_blockDefect_eq_zero`
-/

noncomputable section

open Matrix

namespace Canon

variable {n : ℕ} (b : Fin n → Fin n)

/-- The product over blocks of the characters of the exponents in the block. -/
def blockCharacter (χ : ∀ j, (Fin (blockSize b j) → ℤ) →
    unitaryGroup (Fin (blockSize b j)) ℂ → ℂ) (l : Fin n → ℤ)
    (g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) : ℂ :=
  ∏ j, χ j (l ∘ blockEnum b j) (g j)

/-- The product over blocks of the Weyl dimensions. -/
def blockDimension (l : Fin n → ℤ) : ℂ :=
  ∏ j, weylDimension (l ∘ blockEnum b j)

/-- The sum over blocks of `|a - tr g| ^ 2`, `a` the size of the block. -/
def blockDefect (g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) : ℂ :=
  ∑ j, ((blockSize b j : ℂ) - (g j : Matrix (Fin (blockSize b j)) (Fin (blockSize b j)) ℂ).trace) *
    ((blockSize b j : ℂ) - star (g j : Matrix (Fin (blockSize b j)) (Fin (blockSize b j)) ℂ).trace)

/-- The pairs of coordinates in one block. -/
def blockPairs : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => b p.1 = b p.2

theorem sum_blockPairs {M : Type*} [AddCommMonoid M] (F : Fin n × Fin n → M) :
    ∑ p ∈ blockPairs b, F p = ∑ j, ∑ i, ∑ k, F (blockEnum b j i, blockEnum b j k) := by
  rw [blockPairs, ← Finset.sum_fiberwise_of_maps_to (g := fun p => b p.1) (t := Finset.univ)
    fun p _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_nbij
    (fun p : Fin (blockSize b j) × Fin (blockSize b j) => (blockEnum b j p.1, blockEnum b j p.2))
        (fun p _ => ?_)
    (fun p _ q _ h => ?_) (fun p hp => ?_) fun p _ => rfl).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(apply_blockEnum b j _).trans (apply_blockEnum b j _).symm, apply_blockEnum b j _⟩
  · rw [Prod.ext_iff] at h
    exact Prod.ext ((blockEnum b j).injective h.1) ((blockEnum b j).injective h.2)
  · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp
    obtain ⟨i, hi⟩ := exists_blockEnum_eq b hp.2
    obtain ⟨k, hk⟩ := exists_blockEnum_eq b (hp.1.symm.trans hp.2)
    exact ⟨(i, k), Finset.mem_univ _, Prod.ext hi hk⟩

theorem single_comp_blockEnum_self (j : Fin n) (i : Fin (blockSize b j)) :
    (Pi.single (blockEnum b j i) 1 : Fin n → ℤ) ∘ blockEnum b j = Pi.single i 1 := by
  funext k
  simp [Function.comp_apply, Pi.single_apply]

theorem single_comp_blockEnum_of_ne {j j' : Fin n} (h : j' ≠ j) (i : Fin (blockSize b j)) :
    (Pi.single (blockEnum b j i) 1 : Fin n → ℤ) ∘ blockEnum b j' = 0 := by
  funext k
  refine Pi.single_eq_of_ne (fun e => h ?_) _
  rw [← apply_blockEnum b j' k, e, apply_blockEnum b j]

variable {χ : ∀ j, (Fin (blockSize b j) → ℤ) → unitaryGroup (Fin (blockSize b j)) ℂ → ℂ}

/-- Multiplication by the defect is the second difference in the exponents. -/
theorem blockDefect_mul_blockCharacter (hχ : ∀ j, UnitaryGroup.IsCharacterFamily (χ j))
    (l : Fin n → ℤ) (g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) :
    blockDefect b g * blockCharacter b χ l g = ∑ p ∈ blockPairs b,
      (blockCharacter b χ l g - blockCharacter b χ (l + Pi.single p.1 1) g -
        blockCharacter b χ (l - Pi.single p.2 1) g +
        blockCharacter b χ (l + Pi.single p.1 1 - Pi.single p.2 1) g) := by
  rw [sum_blockPairs, blockDefect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∀ v : Fin n → ℤ, (∀ j' ≠ j, v ∘ blockEnum b j' = l ∘ blockEnum b j') →
      blockCharacter b χ v g = χ j (v ∘ blockEnum b j) (g j) *
        ∏ j' ∈ Finset.univ.erase j, χ j' (l ∘ blockEnum b j') (g j') := fun v hv => by
    rw [blockCharacter, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact congrArg _
        (Finset.prod_congr rfl fun j' hj' => by rw [hv j' (Finset.ne_of_mem_erase hj')])
  have e0 := hsplit l fun _ _ => rfl
  have hadd : ∀ u v : Fin n → ℤ, ∀ j', (u + v) ∘ blockEnum b j' =
      u ∘ blockEnum b j' + v ∘ blockEnum b j' := fun u v j' => rfl
  have hsub : ∀ u v : Fin n → ℤ, ∀ j', (u - v) ∘ blockEnum b j' =
      u ∘ blockEnum b j' - v ∘ blockEnum b j' := fun u v j' => rfl
  rw [e0, ← mul_assoc, (hχ j).mul_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsplit (l + Pi.single (blockEnum b j i) 1) fun j' h => by
      rw [hadd, single_comp_blockEnum_of_ne b h, add_zero],
    hsplit (l - Pi.single (blockEnum b j k) 1) fun j' h => by
      rw [hsub, single_comp_blockEnum_of_ne b h, sub_zero],
    hsplit (l + Pi.single (blockEnum b j i) 1 - Pi.single (blockEnum b j k) 1) fun j' h => by
      rw [hsub, hadd, single_comp_blockEnum_of_ne b h, single_comp_blockEnum_of_ne b h, add_zero,
        sub_zero]]
  simp only [hadd, hsub, single_comp_blockEnum_self]
  ring

/-- The characters grow polynomially in the exponents. -/
theorem norm_blockCharacter_le (hχ : ∀ j, UnitaryGroup.IsCharacterFamily (χ j)) :
    ∃ (C₀ : ℝ) (D : ℕ), ∀ (l : Fin n → ℤ) g,
      ‖blockCharacter b χ l g‖ ≤ C₀ * (1 + ‖fun i => (l i : ℝ)‖) ^ D := by
  refine ⟨2 ^ ∑ j, (orderedPairs (blockSize b j)).card, ∑ j, (orderedPairs (blockSize b j)).card,
    fun l g => ?_⟩
  rw [← mul_pow, ← Finset.prod_pow_eq_pow_sum, blockCharacter, norm_prod]
  refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ((hχ j).norm_le _ _).trans ?_
  rw [weylDimension, norm_prod, ← orderedPairs, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_
  have hlt : (p.1 : ℕ) < p.2 := (Finset.mem_filter.1 hp).2
  have h1 : (1 : ℝ) ≤ |((staircaseWeight (blockSize b j) p.1 -
      staircaseWeight (blockSize b j) p.2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simp only [staircaseWeight]; omega)
  have hn : ∀ i, |(l i : ℝ)| ≤ ‖fun i => (l i : ℝ)‖ := fun i => norm_le_pi_norm
      (fun i => (l i : ℝ)) i
  rw [norm_div, Complex.norm_intCast, Complex.norm_intCast]
  refine (div_le_self (abs_nonneg _) h1).trans ?_
  push_cast [Function.comp_apply]
  refine (abs_sub _ _).trans ?_
  linarith [hn (blockEnum b j p.1), hn (blockEnum b j p.2)]

theorem blockDefect_eq_normSq (g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) :
    blockDefect b g =
      ((∑ j, Complex.normSq ((blockSize b j : ℂ) - (g j : Matrix (Fin (blockSize b j))
          (Fin (blockSize b j)) ℂ).trace) : ℝ) : ℂ) := by
  rw [blockDefect, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, map_sub, Complex.conj_natCast, Complex.star_def]

/-- The defect vanishes only at one. -/
theorem eq_one_of_blockDefect_eq_zero {g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ}
    (h : blockDefect b g = 0) : g = 1 := by
  rw [blockDefect_eq_normSq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _] at h
  funext j
  refine Subtype.ext (eq_one_of_unitary_of_trace_eq_card (g j).2 ?_)
  rw [Fintype.card_fin]
  exact (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (h j (Finset.mem_univ j)))).symm

/-- On the torus the product of the characters and of the alternants of the staircases is the
alternant of the blocks. -/
theorem blockCharacter_torus (hχ : ∀ j, UnitaryGroup.IsCharacterFamily (χ j))
    (l : Fin n → ℤ) (x : Fin n → Circle) :
    blockCharacter b χ l (fun j => UnitaryGroup.torus (x ∘ blockEnum b j)) *
        ∏ j, alternant (staircaseWeight (blockSize b j)) (x ∘ blockEnum b j) =
      blockAlternant b l x := by
  rw [blockAlternant_eq_prod, blockCharacter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (hχ j).torus_mul _ _

end Canon

end
