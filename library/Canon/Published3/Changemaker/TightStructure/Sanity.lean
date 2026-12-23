/-
Tests for the standard bases with a tight vector.
-/
import Canon.Lemmas.Links3.Changemaker.ChainVectors
import Canon.Published3.Changemaker.TightStructure
import Canon.Published3.Changemaker.VertexBasis

/-!
# Tests for the standard bases with a tight vector

* The changemakers with four entries that have one of the forms.
* Examples with six entries of all the forms with a gappy vector, and vertex bases of their
  lattices: these lattices are linear, as the classification says.
-/

namespace Published3.Changemaker.TightStructureTest

open Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- Only the sets for the indices up to `n` other than `t` matter. -/
theorem hasChangeSets_congr {t : ℕ} {A A' : ℕ → Finset ℕ}
    (h : ∀ j ≤ n, j ≠ 0 → j ≠ t → A j = A' j) : HasChangeSets σ t A ↔ HasChangeSets σ t A' := by
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  split_ifs with ht
  · exact Iff.rfl
  · rw [h j (Nat.le_of_lt_succ j.isLt) (fun h0 => hj (Fin.ext h0)) ht]

/-- For four entries there is no room for the vector `v_m`. -/
theorem isTightForm_iff (σ : Fin 4 → ℤ) : IsTightForm σ ↔
    IsTightLastForm σ ∨ IsTightExpandedForm σ ∨
      HasChangeSets σ 1 (fun j => if j = 2 then {0, 1} else {0, 2}) ∨
        HasChangeSets σ 1 (fun j => if j = 2 then {1} else {0, 2}) := by
  refine or_congr_right (or_congr_right (or_congr ⟨?_, fun h => ?_⟩ ⟨?_, fun h => .inl ?_⟩))
  · rintro ⟨-, m, ⟨hm, h⟩ | ⟨hm, h⟩⟩ <;>
    exact (hasChangeSets_congr fun j hj h0 h1 => by interval_cases j <;> simp_all).1 h
  · exact ⟨le_rfl, 4, .inl ⟨le_rfl, (hasChangeSets_congr fun j hj h0 h1 => by
      interval_cases j <;> simp_all).1 h⟩⟩
  · rintro (⟨s, h2, h3, m, ⟨-, hm, h⟩ | ⟨hm, k, -, h⟩⟩ | ⟨t, h2, h3, -⟩)
    · exact (hasChangeSets_congr fun j hj h0 h1 => by interval_cases j <;> simp_all).1 h
    · obtain rfl : s = 2 := by omega
      exact (hasChangeSets_congr fun j hj h0 h1 => by interval_cases j <;> simp_all).1 h
    · omega
  · exact ⟨2, le_rfl, le_rfl, 5, .inl ⟨rfl, le_rfl, (hasChangeSets_congr fun j hj h0 h1 => by
      interval_cases j <;> simp_all).1 h⟩⟩

/-- The eleven changemakers with four entries whose standard basis has one of the forms. -/
theorem four_entries : ∀ (a : Fin 3) (b : Fin 5) (c : Fin 9), 1 ≤ a.val → a.val ≤ b → b.val ≤ c →
    (IsTightForm ![1, a.val, b.val, c.val] ↔
      (a.val, b.val, c.val) ∈ [(1, 1, 4), (1, 2, 5), (1, 3, 3), (1, 3, 4), (2, 2, 2), (2, 2, 3),
        (2, 2, 4), (2, 2, 5), (2, 3, 3), (2, 3, 4), (2, 3, 5)]) := by
  simp only [isTightForm_iff]
  decide +kernel

/-- Examples of the forms with the tight vector `v₁` and a gappy vector. -/
theorem breakable_one : IsTightBreakableForm₁ ![1, 2, 3, 4, 4, 11] ∧
    IsTightBreakableForm₁ ![1, 2, 3, 4, 5, 12] ∧ IsTightBreakableForm₂ ![1, 2, 2, 3, 4, 9] ∧
    IsTightBreakableForm₂ ![1, 2, 2, 4, 5, 9] ∧ IsTightBreakableForm₂ ![1, 2, 2, 4, 5, 11] :=
  ⟨⟨by decide, 5, .inl ⟨by decide, by decide +kernel⟩⟩,
    ⟨by decide, 5, .inr ⟨by decide, by decide +kernel⟩⟩,
    ⟨2, by decide, by decide, 5, .inl ⟨by decide, by decide, by decide +kernel⟩⟩,
    ⟨3, by decide, by decide, 5, .inr ⟨by decide, 3, by decide, by decide +kernel⟩⟩,
    ⟨3, by decide, by decide, 5, .inr ⟨by decide, 2, by decide, by decide +kernel⟩⟩⟩

/-- Examples of the forms with a tight vector `v₂` or `v₃` and a gappy vector.  The second, the
third and the last are truncated: they have no vector `v_m`. -/
theorem breakable_two : IsTightBreakableForm₃ ![1, 1, 3, 3, 5, 6, 14] ∧
    IsTightBreakableForm₃ ![1, 1, 3, 3, 5, 6] ∧ IsTightBreakableForm₃ ![1, 1, 3, 4, 6, 7] ∧
    IsTightBreakableForm₃ ![1, 1, 3, 3, 5, 8] ∧ IsTightBreakableForm₃ ![1, 1, 3, 4, 6, 10] ∧
    IsTightBreakableForm₃ ![1, 1, 1, 4, 4, 7] :=
  ⟨⟨2, by decide, by decide, 2, by decide, 6, .inl ⟨by decide, by decide +kernel⟩⟩,
    ⟨2, by decide, by decide, 2, by decide, 6, .inl ⟨by decide, by decide +kernel⟩⟩,
    ⟨2, by decide, by decide, 1, by decide, 6, .inl ⟨by decide, by decide +kernel⟩⟩,
    ⟨2, by decide, by decide, 2, by decide, 5, .inr ⟨by decide, by decide +kernel⟩⟩,
    ⟨2, by decide, by decide, 1, by decide, 5, .inr ⟨by decide, by decide +kernel⟩⟩,
    ⟨3, by decide, by decide, 3, by decide, 6, .inr ⟨by decide, by decide +kernel⟩⟩⟩

/-- A tight vector after a vector of norm `3` is the last one, and the vectors before it are built
by expansions. -/
theorem tight_last : IsTightLastForm ![1, 1, 2, 5] ∧ ¬ IsTightExpandedForm ![1, 1, 2, 5, 5] ∧
    ¬ IsTightLastForm ![1, 1, 1, 2, 6] := by
  decide +kernel

/-- Examples of the three families built by expansions after a tight vector. -/
theorem tight_expanded : IsTightExpandedForm ![1, 2, 2, 5, 5] ∧ IsTightExpandedForm ![1, 2, 2, 4] ∧
    IsTightExpandedForm ![1, 1, 3, 4] ∧ ¬ IsTightExpandedForm ![1, 1, 3, 5] := by
  decide +kernel

/-! ### Vertex bases -/

/-- The linear combination of the vectors in a list with coefficients from a list. -/
def combination (c : List ℤ) (x : List (Fin (n + 1) → ℤ)) : Fin (n + 1) → ℤ :=
  (List.zipWith (fun a v => a • v) c x).sum

theorem combination_mem (c : List ℤ) (x : List (Fin (n + 1) → ℤ)) :
    combination c x ∈ Submodule.span ℤ {v | v ∈ x} := by
  refine list_sum_mem fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  rw [List.getElem_zipWith]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (List.getElem_mem _))

/-- What has to be computed for a vertex basis `x` of the lattice orthogonal to `σ`: the scalar
products, and coefficients `C` of the vectors `eⱼ - σⱼ e₀`. -/
def IsCertificate (σ : Fin (n + 1) → ℤ) (x : List (Fin (n + 1) → ℤ)) (C : List (List ℤ)) : Prop :=
  σ 0 = 1 ∧ (∀ v ∈ x, v ⬝ᵥ σ = 0) ∧ (∀ v ∈ x, 2 ≤ v ⬝ᵥ v) ∧
    (∀ i j : Fin x.length, i ≠ j →
      x[i] ⬝ᵥ x[j] = if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0) ∧
    ∀ j : Fin n, Pi.single j.succ 1 - σ j.succ • Pi.single 0 1 = combination (C.getD j []) x
deriving Decidable

theorem IsCertificate.isVertexBasis {x : List (Fin (n + 1) → ℤ)} {C : List (List ℤ)}
    (h : IsCertificate σ x C) :
    IsVertexBasis (LinearMap.ker ((dotProductBilin ℤ ℤ).flip σ)) x := by
  obtain ⟨h0, hx, h2, hg, hC⟩ := h
  refine ⟨le_antisymm (Submodule.span_le.2 hx) fun v hv => ?_, h2, ?_⟩
  · have h1 : v = ∑ j, v j • (Pi.single j 1 - σ j • Pi.single 0 1) := by
      have h3 : ∑ j, v j * σ j = 0 := hv
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, h3, zero_smul,
        sub_zero]
      ext i
      simp [Pi.single_apply]
    rw [h1]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [h0, one_smul, sub_self]
      exact Submodule.zero_mem _
    · rw [hC]
      exact combination_mem _ _
  · ext i j
    rw [linearLattice_apply]
    split_ifs with h1 h3
    · rw [h1]
      rfl
    · exact (hg i j h1).trans (if_pos h3)
    · exact (hg i j h1).trans (if_neg h3)

/-- The examples with six entries, with vertex bases and their certificates. -/
def examples : List ((Fin 6 → ℤ) × List (Fin 6 → ℤ) × List (List ℤ)) := [
  (![1, 2, 3, 4, 4, 11],
    [![1, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 1, 0], ![1, -1, -1, 1, 0, 0],
      ![-1, -1, 1, 0, 0, 0], ![0, 0, -1, -1, -1, 1]],
    [[-1, -1, -1, 0, 0], [-1, -1, -1, 1, 0], [-2, -2, -1, 1, 0], [-2, -1, -1, 1, 0],
      [-5, -4, -3, 3, 1]]),
  (![1, 2, 3, 4, 5, 12],
    [![1, 0, 1, -1, 0, 0], ![0, -1, -1, 0, 1, 0], ![1, 0, 0, 1, -1, 0],
      ![-1, -1, 1, 0, 0, 0], ![0, 0, -1, -1, -1, 1]],
    [[-1, -1, -1, 0, 0], [-1, -1, -1, 1, 0], [-2, -1, -1, 1, 0], [-2, -1, -2, 1, 0],
      [-5, -3, -4, 3, 1]]),
  (![1, 2, 2, 3, 4, 9],
    [![1, 0, 0, 1, -1, 0], ![0, -1, -1, 0, 1, 0], ![1, 1, 0, -1, 0, 0],
      ![0, -1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, -1]],
    [[-1, -1, -1, -1, 0], [-1, -1, -1, 0, 0], [-1, -1, -2, -1, 0], [-2, -1, -2, -1, 0],
      [-4, -3, -5, -3, -1]]),
  (![1, 2, 2, 4, 5, 9],
    [![0, 1, -1, 0, 0, 0], ![-1, 0, 1, 1, -1, 0], ![-1, 0, 0, -1, 1, 0],
      ![0, -1, -1, 1, 0, 0], ![0, 0, 0, -1, -1, 1]],
    [[1, 1, 1, 0, 0], [0, 1, 1, 0, 0], [1, 2, 2, 1, 0], [1, 2, 3, 1, 0], [2, 4, 5, 2, 1]]),
  (![1, 2, 2, 4, 5, 11],
    [![0, 1, 1, -1, 0, 0], ![1, 0, 0, 1, -1, 0], ![1, 0, -1, -1, 1, 0],
      ![0, -1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, -1]],
    [[0, -1, -1, -1, 0], [0, -1, -1, 0, 0], [-1, -2, -2, -1, 0], [-1, -3, -2, -1, 0],
      [-2, -6, -5, -3, -1]]),
  (![1, 1, 3, 3, 5, 6],
    [![0, 0, 1, -1, 0, 0], ![1, 1, 0, 1, -1, 0], ![0, 0, -1, -1, 0, 1],
      ![1, 0, 0, 0, 1, -1], ![-1, 1, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 1], [0, -1, -1, -1, 1], [-1, -1, -1, -1, 1], [-1, -2, -1, -1, 2],
      [-1, -2, -1, -2, 2]]),
  (![1, 1, 3, 4, 6, 7],
    [![1, 0, 1, -1, 0, 0], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, -1, 1],
      ![0, 0, 1, 1, 0, -1], ![-1, -1, 0, -1, 1, 0]],
    [[0, 1, 0, 0, 0], [0, 2, 1, 1, 1], [-1, 2, 1, 1, 1], [-1, 3, 1, 1, 2], [-1, 4, 2, 1, 2]]),
  (![1, 1, 3, 3, 5, 8],
    [![1, -1, 0, 0, 0, 0], ![-1, 0, 1, 1, -1, 0], ![-1, -1, 0, -1, 1, 0],
      ![0, 0, -1, 1, 0, 0], ![0, 0, 0, -1, -1, 1]],
    [[-1, 0, 0, 0, 0], [-1, 1, 1, 0, 0], [-1, 1, 1, 1, 0], [-2, 1, 2, 1, 0], [-3, 2, 3, 2, 1]]),
  (![1, 1, 3, 4, 6, 10],
    [![0, 0, 0, 1, 1, -1], ![1, 0, 1, -1, 0, 0], ![-1, 1, 0, 0, 0, 0],
      ![0, -1, 1, 1, -1, 0], ![-1, -1, 0, -1, 1, 0]],
    [[0, 0, 1, 0, 0], [0, 0, 2, 1, 1], [0, -1, 2, 1, 1], [0, -1, 3, 1, 2], [-1, -2, 5, 2, 3]])]

theorem isCertificate_examples : ∀ p ∈ examples, IsCertificate p.1 p.2.1 p.2.2 := by
  decide +kernel

/-- The lattices of the examples with six entries have vertex bases, so they are linear. -/
theorem isVertexBasis_examples : ∀ p ∈ examples,
    IsVertexBasis (LinearMap.ker ((dotProductBilin ℤ ℤ).flip p.1)) p.2.1 :=
  fun p hp => (isCertificate_examples p hp).isVertexBasis

end Published3.Changemaker.TightStructureTest
