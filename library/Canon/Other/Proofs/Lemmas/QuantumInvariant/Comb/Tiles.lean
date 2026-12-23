import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalScalars
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings

/-!
# Cubes in the lattice of combs

Aligned cubes well inside the lattice of combs with petals of colours at most `n` hold, up to any
share `ε`, as many points as a row without handle has paths with petals of colours at most `n`.

## Main results

* `Canon.StrandShift.exists_cubes`
-/

noncomputable section

open Finset
open Canon.TL (petalMultiplicity colourPaths)

namespace Canon.StrandShift

variable {g j : ℕ}

/-- Colours below a bound are below any larger one. -/
lemma combPoints_mono {r r' : ℕ} (h : r ≤ r') (w : ℕ) :
    combPoints g j r w ⊆ combPoints g j r' w := by
  classical
  intro σ hσ
  obtain ⟨hbox, h₁, h₂⟩ := mem_filter.1 hσ
  refine mem_filter.2 ⟨mem_combBox.2 fun u => (mem_combBox.1 hbox u).trans (by exact_mod_cast h),
    fun i => ?_, fun t l ht htg => ?_⟩
  · have := h₁ i
    omega
  · have := h₂ t l ht htg
    dsimp only at this ⊢
    omega

/-- The paths of rows with colours at most `n` as multiplicities at a larger level. -/
lemma sum_card_colourPaths_eq {n k : ℕ} (h : n ≤ k) :
    ∑ b : Fin g → Fin (n + 1), (colourPaths k (bundleColours fun i => (b i : ℕ)) 0).card =
      ∑ a ∈ univ.filter (fun a : Fin g → Fin (k + 1) => ∀ i, (a i : ℕ) ≤ n),
        petalMultiplicity k (fun i => (a i : ℕ)) 0 := by
  refine sum_bij (fun b _ i => Fin.castLE (Nat.succ_le_succ h) (b i)) (fun b _ => ?_)
    (fun b _ b' _ e => funext fun i => Fin.ext (congrArg Fin.val (congrFun e i) :))
    (fun a ha => ?_) fun b _ => ?_
  · simpa using fun i => Nat.le_of_lt_succ (b i).isLt
  · exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((mem_filter.1 ha).2 i)⟩, mem_univ _, rfl⟩
  · rw [TL.petalMultiplicity_eq_card_colourPaths _ (Nat.zero_le k)]
    rfl

/-- Aligned cubes with room round them hold, up to a share `ε`, as many points of colours at most
`n` as a row without handle has paths. -/
theorem exists_cubes (hg : 2 ≤ g) (hj : Even j) (w L R : ℕ) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (𝒞 : Finset (CombIndex g → ℤ)), (∀ c ∈ 𝒞, ∀ u, (L : ℤ) ∣ c u) ∧
      (∀ c ∈ 𝒞, ∀ σ ∈ BandedFamily.cube c L, ∀ τ : CombIndex g → ℤ,
        (∀ u, |τ u - σ u| ≤ (R : ℤ)) →
          IsInterior j (2 * g * n + 2) w τ ∧ ∀ i, τ (.inl i) ≤ (n : ℤ)) ∧
      ((∑ b : Fin g → Fin (n + 1),
          (colourPaths (2 * g * n) (bundleColours fun i => (b i : ℕ)) 0).card : ℕ) : ℝ) <
        (1 + ε) * (L : ℝ) ^ (3 * g - 3) * 𝒞.card := by
  classical
  set M := L + R
  obtain ⟨C, hC⟩ := exists_sum_petalMultiplicity_bounded_le hg hj (c := 0) (by simp) (Nat.zero_le j)
    w M
  obtain ⟨n₀, hn₀⟩ := le_card_boxInterior (j := j) hg w M
  set C' : ℕ := (C + g * (2 * M + 1) * 3 ^ (3 * g - 4)) * (2 * g + 2) ^ (3 * g - 4)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((C' : ℝ) * 40 ^ (3 * g - 3) / ε)
  obtain ⟨n, hnn₀, hnn₁⟩ : ∃ n, n₀ ≤ n ∧ n₁ + 1 ≤ n :=
    ⟨max n₀ (n₁ + 1), le_max_left _ _, le_max_right _ _⟩
  have hnk : n ≤ 2 * g * n := Nat.le_mul_of_pos_left n (by omega)
  set r := 2 * g * n + 2 with hr
  set G := (combPoints g j r w).filter fun σ =>
    σ ∈ BandedFamily.boxInterior (combPoints g j r w) M ∧ ∀ i, σ (.inl i) + M ≤ (n : ℤ)
  let corner : (CombIndex g → ℤ) → CombIndex g → ℤ := fun σ u => (L : ℤ) * (σ u / L)
  refine ⟨n, G.image corner, fun c hc u => ?_, fun c hc σ hσ τ hτ => ?_, ?_⟩
  · obtain ⟨σ, -, rfl⟩ := mem_image.1 hc
    exact dvd_mul_right _ _
  · obtain ⟨σ₁, hσ₁, rfl⟩ := mem_image.1 hc
    obtain ⟨-, hbox, hcol⟩ := mem_filter.1 hσ₁
    have hnear : ∀ u, |τ u - σ₁ u| ≤ (M : ℤ) := fun u => by
      have h₁ := mem_Ico.1 (Fintype.mem_piFinset.1 hσ u)
      have h₂ := abs_le.1 (hτ u)
      have h₃ := Int.mul_ediv_add_emod (σ₁ u) L
      have h₄ := Int.emod_nonneg (σ₁ u) (show (L : ℤ) ≠ 0 by omega)
      have h₅ := Int.emod_lt_of_pos (σ₁ u) (show (0 : ℤ) < L by omega)
      simp only [corner] at h₁
      rw [abs_le]
      omega
    refine ⟨(mem_filter.1 (hbox τ hnear)).2, fun i => ?_⟩
    have := abs_le.1 (hnear (.inl i))
    have := hcol i
    omega
  -- the points in the cubes
  have htile : G.card ≤ L ^ (3 * g - 3) * (G.image corner).card := by
    have hsub : G ⊆ (G.image corner).biUnion fun c => BandedFamily.cube c L := fun σ hσ =>
      mem_biUnion.2 ⟨corner σ, mem_image_of_mem _ hσ, Fintype.mem_piFinset.2 fun u => mem_Ico.2 (by
        have h₃ := Int.mul_ediv_add_emod (σ u) L
        have h₄ := Int.emod_nonneg (σ u) (show (L : ℤ) ≠ 0 by omega)
        have h₅ := Int.emod_lt_of_pos (σ u) (show (0 : ℤ) < L by omega)
        simp only [corner]
        omega)⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ fun c _ => ?_).trans
      (mul_comm _ _).le)
    rw [BandedFamily.cube, Fintype.card_piFinset, prod_congr rfl fun u _ => ?_, prod_const,
      card_univ, card_combIndex hg]
    simp
  -- most paths are over the points
  have hslab : Nat.card {σ : combPoints g j r w //
      (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M ∧
        ∀ i, (σ : CombIndex g → ℤ) (.inl i) ≤ (n : ℤ)} ≤
      G.card + g * ((2 * M + 1) * (3 * r) ^ (3 * g - 4)) := by
    let slab : Fin g → Finset (CombIndex g → ℤ) := fun i =>
      (combBox g r).filter fun σ => |σ (.inl i) - n| ≤ (M : ℤ)
    have hs : ∀ i ∈ (univ : Finset (Fin g)), (slab i).card ≤ (2 * M + 1) * (3 * r) ^ (3 * g - 4) :=
      fun i _ => by
      refine (card_le_slab (fun σ => σ (.inl i) - n) (.inl i) (fun σ τ _ h => sub_left_inj.1 h)
        r M (slab i) (fun σ hσ => mem_combBox.1 (mem_filter.1 hσ).1)
        fun σ hσ => (mem_filter.1 hσ).2).trans ?_
      rw [card_combIndex hg, show 3 * g - 3 - 1 = 3 * g - 4 by omega]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hU : ∀ σ : {σ : combPoints g j r w //
        (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M ∧
          ∀ i, (σ : CombIndex g → ℤ) (.inl i) ≤ (n : ℤ)},
        (σ.1 : CombIndex g → ℤ) ∈ G ∪ univ.biUnion slab := fun σ => by
      by_cases h : ∀ i, (σ.1 : CombIndex g → ℤ) (.inl i) + M ≤ (n : ℤ)
      · exact mem_union_left _ (mem_filter.2 ⟨σ.1.2, σ.2.1, h⟩)
      · simp only [not_forall, not_le] at h
        obtain ⟨i, hi⟩ := h
        refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _,
          mem_filter.2 ⟨(mem_filter.1 σ.1.2).1, ?_⟩⟩)
        have := σ.2.2 i
        rw [abs_le]
        omega
    refine (Nat.card_le_card_of_injective (fun σ => (⟨_, hU σ⟩ : ↥(G ∪ univ.biUnion slab)))
      fun σ τ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (card_biUnion_le_card_mul _ _ _ hs).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin]
  have hpaths : (∑ b : Fin g → Fin (n + 1),
      (colourPaths (2 * g * n) (bundleColours fun i => (b i : ℕ)) 0).card) ≤
        G.card + C' * n ^ (3 * g - 4) := by
    rw [sum_card_colourPaths_eq hnk]
    refine (hC r n (by omega)).trans ?_
    rw [zero_add, one_mul]
    refine (Nat.add_le_add_right hslab _).trans ?_
    have : r ^ (3 * g - 4) ≤ (2 * g + 2) ^ (3 * g - 4) * n ^ (3 * g - 4) := by
      rw [← mul_pow]
      refine Nat.pow_le_pow_left ?_ _
      rw [hr, add_mul]
      omega
    calc _ = G.card + (C + g * (2 * M + 1) * 3 ^ (3 * g - 4)) * r ^ (3 * g - 4) := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [show C' * n ^ (3 * g - 4) = (C + g * (2 * M + 1) * 3 ^ (3 * g - 4)) *
          ((2 * g + 2) ^ (3 * g - 4) * n ^ (3 * g - 4)) from mul_assoc _ _ _]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
  have hlow : ((n : ℝ) / 40) ^ (3 * g - 3) ≤ G.card := by
    refine (hn₀ n hnn₀).trans (Nat.cast_le.2 ?_)
    have hin : ∀ σ : {σ : combPoints g j n w //
        (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j n w) M},
        (σ.1 : CombIndex g → ℤ) ∈ G := fun σ => by
      refine mem_filter.2 ⟨combPoints_mono (by omega) w σ.1.2,
        fun τ hτ => combPoints_mono (by omega) w (σ.2 τ hτ), fun i => ?_⟩
      have h := (mem_filter.1 (σ.2 (Function.update σ.1 (.inl i) (σ.1.1 (.inl i) + M))
        fun u => ?_)).2.1 i
      · simp only [Function.update_self] at h
        omega
      · rcases eq_or_ne u (.inl i) with rfl | hu <;> simp [*]
    rw [← Fintype.card_coe G, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun σ => (⟨_, hin σ⟩ : ↥G))
      fun σ τ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  -- the share
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hG : (C' : ℝ) * (n : ℝ) ^ (3 * g - 4) < ε * G.card := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlow hε.le)
    rw [div_lt_iff₀ hε] at hn₁
    have hn' : (n₁ : ℝ) < n := by exact_mod_cast (show n₁ < n by omega)
    rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity), show 3 * g - 3 = 3 * g - 4 + 1 by omega,
      pow_succ (n : ℝ), ← show (3 * g - 3 : ℕ) = 3 * g - 4 + 1 by omega]
    calc (C' : ℝ) * (n : ℝ) ^ (3 * g - 4) * 40 ^ (3 * g - 3)
        = (C' : ℝ) * 40 ^ (3 * g - 3) * (n : ℝ) ^ (3 * g - 4) := by ring
      _ < ε * n * (n : ℝ) ^ (3 * g - 4) := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hn _)
        nlinarith
      _ = _ := by ring
  calc ((∑ b : Fin g → Fin (n + 1),
      (colourPaths (2 * g * n) (bundleColours fun i => (b i : ℕ)) 0).card : ℕ) : ℝ)
      ≤ G.card + (C' : ℝ) * (n : ℝ) ^ (3 * g - 4) := by exact_mod_cast hpaths
    _ < (1 + ε) * G.card := by linarith
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact_mod_cast htile

end Canon.StrandShift

end
