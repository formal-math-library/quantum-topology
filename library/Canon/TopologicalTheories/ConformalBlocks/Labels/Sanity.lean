/-
Tests for the labels of level K of sl(N).
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.Labels
import Canon.Lemmas.RootSystem.Comark
import Canon.Skein.Hecke.MarkovTrace

/-!
# Tests: the labels of `sl(N)` at level `K`

* For `sl(2)` the labels are `0, …, K`, each its own dual, with the one-row diagrams.
* The two fundamental labels of `sl(3)` are exchanged by the involution; their diagrams are the
  box and the column of two boxes.
* The diagrams have fewer than `N` rows and at most `K` columns, determine the label, and every
  such diagram occurs.
* The trivial label has the empty diagram.
* In the Cartan datum the highest root `θ` is the sum of the simple roots, `(θ, θ) = 2` and
  `(θ, λ)` is the sum of the coordinates; the labels are the dominant `λ` with `(θ, λ) ≤ K`.
* At level `1` there are `N` labels.
* The rows of the diagram of `λ†` are those of `-λ` in reverse order, up to a common shift.
* `P_K` is a finite set of `(N - 1 + K).choose K` labels, and its involution is `-w₀` for a longest
  word of the Weyl group.
-/

noncomputable section

namespace FarTopology.ConformalBlocks.LevelLabel.Test

open QuantumGroup ModularFunctor

/-- A label of `sl(2)` from a number at most `K`. -/
def ofNat (K m : ℕ) (hm : m ≤ K) : LevelLabel (le_refl 2) K :=
  ⟨fun _ => m, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun _ => Nat.cast_nonneg m, by simpa using hm⟩⟩

/-- The first fundamental label of `sl(3)`, level one. -/
def fundamental : LevelLabel (le_of_lt (Nat.lt_succ_self 2)) 1 :=
  ⟨![1, 0], (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun i => by fin_cases i <;> decide, by decide⟩⟩

/-- The labels of `sl(2)` are the numbers `0, …, K`. -/
theorem natCard_two (K : ℕ) : Nat.card (LevelLabel (le_refl 2) K) = K + 1 := by
  refine (Nat.card_eq_of_bijective (fun m : Fin (K + 1) => ofNat K m (by omega))
    ⟨fun a b h => ?_, fun a => ?_⟩).symm.trans (Nat.card_fin _)
  · have := congrFun (congrArg Subtype.val h) (0 : Fin 1)
    simp only [ofNat] at this
    exact Fin.ext (by exact_mod_cast this)
  · obtain ⟨h0, h1⟩ := a.nonneg_and_sum_le
    have h1' : a.weight.1 (0 : Fin 1) ≤ (K : ℤ) := by simpa using h1
    have := h0 (0 : Fin 1)
    refine ⟨⟨(a.weight.1 (0 : Fin 1)).toNat, by omega⟩, Subtype.ext (funext fun i => ?_)⟩
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    show (((a.weight.1 (0 : Fin 1)).toNat : ℕ) : ℤ) = a.weight.1 (0 : Fin 1)
    omega

/-- Every label of `sl(2)` is its own dual. -/
theorem dual_two {K : ℕ} (a : LevelLabel (le_refl 2) K) : LabelSet.dual a = a :=
  Subtype.ext (funext fun i => congrArg a.weight.1 (Fin.ext (by omega)))

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- In the datum of `sl(N)` the highest root is the sum of the simple roots and has square
`2`, and it pairs with a weight to the sum of the coordinates. -/
theorem highestRoot_level_condition (hN : 2 ≤ N) :
    ((CartanDatum.typeA (N - 1)).highestRoot = fun _ => 1) ∧
      (CartanDatum.typeA (N - 1)).rootNorm (CartanDatum.typeA (N - 1)).highestRoot = 2 ∧
        ∀ w : Fin (N - 1) → ℤ, (CartanDatum.typeA (N - 1)).corootPairing
          (CartanDatum.typeA (N - 1)).highestRoot w = ∑ i, w i := by
  refine ⟨CartanDatum.typeA_highestRoot _, ?_, fun w => ?_⟩
  · have h := (CartanDatum.typeA (N - 1)).comark_mul_rootNorm ⟨0, by omega⟩
    rw [CartanDatum.typeA_comark, Nat.cast_one, one_mul] at h
    rw [h, CartanDatum.typeA_highestRoot]
    rfl
  · rw [CartanDatum.corootPairing_highestRoot_eq_sum_comark]
    simp [CartanDatum.typeA_comark]

/-- The labels are exactly the dominant weights `λ` with `(θ, λ) ≤ K`. -/
theorem exists_weight_eq_iff (w : Fin (N - 1) → ℤ) :
    (∃ a : LevelLabel hN K, a.weight.1 = w) ↔
      (∀ i, 0 ≤ w i) ∧ (CartanDatum.typeA (N - 1)).corootPairing
        (CartanDatum.typeA (N - 1)).highestRoot w ≤ K := by
  rw [(highestRoot_level_condition hN).2.2]
  exact ⟨by rintro ⟨a, rfl⟩; exact a.nonneg_and_sum_le, fun h =>
    ⟨⟨w, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 h⟩, rfl⟩⟩

/-- At level `1` the labels are the `N` weights `0` and the fundamental ones. -/
theorem natCard_level_one : Nat.card (LevelLabel hN 1) = N := by
  have hsingle : ∀ i : Fin (N - 1), Pi.single (M := fun _ => ℤ) i 1 ∈
      (CartanDatum.typeA (N - 1)).levelWeights 1 := fun i =>
    (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
      ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
  let f : Option (Fin (N - 1)) → LevelLabel hN 1 := fun o =>
    o.elim LabelSet.one fun i => ⟨Pi.single i 1, hsingle i⟩
  refine (Nat.card_eq_of_bijective f ⟨?_, fun a => ?_⟩).symm.trans ?_
  · rintro (_ | i) (_ | j) h
    · rfl
    · have e : (0 : ℤ) = Pi.single (M := fun _ => ℤ) j 1 j := congrFun (congrArg Subtype.val h) j
      simp at e
    · have e : Pi.single (M := fun _ => ℤ) i 1 i = (0 : ℤ) := congrFun (congrArg Subtype.val h) i
      simp at e
    · have e : Pi.single (M := fun _ => ℤ) i 1 i = Pi.single (M := fun _ => ℤ) j 1 i :=
        congrFun (congrArg Subtype.val h) i
      by_contra hne
      simp [show i ≠ j from fun e => hne (congrArg some e)] at e
  · obtain ⟨h0, h1⟩ := a.nonneg_and_sum_le
    by_cases hz : ∀ i, a.weight.1 i = 0
    · exact ⟨none, Subtype.ext (funext fun i => (hz i).symm)⟩
    obtain ⟨i, hi⟩ := not_forall.1 hz
    refine ⟨some i, Subtype.ext (funext fun j => ?_)⟩
    show Pi.single (M := fun _ => ℤ) i 1 j = a.weight.1 j
    have hle := h0 i
    by_cases hj : j = i
    · subst hj
      have := Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
      rw [Pi.single_eq_same]
      omega
    · have h2 : a.weight.1 i + a.weight.1 j ≤ ∑ k, a.weight.1 k := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => h0 k
      have := h0 j
      rw [Pi.single_eq_of_ne hj]
      omega
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    omega

/-- The rows of `λ†` are those of `-λ` in reverse order, shifted by the first row of `λ`: this is
`-w₀ λ`, the longest element reversing the order. -/
theorem rowLength_dual (a : LevelLabel hN K) (i : ℕ) :
    (LabelSet.dual a).rowLength i + a.rowLength (N - 1 - i) = a.rowLength 0 := by
  simp only [rowLength]
  rw [← Equiv.sum_comp Fin.revPerm fun k : Fin (N - 1) =>
    if i ≤ (k : ℕ) then ((LabelSet.dual a).weight.1 k).toNat else 0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (LabelSet.dual a).weight.1 (Fin.revPerm k) = a.weight.1 k from
    congrArg a.weight.1 (Fin.rev_rev k)]
  simp only [Fin.revPerm_apply, Fin.val_rev, Nat.zero_le, if_true]
  split_ifs <;> omega

/-- The rows of the diagram of a label. -/
theorem rowLen_diagram (a : LevelLabel hN K) (i : ℕ) : a.diagram.rowLen i = a.rowLength i := by
  rw [diagram, YoungDiagram.rowLen_ofRowFun]
  split_ifs with h
  · rfl
  · exact (Finset.sum_eq_zero fun j _ => if_neg (by omega)).symm

/-- Row `i` is the coordinate `i` plus the next row. -/
theorem rowLength_succ (a : LevelLabel hN K) (i : Fin (N - 1)) :
    a.rowLength i = (a.weight.1 i).toNat + a.rowLength ((i : ℕ) + 1) := by
  simp only [rowLength]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos le_rfl,
    ← Finset.add_sum_erase (f := fun j : Fin (N - 1) =>
      if (i : ℕ) + 1 ≤ j then (a.weight.1 j).toNat else 0) _ (Finset.mem_univ i),
    if_neg (by omega), zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  have : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
  split_ifs <;> omega

/-- The first row has length `(θ, λ)`. -/
theorem rowLength_zero (a : LevelLabel hN K) : (a.rowLength 0 : ℤ) = ∑ i, a.weight.1 i := by
  simp only [rowLength, Nat.zero_le, if_true, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (a.nonneg_and_sum_le.1 j)

/-- The diagrams have fewer than `N` rows and at most `K` columns. -/
theorem diagram_mem_admissible (a : LevelLabel hN K) :
    a.diagram ∈ YoungDiagram.admissible N K := by
  refine ⟨?_, ?_⟩
  · rw [rowLen_diagram]
    exact_mod_cast (rowLength_zero a).le.trans a.nonneg_and_sum_le.2
  · have := YoungDiagram.colLen_ofRowFun_le (N - 1) a.rowLength a.rowLength_anti
    rw [diagram]
    omega

/-- Every diagram with fewer than `N` rows and at most `K` columns is that of exactly one
label. -/
theorem existsUnique_diagram (μ : YoungDiagram.admissible N K) :
    ∃! a : LevelLabel hN K, a.diagram = μ.1 := by
  have hz : ∀ i, N - 1 ≤ i → μ.1.rowLen i = 0 := fun i hi => by
    by_contra h0
    have h1 := YoungDiagram.mem_iff_lt_colLen.1
      (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0) : (i, 0) ∈ μ.1)
    have := μ.2.2
    omega
  have hanti := fun i => μ.1.rowLen_anti i (i + 1) (Nat.le_succ i)
  obtain ⟨a, ha⟩ : ∃ a : LevelLabel hN K, ∀ i : Fin (N - 1),
      a.weight.1 i = (μ.1.rowLen i : ℤ) - μ.1.rowLen ((i : ℕ) + 1) := by
    refine ⟨⟨fun i => (μ.1.rowLen i : ℤ) - μ.1.rowLen ((i : ℕ) + 1),
      (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
        ⟨fun i => by have := hanti i; omega, ?_⟩⟩, fun _ => rfl⟩
    rw [Fin.sum_univ_eq_sum_range fun i => (μ.1.rowLen i : ℤ) - μ.1.rowLen (i + 1),
      Finset.sum_range_sub']
    have := μ.2.1
    omega
  have hm : ∀ m i, N - 1 ≤ i + m → a.rowLength i = μ.1.rowLen i := by
    intro m
    induction m with
    | zero =>
      intro i hi
      rw [hz i (by omega)]
      exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    | succ m ih =>
      intro i hi
      by_cases h1 : N - 1 ≤ i
      · rw [hz i h1]
        exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
      have hs : a.rowLength i =
          (a.weight.1 ⟨i, by omega⟩).toNat + a.rowLength (i + 1) := rowLength_succ a ⟨i, by omega⟩
      rw [hs, ha, ih (i + 1) (by omega)]
      have := hanti i
      dsimp only
      omega
  refine ⟨a, YoungDiagram.eq_of_forall_rowLen fun i =>
    (rowLen_diagram a i).trans (hm (N - 1) i (by omega)), fun b hb => ?_⟩
  refine Subtype.ext (funext fun i => ?_)
  have h1 := rowLength_succ b i
  rw [← rowLen_diagram b, ← rowLen_diagram b, hb] at h1
  have h2 := b.nonneg_and_sum_le.1 i
  have h3 := ha i
  show b.weight.1 i = a.weight.1 i
  omega

/-- The trivial label has the empty diagram. -/
theorem diagram_one : (LabelSet.one : LevelLabel hN K).diagram = ⊥ := by
  refine YoungDiagram.eq_of_forall_rowLen fun i => ?_
  rw [rowLen_diagram]
  have h0 : (⊥ : YoungDiagram).rowLen i = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  rw [h0]
  exact Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl

/-- Its dual is the second fundamental label, which differs from it. -/
theorem dual_fundamental :
    (LabelSet.dual fundamental).weight.1 = ![0, 1] ∧ LabelSet.dual fundamental ≠ fundamental := by
  have h : (LabelSet.dual fundamental).weight.1 = ![0, 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨h, fun e => ?_⟩
  rw [e] at h
  exact absurd (congrFun h (0 : Fin 2)) (by decide)

/-- The first fundamental label of `sl(3)` has the box as its diagram, the second the column of
two boxes. -/
theorem diagram_fundamental :
    fundamental.diagram.rowLen 0 = 1 ∧ fundamental.diagram.rowLen 1 = 0 ∧
      (LabelSet.dual fundamental).diagram.rowLen 0 = 1 ∧
      (LabelSet.dual fundamental).diagram.rowLen 1 = 1 := by
  simp only [rowLen_diagram]
  decide

/-- `P_K` is a finite set, of `(N - 1 + K).choose K` labels, with an involution that fixes the
trivial label: a label set in the sense of modular functors. -/
theorem finite_labelSet :
    Finite (LevelLabel hN K) ∧ Nat.card (LevelLabel hN K) = (N - 1 + K).choose K ∧
      (∀ a : LevelLabel hN K, LabelSet.dual (LabelSet.dual a) = a) ∧
      LabelSet.dual (LabelSet.one : LevelLabel hN K) = LabelSet.one :=
  ⟨inferInstance, QuantisationTheory.LevelLabels.natCard_levelLabel hN K, LabelSet.dual_dual,
    LabelSet.dual_one⟩

/-- The involution is `λ ↦ -w₀ λ` for a longest word `w₀` of the Weyl group, of which there is
one. -/
theorem exists_dual_eq_neg_weightWord :
    ∃ w, (CartanDatum.typeA (N - 1)).IsLongestWord w ∧ ∀ a : LevelLabel hN K,
      (LabelSet.dual a).weight.1 = -(CartanDatum.typeA (N - 1)).weightWord w a.weight.1 :=
  (QuantisationTheory.LevelLabels.exists_isLongestWord_typeA (N - 1)).imp fun _ hw =>
    ⟨hw, QuantisationTheory.LevelLabels.dual_eq_neg_weightWord hw⟩

end FarTopology.ConformalBlocks.LevelLabel.Test

end
