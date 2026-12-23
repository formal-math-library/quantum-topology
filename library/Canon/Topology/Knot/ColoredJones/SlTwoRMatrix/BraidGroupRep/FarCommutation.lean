import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.WordCoordinates

noncomputable section

namespace BraidWordColoring

open QuantumSlTwo SlTwoBraidRep

theorem toPerm_sigma {m : ℕ} (i : Fin (m - 1)) :
    BraidGroup.toPerm m (BraidGroup.sigma i) = strandSwap i :=
  PresentedGroup.toGroup.of _

theorem wordBraid_cons {m : ℕ} (l : Fin (m - 1) × Bool) (w : List (Fin (m - 1) × Bool)) :
    wordBraid (l :: w) =
      (if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹) * wordBraid w := by
  rw [wordBraid, List.map_cons, List.prod_cons]
  rfl

theorem toPerm_letter {m : ℕ} (l : Fin (m - 1) × Bool) :
    BraidGroup.toPerm m (if l.2 then BraidGroup.sigma l.1 else (BraidGroup.sigma l.1)⁻¹) =
      strandSwap l.1 := by
  by_cases h : l.2 = true
  · rw [if_pos h, toPerm_sigma]
  · rw [if_neg h, map_inv, toPerm_sigma, strandSwap, Equiv.swap_inv]

theorem coloring : ColoringStatement := by
  intro m c w
  induction w with
  | nil =>
    change c = c ∘ ⇑(BraidGroup.toPerm m (List.map _ []).prod)⁻¹
    rw [List.map_nil, List.prod_nil, map_one, inv_one]
    rfl
  | cons l w ih =>
    change braidWordColoring c w ∘ strandSwap l.1 = _
    rw [ih, wordBraid_cons, map_mul, toPerm_letter, mul_inv_rev, strandSwap, Equiv.swap_inv]
    rfl

theorem coloring' : ColoringStatement' := coloringStatement'_iff.mpr coloring

theorem wordBraid_append {m : ℕ} (u v : List (Fin (m - 1) × Bool)) :
    wordBraid (u ++ v) = wordBraid u * wordBraid v := by
  rw [wordBraid, List.map_append, List.prod_append]
  rfl

def invWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) : List (Fin (m - 1) × Bool) :=
  (w.map fun l => (l.1, !l.2)).reverse

theorem wordBraid_invWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    wordBraid (invWord w) = (wordBraid w)⁻¹ := by
  induction w with
  | nil => exact (inv_one).symm
  | cons l w ih =>
    have hw : invWord (l :: w) = invWord w ++ [(l.1, !l.2)] := by
      rw [invWord, List.map_cons, List.reverse_cons]
      rfl
    rw [hw, wordBraid_append, ih, wordBraid_cons, wordBraid_cons, mul_inv_rev]
    congr 1
    change _ * (List.map _ []).prod = _
    rw [List.map_nil, List.prod_nil, mul_one]
    rcases l with ⟨i, _ | _⟩
    · exact (inv_inv _).symm
    · rfl

def wordBraidSubgroup (m : ℕ) : Subgroup (BraidGroup m) where
  carrier := Set.range (wordBraid (m := m))
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u ++ v, wordBraid_append u v⟩
  one_mem' := ⟨[], rfl⟩
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨invWord w, wordBraid_invWord w⟩

theorem wordBraid_surjective : WordBraidSurjectiveStatement := by
  intro m β
  refine PresentedGroup.generated_by _ (wordBraidSubgroup m) (fun i => ⟨[(i, true)], ?_⟩) β
  change (List.map _ [(i, true)]).prod = _
  rw [List.map_singleton, List.prod_singleton]
  rfl

end BraidWordColoring


noncomputable section

namespace GeneratorFarComm

open scoped TensorProduct

open QuantumSlTwo BraidWordCoordinates

theorem strandSwap_val {m : ℕ} (i : Fin (m - 1)) (k : Fin m) :
    (strandSwap i k : ℕ) =
      if (k : ℕ) = i then (i : ℕ) + 1 else if (k : ℕ) = i + 1 then (i : ℕ) else (k : ℕ) := by
  rw [strandSwap, Equiv.swap_apply_def]
  by_cases h₁ : (k : ℕ) = i
  · rw [if_pos (Fin.ext h₁), if_pos h₁]
  · rw [if_neg (fun e => h₁ (congrArg Fin.val e)), if_neg h₁]
    by_cases h₂ : (k : ℕ) = i + 1
    · rw [if_pos (Fin.ext h₂), if_pos h₂]
    · rw [if_neg (fun e => h₂ (congrArg Fin.val e)), if_neg h₂]

theorem strandSwap_apply_of_ne {m : ℕ} (i : Fin (m - 1)) (k : Fin m) (h₁ : (k : ℕ) ≠ i)
    (h₂ : (k : ℕ) ≠ i + 1) : strandSwap i k = k := by
  apply Fin.ext
  rw [strandSwap_val, if_neg h₁, if_neg h₂]

theorem comp_strandSwap_comm {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1))
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (c ∘ strandSwap j) ∘ strandSwap i = (c ∘ strandSwap i) ∘ strandSwap j := by
  funext k
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [strandSwap_val]
  split_ifs <;> omega

theorem off_of_matrixCoord_ne_zero {m : ℕ} {c : Fin m → ℕ} {i : Fin (m - 1)} {ε : Bool}
    {a b : Fin m → ℕ} (h : matrixCoord (RatFunc ℚ) (braidGenerator c i ε) a b ≠ 0) :
    ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → b k = a k := by
  intro k h₁ h₂
  rw [matrixCoord_braidGenerator] at h
  split_ifs at h with hA hB
  · exact hB k (fun e => h₁ (congrArg Fin.val e)) (fun e => h₂ (congrArg Fin.val e))
  all_goals exact absurd rfl h

theorem matrixCoord_braidGenerator_of_off {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1))
    (ε : Bool) {a b : Fin m → ℕ} (ha : ∀ k, a k < c k) (hb : ∀ k, b k < (c ∘ strandSwap i) k)
    (hoff : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → b k = a k) :
    matrixCoord (RatFunc ℚ) (braidGenerator c i ε) a b =
      braidingCoeff ε (c ⟨i, by have := i.isLt; omega⟩) (c ⟨i + 1, by have := i.isLt; omega⟩)
        (a ⟨i, by have := i.isLt; omega⟩) (a ⟨i + 1, by have := i.isLt; omega⟩)
        (b ⟨i, by have := i.isLt; omega⟩) (b ⟨i + 1, by have := i.isLt; omega⟩) := by
  rw [matrixCoord_braidGenerator, if_pos ⟨ha, hb⟩,
    if_pos fun k h₁ h₂ => hoff k (fun e => h₁ (Fin.ext e)) (fun e => h₂ (Fin.ext e))]

def farEntry {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1)) (ε δ : Bool) (a b : Fin m → ℕ) :
    RatFunc ℚ :=
  if (∀ k, a k < c k) ∧ (∀ k, b k < ((c ∘ strandSwap j) ∘ strandSwap i) k) then
    if ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → (k : ℕ) ≠ j → (k : ℕ) ≠ j + 1 →
        b k = a k then
      braidingCoeff ε (c ⟨i, by have := i.isLt; omega⟩) (c ⟨i + 1, by have := i.isLt; omega⟩)
          (a ⟨i, by have := i.isLt; omega⟩) (a ⟨i + 1, by have := i.isLt; omega⟩)
          (b ⟨i, by have := i.isLt; omega⟩) (b ⟨i + 1, by have := i.isLt; omega⟩) *
        braidingCoeff δ (c ⟨j, by have := j.isLt; omega⟩) (c ⟨j + 1, by have := j.isLt; omega⟩)
          (a ⟨j, by have := j.isLt; omega⟩) (a ⟨j + 1, by have := j.isLt; omega⟩)
          (b ⟨j, by have := j.isLt; omega⟩) (b ⟨j + 1, by have := j.isLt; omega⟩)
    else 0
  else 0

theorem farEntry_comm {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1)) (ε δ : Bool)
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (a b : Fin m → ℕ) :
    farEntry c i j ε δ a b = farEntry c j i δ ε a b := by
  rw [farEntry, farEntry, comp_strandSwap_comm c i j hij]
  refine if_congr Iff.rfl (if_congr ?_ (mul_comm _ _) rfl) rfl
  exact ⟨fun h k h₁ h₂ h₃ h₄ => h k h₃ h₄ h₁ h₂, fun h k h₁ h₂ h₃ h₄ => h k h₃ h₄ h₁ h₂⟩

theorem matrixCoord_generator_comp {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1)) (ε δ : Bool)
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (a b : Fin m → ℕ) :
    matrixCoord (RatFunc ℚ) (braidGenerator (c ∘ strandSwap j) i ε ∘ₗ braidGenerator c j δ) a b =
      farEntry c i j ε δ a b := by
  have hil : (i : ℕ) < m := by have := i.isLt; omega
  have hir : (i : ℕ) + 1 < m := by have := i.isLt; omega
  rw [matrixCoord_comp, farEntry]
  by_cases hr : (∀ k, a k < c k) ∧ (∀ k, b k < ((c ∘ strandSwap j) ∘ strandSwap i) k)
  swap
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases ha : ∀ k, a k < c k
    · rw [matrixCoord_of_not_tgt _ _ fun hb => hr ⟨ha, hb⟩, zero_mul]
    · rw [matrixCoord_of_not_src _ ha, mul_zero]
  rw [if_pos hr]
  let xs : ∀ k, Fin ((c ∘ strandSwap j) k) := fun k =>
    if h : (k : ℕ) = j ∨ (k : ℕ) = j + 1 then
      ⟨b k, by
        have := hr.2 k
        simp only [Function.comp_apply] at this ⊢
        rwa [strandSwap_apply_of_ne i k (by omega) (by omega)] at this⟩
    else
      ⟨a k, by
        simp only [Function.comp_apply]
        rw [strandSwap_apply_of_ne j k (by omega) (by omega)]
        exact hr.1 k⟩
  have hxs : ∀ k, (xs k : ℕ) = if (k : ℕ) = j ∨ (k : ℕ) = j + 1 then b k else a k := by
    intro k
    simp only [xs]
    split_ifs <;> rfl
  have hoffJ : ∀ k : Fin m, (k : ℕ) ≠ j → (k : ℕ) ≠ j + 1 → (xs k : ℕ) = a k := by
    intro k h₁ h₂
    rw [hxs, if_neg (by omega)]
  rw [Finset.sum_eq_single xs]
  · by_cases hoff : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → (k : ℕ) ≠ j →
        (k : ℕ) ≠ j + 1 → b k = a k
    · have hoffI : ∀ k : Fin m, (k : ℕ) ≠ i → (k : ℕ) ≠ i + 1 → b k = (xs k : ℕ) := by
        intro k h₁ h₂
        rw [hxs]
        split_ifs with h
        · rfl
        · exact hoff k h₁ h₂ (by omega) (by omega)
      rw [if_pos hoff,
        matrixCoord_braidGenerator_of_off (c ∘ strandSwap j) i ε (fun k => (xs k).isLt) hr.2
          hoffI,
        matrixCoord_braidGenerator_of_off c j δ hr.1 (fun k => (xs k).isLt) hoffJ]
      have hjl : (j : ℕ) < m := by have := j.isLt; omega
      have hjr : (j : ℕ) + 1 < m := by have := j.isLt; omega
      have e₁ : (xs ⟨i, hil⟩ : ℕ) = a ⟨i, hil⟩ := by
        rw [hxs, if_neg (by show ¬((i : ℕ) = j ∨ (i : ℕ) = j + 1); omega)]
      have e₂ : (xs ⟨i + 1, hir⟩ : ℕ) = a ⟨i + 1, hir⟩ := by
        rw [hxs, if_neg (by show ¬((i : ℕ) + 1 = j ∨ (i : ℕ) + 1 = j + 1); omega)]
      have e₃ : (xs ⟨j, hjl⟩ : ℕ) = b ⟨j, hjl⟩ := by
        rw [hxs, if_pos (Or.inl rfl)]
      have e₄ : (xs ⟨j + 1, hjr⟩ : ℕ) = b ⟨j + 1, hjr⟩ := by
        rw [hxs, if_pos (Or.inr rfl)]
      simp only [Function.comp_apply]
      rw [e₁, e₂, e₃, e₄, strandSwap_apply_of_ne j ⟨i, hil⟩ (by show (i : ℕ) ≠ j; omega)
          (by show (i : ℕ) ≠ j + 1; omega),
        strandSwap_apply_of_ne j ⟨i + 1, hir⟩ (by show (i : ℕ) + 1 ≠ j; omega)
          (by show (i : ℕ) + 1 ≠ j + 1; omega)]
    · rw [if_neg hoff]
      push Not at hoff
      obtain ⟨k, h₁, h₂, h₃, h₄, hk⟩ := hoff
      have h0 : matrixCoord (RatFunc ℚ) (braidGenerator (c ∘ strandSwap j) i ε)
          (fun k => (xs k : ℕ)) b = 0 := by
        by_contra hne
        have e := off_of_matrixCoord_ne_zero hne k h₁ h₂
        rw [hxs, if_neg (by omega)] at e
        exact hk e
      rw [h0, zero_mul]
  · intro x _ hx
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
    have e₁ := off_of_matrixCoord_ne_zero h₁
    have e₂ := off_of_matrixCoord_ne_zero h₂
    refine hx (funext fun k => Fin.ext ?_)
    rw [hxs]
    split_ifs with h
    · exact (e₁ k (by omega) (by omega)).symm
    · exact e₂ k (by omega) (by omega)
  · intro h
    exact absurd (Finset.mem_univ xs) h

theorem farComm (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true)]) := by
  show matrixCoord (RatFunc ℚ)
      (braidGenerator (c ∘ strandSwap j) i true ∘ₗ (braidGenerator c j true ∘ₗ LinearMap.id)) =
    matrixCoord (RatFunc ℚ)
      (braidGenerator (c ∘ strandSwap i) j true ∘ₗ (braidGenerator c i true ∘ₗ LinearMap.id))
  rw [LinearMap.comp_id, LinearMap.comp_id]
  funext a b
  rw [matrixCoord_generator_comp c i j true true (Or.inl hij),
    matrixCoord_generator_comp c j i true true (Or.inr hij), farEntry_comm c i j _ _ (Or.inl hij)]

end GeneratorFarComm
