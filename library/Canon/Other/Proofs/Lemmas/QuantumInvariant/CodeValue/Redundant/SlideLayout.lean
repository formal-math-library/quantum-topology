import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutMoves

/-!
# A slide in layouts

A layout gets, for every crossing on a lower circle `j`, a second crossing just beside it on the
upper circle, and these follow one another on a second lower circle `c` as the originals do on
`j`, in one block cut into the crossings of `c`. The value does not change.

## Main results

* `CodeValue.Layout.value_slide`
-/

noncomputable section

open List
open Canon.CrossingCode (withCopy)

namespace Canon.CodeValue.Layout

universe u

variable {k : Type u} [Field k] {E : CodeValue k} {g g' n n₁ : ℕ}

/-- Sliding the lower circle `c` over `j` keeps the value. -/
theorem value_slide {L : Layout g g' n} {L₁ : Layout g g' n₁} (hL : L.IsSimple) {c j : Fin g'}
    (hcj : c ≠ j) (left : Bool) (θ : ℝ) (old mate : Fin n → Fin n₁)
    (hbij : Function.Bijective (Sum.elim old fun p : {p // L.lowerCircle p = j} => mate p))
    (hupper : ∀ p, L₁.upperCircle (old p) = L.upperCircle p)
    (hupper' : ∀ p, L.lowerCircle p = j → L₁.upperCircle (mate p) = L.upperCircle p)
    (hlower : ∀ p, L₁.lowerCircle (old p) = L.lowerCircle p)
    (hlower' : ∀ p, L.lowerCircle p = j → L₁.lowerCircle (mate p) = c)
    (hs : ∀ p, L₁.isPositive (old p) = L.isPositive p)
    (hs' : ∀ p, L.lowerCircle p = j → L₁.isPositive (mate p) = L.isPositive p)
    (htB : ∀ p, L₁.upperTime (old p) = L.upperTime p)
    (hside : ∀ p, L.lowerCircle p = j →
      if left == L.isPositive p then L.upperTime p < L₁.upperTime (mate p)
      else L₁.upperTime (mate p) < L.upperTime p)
    (hnear : ∀ p q, L.lowerCircle p = j → L.upperCircle p = L.upperCircle q →
      L.upperTime q < L.upperTime p → L.upperTime q < L₁.upperTime (mate p))
    (hnear' : ∀ p q, L.lowerCircle p = j → L.upperCircle p = L.upperCircle q →
      L.upperTime p < L.upperTime q → L₁.upperTime (mate p) < L.upperTime q)
    (hmate : ∀ p q, L.lowerCircle p = j → L.lowerCircle q = j →
      L.upperCircle p = L.upperCircle q → L.upperTime p < L.upperTime q →
        L₁.upperTime (mate p) < L₁.upperTime (mate q))
    (htA : ∀ p, L.lowerCircle p ≠ c → L₁.lowerTime (old p) = L.lowerTime p)
    (hblock : ∀ p q, L.lowerCircle p = c → L.lowerCircle q = c → L.lowerTime p < L.lowerTime q →
      (θ ≤ L.lowerTime p ∨ L.lowerTime q < θ) →
        L₁.lowerTime (old p) < L₁.lowerTime (old q))
    (hfirst : ∀ p q, L.lowerCircle p = c → θ ≤ L.lowerTime p → L.lowerCircle q = j →
      L₁.lowerTime (old p) < L₁.lowerTime (mate q))
    (hlast : ∀ p q, L.lowerCircle p = c → L.lowerTime p < θ → L.lowerCircle q = j →
      L₁.lowerTime (mate q) < L₁.lowerTime (old p))
    (hwrap : ∀ p q, L.lowerCircle p = c → L.lowerCircle q = c → θ ≤ L.lowerTime p →
      L.lowerTime q < θ → L₁.lowerTime (old p) < L₁.lowerTime (old q))
    (hcopy : ∀ p q, L.lowerCircle p = j → L.lowerCircle q = j → L.lowerTime p < L.lowerTime q →
      L₁.lowerTime (mate p) < L₁.lowerTime (mate q))
    (hP : L.code.IsPlanarPair) (hP₁ : L₁.code.IsPlanarPair) :
    L₁.value E = L.value E := by
  classical
  set up := L.upperList with hup
  set lo := L.lowerList with hlo
  set u := (lo c).filter fun p => decide (θ ≤ L.lowerTime p) with hu
  set v := (lo c).filter fun p => !decide (θ ≤ L.lowerTime p) with hv
  set lo' := Function.update lo c (u ++ v) with hlo'
  have mem_up : ∀ {i p}, p ∈ up i ↔ L.upperCircle p = i := mem_circleList
  have mem_lo : ∀ {i p}, p ∈ lo i ↔ L.lowerCircle p = i := mem_circleList
  have hmu : ∀ {p}, p ∈ u ↔ L.lowerCircle p = c ∧ θ ≤ L.lowerTime p := fun {p} => by
    simp [hu, mem_lo]
  have hmv : ∀ {p}, p ∈ v ↔ L.lowerCircle p = c ∧ L.lowerTime p < θ := fun {p} => by
    simp [hv, mem_lo]
  have hvu : lo c = v ++ u := by
    refine (eq_circleList (fun p => ?_) (pairwise_append.2
      ⟨(pairwise_lowerList hL c).filter _, (pairwise_lowerList hL c).filter _,
        fun p hp q hq => (hmv.1 hp).2.trans_le (hmu.1 hq).2⟩)).symm
    rw [List.mem_append, hmu, hmv]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (lt_or_ge (L.lowerTime p) θ).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hrot : ∀ i, lo i ~r lo' i := fun i => by
    rcases eq_or_ne i c with rfl | hi
    · rw [hlo', Function.update_self, hvu]
      exact isRotated_append
    · rw [hlo', Function.update_of_ne hi]
  have mem_lo' : ∀ {i p}, p ∈ lo' i ↔ L.lowerCircle p = i := fun {i p} =>
    (hrot i).perm.mem_iff.symm.trans mem_lo
  have hP' : CrossingCode.IsPlanarPair ⟨up, lo', L.isPositive⟩ :=
    hP.of_isRotated L.isSimple_code (fun i => IsRotated.refl _) hrot rfl
  rw [show L.value E = E.value ⟨up, lo', L.isPositive⟩ from
    (E.value_isRotated L.code ⟨up, lo', L.isPositive⟩ L.isSimple_code (fun i => IsRotated.refl _)
      hrot rfl).symm]
  let up₁ : Fin g → List (Fin n₁) := fun i =>
    (up i).flatMap (withCopy old mate L.isPositive (lo' j) left)
  let lo₁ : Fin g' → List (Fin n₁) :=
    Function.update (fun i => (lo i).map old) c (u.map old ++ ((lo j).map mate ++ v.map old))
  have hmemj : ∀ {p}, p ∈ lo' j ↔ L.lowerCircle p = j := mem_lo'
  have hcases : ∀ q, (∃ p, old p = q) ∨ ∃ p, L.lowerCircle p = j ∧ mate p = q := fun q => by
    obtain ⟨x, rfl⟩ := hbij.2 q
    rcases x with p | ⟨p, hp⟩
    exacts [.inl ⟨p, rfl⟩, .inr ⟨p, hp, rfl⟩]
  have hcopymem : ∀ {p x}, x ∈ withCopy old mate L.isPositive (lo' j) left p ↔
      x = old p ∨ (L.lowerCircle p = j ∧ x = mate p) := fun {p x} => by
    by_cases hp : L.lowerCircle p = j <;>
      simp only [withCopy, hmemj, hp, if_true, if_false, true_and, false_and, or_false]
    · cases left == L.isPositive p <;> simp [or_comm]
    · simp
  have hcode : L₁.code = ⟨up₁, lo₁, L₁.isPositive⟩ := by
    refine code_eq ?_ ?_ ?_ ?_
    · intro i x
      simp only [up₁, List.mem_flatMap, mem_up, hcopymem]
      constructor
      · rintro ⟨p, rfl, rfl | ⟨hp, rfl⟩⟩
        exacts [hupper p, hupper' p hp]
      · intro hx
        rcases hcases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
        exacts [⟨p, (hupper p).symm.trans hx, .inl rfl⟩,
          ⟨p, (hupper' p hp).symm.trans hx, .inr ⟨hp, rfl⟩⟩]
    · intro i
      simp only [up₁, List.pairwise_flatMap]
      refine ⟨fun p _ => ?_, (pairwise_upperList hL i).imp_of_mem
          fun {p q} hp hq hpq x hx y hy => ?_⟩
      · by_cases hp : L.lowerCircle p = j
        · have := hside p hp
          cases h : left == L.isPositive p <;> simp [h] at this <;>
            simp [withCopy, hmemj, hp, h, htB, this]
        · simp [withCopy, hmemj, hp]
      · have hc : L.upperCircle p = L.upperCircle q := (mem_up.1 hp).trans (mem_up.1 hq).symm
        rcases hcopymem.1 hx with rfl | ⟨hpj, rfl⟩ <;> rcases hcopymem.1 hy with rfl | ⟨hqj, rfl⟩
        · rwa [htB, htB]
        · rw [htB]
          exact hnear q p hqj hc.symm hpq
        · rw [htB]
          exact hnear' p q hpj hc hpq
        · exact hmate p q hpj hqj hc hpq
    · intro i x
      rcases eq_or_ne i c with rfl | hi
      · simp only [lo₁, Function.update_self, List.mem_append, List.mem_map, hmu, hmv, mem_lo]
        constructor
        · rintro (⟨p, ⟨hp, -⟩, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, ⟨hp, -⟩, rfl⟩)
          exacts [(hlower p).trans hp, hlower' p hp, (hlower p).trans hp]
        · intro hx
          rcases hcases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
          · rcases le_or_gt θ (L.lowerTime p) with h | h
            exacts [.inl ⟨p, ⟨(hlower p).symm.trans hx, h⟩, rfl⟩,
              .inr (.inr ⟨p, ⟨(hlower p).symm.trans hx, h⟩, rfl⟩)]
          · exact .inr (.inl ⟨p, hp, rfl⟩)
      · simp only [lo₁, Function.update_of_ne hi, List.mem_map, mem_lo]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact (hlower p).trans hp
        · intro hx
          rcases hcases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
          exacts [⟨p, (hlower p).symm.trans hx, rfl⟩, absurd ((hlower' p hp).symm.trans hx).symm hi]
    · intro i
      rcases eq_or_ne i c with rfl | hi
      · simp only [lo₁, Function.update_self, pairwise_append, pairwise_map, List.mem_map,
          List.mem_append]
        refine ⟨((pairwise_lowerList hL _).filter _).imp_of_mem fun hp hq h => hblock _ _
          (hmu.1 hp).1 (hmu.1 hq).1 h (.inl (hmu.1 hp).2),
          ⟨(pairwise_lowerList hL j).imp_of_mem fun hp hq h =>
              hcopy _ _ (mem_lo.1 hp) (mem_lo.1 hq) h,
            ((pairwise_lowerList hL _).filter _).imp_of_mem fun hp hq h => hblock _ _
              (hmv.1 hp).1 (hmv.1 hq).1 h (.inr (hmv.1 hq).2), ?_⟩, ?_⟩
        · rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
          exact hlast p q (hmv.1 hp).1 (hmv.1 hp).2 (mem_lo.1 hq)
        · rintro _ ⟨p, hp, rfl⟩ _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
          exacts [hfirst p q (hmu.1 hp).1 (hmu.1 hp).2 (mem_lo.1 hq),
            hwrap p q (hmu.1 hp).1 (hmv.1 hq).1 (hmu.1 hp).2 (hmv.1 hq).2]
      · simp only [lo₁, Function.update_of_ne hi, pairwise_map]
        refine (pairwise_lowerList hL i).imp_of_mem fun {p q} hp hq h => ?_
        rwa [htA p (by rw [mem_lo.1 hp]; exact hi), htA q (by rw [mem_lo.1 hq]; exact hi)]
  rw [value, hcode]
  refine E.value_slideLower ⟨up, lo', L.isPositive⟩ ⟨up₁, lo₁, L₁.isPositive⟩
    ⟨fun i => nodup_circleList, fun i => ((hrot i).perm.nodup_iff).1 nodup_circleList,
      existsUnique_mem_upperList L,
      fun p => ⟨L.lowerCircle p, mem_lo'.2 rfl, fun i hi => (mem_lo'.1 hi).symm⟩⟩
    hP' (hcode ▸ hP₁)
    ⟨c, j, left, false, old, mate, u, v, hcj, ?_, by simp [hlo'], fun i => rfl, ?_,
      fun i hi => ?_, hs, fun p hp => (hs' p (hmemj.1 hp)).trans (Bool.xor_false _).symm⟩
  · convert hbij.comp
      ((Equiv.refl (Fin n)).sumCongr (Equiv.subtypeEquivRight fun p => hmemj)).bijective using 1
    ext (p | p) <;> rfl
  · simp [lo₁, hlo', Function.update_of_ne hcj.symm]
  · simp [lo₁, hlo', Function.update_of_ne hi]

end Canon.CodeValue.Layout

end
