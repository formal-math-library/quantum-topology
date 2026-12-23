import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CurveValue
import Mathlib.Data.List.Sort

/-!
# Layouts of crossings

A layout gives each crossing of two families of circles a position on either circle through it and
a sign. Sorting by position gives a crossing code; only the order of the positions on
each circle matters.

## Main definitions

* `Layout`: positions and signs of crossings;
* `Layout.upperList`, `Layout.lowerList`: the lists of the circles;
* `Layout.code`, `Layout.value`: its code and the value of that.
-/

noncomputable section

open Module List

namespace Canon.CodeValue

universe u

/-- The crossings that `c` puts on the circle `i`, sorted by `t`. -/
def circleList {n g : ℕ} (c : Fin n → Fin g) (t : Fin n → ℝ) (i : Fin g) : List (Fin n) :=
  ((List.finRange n).filter fun p => c p = i).mergeSort fun p q => decide (t p ≤ t q)

variable {n g g' : ℕ} {c : Fin n → Fin g} {t : Fin n → ℝ} {i : Fin g}

@[simp]
theorem mem_circleList {p : Fin n} : p ∈ circleList c t i ↔ c p = i := by
  simp [circleList, (List.mergeSort_perm _ _).mem_iff]

theorem nodup_circleList : (circleList c t i).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange n).filter _)

theorem pairwise_le_circleList : (circleList c t i).Pairwise fun p q => t p ≤ t q := by
  refine (List.pairwise_mergeSort (le := fun p q => decide (t p ≤ t q)) ?_ ?_ _).imp (by simp)
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at *
    exact hab.trans hbc
  · intro a b
    simpa using le_total (t a) (t b)

/-- A list with the members of a circle in increasing order is the list of the circle. -/
theorem eq_circleList {l : List (Fin n)} (hmem : ∀ p, p ∈ l ↔ c p = i)
    (hl : l.Pairwise fun p q => t p < t q) : l = circleList c t i := by
  have hnd : l.Nodup := hl.imp fun h h' => h.ne (congrArg t h')
  have hperm : l.Perm (circleList c t i) :=
    (List.perm_ext_iff_of_nodup hnd nodup_circleList).2 fun p => by simp [hmem]
  refine hperm.eq_of_pairwise (le := fun p q => t p ≤ t q) (fun p q hp hq hpq hqp => ?_)
    (hl.imp le_of_lt) pairwise_le_circleList
  exact List.inj_on_of_nodup_map (f := t) ((List.pairwise_map.2 hl).imp ne_of_lt) hp
    (hperm.mem_iff.2 hq) (le_antisymm hpq hqp)

/-- Positions in one period, changed by integers, give a rotated list. -/
theorem isRotated_circleList {t' : Fin n → ℝ}
    (hinj : ∀ p q, c p = i → c q = i → t p = t q → p = q)
    (ht : ∀ p q, c p = i → c q = i → |t p - t q| < 1)
    (ht' : ∀ p q, c p = i → c q = i → |t' p - t' q| < 1)
    (hk : ∀ p, ∃ k : ℤ, t' p = t p + k) : circleList c t i ~r circleList c t' i := by
  choose k hk using hk
  classical
  let high : Fin n → Prop := fun p => ∀ q, c q = i → k q ≤ k p
  set l := circleList c t i with hl
  set u := l.filter fun p => decide (high p) with hu
  set v := l.filter fun p => !decide (high p) with hv
  have hlt : l.Pairwise fun p q => t p < t q :=
    ((pairwise_le_circleList (c := c) (t := t) (i := i)).and
      (nodup_circleList (c := c) (t := t) (i := i))).imp_of_mem fun hp hq h =>
        h.1.lt_of_ne fun h' => h.2 (hinj _ _ (mem_circleList.1 hp) (mem_circleList.1 hq) h')
  have hnear : ∀ p q, c p = i → c q = i → k p ≤ k q + 1 := fun p q hp hq => by
    have h₁ := abs_lt.1 (ht p q hp hq)
    have h₂ := abs_lt.1 (ht' p q hp hq)
    rw [hk p, hk q] at h₂
    have : (k p : ℝ) - k q < 2 := by linarith
    have : k p - k q < 2 := by exact_mod_cast this
    omega
  have hlow : ∀ p q, c p = i → c q = i → ¬high p → ¬high q → k p = k q :=
      fun p q hp hq hp' hq' => by
    simp only [high, not_forall, not_le, exists_prop] at hp' hq'
    obtain ⟨r, hr, hpr⟩ := hp'
    obtain ⟨r', hr', hqr⟩ := hq'
    have := hnear r q hr hq
    have := hnear r' p hr' hp
    omega
  have hmix : ∀ p q, c p = i → c q = i → high p → ¬high q → t p < t q ∧ t' q < t' p := by
    intro p q hp hq hp' hq'
    simp only [high, not_forall, not_le, exists_prop] at hq'
    obtain ⟨r, hr, hqr⟩ := hq'
    have hd : (1 : ℝ) ≤ k p - k q := by
      have := hp' r hr
      exact_mod_cast (by omega : 1 ≤ k p - k q)
    have h₁ := abs_lt.1 (ht p q hp hq)
    have h₂ := abs_lt.1 (ht' p q hp hq)
    rw [hk p, hk q] at h₂ ⊢
    constructor <;> linarith
  have memu : ∀ {p}, p ∈ u → c p = i ∧ high p := fun {p} hp => by
    simpa [hu, hl] using hp
  have memv : ∀ {p}, p ∈ v → c p = i ∧ ¬high p := fun {p} hp => by
    simpa [hv, hl] using hp
  have huv : u ++ v = l := eq_circleList (fun p => by
      by_cases h : high p <;> simp [hu, hv, hl, h]) (pairwise_append.2 ⟨hlt.filter _, hlt.filter _,
      fun p hp q hq => (hmix p q (memu hp).1 (memv hq).1 (memu hp).2 (memv hq).2).1⟩)
  have hvu : v ++ u = circleList c t' i := eq_circleList (fun p => by
      by_cases h : high p <;> simp [hu, hv, hl, h]) (pairwise_append.2 ⟨
      (hlt.filter _).imp_of_mem fun {p q} hp hq h => by
        rw [hk, hk, hlow p q (memv hp).1 (memv hq).1 (memv hp).2 (memv hq).2]
        linarith,
      (hlt.filter _).imp_of_mem fun {p q} hp hq h => by
        rw [hk, hk, le_antisymm ((memu hq).2 p (memu hp).1) ((memu hp).2 q (memu hq).1)]
        linarith,
      fun p hp q hq => (hmix q p (memu hq).1 (memv hp).1 (memu hq).2 (memv hp).2).2⟩)
  rw [← huv, ← hvu]
  exact isRotated_append

/-- The positions and signs of `n` crossings of `g` upper and `g'` lower circles. -/
structure Layout (g g' n : ℕ) where
  /-- The upper circle of a crossing. -/
  upperCircle : Fin n → Fin g
  /-- The lower circle of a crossing. -/
  lowerCircle : Fin n → Fin g'
  /-- The position on the upper circle. -/
  upperTime : Fin n → ℝ
  /-- The position on the lower circle. -/
  lowerTime : Fin n → ℝ
  /-- The sign. -/
  isPositive : Fin n → Bool

namespace Layout

variable (L : Layout g g' n)

/-- Two crossings on one circle have different positions. -/
def IsSimple : Prop :=
  (∀ p q, L.upperCircle p = L.upperCircle q → L.upperTime p = L.upperTime q → p = q) ∧
    ∀ p q, L.lowerCircle p = L.lowerCircle q → L.lowerTime p = L.lowerTime q → p = q

/-- The list of an upper circle. -/
def upperList : Fin g → List (Fin n) := circleList L.upperCircle L.upperTime

/-- The list of a lower circle. -/
def lowerList : Fin g' → List (Fin n) := circleList L.lowerCircle L.lowerTime

variable {L}

theorem pairwise_upperList (hL : L.IsSimple) (i : Fin g) :
    (L.upperList i).Pairwise fun p q => L.upperTime p < L.upperTime q := by
  refine ((pairwise_le_circleList (c := L.upperCircle) (t := L.upperTime) (i := i)).and
    (nodup_circleList (c := L.upperCircle) (t := L.upperTime) (i := i))).imp_of_mem ?_
  intro p q hp hq h
  exact h.1.lt_of_ne fun h' =>
    h.2 (hL.1 p q ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h')

theorem pairwise_lowerList (hL : L.IsSimple) (j : Fin g') :
    (L.lowerList j).Pairwise fun p q => L.lowerTime p < L.lowerTime q := by
  refine ((pairwise_le_circleList (c := L.lowerCircle) (t := L.lowerTime) (i := j)).and
    (nodup_circleList (c := L.lowerCircle) (t := L.lowerTime) (i := j))).imp_of_mem ?_
  intro p q hp hq h
  exact h.1.lt_of_ne fun h' =>
    h.2 (hL.2 p q ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h')

variable (L)

/-- The code of a layout. -/
def code : CrossingCode g g' n :=
  ⟨L.upperList, L.lowerList, L.isPositive⟩

theorem isSimple_code : L.code.IsSimple where
  nodup_upper _ := nodup_circleList
  nodup_lower _ := nodup_circleList
  existsUnique_upper p :=
    ⟨L.upperCircle p, mem_circleList.2 rfl, fun _ hi => (mem_circleList.1 hi).symm⟩
  existsUnique_lower p :=
    ⟨L.lowerCircle p, mem_circleList.2 rfl, fun _ hi => (mem_circleList.1 hi).symm⟩

variable {k : Type u} [Field k] (E : CodeValue k)

/-- The value of a layout. -/
def value : k :=
  E.value L.code

variable {L} {E}

/-- The code of a layout consists of any lists that follow it. -/
theorem code_eq {upper : Fin g → List (Fin n)} {lower : Fin g' → List (Fin n)}
    (hu : ∀ i p, p ∈ upper i ↔ L.upperCircle p = i)
    (hut : ∀ i, (upper i).Pairwise fun p q => L.upperTime p < L.upperTime q)
    (hl : ∀ j p, p ∈ lower j ↔ L.lowerCircle p = j)
    (hlt : ∀ j, (lower j).Pairwise fun p q => L.lowerTime p < L.lowerTime q) :
    L.code = ⟨upper, lower, L.isPositive⟩ := by
  rw [code, show L.upperList = upper from funext fun i => (eq_circleList (hu i) (hut i)).symm,
    show L.lowerList = lower from funext fun j => (eq_circleList (hl j) (hlt j)).symm]

/-- Layouts with the same circles, the same order on each and the same signs have one value. -/
theorem value_congr (hL : L.IsSimple) {L' : Layout g g' n}
    (hu : L'.upperCircle = L.upperCircle) (hl : L'.lowerCircle = L.lowerCircle)
    (hs : L'.isPositive = L.isPositive)
    (hut : ∀ p q, L.upperCircle p = L.upperCircle q → L.upperTime p < L.upperTime q →
      L'.upperTime p < L'.upperTime q)
    (hlt : ∀ p q, L.lowerCircle p = L.lowerCircle q → L.lowerTime p < L.lowerTime q →
      L'.lowerTime p < L'.lowerTime q) : L'.value E = L.value E := by
  rw [value, code_eq (L := L') (upper := L.upperList) (lower := L.lowerList)
    (fun i p => by simp [upperList, hu])
    (fun i => (pairwise_upperList hL i).imp_of_mem fun hp hq h =>
      hut _ _ ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h)
    (fun j p => by simp [lowerList, hl])
    (fun j => (pairwise_lowerList hL j).imp_of_mem fun hp hq h =>
      hlt _ _ ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h), hs]
  rfl

/-- The crossings taken along `e`. -/
def comap {m : ℕ} (L : Layout g g' n) (e : Fin m → Fin n) : Layout g g' m where
  upperCircle := L.upperCircle ∘ e
  lowerCircle := L.lowerCircle ∘ e
  upperTime := L.upperTime ∘ e
  lowerTime := L.lowerTime ∘ e
  isPositive := L.isPositive ∘ e

theorem IsSimple.comap {m : ℕ} {e : Fin m → Fin n} (hL : L.IsSimple) (he : Function.Injective e) :
    (L.comap e).IsSimple :=
  ⟨fun _ _ h h' => he (hL.1 _ _ h h'), fun _ _ h h' => he (hL.2 _ _ h h')⟩

end Layout

end Canon.CodeValue

end
