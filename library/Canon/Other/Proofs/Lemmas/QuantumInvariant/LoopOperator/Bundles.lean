import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopCrossings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# The strands of the loop word in bundles

The strands are numbered hole by hole, so they are the pairs of a hole and a number within it.
The crossings seen by the strands are written in these pairs; they keep their form when the
bundles shrink to sublists.
-/

noncomputable section

namespace Canon.LoopOperator

variable {g k : ℕ}

/-- The strands, by hole and number. -/
abbrev BundleStrand (n : Fin g → ℕ) : Type := (e : Fin g) × Fin (n e)

/-- The labels of the strands of the holes before a hole. -/
def bundlesBelow {α : Type*} (bundle : Fin g → List α) (j : ℕ) : List α :=
  ((List.finRange g).take j).flatMap bundle

variable (S : Fin k → Finset (Fin g)) {σ : Type*}

/-- Whether a label is a loop that passes beyond a hole, for any kind of strands. -/
def passesBeyond (e : Fin g) : Fin k ⊕ σ → Bool
  | .inl a => decide (e ∈ S a)
  | .inr _ => false

/-- The crossings at a hole for given bundles. -/
def bundleCrossings (bundle : Fin g → List σ) (e : Fin g) :
    List ((Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool) :=
  riseCrossings (passesBeyond S e) ((bundlesBelow bundle e).map Sum.inr)
      ((List.finRange k).map Sum.inl) ++
    ((bundle e).map Sum.inr).flatMap (fun h => (((List.finRange k).map Sum.inl).filter
      (passesBeyond S e)).reverse.map fun a => (a, h, true)) ++
    returnCrossings (passesBeyond S e) ((bundlesBelow bundle e ++ bundle e).map Sum.inr)
      ((List.finRange k).map Sum.inl)

/-- The crossings of all holes. -/
def allCrossings (bundle : Fin g → List σ) : List ((Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool) :=
  (List.finRange g).flatMap (bundleCrossings S bundle)

/-- The pairs of a rise of an image. -/
theorem riseCrossings_map {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hpq : ∀ x, q (f x) = p x) (B : List α) : ∀ v : List α,
    riseCrossings q (B.map f) (v.map f) =
      (riseCrossings p B v).map fun x => (f x.1, f x.2.1, x.2.2)
  | [] => rfl
  | a :: v => by
    rcases h : p a <;>
      simp [riseCrossings, riseCrossings_map f p q hpq B v, hpq, h, List.filter_map,
        Function.comp_def]

/-- The pairs of a return of an image. -/
theorem returnCrossings_map {α β : Type*} (f : α → β) (p : α → Bool) (q : β → Bool)
    (hpq : ∀ x, q (f x) = p x) (B : List α) : ∀ v : List α,
    returnCrossings q (B.map f) (v.map f) =
      (returnCrossings p B v).map fun x => (f x.1, f x.2.1, x.2.2)
  | [] => rfl
  | a :: v => by
    rcases h : p a <;>
      simp [returnCrossings, returnCrossings_map f p q hpq B v, hpq, h, List.filter_map,
        Function.comp_def]

/-- The crossings for renamed bundles. -/
theorem allCrossings_map {τ : Type*} (f : σ → τ) (bundle : Fin g → List σ) :
    allCrossings S (fun e => (bundle e).map f) =
      (allCrossings S bundle).map fun x => (x.1.map id f, x.2.1.map id f, x.2.2) := by
  rw [allCrossings, allCrossings, List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  have hp : ∀ x : Fin k ⊕ σ, passesBeyond S e (x.map id f) = passesBeyond S e x := fun x => by
    cases x <;> rfl
  have hl : (List.finRange k).map (Sum.inl : Fin k → Fin k ⊕ τ) =
      ((List.finRange k).map Sum.inl).map (Sum.map (id : Fin k → Fin k) f) := by
    simp [List.map_map, Function.comp_def]
  have hb : ∀ l : List σ, (l.map f).map (Sum.inr : τ → Fin k ⊕ τ) =
      (l.map Sum.inr).map (Sum.map (id : Fin k → Fin k) f) := fun l => by
    simp [List.map_map, Function.comp_def]
  have hbel : bundlesBelow (fun e => (bundle e).map f) e = (bundlesBelow bundle e).map f := by
    simp [bundlesBelow, List.map_flatMap]
  rw [bundleCrossings, bundleCrossings, hbel, ← List.map_append]
  simp only [hb]
  rw [hl, riseCrossings_map _ _ _ hp, returnCrossings_map _ _ _ hp, List.filter_map]
  simp [List.flatMap_map, List.map_flatMap, List.map_map, List.map_reverse, Function.comp_def, hp]

/-- Keeping the pairs all of whose strands satisfy `keep`. -/
def keepCrossings (keep : σ → Bool) (l : List ((Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool)) :
    List ((Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool) :=
  l.filter fun x => (Sum.elim (fun _ => true) keep x.1) && (Sum.elim (fun _ => true) keep x.2.1)

/-- The crossings of the shrunk bundles are the kept ones. -/
theorem allCrossings_filter (keep : σ → Bool) (bundle : Fin g → List σ) :
    allCrossings S (fun e => (bundle e).filter keep) =
      keepCrossings keep (allCrossings S bundle) := by
  rw [allCrossings, allCrossings, keepCrossings, List.filter_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  set P : Fin k ⊕ σ → Bool := Sum.elim (fun _ => true) keep with hP
  have hbel : bundlesBelow (fun e => (bundle e).filter keep) e =
      (bundlesBelow bundle e).filter keep := by
    simp [bundlesBelow, List.filter_flatMap]
  have hm : ∀ l : List σ, (l.filter keep).map (Sum.inr : σ → Fin k ⊕ σ) =
      (l.map Sum.inr).filter P := fun l => by
    simp [List.filter_map, hP, Function.comp_def]
  have hrise : ∀ (B : List (Fin k ⊕ σ)) (v : List (Fin k ⊕ σ)), (∀ a ∈ v, P a) →
      riseCrossings (passesBeyond S e) (B.filter P) v =
        (riseCrossings (passesBeyond S e) B v).filter fun x => P x.1 && P x.2.1 := by
    intro B v
    induction v with
    | nil => simp [riseCrossings]
    | cons a v ih =>
      intro hv
      have ha := hv a (by simp)
      have hv' : ∀ x ∈ v.filter (fun y => !passesBeyond S e y), P x := fun x hx =>
        hv x (by simp [(List.mem_filter.1 hx).1])
      rcases h : passesBeyond S e a <;>
        simp [riseCrossings, ih (fun x hx => hv x (by simp [hx])), h, List.filter_map,
          Function.comp_def, ha, List.filter_eq_self.2 hv']
  have hret : ∀ (B : List (Fin k ⊕ σ)) (v : List (Fin k ⊕ σ)), (∀ a ∈ v, P a) →
      returnCrossings (passesBeyond S e) (B.filter P) v =
        (returnCrossings (passesBeyond S e) B v).filter fun x => P x.1 && P x.2.1 := by
    intro B v
    induction v with
    | nil => simp [returnCrossings]
    | cons a v ih =>
      intro hv
      have ha := hv a (by simp)
      have hv' : ∀ x ∈ v.filter (fun y => !passesBeyond S e y), P x := fun x hx =>
        hv x (by simp [(List.mem_filter.1 hx).1])
      rcases h : passesBeyond S e a <;>
        simp [returnCrossings, ih (fun x hx => hv x (by simp [hx])), h, List.filter_map,
          Function.comp_def, ha, List.filter_eq_self.2 hv', List.filter_reverse]
  have hl : ∀ a ∈ ((List.finRange k).map Sum.inl : List (Fin k ⊕ σ)), P a := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    rfl
  simp only [bundleCrossings, List.filter_append]
  rw [hbel, ← List.filter_append, hm, hm, hm, hrise _ _ hl, hret _ _ hl]
  congr 1
  congr 1
  induction (bundle e).map (Sum.inr : σ → Fin k ⊕ σ) with
  | nil => rfl
  | cons h t ih =>
    have hT : ∀ a ∈ (((List.finRange k).map (Sum.inl : Fin k → Fin k ⊕ σ)).filter
        (passesBeyond S e)).reverse, P a := fun a ha =>
      hl a (List.mem_filter.1 (List.mem_reverse.1 ha)).1
    rcases hh : P h
    · have h0 : ∀ T : List (Fin k ⊕ σ),
          (T.map fun a => (a, h, true)).filter (fun x => P x.1 && P x.2.1) = [] := fun T => by
        refine List.filter_eq_nil_iff.2 fun x hx => ?_
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        simp [hh]
      rw [List.filter_cons_of_neg (by simp [hh]), List.flatMap_cons, List.filter_append, h0, ih,
        List.nil_append]
    · have h1 : ∀ T : List (Fin k ⊕ σ), (∀ a ∈ T, P a) →
          (T.map fun a => (a, h, true)).filter (fun x => P x.1 && P x.2.1) =
            T.map fun a => (a, h, true) := fun T hT => by
        refine List.filter_eq_self.2 fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        simp [hh, hT a ha]
      rw [List.filter_cons_of_pos hh, List.flatMap_cons, List.flatMap_cons, List.filter_append,
        h1 _ hT, ih]

variable (n : Fin g → ℕ)

/-- The number of a strand. -/
def strandNumber : BundleStrand n ≃ Fin (∑ i, n i) := finSigmaFinEquiv

/-- The number of a strand is its number in the hole plus those before. -/
theorem strandNumber_val (x : BundleStrand n) :
    (strandNumber n x : ℕ) = strandsBefore n x.1 + x.2 := by
  rw [strandNumber, finSigmaFinEquiv_apply, strandsBefore]
  congr 1
  refine Finset.sum_nbij (fun i => Fin.castLE x.1.2.le i) (fun i _ => Finset.mem_Iio.2 i.2)
    (fun i _ j _ h => Fin.castLE_injective _ h) (fun j hj => ?_) fun _ _ => rfl
  have hj' : j < x.1 := Finset.mem_Iio.1 (Finset.mem_coe.1 hj)
  exact ⟨⟨j, hj'⟩, Finset.mem_univ _, rfl⟩

/-- The strands of one hole. -/
def bundleList (e : Fin g) : List (BundleStrand n) := (List.finRange (n e)).map fun i => ⟨e, i⟩

/-- The strands of a hole, in numbers. -/
theorem map_bundleList (e : Fin g) :
    (bundleList n e).map (fun x => (Sum.inr (strandNumber n x) : Fin k ⊕ Fin (∑ i, n i))) =
      strandsBetween n (strandsBefore n e) (strandsBefore n e + n e) := by
  have := strandsBefore_add_le n e
  refine List.ext_getElem (by simp [bundleList, strandsBetween]; omega) fun i h _ => ?_
  simp only [bundleList, List.length_map, List.length_finRange] at h
  simp [bundleList, strandsBetween, Fin.ext_iff, strandNumber_val]

/-- The strands before a hole, in numbers. -/
theorem map_bundlesBelow : ∀ e : Fin g,
    (bundlesBelow (bundleList n) e).map
        (fun x => (Sum.inr (strandNumber n x) : Fin k ⊕ Fin (∑ i, n i))) =
      strandsBetween n 0 (strandsBefore n e)
  | ⟨0, h⟩ => by simp [bundlesBelow, strandsBetween, strandsBefore, Fin.lt_def]
  | ⟨j + 1, h⟩ => by
    have ih := map_bundlesBelow ⟨j, by omega⟩
    have hb : strandsBefore n ⟨j + 1, h⟩ =
        strandsBefore n ⟨j, by omega⟩ + n ⟨j, by omega⟩ := by
      rw [strandsBefore, strandsBefore, Nat.add_comm (∑ i ∈ _, n i),
        ← Finset.sum_insert (s := Finset.Iio (⟨j, by omega⟩ : Fin g)) (by simp)]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hb, bundlesBelow, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.getElem_finRange]
    rw [show ((List.finRange g).take j).flatMap (bundleList n) = bundlesBelow (bundleList n) j
      from rfl, ih]
    erw [map_bundleList n ⟨j, by omega⟩]
    simp [strandsBetween, ← List.take_add]

/-- The crossings of the loop word in bundle labels. -/
theorem strandCrossings_loopLevels_bundles :
    (strandCrossings (n := (∑ i, n i) + k) 1 (revLevels ((∑ i, n i) + k) (loopLevels S n))).map
        (fun q => (slotEquiv _ k q.1, slotEquiv _ k q.2.1, q.2.2)) =
      (allCrossings S (bundleList n)).map
        fun x => (x.1.map id (strandNumber n), x.2.1.map id (strandNumber n), x.2.2) := by
  rw [(strandCrossings_loopLevels S n).1, ← allCrossings_map, allCrossings]
  refine List.flatMap_congr fun e _ => ?_
  have hp : (passesBeyond S e : Fin k ⊕ Fin (∑ i, n i) → Bool) = passesHole S n e :=
    funext fun x => by cases x <;> rfl
  have h1 := map_bundleList (k := k) n e
  have h2 := map_bundlesBelow (k := k) n e
  rw [bundleCrossings, holeCrossings, loopLabels, hp]
  have hb : ((bundleList n e).map (strandNumber n)).map Sum.inr =
      strandsBetween (k := k) n (strandsBefore n e) (strandsBefore n e + n e) := by
    rw [List.map_map]; exact h1
  have hbel : (bundlesBelow (fun e => (bundleList n e).map (strandNumber n)) e).map Sum.inr =
      strandsBetween (k := k) n 0 (strandsBefore n e) := by
    rw [show bundlesBelow (fun e => (bundleList n e).map (strandNumber n)) e =
      (bundlesBelow (bundleList n) e).map (strandNumber n) by
        simp [bundlesBelow, List.map_flatMap], List.map_map]
    exact h2
  rw [List.map_append, hb, hbel]
  congr 2
  simp [strandsBetween, ← List.take_add]

/-- Each crossing joins two labels of which one is a loop. -/
theorem isLeft_of_mem_allCrossings (bundle : Fin g → List σ) :
    ∀ x ∈ allCrossings S bundle, x.1.isLeft ∨ x.2.1.isLeft := by
  intro x hx
  obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
  have hrise : ∀ (B v : List (Fin k ⊕ σ)), (∀ a ∈ v, a.isLeft) →
      ∀ y ∈ riseCrossings (passesBeyond S e) B v, y.1.isLeft := by
    intro B v
    induction v with
    | nil => simp [riseCrossings]
    | cons a v ih =>
      intro hv y hy
      rcases List.mem_append.1 hy with h | h
      · exact ih (fun z hz => hv z (by simp [hz])) y h
      · split at h
        · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h; exact hv a (by simp)
        · simp at h
  have hret : ∀ (B v : List (Fin k ⊕ σ)), (∀ a ∈ v, a.isLeft) →
      ∀ y ∈ returnCrossings (passesBeyond S e) B v, y.2.1.isLeft := by
    intro B v
    induction v with
    | nil => simp [returnCrossings]
    | cons a v ih =>
      intro hv y hy
      rcases List.mem_append.1 hy with h | h
      · split at h
        · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h; exact hv a (by simp)
        · simp at h
      · exact ih (fun z hz => hv z (by simp [hz])) y h
  have hl : ∀ a ∈ ((List.finRange k).map Sum.inl : List (Fin k ⊕ σ)), a.isLeft := by simp
  simp only [bundleCrossings, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (h | ⟨s, -, h⟩) | h
  · exact .inl (hrise _ _ hl x h)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact .inl (hl a (List.mem_filter.1 (List.mem_reverse.1 ha)).1)
  · exact .inr (hret _ _ hl x h)

end Canon.LoopOperator
