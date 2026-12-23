import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Rotate
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.ReverseLower
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideLower

/-!
# The value of a code does not see slides of lower circles

Reversing the two circles and moving the starting point of the slid one brings every slide to one
over the left side in the same direction at the end of the list, which keeps every term.

## Main results

* `Canon.CrossingCode.categoryValue_slideLower`: a lower circle slid over another.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

variable {g g' n n₁ : ℕ}

/-- Reversing a lower circle exchanges its two sides, so it keeps the code planar. -/
theorem IsPlanar.reverseLower {c : CrossingCode g g' n} (h : c.IsPlanar) (hc : c.IsSimple)
    (j₀ : Fin g') : (c.reverseLower j₀).IsPlanar := by
  refine StringNet.PlanarWords.IsPlanar.perm h (List.Perm.flatMap_left _ fun j _ => ?_)
  rw [(hc.words_reverseLower j₀ j true).1, (hc.words_reverseLower j₀ j false).1]
  by_cases hj : j = j₀ <;> simp [hj, List.Perm.swap]

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} [Fintype ι] (J : ι → C) {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

/-- A slide in normal form keeps the value. -/
theorem SlideData.categoryValue_eq (d : SlideData c c₁) (h : c.IsSimple) (hc : c.IsPlanar)
    (h₁ : c₁.IsPlanar) : c₁.categoryValue k J = c.categoryValue k J := by
  have hs := d.isSlide.isSimple h
  rw [h.categoryValue_eq k J, hs.categoryValue_eq k J]
  refine Finset.sum_congr rfl fun col _ => congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => ?_) ?_
  · have : c₁.upper i = [] ↔ c.upper i = [] := by
      rw [d.upper_eq, List.flatMap_eq_nil_iff]
      refine ⟨fun hp => List.eq_nil_iff_forall_not_mem.2 fun p hmem => ?_,
        fun e p hmem => by simp [e] at hmem⟩
      by_cases hj : p ∈ c.lower d.over <;> cases hb : c.isPositive p <;>
        simpa [withCopy, hj, hb] using hp p hmem
    simp [this]
  · have key : ∀ {F F' : Fin n → C} (hF : ∀ p, F (c.nextUpper p) = F p)
        (hF' : ∀ p, F' (c.nextUpper p) = F' p), F = F' →
        c.colouredTerm k hF = c.colouredTerm k hF' := by
      rintro F _ hF hF' rfl
      rfl
    refine (d.colouredTerm_eq k h (hs.segmentColour_nextUpper J col) hc h₁).trans
      (key _ _ (funext fun p => ?_))
    simp only [Function.comp_apply, IsSimple.segmentColour]
    rw [hs.upperCircle_eq_iff.2 (d.long_mem_upper p (h.upperCircle_eq_iff.1 rfl))]

/-- A slide over the left side in the direction of the circle keeps the value. -/
theorem categoryValue_slideLower_left {r j : Fin g'} {old mate : Fin n → Fin n₁}
    {u v : List (Fin n)} (h : c.IsSimple) (hc : c.IsPlanar) (h₁ : c₁.IsPlanar) (hrj : r ≠ j)
    (hbij : Function.Bijective (Sum.elim old fun p : {p // p ∈ c.lower j} => mate p))
    (hr : c.lower r = u ++ v)
    (hu : ∀ i, c₁.upper i =
      (c.upper i).flatMap (withCopy old mate c.isPositive (c.lower j) true))
    (hlr : c₁.lower r = u.map old ++ ((c.lower j).map mate ++ v.map old))
    (hl : ∀ i, i ≠ r → c₁.lower i = (c.lower i).map old)
    (hold : ∀ p, c₁.isPositive (old p) = c.isPositive p)
    (hmate : ∀ p ∈ c.lower j, c₁.isPositive (mate p) = c.isPositive p) :
    c₁.categoryValue k J = c.categoryValue k J := by
  have hs₁ : c₁.IsSimple := IsSlide.isSimple (c := c) ⟨r, j, true, false, old, mate, u, v, hrj,
    hbij, hr, hu, by simpa using hlr, hl, hold, fun p hp => by simpa using hmate p hp⟩ h
  let c' : CrossingCode g g' n := { c with lower := Function.update c.lower r (v ++ u) }
  let c₁' : CrossingCode g g' n₁ := { c₁ with
    lower := Function.update c₁.lower r ((v ++ u).map old ++ (c.lower j).map mate) }
  have el : ∀ i, c.lower i ~r c'.lower i := fun i => by
    rcases eq_or_ne i r with rfl | hi
    · simpa [c', hr] using List.isRotated_append
    · simp [c', hi, List.IsRotated.refl]
  have el₁ : ∀ i, c₁.lower i ~r c₁'.lower i := fun i => by
    rcases eq_or_ne i r with rfl | hi
    · simpa [c₁', hlr] using
        List.isRotated_append (l := u.map old ++ (c.lower j).map mate) (l' := v.map old)
    · simp [c₁', hi, List.IsRotated.refl]
  have h' : c'.IsSimple := h.of_isRotated (.refl _) (.refl _) (.refl _)
    (fun i => by simp [c', List.IsRotated.refl]) fun i => by simpa using el i
  have e : c'.categoryValue k J = c.categoryValue k J :=
    categoryValue_eq_of_isRotated k J h (.refl _) (.refl _) (.refl _)
        (fun i => by simp [c', List.IsRotated.refl])
      (fun i => by simpa using el i) fun p => rfl
  have e₁ : c₁'.categoryValue k J = c₁.categoryValue k J :=
    categoryValue_eq_of_isRotated k J hs₁ (.refl _) (.refl _) (.refl _)
        (fun i => by simp [c₁', List.IsRotated.refl])
      (fun i => by simpa using el₁ i) fun p => rfl
  have hj' : c'.lower j = c.lower j := by simp [c', hrj.symm]
  let d : SlideData c' c₁' :=
    { slid := r
      over := j
      old := old
      mate := mate
      slid_ne_over := hrj
      bijective := by rw [hj']; exact hbij
      upper_eq := fun i => by rw [hj']; exact hu i
      lower_slid := by simp [c₁', c', hrj.symm]
      lower_of_ne := fun i hi => by simp [c₁', c', hi, hl i hi]
      isPositive_old := hold
      isPositive_mate := fun p hp => hmate p (hj' ▸ hp) }
  rw [← e, ← e₁]
  exact d.categoryValue_eq k J h' (hc.of_isRotated h (fun i => .refl _) el rfl)
    (h₁.of_isRotated hs₁ (fun i => .refl _) el₁ rfl)

/-- Sliding a lower circle over another does not change the value. -/
theorem categoryValue_slideLower (h : c.IsSimple) (hc : c.IsPlanar) (h₁ : c₁.IsPlanar)
    (hs : c.IsSlide c₁) : c₁.categoryValue k J = c.categoryValue k J := by
  have hsimple := hs.isSimple h
  obtain ⟨r, j, left, rev, old, mate, u, v, hrj, hbij, hr, hu, hlr, hl, hold, hmate⟩ := hs
  -- slides over the left side, in either direction
  have key : ∀ {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} (rev : Bool)
      (u v : List (Fin n)), c.IsSimple → c₁.IsSimple → c.IsPlanar → c₁.IsPlanar →
      Function.Bijective (Sum.elim old fun p : {p // p ∈ c.lower j} => mate p) →
      c.lower r = u ++ v →
      (∀ i, c₁.upper i =
        (c.upper i).flatMap (withCopy old mate c.isPositive (c.lower j) true)) →
      c₁.lower r = u.map old ++
        ((bif rev then (c.lower j).reverse else c.lower j).map mate ++ v.map old) →
      (∀ i, i ≠ r → c₁.lower i = (c.lower i).map old) →
      (∀ p, c₁.isPositive (old p) = c.isPositive p) →
      (∀ p ∈ c.lower j, c₁.isPositive (mate p) = (c.isPositive p ^^ rev)) →
      c₁.categoryValue k J = c.categoryValue k J := by
    intro c c₁ rev u v h hs₁ hc h₁ hbij hr hu hlr hl hold hmate
    cases rev
    · exact categoryValue_slideLower_left k J h hc h₁ hrj hbij hr hu (by simpa using hlr) hl hold
        fun p hp => by simpa using hmate p hp
    have hinj : ∀ {p q}, old p = old q → p = q := fun e => Sum.inl_injective (hbij.1 e)
    have hne : ∀ p {q}, q ∈ c.lower j → old p ≠ mate q := fun p q hq e =>
      Sum.inl_ne_inr (hbij.1 (a₁ := .inl p) (a₂ := .inr ⟨q, hq⟩) e)
    have hnot : ∀ p ∈ c.lower j, p ∉ c.lower r := fun p hp hp' =>
      hrj ((h.existsUnique_lower p).unique hp' hp)
    have hold' : ∀ p, old p ∈ c₁.lower r ↔ p ∈ c.lower r := fun p => by
      simp only [hlr, hr, List.mem_append, List.mem_map, cond_true, List.mem_reverse]
      refine ⟨?_, fun h => h.elim (fun h => .inl ⟨p, h, rfl⟩) fun h => .inr (.inr ⟨p, h, rfl⟩)⟩
      rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩ | ⟨q, hq, e⟩)
      exacts [.inl (hinj e ▸ hq), (hne p hq e.symm).elim, .inr (hinj e ▸ hq)]
    have hmate' : ∀ p ∈ c.lower j, mate p ∈ c₁.lower r := fun p hp => by
      simpa [hlr] using Or.inr (Or.inl ⟨p, hp, rfl⟩)
    rw [← categoryValue_reverseLower k J h r, ← categoryValue_reverseLower k J hs₁ r]
    have hj : (c.reverseLower r).lower j = c.lower j := by
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hrj.symm]
    refine categoryValue_slideLower_left k J (h.reverseLower r) (hc.reverseLower h r)
      (h₁.reverseLower hs₁ r) hrj (u := v.reverse) (v := u.reverse) (by rw [hj]; exact hbij) ?_
      (fun i => ?_) ?_ (fun i hi => ?_) (fun p => ?_) fun p hp => ?_
    · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hr]
    · rw [hj]
      show c₁.upper i = _
      rw [hu i]
      refine List.flatMap_congr fun p _ => ?_
      by_cases hp : p ∈ c.lower j
      · simp [withCopy, hp, CrossingCode.reverseLower, CrossingCode.swap,
          CrossingCode.reverseUpper, hnot p hp]
      · simp [withCopy, hp]
    · rw [hj]
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hlr,
        List.map_reverse]
    · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hi, hl i hi]
    · by_cases hp : p ∈ c.lower r <;>
        simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hold, hold',
          hp]
    · rw [hj] at hp
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hmate p hp,
        hmate' p hp, hnot p hp]
  cases left
  swap
  · exact key rev u v h hsimple hc h₁ hbij hr hu hlr hl hold hmate
  -- the right side is the left side of the reversed circle
  have hinj : ∀ {p q}, old p = old q → p = q := fun e => Sum.inl_injective (hbij.1 e)
  have hold' : ∀ p, old p ∈ c₁.lower j ↔ p ∈ c.lower j := fun p => by
    simp only [hl j hrj.symm, List.mem_map]
    exact ⟨fun ⟨q, hq, e⟩ => hinj e ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  have hmate' : ∀ p ∈ c.lower j, mate p ∉ c₁.lower j := fun p hp hm => by
    rw [hl j hrj.symm, List.mem_map] at hm
    obtain ⟨q, -, e⟩ := hm
    exact Sum.inl_ne_inr (hbij.1 (a₁ := .inl q) (a₂ := .inr ⟨p, hp⟩) e)
  rw [← categoryValue_reverseLower k J h j, ← categoryValue_reverseLower k J hsimple j]
  have hj : (c.reverseLower j).lower j = (c.lower j).reverse := by
    simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper]
  refine key (!rev) u v (h.reverseLower j) (hsimple.reverseLower j) (hc.reverseLower h j)
    (h₁.reverseLower hsimple j) ?_ ?_ (fun i => ?_) ?_ (fun i hi => ?_) (fun p => ?_) fun p hp => ?_
  · rw [hj]
    convert hbij.comp (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun p => List.mem_reverse (as := c.lower j))).bijective using 1
    funext x
    rcases x with x | x <;> rfl
  · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hr, hrj]
  · rw [hj]
    show c₁.upper i = _
    rw [hu i]
    refine List.flatMap_congr fun p _ => ?_
    by_cases hp : p ∈ c.lower j
    · cases hb : c.isPositive p <;>
        simp [withCopy, hp, hb, CrossingCode.reverseLower, CrossingCode.swap,
          CrossingCode.reverseUpper]
    · simp [withCopy, hp]
  · rw [hj]
    cases rev <;>
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hlr, hrj]
  · rcases eq_or_ne i j with rfl | hij
    · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hl i hi,
        List.map_reverse]
    · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hl i hi, hij]
  · by_cases hp : p ∈ c.lower j <;>
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper,
          hold, hold', hp]
  · rw [hj, List.mem_reverse] at hp
    cases rev <;>
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hmate p hp,
        hmate' p hp, hp]

end Canon.CrossingCode
