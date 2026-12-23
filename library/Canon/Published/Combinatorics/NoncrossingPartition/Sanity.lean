/-
Tests for the lattice of noncrossing partitions.
-/
import Canon.Published.Combinatorics.NoncrossingPartition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Cover
import Mathlib.Tactic.FinCases

/-!
# Tests for the least element, the greatest element, the meet and the rank

The noncrossing partitions of `n` points form a bounded lattice, in which the rank rises by one
along each covering relation, from `0` at the bottom to `n - 1` at the top.
-/

namespace Published.Combinatorics.NoncrossingPartitionSanity

open NoncrossingPartition

variable {n : ℕ}

/-! ### The bounded lattice -/

/-- The partition into singletons refines every noncrossing partition. -/
theorem isLeast_singletons (n : ℕ) :
    IsLeast (Set.univ : Set (_root_.NoncrossingPartition n)) (singletons n) :=
  ⟨trivial, fun p _ => show ⊥ ≤ p.1 from bot_le⟩

/-- Every noncrossing partition refines the partition with one block. -/
theorem isGreatest_oneBlock (n : ℕ) :
    IsGreatest (Set.univ : Set (_root_.NoncrossingPartition n)) (oneBlock n) :=
  ⟨trivial, fun p _ => show p.1 ≤ ⊤ from le_top⟩

/-- The meet is the greatest lower bound for refinement. -/
theorem isGLB_meet (p q : _root_.NoncrossingPartition n) : IsGLB {p, q} (meet p q) := by
  refine ⟨?_, fun r hr => show r.1 ≤ p.1 ⊓ q.1 from le_inf (hr (by simp)) (hr (by simp))⟩
  rintro r (rfl | rfl)
  · exact show r.1 ⊓ q.1 ≤ r.1 from inf_le_left
  · exact show p.1 ⊓ r.1 ≤ r.1 from inf_le_right

/-- Two noncrossing partitions have a join: the noncrossing partitions form a lattice. -/
theorem exists_isLUB (p q : _root_.NoncrossingPartition n) : ∃ m, IsLUB {p, q} m := by
  refine ⟨⟨sInf {r | r.IsNoncrossing ∧ p.1 ≤ r ∧ q.1 ≤ r}, fun a b c d hab hbc hcd hac hbd r hr =>
    hr.1 a b c d hab hbc hcd (hac r hr) (hbd r hr)⟩, ?_, fun r hr => ?_⟩
  · rintro r (rfl | rfl)
    · exact show r.1 ≤ _ from le_sInf fun s hs => hs.2.1
    · exact show r.1 ≤ _ from le_sInf fun s hs => hs.2.2
  · exact show _ ≤ r.1 from sInf_le ⟨r.2, hr (by simp), hr (by simp)⟩

/-- On four points, a noncrossing partition with `0`, `2` in one block and `1`, `3` in one block
has only one block, although the partition into these two pairs has two. So joins are not those of
the lattice of all partitions. -/
theorem eq_oneBlock_of_diagonals (p : _root_.NoncrossingPartition 4) (h02 : p.1 0 2)
    (h13 : p.1 1 3) : p = oneBlock 4 := by
  have h01 : p.1 0 1 := p.2 0 1 2 3 (by decide) (by decide) (by decide) h02 h13
  have h : ∀ x, p.1 0 x := by
    intro x
    fin_cases x
    exacts [p.1.refl 0, h01, h02, p.1.trans h01 h13]
  exact Subtype.ext (Setoid.ext fun x y => ⟨fun _ => trivial, fun _ =>
    p.1.trans (p.1.symm (h x)) (h y)⟩)

/-! ### The rank -/

/-- The blocks of a partition given by a labelling correspond to the labels. -/
theorem ncard_classes_ker {α : Type} (f : Fin n → α) :
    (Setoid.ker f).classes.ncard = (Set.range f).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ((Setoid.quotientEquivClasses _).symm.trans (Setoid.quotientKerEquivRange f))

/-- There are at most `n` blocks, so that nothing is lost in the difference that defines the
rank. -/
theorem rank_add_ncard (p : _root_.NoncrossingPartition n) : rank p + p.1.classes.ncard = n := by
  have h : p.1.classes.ncard ≤ n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Setoid.quotientEquivClasses p.1)]
    simpa using Nat.card_le_card_of_surjective (Quotient.mk p.1) Quotient.mk_surjective
  exact Nat.sub_add_cancel h

/-- The noncrossing partition with blocks 145, 23, 68 and 7 of eight points has rank `4`. -/
theorem rank_example (h : (Setoid.ker (![0, 1, 1, 0, 0, 2, 3, 2] : Fin 8 → Fin 4)).IsNoncrossing) :
    rank ⟨_, h⟩ = 4 := by
  have hr : Set.range (![0, 1, 1, 0, 0, 2, 3, 2] : Fin 8 → Fin 4) = Set.univ :=
    Set.range_eq_univ.2 (by decide)
  rw [rank, ncard_classes_ker, hr, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The partition into singletons has rank `0`, and the partition into one block has rank `n - 1`. -/
theorem rank_singletons_oneBlock (n : ℕ) :
    rank (singletons n) = 0 ∧ rank (oneBlock (n + 1)) = n := by
  constructor
  · have h : (singletons n).1 = Setoid.ker (id : Fin n → Fin n) := Setoid.ext fun _ _ => Iff.rfl
    rw [rank, h, ncard_classes_ker, Set.range_id, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.sub_self]
  · have h : (oneBlock (n + 1)).1 = Setoid.ker (fun _ : Fin (n + 1) => ()) :=
      Setoid.ext fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩
    rw [rank, h, ncard_classes_ker, Set.range_const, Set.ncard_singleton, Nat.add_sub_cancel]

/-- Above a noncrossing partition `p` and below a strictly coarser one `q` there is one that merges
two blocks of `p`: its rank is one more. -/
theorem exists_rank_eq_add_one {p q : _root_.NoncrossingPartition n} (h : p < q) :
    ∃ r, p < r ∧ r ≤ q ∧ rank r = rank p + 1 := by
  classical
  -- two points `x < y` of one block of `q` in different blocks of `p`, at the least distance
  have hex : ∃ k : ℕ, ∃ x y : Fin n, x < y ∧ (y : ℕ) - x = k ∧ q.1 x y ∧ ¬ p.1 x y := by
    have hqp : ¬ q.1 ≤ p.1 := h.not_ge
    rw [Setoid.le_def] at hqp
    push Not at hqp
    obtain ⟨x, y, hq, hp⟩ := hqp
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact ⟨_, x, y, hxy, rfl, hq, hp⟩
    · exact absurd (p.1.refl x) hp
    · exact ⟨_, y, x, hxy, rfl, q.1.symm hq, fun e => hp (p.1.symm e)⟩
  obtain ⟨x, y, hxy, hk, hq, hp⟩ := Nat.find_spec hex
  have hpq : ∀ {a b}, p.1 a b → q.1 a b := fun e => h.le e
  have hmin : ∀ z, x < z → z < y → ¬ q.1 x z := by
    intro z hxz hzy hqz
    by_cases hpz : p.1 x z
    · exact Nat.find_min hex (m := (y : ℕ) - z) (by omega)
        ⟨z, y, hzy, rfl, q.1.trans (q.1.symm hqz) hq, fun e => hp (p.1.trans hpz e)⟩
    · exact Nat.find_min hex (m := (z : ℕ) - x) (by omega) ⟨x, z, hxz, rfl, hqz, hpz⟩
  -- the partition in which the blocks of `x` and `y` are merged
  let f : Fin n → Quotient p.1 := fun z => if p.1 y z then ⟦x⟧ else ⟦z⟧
  have hmk : ∀ u v, ((⟦u⟧ : Quotient p.1) = ⟦v⟧) ↔ p.1 u v := fun u v => Quotient.eq
  have hf : ∀ a b, f a = f b ↔ p.1 a b ∨ (p.1 x a ∧ p.1 y b) ∨ (p.1 y a ∧ p.1 x b) := by
    intro a b
    by_cases ha : p.1 y a <;> by_cases hb : p.1 y b
    · simp only [f, ha, hb, if_true, true_iff]
      exact Or.inl (p.1.trans (p.1.symm ha) hb)
    · simp only [f, ha, hb, if_true, if_false, hmk, and_false, true_and, false_or]
      exact ⟨Or.inr, fun e => e.resolve_left fun e => hb (p.1.trans ha e)⟩
    · simp only [f, ha, hb, if_true, if_false, hmk, and_true, false_and, or_false]
      exact ⟨fun e => Or.inr (p.1.symm e), fun e => p.1.symm
        (e.resolve_left fun e => ha (p.1.trans hb (p.1.symm e)))⟩
    · simp only [f, ha, hb, if_false, hmk, and_false, false_and, or_false]
  have hle : ∀ a b, f a = f b → q.1 a b := by
    intro a b e
    rcases (hf a b).1 e with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · exact hpq e
    · exact q.1.trans (q.1.symm (hpq e)) (q.1.trans hq (hpq e'))
    · exact q.1.trans (q.1.symm (hpq e)) (q.1.trans (q.1.symm hq) (hpq e'))
  have hr : (Setoid.ker f).IsNoncrossing := by
    intro a b c d hab hbc hcd hac hbd
    change f a = f c at hac
    change f b = f d at hbd
    change f a = f b
    have hqab : q.1 a b := q.2 a b c d hab hbc hcd (hle _ _ hac) (hle _ _ hbd)
    have hqac := hle _ _ hac
    have hqbd := hle _ _ hbd
    by_contra hne
    have hpab : ¬ p.1 a b := fun e => hne ((hf a b).2 (Or.inl e))
    have hM : ∀ z w, (p.1 x z ∨ p.1 y z) → (p.1 x w ∨ p.1 y w) → f z = f w := by
      rintro z w (hz | hz) (hw | hw)
      · exact (hf z w).2 (Or.inl (p.1.trans (p.1.symm hz) hw))
      · exact (hf z w).2 (Or.inr (Or.inl ⟨hz, hw⟩))
      · exact (hf z w).2 (Or.inr (Or.inr ⟨hz, hw⟩))
      · exact (hf z w).2 (Or.inl (p.1.trans (p.1.symm hz) hw))
    have ne_of : ∀ {u v}, ¬ p.1 u v → u ≠ v := fun h e => h (e ▸ p.1.refl _)
    rcases (hf a c).1 hac with hac' | ⟨hxa, hyc⟩ | ⟨hya, hxc⟩ <;>
      rcases (hf b d).1 hbd with hbd' | ⟨hxb, hyd⟩ | ⟨hyb, hxd⟩
    · exact hpab (p.2 a b c d hab hbc hcd hac' hbd')
    · have hxa : ¬ p.1 x a := fun e => hne (hM a b (Or.inl e) (Or.inl hxb))
      have hya : ¬ p.1 y a := fun e => hne (hM a b (Or.inr e) (Or.inl hxb))
      have hxc : ¬ p.1 x c := fun e => hxa (p.1.trans e (p.1.symm hac'))
      have hyc : ¬ p.1 y c := fun e => hya (p.1.trans e (p.1.symm hac'))
      have h1 : a < x := by
        by_contra hlt
        have hlt' : x < a := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxa)
        exact hxa (p.2 x a b c hlt' hab hbc hxb hac')
      have h2 : c < y := by
        by_contra hlt
        have hlt' : y < c := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hyc)
        exact hya (p.1.symm (p.2 a y c d (h1.trans hxy) hlt' hcd hac' hyd))
      have h3 : x < c := by
        by_contra hlt
        have hlt' : c < x := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxc).symm
        exact hpab (p.2 a b c x hab hbc hlt' hac' (p.1.symm hxb))
      exact hmin c h3 h2 (q.1.trans (hpq hxb) (q.1.trans (q.1.symm hqab) hqac))
    · have hxa : ¬ p.1 x a := fun e => hne (hM a b (Or.inl e) (Or.inr hyb))
      have hya : ¬ p.1 y a := fun e => hne (hM a b (Or.inr e) (Or.inr hyb))
      have hyc : ¬ p.1 y c := fun e => hya (p.1.trans e (p.1.symm hac'))
      have h1 : a < y := by
        by_contra hlt
        have hlt' : y < a := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hya)
        exact hya (p.2 y a b c hlt' hab hbc hyb hac')
      have h2 : y < c := by
        by_contra hlt
        have hlt' : c < y := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hyc).symm
        exact hpab (p.2 a b c y hab hbc hlt' hac' (p.1.symm hyb))
      have h3 : x < a := by
        by_contra hlt
        have hlt' : a < x := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxa).symm
        exact hxa (p.1.symm (p.2 a x c d hlt' (hxy.trans h2) hcd hac' hxd))
      exact hmin a h3 h1 (q.1.trans (hpq hxd) (q.1.trans (q.1.symm hqbd) (q.1.symm hqab)))
    · have hxb : ¬ p.1 x b := fun e => hne (hM a b (Or.inl hxa) (Or.inl e))
      have hyb : ¬ p.1 y b := fun e => hne (hM a b (Or.inl hxa) (Or.inr e))
      have hyd : ¬ p.1 y d := fun e => hyb (p.1.trans e (p.1.symm hbd'))
      have h1 : b < y := by
        by_contra hlt
        have hlt' : y < b := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hyb)
        exact hyb (p.2 y b c d hlt' hbc hcd hyc hbd')
      have h2 : y < d := by
        by_contra hlt
        have hlt' : d < y := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hyd).symm
        exact hyb (p.1.trans hyc (p.1.symm (p.2 b c d y hbc hcd hlt' hbd' (p.1.symm hyc))))
      have h3 : x < b := by
        by_contra hlt
        have hlt' : b < x := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxb).symm
        exact hpab (p.2 a b x d hab hlt' (hxy.trans h2) (p.1.symm hxa) hbd')
      exact hmin b h3 h1 (q.1.trans (hpq hxa) hqab)
    · exact hne (hM a b (Or.inl hxa) (Or.inl hxb))
    · exact hne (hM a b (Or.inl hxa) (Or.inr hyb))
    · have hxb : ¬ p.1 x b := fun e => hne (hM a b (Or.inr hya) (Or.inl e))
      have hyb : ¬ p.1 y b := fun e => hne (hM a b (Or.inr hya) (Or.inr e))
      have hxd : ¬ p.1 x d := fun e => hxb (p.1.trans e (p.1.symm hbd'))
      have hyd : ¬ p.1 y d := fun e => hyb (p.1.trans e (p.1.symm hbd'))
      have h1 : b < x := by
        by_contra hlt
        have hlt' : x < b := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxb)
        exact hxb (p.2 x b c d hlt' hbc hcd hxc hbd')
      have h2 : x < d := by
        by_contra hlt
        have hlt' : d < x := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hxd).symm
        exact hxb (p.1.trans hxc (p.1.symm (p.2 b c d x hbc hcd hlt' hbd' (p.1.symm hxc))))
      have h3 : d < y := by
        by_contra hlt
        have hlt' : y < d := lt_of_le_of_ne (not_lt.1 hlt) (ne_of hyd)
        exact hpab (p.2 a b y d hab (h1.trans hxy) hlt' (p.1.symm hya) hbd')
      exact hmin d h2 h3
        (q.1.trans (hpq hxc) (q.1.trans (q.1.symm hqac) (q.1.trans hqab hqbd)))
    · exact hne (hM a b (Or.inr hya) (Or.inl hxb))
    · exact hne (hM a b (Or.inr hya) (Or.inr hyb))
  have hxy' : f x = f y := (hf x y).2 (Or.inr (Or.inl ⟨p.1.refl x, p.1.refl y⟩))
  have hcard : p.1.classes.ncard = (Setoid.ker f).classes.ncard + 1 := by
    have hrange : Set.range f = {⟦y⟧}ᶜ := by
      ext c
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      rw [Set.mem_compl_singleton_iff, Ne, hmk]
      constructor
      · rintro ⟨w, hw⟩ hzy
        by_cases hyw : p.1 y w
        · rw [show f w = ⟦x⟧ from if_pos hyw, hmk] at hw
          exact hp (p.1.trans hw hzy)
        · rw [show f w = ⟦w⟧ from if_neg hyw, hmk] at hw
          exact hyw (p.1.symm (p.1.trans hw hzy))
      · exact fun hzy => ⟨z, if_neg fun e => hzy (p.1.symm e)⟩
    rw [ncard_classes_ker, hrange, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (Setoid.quotientEquivClasses p.1),
      ← Set.ncard_add_ncard_compl {(⟦y⟧ : Quotient p.1)}, Set.ncard_singleton, add_comm]
  refine ⟨⟨Setoid.ker f, hr⟩, lt_of_le_not_ge (fun a b e => (hf a b).2 (Or.inl e)) fun e => hp (e hxy'),
    fun a b e => hle a b e, ?_⟩
  have h1 := rank_add_ncard p
  have h2 := rank_add_ncard (⟨Setoid.ker f, hr⟩ : _root_.NoncrossingPartition n)
  change _ + (Setoid.ker f).classes.ncard = n at h2
  omega

/-- A strictly coarser noncrossing partition has a larger rank. -/
theorem strictMono_rank : StrictMono (rank : _root_.NoncrossingPartition n → ℕ) := by
  intro p q h
  induction hk : n - rank p using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    obtain ⟨r, -, hrq, hr⟩ := exists_rank_eq_add_one h
    rcases hrq.eq_or_lt with rfl | hlt
    · omega
    · have h1 := rank_add_ncard r
      have h2 := ih (n - rank r) (by omega) hlt rfl
      omega

/-- The lattice is graded: the rank rises by one along each covering relation. -/
theorem rank_eq_add_one_of_covBy {p q : _root_.NoncrossingPartition n} (h : p ⋖ q) :
    rank q = rank p + 1 := by
  obtain ⟨r, hpr, hrq, hr⟩ := exists_rank_eq_add_one h.lt
  rwa [hrq.eq_of_not_lt (h.2 hpr)] at hr

end Published.Combinatorics.NoncrossingPartitionSanity
