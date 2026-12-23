/-
The cell decomposition of a coherently oriented triangulated surface with discs on its rims.
-/
import Canon.TuraevViro.Extended.DiscClosure
import Mathlib.Data.Finset.Sort

/-!
# Closing a coherently oriented surface complex by discs

In a two-dimensional complex with coherent positive orderings a dart is free when no positive
triangle is on its left.  When no vertex has two free darts starting and one ending at it and the
triangles at a vertex are joined across edges, the positive triangles and the cycles of free
darts are the 2-cells of a closed surface.

## Main definitions

* `TuraevViro.Surfaces.IsFree P d`: no positive triangle lies to the left of the dart.
* `TuraevViro.Surfaces.IsCoherent K P`: the hypotheses.

## Main results

* `TuraevViro.Surfaces.IsCoherent.nonempty_discClosure`: the decomposition.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.Surfaces

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)}

/-- No positive triangle lies to the left of the dart. -/
def IsFree (P : Set (Fin 3 → Fin n)) (d : K.Dart) : Prop :=
  ∀ c, ![d.1.1, d.1.2, c] ∉ P

/-- The orderings in `P` orient the surface complex `K` coherently: each triangle has one cyclic
positive ordering, every edge has one positive triangle on a side at least and on each side at
most, no vertex at which a free dart ends has two starting at it, and the triangles at a vertex
are joined across edges. -/
structure IsCoherent (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n)) :
    Prop where
  rotate : ∀ a b c, ![a, b, c] ∈ P → ![b, c, a] ∈ P
  triangle : ∀ a b c, ![a, b, c] ∈ P → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces
  positive : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ K.faces →
    ![a, b, c] ∈ P ∨ ![a, c, b] ∈ P
  asymm : ∀ a b c, ![a, b, c] ∈ P → ![a, c, b] ∉ P
  unique : ∀ a b c c', ![a, b, c] ∈ P → ![a, b, c'] ∈ P → c = c'
  oneSided : ∀ d : K.Dart, IsFree P d → ¬ IsFree P d.swap
  twoFree : ∀ d d' e : K.Dart, IsFree P d → IsFree P d' → IsFree P e →
    d.1.1 = d'.1.1 → e.1.2 = d.1.1 → d = d'
  card_le_three : ∀ s ∈ K.faces, s.card ≤ 3
  dart_at : ∀ x : Fin n, ∃ d : K.Dart, d.1.1 = x
  joined : ∀ (w : Fin n) (F : Finset (Fin n) → Prop),
    (∀ u a b, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w → {a, u, w} ∈ K.faces →
      {b, u, w} ∈ K.faces → (F {a, u, w} ↔ F {b, u, w})) →
    ∀ s t, s ∈ K.faces → t ∈ K.faces → s.card = 3 → t.card = 3 → w ∈ s → w ∈ t → F s → F t

namespace IsCoherent

variable (h : IsCoherent K P)

include h in
/-- The dart that follows a side of a positive triangle. -/
theorem pair_mem {a b c : Fin n} (hP : ![a, b, c] ∈ P) : b ≠ c ∧ {b, c} ∈ K.faces := by
  obtain ⟨-, -, hbc, hf⟩ := h.triangle a b c hP
  exact ⟨hbc, (K.isRelLowerSet_faces hf).2 (Finset.subset_insert a _)
    (Finset.insert_nonempty _ _)⟩

open Classical in
/-- The next side of the triangle to the left, if there is one. -/
noncomputable def turn (d : K.Dart) : K.Dart :=
  if hd : IsFree P d then d
  else ⟨(d.1.2, (Classical.not_forall_not.1 hd).choose),
    h.pair_mem (Classical.not_forall_not.1 hd).choose_spec⟩

theorem turn_of_mem {d : K.Dart} {c : Fin n} (hc : ![d.1.1, d.1.2, c] ∈ P) :
    (h.turn d).1 = (d.1.2, c) := by
  have hd : ¬ IsFree P d := fun hd => hd c hc
  rw [turn, dif_neg hd]
  exact Prod.ext rfl (h.unique _ _ _ _ (Classical.not_forall_not.1 hd).choose_spec hc)

theorem not_isFree_turn {d : K.Dart} (hd : ¬ IsFree P d) : ¬ IsFree P (h.turn d) := by
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
  intro hn
  refine hn d.1.1 ?_
  rw [h.turn_of_mem hc]
  exact h.rotate _ _ _ hc

theorem turn_injOn : Set.InjOn h.turn {d | ¬ IsFree P d} := by
  intro d hd d' hd' hdd
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
  obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 hd'
  have h1 := (h.turn_of_mem hc).symm.trans ((congrArg Subtype.val hdd).trans (h.turn_of_mem hc'))
  obtain ⟨hb, rfl⟩ := Prod.ext_iff.1 h1
  rw [show d'.1.2 = d.1.2 from hb.symm] at hc'
  exact Subtype.ext (Prod.ext (h.unique _ _ _ _ (h.rotate _ _ _ hc) (h.rotate _ _ _ hc')) hb)

include h in
open Classical in
/-- As many free darts start at a vertex as end at it. -/
theorem card_free_eq (b : Fin n) :
    ((Finset.univ.filter fun e : K.Dart => e.1.1 = b).filter (IsFree P)).card =
      ((Finset.univ.filter fun e : K.Dart => e.1.2 = b).filter (IsFree P)).card := by
  let Out : Finset K.Dart := Finset.univ.filter fun e => e.1.1 = b
  let In : Finset K.Dart := Finset.univ.filter fun e => e.1.2 = b
  have hswap : Out.card = In.card := by
    refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_ <;>
      simp [Out, In, Dart.swap]
  have hfull : (Out.filter fun e => ¬ IsFree P e).card =
      (In.filter fun e => ¬ IsFree P e).card := by
    refine le_antisymm (Finset.card_le_card_of_injOn (fun e => h.turn (h.turn e)) ?_ ?_)
      (Finset.card_le_card_of_injOn h.turn ?_ ?_)
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        In, Out] at he ⊢
      refine ⟨?_, h.not_isFree_turn (h.not_isFree_turn he.2)⟩
      obtain ⟨c, hc⟩ := Classical.not_forall_not.1 he.2
      have h2 : ![(h.turn e).1.1, (h.turn e).1.2, e.1.1] ∈ P := by
        rw [h.turn_of_mem hc]
        exact h.rotate _ _ _ hc
      rw [h.turn_of_mem h2]
      exact he.1
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Out] at he he'
      exact h.turn_injOn he.2 he'.2
        (h.turn_injOn (h.not_isFree_turn he.2) (h.not_isFree_turn he'.2) hee)
    · intro e he
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        In, Out] at he ⊢
      obtain ⟨c, hc⟩ := Classical.not_forall_not.1 he.2
      refine ⟨?_, h.not_isFree_turn he.2⟩
      rw [h.turn_of_mem hc]
      exact he.1
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        In] at he he'
      exact h.turn_injOn he.2 he'.2 hee
  show (Out.filter (IsFree P)).card = (In.filter (IsFree P)).card
  have h1 := Finset.card_filter_add_card_filter_not (s := Out) (IsFree P)
  have h2 := Finset.card_filter_add_card_filter_not (s := In) (IsFree P)
  omega

include h in
/-- At most one free dart starts at a vertex. -/
theorem freeUnique (d d' : K.Dart) (hd : IsFree P d) (hd' : IsFree P d')
    (he : d.1.1 = d'.1.1) : d = d' := by
  classical
  obtain ⟨e, he'⟩ := Finset.card_pos.1 ((h.card_free_eq d.1.1) ▸ Finset.card_pos.2
    ⟨d, Finset.mem_filter.2 ⟨by simp, hd⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
  exact h.twoFree d d' e hd hd' he'.2 he he'.1

include h in
/-- A free dart ends where exactly one starts. -/
theorem existsUnique_free_out {d : K.Dart} (hd : IsFree P d) :
    (∃ e : K.Dart, IsFree P e ∧ e.1.1 = d.1.2) ∧
      ∀ d' : K.Dart, IsFree P d' → d'.1.2 = d.1.2 → d' = d := by
  classical
  have hdIn : d ∈ (Finset.univ.filter fun e : K.Dart => e.1.2 = d.1.2).filter (IsFree P) :=
    Finset.mem_filter.2 ⟨by simp, hd⟩
  refine ⟨?_, fun d' hd' hb' => ?_⟩
  · obtain ⟨e, he⟩ := Finset.card_pos.1 (h.card_free_eq d.1.2 ▸ Finset.card_pos.2 ⟨d, hdIn⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨e, he.2, he.1⟩
  · refine Finset.card_le_one.1 (h.card_free_eq d.1.2 ▸ Finset.card_le_one.2 fun x hx y hy => ?_) _
      (Finset.mem_filter.2 ⟨by simp [hb'], hd'⟩) _ hdIn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact h.freeUnique x y hx.2 hy.2 (hx.1.trans hy.1.symm)

open Classical in
/-- The next side of the 2-cell to the left. -/
noncomputable def nextFun (d : K.Dart) : K.Dart :=
  if hd : IsFree P d then (h.existsUnique_free_out hd).1.choose else h.turn d

theorem nextFun_of_mem {d : K.Dart} {c : Fin n} (hc : ![d.1.1, d.1.2, c] ∈ P) :
    (h.nextFun d).1 = (d.1.2, c) := by
  rw [nextFun, dif_neg fun hd => hd c hc]
  exact h.turn_of_mem hc

theorem nextFun_of_free {d : K.Dart} (hd : IsFree P d) :
    IsFree P (h.nextFun d) ∧ (h.nextFun d).1.1 = d.1.2 := by
  rw [nextFun, dif_pos hd]
  exact (h.existsUnique_free_out hd).1.choose_spec

theorem fst_nextFun (d : K.Dart) : (h.nextFun d).1.1 = d.1.2 := by
  by_cases hd : IsFree P d
  · exact (h.nextFun_of_free hd).2
  · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
    rw [h.nextFun_of_mem hc]

theorem nextFun_injective : Function.Injective h.nextFun := by
  intro d d' hdd
  have hb : d.1.2 = d'.1.2 := (h.fst_nextFun d).symm.trans (hdd ▸ h.fst_nextFun d')
  by_cases hd : IsFree P d <;> by_cases hd' : IsFree P d'
  · exact ((h.existsUnique_free_out hd).2 d' hd' hb.symm).symm
  · have h1 := (h.nextFun_of_free hd).1
    rw [hdd, nextFun, dif_neg hd'] at h1
    exact absurd h1 (h.not_isFree_turn hd')
  · have h1 := (h.nextFun_of_free hd').1
    rw [← hdd, nextFun, dif_neg hd] at h1
    exact absurd h1 (h.not_isFree_turn hd)
  · rw [nextFun, nextFun, dif_neg hd, dif_neg hd'] at hdd
    exact h.turn_injOn hd hd' hdd

/-- The next side, as a permutation of the darts. -/
noncomputable def next : Equiv.Perm K.Dart :=
  Equiv.ofBijective h.nextFun (Finite.injective_iff_bijective.1 h.nextFun_injective)

theorem next_apply (d : K.Dart) : h.next d = h.nextFun d := rfl

/-- The next dart about the first vertex, clockwise. -/
noncomputable def back : Equiv.Perm K.Dart :=
  h.next * Dart.flip K

theorem fst_back (d : K.Dart) : (h.back d).1.1 = d.1.1 :=
  h.fst_nextFun d.swap

theorem back_of_mem {d : K.Dart} {c : Fin n} (hc : ![d.1.2, d.1.1, c] ∈ P) :
    (h.back d).1 = (d.1.1, c) :=
  h.nextFun_of_mem (d := d.swap) hc

/-- Two darts from one vertex into one triangle are in one turn about the vertex. -/
theorem sameCycle_back_of_triangle {d d' : K.Dart} (hw : d.1.1 = d'.1.1) (hne : d.1.2 ≠ d'.1.2)
    (hf : {d.1.1, d.1.2, d'.1.2} ∈ K.faces) : h.back.SameCycle d d' := by
  have hd' : d.1.1 ≠ d'.1.2 := hw ▸ d'.2.1
  rcases h.positive _ _ _ d.2.1 hd' hne hf with hp | hp
  · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
    rw [zpow_one]
    have hp' : ![d'.1.2, d'.1.1, d.1.2] ∈ P := hw ▸ h.rotate _ _ _ (h.rotate _ _ _ hp)
    exact Subtype.ext ((h.back_of_mem hp').trans (Prod.ext hw.symm rfl))
  · refine ⟨1, ?_⟩
    rw [zpow_one]
    have hp' : ![d.1.2, d.1.1, d'.1.2] ∈ P := h.rotate _ _ _ (h.rotate _ _ _ hp)
    exact Subtype.ext ((h.back_of_mem hp').trans (Prod.ext hw rfl))

theorem sameCycle_back_iff (d d' : K.Dart) : d.1.1 = d'.1.1 ↔ h.back.SameCycle d d' := by
  classical
  constructor
  · intro hw
    -- every dart is on a triangle
    have hthird : ∀ e : K.Dart, ∃ c, c ≠ e.1.1 ∧ c ≠ e.1.2 ∧ {e.1.1, e.1.2, c} ∈ K.faces := by
      intro e
      by_cases he : IsFree P e
      · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.oneSided e he)
        obtain ⟨-, hac, hbc, hf⟩ := h.triangle _ _ _ hc
        exact ⟨c, hbc.symm, hac.symm, Finset.insert_comm e.1.1 e.1.2 {c} ▸ hf⟩
      · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 he
        obtain ⟨-, hac, hbc, hf⟩ := h.triangle _ _ _ hc
        exact ⟨c, hac.symm, hbc.symm, hf⟩
    set w := d.1.1
    let F : Finset (Fin n) → Prop := fun s =>
      ∃ e : K.Dart, e.1.1 = w ∧ e.1.2 ∈ s ∧ h.back.SameCycle d e
    have hF : ∀ (e : K.Dart) (c : Fin n), e.1.1 = w → c ≠ w → c ≠ e.1.2 →
        {c, e.1.2, w} ∈ K.faces → (F {c, e.1.2, w} ↔ h.back.SameCycle d e) := by
      intro e c he hcw hce hf
      refine ⟨?_, fun hs => ⟨e, he, by simp, hs⟩⟩
      rintro ⟨x, hx, hxs, hsx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with hxc | hxe | hxw
      · refine hsx.trans (h.sameCycle_back_of_triangle (hx.trans he.symm) (hxc ▸ hce) ?_)
        rw [hx, hxc, Finset.insert_comm, Finset.pair_comm]
        exact hf
      · exact (Subtype.ext (Prod.ext (hx.trans he.symm) hxe) : x = e) ▸ hsx
      · exact absurd (hx.trans hxw.symm) x.2.1
    obtain ⟨c, hc1, hc2, hcf⟩ := hthird d
    obtain ⟨c', hc1', hc2', hcf'⟩ := hthird d'
    have hperm : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) = {c, b, a} := fun a b c => by
      ext
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← hw] at hcf' hc1'
    rw [hperm] at hcf hcf'
    refine (hF d' c' hw.symm hc1' hc2' hcf').1 (h.joined w F
      (fun u a b hu hau haw hbu hbw ha hb => ?_)
      _ _ hcf hcf' ?_ ?_ (by simp [w]) (by simp) ((hF d c rfl hc1 hc2 hcf).2 (.refl _ _)))
    · let e : K.Dart := ⟨(w, u), hu.symm, (K.isRelLowerSet_faces ha).2 (by
        simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩
      exact (hF e a rfl haw hau ha).trans (hF e b rfl hbw hbu hb).symm
    · exact Finset.card_eq_three.2 ⟨c, d.1.2, w, hc2, hc1, d.2.1.symm, rfl⟩
    · exact Finset.card_eq_three.2 ⟨c', d'.1.2, w, hc2', hc1',
        fun e => d'.2.1 (hw.symm.trans e.symm), rfl⟩
  · intro hs
    obtain ⟨i, rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h.fst_back, ← ih]

include h in
open Classical in
/-- A triangle is the sorted triangle of a positive triple. -/
theorem exists_ordTriangle {a b c : Fin n} (hP : ![a, b, c] ∈ P) :
    ∃ t : K.OrdTriangle, ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {a, b, c} := by
  obtain ⟨hab, hac, hbc, hf⟩ := h.triangle a b c hP
  set s : Finset (Fin n) := {a, b, c}
  have hs : s.card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  let e := s.orderEmbOfFin hs
  have he : ({e 0, e 1, e 2} : Finset (Fin n)) = s := by
    refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq ?_)
    · simp [Finset.insert_subset_iff, e, Finset.orderEmbOfFin_mem]
    · rw [hs, eq_comm]
      exact Finset.card_eq_three.2 ⟨_, _, _, e.injective.ne (by decide), e.injective.ne (by decide),
        e.injective.ne (by decide), rfl⟩
  exact ⟨⟨(e 0, e 1, e 2), e.lt_iff_lt.2 (by decide), e.lt_iff_lt.2 (by decide), he ▸ hf⟩, he⟩

theorem ordTriangle_ext {t t' : K.OrdTriangle}
    (he : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {t'.1.1, t'.1.2.1, t'.1.2.2}) :
    t = t' := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
  obtain ⟨⟨x', y', z'⟩, hxy', hyz', hf'⟩ := t'
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at he
  have := (he x).1 (Or.inl rfl)
  have := (he y).1 (Or.inr (Or.inl rfl))
  have := (he z).1 (Or.inr (Or.inr rfl))
  have := (he x').2 (Or.inl rfl)
  have := (he z').2 (Or.inr (Or.inr rfl))
  have : x < y := hxy
  have : y < z := hyz
  have : x' < y' := hxy'
  have : y' < z' := hyz'
  exact Subtype.ext (Prod.ext (show x = x' by omega)
    (Prod.ext (show y = y' by omega) (show z = z' by omega)))

include h in
open Classical in
/-- The sides of a triangle have it on their left and follow each other. -/
theorem side_spec (t : K.OrdTriangle) (i : Fin 3) :
    ∃ c, ![(t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.1,
        (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.2, c] ∈ P ∧
      (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)).1 =
        ((t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.2, c) ∧
      ({(t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.1,
        (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.2, c} : Finset (Fin n)) =
        {t.1.1, t.1.2.1, t.1.2.2} := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
  have hset : ∀ a b c : Fin n, ({b, c, a} : Finset (Fin n)) = {a, b, c} ∧
      ({c, b, a} : Finset (Fin n)) = {a, b, c} ∧ ({b, a, c} : Finset (Fin n)) = {a, b, c} ∧
      ({a, c, b} : Finset (Fin n)) = {a, b, c} ∧ ({c, a, b} : Finset (Fin n)) = {a, b, c} := by
    intro a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  by_cases hp : ![x, y, z] ∈ P
  · simp only [hp, decide_true]
    match i with
    | 0 => exact ⟨z, hp, rfl, rfl⟩
    | 1 => exact ⟨x, h.rotate _ _ _ hp, rfl, (hset x y z).1⟩
    | 2 => exact ⟨y, h.rotate _ _ _ (h.rotate _ _ _ hp), rfl, (hset x y z).2.2.2.2⟩
  · have hq : ![x, z, y] ∈ P :=
      (h.positive x y z hxy.ne (hxy.trans hyz).ne hyz.ne hf).resolve_left hp
    simp only [hp, decide_false]
    match i with
    | 0 => exact ⟨x, h.rotate _ _ _ hq, rfl, (hset x y z).2.1⟩
    | 1 => exact ⟨z, h.rotate _ _ _ (h.rotate _ _ _ hq), rfl, (hset x y z).2.2.1⟩
    | 2 => exact ⟨y, hq, rfl, (hset x y z).2.2.2.1⟩

include h in
open Classical in
/-- Every dart with a positive triangle on its left is a side of it. -/
theorem exists_eq_side {d : K.Dart} {c : Fin n} (hc : ![d.1.1, d.1.2, c] ∈ P) (t : K.OrdTriangle)
    (ht : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {d.1.1, d.1.2, c}) :
    ∃ i, d = t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i := by
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
  have hmem : d.1.1 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := by simp [ht]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  -- the side that starts at the first vertex of the dart
  obtain ⟨i, hi⟩ : ∃ i, (t.side b i).1.1 = d.1.1 := by
    rcases hmem with e | e | e <;> cases b
    exacts [⟨2, e.symm⟩, ⟨0, e.symm⟩, ⟨1, e.symm⟩, ⟨1, e.symm⟩, ⟨0, e.symm⟩, ⟨2, e.symm⟩]
  refine ⟨i, Subtype.ext (Prod.ext hi.symm ?_)⟩
  obtain ⟨c', hc', -, hset⟩ := h.side_spec t i
  rw [ht, hi] at hset
  rw [hi] at hc'
  obtain ⟨hab, hac, hbc, -⟩ := h.triangle _ _ _ hc
  obtain ⟨hab', hac', hbc', -⟩ := h.triangle _ _ _ hc'
  set x := (t.side b i).1.2
  simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at hset
  rcases (hset x).1 (Or.inr (Or.inl rfl)) with e | e | e
  · exact absurd e.symm hab'
  · exact e.symm
  · rcases (hset c').1 (Or.inr (Or.inr rfl)) with e' | e' | e'
    · exact absurd e'.symm hac'
    · rw [e, e'] at hc'
      exact absurd hc' (h.asymm _ _ _ hc)
    · exact absurd (e.trans e'.symm) hbc'

include h in
/-- **The decomposition.**  The cycles of free darts are labelled by `L`; each marked vertex
starts a free dart of its label. -/
theorem nonempty_discClosure {v : ι → Fin n} (L : {d : K.Dart // IsFree P d} → ι)
    (hadj : ∀ d e : {d : K.Dart // IsFree P d}, d.1.1.2 = e.1.1.1 → L d = L e)
    (hconn : ∀ d e, L d = L e →
      Relation.EqvGen (fun a b : {d : K.Dart // IsFree P d} => a.1.1.2 = b.1.1.1) d e)
    (hbase : ∀ j, ∃ d, L d = j ∧ d.1.1.1 = v j) :
    Nonempty (DiscClosure K P v) := by
  classical
  let tri : {d : K.Dart // ¬ IsFree P d} → K.OrdTriangle := fun d =>
    (h.exists_ordTriangle (Classical.not_forall_not.1 d.2).choose_spec).choose
  have htri : ∀ d : {d : K.Dart // ¬ IsFree P d}, ∀ c, ![d.1.1.1, d.1.1.2, c] ∈ P →
      ({(tri d).1.1, (tri d).1.2.1, (tri d).1.2.2} : Finset (Fin n)) = {d.1.1.1, d.1.1.2, c} :=
    fun d c hc => by
      have := (h.exists_ordTriangle (Classical.not_forall_not.1 d.2).choose_spec).choose_spec
      refine this.trans ?_
      rw [h.unique _ _ _ _ (Classical.not_forall_not.1 d.2).choose_spec hc]
  let face : K.Dart → K.OrdTriangle ⊕ ι := fun d =>
    if hd : IsFree P d then Sum.inr (L ⟨d, hd⟩) else Sum.inl (tri ⟨d, hd⟩)
  have hfree : ∀ (d : {d : K.Dart // IsFree P d}), face d.1 = Sum.inr (L d) := fun d => dif_pos d.2
  have hinr : ∀ d j, face d = Sum.inr j → ∃ hd : IsFree P d, L ⟨d, hd⟩ = j := fun d j hdj => by
    by_cases hd : IsFree P d
    · exact ⟨hd, Sum.inr.inj ((hfree ⟨d, hd⟩).symm.trans hdj)⟩
    · rw [show face d = Sum.inl (tri ⟨d, hd⟩) from dif_neg hd] at hdj
      simp at hdj
  have hinl : ∀ (t : K.OrdTriangle) (i : Fin 3),
      face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t := fun t i => by
    obtain ⟨c, hc, -, hset⟩ := h.side_spec t i
    have hd : ¬ IsFree P (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) := fun hd => hd c hc
    rw [show face _ = Sum.inl (tri ⟨_, hd⟩) from dif_neg hd]
    exact congrArg Sum.inl (ordTriangle_ext ((htri ⟨_, hd⟩ c hc).trans hset))
  have hside : ∀ (t : K.OrdTriangle) (i : Fin 3),
      h.next (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) =
        t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1) := fun t i => by
    obtain ⟨c, hc, he, -⟩ := h.side_spec t i
    exact Subtype.ext ((h.nextFun_of_mem hc).trans he.symm)
  have hnext : ∀ d, face (h.next d) = face d := fun d => by
    by_cases hd : IsFree P d
    · obtain ⟨h1, h2⟩ := h.nextFun_of_free hd
      rw [h.next_apply, hfree ⟨_, h1⟩, hfree ⟨d, hd⟩, hadj ⟨d, hd⟩ ⟨_, h1⟩ h2.symm]
    · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
      obtain ⟨i, hi⟩ := h.exists_eq_side hc (tri ⟨d, hd⟩) (htri ⟨d, hd⟩ c hc)
      rw [hi, hside, hinl, hinl]
  have hcycle : ∀ d d', face d = face d' ↔ h.next.SameCycle d d' := by
    refine fun d d' => ⟨fun he => ?_, fun hs => ?_⟩
    · by_cases hd : IsFree P d
      · rw [hfree ⟨d, hd⟩] at he
        obtain ⟨hd', he'⟩ := hinr d' _ he.symm
        have key : ∀ a b, Relation.EqvGen
            (fun a b : {d : K.Dart // IsFree P d} => a.1.1.2 = b.1.1.1) a b →
            h.next.SameCycle a.1 b.1 := by
          intro a b hab
          induction hab with
          | rel a b hr =>
            refine ⟨1, ?_⟩
            rw [zpow_one]
            exact h.freeUnique _ _ (h.nextFun_of_free a.2).1 b.2 ((h.fst_nextFun a.1).trans hr)
          | refl a => exact .refl _ _
          | symm a b _ ih => exact ih.symm
          | trans a b c _ _ ih ih' => exact ih.trans ih'
        exact key ⟨d, hd⟩ ⟨d', hd'⟩ (hconn _ _ he'.symm)
      · have hd' : ¬ IsFree P d' := fun hd' => by
          rw [hfree ⟨d', hd'⟩] at he
          exact hd (hinr d _ he).1
        obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
        obtain ⟨c', hc'⟩ := Classical.not_forall_not.1 hd'
        have htt : tri ⟨d, hd⟩ = tri ⟨d', hd'⟩ := Sum.inl.inj
          ((show face d = _ from dif_neg hd).symm.trans (he.trans (dif_neg hd')))
        obtain ⟨i, hi⟩ := h.exists_eq_side hc (tri ⟨d, hd⟩) (htri ⟨d, hd⟩ c hc)
        obtain ⟨j, hj⟩ := h.exists_eq_side hc' (tri ⟨d, hd⟩) (htt ▸ htri ⟨d', hd'⟩ c' hc')
        have key : ∀ k : Fin 3, h.next.SameCycle d
            ((tri ⟨d, hd⟩).side (decide (![(tri ⟨d, hd⟩).1.1, (tri ⟨d, hd⟩).1.2.1,
              (tri ⟨d, hd⟩).1.2.2] ∈ P)) (i + k)) := by
          intro k
          match k with
          | 0 => rw [add_zero]; exact ⟨0, by rw [zpow_zero]; exact hi⟩
          | 1 => exact ⟨1, by rw [zpow_one]; exact (congrArg h.next hi).trans (hside _ i)⟩
          | 2 =>
            refine ⟨2, ?_⟩
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, Equiv.Perm.mul_apply]
            refine ((congrArg (fun x => h.next (h.next x)) hi).trans ?_)
            rw [hside, hside, add_assoc]
            rfl
        have hk := key (j - i)
        rw [add_sub_cancel] at hk
        exact hj ▸ hk
    · obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
      clear hs
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hnext, ← ih]
  have hrot : (h.back⁻¹)⁻¹ * Dart.flip K = h.next := by
    rw [inv_inv, back, mul_assoc]
    refine Equiv.ext fun d => ?_
    simp [Dart.flip_apply, Dart.swap_swap]
  choose base hbase' hbase'' using hbase
  exact ⟨{
    rot := h.back⁻¹
    face := face
    discBase := fun j => (base j).1
    vert_surjective := h.dart_at
    card_le_three := h.card_le_three
    vert_eq_iff := fun d d' => (h.sameCycle_back_iff d d').trans Equiv.Perm.sameCycle_inv.symm
    face_eq_iff := fun d d' => by rw [hrot]; exact hcycle d d'
    face_side := fun t => hinl t 0
    next_side := fun t i => by rw [hrot]; exact hside t i
    face_discBase := fun j => (hfree (base j)).trans (congrArg _ (hbase' j))
    vert_discBase := hbase''
    disc_vertex_inj := fun d d' j j' hd hd' he =>
      h.freeUnique d d' (hinr d j hd).1 (hinr d' j' hd').1 he
    disc_opposite := fun d j hd => ⟨_, dif_neg (h.oneSided d (hinr d j hd).1)⟩ }⟩

end IsCoherent

end TuraevViro.Surfaces
