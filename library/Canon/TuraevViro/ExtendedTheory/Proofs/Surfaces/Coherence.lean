/-
The coherence of an extended surface given by a triangulation.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans

/-!
# The decomposition of a triangulated extended surface read from the positive orderings

When the positive orderings of the triangles are closed under rotation and every triangle has one
of its two cyclic orders, the 2-cell to the left of a dart is the positive triangle on it, or a
disc when there is none, and the triangles at a vertex are joined across edges.

## Main results

* `TuraevViro.Surfaces.IsTriangleOrder`: the conditions on the orderings.
* `TuraevViro.Surfaces.side_of_mem`: a dart with a positive triangle on it.
* `TuraevViro.Surfaces.isFree_iff`: the other darts are the sides of the discs.
* `TuraevViro.Surfaces.isCoherent_of_discClosure`: the orderings are coherent.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.Surfaces

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}

/-- The set `P` holds, for every triangle of `K`, the three orderings in one of its two cyclic
orders. -/
structure IsTriangleOrder (K : PreAbstractSimplicialComplex (Fin n))
    (P : Set (Fin 3 → Fin n)) : Prop where
  rotate : ∀ a b c, ![a, b, c] ∈ P → ![b, c, a] ∈ P
  triangle : ∀ a b c, ![a, b, c] ∈ P → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces
  positive : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ K.faces →
    ![a, b, c] ∈ P ∨ ![a, c, b] ∈ P
  asymm : ∀ a b c, ![a, b, c] ∈ P → ![a, c, b] ∉ P

variable (hP : IsTriangleOrder K P) {ι : Type} {v : ι → Fin n} (S : DiscClosure K P v)

include hP in
open Classical in
/-- The sides of a triangle carry it as a positive ordering, each with the next. -/
theorem triangle_side_spec (t : K.OrdTriangle) (i : Fin 3) :
    ∃ c, ![(t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.1,
        (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.2, c] ∈ P ∧
      (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)).1 =
        ((t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i).1.2, c) := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
  by_cases hp : ![x, y, z] ∈ P
  · simp only [hp, decide_true]
    match i with
    | 0 => exact ⟨z, hp, rfl⟩
    | 1 => exact ⟨x, hP.rotate _ _ _ hp, rfl⟩
    | 2 => exact ⟨y, hP.rotate _ _ _ (hP.rotate _ _ _ hp), rfl⟩
  · have hq : ![x, z, y] ∈ P :=
      (hP.positive x y z hxy.ne (hxy.trans hyz).ne hyz.ne hf).resolve_left hp
    simp only [hp, decide_false]
    match i with
    | 0 => exact ⟨x, hP.rotate _ _ _ hq, rfl⟩
    | 1 => exact ⟨z, hP.rotate _ _ _ (hP.rotate _ _ _ hq), rfl⟩
    | 2 => exact ⟨y, hq, rfl⟩

open Classical in
/-- Every side of a triangle has it on its left. -/
theorem face_triangle_side (t : K.OrdTriangle) (i : Fin 3) :
    S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t := by
  have step : ∀ i : Fin 3, S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)) =
      S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) := fun i => by
    symm
    exact (S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one, S.next_side]⟩
  match i with
  | 0 => exact S.face_side t
  | 1 => exact (step 0).trans (S.face_side t)
  | 2 => exact (step 1).trans ((step 0).trans (S.face_side t))

include hP in
/-- **A dart with a positive triangle on it is a side of that triangle**, and the next side ends
at the third vertex. -/
theorem side_of_mem {d : K.Dart} {c : Fin n} (hc : ![d.1.1, d.1.2, c] ∈ P) :
    (∃ t, S.face d = Sum.inl t ∧
        ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {d.1.1, d.1.2, c}) ∧
      ((S.rot⁻¹ * Dart.flip K) d).1 = (d.1.2, c) := by
  classical
  obtain ⟨hab, hac, hbc, hf⟩ := hP.triangle _ _ _ hc
  -- the sorted triangle
  obtain ⟨t, ht⟩ : ∃ t : K.OrdTriangle,
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {d.1.1, d.1.2, c} := by
    set s : Finset (Fin n) := {d.1.1, d.1.2, c}
    have hs : s.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩
    let e := s.orderEmbOfFin hs
    have he : ({e 0, e 1, e 2} : Finset (Fin n)) = s := by
      refine Finset.eq_of_subset_of_card_le ?_ (le_of_eq ?_)
      · simp [Finset.insert_subset_iff, e, Finset.orderEmbOfFin_mem]
      · rw [hs, eq_comm]
        exact Finset.card_eq_three.2 ⟨_, _, _, e.injective.ne (by decide),
          e.injective.ne (by decide), e.injective.ne (by decide), rfl⟩
    exact ⟨⟨(e 0, e 1, e 2), e.lt_iff_lt.2 (by decide), e.lt_iff_lt.2 (by decide), he ▸ hf⟩, he⟩
  set q := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
  -- the side that starts where the dart does
  obtain ⟨i, hi⟩ : ∃ i, (t.side q i).1.1 = d.1.1 := by
    have hmem : d.1.1 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := by simp [ht]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> cases q
    exacts [⟨2, e.symm⟩, ⟨0, e.symm⟩, ⟨1, e.symm⟩, ⟨1, e.symm⟩, ⟨0, e.symm⟩, ⟨2, e.symm⟩]
  obtain ⟨c', hc', hnext⟩ := triangle_side_spec hP t i
  have hin : ∀ j, (t.side q j).1.1 ∈ ({d.1.1, d.1.2, c} : Finset (Fin n)) := fun j => by
    rw [← ht]
    match j, q with
    | 0, true | 0, false | 1, true | 1, false | 2, true | 2, false =>
      simp [OrdTriangle.side, Dart.swap]
  have hin' : ∀ j, (t.side q j).1.2 ∈ ({d.1.1, d.1.2, c} : Finset (Fin n)) := fun j => by
    rw [← ht]
    match j, q with
    | 0, true | 0, false | 1, true | 1, false | 2, true | 2, false =>
      simp [OrdTriangle.side, Dart.swap]
  rw [hi] at hc'
  obtain ⟨hab', hac', hbc', -⟩ := hP.triangle _ _ _ hc'
  have hx := hin' i
  have hy : c' ∈ ({d.1.1, d.1.2, c} : Finset (Fin n)) := by
    rw [show c' = (t.side q (i + 1)).1.2 from (congrArg Prod.snd hnext).symm]
    exact hin' _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hkey : (t.side q i).1.2 = d.1.2 ∧ c' = c := by
    rcases hx with e | e | e
    · exact absurd e.symm hab'
    · refine ⟨e, ?_⟩
      rcases hy with e' | e' | e'
      · exact absurd e'.symm hac'
      · exact absurd (e.trans e'.symm) hbc'
      · exact e'
    · rcases hy with e' | e' | e'
      · exact absurd e'.symm hac'
      · rw [e, e'] at hc'
        exact absurd hc' (hP.asymm _ _ _ hc)
      · exact absurd (e.trans e'.symm) hbc'
  have hd : d = t.side q i := Subtype.ext (Prod.ext hi.symm hkey.1.symm)
  refine ⟨⟨t, ?_, ht⟩, ?_⟩
  · rw [hd]
    exact face_triangle_side S t i
  · rw [hd, S.next_side, hnext, hkey.2]

include hP in
/-- The darts with no positive triangle on them are the sides of the discs. -/
theorem isFree_iff (d : K.Dart) : IsFree P d ↔ ∃ j, S.face d = Sum.inr j := by
  classical
  refine ⟨fun hd => ?_, fun ⟨j, hj⟩ c hc => ?_⟩
  · rcases hf : S.face d with t | j
    · exfalso
      obtain ⟨i, hi⟩ : ∃ i, t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i = d := by
        have hs := (S.face_eq_iff _ _).1 ((S.face_side t).trans hf.symm)
        obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
        clear hs hf hd
        induction k with
        | zero => exact ⟨0, rfl⟩
        | succ k ih =>
          obtain ⟨i, hi⟩ := ih
          exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply, ← hi, S.next_side]⟩
      obtain ⟨c, hc, -⟩ := triangle_side_spec hP t i
      exact hd c (hi ▸ hc)
    · exact ⟨j, rfl⟩
  · obtain ⟨⟨t, ht, -⟩, -⟩ := side_of_mem hP S hc
    rw [hj] at ht
    exact Sum.inr_ne_inl ht

/-- The next side starts where a side ends. -/
theorem fst_next (d : K.Dart) : ((S.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 :=
  ((S.vert_eq_iff _ _).2 ⟨1, by simp [Dart.flip_apply]⟩ : _ = d.swap.1.1)

/-- The next side of a side of a disc is one of the same disc. -/
theorem face_next (d : K.Dart) : S.face ((S.rot⁻¹ * Dart.flip K) d) = S.face d :=
  ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

include hP S in
/-- **The orderings are coherent.** -/
theorem isCoherent_of_discClosure : IsCoherent K P where
  rotate := hP.rotate
  triangle := hP.triangle
  positive := hP.positive
  asymm := hP.asymm
  card_le_three := S.card_le_three
  dart_at := S.vert_surjective
  unique a b c c' h h' := by
    obtain ⟨hab, -, -, hf⟩ := hP.triangle a b c h
    let d : K.Dart := ⟨(a, b), hab,
      (K.isRelLowerSet_faces hf).2 (by simp [Finset.insert_subset_iff])
      (Finset.insert_nonempty _ _)⟩
    exact (Prod.ext_iff.1 ((side_of_mem hP S (d := d) h).2.symm.trans
      (side_of_mem hP S (d := d) h').2)).2
  oneSided d hd hd' := by
    obtain ⟨j, hj⟩ := (isFree_iff hP S d).1 hd
    obtain ⟨j', hj'⟩ := (isFree_iff hP S d.swap).1 hd'
    obtain ⟨t, ht⟩ := S.disc_opposite d j hj
    rw [hj'] at ht
    exact Sum.inr_ne_inl ht
  twoFree d d' e hd hd' _ h _ := by
    obtain ⟨j, hj⟩ := (isFree_iff hP S d).1 hd
    obtain ⟨j', hj'⟩ := (isFree_iff hP S d').1 hd'
    exact S.disc_vertex_inj d d' j j' hj hj' h
  joined w F hF s t hs ht hs3 ht3 hws hwt hFs := by
    classical
    have hset : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) = {c, b, a} ∧
        ({a, b, c} : Finset (Fin n)) = {c, a, b} ∧ ({a, b, c} : Finset (Fin n)) = {a, c, b} := by
      intro a b c
      refine ⟨?_, ?_, ?_⟩ <;> (ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    -- two darts next to each other about `w`
    have hstep : ∀ d : K.Dart, d.1.1 = w → ∀ c c', ![d.1.1, d.1.2, c] ∈ P →
        ![(S.rot d).1.1, (S.rot d).1.2, c'] ∈ P →
        (F {d.1.1, d.1.2, c} ↔ F {(S.rot d).1.1, (S.rot d).1.2, c'}) := by
      intro d hdw c c' hc hc'
      obtain ⟨hab, hac, hbc, hf⟩ := hP.triangle _ _ _ hc
      have hfst : (S.rot d).1.1 = w :=
        ((S.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩ : d.1.1 = (S.rot d).1.1).symm.trans hdw
      have hsnd : (S.rot d).1.2 = c := by
        have h2 := (side_of_mem hP S hc).2
        let d₁ := (S.rot⁻¹ * Dart.flip K) d
        have hd₁ : ![d₁.1.1, d₁.1.2, d.1.1] ∈ P := by
          rw [show d₁.1 = (d.1.2, c) from h2]
          exact hP.rotate _ _ _ hc
        have hd₂ := (side_of_mem hP S hd₁).2
        rw [show d₁.1 = (d.1.2, c) from h2] at hd₂
        let d₂ := (S.rot⁻¹ * Dart.flip K) d₁
        have hd₂' : ![d₂.1.1, d₂.1.2, d.1.2] ∈ P := by
          rw [show d₂.1 = (c, d.1.1) from hd₂]
          exact hP.rotate _ _ _ (hP.rotate _ _ _ hc)
        have hd₃ := (side_of_mem hP S hd₂').2
        rw [show d₂.1 = (c, d.1.1) from hd₂] at hd₃
        have he : (S.rot⁻¹ * Dart.flip K) d₂ = d := Subtype.ext hd₃
        rw [← he, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Dart.flip_apply]
        exact congrArg Prod.fst (show d₂.1 = (c, d.1.1) from hd₂)
      obtain ⟨hab', hac', hbc', hf'⟩ := hP.triangle _ _ _ hc'
      rw [hfst] at hab' hac' hf'
      rw [hsnd] at hab' hf' hbc'
      rw [hdw] at hab hac hf
      rw [hfst, hsnd, hdw]
      rw [(hset w d.1.2 c).1, (hset w c c').1]
      rw [(hset w d.1.2 c).1] at hf
      rw [(hset w c c').1] at hf'
      have key := hF c d.1.2 c' hac.symm hbc (hab.symm) hbc'.symm hac'.symm
        (by convert hf using 1; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hf'
      convert key using 2
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    -- the two triangles as positive triangles on darts from `w`
    have hdart : ∀ s ∈ K.faces, s.card = 3 → w ∈ s →
        ∃ (d : K.Dart) (c : Fin n), d.1.1 = w ∧ ![d.1.1, d.1.2, c] ∈ P ∧
          s = {d.1.1, d.1.2, c} := by
      intro s hs hs3 hws
      obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1
        (show (s.erase w).card = 2 by rw [Finset.card_erase_of_mem hws, hs3])
      have hwx : w ≠ x := fun e => by
        have : x ∈ s.erase w := by simp [hxy']
        exact (Finset.mem_erase.1 this).1 e.symm
      have hwy : w ≠ y := fun e => by
        have : y ∈ s.erase w := by simp [hxy']
        exact (Finset.mem_erase.1 this).1 e.symm
      have hseq : s = {w, x, y} := by rw [← Finset.insert_erase hws, hxy']
      rcases hP.positive w x y hwx hwy hxy (hseq ▸ hs) with h | h
      · exact ⟨⟨(w, x), hwx, (K.isRelLowerSet_faces hs).2 (by simp [hseq, Finset.insert_subset_iff])
          (Finset.insert_nonempty _ _)⟩, y, rfl, h, hseq⟩
      · exact ⟨⟨(w, y), hwy, (K.isRelLowerSet_faces hs).2 (by simp [hseq, Finset.insert_subset_iff])
          (Finset.insert_nonempty _ _)⟩, x, rfl, h, hseq.trans (hset w x y).2.2⟩
    obtain ⟨d, c, hdw, hdc, rfl⟩ := hdart s hs hs3 hws
    obtain ⟨d', c', hdw', hdc', rfl⟩ := hdart t ht ht3 hwt
    have hcohu : ∀ (e : K.Dart) c c', ![e.1.1, e.1.2, c] ∈ P → ![e.1.1, e.1.2, c'] ∈ P → c = c' :=
      fun e c c' h h' => (Prod.ext_iff.1
        ((side_of_mem hP S h).2.symm.trans (side_of_mem hP S h').2)).2
    -- walk forwards about `w`: at most one disc is passed, so start after it
    obtain ⟨z, hzw, hz⟩ : ∃ z : K.Dart, z.1.1 = w ∧
        ∀ e : K.Dart, e.1.1 = w → IsFree P e → e = z := by
      by_cases h : ∃ z : K.Dart, z.1.1 = w ∧ IsFree P z
      · obtain ⟨z, hzw, hz⟩ := h
        refine ⟨z, hzw, fun e hew he => ?_⟩
        obtain ⟨j, hj⟩ := (isFree_iff hP S z).1 hz
        obtain ⟨j', hj'⟩ := (isFree_iff hP S e).1 he
        exact S.disc_vertex_inj e z j' j hj' hj (hew.trans hzw.symm)
      · exact ⟨d, hdw, fun e hew he => absurd ⟨e, hew, he⟩ h⟩
    set z₁ := S.rot z
    have hw₁ : ∀ k : ℕ, ((S.rot ^ k) z₁).1.1 = w := fun k => by
      refine ((S.vert_eq_iff _ _).2 ⟨(k + 1 : ℕ), ?_⟩ : z.1.1 = _).symm.trans hzw
      rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]
    have hperiod : ∃ m : ℕ, (S.rot ^ m) z₁ = z :=
      ((S.vert_eq_iff z₁ z).1 ((hw₁ 0).trans hzw.symm)).exists_nat_pow_eq
    have hno : ∀ k < Nat.find hperiod, ¬ IsFree P ((S.rot ^ k) z₁) := fun k hk hfree =>
      Nat.find_min hperiod hk (hz _ (hw₁ k) hfree)
    have hG : ∀ k, k ≤ Nat.find hperiod →
        ∀ c, ![((S.rot ^ k) z₁).1.1, ((S.rot ^ k) z₁).1.2, c] ∈ P → ∀ c₀,
          ![z₁.1.1, z₁.1.2, c₀] ∈ P →
          (F {((S.rot ^ k) z₁).1.1, ((S.rot ^ k) z₁).1.2, c} ↔ F {z₁.1.1, z₁.1.2, c₀}) := by
      intro k
      induction k with
      | zero =>
        intro _ c hc c₀ hc₀
        rw [pow_zero, Equiv.Perm.one_apply] at hc ⊢
        rw [hcohu _ _ _ hc hc₀]
      | succ k ih =>
        intro hk c hc c₀ hc₀
        obtain ⟨c₁, hc₁⟩ := Classical.not_forall_not.1 (hno k (by omega))
        rw [pow_succ', Equiv.Perm.mul_apply] at hc ⊢
        exact (hstep _ (hw₁ k) c₁ c hc₁ hc).symm.trans (ih (by omega) c₁ hc₁ c₀ hc₀)
    -- every dart from `w` is reached before the start comes again
    have hreach : ∀ e : K.Dart, e.1.1 = w → ∃ k, k ≤ Nat.find hperiod ∧ (S.rot ^ k) z₁ = e := by
      intro e he
      obtain ⟨k, hk⟩ := ((S.vert_eq_iff z₁ e).1 ((hw₁ 0).trans he.symm)).exists_nat_pow_eq
      have hper : (S.rot ^ (Nat.find hperiod + 1)) z₁ = z₁ := by
        rw [pow_succ', Equiv.Perm.mul_apply, Nat.find_spec hperiod]
      refine ⟨k % (Nat.find hperiod + 1), Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos _)), ?_⟩
      conv_rhs => rw [← hk, ← Nat.mod_add_div k (Nat.find hperiod + 1), pow_add,
        Equiv.Perm.mul_apply, pow_mul,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hper]
    obtain ⟨k, hk, rfl⟩ := hreach d hdw
    obtain ⟨k', hk', rfl⟩ := hreach d' hdw'
    by_cases h0 : IsFree P z₁
    · have hzz : z₁ = z := hz z₁ (hw₁ 0) h0
      have h00 : Nat.find hperiod = 0 := (Nat.find_eq_zero hperiod).2 (by simp [hzz])
      obtain rfl : k = 0 := by omega
      exact absurd hdc (by rw [pow_zero, Equiv.Perm.one_apply]; exact h0 c)
    obtain ⟨c₀, hc₀⟩ := Classical.not_forall_not.1 h0
    exact (hG k' hk' c' hdc' c₀ hc₀).2 ((hG k hk c hdc c₀ hc₀).1 hFs)

end TuraevViro.Surfaces
