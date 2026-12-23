import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Parallel
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Contractions of blocks lead to one scalar

In a spherical category a collection of blocks without repeated half-edges evaluates to one scalar
at most, and every contraction of a collection that evaluates keeps the scalar.

Two moves can be continued to similar collections unless their edges run between the same two
blocks. If every move is of that kind, the two blocks read opposite words, since the word of the
joined block is trivial in the free group, and neighbouring edges are exchanged at their turn.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

namespace Block

/-- Moves lead from the collection to empty blocks with product `z`. -/
inductive Value : List (Block F) → End (𝟙_ C) → Prop
  | scalar {S : List (Block F)} (zs : List (End (𝟙_ C))) :
      Similar S (zs.map fun z => ⟨[], z⟩) → Value S zs.prod
  | move {a : TangleEnd κ} {S T : List (Block F)} {z : End (𝟙_ C)} :
      Move a S T → Value T z → Value S z

/-- Values pass to similar collections. -/
theorem Value.similar {S S' : List (Block F)} {z : End (𝟙_ C)} (h : Value S z)
    (hs : Similar S S') : Value S' z := by
  induction h generalizing S' with
  | scalar zs h => exact .scalar zs (hs.symm.trans h)
  | move hm _ ih =>
    obtain ⟨T', hm', hT⟩ := hm.similar hs
    exact .move hm' (ih hT)

/-- An evaluation is a value. -/
theorem Value.of_evaluates {S : List (Block F)} {z : End (𝟙_ C)} (h : Evaluates S z) :
    Value S z := by
  induction h with
  | scalar zs => exact .scalar zs (.refl _)
  | step h _ ih => exact .move h.exists_move.choose_spec ih
  | similar h _ ih => exact ih.similar h.symm

omit [PivotalCategory C] in
/-- Empty blocks have no half-edges. -/
theorem darts_map_nil (zs : List (End (𝟙_ C))) :
    darts (F := F) (zs.map fun z => (⟨[], z⟩ : Block F)) = [] :=
  List.flatMap_eq_nil_iff.2 fun B hB => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hB; rfl

/-- A collection with a value has with each half-edge the opposite one. -/
theorem Value.flip_mem {S : List (Block F)} {z : End (𝟙_ C)} (h : Value S z)
    {x : TangleEnd κ} (hx : x ∈ darts S) : x.flip ∈ darts S := by
  induction h with
  | scalar zs h =>
    simpa [darts_map_nil] using h.darts_perm.subset hx
  | move hm _ ih =>
    refine hm.darts_perm.symm.subset ?_
    rcases List.mem_cons.1 (hm.darts_perm.subset hx) with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [TangleEnd.flip_flip]; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))

/-- A half-edge of a block can be brought to the front. -/
theorem exists_isRotation_cons {B : Block F} {a : TangleEnd κ} (ha : a ∈ B.word) :
    ∃ (w : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (a :: w)), IsRotation B ⟨_, ψ⟩ := by
  obtain ⟨word, φ⟩ := B
  obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
  refine ⟨r ++ l, rotateBlock (endObject F) l (a :: r) φ, ?_⟩
  exact IsRotation.rotate l (a :: r) φ

/-- Two blocks with the ends of an edge can be joined along it. -/
theorem exists_join {S R : List (Block F)} {B₁ B₂ : Block F} {a : TangleEnd κ}
    (hS : S.Perm (B₁ :: B₂ :: R)) (h₁ : a ∈ B₁.word) (h₂ : a.flip ∈ B₂.word) :
    ∃ B', Move a S (B' :: R) ∧ Joins a B₁ B₂ B' := by
  obtain ⟨u, φ, h₁⟩ := exists_isRotation_cons h₁
  obtain ⟨w, ψ, h₂⟩ := exists_isRotation_cons h₂
  exact ⟨_, .join hS ⟨[], u, φ, w, ψ, h₁, h₂, .refl _⟩, ⟨[], u, φ, w, ψ, h₁, h₂, .refl _⟩⟩

/-- Rotation does not change whether a word is trivial in the free group. -/
theorem IsRotation.mk_eq_one {B B' : Block F} (h : IsRotation B B')
    (hB : FreeGroup.mk B'.word = 1) : FreeGroup.mk B.word = 1 := by
  obtain ⟨l, m, φ⟩ := h
  simp only [← FreeGroup.mul_mk] at hB ⊢
  exact mul_eq_one_comm.1 hB

/-- Without repetition, reversal keeps what is left when an edge is taken away. -/
theorem flip_mem_of_mem_cons {a x : TangleEnd κ} {W : List (TangleEnd κ)}
    (hn : (a :: a.flip :: W).Nodup) (hx : x ∈ W) (h : x.flip ∈ a :: a.flip :: W) : x.flip ∈ W := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  rcases List.mem_cons.1 h with he | h
  · exact absurd (by rw [← he, TangleEnd.flip_flip]; exact hx) hn.2.1
  rcases List.mem_cons.1 h with he | h
  · exact absurd (by rw [← TangleEnd.flip_flip a, ← he, TangleEnd.flip_flip]; exact hx) hn.1.2
  exact h

/-- In a collection with a value, a block closed under reversal has a word trivial in the free
group. -/
theorem Value.mk_word_eq_one {S : List (Block F)} {z : End (𝟙_ C)} (h : Value S z)
    (hn : (darts S).Nodup) {B : Block F} (hB : B ∈ S)
    (hc : ∀ x ∈ B.word, x.flip ∈ B.word) : FreeGroup.mk B.word = 1 := by
  induction h generalizing B with
  | scalar zs h =>
    rw [show B.word = [] from List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      simpa [darts_map_nil] using h.darts_perm.subset (List.mem_flatMap.2 ⟨B, hB, hx⟩)]
    rfl
  | @move a S T z hm _ ih =>
    have hT := hm.nodup hn
    cases hm with
    | close hp hcl =>
      rcases List.mem_cons.1 (hp.subset hB) with rfl | hR
      · have hd := hcl.word_perm.nodup_iff.1 (nodup_of_perm hn hp).1
        have h' := ih hT List.mem_cons_self fun x hx => flip_mem_of_mem_cons hd hx
          (hcl.word_perm.subset (hc x (hcl.word_perm.symm.subset
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))
        obtain ⟨l, r, φ, hB', hr⟩ := hcl
        exact hB'.mk_eq_one (Eq.trans (Quot.sound FreeGroup.Red.Step.not) (hr.mk_eq_one h'))
      · exact ih hT (List.mem_cons_of_mem _ hR) hc
    | @join R B₁ B₂ B' hp hj =>
      have hd := (hp.flatMap_right Block.word).nodup_iff.1 hn
      rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hd
      have hd₂ := (List.nodup_append.1 (hd.sublist (List.sublist_append_left _ _))).2.2
      rcases List.mem_cons.1 (hp.subset hB) with rfl | hB
      · exact absurd rfl (hd₂ _ (hc a hj.mem.1) _ hj.mem.2)
      rcases List.mem_cons.1 hB with rfl | hR
      · exact absurd rfl (hd₂ _ hj.mem.1 _ (by simpa using hc _ hj.mem.2))
      exact ih hT (List.mem_cons_of_mem _ hR) hc

/-- Two reduced words whose product is trivial are inverse to each other. -/
theorem eq_invRev_of_mk_append {A A' : List (TangleEnd κ)} (hA : FreeGroup.IsReduced A)
    (hA' : FreeGroup.IsReduced A') (h : FreeGroup.mk (A ++ A') = 1) :
    A' = FreeGroup.invRev A := by
  classical
  rw [← FreeGroup.mul_mk] at h
  have h' := congrArg FreeGroup.toWord (eq_inv_of_mul_eq_one_right h)
  rwa [FreeGroup.toWord_inv, FreeGroup.toWord_mk, FreeGroup.toWord_mk, hA.reduce_eq,
    hA'.reduce_eq] at h'

/-- Every edge runs between the two blocks along which all moves join. -/
theorem Value.flip_mem_of_crosses {S R : List (Block F)} {B₁ B₂ : Block F} {z : End (𝟙_ C)}
    (h : Value S z) (hn : (darts S).Nodup) (hS : S.Perm (B₁ :: B₂ :: R))
    (hall : ∀ c U, Move c S U → Crosses c B₁ B₂) {x : TangleEnd κ}
    (hx : x ∈ B₁.word ++ B₂.word) : x.flip ∈ B₁.word ++ B₂.word := by
  have hd := (hS.flatMap_right Block.word).nodup_iff.1 hn
  rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hd
  by_contra hnot
  have hx' : x ∈ darts S := (hS.flatMap_right Block.word).symm.subset (by
    simp only [List.flatMap_cons, ← List.append_assoc]; exact List.mem_append_left _ hx)
  have hf := (hS.flatMap_right Block.word).subset (h.flip_mem hx')
  rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, List.mem_append] at hf
  obtain ⟨X, hX, hxX⟩ := List.mem_flatMap.1 (hf.resolve_left hnot)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hX
  obtain ⟨B, B', hB, hxB⟩ : ∃ B B', S.Perm (B :: X :: B' :: (u ++ v)) ∧ x ∈ B.word := by
    have hS' := hS.trans ((List.perm_middle.cons B₂).cons B₁)
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨B₁, B₂, hS'.trans ((List.Perm.swap ..).cons _), hx⟩
    · exact ⟨B₂, B₁, hS'.trans ((List.Perm.swap ..).trans ((List.Perm.swap ..).cons _)), hx⟩
  obtain ⟨B'', hm, -⟩ := exists_join hB hxB hxX
  exact hnot (List.mem_append.2 ((hall _ _ hm).elim (fun h => .inr h.2) fun h => .inl h.2))

/-- A word in a block all of whose moves join it to another block is reduced. -/
theorem isReduced_of_crosses {S R : List (Block F)} {B₁ B₂ : Block F} (hn : (darts S).Nodup)
    (hS : S.Perm (B₁ :: B₂ :: R)) (hall : ∀ c U, Move c S U → Crosses c B₁ B₂)
    {L M : List (TangleEnd κ)} {φ : 𝟙_ C ⟶ endsObject F (L ++ M)}
    (hB : IsRotation B₁ ⟨_, φ⟩) : FreeGroup.IsReduced L := by
  refine FreeGroup.isReduced_iff_not_step.2 fun L' hL => ?_
  obtain @⟨l, r, e, b⟩ := hL
  let χ : 𝟙_ C ⟶ endsObject F (l ++ ([(e, b), (e, !b)] ++ (r ++ M))) :=
    φ ≫ eqToHom (congrArg (endsObject F) (by simp))
  have hχ : IsRotation B₁ ⟨_, χ⟩ := by
    convert hB using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  have hm := Move.close hS ⟨l, r ++ M, χ, hχ, .refl _⟩
  have hd := (hS.flatMap_right Block.word).nodup_iff.1 hn
  rw [List.flatMap_cons, List.flatMap_cons, List.nodup_append] at hd
  have h₁ : ∀ y ∈ [(e, b), (e, !b)], y ∈ B₁.word := fun y hy =>
    hχ.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hy))
  rcases hall _ _ hm with ⟨-, h⟩ | ⟨h, -⟩
  · exact hd.2.2 _ (h₁ (TangleEnd.flip (e, b)) (by simp [TangleEnd.flip])) _
      (List.mem_append_left _ h) rfl
  · exact hd.2.2 _ (h₁ (e, b) (by simp)) _ (List.mem_append_left _ h) rfl

omit [PivotalCategory C] in
/-- Being joined by the same two blocks does not depend on their order. -/
theorem Crosses.swap {a : TangleEnd κ} {B₁ B₂ : Block F} (h : Crosses a B₁ B₂) :
    Crosses a B₂ B₁ :=
  Or.symm h

omit [PivotalCategory C] in
/-- An edge runs between only one pair of blocks. -/
theorem Crosses.transfer {S R R' : List (Block F)} {B₁ B₂ C₁ C₂ : Block F} {a c : TangleEnd κ}
    (hn : (darts S).Nodup) (hS : S.Perm (B₁ :: B₂ :: R)) (hS' : S.Perm (C₁ :: C₂ :: R'))
    (ha : Crosses a B₁ B₂) (ha' : Crosses a C₁ C₂) (hc : Crosses c C₁ C₂) :
    Crosses c B₁ B₂ := by
  have m₁ : B₁ ∈ S := hS.symm.subset List.mem_cons_self
  have m₂ : B₂ ∈ S := hS.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have k₁ : C₁ ∈ S := hS'.symm.subset List.mem_cons_self
  have k₂ : C₂ ∈ S := hS'.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases ha with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases ha' with ⟨g, g'⟩ | ⟨g, g'⟩
  · obtain rfl := eq_of_mem_of_mem hn m₁ k₁ h g
    obtain rfl := eq_of_mem_of_mem hn m₂ k₂ h' g'
    exact hc
  · obtain rfl := eq_of_mem_of_mem hn m₁ k₂ h g
    obtain rfl := eq_of_mem_of_mem hn m₂ k₁ h' g'
    exact Or.symm hc
  · obtain rfl := eq_of_mem_of_mem hn m₂ k₁ h g
    obtain rfl := eq_of_mem_of_mem hn m₁ k₂ h' g'
    exact Or.symm hc
  · obtain rfl := eq_of_mem_of_mem hn m₂ k₂ h g
    obtain rfl := eq_of_mem_of_mem hn m₁ k₁ h' g'
    exact hc

variable [IsSpherical C]

/-- Where all moves join the same two blocks, the value passes from one of them to every other. -/
theorem Value.of_crosses {S R : List (Block F)} {B₁ B₂ : Block F} {z : End (𝟙_ C)}
    (hn : (darts S).Nodup) (hS : S.Perm (B₁ :: B₂ :: R))
    (hall : ∀ c U, Move c S U → Crosses c B₁ B₂)
    (hcomm : ∀ c d U V, Move c S U → Value U z → Move d S V → Commutes U V → Value V z)
    {a : TangleEnd κ} {P : List (Block F)} (ha : a ∈ B₁.word) (hP : Move a S P)
    (hz : Value P z) {b : TangleEnd κ} {Q : List (Block F)} (hb : Move b S Q) : Value Q z := by
  have hd := (hS.flatMap_right Block.word).nodup_iff.1 hn
  rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hd
  have hd' := hd.sublist (List.sublist_append_left _ _)
  let Good : TangleEnd κ → Prop := fun g => g.flip ∈ B₂.word ∧ ∀ U, Move g S U → Value U z
  -- the predecessor of a good half-edge of the first block is good
  have step : ∀ (l r : List (TangleEnd κ)) (f g : TangleEnd κ)
      (φ : 𝟙_ C ⟶ endsObject F (l ++ ([f, g] ++ r))),
      IsRotation B₁ ⟨_, φ⟩ → Good g → Good f := by
    rintro l r f g φ hφ ⟨hg, hgood⟩
    let u := r ++ l
    let φ₁ : 𝟙_ C ⟶ endsObject F ((u ++ [f]) ++ ([g] ++ [])) :=
      rotateBlock (endObject F) (l ++ [f, g]) r
        (φ ≫ eqToHom (congrArg (endsObject F) (by simp))) ≫
        eqToHom (congrArg (endsObject F) (by simp [u]))
    have h₁ : IsRotation B₁ ⟨_, φ₁⟩ := by
      have h₀ : IsRotation B₁ ⟨(l ++ [f, g]) ++ r,
          φ ≫ eqToHom (congrArg (endsObject F) (by simp))⟩ := by
        convert hφ using 1
        exact ext' (by simp) (comp_eqToHom_heq ..)
      convert h₀.trans (IsRotation.rotate (F := F) (l ++ [f, g]) r _) using 1
      exact ext' (by simp [u]) (comp_eqToHom_heq ..)
    obtain ⟨w, ψ, h₂⟩ := exists_isRotation_cons hg
    have hj : Joins g B₁ B₂ (apply (u ++ [f]) [] φ₁ (bend g w ψ)) :=
      ⟨u ++ [f], [], φ₁, w, ψ, h₁, h₂, .refl _⟩
    have hg' : Value _ z := hgood _ (.join hS hj)
    have hn' := (Move.join hS hj).nodup hn
    have hperm := hj.word_perm
    have hone : FreeGroup.mk ((u ++ [f]) ++ (w ++ [])) = 1 :=
      hg'.mk_word_eq_one hn' List.mem_cons_self fun x hx =>
        flip_mem_of_mem_cons (hperm.nodup_iff.1 hd') hx (hperm.subset
          (flip_mem_of_crosses (.move (.join hS hj) hg') hn hS hall
            (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))))
    rw [List.append_nil] at hone
    have hred₂ : FreeGroup.IsReduced w :=
      (isReduced_of_crosses hn (hS.trans (.swap ..)) (fun c U h => (hall c U h).swap)
        (L := g.flip :: w) (M := []) (φ := ψ ≫ eqToHom (congrArg (endsObject F) (by simp))) (by
          convert h₂ using 1
          exact ext' (by simp) (comp_eqToHom_heq ..))).tail
    have hw := eq_invRev_of_mk_append (isReduced_of_crosses hn hS hall h₁) hred₂ hone
    rw [FreeGroup.invRev_append] at hw
    obtain rfl : w = f.flip :: FreeGroup.invRev u := by
      simpa [FreeGroup.invRev, TangleEnd.flip] using hw
    let φ₂ : 𝟙_ C ⟶ endsObject F (u ++ ([f] ++ [g.flip.flip])) :=
      φ₁ ≫ eqToHom (congrArg (endsObject F) (by simp))
    let ψ₂ : 𝟙_ C ⟶ endsObject F (f.flip :: (FreeGroup.invRev u ++ [g.flip])) :=
      rotateBlock (endObject F) [g.flip] (f.flip :: FreeGroup.invRev u) ψ ≫
        eqToHom (congrArg (endsObject F) (by simp))
    have hU : Move g.flip.flip S (apply (u ++ [f]) [] φ₁ (bend g _ ψ) :: R) := by
      rw [TangleEnd.flip_flip]; exact .join hS hj
    refine ⟨h₂.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self), fun V hV =>
      hcomm _ _ _ _ hU hg' hV (Move.commutes_of_turn hn φ₂ ψ₂ hS ?_ ?_ hU hV)⟩
    · convert h₁ using 1
      exact ext' (by simp) (comp_eqToHom_heq ..)
    · convert h₂.trans (IsRotation.rotate (F := F) [g.flip] _ ψ) using 1
      exact ext' (by simp) (comp_eqToHom_heq ..)
  -- so every half-edge of the first block is good
  obtain ⟨w, φ, hw⟩ := exists_isRotation_cons ha
  let φ' : 𝟙_ C ⟶ endsObject F (w ++ [a]) := rotateBlock (endObject F) [a] w φ
  have hw' : IsRotation B₁ ⟨_, φ'⟩ := hw.trans (IsRotation.rotate (F := F) [a] w φ)
  have all : ∀ (v u : List (TangleEnd κ)) (g : TangleEnd κ),
      w ++ [a] = u ++ g :: v → Good g := by
    intro v
    induction v with
    | nil =>
      intro u g h
      obtain rfl : a = g := (List.append_inj' h rfl).2 |> fun h => (List.cons.inj h).1
      refine ⟨(hall _ _ hP).elim (fun h => h.2) fun h => ?_, fun U hU =>
        hz.similar (hP.unique hn hU)⟩
      exact absurd rfl ((List.nodup_append.1 hd').2.2 _ ha _ h.1)
    | cons x v ih =>
      intro u g h
      refine step u v g x (φ' ≫ eqToHom (congrArg (endsObject F) (by simp [h]))) ?_
        (ih (u ++ [g]) x (by simpa using h))
      convert hw' using 1
      exact ext' (by simp [h]) (comp_eqToHom_heq ..)
  have good {g : TangleEnd κ} (hg : g ∈ B₁.word) : Good g := by
    obtain ⟨u, v, h⟩ := List.append_of_mem (hw'.mem_iff.1 hg)
    exact all v u g h
  rcases hall _ _ hb with h | h
  · exact (good h.1).2 Q hb
  · obtain ⟨B', hm, -⟩ := exists_join hS h.2 (by simpa using h.1)
    exact ((good h.2).2 _ hm).similar (hm.unique_edge hn (by simp [TangleEnd.flip]) hb)

omit [PivotalCategory C] [IsSpherical C] in
/-- A half-edge of the same edge as one that crosses crosses. -/
theorem Crosses.of_fst_eq {a c : TangleEnd κ} {B₁ B₂ : Block F} (ha : Crosses a B₁ B₂)
    (h : a.1 = c.1) : Crosses c B₁ B₂ := by
  obtain rfl | rfl : c = a ∨ c = a.flip := by
    obtain ⟨e, _ | _⟩ := a <;> obtain ⟨e', _ | _⟩ := c <;> simp_all [TangleEnd.flip]
  · exact ha
  · exact Crosses.flip_left (by rwa [TangleEnd.flip_flip])

/-- Every move of a collection with a value keeps it. -/
theorem Value.of_move {S : List (Block F)} {z : End (𝟙_ C)} (h : Value S z)
    (hn : (darts S).Nodup) {b : TangleEnd κ} {Q : List (Block F)} (hb : Move b S Q) :
    Value Q z := by
  induction hlen : (darts S).length using Nat.strong_induction_on generalizing S z b Q with
  | h n ih =>
    have comm : ∀ c d U V, Move c S U → Value U z → Move d S V → Commutes U V → Value V z := by
      rintro c d U V hc hU hd ⟨c', d', X, Y, hX, hY, hXY⟩
      exact .move hY ((ih _ (by have := hc.length_darts; omega) hU (hc.nodup hn) hX rfl).similar
        hXY)
    cases h with
    | scalar zs hs =>
      have := hb.length_darts
      simp [(hs.darts_perm.length_eq.trans (by rw [darts_map_nil]))] at this
    | @move a _ P _ ha hP =>
      by_cases he : a.1 = b.1
      · exact hP.similar (ha.unique_edge hn he hb)
      by_cases hp : Parallel a b S
      swap
      · exact comm a b P Q ha hP hb (ha.commutes hn he hb hp)
      obtain ⟨B₁, B₂, R, hS, hca, hcb⟩ := hp
      by_cases hall : ∀ c U, Move c S U → Crosses c B₁ B₂
      · rcases hca with ⟨h₁, -⟩ | ⟨h₂, -⟩
        · exact Value.of_crosses hn hS hall comm h₁ ha hP hb
        · exact Value.of_crosses hn (hS.trans (.swap ..)) (fun c U h => (hall c U h).swap) comm
            h₂ ha hP hb
      · push Not at hall
        obtain ⟨c, U, hc, hcS⟩ := hall
        have hU := comm a c P U ha hP hc (ha.commutes hn (fun h => hcS (hca.of_fst_eq h)) hc
          fun ⟨C₁, C₂, R', hS', h₁, h₂⟩ => hcS (Crosses.transfer hn hS hS' hca h₁ h₂))
        exact comm c b U Q hc hU hb (hc.commutes hn (fun h => hcS (hcb.of_fst_eq h.symm)) hb
          fun ⟨C₁, C₂, R', hS', h₁, h₂⟩ => hcS (Crosses.transfer hn hS hS' hcb h₂ h₁))

omit [IsSpherical C] in
/-- Similar collections of empty blocks have the same product. -/
theorem prod_eq_of_similar {zs zs' : List (End (𝟙_ C))}
    (h : Similar (F := F) (zs.map fun z => ⟨[], z⟩) (zs'.map fun z => ⟨[], z⟩)) :
    zs.prod = zs'.prod := by
  obtain ⟨U, hU, hp⟩ := h
  have key : ∀ {L U : List (Block F)}, List.Forall₂ IsRotation L U →
      (∀ B ∈ L, B.word = []) → L = U := by
    intro L U h
    induction h with
    | nil => simp
    | @cons B B' _ _ h _ ih =>
      intro hL
      have hB : B.word = [] := hL _ List.mem_cons_self
      have hB' : B'.word = [] := List.isRotated_nil_iff'.1 (hB ▸ h.isRotated) |>.symm
      rw [h.eq_of_head_eq (by simp [hB]) (by simp [hB, hB']),
        ih fun X hX => hL X (List.mem_cons_of_mem _ hX)]
  obtain rfl := key hU fun B hB => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hB; rfl
  have inj : Function.Injective fun z : End (𝟙_ C) => (⟨[], z⟩ : Block F) := fun x y h => by
    injection h
  exact ((List.map_perm_map_iff inj).1 hp).prod_eq'
    (List.pairwise_of_forall fun x y => HomFinrank.unit_end_comm y x)

/-- A collection has one value at most. -/
theorem Value.unique {S : List (Block F)} {z z' : End (𝟙_ C)} (hn : (darts S).Nodup)
    (h : Value S z) (h' : Value S z') : z = z' := by
  induction h generalizing z' with
  | @scalar S zs hs =>
    cases h' with
    | scalar zs' hs' => exact prod_eq_of_similar (hs.symm.trans hs')
    | move hm =>
      have := hm.length_darts
      simp [(hs.darts_perm.length_eq.trans (by rw [darts_map_nil]))] at this
  | move hm _ ih => exact ih (hm.nodup hn) (h'.of_move hn hm)

omit [IsSpherical C] in
/-- A move is a step between similar collections. -/
theorem Move.exists_step {a : TangleEnd κ} {S T : List (Block F)} (h : Move a S T)
    (hn : (darts S).Nodup) : ∃ S' T', Similar S S' ∧ Step S' T' ∧ Similar T' T := by
  obtain ⟨B, K, R, l, s, t, r, φ, g, hA, hS, hB, hT, -⟩ := h.exists_action
  let φ' : 𝟙_ C ⟶ endsObject F ((r ++ l) ++ (s ++ [])) :=
    rotateBlock (endObject F) (l ++ s) r
      (φ ≫ eqToHom (congrArg (endsObject F) (List.append_assoc l s r).symm)) ≫
      eqToHom (congrArg (endsObject F) (by simp))
  have hB' : IsRotation B ⟨_, φ'⟩ := by
    have h₀ : IsRotation B ⟨(l ++ s) ++ r,
        φ ≫ eqToHom (congrArg (endsObject F) (List.append_assoc l s r).symm)⟩ := by
      convert hB using 1
      exact ext' (List.append_assoc ..) (comp_eqToHom_heq ..)
    convert h₀.trans (IsRotation.rotate (F := F) (l ++ s) r _) using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  have hnB := hB.isRotated.perm.nodup_iff.1 (nodup_of_perm hn hS).1
  have hr : Similar (apply (r ++ l) [] φ' g :: R) T :=
    (Similar.of_isRotation ((hB.symm.trans hB').apply hnB
      (by obtain ⟨⟨u, rfl⟩, -⟩ := hA.segment; exact List.cons_ne_nil _ _) g).symm R).trans hT
  cases hA with
  | close => exact ⟨_, _, (Similar.of_perm hS).trans (.of_isRotation hB' R), .close _ a φ' R, hr⟩
  | join _ ψ hψ =>
    exact ⟨_, _, (Similar.of_perm hS).trans (⟨_, .cons hB' (.cons hψ
      (List.forall₂_same.2 fun B _ => .refl B)), .refl _⟩), .join _ a _ φ' ψ R, hr⟩

omit [IsSpherical C] in
/-- A value is an evaluation. -/
theorem Evaluates.of_value {S : List (Block F)} {z : End (𝟙_ C)} (hn : (darts S).Nodup)
    (h : Value S z) : Evaluates S z := by
  induction h with
  | scalar zs hs => exact .similar hs (.scalar zs)
  | move hm _ ih =>
    obtain ⟨S', T', hS, hst, hT⟩ := hm.exists_step hn
    exact .similar hS (.step hst (.similar hT (ih (hm.nodup hn))))

/-- A collection without repeated half-edges evaluates to one scalar at most. -/
theorem Evaluates.unique {S : List (Block F)} {z z' : End (𝟙_ C)} (hn : (darts S).Nodup)
    (h : Evaluates S z) (h' : Evaluates S z') : z = z' :=
  (Value.of_evaluates h).unique hn (.of_evaluates h')

/-- Every contraction of a collection that evaluates keeps the scalar. -/
theorem Evaluates.of_step {S T : List (Block F)} {z : End (𝟙_ C)} (hn : (darts S).Nodup)
    (h : Evaluates S z) (hs : Step S T) : Evaluates T z := by
  obtain ⟨a, hm⟩ := hs.exists_move
  exact .of_value (hm.nodup hn) ((Value.of_evaluates h).of_move hn hm)

end Block

end Canon.StringNet
