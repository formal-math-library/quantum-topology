import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Apply

/-!
# Moves at an edge

A move at an edge closes it inside a block or joins two blocks along it. In a collection without
repeated half-edges its result is unique up to order and rotation, and does not depend on the
direction in which a joining edge is read.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

namespace Block

/-- The half-edges of a collection of blocks. -/
abbrev darts (S : List (Block F)) : List (TangleEnd κ) := S.flatMap Block.word

/-- `B'` is `B` with the neighbours `a`, `a.flip` closed. -/
inductive Closes (a : TangleEnd κ) (B B' : Block F) : Prop
  | mk (l r : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (l ++ ([a, a.flip] ++ r)))
      (hB : IsRotation B ⟨_, φ⟩) (hB' : IsRotation (apply l r (t := []) φ (capEnd F a)) B')

/-- `B'` is `B₁` and `B₂` joined along the edge of `a`. -/
inductive Joins (a : TangleEnd κ) (B₁ B₂ B' : Block F) : Prop
  | mk (l r : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F (l ++ ([a] ++ r)))
      (w : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w))
      (h₁ : IsRotation B₁ ⟨_, φ⟩) (h₂ : IsRotation B₂ ⟨_, ψ⟩)
      (hB' : IsRotation (apply l r φ (bend a w ψ)) B')

/-- A move at the edge of `a`. -/
inductive Move (a : TangleEnd κ) : List (Block F) → List (Block F) → Prop
  | close {S R : List (Block F)} {B B' : Block F} :
      S.Perm (B :: R) → Closes a B B' → Move a S (B' :: R)
  | join {S R : List (Block F)} {B₁ B₂ B' : Block F} :
      S.Perm (B₁ :: B₂ :: R) → Joins a B₁ B₂ B' → Move a S (B' :: R)

/-- The half-edges before and after a closing. -/
theorem Closes.word_perm {a : TangleEnd κ} {B B' : Block F} (h : Closes a B B') :
    B.word.Perm (a :: a.flip :: B'.word) := by
  obtain ⟨l, r, φ, hB, hB'⟩ := h
  refine hB.isRotated.perm.trans (List.Perm.trans ?_
    ((hB'.isRotated.perm.cons _).cons _))
  simpa [Block.apply] using List.perm_append_comm_assoc l [a, a.flip] r

/-- The half-edges before and after a join. -/
theorem Joins.word_perm {a : TangleEnd κ} {B₁ B₂ B' : Block F} (h : Joins a B₁ B₂ B') :
    (B₁.word ++ B₂.word).Perm (a :: a.flip :: B'.word) := by
  classical
  obtain ⟨l, r, φ, w, ψ, h₁, h₂, hB'⟩ := h
  refine (h₁.isRotated.perm.append h₂.isRotated.perm).trans (List.Perm.trans ?_
    ((hB'.isRotated.perm.cons _).cons _))
  rw [List.perm_iff_count]
  intro x
  simp [Block.apply, List.count_append, List.count_cons]
  omega

/-- The half-edges before and after a move. -/
theorem Move.darts_perm {a : TangleEnd κ} {S T : List (Block F)} (h : Move a S T) :
    (darts S).Perm (a :: a.flip :: darts T) := by
  cases h with
  | close hp h =>
    refine (hp.flatMap_right _).trans ?_
    simpa [darts] using h.word_perm.append_right _
  | join hp h =>
    refine (hp.flatMap_right _).trans ?_
    simpa [darts] using h.word_perm.append_right _

/-- Rotating the blocks of a closing changes nothing. -/
theorem Closes.rotate {a : TangleEnd κ} {B B' C' D' : Block F} (h : Closes a B B')
    (hB : IsRotation B C') (hB' : IsRotation B' D') : Closes a C' D' := by
  obtain ⟨l, r, φ, h, h'⟩ := h
  exact ⟨l, r, φ, hB.symm.trans h, h'.trans hB'⟩

/-- Rotating the blocks of a join changes nothing. -/
theorem Joins.rotate {a : TangleEnd κ} {B₁ B₂ B' C₁ C₂ D' : Block F} (h : Joins a B₁ B₂ B')
    (h₁ : IsRotation B₁ C₁) (h₂ : IsRotation B₂ C₂) (hB' : IsRotation B' D') :
    Joins a C₁ C₂ D' := by
  obtain ⟨l, r, φ, w, ψ, k₁, k₂, h'⟩ := h
  exact ⟨l, r, φ, w, ψ, h₁.symm.trans k₁, h₂.symm.trans k₂, h'.trans hB'⟩

/-- A block closes at an edge to one block. -/
theorem Closes.unique {a : TangleEnd κ} {B B' B'' : Block F} (h : Closes a B B')
    (h' : Closes a B B'') (hn : B.word.Nodup) : IsRotation B' B'' := by
  obtain ⟨l, r, φ, hB, hB'⟩ := h
  obtain ⟨l', r', φ', hC, hC'⟩ := h'
  exact hB'.symm.trans (((hB.symm.trans hC).apply ((hB.isRotated.perm.nodup_iff).1 hn)
    (List.cons_ne_nil _ _) _).trans hC')

/-- Two blocks join along an edge to one block. -/
theorem Joins.unique {a : TangleEnd κ} {B₁ B₂ B' B'' : Block F} (h : Joins a B₁ B₂ B')
    (h' : Joins a B₁ B₂ B'') (hn₁ : B₁.word.Nodup) (hn₂ : B₂.word.Nodup) :
    IsRotation B' B'' := by
  obtain ⟨l, r, φ, w, ψ, h₁, h₂, hB'⟩ := h
  obtain ⟨l', r', φ', w', ψ', k₁, k₂, hC'⟩ := h'
  have he := (h₂.symm.trans k₂).eq_of_head_eq ((h₂.isRotated.perm.nodup_iff).1 hn₂) rfl
  obtain ⟨rfl, hv⟩ : w = w' ∧ HEq ψ ψ' := by
    injection he with hw hv
    exact ⟨(List.cons.inj hw).2, hv⟩
  rw [eq_of_heq hv] at hB'
  exact hB'.symm.trans (((h₁.symm.trans k₁).apply ((h₁.isRotated.perm.nodup_iff).1 hn₁)
    (List.cons_ne_nil _ _) _).trans hC')

/-- Bending either of two blocks through the other gives one cyclic block. -/
theorem isRotation_apply_bend_flip : ∀ (a : TangleEnd κ) {u w : List (TangleEnd κ)}
    (χ : 𝟙_ C ⟶ endsObject F (a :: u)) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)),
    IsRotation (apply [] w (s := [a.flip]) ψ (bend a.flip u
        (χ ≫ eqToHom (congrArg (endsObject F) (by simp : a :: u = a.flip.flip :: u)))))
      (apply [] u (s := [a]) χ (bend a w ψ))
  | (e, d), u, w, χ, ψ => by
    have key : ∀ (b : TangleEnd κ) (χ : 𝟙_ C ⟶ endsObject F (b :: u))
        (g : endsObject F [b] ⟶ endsObject F w),
        IsRotation (⟨u ++ w, rotateBlock (endObject F) [b] u χ ≫ padLeft F u g⟩ : Block F)
          (apply [] u χ g) := by
      intro b χ g
      refine IsRotation.symm ?_
      have h := IsRotation.rotate (F := F) w u (χ ≫ padRight F g u)
      rw [show rotateBlock (endObject F) w u (χ ≫ padRight F g u) =
        rotateBlock (endObject F) [b] u χ ≫ padLeft F u g from
          rotateBlock_comp_padRight F u (l := [b]) χ g] at h
      have he : (⟨w ++ u, χ ≫ padRight F g u⟩ : Block F) = apply [] u (s := [b]) χ g :=
        ext' rfl (heq_of_eq (congrArg (χ ≫ ·) (padEnds_nil_left F (s := [b]) u g).symm))
      exact he ▸ h
    refine IsRotation.trans ?_ (key (e, d) χ (bend (e, d) w ψ))
    have hs := comp_bend_eq_comp_bendLast (F := F) (e, d) (u := u)
      (rotateBlock (endObject F) [(e, d)] u χ) ψ
    convert IsRotation.refl (F := F) _ using 1
    refine ext' (by simp [Block.apply]) ?_
    refine hs.trans ?_
    refine endsComp_heq F (s := []) (s' := []) rfl rfl rfl HEq.rfl ?_
    refine HEq.trans ?_ (heq_of_eq (padEnds_nil_left F (s := [TangleEnd.flip (e, d)]) (t := u)
      w (bend (TangleEnd.flip (e, d)) u _)).symm)
    cases d
    · exact heq_of_eq (congrArg (padRight F · w) (eq_of_heq ((heq_of_eq (congrArg
        (bendLast (e, false) u) (congrArg (rotateBlock (endObject F) [(e, false)] u)
          (Category.comp_id χ).symm))).trans (bendLast_rotateBlock (F := F) (e, true) _))))
    · exact heq_of_eq (congrArg (padRight F · w) (eq_of_heq ((heq_of_eq (congrArg
        (bendLast (e, true) u) (congrArg (rotateBlock (endObject F) [(e, true)] u)
          (Category.comp_id χ).symm))).trans (bendLast_rotateBlock (F := F) (e, false) _))))

/-- A join may be read in either direction of its edge. -/
theorem Joins.symm {a : TangleEnd κ} {B₁ B₂ B' : Block F} (h : Joins a B₁ B₂ B') :
    Joins a.flip B₂ B₁ B' := by
  obtain ⟨l, r, φ, w, ψ, h₁, h₂, hB'⟩ := h
  let χ : 𝟙_ C ⟶ endsObject F (a :: (r ++ l)) :=
    rotateBlock (endObject F) l ([a] ++ r) φ ≫
      eqToHom (congrArg (endsObject F) (by simp : ([a] ++ r) ++ l = a :: (r ++ l)))
  have hχ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, χ ≫ eqToHom (congrArg (endsObject F)
      (by simp : a :: (r ++ l) = a.flip.flip :: (r ++ l)))⟩ := by
    convert IsRotation.rotate (F := F) l ([a] ++ r) φ using 1
    exact ext' (by simp) ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..))
  refine ⟨[], w, ψ, r ++ l, _, h₂, h₁.trans hχ,
    (isRotation_apply_bend_flip a χ ψ).trans (IsRotation.trans ?_ hB')⟩
  exact (apply_front l r φ (bend a w ψ)).symm

/-- The half-edge of a closing is in its block. -/
theorem Closes.mem {a : TangleEnd κ} {B B' : Block F} (h : Closes a B B') :
    a ∈ B.word ∧ a.flip ∈ B.word :=
  ⟨h.word_perm.symm.subset (by simp), h.word_perm.symm.subset (by simp)⟩

/-- The half-edges of a join are in its blocks. -/
theorem Joins.mem {a : TangleEnd κ} {B₁ B₂ B' : Block F} (h : Joins a B₁ B₂ B') :
    a ∈ B₁.word ∧ a.flip ∈ B₂.word := by
  obtain ⟨l, r, φ, w, ψ, h₁, h₂, hB'⟩ := h
  exact ⟨h₁.mem_iff.2 (by simp), h₂.mem_iff.2 (by simp)⟩

/-- Similar collections have the same half-edges. -/
theorem Similar.darts_perm {S T : List (Block F)} (h : Similar S T) :
    (darts S).Perm (darts T) := by
  obtain ⟨U, hU, hp⟩ := h
  refine List.Perm.trans ?_ (hp.flatMap_right _)
  clear hp
  induction hU with
  | nil => rfl
  | cons h _ ih => simpa [darts] using h.isRotated.perm.append ih

omit [PivotalCategory C] in
/-- In a collection without repeated half-edges the block of a half-edge is determined. -/
theorem eq_of_mem_of_perm {S R R' : List (Block F)} {B B' : Block F} (hn : (darts S).Nodup)
    (h : S.Perm (B :: R)) (h' : S.Perm (B' :: R')) {a : TangleEnd κ} (ha : a ∈ B.word)
    (ha' : a ∈ B'.word) : B = B' ∧ R.Perm R' := by
  have hd : (darts (B :: R)).Nodup := (h.flatMap_right _).nodup_iff.1 hn
  rcases List.mem_cons.1 ((h'.symm.trans h).subset List.mem_cons_self) with he | hR
  · exact ⟨he.symm, (List.perm_cons B).1 (he ▸ h.symm.trans h')⟩
  · rw [darts, List.flatMap_cons, List.nodup_append] at hd
    exact absurd rfl (hd.2.2 a ha a (List.mem_flatMap.2 ⟨B', hR, ha'⟩))

omit [PivotalCategory C] in
/-- A block of a collection without repeated half-edges has none. -/
theorem nodup_of_perm {S R : List (Block F)} {B : Block F} (hn : (darts S).Nodup)
    (h : S.Perm (B :: R)) : B.word.Nodup ∧ (darts R).Nodup := by
  have hd := (h.flatMap_right Block.word).nodup_iff.1 hn
  rw [List.flatMap_cons, List.nodup_append] at hd
  exact ⟨hd.1, hd.2.1⟩

/-- The result of a move has no repeated half-edges. -/
theorem Move.nodup {a : TangleEnd κ} {S T : List (Block F)} (h : Move a S T)
    (hn : (darts S).Nodup) : (darts T).Nodup :=
  (List.nodup_cons.1 (List.nodup_cons.1 (h.darts_perm.nodup_iff.1 hn)).2).2

/-- A move uses up two half-edges. -/
theorem Move.length_darts {a : TangleEnd κ} {S T : List (Block F)} (h : Move a S T) :
    (darts T).length + 2 = (darts S).length := by
  simp [h.darts_perm.length_eq]

/-- Moves pass to similar collections. -/
theorem Move.similar {a : TangleEnd κ} {S S' T : List (Block F)} (hs : Similar S S')
    (h : Move a S T) : ∃ T', Move a S' T' ∧ Similar T T' := by
  have transfer {L : List (Block F)} (hp : S.Perm L) :
      ∃ L', List.Forall₂ IsRotation L L' ∧ L'.Perm S' := by
    obtain ⟨U, hU, hUS⟩ := hs
    obtain ⟨V, hV, hVU⟩ := List.perm_comp_forall₂ hp.symm hU
    exact ⟨V, hV, hVU.trans hUS⟩
  cases h with
  | close hp h =>
    obtain ⟨L', hL, hL'⟩ := transfer hp
    cases hL with
    | cons hB hR =>
      exact ⟨_, .close hL'.symm (h.rotate hB (.refl _)), ⟨_, .cons (.refl _) hR, .refl _⟩⟩
  | join hp h =>
    obtain ⟨L', hL, hL'⟩ := transfer hp
    cases hL with
    | cons h₁ hR =>
      cases hR with
      | cons h₂ hR =>
        exact ⟨_, .join hL'.symm (h.rotate h₁ h₂ (.refl _)), ⟨_, .cons (.refl _) hR, .refl _⟩⟩

/-- Only one move at a half-edge, up to order and rotation. -/
theorem Move.unique {a : TangleEnd κ} {S T T' : List (Block F)} (hn : (darts S).Nodup)
    (h : Move a S T) (h' : Move a S T') : Similar T T' := by
  have same {B B' : Block F} {R R' : List (Block F)} (hB : IsRotation B B') (hR : R.Perm R') :
      Similar (B :: R) (B' :: R') :=
    (Similar.of_isRotation hB R).trans (.of_perm (hR.cons B'))
  cases h with
  | close hp h =>
    cases h' with
    | close hp' h' =>
      obtain ⟨rfl, hR⟩ := eq_of_mem_of_perm hn hp hp' h.mem.1 h'.mem.1
      exact same (h.unique h' (nodup_of_perm hn hp).1) hR
    | join hp' h' =>
      obtain ⟨rfl, hR⟩ := eq_of_mem_of_perm hn hp hp' h.mem.1 h'.mem.1
      refine absurd rfl ((List.nodup_append.1 ?_).2.2 _ h.mem.2 _ h'.mem.2)
      have hd := (nodup_of_perm hn hp').2
      have hd' := (hp'.flatMap_right Block.word).nodup_iff.1 hn
      rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hd'
      exact hd'.sublist (List.sublist_append_left _ _)
  | join hp h =>
    cases h' with
    | close hp' h' =>
      obtain ⟨rfl, hR⟩ := eq_of_mem_of_perm hn hp hp' h.mem.1 h'.mem.1
      refine absurd rfl ((List.nodup_append.1 ?_).2.2 _ h'.mem.2 _ h.mem.2)
      have hd' := (hp.flatMap_right Block.word).nodup_iff.1 hn
      rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hd'
      exact hd'.sublist (List.sublist_append_left _ _)
    | join hp' h' =>
      obtain ⟨rfl, hR⟩ := eq_of_mem_of_perm hn hp hp' h.mem.1 h'.mem.1
      obtain ⟨rfl, hR'⟩ := eq_of_mem_of_perm (nodup_of_perm hn hp).2 (.refl _) hR h.mem.2 h'.mem.2
      exact same (h.unique h' (nodup_of_perm hn hp).1
        (nodup_of_perm (nodup_of_perm hn hp).2 (.refl _)).1) hR'

/-- A step is a move. -/
theorem Step.exists_move {S T : List (Block F)} (h : Step S T) : ∃ a, Move a S T := by
  cases h with
  | close u a φ R => exact ⟨a, .close (.refl _) ⟨u, [], φ, .refl _, .refl _⟩⟩
  | join u a w φ ψ R => exact ⟨a, .join (.refl _) ⟨u, [], φ, w, ψ, .refl _, .refl _, .refl _⟩⟩

end Block

end Canon.StringNet
