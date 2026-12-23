import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Closing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Move

/-!
# Moves at two edges

In a collection without repeated half-edges two moves at one edge have similar results, and two
moves at different edges can be continued to similar collections, except perhaps when both edges
run between the same two blocks.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C}

namespace Block

/-- Two collections have moves to similar collections. -/
def Commutes (P Q : List (Block F)) : Prop :=
  ∃ c d R R', Move c P R ∧ Move d Q R' ∧ Similar R R'

/-- Commuting passes to similar collections. -/
theorem Commutes.similar {P P' Q Q' : List (Block F)} (h : Commutes P Q) (hP : Similar P P')
    (hQ : Similar Q Q') : Commutes P' Q' := by
  obtain ⟨c, d, R, R', hc, hd, hR⟩ := h
  obtain ⟨R₁, hc₁, hR₁⟩ := hc.similar hP
  obtain ⟨R₂, hd₂, hR₂⟩ := hd.similar hQ
  exact ⟨c, d, R₁, R₂, hc₁, hd₂, hR₁.symm.trans (hR.trans hR₂)⟩

/-- The morphism of a move at `a` on a segment of one block, and the blocks that it uses up. -/
inductive Action (a : TangleEnd κ) :
    {s t : List (TangleEnd κ)} → (endsObject F s ⟶ endsObject F t) → List (Block F) → Prop
  | close : Action a (s := [a, a.flip]) (t := []) (capEnd F a) []
  | join {B : Block F} (w : List (TangleEnd κ)) (ψ : 𝟙_ C ⟶ endsObject F (a.flip :: w)) :
      IsRotation B ⟨_, ψ⟩ → Action a (s := [a]) (t := w) (bend a w ψ) [B]

/-- An action gives a move. -/
theorem Action.move {a : TangleEnd κ} {s t : List (TangleEnd κ)}
    {g : endsObject F s ⟶ endsObject F t} {K : List (Block F)} (ha : Action a g K)
    {S R : List (Block F)} {B : Block F} {l r : List (TangleEnd κ)}
    {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))} (hS : S.Perm (B :: (K ++ R)))
    (hB : IsRotation B ⟨_, φ⟩) : Move a S (apply l r φ g :: R) := by
  cases ha with
  | close => exact .close hS ⟨l, r, φ, hB, .refl _⟩
  | join _ _ h => exact .join hS ⟨l, r, φ, _, _, hB, h, .refl _⟩

/-- The segment of an action starts with its half-edge and belongs to its edge. -/
theorem Action.segment {a : TangleEnd κ} {s t : List (TangleEnd κ)}
    {g : endsObject F s ⟶ endsObject F t} {K : List (Block F)} (ha : Action a g K) :
    (∃ s', s = a :: s') ∧ ∀ x ∈ s, x.1 = a.1 := by
  cases ha <;> simp [TangleEnd.flip]

/-- The blocks used up by an action contain the other half-edge. -/
theorem Action.flip_mem {a : TangleEnd κ} {s t : List (TangleEnd κ)}
    {g : endsObject F s ⟶ endsObject F t} {K : List (Block F)} (ha : Action a g K)
    {B : Block F} (hB : B ∈ K) : a.flip ∈ B.word := by
  cases ha with
  | close => simp at hB
  | join _ _ h =>
    obtain rfl := List.mem_singleton.1 hB
    exact h.mem_iff.2 List.mem_cons_self

/-- Every move is an action, and one that uses up a block may be read in either direction. -/
theorem Move.exists_action {a : TangleEnd κ} {S P : List (Block F)} (h : Move a S P) :
    ∃ (B : Block F) (K R : List (Block F)) (l s t r : List (TangleEnd κ))
      (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))) (g : endsObject F s ⟶ endsObject F t),
      Action a g K ∧ S.Perm (B :: (K ++ R)) ∧ IsRotation B ⟨_, φ⟩ ∧
        Similar (apply l r φ g :: R) P ∧ (K ≠ [] → Move a.flip S P) := by
  cases h with
  | close hp h =>
    obtain ⟨l, r, φ, hB, hB'⟩ := h
    exact ⟨_, [], _, l, _, _, r, φ, _, .close, hp, hB, .of_isRotation hB' _, fun h => absurd rfl h⟩
  | join hp h =>
    have hf := Move.join (hp.trans (.swap ..)) h.symm
    obtain ⟨l, r, φ, w, ψ, h₁, h₂, hB'⟩ := h
    exact ⟨_, [_], _, l, _, _, r, φ, _, .join w ψ h₂, hp, h₁, .of_isRotation hB' _, fun _ => hf⟩

omit [PivotalCategory C] in
/-- What two decompositions of one list leave has a common part. -/
theorem exists_perm_append_of_disjoint {α : Type*} : ∀ {Y X R R' : List α},
    (X ++ R).Perm (Y ++ R') → (∀ y ∈ Y, y ∉ X) → ∃ R₀, R.Perm (Y ++ R₀) ∧ R'.Perm (X ++ R₀)
  | [], X, R, R', h, _ => ⟨R, .refl _, h.symm⟩
  | y :: Y, X, R, R', h, hd => by
    have hy : y ∈ R :=
      (List.mem_append.1 (h.symm.subset List.mem_cons_self)).resolve_left (hd y List.mem_cons_self)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
    have h' : (X ++ (u ++ v)).Perm (Y ++ R') :=
      (List.perm_cons y).1 ((List.perm_middle.symm.trans
        ((List.perm_middle (a := y)).symm.append_left X)).trans h)
    obtain ⟨R₀, h₁, h₂⟩ := exists_perm_append_of_disjoint h'
      fun z hz => hd z (List.mem_cons_of_mem _ hz)
    exact ⟨R₀, List.perm_middle.trans (h₁.cons y), h₂⟩

/-- Two separate segments of a cyclic word without repetition lie apart in one linear reading. -/
theorem IsRotation.exists_split {B B' : Block F} (h : IsRotation B B') (hn : B.word.Nodup)
    {s m s' n : List (TangleEnd κ)} (hB : B.word = s ++ m) (hB' : B'.word = s' ++ n)
    (hs : s ≠ []) (hs' : s' ≠ []) (hd : ∀ x ∈ s', x ∉ s) : ∃ x y, m = x ++ (s' ++ y) := by
  obtain ⟨p, q, φ⟩ := h
  obtain ⟨z, s', rfl⟩ := List.exists_cons_of_ne_nil hs'
  simp only at hB hB'
  rcases List.append_eq_append_iff.1 hB with ⟨q₁, rfl, rfl⟩ | ⟨p₁, rfl, rfl⟩
  · rcases q₁ with _ | ⟨c, q₁⟩
    · rcases List.append_eq_append_iff.1 hB' with ⟨w, hw, -⟩ | ⟨y, hy, -⟩
      · rcases w with _ | ⟨c, w⟩
        · exact ⟨[], [], by simpa using hw.symm⟩
        · exact absurd (by simp_all) (hd c (by simp [hw]))
      · exact ⟨[], y, by simpa using hy⟩
    · simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hB'
      exact absurd (by simp) (hd z List.mem_cons_self |> fun h => hB'.1 ▸ h)
  · rcases List.append_eq_append_iff.1 hB' with ⟨w, hw, hw'⟩ | ⟨y, rfl, -⟩
    · rcases w with _ | ⟨c, w⟩
      · exact ⟨p₁, [], by simp_all⟩
      · obtain ⟨d, s, rfl⟩ := List.exists_cons_of_ne_nil hs
        simp only [List.cons_append, List.cons.injEq] at hw'
        obtain rfl := hw'.1
        exact absurd List.mem_cons_self (hd d (by simp [hw]))
    · exact ⟨p₁, y, by simp⟩

/-- Actions on two segments of one block can be made in either order. -/
theorem exists_apply_apply {B : Block F} (hn : B.word.Nodup)
    {l r s t l' r' s' t' : List (TangleEnd κ)} {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))}
    {φ' : 𝟙_ C ⟶ endsObject F (l' ++ (s' ++ r'))} (h : IsRotation B ⟨_, φ⟩)
    (h' : IsRotation B ⟨_, φ'⟩) (hs : s ≠ []) (hs' : s' ≠ []) (hd : ∀ x ∈ s', x ∉ s)
    (g : endsObject F s ⟶ endsObject F t) (g' : endsObject F s' ⟶ endsObject F t') :
    ∃ (L R L' R' : List (TangleEnd κ)) (χ : 𝟙_ C ⟶ endsObject F (L ++ (s' ++ R)))
      (χ' : 𝟙_ C ⟶ endsObject F (L' ++ (s ++ R'))),
      IsRotation (apply l r φ g) ⟨_, χ⟩ ∧ IsRotation (apply l' r' φ' g') ⟨_, χ'⟩ ∧
        IsRotation (apply L R χ g') (apply L' R' χ' g) := by
  have f := h.trans (IsRotation.rotate (F := F) l (s ++ r) φ)
  have f' := h'.trans (IsRotation.rotate (F := F) l' (s' ++ r') φ')
  obtain ⟨x, y, hxy⟩ := (f.symm.trans f').exists_split ((f.isRotated.perm.nodup_iff).1 hn)
    (s := s) (m := r ++ l) (s' := s') (n := r' ++ l') (by simp) (by simp) hs hs' hd
  let φ₀ : 𝟙_ C ⟶ endsObject F ([] ++ (s ++ (x ++ (s' ++ y)))) :=
    rotateBlock (endObject F) l (s ++ r) φ ≫
      eqToHom (congrArg (endsObject F)
        (by simp [← hxy] : (s ++ r) ++ l = [] ++ (s ++ (x ++ (s' ++ y)))))
  let φ₁ : 𝟙_ C ⟶ endsObject F ((s ++ x) ++ (s' ++ y)) :=
    φ₀ ≫ eqToHom (congrArg (endsObject F) (by simp))
  have h₀ : IsRotation B ⟨_, φ₀⟩ := by
    convert f using 1
    exact ext' (by simp [← hxy]) (comp_eqToHom_heq ..)
  have h₁ : IsRotation B ⟨_, φ₁⟩ := by
    convert h₀ using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  have k := (h.symm.trans h₀).apply (h.isRotated.perm.nodup_iff.1 hn) hs g
  have k' := (h'.symm.trans h₁).apply (h'.isRotated.perm.nodup_iff.1 hn) hs' g'
  refine ⟨t ++ x, y, [], x ++ (t' ++ y), (apply [] (x ++ (s' ++ y)) φ₀ g).vector ≫
      eqToHom (congrArg (endsObject F) (List.append_assoc t x (s' ++ y)).symm),
    (apply (s ++ x) y φ₁ g').vector ≫ eqToHom (congrArg (endsObject F)
      (List.append_assoc s x (t' ++ y))),
    ?_, ?_, ?_⟩
  · convert k using 1
    exact ext' (List.append_assoc t x (s' ++ y)) (comp_eqToHom_heq ..)
  · convert k' using 1
    exact ext' (List.append_assoc s x (t' ++ y)).symm (comp_eqToHom_heq ..)
  · convert IsRotation.refl (F := F) _ using 1
    exact (apply_comm (l := []) (m := x) φ₀ g g').symm

/-- Two moves on one block. -/
theorem Action.commutes_of_eq {a b : TangleEnd κ} (hne : a.1 ≠ b.1)
    {s t : List (TangleEnd κ)} {g : endsObject F s ⟶ endsObject F t} {K : List (Block F)}
    (ha : Action a g K) {s' t' : List (TangleEnd κ)} {g' : endsObject F s' ⟶ endsObject F t'}
    {K' : List (Block F)} (hb : Action b g' K') {B : Block F} (hn : B.word.Nodup)
    {l r l' r' : List (TangleEnd κ)} {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))}
    {φ' : 𝟙_ C ⟶ endsObject F (l' ++ (s' ++ r'))} (h : IsRotation B ⟨_, φ⟩)
    (h' : IsRotation B ⟨_, φ'⟩) (R : List (Block F)) :
    Commutes (apply l r φ g :: (K' ++ R)) (apply l' r' φ' g' :: (K ++ R)) := by
  obtain ⟨⟨u, hu⟩, hs⟩ := ha.segment
  obtain ⟨⟨u', hu'⟩, hs'⟩ := hb.segment
  obtain ⟨L, R₁, L', R₂, χ, χ', hχ, hχ', hr⟩ := exists_apply_apply hn h h' (by simp [hu])
    (by simp [hu']) (fun x hx hx' => hne ((hs x hx').symm.trans (hs' x hx))) g g'
  exact ⟨b, a, _, _, hb.move (.refl _) hχ, ha.move (.refl _) hχ', .of_isRotation hr R⟩

/-- Two moves on separate blocks. -/
theorem Action.commutes_of_disjoint {a b : TangleEnd κ}
    {s t : List (TangleEnd κ)} {g : endsObject F s ⟶ endsObject F t} {K : List (Block F)}
    (ha : Action a g K) {s' t' : List (TangleEnd κ)} {g' : endsObject F s' ⟶ endsObject F t'}
    {K' : List (Block F)} (hb : Action b g' K') {B B' : Block F}
    {l r l' r' : List (TangleEnd κ)} {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))}
    {φ' : 𝟙_ C ⟶ endsObject F (l' ++ (s' ++ r'))} (h : IsRotation B ⟨_, φ⟩)
    (h' : IsRotation B' ⟨_, φ'⟩) (R : List (Block F)) :
    Commutes (apply l r φ g :: (B' :: K' ++ R)) (apply l' r' φ' g' :: (B :: K ++ R)) :=
  ⟨b, a, _, _, hb.move (R := apply l r φ g :: R)
      ((List.perm_middle (l₁ := B' :: K') (a := apply l r φ g)).symm.trans (by simp)) h',
    ha.move (R := apply l' r' φ' g' :: R)
      ((List.perm_middle (l₁ := B :: K) (a := apply l' r' φ' g')).symm.trans (by simp)) h,
    .of_perm (.swap ..)⟩

/-- The edge of `a` has an end in each of two blocks. -/
def Crosses (a : TangleEnd κ) (B₁ B₂ : Block F) : Prop :=
  a ∈ B₁.word ∧ a.flip ∈ B₂.word ∨ a ∈ B₂.word ∧ a.flip ∈ B₁.word

/-- Both edges run between the same two blocks. -/
def Parallel (a b : TangleEnd κ) (S : List (Block F)) : Prop :=
  ∃ B₁ B₂ R, S.Perm (B₁ :: B₂ :: R) ∧ Crosses a B₁ B₂ ∧ Crosses b B₁ B₂

omit [PivotalCategory C] in
/-- Reading an edge in the other direction does not change what it runs between. -/
theorem Crosses.flip_left {a : TangleEnd κ} {B₁ B₂ : Block F} (h : Crosses a.flip B₁ B₂) :
    Crosses a B₁ B₂ := by
  simp only [Crosses, TangleEnd.flip_flip] at h ⊢
  tauto

omit [PivotalCategory C] in
/-- A block of a collection without repeated half-edges is determined by any of its half-edges. -/
theorem eq_of_mem_of_mem {S : List (Block F)} (hn : (darts S).Nodup) {B B' : Block F}
    (hB : B ∈ S) (hB' : B' ∈ S) {a : TangleEnd κ} (ha : a ∈ B.word) (ha' : a ∈ B'.word) :
    B = B' := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hB
  obtain ⟨u', v', h'⟩ := List.append_of_mem hB'
  exact (eq_of_mem_of_perm hn List.perm_middle ((List.Perm.of_eq h').trans List.perm_middle) ha
    ha').1

/-- Two moves whose half-edges lie in one block commute. -/
theorem Move.commutes_of_mem {a b : TangleEnd κ} {S P Q : List (Block F)} (hn : (darts S).Nodup)
    (hne : a.1 ≠ b.1) (ha : Move a S P) (hb : Move b S Q) (hp : ¬ Parallel a b S) {X : Block F}
    (hX : X ∈ S) (haX : a ∈ X.word) (hbX : b ∈ X.word) : Commutes P Q := by
  obtain ⟨B, K, R, l, s, t, r, φ, g, hA, hS, hB, hP, -⟩ := ha.exists_action
  obtain ⟨B', K', R', l', s', t', r', φ', g', hA', hS', hB', hQ, -⟩ := hb.exists_action
  have mem {a : TangleEnd κ} {s t : List (TangleEnd κ)} {g : endsObject F s ⟶ endsObject F t}
      {K : List (Block F)} {l r : List (TangleEnd κ)} {B : Block F}
      {φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))} (hA : Action a g K)
      (hB : IsRotation B ⟨_, φ⟩) : a ∈ B.word := by
    obtain ⟨⟨u, rfl⟩, -⟩ := hA.segment
    exact hB.mem_iff.2 (by simp)
  obtain rfl := eq_of_mem_of_mem hn (hS.symm.subset List.mem_cons_self) hX (mem hA hB) haX
  obtain rfl := eq_of_mem_of_mem hn (hS'.symm.subset List.mem_cons_self) hX (mem hA' hB') hbX
  have hd : ∀ y ∈ K', y ∉ K := fun y hy hy' => by
    obtain ⟨u, v, huv⟩ := List.append_of_mem (List.mem_append_left R hy')
    exact hp ⟨_, y, u ++ v, hS.trans (((List.Perm.of_eq huv).trans List.perm_middle).cons _),
      .inl ⟨haX, hA.flip_mem hy'⟩, .inl ⟨hbX, hA'.flip_mem hy⟩⟩
  obtain ⟨R₀, h₁, h₂⟩ := exists_perm_append_of_disjoint
    ((List.perm_cons _).1 (hS.symm.trans hS')) hd
  exact (hA.commutes_of_eq hne hA' (nodup_of_perm hn hS).1 hB hB' R₀).similar
    ((Similar.of_perm (h₁.cons _)).symm.trans hP) ((Similar.of_perm (h₂.cons _)).symm.trans hQ)

/-- Two moves at different edges commute unless the edges run between the same two blocks. -/
theorem Move.commutes {a b : TangleEnd κ} {S P Q : List (Block F)} (hn : (darts S).Nodup)
    (hne : a.1 ≠ b.1) (ha : Move a S P) (hb : Move b S Q) (hp : ¬ Parallel a b S) :
    Commutes P Q := by
  obtain ⟨B, K, R, l, s, t, r, φ, g, hA, hS, hB, hP, ha'⟩ := ha.exists_action
  obtain ⟨B', K', R', l', s', t', r', φ', g', hA', hS', hB', hQ, hb'⟩ := hb.exists_action
  have haB : a ∈ B.word := by
    obtain ⟨⟨u, rfl⟩, -⟩ := hA.segment
    exact hB.mem_iff.2 (by simp)
  have hbB : b ∈ B'.word := by
    obtain ⟨⟨u, rfl⟩, -⟩ := hA'.segment
    exact hB'.mem_iff.2 (by simp)
  have hpa : ¬ Parallel a.flip b S := fun ⟨B₁, B₂, R, h, h₁, h₂⟩ =>
    hp ⟨B₁, B₂, R, h, h₁.flip_left, h₂⟩
  have hpb {a : TangleEnd κ} (hp : ¬ Parallel a b S) : ¬ Parallel a b.flip S :=
    fun ⟨B₁, B₂, R, h, h₁, h₂⟩ => hp ⟨B₁, B₂, R, h, h₁, h₂.flip_left⟩
  have hBS : B ∈ S := hS.symm.subset List.mem_cons_self
  by_cases hd : ∀ y ∈ B' :: K', y ∉ B :: K
  · obtain ⟨R₀, h₁, h₂⟩ := exists_perm_append_of_disjoint (X := B :: K) (Y := B' :: K')
      (hS.symm.trans hS') hd
    exact (hA.commutes_of_disjoint hA' hB hB' R₀).similar
      ((Similar.of_perm (h₁.cons _)).symm.trans hP) ((Similar.of_perm (h₂.cons _)).symm.trans hQ)
  · push Not at hd
    obtain ⟨X, hX', hX⟩ := hd
    have hXS : X ∈ S := hS.symm.subset (List.mem_cons.2
      ((List.mem_cons.1 hX).imp_right (List.mem_append_left R)))
    rcases List.mem_cons.1 hX with rfl | hK <;> rcases List.mem_cons.1 hX' with rfl | hK'
    · exact ha.commutes_of_mem hn hne hb hp hBS haB hbB
    · exact ha.commutes_of_mem hn (b := b.flip) hne (hb' (List.ne_nil_of_mem hK')) (hpb hp) hXS
        haB (hA'.flip_mem hK')
    · exact (ha' (List.ne_nil_of_mem hK)).commutes_of_mem hn (a := a.flip) hne hb hpa hXS
        (hA.flip_mem hK) hbB
    · exact (ha' (List.ne_nil_of_mem hK)).commutes_of_mem hn (a := a.flip) (b := b.flip) hne
        (hb' (List.ne_nil_of_mem hK')) (hpb hpa) hXS (hA.flip_mem hK) (hA'.flip_mem hK')

/-- Closing a block of two opposite half-edges gives one block, whichever comes first. -/
theorem Closes.isRotation_flip [IsSpherical C] {a : TangleEnd κ} {B B' B'' : Block F}
    (hn : B.word.Nodup) (h : Closes a B B') (h' : Closes a.flip B B'') : IsRotation B' B'' := by
  obtain ⟨l, r, φ, hB, hB'⟩ := h
  obtain ⟨l', r', φ', hC, hC'⟩ := h'
  have f := hB.trans (IsRotation.rotate (F := F) l ([a, a.flip] ++ r) φ)
  have f' := hC.trans (IsRotation.rotate (F := F) l' ([a.flip, a.flip.flip] ++ r') φ')
  obtain ⟨p, q, hpq, hqp⟩ : ∃ p q, [a, a.flip] ++ (r ++ l) = p ++ q ∧
      [a.flip, a] ++ (r' ++ l') = q ++ p := by
    have h := f.symm.trans f'
    generalize hX : (⟨_, rotateBlock (endObject F) l ([a, a.flip] ++ r) φ⟩ : Block F) = X at h
    generalize hY : (⟨_, rotateBlock (endObject F) l' ([a.flip, a.flip.flip] ++ r') φ'⟩ :
      Block F) = Y at h
    obtain ⟨p, q, χ⟩ := h
    exact ⟨p, q, by simpa using congrArg Block.word hX, by simpa using congrArg Block.word hY⟩
  have hnd : ([a, a.flip] ++ (r ++ l)).Nodup := by simpa using f.isRotated.perm.nodup_iff.1 hn
  obtain ⟨hr, hl⟩ : r = [] ∧ l = [] := by
    rw [← List.append_eq_nil_iff]
    generalize r ++ l = m at hpq hnd ⊢
    generalize r' ++ l' = n at hqp
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      at hpq hqp hnd
    rcases p with _ | ⟨c, _ | ⟨d, p⟩⟩
    · obtain rfl : _ = q := hpq
      exact absurd (List.cons.inj hqp).1.symm hnd.1.1
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hpq
      rcases m with _ | ⟨e, m⟩
      · rfl
      · obtain ⟨rfl, -⟩ := List.cons.inj (List.cons.inj hqp).2
        exact absurd List.mem_cons_self hnd.1.2
    · simp only [List.cons_append, List.cons.injEq] at hpq
      obtain ⟨rfl, rfl, rfl⟩ := hpq
      rcases q with _ | ⟨e, q⟩
      · exact absurd (List.cons.inj hqp).1.symm hnd.1.1
      · obtain ⟨rfl, -⟩ := List.cons.inj hqp
        exact absurd (List.mem_append_right p List.mem_cons_self) hnd.2.1
  subst hr hl
  refine hB'.symm.trans (IsRotation.trans ?_ hC')
  let χ : 𝟙_ C ⟶ endsObject F [a, a.flip] := φ
  let χ' : 𝟙_ C ⟶ endsObject F ([] ++ ([a.flip, a.flip.flip] ++ [])) :=
    rotateBlock (endObject F) [a] [a.flip] χ ≫
      eqToHom (congrArg (endsObject F) (by simp))
  have hχ : IsRotation B ⟨_, χ'⟩ := by
    convert hB.trans (IsRotation.rotate (F := F) [a] [a.flip] χ) using 1
    exact ext' (by simp) (comp_eqToHom_heq ..)
  refine IsRotation.trans ?_ ((hχ.symm.trans hC).apply (t := [])
    (hχ.isRotated.perm.nodup_iff.1 hn) (List.cons_ne_nil _ _) _)
  convert IsRotation.refl (F := F) _ using 1
  refine ext' (by simp [Block.apply]) ?_
  refine (endsComp_heq F (s := []) (s' := []) rfl rfl rfl HEq.rfl (padEnds_nil_nil _)).trans ?_
  refine HEq.trans ?_ ((heq_of_eq (capEnd_rotateBlock a χ)).symm.trans
    (endsComp_heq F (s := []) (s' := []) (u := []) (u' := []) (f := χ) (f' := φ)
      (g := capEnd F a) (g' := padEnds F [] [] (s := [a, a.flip]) (t := []) (capEnd F a))
      rfl rfl rfl HEq.rfl
      (padEnds_nil_nil (F := F) (s := [a, a.flip]) (t := []) (capEnd F a)).symm))
  exact HEq.rfl

/-- Two moves at one edge have similar results. -/
theorem Move.unique_edge [IsSpherical C] {a b : TangleEnd κ} {S P Q : List (Block F)}
    (hn : (darts S).Nodup) (he : a.1 = b.1) (ha : Move a S P) (hb : Move b S Q) :
    Similar P Q := by
  obtain rfl | rfl : b = a ∨ b = a.flip := by
    obtain ⟨e, _ | _⟩ := a <;> obtain ⟨e', _ | _⟩ := b <;> simp_all [TangleEnd.flip]
  · exact ha.unique hn hb
  cases ha with
  | join hp h => exact (Move.join (hp.trans (.swap ..)) h.symm).unique hn hb
  | close hp h =>
    cases hb with
    | close hp' h' =>
      obtain ⟨rfl, hR⟩ := eq_of_mem_of_perm hn hp hp' h.mem.2 h'.mem.1
      exact (Similar.of_isRotation (h.isRotation_flip (nodup_of_perm hn hp).1 h') _).trans
        (.of_perm (hR.cons _))
    | join hp' h' =>
      have hf := Move.join (hp'.trans (.swap ..)) h'.symm
      rw [TangleEnd.flip_flip] at hf
      exact (Move.close hp h).unique hn hf

end Block

end Canon.StringNet
