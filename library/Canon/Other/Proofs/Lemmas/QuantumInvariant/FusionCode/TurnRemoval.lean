import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Subdivide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockRename
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Closure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Unique

/-!
# Turns taken off edges

When the edges of a collection of blocks are cut by turns, no two turns next to one another on an
edge, the scalar of the collection is that of the blocks alone with the pieces of each edge renamed
to it.

## Main results

* `Canon.StringNet.Block.Evaluates.rename_of_turnBlocks`
* `Canon.StringNet.Block.Evaluates.rename_of_closed`: the same from the names alone.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {κ' : Type w'} {F : κ' → C} {g : κ → κ'}

/-- A turn at a place is the turn between its two ends. -/
theorem turnBlock_vector {G : κ → C} (q : TangleEnd κ × κ) (h : G q.2 = G q.1.1) :
    (turnBlock q h).vector = turnVector (F := G) (endObject_upperEnd h) := by
  obtain ⟨⟨e, d⟩, e'⟩ := q
  refine eq_of_heq ((comp_eqToHom_heq ..).trans (HEq.symm ?_))
  refine (comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans ?_)
  have key : ∀ {X Y : C}, X = Y → HEq (SlicedNet.birthMap (X, d)) (SlicedNet.birthMap (Y, d)) := by
    rintro X _ rfl
    rfl
  cases d <;> exact key h

/-- **Turns on edges are taken off by renaming.** -/
theorem Evaluates.rename_of_turnBlocks [IsSpherical C] :
    ∀ (qs : List (TangleEnd κ × κ)) (h : ∀ q ∈ qs, g q.2 = g q.1.1)
      {S : List (Block (F ∘ g))} {z : End (𝟙_ C)},
      (∀ q ∈ qs, upperEnd q ∈ darts S) →
      (darts (turnBlocks qs (fun q hq => congrArg F (h q hq)) ++ S)).Nodup →
      Evaluates (turnBlocks qs (fun q hq => congrArg F (h q hq)) ++ S) z →
        Evaluates (S.map (Block.rename F g)) z := by
  intro qs
  induction qs with
  | nil => intro _ S z _ _ he; exact he.rename
  | cons q qs ih =>
    intro h S z hS hn he
    have hq : (F ∘ g) q.2 = (F ∘ g) q.1.1 := congrArg F (h q List.mem_cons_self)
    set T := turnBlocks (F := F ∘ g) qs
      (fun p hp => congrArg F (h p (List.mem_cons_of_mem _ hp))) with hT
    have hcons : turnBlocks (F := F ∘ g) (q :: qs) (fun p hp => congrArg F (h p hp)) =
        turnBlock q hq :: T := rfl
    rw [hcons, List.cons_append] at hn he
    obtain ⟨B, hB, hBq⟩ := List.mem_flatMap.1 (hS q List.mem_cons_self)
    obtain ⟨l, R, rfl⟩ := List.append_of_mem hB
    obtain ⟨w, φ, hrot⟩ := exists_isRotation_cons hBq
    have hh := endObject_upperEnd (F := F ∘ g) hq
    -- the block at the upper end of the turn with that end renamed
    let ψ : 𝟙_ C ⟶ endsObject (F ∘ g) (q.1 :: w) :=
      φ ≫ eqToHom (congrArg (· ⊗ endsObject (F ∘ g) w) hh)
    have hturn : turnBlock q hq = (⟨[q.1, (upperEnd q).flip], turnVector hh⟩ : Block (F ∘ g)) :=
      ext' rfl (heq_of_eq (turnBlock_vector q hq))
    have hφ : (⟨upperEnd q :: w, φ⟩ : Block (F ∘ g)) =
        ⟨upperEnd q :: w, ψ ≫ eqToHom (congrArg (· ⊗ endsObject (F ∘ g) w) hh.symm)⟩ :=
      ext' rfl ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..)).symm
    have hsim : Similar (turnBlock q hq :: (T ++ (l ++ B :: R)))
        (turnBlock q hq :: ⟨upperEnd q :: w, φ⟩ :: (T ++ (l ++ R))) := by
      refine (Similar.of_perm (List.Perm.cons _ ?_)).trans
        ((Similar.of_isRotation hrot (T ++ (l ++ R))).cons _)
      exact (List.perm_middle.append_left T).trans List.perm_middle
    have hn₁ : (darts (turnBlock q hq :: ⟨upperEnd q :: w, φ⟩ :: (T ++ (l ++ R)))).Nodup :=
      hsim.darts_perm.nodup_iff.1 hn
    have hstep : Step (turnBlock q hq :: ⟨upperEnd q :: w, φ⟩ :: (T ++ (l ++ R)))
        (⟨q.1 :: w, ψ⟩ :: (T ++ (l ++ R))) := by
      rw [hturn, hφ]
      exact Step.subdivide hh w ψ _
    have he₁ : Evaluates (⟨q.1 :: w, ψ⟩ :: (T ++ (l ++ R))) z :=
      Evaluates.of_step hn₁ (.similar hsim.symm he) hstep
    have hn₂ : (darts (⟨q.1 :: w, ψ⟩ :: (T ++ (l ++ R)))).Nodup := by
      obtain ⟨a, ha⟩ := hstep.exists_move
      exact ha.nodup hn₁
    have hperm : (T ++ (⟨q.1 :: w, ψ⟩ :: (l ++ R))).Perm (⟨q.1 :: w, ψ⟩ :: (T ++ (l ++ R))) :=
      List.perm_middle
    have hmem : ∀ p ∈ qs, upperEnd p ∈ darts (⟨q.1 :: w, ψ⟩ :: (l ++ R)) := by
      intro p hp
      have hB' : B.word.Perm (upperEnd q :: w) := hrot.isRotated.perm
      have hne : upperEnd p ≠ upperEnd q := by
        intro e
        simp only [darts, List.flatMap_cons, List.flatMap_append, List.nodup_append] at hn
        exact hn.2.2 (upperEnd q).flip (by simp [turnBlock]) (upperEnd p).flip
          (List.mem_append_left _ (List.mem_flatMap.2
            ⟨_, List.mem_pmap.2 ⟨p, hp, rfl⟩, by simp [turnBlock]⟩)) (by rw [e])
      have := hS p (List.mem_cons_of_mem _ hp)
      simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at this
      simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, List.mem_cons]
      rcases this with h₁ | h₁ | h₁
      · exact Or.inr (Or.inl h₁)
      · rcases List.mem_cons.1 (hB'.subset h₁) with h₂ | h₂
        · exact absurd h₂ hne
        · exact Or.inl (Or.inr h₂)
      · exact Or.inr (Or.inr h₁)
    have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hmem
      ((hperm.flatMap_right _).nodup_iff.2 hn₂) (.similar (Similar.of_perm hperm) he₁)
    have hren : (⟨q.1 :: w, ψ⟩ : Block (F ∘ g)).rename F g =
        (⟨upperEnd q :: w, φ⟩ : Block (F ∘ g)).rename F g := by
      refine ext' (congrArg (· :: renameEnds g w) ?_)
        ((comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm))
      simp [renameEnd, h q List.mem_cons_self]
    refine .similar ?_ this
    rw [List.map_cons, hren, List.map_append, List.map_append, List.map_cons]
    exact (Similar.of_perm List.perm_middle).trans
      (Similar.of_isRotation hrot.rename _)

omit [PivotalCategory C] in
/-- Renaming keeps the half-edges, renamed. -/
theorem darts_map_rename (S : List (Block (F ∘ g))) :
    darts (S.map (Block.rename F g)) = (darts S).map (renameEnd g) := by
  simp [darts, List.flatMap_map, List.map_flatMap, Block.rename, Block.relabel]

/-- The half-edges of turns. -/
theorem darts_turnBlocks {G : κ → C} : ∀ (qs : List (TangleEnd κ × κ))
    (h : ∀ q ∈ qs, G q.2 = G q.1.1),
    darts (turnBlocks qs h) = qs.flatMap fun q => [q.1, (upperEnd q).flip]
  | [], _ => rfl
  | q :: qs, h => congrArg ([q.1, (upperEnd q).flip] ++ ·)
      (darts_turnBlocks qs fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **The turns that close a line are taken off by renaming**: the names below and above the line
are all different, and the renamed blocks repeat no half-edge. -/
theorem Evaluates.rename_of_closed [IsSpherical C] (qs : List (TangleEnd κ × κ))
    (h : ∀ q ∈ qs, g q.2 = g q.1.1) {S : List (Block (F ∘ g))} {z : End (𝟙_ C)}
    (hS : (darts (S.map (Block.rename F g))).Nodup)
    (hn : (qs.flatMap fun q => [q.1.1, q.2]).Nodup)
    (he : Evaluates (S ++ turnBlocks qs fun q hq => congrArg F (h q hq)) z) :
    Evaluates (S.map (Block.rename F g)) z := by
  set T := turnBlocks (F := F ∘ g) qs fun q hq => congrArg F (h q hq)
  have hT : darts T = qs.flatMap fun q => [q.1, (upperEnd q).flip] := darts_turnBlocks qs _
  have hfst : (darts T).map Prod.fst = qs.flatMap fun q => [q.1.1, q.2] := by
    rw [hT, List.map_flatMap]
    rfl
  have hmem : ∀ q ∈ qs, q.1 ∈ darts T ∧ (upperEnd q).flip ∈ darts T := fun q hq => by
    rw [hT]
    exact ⟨List.mem_flatMap.2 ⟨q, hq, List.mem_cons_self⟩,
      List.mem_flatMap.2 ⟨q, hq, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  -- a half-edge of a turn is the only one of its name
  have hflip : ∀ x ∈ darts T, x.flip ∈ darts S := by
    intro x hx
    have hv := (Value.of_evaluates he).flip_mem (x := x)
      (by rw [darts, List.flatMap_append]; exact List.mem_append_right _ hx)
    rw [darts, List.flatMap_append, List.mem_append] at hv
    refine hv.resolve_right fun hx' => ?_
    exact Bool.not_ne_self x.2 (congrArg Prod.snd (List.inj_on_of_nodup_map (hfst ▸ hn) hx' hx rfl))
  rw [darts_map_rename] at hS
  have hdisj : ∀ x ∈ darts T, x ∉ darts S := by
    intro x hx hxS
    obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 (hT ▸ hx)
    have hne : q.1.1 ≠ q.2 := fun e => by
      have := (List.nodup_flatMap.1 hn).1 q hq
      simp [e] at this
    have hg := h q hq
    rcases List.mem_cons.1 hq' with rfl | hq'
    · have hu := hflip _ (hmem q hq).2
      rw [TangleEnd.flip_flip] at hu
      exact hne (congrArg Prod.fst
        (List.inj_on_of_nodup_map hS hxS hu (Prod.ext hg.symm rfl)))
    · obtain rfl := List.mem_singleton.1 hq'
      have hu := hflip _ (hmem q hq).1
      exact hne (congrArg Prod.fst
        (List.inj_on_of_nodup_map hS hu hxS (Prod.ext hg.symm rfl)))
  refine Evaluates.rename_of_turnBlocks qs h (fun q hq => ?_) ?_
    (.similar (Similar.of_perm List.perm_append_comm) he)
  · simpa using hflip _ (hmem q hq).2
  · rw [darts, List.flatMap_append, List.nodup_append]
    exact ⟨List.Nodup.of_map _ (hfst ▸ hn), List.Nodup.of_map _ hS,
      fun x hx y hy e => hdisj x hx (e ▸ hy)⟩

end Canon.StringNet.Block
