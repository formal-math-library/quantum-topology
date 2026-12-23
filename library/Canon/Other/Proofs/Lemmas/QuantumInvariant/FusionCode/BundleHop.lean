import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.BundleWords
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.RenameCoupon

/-!
# Moves of bundled sides at one crossing

A crossing lies on both sides of one lower circle, so a coupon on the bundle that comes to it may
hop to the bundle that leaves it, and a bundle may be renamed by an identity coupon.

## Main results

* `Canon.CrossingCode.IsSimple.pairsTerm_bundle_hop`: the hop at a crossing;
* `Canon.CrossingCode.IsSimple.pairsTerm_bundle_rename`: renaming a bundle by a coupon;
* `Canon.CrossingCode.IsSimple.nodup_bundleWords`: when the bundled sides repeat no end.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u t

open TuraevViro (reverseEnds)
open StringNet (SidePair pairsTerm pairsWords Contracts renameEnd Block bundleVector)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type t} {F : κ → C}

namespace CrossingCode

variable {g g' n : ℕ} {c : CrossingCode g g' n}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- All ends of bundled sides, in the order of the half-segments. -/
theorem flatten_bundleWords (E : Fin n → Bool → List (TangleEnd κ)) :
    ((List.finRange g').flatMap fun j => [c.bundleWord E j true, c.bundleWord E j false]).flatten =
      c.sideWords.flatten.flatMap fun a => E (bif a.2 then a.1 else c.nextUpper a.1) a.2 := by
  have key : ∀ j left, c.bundleWord E j left =
      (c.sideWord j left).flatMap fun a => E (bif a.2 then a.1 else c.nextUpper a.1) a.2 := by
    intro j left
    rw [bundleWord, sideWord, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    cases hl : (left == c.isPositive p) <;> simp [sideEnd, hl]
  rw [sideWords]
  induction List.finRange g' with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatten_append, List.flatten_append,
      List.flatMap_append, ih]
    simp [key]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The ends of bundled sides are those of the bundles. -/
theorem IsSimple.mem_bundleWords (h : c.IsSimple) (E : Fin n → Bool → List (TangleEnd κ))
    {a : TangleEnd κ} :
    a ∈ ((List.finRange g').flatMap fun j =>
      [c.bundleWord E j true, c.bundleWord E j false]).flatten ↔ ∃ p b, a ∈ E p b := by
  rw [flatten_bundleWords, List.mem_flatMap]
  refine ⟨fun ⟨x, _, hx⟩ => ⟨_, _, hx⟩, fun ⟨p, b, hb⟩ =>
    ⟨(bif b then p else c.nextUpper.symm p, b), h.mem_sideWords _, ?_⟩⟩
  cases b <;> simpa using hb

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Bundled sides repeat no end when the bundles do not and are disjoint. -/
theorem IsSimple.nodup_bundleWords (h : c.IsSimple) (E : Fin n → Bool → List (TangleEnd κ))
    (hn : ∀ p b, (E p b).Nodup)
    (hd : ∀ p b p' b' a, a ∈ E p b → a ∈ E p' b' → p = p' ∧ b = b') :
    ((List.finRange g').flatMap fun j =>
      [c.bundleWord E j true, c.bundleWord E j false]).flatten.Nodup := by
  rw [flatten_bundleWords, List.nodup_flatMap]
  refine ⟨fun x _ => hn _ _, h.nodup_flatten_sideWords.imp ?_⟩
  intro x y hxy a ha hb
  obtain ⟨hp, hb'⟩ := hd _ _ _ _ a ha hb
  refine hxy ?_
  obtain ⟨x, bx⟩ := x
  obtain ⟨y, by'⟩ := y
  subst hb'
  cases bx <;> simpa using hp

variable (E : Fin n → Bool → List (TangleEnd κ))
  (hE : ∀ p, (E p false).map (renameEnd F) = (reverseEnds (E p true)).map (renameEnd F))

variable (c) in
/-- The pairs of sides of all lower circles. -/
def bundlePairs : List (SidePair F) := (List.finRange g').map (c.bundlePair E hE)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The words of these pairs. -/
theorem pairsWords_bundlePairs : pairsWords (c.bundlePairs E hE) =
    (List.finRange g').flatMap fun j => [c.bundleWord E j true, c.bundleWord E j false] := by
  simp [bundlePairs, pairsWords, List.flatMap_map, SidePair.words, bundlePair]

/-- The sides of the circle through a crossing, split there; the rest does not see its bundle. -/
theorem IsSimple.exists_split (h : c.IsSimple) (p : Fin n) (b : Bool) :
    ∃ (j : Fin g') (left : Bool) (A B A' B' : List (Fin n × Bool)),
      (∀ E : Fin n → Bool → List (TangleEnd κ), c.bundleWord E j left =
          A.flatMap (fun x => E x.1 x.2) ++ (E p b ++ B.flatMap fun x => E x.1 x.2)) ∧
      (∀ E : Fin n → Bool → List (TangleEnd κ), c.bundleWord E j (!left) =
          B'.flatMap (fun x => E x.1 x.2) ++ (E p (!b) ++ A'.flatMap fun x => E x.1 x.2)) ∧
      (∀ x ∈ A ++ B ++ (A' ++ B'), x.1 ≠ p) ∧
      A' = (A.map fun x => (x.1, !x.2)).reverse ∧ B' = (B.map fun x => (x.1, !x.2)).reverse ∧
      ∀ i, i ≠ j → p ∉ c.lower i := by
  obtain ⟨j, hj, hu⟩ := h.existsUnique_lower p
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj
  have hne : ∀ q ∈ l₁ ++ l₂, q ≠ p := by
    rintro q hq rfl
    have hn := h.nodup_lower j
    rw [hl, List.nodup_middle, List.nodup_cons] at hn
    exact hn.1 hq
  let side : Bool → List (Fin n) → List (Fin n × Bool) := fun left L =>
    L.map fun q => (q, left == c.isPositive q)
  have hmem : ∀ left L, (∀ q ∈ L, q ≠ p) → ∀ x ∈ side left L, x.1 ≠ p := by
    intro left L hL x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact hL q hq
  have hflip : ∀ left L, side (!left) L.reverse =
      ((side left L).map fun x => (x.1, !x.2)).reverse := fun left L => by
    simp only [side, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun q _ => ?_)
    simp only [Function.comp_apply]
    cases left <;> cases c.isPositive q <;> rfl
  have hword : ∀ (E : Fin n → Bool → List (TangleEnd κ)) (left : Bool),
      c.bundleWord E j left = (side left (bif left then l₂.reverse else l₁)).flatMap
        (fun x => E x.1 x.2) ++ (E p (left == c.isPositive p) ++
          (side left (bif left then l₁.reverse else l₂)).flatMap fun x => E x.1 x.2) := by
    intro E left
    cases left <;> simp [bundleWord, hl, side, List.flatMap_map, - List.map_reverse]
  refine ⟨j, b == c.isPositive p,
    side (b == c.isPositive p) (bif (b == c.isPositive p) then l₂.reverse else l₁),
    side (b == c.isPositive p) (bif (b == c.isPositive p) then l₁.reverse else l₂), _, _,
    fun E => ?_, fun E => ?_,
    ?_, rfl, rfl, fun i hi hpi => hi (hu i hpi)⟩
  · rw [hword]
    cases b <;> cases c.isPositive p <;> rfl
  · rw [hword, ← hflip, ← hflip]
    cases b <;> cases c.isPositive p <;> simp
  · intro x hx
    rw [← hflip, ← hflip] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx | hx <;> refine hmem _ _ (fun q hq => hne q ?_) x hx <;>
      cases b <;> cases hp : c.isPositive p <;> simp_all

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Bundles whose colours are reversed to one another, read along a list of half-segments. -/
theorem map_flatMap_flip (hE : ∀ p, (E p false).map (renameEnd F) =
      (reverseEnds (E p true)).map (renameEnd F)) :
    ∀ A : List (Fin n × Bool),
      (((A.map fun x => (x.1, !x.2)).reverse).flatMap fun x => E x.1 x.2).map (renameEnd F) =
        (reverseEnds (A.flatMap fun x => E x.1 x.2)).map (renameEnd F) := by
  intro A
  rw [TuraevViro.reverseEnds_flatMap, List.map_flatMap, List.map_flatMap, ← List.map_reverse,
    List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  obtain ⟨p, _ | _⟩ := x
  · rw [← TuraevViro.reverseEnds_map_mapEnd F]
    exact ((congrArg reverseEnds
      ((hE p).trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)).trans
        (TuraevViro.reverseEnds_reverseEnds _)).symm
  · exact hE p

/-- The pair at a circle read from either side. -/
def bundlePairAt (j : Fin g') (left : Bool) : SidePair F :=
  bif left then (c.bundlePair E hE j).swap else c.bundlePair E hE j

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Its words. -/
theorem bundlePairAt_word (j : Fin g') (left : Bool) :
    (c.bundlePairAt E hE j left).word = c.bundleWord E j left ∧
      (c.bundlePairAt E hE j left).coWord = c.bundleWord E j (!left) := by
  cases left <;> exact ⟨rfl, rfl⟩

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The sum with one circle first, read from either side. -/
theorem pairsTerm_bundlePairs_eq (j : Fin g') (left : Bool) {R : List (Block F)}
    (hn : (pairsWords (c.bundlePairs E hE) ++ R.map Block.word).flatten.Nodup) :
    pairsTerm k (c.bundlePairs E hE) R =
      pairsTerm k (c.bundlePairAt E hE j left ::
        ((List.finRange g').erase j).map (c.bundlePair E hE)) R := by
  have hp : (c.bundlePairs E hE).Perm
      (c.bundlePair E hE j :: ((List.finRange g').erase j).map (c.bundlePair E hE)) :=
    (List.perm_cons_erase (List.mem_finRange j)).map _
  rw [StringNet.pairsTerm_perm hp]
  cases left
  · rfl
  · exact (StringNet.pairsTerm_cons_swap _
      ((((hp.flatMap_right SidePair.words).append_right _).flatten).nodup_iff.1 hn)).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The words with one circle first, read from either side. -/
theorem pairsWords_bundlePairs_perm (j : Fin g') (left : Bool) :
    (pairsWords (c.bundlePairs E hE)).Perm
      (pairsWords (c.bundlePairAt E hE j left ::
        ((List.finRange g').erase j).map (c.bundlePair E hE))) := by
  refine (((List.perm_cons_erase (List.mem_finRange j)).map
    (c.bundlePair E hE)).flatMap_right SidePair.words).trans ?_
  cases left
  · exact List.Perm.refl _
  · exact List.Perm.append_right _ (List.Perm.swap _ _ _)

variable {E hE} {E' : Fin n → Bool → List (TangleEnd κ)}
  {hE' : ∀ p, (E' p false).map (renameEnd F) = (reverseEnds (E' p true)).map (renameEnd F)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- Bundles changed at one crossing are unchanged along half-segments away from it. -/
theorem flatMap_bundle_congr {p : Fin n} (hne : ∀ q, q ≠ p → E' q = E q)
    {L : List (Fin n × Bool)} (hL : ∀ x ∈ L, x.1 ≠ p) :
    L.flatMap (fun x => E' x.1 x.2) = L.flatMap fun x => E x.1 x.2 :=
  List.flatMap_congr fun x hx => by rw [hne x.1 (hL x hx)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- Bundles changed at one crossing change only the pair of its lower circle. -/
theorem map_erase_bundlePair_congr {p : Fin n} {j : Fin g'} (hne : ∀ q, q ≠ p → E' q = E q)
    (hj : ∀ i, i ≠ j → p ∉ c.lower i) :
    ((List.finRange g').erase j).map (c.bundlePair E' hE') =
      ((List.finRange g').erase j).map (c.bundlePair E hE) := by
  refine List.map_congr_left fun i hi => ?_
  have hij : i ≠ j := ((List.nodup_finRange g').mem_erase_iff.1 hi).1
  have hw : ∀ left, c.bundleWord E' i left = c.bundleWord E i left := fun left => by
    refine List.flatMap_congr fun q hq => ?_
    rw [hne q fun e => hj i hij (e ▸ by cases left <;> simpa using hq)]
  simp only [bundlePair, hw]

/-- A coupon on the bundle that comes to a crossing hops to the one that leaves it. -/
theorem IsSimple.pairsTerm_bundle_hop (h : c.IsSimple) (p : Fin n) (hne : ∀ q, q ≠ p → E' q = E q)
    {r : List (TangleEnd κ)} (hr : E' p true = reverseEnds r) (hr₀ : r ≠ [])
    (hs₀ : E p false ≠ [])
    (B : endsObject F (reverseEnds (E' p false)) ⟶ endsObject F (reverseEnds (E p false)))
    (B' : endsObject F (reverseEnds r) ⟶ endsObject F (E p true)) (hB : HEq B' B)
    {R : List (Block F)}
    (hn₀ : (pairsWords (c.bundlePairs E hE) ++
      (reverseEnds (E p false) ++ E' p false) :: R.map Block.word).flatten.Nodup)
    (hn : (pairsWords (c.bundlePairs E' hE') ++
      (E p true ++ r) :: R.map Block.word).flatten.Nodup)
    (hc : Contracts F (pairsWords (c.bundlePairs E hE) ++
        (reverseEnds (E p false) ++ E' p false) :: R.map Block.word) ∨
      Contracts F (pairsWords (c.bundlePairs E' hE') ++ (E p true ++ r) :: R.map Block.word)) :
    pairsTerm k (c.bundlePairs E hE)
        (⟨_, bundleVector F (E' p false) (reverseEnds (E p false)) B⟩ :: R) =
      pairsTerm k (c.bundlePairs E' hE') (⟨_, bundleVector F r (E p true) B'⟩ :: R) ∧
    Contracts F (pairsWords (c.bundlePairs E hE) ++
      (reverseEnds (E p false) ++ E' p false) :: R.map Block.word) ∧
    Contracts F (pairsWords (c.bundlePairs E' hE') ++ (E p true ++ r) :: R.map Block.word) := by
  obtain ⟨j, left, A, B₀, A', B₀', hw, hco, hnp, hA', hB', hj⟩ := h.exists_split (κ := κ) p false
  have hEA := fun L => flatMap_bundle_congr (κ := κ) hne (L := L)
  have hQ := map_erase_bundlePair_congr (hE := hE) (hE' := hE') hne hj
  have hP := pairsWords_bundlePairs_perm (c := c) E hE j left
  have hP' := pairsWords_bundlePairs_perm (c := c) E' hE' j left
  obtain ⟨h₁, h₂⟩ := bundlePairAt_word (c := c) E hE j left
  obtain ⟨h₁', h₂'⟩ := bundlePairAt_word (c := c) E' hE' j left
  simp only [List.mem_append] at hnp
  have key := StringNet.pairsTerm_hop k (c.bundlePairAt E hE j left)
    (c.bundlePairAt E' hE' j left) (s := E p false) (x := E' p false) (r := r) (s' := E p true)
    (h₁.trans (hw E)) (h₂.trans (hco E))
    (h₁'.trans ((hw E').trans (by
      rw [hEA A fun x hx => hnp x (.inl (.inl hx)), hEA B₀ fun x hx => hnp x (.inl (.inr hx))])))
    (h₂'.trans ((hco E').trans (by
      rw [hEA A' fun x hx => hnp x (.inr (.inl hx)), hEA B₀' fun x hx => hnp x (.inr (.inr hx))]
      simp [hr])))
    (hA' ▸ map_flatMap_flip E hE A) (hB' ▸ map_flatMap_flip E hE B₀)
    (by
      rw [← TuraevViro.reverseEnds_map_mapEnd F]
      exact ((congrArg reverseEnds
        ((hE p).trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)).trans
          (TuraevViro.reverseEnds_reverseEnds _)).symm)
    (by
      rw [← hr, ← TuraevViro.reverseEnds_map_mapEnd F]
      exact ((congrArg reverseEnds
        ((hE' p).trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)).trans
          (TuraevViro.reverseEnds_reverseEnds _)).symm)
    hs₀ hr₀ B B' hB ((hP.append_right _).flatten.nodup_iff.1 hn₀)
    (hQ ▸ ((hP'.append_right _).flatten.nodup_iff.1 hn))
    (hc.imp (·.perm (hP.append_right _)) fun h => hQ ▸ h.perm (hP'.append_right _))
  rw [← hQ] at key
  refine ⟨?_, (hQ ▸ key.2.1).perm (hP.symm.append_right _),
    key.2.2.perm (hP'.symm.append_right _)⟩
  rw [pairsTerm_bundlePairs_eq E hE k j left (by simpa using hn₀),
    pairsTerm_bundlePairs_eq E' hE' k j left (by simpa using hn), hQ]
  rw [hQ] at key
  exact key.1

/-- An identity coupon renames the bundle at one side of a crossing. -/
theorem IsSimple.pairsTerm_bundle_rename (h : c.IsSimple) (p : Fin n) (b : Bool)
    (hne : ∀ q, q ≠ p → E' q = E q) (hb : E' p (!b) = E p (!b)) {r : List (TangleEnd κ)}
    (hr : E p b = reverseEnds r) (hr₀ : r ≠ [])
    (ho : endsObject F (reverseEnds r) = endsObject F (E' p b)) {R : List (Block F)}
    (hc : Contracts F (pairsWords (c.bundlePairs E' hE') ++ R.map Block.word))
    (hn : (pairsWords (c.bundlePairs E hE) ++ (E' p b ++ r) :: R.map Block.word).flatten.Nodup) :
    pairsTerm k (c.bundlePairs E' hE') R =
      pairsTerm k (c.bundlePairs E hE) (⟨_, bundleVector F r (E' p b) (eqToHom ho)⟩ :: R) ∧
    Contracts F (pairsWords (c.bundlePairs E hE) ++ (E' p b ++ r) :: R.map Block.word) := by
  classical
  obtain ⟨j, left, A, B, A', B', hw, hco, hnp, -, -, hj⟩ := h.exists_split (κ := κ) p b
  have hEA := fun L => flatMap_bundle_congr (κ := κ) hne (L := L)
  have hQ := map_erase_bundlePair_congr (hE := hE) (hE' := hE') hne hj
  have hP := pairsWords_bundlePairs_perm (c := c) E hE j left
  have hP' := pairsWords_bundlePairs_perm (c := c) E' hE' j left
  simp only [List.mem_append] at hnp
  obtain ⟨h₁, h₂⟩ := bundlePairAt_word (c := c) E hE j left
  obtain ⟨h₁', h₂'⟩ := bundlePairAt_word (c := c) E' hE' j left
  set P := c.bundlePairAt E hE j left
  set P' := c.bundlePairAt E' hE' j left
  set Q := ((List.finRange g').erase j).map (c.bundlePair E hE)
  rw [pairsTerm_bundlePairs_eq E' hE' k j left hc.1,
    pairsTerm_bundlePairs_eq E hE k j left (by simpa using hn), hQ]
  replace hc : Contracts F (pairsWords (P' :: Q) ++ R.map Block.word) :=
    hQ ▸ hc.perm (hP'.append_right _)
  replace hn := ((hP.append_right ((E' p b ++ r) :: R.map Block.word)).flatten).nodup_iff.1 hn
  suffices H : pairsTerm k (P' :: Q) R =
      pairsTerm k (P :: Q) (⟨_, bundleVector F r (E' p b) (eqToHom ho)⟩ :: R) ∧
      Contracts F (pairsWords (P :: Q) ++ (E' p b ++ r) :: R.map Block.word) from
    ⟨H.1, H.2.perm (hP.symm.append_right _)⟩
  have hco' : P'.coWord = P.coWord := by
    rw [h₂', h₂, hco E', hb, hEA A' fun x hx => hnp x (.inr (.inl hx)),
      hEA B' fun x hx => hnp x (.inr (.inr hx)), hco E]
  rw [hw E, hr] at h₁
  rw [hw E', hEA A fun x hx => hnp x (.inl (.inl hx)),
    hEA B fun x hx => hnp x (.inl (.inr hx))] at h₁'
  obtain ⟨e, -, H⟩ := StringNet.pairsTerm_rename k P P' h₁ h₁' hco' hr₀ ho hn (.inl hc)
  exact ⟨e, H⟩

end CrossingCode

end Canon
