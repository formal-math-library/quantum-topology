/-
Lists at the corners carried across a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Fitted
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Induced

/-!
# Lists carried across a 2–3 move

The rule by which a multicurve induces one across a 2–3 move uses only the lengths of the lists at
the corners, so it carries lists of any entries: marks or weights of the arcs follow the arcs.
Fitting lists go to fitting lists.

## Main results

* `SpineCalculus.MoveTransport.IsPushed.isFitted`: carried fitting lists fit.
* `SpineCalculus.MoveTransport.isPushed_induced`: the arcs of the induced multicurve are carried.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {α β : Type*} (flip : α → α)

/-- A list read from the other end. -/
def turnList (l : List α) : List α :=
  l.reverse.map flip

/-- The crossings of the side between the named corners `x` and `y` of the triangle at `v`. -/
def crossList (A : Fin 5 → Fin 5 → List α) (v x y : Fin 5) : List α :=
  A v x ++ turnList flip (A v y)

variable {flip}

/-- Turning twice gives the list back. -/
theorem turnList_turnList (hflip : Function.Involutive flip) (l : List α) :
    turnList flip (turnList flip l) = l := by
  simp [turnList, List.map_reverse, hflip.comp_self]

/-- Turning exchanges the parts of a list. -/
theorem turnList_append (a b : List α) :
    turnList flip (a ++ b) = turnList flip b ++ turnList flip a := by
  simp [turnList]

/-- The length of a turned list. -/
@[simp] theorem length_turnList (l : List α) : (turnList flip l).length = l.length := by
  simp [turnList]

/-- Turning commutes with maps of the entries. -/
theorem turnList_map {flip' : β → β} (f : α → β) (hf : ∀ x, f (flip x) = flip' (f x))
    (l : List α) : turnList flip' (l.map f) = (turnList flip l).map f := by
  simp [turnList, Function.comp_def, hf]

/-- Reading from the other end turns the crossings. -/
theorem crossList_swap (hflip : Function.Involutive flip) (A : Fin 5 → Fin 5 → List α)
    (v x y : Fin 5) : turnList flip (crossList flip A v x y) = crossList flip A v y x := by
  rw [crossList, crossList, turnList_append, turnList_turnList hflip]

/-- If two crossing lists with two ends agree, the parts beyond what is common at either end
agree. -/
theorem turnList_drop_append (hflip : Function.Involutive flip) {a b c d : List α}
    (h : a ++ turnList flip b = c ++ turnList flip d) :
    turnList flip (a.drop (min a.length c.length)) ++ c.drop (min a.length c.length) =
      turnList flip (b.drop (min b.length d.length)) ++ d.drop (min b.length d.length) := by
  rcases List.append_eq_append_iff.1 h with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩
  · have hb : b = d ++ turnList flip e := by
      rw [← turnList_turnList hflip b, he, turnList_append, turnList_turnList hflip]
    subst hb
    simp [turnList, List.map_reverse, hflip.comp_self]
  · have hd : d = b ++ turnList flip e := by
      rw [← turnList_turnList hflip d, he, turnList_append, turnList_turnList hflip]
    subst hd
    simp [turnList]

/-- The number of entries at the end `w` of an old diagonal at `v` that pass through both old
triangles. -/
def commonCount (A : Fin 2 → Fin 5 → Fin 5 → List α) (v w : Fin 5) : ℕ :=
  min (A 0 v w).length (A 1 v w).length

variable (flip) in
open Classical in
/-- The list at the corner named `(v, w)` of a new tetrahedron, from the lists at the named
corners of the old ones. -/
def newList (A : Fin 2 → Fin 5 → Fin 5 → List α) (k : Fin 3) (v w : Fin 5) : List α :=
  if IsPole v then (if IsPole w then [] else A (poleTet v) v w)
  else if IsPole w then
    A (poleTet w) v w ++
      turnList flip ((A (poleTet w) v (thirdEquator (missedNew k) v)).drop
        (commonCount A v (thirdEquator (missedNew k) v)))
  else (A 0 v w).take (commonCount A v w)

/-- The new lists commute with maps of the entries. -/
theorem newList_map {flip' : β → β} (f : α → β) (hf : ∀ x, f (flip x) = flip' (f x))
    (A : Fin 2 → Fin 5 → Fin 5 → List α) (k : Fin 3) (v w : Fin 5) :
    newList flip' (fun j v w => (A j v w).map f) k v w = (newList flip A k v w).map f := by
  simp only [newList, commonCount, List.length_map]
  split_ifs <;> simp [List.map_take, List.map_drop, ← turnList_map f hf]

/-- The common parts agree. -/
def CommonAgree (A : Fin 2 → Fin 5 → Fin 5 → List α) : Prop :=
  ∀ j v y, ¬IsPole v → ¬IsPole y → v ≠ y →
    (A j v y).take (commonCount A v y) = (A 0 v y).take (commonCount A v y)

/-- An outer side is crossed by the new lists as by the old ones. -/
theorem crossList_newList_outer (hflip : Function.Involutive flip)
    {A : Fin 2 → Fin 5 → Fin 5 → List α} (hA : CommonAgree A) {j : Fin 2} {k : Fin 3}
    {v x y : Fin 5} (hv : v ≠ missedOld j ∧ v ≠ missedNew k)
    (hx : x ≠ missedOld j ∧ x ≠ missedNew k) (hy : y ≠ missedOld j ∧ y ≠ missedNew k)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossList flip (newList flip A k) v x y = crossList flip (A j) v x y := by
  have key : ∀ (j : Fin 2) (k : Fin 3) (v x y : Fin 5), v ≠ missedOld j → v ≠ missedNew k →
      x ≠ missedOld j → x ≠ missedNew k → y ≠ missedOld j → y ≠ missedNew k →
      v ≠ x → v ≠ y → x ≠ y →
      (IsPole v ∧ ¬IsPole x ∧ ¬IsPole y) ∨ (¬IsPole v ∧ IsPole x ∧ ¬IsPole y) ∨
        (¬IsPole v ∧ ¬IsPole x ∧ IsPole y) := by
    unfold IsPole
    decide
  have pole {x y : Fin 5} (hv0 : ¬IsPole v) (hx0 : IsPole x) (hy0 : ¬IsPole y)
      (hxj : x ≠ missedOld j) (hyk : y ≠ missedNew k) (hvy : v ≠ y) :
      crossList flip (newList flip A k) v x y = crossList flip (A j) v x y := by
    obtain ⟨-, -, -, huniq⟩ :=
      thirdEquator_spec (missedNew k) v (missedNew_not_isPole k) hv0 hv.2
    rw [crossList, crossList, newList, newList, if_neg hv0, if_pos hx0, if_neg hv0, if_neg hy0,
      ← huniq y hy0 hyk hvy.symm, poleTet_eq x j hx0 hxj, List.append_assoc, ← turnList_append,
      ← hA j v y hv0 hy0 hvy, List.take_append_drop]
  obtain ⟨hv0, hx0, hy0⟩ | ⟨hv0, hx0, hy0⟩ | ⟨hv0, hx0, hy0⟩ :=
    key j k v x y hv.1 hv.2 hx.1 hx.2 hy.1 hy.2 hvx hvy hxy
  · rw [crossList, crossList, newList, newList, if_pos hv0, if_neg hx0, if_pos hv0, if_neg hy0,
      poleTet_eq v j hv0 hv.1]
  · exact pole hv0 hx0 hy0 hx.1 hy.2 hvy
  · rw [← crossList_swap hflip _ v y x, pole hv0 hy0 hx0 hy.1 hx.2 hvx, crossList_swap hflip]

/-- The new tetrahedra are crossed in the same way along their triangles at the new edge. -/
theorem crossList_newList_inner (hflip : Function.Involutive flip)
    {A : Fin 2 → Fin 5 → Fin 5 → List α}
    (hA : ∀ v x y, ¬IsPole v → ¬IsPole x → ¬IsPole y → v ≠ x → v ≠ y → x ≠ y →
      crossList flip (A 0) v x y = crossList flip (A 1) v x y)
    {k l : Fin 3} (hkl : k ≠ l) {v x y : Fin 5}
    (hv : v ≠ missedNew k ∧ v ≠ missedNew l) (hx : x ≠ missedNew k ∧ x ≠ missedNew l)
    (hy : y ≠ missedNew k ∧ y ≠ missedNew l) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossList flip (newList flip A k) v x y = crossList flip (newList flip A l) v x y := by
  have key : ∀ (k l : Fin 3) (v x y : Fin 5), k ≠ l → v ≠ missedNew k → v ≠ missedNew l →
      x ≠ missedNew k → x ≠ missedNew l → y ≠ missedNew k → y ≠ missedNew l →
      v ≠ x → v ≠ y → x ≠ y →
      IsPole v ∨ (¬IsPole v ∧ ((x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)) ∧
        thirdEquator (missedNew k) v = missedNew l ∧
          thirdEquator (missedNew l) v = missedNew k) := by
    unfold IsPole thirdEquator
    decide
  obtain hv0 | ⟨hv0, hxy', hk, hl⟩ :=
    key k l v x y hkl hv.1 hv.2 hx.1 hx.2 hy.1 hy.2 hvx hvy hxy
  · simp only [crossList, newList, if_pos hv0]
  have main : crossList flip (newList flip A k) v 0 4 =
      crossList flip (newList flip A l) v 0 4 := by
    have h := turnList_drop_append hflip (hA v _ _ hv0 (missedNew_not_isPole l)
      (missedNew_not_isPole k) hv.2 hv.1 (missedNew_injective.ne hkl.symm))
    simp only [crossList, newList, if_neg hv0, if_pos (show IsPole 0 from Or.inl rfl),
      if_pos (show IsPole 4 from Or.inr rfl), show poleTet 0 = 0 from rfl,
      show poleTet 4 = 1 from rfl, hk, hl, turnList_append, turnList_turnList hflip,
      List.append_assoc, commonCount]
    rw [← List.append_assoc (turnList flip _) ((A 1 v (missedNew l)).drop _), h, List.append_assoc]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy'
  · exact main
  · rw [← crossList_swap hflip _ v 0 4, main, crossList_swap hflip]

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The list at the corner named `(v, w)` of an old tetrahedron. -/
def oldList (L : T.Tet → Fin 4 → Fin 4 → List α) (j : Fin 2) (v w : Fin 5) : List α :=
  L (m.oldTet j) (m.oldVertex j v) (m.oldVertex j w)

variable (flip) in
/-- The lists `L'` after the move are those `L` before it, carried across. -/
structure IsPushed (L : T.Tet → Fin 4 → Fin 4 → List α)
    (L' : T'.Tet → Fin 4 → Fin 4 → List α) : Prop where
  keep : ∀ t, L' (m.keep t).1 = L t.1
  newTet : ∀ k a c, a ≠ c →
    L' (m.newTet k) a c = newList flip (oldList m L) k (m.newLabel k a) (m.newLabel k c)

variable (flip) in
open Classical in
/-- The lists before the move carried across it. -/
def pushLists (L : T.Tet → Fin 4 → Fin 4 → List α) : T'.Tet → Fin 4 → Fin 4 → List α :=
  Function.extend m.newTet
    (fun k a c => if a = c then [] else newList flip (oldList m L) k (m.newLabel k a)
      (m.newLabel k c))
    fun t => if h : t ∉ Set.range m.newTet then L (m.keep.symm ⟨t, h⟩).1 else fun _ _ => []

/-- Carried lists are carried. -/
theorem isPushed_pushLists (L : T.Tet → Fin 4 → Fin 4 → List α) :
    IsPushed flip m L (pushLists flip m L) where
  keep t := by
    rw [pushLists, Function.extend_apply' _ _ _ (m.keep t).2, dif_pos (m.keep t).2]
    simp
  newTet k a c h := by
    rw [pushLists, m.newTet_injective.extend_apply, if_neg h]

/-- The crossings of a side of an old tetrahedron, by the names. -/
theorem fromCorner_oldTet (L : T.Tet → Fin 4 → Fin 4 → List α) (j : Fin 2) (a c d : Fin 4) :
    fromCorner flip L (m.oldTet j) a c d =
      crossList flip (oldList m L j) (m.oldLabel j a) (m.oldLabel j c) (m.oldLabel j d) := by
  simp [fromCorner, crossList, turnList, oldList, m.oldVertex_oldLabel]

variable {m}

/-- A vertex of the equator is a vertex of both old tetrahedra. -/
theorem oldLabel_oldVertex_equator (j : Fin 2) {w : Fin 5} (hw : ¬IsPole w) :
    m.oldLabel j (m.oldVertex j w) = w :=
  m.oldLabel_oldVertex fun e => hw (e ▸ isPole_missedOld j)

/-- Fitting lists are crossed in the same way by both old triangles along their diagonal. -/
theorem crossList_oldList_zero_one {L : T.Tet → Fin 4 → Fin 4 → List α}
    (hL : IsFitted flip L) {v x y : Fin 5} (hv : ¬IsPole v) (hx : ¬IsPole x) (hy : ¬IsPole y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossList flip (oldList m L 0) v x y = crossList flip (oldList m L 1) v x y := by
  have h0 : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
  obtain ⟨hn, hg⟩ := m.neighbourSide_inner h0
  have hne : ∀ {w : Fin 5}, ¬IsPole w → m.oldVertex 0 w ≠ m.oldVertex 0 0 := fun hw e => by
    have := oldLabel_oldVertex_equator (m := m) 0 hw
    rw [e, h0] at this
    exact hw (Or.inl this.symm)
  have hne' : ∀ {w w' : Fin 5}, ¬IsPole w → ¬IsPole w' → w ≠ w' →
      m.oldVertex 0 w ≠ m.oldVertex 0 w' := fun hw hw' h e => h (by
    rw [← oldLabel_oldVertex_equator (m := m) 0 hw, e,
      oldLabel_oldVertex_equator (m := m) 0 hw'])
  have e := hL (m.oldTet 0) (m.oldVertex 0 0) _ _ _ (hne hv) (hne hx) (hne hy)
    (hne' hv hx hvx) (hne' hv hy hvy) (hne' hx hy hxy)
  rw [hn] at e
  simp only [fromCorner_oldTet] at e
  rw [hg _ (hne hv), hg _ (hne hx), hg _ (hne hy)] at e
  simp only [oldLabel_oldVertex_equator 0 hv, oldLabel_oldVertex_equator 0 hx,
    oldLabel_oldVertex_equator 0 hy] at e
  exact e.symm

/-- The common parts of fitting lists agree. -/
theorem commonAgree_oldList {L : T.Tet → Fin 4 → Fin 4 → List α} (hL : IsFitted flip L) :
    CommonAgree (oldList m L) := by
  intro j v y hv hy hvy
  fin_cases j
  · rfl
  obtain ⟨hz, hzy, hzv, -⟩ := thirdEquator_spec y v hy hv hvy
  have h := congrArg (List.take (commonCount (oldList m L) v y))
    (crossList_oldList_zero_one (m := m) hL hv hy hz hvy hzv.symm hzy.symm)
  rw [crossList, crossList,
    List.take_append_of_le_length (show commonCount (oldList m L) v y ≤ _ from min_le_left _ _),
    List.take_append_of_le_length (show commonCount (oldList m L) v y ≤ _ from min_le_right _ _)]
    at h
  exact h.symm

/-- Corresponding sides are crossed in the same way by carried lists. -/
theorem IsPushed.fromCorner_sideCorr {L : T.Tet → Fin 4 → Fin 4 → List α}
    {L' : T'.Tet → Fin 4 → Fin 4 → List α} (h : IsPushed flip m L L')
    (hflip : Function.Involutive flip) (hA : CommonAgree (oldList m L))
    {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)} (hc : m.SideCorr x x' φ)
    {a c d : Fin 4} (hab : a ≠ x.2) (hcb : c ≠ x.2) (hdb : d ≠ x.2) (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) :
    fromCorner flip L' x'.1 (φ a) (φ c) (φ d) = fromCorner flip L x.1 a c d := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, hj, hl, rfl, rfl⟩ := hc.cases
  · simp only [fromCorner, Perm.one_apply, h.keep]
  have e : ∀ {u : Fin 4}, u ≠ x.2 → m.newLabel k (m.outerMap j k u) = m.oldLabel j u ∧
      m.oldLabel j u ≠ missedOld j ∧ m.oldLabel j u ≠ missedNew k := fun hu =>
    ⟨m.newLabel_outerMap_of_ne hl hu, m.oldLabel_ne j _,
      fun e => hu (m.oldLabel_injective j (e.trans hl.symm))⟩
  rw [hj, fromCorner_oldTet, fromCorner, h.newTet k _ _ ((m.outerMap j k).injective.ne hac),
    h.newTet k _ _ ((m.outerMap j k).injective.ne had), (e hab).1, (e hcb).1, (e hdb).1]
  exact crossList_newList_outer hflip hA (e hab).2 (e hcb).2 (e hdb).2
    ((m.oldLabel_injective j).ne hac) ((m.oldLabel_injective j).ne had)
    ((m.oldLabel_injective j).ne hcd)

/-- **Carried fitting lists fit.** -/
theorem IsPushed.isFitted {L : T.Tet → Fin 4 → Fin 4 → List α}
    {L' : T'.Tet → Fin 4 → Fin 4 → List α} (h : IsPushed flip m L L')
    (hflip : Function.Involutive flip) (hL : IsFitted flip L) : IsFitted flip L' := by
  intro t b a c d hab hcb hdb hac had hcd
  have hA := commonAgree_oldList (m := m) hL
  obtain ⟨k, l, hkl, hk, hl⟩ | ⟨x, φ, hc⟩ := m.inner_or_sideCorr (t, b)
  · simp only at hk hl
    subst hk
    obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hl
    set g := T'.gluingPerm (m.newTet k) b
    have hlab : ∀ {u : Fin 4}, u ≠ b →
        m.newLabel k u ≠ missedNew k ∧ m.newLabel k u ≠ missedNew l := fun hu =>
      ⟨m.newLabel_ne k _, fun e => hu (m.newLabel_injective k (e.trans hl.symm))⟩
    rw [hn, fromCorner, fromCorner, h.newTet l _ _ (g.injective.ne hac),
      h.newTet l _ _ (g.injective.ne had), h.newTet k _ _ hac, h.newTet k _ _ had, hg a hab,
      hg c hcb, hg d hdb]
    exact crossList_newList_inner hflip (fun v x y => crossList_oldList_zero_one hL) hkl.symm
      (hlab hab).symm (hlab hcb).symm (hlab hdb).symm
      ((m.newLabel_injective k).ne hac) ((m.newLabel_injective k).ne had)
      ((m.newLabel_injective k).ne hcd)
  · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hc
    obtain ⟨hn, hg⟩ := m.glue_outer x (t, b) φ hc y' ψ hy
    obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨c, rfl⟩ := φ.surjective c
    obtain ⟨d, rfl⟩ := φ.surjective d
    simp only at hn hg
    have hb : φ x.2 = b := hc.apply
    have hab' : a ≠ x.2 := fun e => hab (e ▸ hb)
    have hcb' : c ≠ x.2 := fun e => hcb (e ▸ hb)
    have hdb' : d ≠ x.2 := fun e => hdb (e ▸ hb)
    have hac' : a ≠ c := fun e => hac (e ▸ rfl)
    have had' : a ≠ d := fun e => had (e ▸ rfl)
    have hcd' : c ≠ d := fun e => hcd (e ▸ rfl)
    have hgne : ∀ {u : Fin 4}, u ≠ x.2 →
        T.gluingPerm x.1 x.2 u ≠ (T.neighbourSide x.1 x.2).2 := fun hu e =>
      hu ((T.gluingPerm x.1 x.2).injective (e.trans (T.gluingPerm_apply_self x.1 x.2).symm))
    rw [hn, hg]
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [h.fromCorner_sideCorr hflip hA hy (hgne hab') (hgne hcb') (hgne hdb')
        ((T.gluingPerm x.1 x.2).injective.ne hac') ((T.gluingPerm x.1 x.2).injective.ne had')
        ((T.gluingPerm x.1 x.2).injective.ne hcd'),
      h.fromCorner_sideCorr hflip hA hc hab' hcb' hdb' hac' had' hcd']
    exact hL x.1 x.2 a c d hab' hcb' hdb' hac' had' hcd'

variable (m) in
/-- The arcs of the induced multicurve are those of the multicurve, carried across. -/
theorem isPushed_induced (γ : T.NormalMulticurve) :
    IsPushed not m γ.arcs (m.inducedArcs γ) where
  keep := m.inducedArcs_keep γ
  newTet k _ _ h := m.inducedArcs_newTet γ k h

end SpineCalculus.MoveTransport

end
