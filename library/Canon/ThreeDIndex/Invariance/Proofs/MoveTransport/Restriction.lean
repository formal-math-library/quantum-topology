/-
Lists at the corners brought back across a 2–3 move.
-/
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Lists

/-!
# Lists brought back across a 2–3 move

Fitting lists after a 2–3 move, as long as those carried from fitting lists of a multicurve, are
carried from fitting lists before it: the arcs at the corners of the old tetrahedra are cut out of
the crossings of the outer sides of the bipyramid.

## Main results

* `SpineCalculus.MoveTransport.exists_isPushed`: such lists are carried from fitting ones.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {α β : Type*} {flip : α → α} {flip' : β → β}

/-- The new tetrahedron that misses an equatorial vertex, with the value `0` elsewhere. -/
def newIndex (v : Fin 5) : Fin 3 :=
  if v = 2 then 1 else if v = 3 then 2 else 0

/-- A new tetrahedron that contains a given vertex. -/
def otherIndex (v : Fin 5) : Fin 3 :=
  if v = 1 then 1 else 0

/-- The pole in each old tetrahedron. -/
def oldPole (j : Fin 2) : Fin 5 :=
  missedOld j.rev

/-- The new tetrahedron of an equatorial vertex misses it. -/
theorem missedNew_newIndex : ∀ v, ¬IsPole v → missedNew (newIndex v) = v := by
  unfold IsPole
  decide

/-- The chosen new tetrahedron contains the vertex. -/
theorem missedNew_otherIndex : ∀ v, v ≠ missedNew (otherIndex v) := by decide

/-- The pole of an old tetrahedron. -/
theorem oldPole_spec : ∀ j, IsPole (oldPole j) ∧ oldPole j ≠ missedOld j ∧
    poleTet (oldPole j) = j := by
  unfold IsPole
  decide

/-- Each pole is the one of its old tetrahedron. -/
theorem oldPole_poleTet : ∀ v, IsPole v → oldPole (poleTet v) = v ∧ v ≠ missedOld (poleTet v) := by
  unfold IsPole
  decide

variable (flip) in
open Classical in
/-- The list at the corner named `(v, w)` of an old tetrahedron, cut out of the lists of the new
ones by the lengths `len`. -/
def restrictList (len : Fin 2 → Fin 5 → Fin 5 → List β) (A' : Fin 3 → Fin 5 → Fin 5 → List α)
    (j : Fin 2) (v w : Fin 5) : List α :=
  if IsPole v then A' (otherIndex w) v w
  else if IsPole w then (A' (otherIndex v) v w).take (len j v w).length
  else A' (newIndex (thirdEquator w v)) v w ++
    turnList flip ((A' (newIndex (thirdEquator w v)) v (oldPole j)).drop
      (len j v (oldPole j)).length)

/-- Lists of the new tetrahedra as long as new ones and fitting at the new edge. -/
structure Fits (flip : α → α) (flip' : β → β) (len : Fin 2 → Fin 5 → Fin 5 → List β)
    (A' : Fin 3 → Fin 5 → Fin 5 → List α) : Prop where
  length_eq : ∀ k v w, v ≠ missedNew k → w ≠ missedNew k → v ≠ w →
    (A' k v w).length = (newList flip' len k v w).length
  inner : ∀ k l, k ≠ l → ∀ v x y, v ≠ missedNew k ∧ v ≠ missedNew l →
    x ≠ missedNew k ∧ x ≠ missedNew l → y ≠ missedNew k ∧ y ≠ missedNew l →
    v ≠ x → v ≠ y → x ≠ y → crossList flip (A' k) v x y = crossList flip (A' l) v x y
  diagonal : ∀ v x y, ¬IsPole v → ¬IsPole x → ¬IsPole y → v ≠ x → v ≠ y → x ≠ y →
    (len 0 v x).length + (len 0 v y).length = (len 1 v x).length + (len 1 v y).length

namespace Fits

variable {len : Fin 2 → Fin 5 → Fin 5 → List β} {A' : Fin 3 → Fin 5 → Fin 5 → List α}
  (h : Fits flip flip' len A')
include h

/-- At a pole the two new triangles at an equatorial corner have one list. -/
theorem pole_eq {v w : Fin 5} (hv : IsPole v) (hw : ¬IsPole w) {k l : Fin 3}
    (hk : w ≠ missedNew k) (hl : w ≠ missedNew l) : A' k v w = A' l v w := by
  by_cases hkl : k = l
  · rw [hkl]
  obtain ⟨p, hp, hpv⟩ : ∃ p, IsPole p ∧ p ≠ v := by
    rcases hv with rfl | rfl
    · exact ⟨4, Or.inr rfl, by decide⟩
    · exact ⟨0, Or.inl rfl, by decide⟩
  have hne : ∀ {u : Fin 5} (k : Fin 3), IsPole u → u ≠ missedNew k := fun k hu e =>
    missedNew_not_isPole k (e ▸ hu)
  have e := h.inner k l hkl v w p ⟨hne k hv, hne l hv⟩ ⟨hk, hl⟩ ⟨hne k hp, hne l hp⟩
    (fun e => hw (e ▸ hv)) hpv.symm fun e => hw (e ▸ hp)
  have hnil : ∀ k, A' k v p = [] := fun k => List.eq_nil_of_length_eq_zero <| by
    rw [h.length_eq k v p (hne k hv) (hne k hp) hpv.symm, newList, if_pos hv, if_pos hp]
    rfl
  simpa [crossList, turnList, hnil] using e

/-- The parts of the new lists that come from the old pole corners agree. -/
theorem take_eq {v p : Fin 5} (hv : ¬IsPole v) (hp : IsPole p)
    {k l : Fin 3} (hk : v ≠ missedNew k) (hl : v ≠ missedNew l) :
    (A' k v p).take (len (poleTet p) v p).length =
      (A' l v p).take (len (poleTet p) v p).length := by
  by_cases hkl : k = l
  · rw [hkl]
  have hne : ∀ {u : Fin 5} (k : Fin 3), IsPole u → u ≠ missedNew k := fun k hu e =>
    missedNew_not_isPole k (e ▸ hu)
  have hle : ∀ k, v ≠ missedNew k → (len (poleTet p) v p).length ≤ (A' k v p).length :=
    fun k hk => by
    rw [h.length_eq k v p hk (hne k hp) fun e => hv (e ▸ hp), newList, if_neg hv, if_pos hp]
    simp
  obtain ⟨q, hq, hqp⟩ : ∃ q, IsPole q ∧ q ≠ p := by
    rcases hp with rfl | rfl
    · exact ⟨4, Or.inr rfl, by decide⟩
    · exact ⟨0, Or.inl rfl, by decide⟩
  have e := congrArg (List.take (len (poleTet p) v p).length) (h.inner k l hkl v p q ⟨hk, hl⟩
    ⟨hne k hp, hne l hp⟩ ⟨hne k hq, hne l hq⟩ (fun e => hv (e ▸ hp)) (fun e => hv (e ▸ hq))
    hqp.symm)
  rwa [crossList, crossList, List.take_append_of_le_length (hle k hk),
    List.take_append_of_le_length (hle l hl)] at e

/-- The lists cut out have the given lengths. -/
theorem length_restrictList {j : Fin 2} {v w : Fin 5} (hvj : v ≠ missedOld j)
    (hwj : w ≠ missedOld j) (hvw : v ≠ w) :
    (restrictList flip len A' j v w).length = (len j v w).length := by
  have hne : ∀ {u : Fin 5} (k : Fin 3), IsPole u → u ≠ missedNew k := fun k hu e =>
    missedNew_not_isPole k (e ▸ hu)
  unfold restrictList
  by_cases hv : IsPole v
  · have hw : ¬IsPole w := fun hw => by
      have : ∀ (j : Fin 2) v w, IsPole v → IsPole w → v ≠ missedOld j → w ≠ missedOld j →
          v = w := by
        unfold IsPole
        decide
      exact hvw (this j v w hv hw hvj hwj)
    rw [if_pos hv, h.length_eq _ v w (hne _ hv) (missedNew_otherIndex w) hvw, newList, if_pos hv,
      if_neg hw, poleTet_eq v j hv hvj]
  by_cases hw : IsPole w
  · rw [if_neg hv, if_pos hw, List.length_take,
      h.length_eq _ v w (missedNew_otherIndex v) (hne _ hw) hvw, newList, if_neg hv, if_pos hw,
      poleTet_eq w j hw hwj]
    simp
  obtain ⟨hz, hzw, hzv, -⟩ := thirdEquator_spec w v hw hv hvw
  have hidx := missedNew_newIndex _ hz
  obtain ⟨hp, hpj, hpt⟩ := oldPole_spec j
  have ht : thirdEquator (thirdEquator w v) v = w :=
    ((thirdEquator_spec _ v hz hv hzv.symm).2.2.2 w hw hzw.symm hvw.symm).symm
  rw [if_neg hv, if_neg hw, List.length_append, length_turnList, List.length_drop,
    h.length_eq _ v w (hidx.symm ▸ hzv.symm) (hidx.symm ▸ hzw.symm) hvw,
    h.length_eq _ v _ (hidx.symm ▸ hzv.symm) (hne _ hp) fun e => hv (e ▸ hp), newList, newList,
    if_neg hv, if_neg hw, if_neg hv, if_pos hp, hpt, hidx, ht]
  simp only [List.length_take, List.length_append, length_turnList, List.length_drop, commonCount]
  fin_cases j <;> simp

/-- The common parts of the lists cut out are the new lists at the equator. -/
theorem take_restrictList (j : Fin 2) {v y : Fin 5} (hv : ¬IsPole v) (hy : ¬IsPole y)
    (hvy : v ≠ y) :
    (restrictList flip len A' j v y).take (commonCount (restrictList flip len A') v y) =
      A' (newIndex (thirdEquator y v)) v y := by
  obtain ⟨hz, hzy, hzv, -⟩ := thirdEquator_spec y v hy hv hvy
  have hidx := missedNew_newIndex _ hz
  have hne : ∀ (j : Fin 2) {u : Fin 5}, ¬IsPole u → u ≠ missedOld j := fun j u hu e =>
    hu (e ▸ isPole_missedOld j)
  have hn : commonCount (restrictList flip len A') v y =
      (A' (newIndex (thirdEquator y v)) v y).length := by
    rw [commonCount, h.length_restrictList (hne 0 hv) (hne 0 hy) hvy,
      h.length_restrictList (hne 1 hv) (hne 1 hy) hvy,
      h.length_eq _ v y (hidx.symm ▸ hzv.symm) (hidx.symm ▸ hzy.symm) hvy, newList, if_neg hv,
      if_neg hy]
    simp [commonCount]
  rw [restrictList, if_neg hv, if_neg hy, hn, List.take_left]

/-- The common parts of the lists cut out agree. -/
theorem commonAgree : CommonAgree (restrictList flip len A') := fun j v y hv hy hvy => by
  rw [h.take_restrictList j hv hy hvy, h.take_restrictList 0 hv hy hvy]

/-- The lists cut out give the new lists back. -/
theorem newList_restrictList (hflip : Function.Involutive flip) {k : Fin 3} {v w : Fin 5}
    (hvk : v ≠ missedNew k) (hwk : w ≠ missedNew k) (hvw : v ≠ w) :
    newList flip (restrictList flip len A') k v w = A' k v w := by
  unfold newList
  by_cases hv : IsPole v
  · by_cases hw : IsPole w
    · rw [if_pos hv, if_pos hw]
      refine (List.eq_nil_of_length_eq_zero ?_).symm
      rw [h.length_eq k v w hvk hwk hvw, newList, if_pos hv, if_pos hw]
      rfl
    rw [if_pos hv, if_neg hw, restrictList, if_pos hv]
    exact h.pole_eq hv hw (missedNew_otherIndex w) hwk
  by_cases hw : IsPole w
  · rw [if_neg hv, if_pos hw]
    obtain ⟨hy, hyk, hyv, -⟩ := thirdEquator_spec (missedNew k) v (missedNew_not_isPole k) hv hvk
    set y := thirdEquator (missedNew k) v with hydef
    obtain ⟨hp, hwj⟩ := oldPole_poleTet w hw
    have hidx : newIndex (thirdEquator y v) = k := by
      refine missedNew_injective ?_
      rw [missedNew_newIndex _ (thirdEquator_spec y v hy hv hyv.symm).1]
      exact ((thirdEquator_spec y v hy hv hyv.symm).2.2.2 _ (missedNew_not_isPole k)
        (Ne.symm hyk) hvk.symm).symm
    have hd : (restrictList flip len A' (poleTet w) v y).drop
        (commonCount (restrictList flip len A') v y) =
        turnList flip ((A' k v w).drop (len (poleTet w) v w).length) := by
      have e := h.take_restrictList (poleTet w) hv hy hyv.symm
      have e2 := List.take_append_drop (commonCount (restrictList flip len A') v y)
        (restrictList flip len A' (poleTet w) v y)
      rw [e] at e2
      nth_rw 2 [restrictList] at e2
      rw [if_neg hv, if_neg hy, hp, hidx] at e2
      exact List.append_cancel_left e2
    rw [hd, turnList_turnList hflip, restrictList, if_neg hv, if_pos hw,
      h.take_eq hv hw (missedNew_otherIndex v) hvk, List.take_append_drop]
  rw [if_neg hv, if_neg hw, h.take_restrictList 0 hv hw hvw]
  obtain ⟨hz, -, -, huniq⟩ := thirdEquator_spec w v hw hv hvw
  congr 1
  refine missedNew_injective ?_
  rw [missedNew_newIndex _ hz]
  exact (huniq _ (missedNew_not_isPole k) hwk.symm hvk.symm).symm

/-- The lists cut out cross the old diagonal in the same way from both sides. -/
theorem crossList_zero_one (hflip : Function.Involutive flip) {v x y : Fin 5} (hv : ¬IsPole v)
    (hx : ¬IsPole x) (hy : ¬IsPole y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    crossList flip (restrictList flip len A' 0) v x y =
      crossList flip (restrictList flip len A' 1) v x y := by
  obtain ⟨-, -, -, hux⟩ := thirdEquator_spec x v hx hv hvx
  obtain ⟨-, -, -, huy⟩ := thirdEquator_spec y v hy hv hvy
  have ex : thirdEquator x v = y := (hux y hy hxy.symm hvy.symm).symm
  have ey : thirdEquator y v = x := (huy x hx hxy hvx.symm).symm
  set kx := newIndex y with hkx
  set ky := newIndex x with hky
  have mx : missedNew kx = y := missedNew_newIndex y hy
  have my : missedNew ky = x := missedNew_newIndex x hx
  have hk : kx ≠ ky := fun e => hxy (by rw [← mx, ← my, e])
  have h0 : poleTet 0 = 0 := rfl
  have h4 : poleTet 4 = 1 := rfl
  have hl : ∀ (k : Fin 3), v ≠ missedNew k → ∀ p, IsPole p → (A' k v p).length =
      (len (poleTet p) v p).length + ((len (poleTet p) v (thirdEquator (missedNew k) v)).length -
        commonCount len v (thirdEquator (missedNew k) v)) := fun k hk p hp => by
    rw [h.length_eq k v p hk (fun e => missedNew_not_isPole k (e ▸ hp)) fun e => hv (e ▸ hp),
      newList, if_neg hv, if_pos hp]
    simp
  have hvkx : v ≠ missedNew kx := mx ▸ hvy
  have hvky : v ≠ missedNew ky := my ▸ hvx
  have e := h.inner kx ky hk v 0 4 ⟨hvkx, hvky⟩
    ⟨fun e => missedNew_not_isPole kx (e ▸ Or.inl rfl),
      fun e => missedNew_not_isPole ky (e ▸ Or.inl rfl)⟩
    ⟨fun e => missedNew_not_isPole kx (e ▸ Or.inr rfl),
      fun e => missedNew_not_isPole ky (e ▸ Or.inr rfl)⟩
    (fun e => hv (e ▸ Or.inl rfl)) (fun e => hv (e ▸ Or.inr rfl)) (by decide)
  have t0 := h.take_eq hv (show IsPole 0 from Or.inl rfl) hvkx hvky
  have t4 := h.take_eq hv (show IsPole 4 from Or.inr rfl) hvkx hvky
  rw [h0] at t0
  rw [h4] at t4
  set a := (len 0 v 0).length
  set b := (len 1 v 4).length
  have d : (A' kx v 0).drop a ++ turnList flip ((A' kx v 4).drop b) =
      (A' ky v 0).drop a ++ turnList flip ((A' ky v 4).drop b) := by
    rw [crossList, crossList, ← List.take_append_drop a (A' kx v 0),
      ← List.take_append_drop a (A' ky v 0), ← List.take_append_drop b (A' kx v 4),
      ← List.take_append_drop b (A' ky v 4), turnList_append, turnList_append, t0, t4,
      List.append_assoc, List.append_assoc] at e
    exact List.append_cancel_right
      (by simpa [List.append_assoc] using List.append_cancel_left e)
  have l0x := hl kx hvkx 0 (Or.inl rfl)
  have l4x := hl kx hvkx 4 (Or.inr rfl)
  have l0y := hl ky hvky 0 (Or.inl rfl)
  have l4y := hl ky hvky 4 (Or.inr rfl)
  rw [mx, ey, h0] at l0x
  rw [mx, ey, h4] at l4x
  rw [my, ex, h0] at l0y
  rw [my, ex, h4] at l4y
  have hdiag := h.diagonal v x y hv hx hy hvx hvy hxy
  simp only [commonCount] at l0x l4x l0y l4y
  have e2 := turnList_drop_append hflip d
  rw [show min ((A' kx v 0).drop a).length ((A' ky v 0).drop a).length = 0 by
      simp only [List.length_drop]; omega,
    show min ((A' kx v 4).drop b).length ((A' ky v 4).drop b).length = 0 by
      simp only [List.length_drop]; omega, List.drop_zero, List.drop_zero, List.drop_zero,
    List.drop_zero] at e2
  simp only [crossList, restrictList, if_neg hv, if_neg hx, if_neg hy, ex, ey,
    show oldPole 0 = 0 from rfl, show oldPole 1 = 4 from rfl, turnList_append,
    turnList_turnList hflip, List.append_assoc, ← hkx, ← hky]
  rw [← List.append_assoc (turnList flip _) ((A' ky v 0).drop _), e2, List.append_assoc]

end Fits

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The list at the corner named `(v, w)` of a new tetrahedron. -/
def newTetList (L' : T'.Tet → Fin 4 → Fin 4 → List α) (k : Fin 3) (v w : Fin 5) : List α :=
  L' (m.newTet k) (m.newVertex k v) (m.newVertex k w)

/-- A side of the old triangulation is at the common face or corresponds to a new side. -/
theorem inner_or_exists_sideCorr (x : T.Tet × Fin 4) :
    (∃ j, x = (m.oldTet j, m.oldVertex j (oldPole j))) ∨ ∃ x' φ, m.SideCorr x x' φ := by
  by_cases h : ∀ j, x.1 = m.oldTet j → ¬IsPole (m.oldLabel j x.2)
  · exact Or.inr (m.exists_sideCorr h)
  push Not at h
  obtain ⟨j, hj, hp⟩ := h
  refine Or.inl ⟨j, Prod.ext hj ?_⟩
  obtain ⟨hp', hj', -⟩ := oldPole_spec j
  have huniq : ∀ (j : Fin 2) v, IsPole v → v ≠ missedOld j → v = oldPole j := by
    unfold IsPole
    decide
  refine m.oldLabel_injective j ?_
  rw [m.oldLabel_oldVertex hj', huniq j _ hp (m.oldLabel_ne j x.2)]

/-- **Lists as long as the induced arcs and fitting after the move are carried from fitting lists
before it**, of the lengths of the arcs of the multicurve. -/
theorem exists_isPushed (hflip : Function.Involutive flip) (hT : T.IsOrientedIdeal)
    (γ : T.NormalMulticurve) {L' : T'.Tet → Fin 4 → Fin 4 → List α} (hL' : IsFitted flip L')
    (hlen : ∀ t a c, (L' t a c).length = (m.inducedArcs γ t a c).length) :
    ∃ L, IsPushed flip m L L' ∧ IsFitted flip L ∧
      ∀ t a c, (L t a c).length = (γ.arcs t a c).length := by
  classical
  have hγ := γ.isFitted hT
  let A' := newTetList m L'
  let len := oldList m γ.arcs
  have hA : Fits flip not len A' := by
    refine ⟨fun k v w hv hw hvw => ?_, fun k l hkl v x y hv hx hy hvx hvy hxy => ?_,
      fun v x y hv hx hy hvx hvy hxy => ?_⟩
    · have hne : m.newVertex k v ≠ m.newVertex k w := fun e => hvw (by
        rw [← m.newLabel_newVertex hv, e, m.newLabel_newVertex hw])
      show (L' _ _ _).length = _
      rw [hlen, (isPushed_induced m γ).newTet k _ _ hne, m.newLabel_newVertex hv,
        m.newLabel_newVertex hw]
    · have hlab := m.newLabel_newVertex (k := k) (v := missedNew l)
        (missedNew_injective.ne hkl.symm)
      obtain ⟨hn, hg⟩ := m.neighbourSide_newTet hkl hlab
      set g := T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l))
      have hu : ∀ {u : Fin 5}, u ≠ missedNew k → u ≠ missedNew l →
          m.newVertex k u ≠ m.newVertex k (missedNew l) ∧ g (m.newVertex k u) = m.newVertex l u :=
        fun {u} hk hl => by
          have h1 : m.newVertex k u ≠ m.newVertex k (missedNew l) := fun e => hl (by
            rw [← m.newLabel_newVertex hk, e, hlab])
          refine ⟨h1, m.newLabel_injective l ?_⟩
          rw [hg _ h1, m.newLabel_newVertex hk, m.newLabel_newVertex hl]
      have hd : ∀ {u u' : Fin 5}, u ≠ missedNew k → u' ≠ missedNew k → u ≠ u' →
          m.newVertex k u ≠ m.newVertex k u' := fun hk hk' h e => h (by
        rw [← m.newLabel_newVertex hk, e, m.newLabel_newVertex hk'])
      have e := hL' (m.newTet k) _ _ _ _ (hu hv.1 hv.2).1 (hu hx.1 hx.2).1 (hu hy.1 hy.2).1
        (hd hv.1 hx.1 hvx) (hd hv.1 hy.1 hvy) (hd hx.1 hy.1 hxy)
      rw [hn, (hu hv.1 hv.2).2, (hu hx.1 hx.2).2, (hu hy.1 hy.2).2] at e
      exact e.symm
    · have e := congrArg List.length (crossList_oldList_zero_one (m := m) hγ hv hx hy hvx hvy hxy)
      simpa [crossList, turnList] using e
  let L : T.Tet → Fin 4 → Fin 4 → List α := Function.extend m.oldTet
    (fun j a c =>
      if a = c then [] else restrictList flip len A' j (m.oldLabel j a) (m.oldLabel j c))
    fun t => if h : t ∉ Set.range m.oldTet then L' (m.keep ⟨t, h⟩).1 else fun _ _ => []
  have hkeep : ∀ t : {t // t ∉ Set.range m.oldTet}, L t.1 = L' (m.keep t).1 := fun t => by
    simp only [L]
    rw [Function.extend_apply' _ _ _ t.2, dif_pos t.2]
  have hold : ∀ j a c, a ≠ c →
      L (m.oldTet j) a c = restrictList flip len A' j (m.oldLabel j a) (m.oldLabel j c) :=
    fun j a c h => by
      simp only [L]
      rw [m.oldTet_injective.extend_apply, if_neg h]
  have hne : ∀ (j : Fin 2) {v w : Fin 5}, v ≠ missedOld j → w ≠ missedOld j → v ≠ w →
      m.oldVertex j v ≠ m.oldVertex j w := fun j v w hv hw hvw e => hvw (by
    rw [← m.oldLabel_oldVertex hv, e, m.oldLabel_oldVertex hw])
  have holdList : ∀ j v w, v ≠ missedOld j → w ≠ missedOld j → v ≠ w →
      oldList m L j v w = restrictList flip len A' j v w := fun j v w hv hw hvw => by
    rw [oldList, hold j _ _ (hne j hv hw hvw), m.oldLabel_oldVertex hv, m.oldLabel_oldVertex hw]
  have heq : ∀ {u : Fin 5}, ¬IsPole u → ∀ j, u ≠ missedOld j := fun hu j e =>
    hu (e ▸ isPole_missedOld j)
  have hcount : ∀ {v w : Fin 5}, ¬IsPole v → ¬IsPole w → v ≠ w →
      commonCount (oldList m L) v w = commonCount (restrictList flip len A') v w :=
    fun {v w} hv hw hvw => by
      rw [commonCount, commonCount, holdList 0 v w (heq hv 0) (heq hw 0) hvw,
        holdList 1 v w (heq hv 1) (heq hw 1) hvw]
  have hcommon : CommonAgree (oldList m L) := fun j v y hv hy hvy => by
    rw [hcount hv hy hvy, holdList j v y (heq hv j) (heq hy j) hvy,
      holdList 0 v y (heq hv 0) (heq hy 0) hvy]
    exact hA.commonAgree j v y hv hy hvy
  have hpush : IsPushed flip m L L' := by
    refine ⟨fun t => (hkeep t).symm, fun k a c hac => ?_⟩
    have hva := m.newLabel_ne k a
    have hwc := m.newLabel_ne k c
    have hvw := (m.newLabel_injective k).ne hac
    have e : A' k (m.newLabel k a) (m.newLabel k c) = L' (m.newTet k) a c := by
      simp [A', newTetList, m.newVertex_newLabel]
    rw [← e, ← hA.newList_restrictList hflip hva hwc hvw]
    unfold newList
    split_ifs with hv hw hw
    · rfl
    · rw [holdList _ _ _ (oldPole_poleTet _ hv).2 (heq hw _) hvw]
    · obtain ⟨hy, -, hyv, -⟩ :=
        thirdEquator_spec (missedNew k) _ (missedNew_not_isPole k) hv hva
      rw [holdList _ _ _ (heq hv _) (oldPole_poleTet _ hw).2 hvw,
        holdList _ _ _ (heq hv _) (heq hy _) hyv.symm, hcount hv hy hyv.symm]
    · rw [holdList _ _ _ (heq hv 0) (heq hw 0) hvw, hcount hv hw hvw]
  refine ⟨L, hpush, ?_, fun t a c => ?_⟩
  · intro t b a c d hab hcb hdb hac had hcd
    rcases inner_or_exists_sideCorr m (t, b) with ⟨j, hj⟩ | ⟨x', φ, hc⟩
    · simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨hp, hpj, -⟩ := oldPole_spec j
      have hlp := m.oldLabel_oldVertex hpj
      have hpole : ∀ {u : Fin 4}, u ≠ m.oldVertex j (oldPole j) → ¬IsPole (m.oldLabel j u) :=
        fun hu h => by
          have huniq : ∀ (j : Fin 2) v, IsPole v → v ≠ missedOld j → v = oldPole j := by
            unfold IsPole
            decide
          exact hu (m.oldLabel_injective j ((huniq j _ h (m.oldLabel_ne j _)).trans hlp.symm))
      have key : ∀ i : Fin 2, crossList flip (oldList m L i) (m.oldLabel j a) (m.oldLabel j c)
          (m.oldLabel j d) =
            crossList flip (restrictList flip len A' i) (m.oldLabel j a) (m.oldLabel j c)
              (m.oldLabel j d) := fun i => by
        rw [crossList, crossList,
          holdList i _ _ (heq (hpole hab) i) (heq (hpole hcb) i) ((m.oldLabel_injective j).ne hac),
          holdList i _ _ (heq (hpole hab) i) (heq (hpole hdb) i) ((m.oldLabel_injective j).ne had)]
      obtain ⟨hn, hg⟩ : T.neighbourSide (m.oldTet j) (m.oldVertex j (oldPole j)) =
            (m.oldTet j.rev, m.oldVertex j.rev (oldPole j.rev)) ∧
          ∀ u, u ≠ m.oldVertex j (oldPole j) → m.oldLabel j.rev
            (T.gluingPerm (m.oldTet j) (m.oldVertex j (oldPole j)) u) = m.oldLabel j u := by
        obtain ⟨hn, hg⟩ := m.neighbourSide_inner
          (m.oldLabel_oldVertex (show (0 : Fin 5) ≠ missedOld 0 by decide))
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact ⟨hn, hg⟩
        · have hn' := T.neighbourSide_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
          rw [hn] at hn'
          have hg' := T.gluingPerm_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
          rw [hn] at hg'
          refine ⟨hn', fun u hu => ?_⟩
          show m.oldLabel 0 _ = m.oldLabel 1 u
          rw [show T.gluingPerm (m.oldTet 1) (m.oldVertex 1 (oldPole 1)) =
            (T.gluingPerm (m.oldTet 0) (m.oldVertex 0 0)).symm from hg']
          set g := T.gluingPerm (m.oldTet 0) (m.oldVertex 0 0)
          have hne0 : g.symm u ≠ m.oldVertex 0 0 := fun e => hu (by
            rw [Equiv.symm_apply_eq] at e
            rw [e]
            exact (T.gluingPerm_apply_self _ _).trans (congrArg Prod.snd hn))
          rw [← hg _ hne0, Equiv.apply_symm_apply]
      rw [hn, fromCorner_oldTet, fromCorner_oldTet, hg a hab, hg c hcb, hg d hdb, key, key]
      have e := hA.crossList_zero_one hflip (hpole hab) (hpole hcb) (hpole hdb)
        ((m.oldLabel_injective j).ne hac) ((m.oldLabel_injective j).ne had)
        ((m.oldLabel_injective j).ne hcd)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact e.symm
      · exact e
    · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hc
      obtain ⟨hn, hg⟩ := m.glue_outer (t, b) x' φ hc y' ψ hy
      have hb : φ b = x'.2 := hc.apply
      have hφ : ∀ {u : Fin 4}, u ≠ b → φ u ≠ x'.2 := fun hu e => hu (φ.injective (e.trans hb.symm))
      have hgne : ∀ {u : Fin 4}, u ≠ b →
          T.gluingPerm t b u ≠ (T.neighbourSide t b).2 := fun hu e =>
        hu ((T.gluingPerm t b).injective (e.trans (T.gluingPerm_apply_self t b).symm))
      have e := hL' x'.1 x'.2 (φ a) (φ c) (φ d) (hφ hab) (hφ hcb) (hφ hdb) (φ.injective.ne hac)
        (φ.injective.ne had) (φ.injective.ne hcd)
      rw [hn, hg] at e
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at e
      rw [hpush.fromCorner_sideCorr hflip hcommon hy (hgne hab) (hgne hcb) (hgne hdb)
          ((T.gluingPerm t b).injective.ne hac) ((T.gluingPerm t b).injective.ne had)
          ((T.gluingPerm t b).injective.ne hcd),
        hpush.fromCorner_sideCorr hflip hcommon hc hab hcb hdb hac had hcd] at e
      exact e
  · by_cases ht : t ∈ Set.range m.oldTet
    · obtain ⟨j, rfl⟩ := ht
      by_cases hac : a = c
      · subst hac
        simp only [L]
        rw [m.oldTet_injective.extend_apply, if_pos rfl, γ.arcs_self]
        rfl
      rw [hold j a c hac, hA.length_restrictList (m.oldLabel_ne j a) (m.oldLabel_ne j c)
        ((m.oldLabel_injective j).ne hac)]
      simp [len, oldList, m.oldVertex_oldLabel]
    · rw [hkeep ⟨t, ht⟩, hlen, m.inducedArcs_keep γ ⟨t, ht⟩]

end SpineCalculus.MoveTransport

end
