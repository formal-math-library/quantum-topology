/-
Tests of the moves of crossing codes.
-/
import Canon.Lemmas.Links3.Kuperberg.BasePoint
import Canon.Published3.Kuperberg.HeegaardMove
import Canon.Published3.Kuperberg.CrossingCode.Sanity
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests of the moves of Heegaard diagrams

The lower circles give generators of the fundamental group of the 3-manifold and the upper circles
give relators, up to conjugation.  The isotopy keeps the relators, a slide of lower circles changes
the generators, a slide of upper circles multiplies a relator by a conjugate of another one or of
its inverse, and the stabilisation adds a generator and the relator that kills it.  The base points
of the circles do not matter.
-/

namespace Published3.CrossingCode.MoveSanity

variable {m n : ℕ} {X Y : Type*}

/-- The lower circle on which a crossing lies. -/
noncomputable def circle (C : CrossingCode m n X) (x : X) : Fin m := (C.exists_lower x).choose

theorem circle_eq (C : CrossingCode m n X) {i : Fin m} {x : X} (h : x ∈ C.lower i) :
    circle C x = i :=
  Sanity.eq_of_mem_lower C (C.exists_lower x).choose_spec h

/-- The relator of an upper circle: the generators of the lower circles that it crosses, with the
signs of the crossings. -/
noncomputable def relator (C : CrossingCode m n X) (j : Fin n) : FreeGroup (Fin m) :=
  ((C.upper j).map fun x => FreeGroup.of (circle C x) ^ (C.sign x : ℤ)).prod

/-- Crossings stay on their circle when others are inserted. -/
theorem mem_of_isInsertion {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} (h : IsInsertion e w i L L') {k : Fin m} {x : X} (hx : x ∈ L k) :
    e x ∈ L' k := by
  obtain ⟨⟨l, hl, hi⟩, hk⟩ := h
  by_cases hki : k = i
  · subst hki
    exact hi.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem (hl.mem_iff.1 hx)))
  · exact (hk k hki).mem_iff.2 (List.mem_map_of_mem hx)

theorem mem_of_isInsertion_self {e : X → Y} {w : List Y} {i : Fin m} {L : Fin m → List X}
    {L' : Fin m → List Y} (h : IsInsertion e w i L L') {y : Y} (hy : y ∈ w) : y ∈ L' i := by
  obtain ⟨⟨l, -, hi⟩, -⟩ := h
  exact hi.mem_iff.2 (List.mem_append_right _ hy)

/-- Words that differ by a rotation have conjugate values. -/
theorem isConj_prod {G : Type*} [Group G] {l l' : List X} (h : l.IsRotated l') (f : X → G) :
    IsConj (l.map f).prod (l'.map f).prod := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append]
  nth_rw 1 [← List.take_append_drop (k % l.length) l]
  rw [List.map_append, List.prod_append]
  exact isConj_iff.2 ⟨((l.take (k % l.length)).map f).prod⁻¹, by group⟩

/-- **The isotopy keeps the relators**, up to conjugation. -/
theorem relator_of_isBigon {C : CrossingCode m n X} {D : CrossingCode m n Y} (h : C.IsBigon D)
    (k : Fin n) : IsConj (relator D k) (relator C k) := by
  obtain ⟨e, p, q, i, j, h1, h2, h3, h4⟩ := h
  have he : ∀ x, circle D (e x) = circle C x := fun x =>
    circle_eq D (mem_of_isInsertion h1 (C.exists_lower x).choose_spec)
  have hp : circle D p = i := circle_eq D (mem_of_isInsertion_self h1 (by simp))
  have hq : circle D q = i := circle_eq D (mem_of_isInsertion_self h1 (by simp))
  have hmap : ∀ l : List X,
      ((l.map e).map fun x => FreeGroup.of (circle D x) ^ (D.sign x : ℤ)).prod =
        (l.map fun x => FreeGroup.of (circle C x) ^ (C.sign x : ℤ)).prod := fun l => by
    simp [Function.comp_def, he, h3]
  have key : ∀ w : List Y, (w.map fun x => FreeGroup.of (circle D x) ^ (D.sign x : ℤ)).prod = 1 →
      IsInsertion e w j C.upper D.upper → IsConj (relator D k) (relator C k) := by
    rintro w hw ⟨⟨l, hl, hj⟩, hD⟩
    by_cases hk : k = j
    · subst hk
      refine (isConj_prod hj _).trans ?_
      rw [List.map_append, List.prod_append, hw, hmap, mul_one]
      exact (isConj_prod hl _).symm
    · refine (isConj_prod (hD k hk) _).trans ?_
      rw [hmap]
      exact IsConj.refl _
  rcases h2 with h2 | h2
  · refine key _ ?_ h2
    simp [hp, hq, h4]
  · refine key _ ?_ h2
    simp [hp, hq, h4]

/-- The change of generators of a slide: the circle number `j` was crossed, and now the circle
number `i` is crossed next to it. -/
def slideHom (i j : Fin m) (s t : ℤˣ) : FreeGroup (Fin m) →* FreeGroup (Fin m) :=
  FreeGroup.lift fun k => if k = j then
    (if s = 1 then FreeGroup.of j * FreeGroup.of i ^ (t : ℤ) else
      FreeGroup.of i ^ (t : ℤ) * FreeGroup.of j) else FreeGroup.of k

theorem slideHom_comp {i j : Fin m} (hij : i ≠ j) (s t : ℤˣ) :
    (slideHom i j s (-t)).comp (slideHom i j s t) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun k => ?_
  by_cases hk : k = j
  · subst hk
    by_cases hs : s = 1 <;> simp [slideHom, hs, hij]
  · simp [slideHom, hk]

/-- **A slide of lower circles changes the generators.** -/
theorem exists_mulEquiv_of_isLowerSlide [DecidableEq X] {C : CrossingCode m n X}
    {D : CrossingCode m n Y} (h : C.IsLowerSlide D) :
    ∃ φ : FreeGroup (Fin m) ≃* FreeGroup (Fin m),
      ∀ k, IsConj (relator D k) (φ (relator C k)) := by
  obtain ⟨e, c, i, j, s, t, l, hij, hl, h1, h2, h3, h4⟩ := h
  refine ⟨MonoidHom.toMulEquiv (slideHom i j s t) (slideHom i j s (-t)) (slideHom_comp hij s t)
    (by simpa using slideHom_comp hij s (-t)), fun k => ?_⟩
  have he : ∀ x, circle D (e x) = circle C x := fun x =>
    circle_eq D (mem_of_isInsertion h1 (C.exists_lower x).choose_spec)
  have hc : ∀ x ∈ C.lower j, circle D (c x) = i := fun x hx =>
    circle_eq D (mem_of_isInsertion_self h1 (List.mem_map_of_mem (by
      split_ifs <;> simpa using hl.mem_iff.1 hx)))
  suffices key : _ = slideHom i j s t (relator C k) from key ▸ isConj_prod (h2 k) _
  rw [relator, map_list_prod, List.map_flatMap, List.flatMap_def, List.prod_flatten,
    List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  by_cases hx : x ∈ C.lower j
  · have hj := circle_eq C hx
    rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or (C.sign x) with hs | hs <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [hx, he, hc, h3, h4, hs, hj, slideHom]
  · have hj : circle C x ≠ j := fun h => hx (h ▸ (C.exists_lower x).choose_spec)
    simp [hx, he, h3, hj, slideHom]

/-- **A slide of upper circles multiplies a relator by a conjugate of another one or of its
inverse**, so that the relators kill the same elements. -/
theorem forall_relator_iff_of_isLowerSlide_swap [DecidableEq X] {C : CrossingCode m n X}
    {D : CrossingCode m n Y} (h : C.swap.IsLowerSlide D.swap) {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) : (∀ k, f (relator D k) = 1) ↔ ∀ k, f (relator C k) = 1 := by
  obtain ⟨e, c, i, j, s, t, l, hij, hl, ⟨⟨l', hl', hi⟩, hk⟩, h2, h3, h4⟩ := h
  have h2' : ∀ k, (D.lower k).IsRotated ((C.lower k).flatMap fun x =>
    if x ∈ C.upper j then if C.sign x = s then [e x, c x] else [c x, e x] else [e x]) := h2
  have h3' : ∀ x, D.sign (e x) = C.sign x := h3
  have h4' : ∀ x ∈ C.upper j, D.sign (c x) = t * C.sign x := h4
  have hlj : (C.upper j).IsRotated l := hl
  have he : ∀ x, circle D (e x) = circle C x := fun x => circle_eq D <| by
    refine (h2' _).mem_iff.2 (List.mem_flatMap.2 ⟨x, (C.exists_lower x).choose_spec, ?_⟩)
    split_ifs <;> simp
  have hc : ∀ x ∈ C.upper j, circle D (c x) = circle C x := fun x hx => circle_eq D <| by
    refine (h2' _).mem_iff.2 (List.mem_flatMap.2 ⟨x, (C.exists_lower x).choose_spec, ?_⟩)
    rw [if_pos hx]
    split_ifs <;> simp
  have hmap : ∀ l : List X,
      ((l.map e).map fun x => FreeGroup.of (circle D x) ^ (D.sign x : ℤ)).prod =
        (l.map fun x => FreeGroup.of (circle C x) ^ (C.sign x : ℤ)).prod := fun l => by
    simp [Function.comp_def, he, h3']
  have hf : ∀ {a b : FreeGroup (Fin m)}, IsConj a b → (f a = 1 ↔ f b = 1) := fun h =>
    ⟨fun ha => isConj_one_right.1 (ha ▸ f.map_isConj h), fun hb =>
      isConj_one_left.1 (hb ▸ f.map_isConj h)⟩
  have hne : ∀ k, k ≠ i → (f (relator D k) = 1 ↔ f (relator C k) = 1) := fun k hki => by
    refine hf ((isConj_prod (hk k hki) _).trans ?_)
    rw [hmap]
    exact IsConj.refl _
  set w := ((if t = 1 then l else l.reverse).map c).map fun x =>
    FreeGroup.of (circle D x) ^ (D.sign x : ℤ) with hw
  have hw' : w.prod =
      (l.map fun x => FreeGroup.of (circle C x) ^ (C.sign x : ℤ)).prod ^ (t : ℤ) := by
    rcases Int.units_eq_one_or t with rfl | rfl
    · rw [hw, if_pos rfl, List.map_map, Units.val_one, zpow_one]
      refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
      have hx := hlj.mem_iff.2 hx
      simp [hc x hx, h4' x hx]
    · have hm : ¬ (-1 : ℤˣ) = 1 := by decide
      rw [hw, if_neg hm, List.map_map, show ((-1 : ℤˣ) : ℤ) = -1 from rfl, zpow_neg_one,
        List.prod_inv_reverse, List.map_reverse, List.map_map]
      refine congrArg (fun l : List (FreeGroup (Fin m)) => l.reverse.prod)
        (List.map_congr_left fun x hx => ?_)
      have hx := hlj.mem_iff.2 hx
      simp [hc x hx, h4' x hx]
  have hfi : f (relator C j) = 1 → (f (relator D i) = 1 ↔ f (relator C i) = 1) := fun h => by
    have h1 : f w.prod = 1 := by
      rw [hw', map_zpow, (hf (isConj_prod hlj _)).1 h, one_zpow]
    refine (hf (isConj_prod hi _)).trans ?_
    rw [List.map_append, List.prod_append, hmap, map_mul, h1, mul_one]
    exact hf (isConj_prod hl' _).symm
  constructor <;> intro h k <;> by_cases hki : k = i
  · rw [hki]
    exact (hfi ((hne j hij.symm).1 (h j))).1 (h i)
  · exact (hne k hki).1 (h k)
  · rw [hki]
    exact (hfi (h j)).2 (h i)
  · exact (hne k hki).2 (h k)

/-- **A slide keeps the fundamental group** of the 3-manifold: the lower circles are its generators
and the upper circles are its relators. -/
theorem nonempty_mulEquiv_of_isSlide [DecidableEq X] {C : CrossingCode m n X}
    {D : CrossingCode m n Y} (h : C.IsSlide D) :
    Nonempty (PresentedGroup (Set.range (relator C)) ≃*
      PresentedGroup (Set.range (relator D))) := by
  have key : ∀ φ : FreeGroup (Fin m) ≃* FreeGroup (Fin m),
      (∀ {G : Type} [Group G] (f : FreeGroup (Fin m) →* G),
        (∀ k, f (relator D k) = 1) ↔ ∀ k, f (φ (relator C k)) = 1) →
      Nonempty (PresentedGroup (Set.range (relator C)) ≃*
        PresentedGroup (Set.range (relator D))) := by
    refine fun φ hφ => ⟨QuotientGroup.congr _ _ φ ?_⟩
    rw [Subgroup.map_normalClosure _ _ φ.surjective, ← Set.range_comp]
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
    · rintro - ⟨k, rfl⟩
      refine (QuotientGroup.eq_one_iff _).1 ((hφ (QuotientGroup.mk' _)).1 (fun k => ?_) k)
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨k, rfl⟩)
    · rintro - ⟨k, rfl⟩
      refine (QuotientGroup.eq_one_iff _).1 ((hφ (QuotientGroup.mk' _)).2 (fun k => ?_) k)
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨k, rfl⟩)
  rcases h with h | h
  · obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_isLowerSlide h
    refine key φ fun f => forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩
    · exact isConj_one_right.1 (h ▸ f.map_isConj (hφ k))
    · exact isConj_one_left.1 (h ▸ f.map_isConj (hφ k))
  · exact key (MulEquiv.refl _) fun f => forall_relator_iff_of_isLowerSlide_swap h f

/-- **The stabilisation adds a generator and kills it.** -/
theorem relator_stabilise_zero (C : CrossingCode m n X) (ε : ℤˣ) :
    relator (C.stabilise ε) 0 = FreeGroup.of 0 ^ (ε : ℤ) := by
  have h : circle (C.stabilise ε) none = 0 := circle_eq _ (List.mem_singleton_self _)
  change (([none] : List (Option X)).map fun x =>
    FreeGroup.of (circle (C.stabilise ε) x) ^ ((C.stabilise ε).sign x : ℤ)).prod = _
  rw [List.map_singleton, List.prod_singleton, h]
  rfl

theorem relator_stabilise_succ (C : CrossingCode m n X) (ε : ℤˣ) (j : Fin n) :
    relator (C.stabilise ε) j.succ = FreeGroup.map Fin.succ (relator C j) := by
  have h : ∀ x, circle (C.stabilise ε) (some x) = (circle C x).succ := fun x =>
    circle_eq _ (List.mem_map_of_mem (C.exists_lower x).choose_spec)
  change (((C.upper j).map some).map fun x =>
    FreeGroup.of (circle (C.stabilise ε) x) ^ ((C.stabilise ε).sign x : ℤ)).prod = _
  rw [relator, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  change FreeGroup.of (circle (C.stabilise ε) (some x)) ^ (C.sign x : ℤ) = _
  simp [h]

/-! ### The base points -/

/-- **The isotopy does not depend on the base points.** -/
theorem isBigon_of_isTurned {C C' : CrossingCode m n X} {D D' : CrossingCode m n Y}
    (h : C.IsBigon D) (hC : IsTurned C C') (hD : IsTurned D D') : C'.IsBigon D' :=
  CrossingCode.isBigon_of_isTurned h hC hD

/-- **The slide does not depend on the base points.** -/
theorem isSlide_of_isTurned [DecidableEq X] {C C' : CrossingCode m n X} {D D' : CrossingCode m n Y}
    (h : C.IsSlide D) (hC : IsTurned C C') (hD : IsTurned D D') : C'.IsSlide D' :=
  CrossingCode.isSlide_of_isTurned h hC hD

/-! ### Examples -/

/-- The 3-sphere, after an arc of the lower circle has been pushed across the upper circle. -/
def finger : CrossingCode 1 1 (Fin 3) where
  lower := ![[0, 1, 2]]
  upper := ![[2, 1, 0]]
  sign := ![1, -1, 1]

theorem isBigon_finger : Sanity.sphere.IsBigon finger :=
  ⟨![0], 1, 2, 0, 0, ⟨⟨[0], by decide, by decide⟩, by decide⟩,
    Or.inr ⟨⟨[0], by decide, by decide⟩, by decide⟩, by decide, by decide⟩

/-- Two circles that cross twice, with the same signs. -/
def twice : CrossingCode 1 1 (Fin 2) where
  lower := ![[0, 1]]
  upper := ![[0, 1]]
  sign _ := 1

/-- The same circles, after an arc of the lower circle that contains its base point has been pushed
across the upper circle. -/
def fingerAtBase : CrossingCode 1 1 (Fin 4) where
  lower := ![[3, 0, 1, 2]]
  upper := ![[0, 1, 2, 3]]
  sign := ![1, 1, 1, -1]

theorem isBigon_fingerAtBase : twice.IsBigon fingerAtBase :=
  ⟨![0, 1], 2, 3, 0, 0, ⟨⟨[0, 1], by decide, by decide⟩, by decide⟩,
    Or.inl ⟨⟨[0, 1], by decide, by decide⟩, by decide⟩, by decide, by decide⟩

/-- The same orders with three crossings of the same sign. -/
def lensThree : CrossingCode 1 1 (Fin 3) where
  lower := ![[0, 1, 2]]
  upper := ![[2, 1, 0]]
  sign _ := 1

/-- Three crossings of the same sign are those of a lens space, which no isotopy reaches. -/
theorem not_isBigon_lensThree : ¬ Sanity.sphere.IsBigon lensThree := by
  rintro ⟨e, p, q, i, j, -, -, -, h⟩
  exact (by decide : (1 : ℤˣ) ≠ -1) h

/-- Two pairs of circles, the first with one crossing and the second with two. -/
def pairs : CrossingCode 2 2 (Fin 3) where
  lower := ![[2], [0, 1]]
  upper := ![[2], [0, 1]]
  sign := ![1, -1, 1]

/-- The first lower circle has slid over the second one, against its direction. -/
def slid : CrossingCode 2 2 (Fin 5) where
  lower := ![[2, 4, 3], [0, 1]]
  upper := ![[2], [0, 3, 4, 1]]
  sign := ![1, -1, 1, -1, 1]

theorem isSlide_slid : pairs.IsSlide slid := Or.inl
  ⟨![0, 1, 2], ![3, 4, 0], 0, 1, 1, -1, [0, 1], by decide, by decide,
    ⟨⟨[2], by decide, by decide⟩, by decide⟩, by decide, by decide, by decide⟩

/-- The same slide, along a band that ends between the two crossings of the second circle. -/
def slidBetween : CrossingCode 2 2 (Fin 5) where
  lower := ![[2, 3, 4], [0, 1]]
  upper := ![[2], [0, 3, 4, 1]]
  sign := ![1, -1, 1, -1, 1]

theorem isSlide_slidBetween : pairs.IsSlide slidBetween := Or.inl
  ⟨![0, 1, 2], ![3, 4, 0], 0, 1, 1, -1, [1, 0], by decide, by decide,
    ⟨⟨[2], by decide, by decide⟩, by decide⟩, by decide, by decide, by decide⟩

/-- **Upper circles slide as well**: the first upper circle has slid over the second one. -/
theorem isSlide_swap_slid : pairs.swap.IsSlide slid.swap :=
  isSlide_slid.symm

/-- The slides lead from a Heegaard diagram to Heegaard diagrams. -/
theorem isHeegaardDiagram_slid :
    pairs.IsHeegaardDiagram ∧ slid.IsHeegaardDiagram ∧ slidBetween.IsHeegaardDiagram := by
  decide +kernel

theorem isHeegaardDiagram_stabilise (ε : ℤˣ) : (finger.stabilise ε).IsHeegaardDiagram := by
  revert ε
  decide +kernel

end Published3.CrossingCode.MoveSanity
