/-
The two spines of the punctured 3-sphere are special.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.GluedSpine
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SphereSpines

/-!
# The spines of the punctured sphere are special

The first is dual to the five facets of the 4-simplex, the second to a gluing of four tetrahedra,
two pairs with one boundary.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex BipyramidSpines TetrahedralGluing

namespace SpineModels

/-- The labels of the corners of a facet of the 4-simplex in the facet across its face `a`, when the
corner `a` of the facet `t` is `t + a + 1`. -/
def turn (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![3, 0, 1, 2], ![3, 2, 0, 1], ![2, 3, 1, 0], ![1, 2, 3, 0]] a
  invFun := ![![3, 0, 1, 2], ![3, 2, 0, 1], ![2, 3, 1, 0], ![1, 2, 3, 0]] a.rev
  left_inv := by revert a; unfold Function.LeftInverse; decide
  right_inv := by revert a; unfold Function.RightInverse Function.LeftInverse; decide

/-- The boundary of the 4-simplex. -/
def fiveGluing : TetrahedralGluing (Fin 5) where
  partner f := (f.1 + f.2.succ, f.2.rev)
  vertexMap f := turn f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner f := by
    have : ∀ a, turn (Fin.rev a) = (turn a)⁻¹ := by decide
    exact this f.2

/-- Two tetrahedra on a triangle and a second such pair with the same boundary. -/
def fourGluing : TetrahedralGluing (Bool × Bool) where
  partner f := if f.2 = 3 then ((f.1.1, !f.1.2), 3) else ((!f.1.1, f.1.2), f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner _ := inv_one.symm

/-- The weights of the corners of the 4-simplex at a point of a facet. -/
def fiveMap (p : Σ _ : Fin 5, stdSimplex ℝ (Fin 4)) (i : Fin 5) : ℝ :=
  (Fin.cons 0 (p.2 : Fin 4 → ℝ) : Fin 5 → ℝ) (i - p.1)

theorem fiveMap_add (p : Σ _ : Fin 5, stdSimplex ℝ (Fin 4)) (j : Fin 5) :
    fiveMap p (p.1 + j) = (Fin.cons 0 (p.2 : Fin 4 → ℝ) : Fin 5 → ℝ) j := by
  rw [fiveMap, add_sub_cancel_left]

/-- Across a face the labels turn. -/
theorem succ_turn : ∀ a c : Fin 4,
    (turn a a).succ = 0 - a.succ ∧ (c ≠ a → (turn a c).succ = c.succ - a.succ) := by
  decide

/-- Points of two facets are glued when they have the same weights. -/
theorem fiveMap_eq_iff {p q : Σ _ : Fin 5, stdSimplex ℝ (Fin 4)} :
    (fiveGluing.Glued p q → fiveMap p = fiveMap q) ∧
      (fiveMap p = fiveMap q → p = q ∨ fiveGluing.Glued p q) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨s, y⟩ := q
  constructor
  · rintro ⟨a, ha, rfl, hc⟩
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, i = t + j := ⟨i - t, (add_sub_cancel t i).symm⟩
    rw [fiveMap_add ⟨t, x⟩, fiveMap, show t + j - (fiveGluing.partner (t, a)).1 = j - a.succ from
      add_sub_add_left_eq_sub _ _ _]
    refine Fin.cases ?_ (fun c => ?_) j
    · rw [← (succ_turn a a).1]
      exact ha.symm.trans (hc a).symm
    · rcases eq_or_ne c a with rfl | h
      · rw [sub_self]
        exact ha
      · rw [← (succ_turn a c).2 h]
        exact (hc c).symm
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, s = t + j := ⟨s - t, (add_sub_cancel t s).symm⟩
    have key : ∀ l, (Fin.cons 0 (x : Fin 4 → ℝ) : Fin 5 → ℝ) l =
        (Fin.cons 0 (y : Fin 4 → ℝ) : Fin 5 → ℝ) (l - j) := fun l => by
      have := congrFun h (t + l)
      rwa [fiveMap_add ⟨t, x⟩, fiveMap, add_sub_add_left_eq_sub] at this
    revert h key
    refine Fin.cases (fun _ key => .inl ?_) (fun a _ key => .inr ⟨a, ?_, rfl, fun c => ?_⟩) j
    · simp only [sub_zero] at key
      have : x = y := Subtype.ext (funext fun c => key c.succ)
      rw [add_zero, this]
    · exact (key a.succ).trans (by rw [sub_self]; rfl)
    · rcases eq_or_ne c a with rfl | h
      · have h₁ := key 0
        have h₂ := key c.succ
        rw [← (succ_turn c c).1] at h₁
        rw [sub_self] at h₂
        exact h₁.symm.trans h₂.symm
      · have := key c.succ
        rw [← (succ_turn a c).2 h] at this
        exact this.symm

theorem continuous_fiveMap : Continuous fiveMap := by
  refine continuous_sigma fun t => continuous_pi fun i => ?_
  change Continuous fun y : stdSimplex ℝ (Fin 4) => (Fin.cons 0 (y : Fin 4 → ℝ) : Fin 5 → ℝ) (i - t)
  refine Fin.cases ?_ (fun c => ?_) (i - t)
  · exact continuous_const
  · exact (continuous_apply c).comp continuous_subtype_val

/-- A largest weight is positive. -/
theorem pos_of_isMax {w : Fin 5 → ℝ} (hw : IsWeight w) {i : Fin 5} (h : ∀ k, w k ≤ w i) :
    0 < w i := by
  by_contra hn
  have := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => (h k).trans (not_lt.1 hn)
  rw [hw.2] at this
  exact absurd this (by norm_num)

/-- The weights on a facet whose largest value is attained twice. -/
theorem image_fiveMap : fiveMap '' {p | IsSpinePoint p.2} =
    {w | (IsWeight w ∧ ∃ e ∈ List.finRange 5, w e = 0) ∧ IsTopTwice w} := by
  ext w
  constructor
  · rintro ⟨⟨t, y⟩, ⟨a, b, hab, he, hmax⟩, rfl⟩
    have h := fiveMap_add ⟨t, y⟩
    have hall : ∀ P : ℝ → Prop, P 0 → (∀ c, P ((y : Fin 4 → ℝ) c)) → ∀ i, P (fiveMap ⟨t, y⟩ i) :=
      fun P h0 h1 i => Fin.cases (motive := fun j => P ((Fin.cons 0 (y : Fin 4 → ℝ) : Fin 5 → ℝ) j))
        h0 h1 (i - t)
    refine ⟨⟨⟨hall _ le_rfl y.2.1, ?_⟩, t, List.mem_finRange t, ?_⟩, t + a.succ, t + b.succ,
      ?_, ?_, ?_⟩
    · rw [← Equiv.sum_comp (Equiv.addLeft t)]
      simp only [Equiv.coe_addLeft, h, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add]
      exact (Fin.sum_univ_succ _).symm.trans y.2.2
    · have := h 0
      rwa [add_zero] at this
    · exact fun e => hab (Fin.succ_injective 4 (add_left_cancel e))
    · rw [h, h]
      exact he
    · rw [h]
      exact hall (· ≤ (y : Fin 4 → ℝ) a) (y.2.1 a) hmax
  · rintro ⟨⟨hw, e, -, he⟩, i, j, hij, hwij, hmax⟩
    have hsum := hw.2
    rw [← Equiv.sum_comp (Equiv.addLeft e)] at hsum
    simp only [Equiv.coe_addLeft] at hsum
    rw [Fin.sum_univ_succ, add_zero, he, zero_add] at hsum
    have hne : ∀ i, 0 < w i → ∃ a : Fin 4, i = e + a.succ := fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = e + j := ⟨i - e, (add_sub_cancel e i).symm⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by
        rintro rfl
        rw [add_zero, he] at hi
        exact lt_irrefl _ hi)
      exact ⟨a, rfl⟩
    have hi := pos_of_isMax hw hmax
    obtain ⟨a, rfl⟩ := hne i hi
    obtain ⟨b, rfl⟩ := hne j (hwij ▸ hi)
    refine ⟨⟨e, fun c => w (e + c.succ), fun c => hw.1 _, hsum⟩,
      ⟨a, b, fun h => hij (h ▸ rfl), hwij, fun c => hmax _⟩, funext fun i => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = e + j := ⟨i - e, (add_sub_cancel e i).symm⟩
    rw [fiveMap_add ⟨e, _⟩]
    refine Fin.cases ?_ (fun c => rfl) j
    rw [add_zero, he]
    rfl

/-- **The dual polyhedron of the five facets is special** and has five vertices. -/
theorem isSpecialPolyhedron_fiveSpine :
    IsSpecialPolyhedron fiveSpine.space ∧ (spineVertices fiveSpine.space).ncard = 5 := by
  have : CompactSpace fiveSpine.space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (finite_faces_realise _))
  obtain ⟨e⟩ := fiveGluing.nonempty_homeomorph_spineSet (ι := fun x : fiveSpine.space => place x)
    (place.continuous_of_finiteDimensional.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (injOn_place (mem_dualPart_iff.1 x.2).1 (mem_dualPart_iff.1 y.2).1 h))
    continuous_fiveMap (fun _ _ => fiveMap_eq_iff.1)
    (fun p q h => (fiveMap_eq_iff.2 h).elim (fun h => congrArg _ h) (Quot.sound ·)) (by
      rw [image_fiveMap]
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨h, h'⟩ := mem_dualPart_iff.1 x.2
        exact ⟨image_place_solidPart.subset ⟨x, h, rfl⟩, h'⟩
      · rintro ⟨h, h'⟩
        obtain ⟨x, hx, rfl⟩ := image_place_solidPart.symm.subset h
        exact ⟨⟨x, mem_dualPart_iff.2 ⟨hx, h'⟩⟩, rfl⟩)
  simpa using fiveGluing.isSpecialPolyhedron_of_homeomorph e

/-- The corners of one of two tetrahedra in the bipyramid. -/
def flatCorner (u : Bool) : Fin 4 → Fin 5 := ![0, 1, 2, bif u then 3 else 4]

/-- The weights of the corners of the bipyramid at a point of one of two tetrahedra. -/
def flatWeights (u : Bool) (y : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![y 0, y 1, y 2, bif u then y 3 else 0, bif u then 0 else y 3]

theorem flatWeights_corner (u : Bool) (y : Fin 4 → ℝ) :
    (∀ c, flatWeights u y (flatCorner u c) = y c) ∧
      ∀ i, (∃ c, flatCorner u c = i) ∨ flatWeights u y i = 0 := by
  constructor
  · intro c
    fin_cases c <;> cases u <;> rfl
  · intro i
    cases u <;> fin_cases i
    exacts [.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩, .inl ⟨2, rfl⟩, .inr rfl, .inl ⟨3, rfl⟩, .inl ⟨0, rfl⟩,
      .inl ⟨1, rfl⟩, .inl ⟨2, rfl⟩, .inl ⟨3, rfl⟩, .inr rfl]

variable {u u' : Bool} {y y' : Fin 4 → ℝ}

theorem inTwo_flatWeights (hy : y ∈ stdSimplex ℝ (Fin 4)) : InTwo (flatWeights u y) := by
  have h := hy.2
  rw [Fin.sum_univ_four] at h
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · obtain ⟨c, rfl⟩ | h := (flatWeights_corner u y).2 i
    exacts [(flatWeights_corner u y).1 c ▸ hy.1 c, h.ge]
  · rw [Fin.sum_univ_five]
    cases u <;> simpa [flatWeights] using h
  · cases u <;> simp [flatWeights]

theorem exists_flatWeights {w : Fin 5 → ℝ} (h : InTwo w) :
    ∃ u, ∃ y ∈ stdSimplex ℝ (Fin 4), flatWeights u y = w := by
  obtain ⟨⟨h0, h1⟩, h | h⟩ := h <;> rw [Fin.sum_univ_five, h] at h1
  · refine ⟨false, ![w 0, w 1, w 2, w 4], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> exact h0 _
    · simpa [Fin.sum_univ_four] using h1
    · funext i
      fin_cases i <;> simp [flatWeights, h]
  · refine ⟨true, ![w 0, w 1, w 2, w 3], ⟨fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i <;> exact h0 _
    · simpa [Fin.sum_univ_four] using h1
    · funext i
      fin_cases i <;> simp [flatWeights, h]

theorem isTopTwice_flatWeights_iff (hy : y ∈ stdSimplex ℝ (Fin 4)) :
    IsTopTwice (flatWeights u y) ↔ IsSpinePoint y := by
  obtain ⟨h, h'⟩ := flatWeights_corner u y
  have hinj : ∀ u, Function.Injective (flatCorner u) := by decide
  constructor
  · rintro ⟨i, j, hij, he, hmax⟩
    have hi := pos_of_isMax (inTwo_flatWeights hy).1 hmax
    obtain ⟨a, rfl⟩ := (h' i).resolve_right hi.ne'
    obtain ⟨b, rfl⟩ := (h' j).resolve_right (he ▸ hi.ne')
    rw [h, h] at he
    exact ⟨a, b, fun e => hij (e ▸ rfl), he, fun c => h a ▸ h c ▸ hmax _⟩
  · rintro ⟨a, b, hab, he, hmax⟩
    refine ⟨flatCorner u a, flatCorner u b, (hinj u).ne hab, by rw [h, h, he], fun k => ?_⟩
    rw [h]
    obtain ⟨c, rfl⟩ | hk := h' k
    exacts [h c ▸ hmax c, hk ▸ hy.1 a]

theorem flatWeights_injective (h : flatWeights u y = flatWeights u' y') :
    y = y' ∧ (u = u' ∨ y 3 = 0) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [flatWeights, Matrix.cons_val] at h0 h1 h2 h3 h4
  have : y 3 = y' 3 ∧ (u = u' ∨ y 3 = 0) := by
    cases u <;> cases u' <;> simp_all
  refine ⟨funext fun c => ?_, this.2⟩
  fin_cases c
  exacts [h0, h1, h2, this.1]

/-- The weights of the corners of the 4-simplex at a point of one of the four tetrahedra: two facets
and the two tetrahedra that fill the rest. -/
def fourMap (p : Σ _ : Bool × Bool, stdSimplex ℝ (Fin 4)) : Fin 5 → ℝ :=
  bif p.1.1 then flatWeights p.1.2 p.2 else threeCoords (combine (flatWeights p.1.2 p.2))

theorem combine_fourMap (p : Σ _ : Bool × Bool, stdSimplex ℝ (Fin 4)) :
    combine (fourMap p) = combine (flatWeights p.1.2 p.2) := by
  obtain ⟨⟨_ | _, u⟩, y⟩ := p
  exacts [(isWeight_threeCoords (combine_mem_solid (inTwo_flatWeights y.2).1)).2, rfl]

theorem fourMap_eq {y : stdSimplex ℝ (Fin 4)} {a : Fin 4} (ha : a ≠ 3) (h : y.1 a = 0)
    (t : Bool × Bool) :
    fourMap ⟨t, y⟩ = flatWeights t.2 y := by
  obtain ⟨_ | _, u⟩ := t
  · refine threeCoords_combine ⟨(inTwo_flatWeights y.2).1, ?_⟩
    fin_cases a
    exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd rfl ha]
  · rfl

theorem flatWeights_not {y : Fin 4 → ℝ} (h : y 3 = 0) (u u' : Bool) :
    flatWeights u y = flatWeights u' y := by
  cases u <;> cases u' <;> simp [flatWeights, h]

theorem fourMap_eq_of_glued {p q : Σ _ : Bool × Bool, stdSimplex ℝ (Fin 4)}
    (h : fourGluing.Glued p q) :
    fourMap p = fourMap q := by
  obtain ⟨⟨s, u⟩, x⟩ := p
  obtain ⟨t, y⟩ := q
  obtain ⟨a, ha, rfl, hc⟩ := h
  obtain rfl : y = x := Subtype.ext (funext hc)
  by_cases h3 : a = 3
  · subst h3
    simp [fourMap, fourGluing, flatWeights_not ha u (!u)]
  · rw [fourMap_eq h3 ha, fourMap_eq h3 ha]
    simp [fourGluing, h3]

theorem mk_eq_of_fourMap_eq {p q : Σ _ : Bool × Bool, stdSimplex ℝ (Fin 4)}
    (h : fourMap p = fourMap q) :
    Quot.mk fourGluing.Glued p = Quot.mk fourGluing.Glued q := by
  obtain ⟨⟨s, u⟩, x⟩ := p
  obtain ⟨⟨s', u'⟩, y⟩ := q
  have hc : combine (flatWeights u x) = combine (flatWeights u' y) :=
    (combine_fourMap _).symm.trans ((congrArg combine h).trans (combine_fourMap _))
  have hw : flatWeights u x = flatWeights u' y :=
    (twoCoords_combine (inTwo_flatWeights x.2)).symm.trans
      ((congrArg twoCoords hc).trans (twoCoords_combine (inTwo_flatWeights y.2)))
  obtain ⟨hy, hu⟩ := flatWeights_injective hw
  obtain rfl : x = y := Subtype.ext hy
  have key : ∀ s, Quot.mk fourGluing.Glued ⟨(s, u), x⟩ = Quot.mk fourGluing.Glued ⟨(s, u'), x⟩ :=
      fun s => by
    rcases eq_or_ne u u' with rfl | hne
    · rfl
    · exact Quot.sound
        ⟨3, hu.resolve_left hne, by simp [fourGluing, Bool.eq_not.2 hne.symm], fun _ => rfl⟩
  rcases eq_or_ne s s' with rfl | hs
  · exact key s
  obtain ⟨a, ha, h3⟩ : ∃ a : Fin 4, x.1 a = 0 ∧ a ≠ 3 := by
    have h' : flatWeights u x = threeCoords (combine (flatWeights u x)) := by
      cases s <;> cases s'
      exacts [absurd rfl hs, (h.trans hw.symm).symm,
        h.trans (congrArg (threeCoords ∘ combine) hw.symm), absurd rfl hs]
    have : InThree (flatWeights u x) := by
      rw [h']
      exact (isWeight_threeCoords (combine_mem_solid (inTwo_flatWeights x.2).1)).1
    rcases this.2 with h | h | h
    exacts [⟨0, h, by decide⟩, ⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
  exact (key s).trans
    (Quot.sound ⟨a, ha, by simp [fourGluing, h3, Bool.eq_not.2 hs.symm], fun _ => rfl⟩)

theorem continuous_flatWeights (u : Bool) : Continuous (flatWeights u) := by
  refine continuous_pi fun i => ?_
  cases u <;> fin_cases i <;> simp [flatWeights] <;> fun_prop

theorem continuous_fourMap : Continuous fourMap := continuous_sigma fun t => by
  have h := (continuous_flatWeights t.2).comp
    (continuous_subtype_val (p := (· ∈ stdSimplex ℝ (Fin 4))))
  obtain ⟨_ | _, u⟩ := t
  · refine threeChart.continuous.comp ((?_ : Continuous combine).comp h)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  · exact h

/-- The weights at the points of the polyhedron with the dual spine of two tetrahedra. -/
theorem image_fourMap : fourMap '' {p | IsSpinePoint p.2} = place '' fourSpine.space := by
  rw [space_fourSpine, image_union, image_inclusion duals_subset_solid.1]
  have hin : ∀ w, (IsWeight w ∧ ∃ e ∈ [3, 4], w e = 0) ↔ InTwo w := fun w => by simp [InTwo]
  ext w
  constructor
  · rintro ⟨⟨⟨_ | _, u⟩, y⟩, hy, rfl⟩
    · have hw := inTwo_flatWeights (u := u) y.2
      obtain ⟨x, hx, hxw⟩ := chart_three.2.2.symm.subset (combine_mem_solid hw.1)
      refine .inl ⟨x, ⟨hx, ?_⟩, (chart_three.1 x hx).symm.trans (congrArg threeCoords hxw)⟩
      rw [hxw, mem_dualTwo_iff (combine_mem_solid hw.1), twoCoords_combine hw]
      exact (isTopTwice_flatWeights_iff y.2).2 hy
    · obtain ⟨x, hx, hxw⟩ := image_place_solidPart.symm.subset
        ((hin _).2 (inTwo_flatWeights (u := u) y.2))
      refine .inr ⟨x, mem_dualPart_iff.2 ⟨hx, ?_⟩, hxw⟩
      rw [hxw]
      exact (isTopTwice_flatWeights_iff y.2).2 hy
  · rintro (⟨x, ⟨hx, h⟩, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hv := chart_three.2.2.subset ⟨x, hx, rfl⟩
      obtain ⟨hw, hc⟩ := isWeight_twoCoords hv
      obtain ⟨u, y, hy, he⟩ := exists_flatWeights hw
      rw [mem_dualTwo_iff hv, ← he, isTopTwice_flatWeights_iff hy] at h
      refine ⟨⟨(false, u), y, hy⟩, h, ?_⟩
      rw [← chart_three.1 x hx, ← hc, ← he]
      rfl
    · obtain ⟨h, h'⟩ := mem_dualPart_iff.1 hx
      obtain ⟨u, y, hy, he⟩ :=
        exists_flatWeights ((hin _).1 (image_place_solidPart.subset ⟨x, h, rfl⟩))
      rw [← he, isTopTwice_flatWeights_iff hy] at h'
      exact ⟨⟨(true, u), y, hy⟩, h', he⟩

/-- **The polyhedron with the dual spine of two tetrahedra is special** and has four vertices. -/
theorem isSpecialPolyhedron_fourSpine :
    IsSpecialPolyhedron fourSpine.space ∧ (spineVertices fourSpine.space).ncard = 4 := by
  have : CompactSpace fourSpine.space := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces finite_faces_fourSpine)
  obtain ⟨e⟩ := fourGluing.nonempty_homeomorph_spineSet (ι := fun x : fourSpine.space => place x)
    (place.continuous_of_finiteDimensional.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (injOn_place (fourSpine_subset x.2) (fourSpine_subset y.2) h))
    continuous_fourMap (fun _ _ => fourMap_eq_of_glued) (fun _ _ => mk_eq_of_fourMap_eq)
    ((range_comp place Subtype.val).trans (by rw [Subtype.range_coe, image_fourMap]))
  simpa using fourGluing.isSpecialPolyhedron_of_homeomorph e

end SpineModels

end
