import Canon.Topology.Knot.Khovanov.Cobordism.Corners
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Tests of oriented 0-manifolds, 1-cobordisms and basic 1-cobordisms

* the oriented 0-manifold `n`: it has `2 n` points, `n` of each sign, the plus points to the
  left; every oriented 0-manifold with as many plus as minus points is isomorphic to some `n` by
  a sign-preserving bijection, an unbalanced set of signed points is not one, and the
  sign-preserving permutations of the points of `m` number `m! · m!`;
* 1-cobordisms: the boundary points are pairwise distinct, the two ends of an arc lie in one
  component, an arc starts at the plus points of the source and at the minus points of the
  target, flipping twice gives the cobordism back, the closed ones are classified by their number
  of circles, and in the vertical cobordism each point of the source is joined to the same point
  of the target;
* basic 1-cobordisms: a cobordism is basic exactly when it has no circle components; the
  vertical cobordism is basic, it stops being basic when a circle is added, flipping a
  cobordism keeps it basic, and there are `(n + m)!` basic `(m, n)`-cobordisms;
* `(m, n)`-cobordisms: the source has `2 n` points and the target `2 m`, and the arc of a
  `(1, 0)`-cobordism joins the two points of its target; a `(2, 3)`-cobordism as in the figure of
  the source, with its five arcs, which is basic, and its flip, a `(3, 2)`-cobordism with the
  orientations of the arcs changed; the cup, a basic `(1, 0)`-cobordism with no boundary point
  on its source end, whose arc joins two points of its target end, and the cap, its flip, whose
  arc joins the two points of its source.

The file imports nothing that is built on the definitions under test, so that every test can be
read again over a changed definition.
-/

namespace OrientedZeroManifold.CornersSanity

/-- Value. The oriented 0-manifold `n` has `2 n` points. -/
theorem card_pt_std (n : ℕ) : Fintype.card (OrientedZeroManifold.std n).Pt = 2 * n :=
  Fintype.card_fin (2 * n)

/-- Value. The oriented 0-manifold `n` has `n` plus points. -/
theorem card_plus_std (n : ℕ) :
    Fintype.card {x // (OrientedZeroManifold.std n).isPlus x = true} = n := by
  show Fintype.card {k : Fin (2 * n) // decide ((k : ℕ) < n) = true} = n
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]
  omega

/-- Value. The oriented 0-manifold `n` has `n` minus points. -/
theorem card_minus_std (n : ℕ) :
    Fintype.card {x // (OrientedZeroManifold.std n).isPlus x = false} = n := by
  have h := card_plus_std n
  have hc := Fintype.card_subtype_compl
    (fun x : (OrientedZeroManifold.std n).Pt => (OrientedZeroManifold.std n).isPlus x = true)
  rw [h, card_pt_std] at hc
  rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x : (OrientedZeroManifold.std n).Pt =>
    ¬ (OrientedZeroManifold.std n).isPlus x = true) (fun x => by simp)), hc]
  omega

/-- Value. In the oriented 0-manifold `1` the left point is the plus point and the right point
is the minus point. -/
theorem isPlus_std_one :
    (OrientedZeroManifold.std 1).isPlus (0 : Fin 2) = true ∧
      (OrientedZeroManifold.std 1).isPlus (1 : Fin 2) = false := by
  decide

/-- Non-example. One point with the sign `+` is not the set of signed points of an oriented
0-manifold. -/
theorem not_exists_single_plus :
    ¬ ∃ M : OrientedZeroManifold, Nonempty (M.Pt ≃ Unit) ∧ ∀ x, M.isPlus x = true := by
  rintro ⟨M, ⟨e⟩, h⟩
  have h1 : Fintype.card {x // M.isPlus x = true} = 1 := by
    rw [Fintype.card_congr ((Equiv.subtypeUnivEquiv h).trans e)]
    rfl
  have h2 : Fintype.card {x // M.isPlus x = false} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => by simpa [h x.1] using x.2⟩
  have := M.balanced
  omega

/-- Property. Every oriented 0-manifold is isomorphic to the oriented 0-manifold `n`, for `n`
the number of its plus points, by a bijection that preserves the signs. -/
theorem exists_equiv_std (M : OrientedZeroManifold) :
    ∃ (n : ℕ) (e : M.Pt ≃ (OrientedZeroManifold.std n).Pt),
      ∀ x, (OrientedZeroManifold.std n).isPlus (e x) = M.isPlus x := by
  classical
  refine ⟨Fintype.card {x // M.isPlus x = true}, ?_⟩
  set n := Fintype.card {x // M.isPlus x = true} with hn
  have hp : Fintype.card {x // M.isPlus x = true} =
      Fintype.card {x // (OrientedZeroManifold.std n).isPlus x = true} :=
    (card_plus_std n).symm
  have hm : Fintype.card {x // M.isPlus x = false} =
      Fintype.card {x // (OrientedZeroManifold.std n).isPlus x = false} :=
    M.balanced.symm.trans (card_minus_std n).symm
  let ep := Fintype.equivOfCardEq hp
  let em := Fintype.equivOfCardEq hm
  let split (P : OrientedZeroManifold) :
      P.Pt ≃ {x // P.isPlus x = true} ⊕ {x // P.isPlus x = false} :=
    (Equiv.sumCompl (fun x => P.isPlus x = true)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => by simp))
  refine ⟨(split M).trans ((Equiv.sumCongr ep em).trans (split _).symm), fun x => ?_⟩
  by_cases hx : M.isPlus x = true
  · have : split M x = Sum.inl ⟨x, hx⟩ := by simp [split, Equiv.sumCompl, hx]
    simp only [Equiv.trans_apply, this, Equiv.sumCongr_apply, Sum.map_inl]
    rw [hx]
    have h2 : (split (OrientedZeroManifold.std n)).symm (Sum.inl (ep ⟨x, hx⟩)) =
        (ep ⟨x, hx⟩).1 := by
      simp [split]
    rw [h2]
    exact (ep ⟨x, hx⟩).2
  · have hx' : M.isPlus x = false := by simpa using hx
    have : split M x = Sum.inr ⟨x, hx'⟩ := by
      simp only [split, Equiv.sumCompl, Equiv.trans_apply, Equiv.coe_fn_symm_mk, dif_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr]
      rfl
    simp only [Equiv.trans_apply, this, Equiv.sumCongr_apply, Sum.map_inr]
    rw [hx']
    have h2 : (split (OrientedZeroManifold.std n)).symm (Sum.inr (em ⟨x, hx'⟩)) =
        (em ⟨x, hx'⟩).1 := by
      simp [split]
    rw [h2]
    exact (em ⟨x, hx'⟩).2

/-- Value. The mapping class group of the oriented 0-manifold `m`, the group of the permutations
of its points that preserve the signs, has `m! · m!` elements, as the product of two symmetric
groups on `m` letters has. -/
theorem card_signPreserving_perm_std (m : ℕ) :
    Nat.card {σ : Equiv.Perm (OrientedZeroManifold.std m).Pt //
      (OrientedZeroManifold.std m).isPlus ∘ σ = (OrientedZeroManifold.std m).isPlus} =
      m.factorial * m.factorial := by
  have hp : Nat.card {x : (OrientedZeroManifold.std m).Pt //
      (OrientedZeroManifold.std m).isPlus x = true} = m := by
    rw [Nat.card_eq_fintype_card]
    exact card_plus_std m
  have hm : Nat.card {x : (OrientedZeroManifold.std m).Pt //
      (OrientedZeroManifold.std m).isPlus x = false} = m := by
    rw [Nat.card_eq_fintype_card]
    exact card_minus_std m
  have h := Nat.card_eq_fintype_card.trans (DomMulAct.stabilizer_card
    (fun k : Fin (2 * m) => (OrientedZeroManifold.std m).isPlus k))
  rw [Fintype.prod_bool] at h
  simp only [← Nat.card_eq_fintype_card] at h
  exact h.trans (by
    rw [show Nat.card {a : Fin (2 * m) // (OrientedZeroManifold.std m).isPlus a = true} = m
        from hp,
      show Nat.card {a : Fin (2 * m) // (OrientedZeroManifold.std m).isPlus a = false} = m
        from hm])

end OrientedZeroManifold.CornersSanity

namespace OneCobordism.CornersSanity

open Set OrientedZeroManifold.CornersSanity

variable {M N : OrientedZeroManifold}

/-- Property. The boundary points of a 1-cobordism from `M` to `N` are pairwise distinct: the
boundary is a copy of the disjoint union of `M` and `N`. -/
theorem boundary_injective (c : OneCobordism M N) : Function.Injective c.boundary := by
  have h01 : (1 : unitInterval) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  intro p q hpq
  rcases p with x | y <;> rcases q with x' | y' <;>
    simp only [OneCobordism.boundary] at hpq <;> split_ifs at hpq with h1 h2 <;>
    simp_all [Sum.inl.injEq]

/-- Convention. A point of the source is a plus point exactly when an arc starts there: near a
plus point of the source the arc is oriented upward, into the cobordism. -/
theorem isPlus_source_iff (c : OneCobordism M N) (x : M.Pt) :
    M.isPlus x = true ↔ ∃ t : Tail M N, c.boundary (Sum.inl x) = Sum.inl ⟨t, 0⟩ := by
  have h01 : (1 : unitInterval) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  constructor
  · intro h
    exact ⟨Sum.inl ⟨x, h⟩, by simp [OneCobordism.boundary, h]⟩
  · rintro ⟨t, ht⟩
    by_contra h
    simp [OneCobordism.boundary, h, h01] at ht

/-- Convention. A point of the target is a plus point exactly when an arc ends there: near a
plus point of the target the arc is oriented upward, out of the cobordism. -/
theorem isPlus_target_iff (c : OneCobordism M N) (y : N.Pt) :
    N.isPlus y = true ↔ ∃ t : Tail M N, c.boundary (Sum.inr y) = Sum.inl ⟨t, 1⟩ := by
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  constructor
  · intro h
    exact ⟨c.arc.symm (Sum.inr ⟨y, h⟩), by simp [OneCobordism.boundary, h]⟩
  · rintro ⟨t, ht⟩
    by_contra h
    simp [OneCobordism.boundary, h, h01] at ht

/-- Property. The two ends of an arc of a 1-cobordism lie in one connected component: the arc
with tail `t` ends at the head `h` exactly when the two boundary points are connected. -/
theorem arc_eq_iff_boundary_connected (c : OneCobordism M N) (t : Tail M N) (h : Head M N) :
    c.arc t = h ↔ c.boundary (Sum.map Subtype.val Subtype.val h) ∈
      connectedComponent (c.boundary (Sum.map Subtype.val Subtype.val t)) := by
  classical
  have hT : c.boundary (Sum.map Subtype.val Subtype.val t) = .inl ⟨t, 0⟩ := by
    rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [OneCobordism.boundary, hx]
    · simp [OneCobordism.boundary, hy]
  have hH : c.boundary (Sum.map Subtype.val Subtype.val h) = .inl ⟨c.arc.symm h, 1⟩ := by
    rcases h with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [OneCobordism.boundary, hx]
    · simp [OneCobordism.boundary, hy]
  rw [hT, hH]
  constructor
  · rintro rfl
    rw [Equiv.symm_apply_apply]
    exact (isPreconnected_range (continuous_inl.comp continuous_sigmaMk)).subset_connectedComponent
      ⟨0, rfl⟩ ⟨1, rfl⟩
  · intro hmem
    let g : c.space → Bool := Sum.elim (fun p => decide (p.1 = t)) (fun _ => false)
    have hg : Continuous g :=
      continuous_sum_dom.2 ⟨continuous_sigma fun i =>
        show Continuous fun _ : unitInterval => decide (i = t) from continuous_const,
        continuous_const⟩
    have hs : IsClopen (g ⁻¹' {true}) := (isClopen_discrete _).preimage hg
    have hm := hs.connectedComponent_subset (x := .inl ⟨t, 0⟩) (by simp [g]) hmem
    have ht : c.arc.symm h = t := by simpa [g] using hm
    exact (c.arc.symm_apply_eq.1 ht).symm

/-- Non-example. No arc of a 1-cobordism joins two distinct plus points of its source: the arcs
that start at them are different components. So a matching of the boundary points that pairs two
plus points of the source, as an unoriented arc may, is not a 1-cobordism. -/
theorem not_boundary_connected_of_isPlus (c : OneCobordism M N) {x x' : M.Pt}
    (hx : M.isPlus x = true) (hx' : M.isPlus x' = true) (hne : x ≠ x') :
    c.boundary (Sum.inl x') ∉ connectedComponent (c.boundary (Sum.inl x)) := by
  intro hmem
  have h1 : c.boundary (Sum.map Subtype.val Subtype.val (c.arc (Sum.inl ⟨x, hx⟩))) ∈
      connectedComponent (c.boundary (Sum.inl x)) :=
    (arc_eq_iff_boundary_connected c (Sum.inl ⟨x, hx⟩) _).1 rfl
  rw [connectedComponent_eq hmem] at h1
  have h2 : c.arc (Sum.inl ⟨x', hx'⟩) = c.arc (Sum.inl ⟨x, hx⟩) :=
    (arc_eq_iff_boundary_connected c (Sum.inl ⟨x', hx'⟩) _).2 h1
  exact hne (by simpa using c.arc.injective h2.symm)

/-- Property. Flipping a cobordism upside down twice gives the cobordism back: the flip is an
involution that exchanges source and target. -/
theorem flip_flip (c : OneCobordism M N) : c.flip.flip = c := by
  refine OneCobordism.ext (Equiv.ext fun t => ?_) rfl
  rcases t with x | y <;> simp [OneCobordism.flip]

/-- Property. A closed 1-cobordism, from the empty 0-manifold to itself, is a disjoint union of
circles and nothing more: the closed 1-cobordisms are classified by their number of circles. -/
theorem circles_bijective :
    Function.Bijective fun c : OneCobordism (OrientedZeroManifold.std 0)
      (OrientedZeroManifold.std 0) => c.circles :=
  ⟨fun _ _ h => OneCobordism.ext (Equiv.ext fun t => (IsEmpty.false t).elim) h,
    fun k => ⟨{ arc := Equiv.equivOfIsEmpty _ _, circles := k }, rfl⟩⟩

/-- Example. In the vertical cobordism on `M` every point of the source is joined to the same
point of the target. -/
theorem vert_boundary_connected (M : OrientedZeroManifold) (x : M.Pt) :
    (vert M).boundary (Sum.inr x) ∈ connectedComponent ((vert M).boundary (Sum.inl x)) := by
  by_cases hx : M.isPlus x = true
  · exact (arc_eq_iff_boundary_connected (vert M) (Sum.inl ⟨x, hx⟩) (Sum.inr ⟨x, hx⟩)).1 rfl
  · have hx' : M.isPlus x = false := by simpa using hx
    have h : (vert M).boundary (Sum.inl x) ∈
        connectedComponent ((vert M).boundary (Sum.inr x)) :=
      (arc_eq_iff_boundary_connected (vert M) (Sum.inr ⟨x, hx'⟩) (Sum.inl ⟨x, hx'⟩)).1 rfl
    rw [← connectedComponent_eq h]
    exact mem_connectedComponent

/-- Characterisation. A 1-cobordism is basic exactly when it has no circle components. -/
theorem isBasic_iff_no_circles (c : OneCobordism M N) : c.IsBasic ↔ c.circles = 0 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨q, hq, r, rfl⟩ := h (.inr ⟨⟨0, by omega⟩, 0⟩)
    obtain ⟨_, h'⟩ := isClopen_range_inr.connectedComponent_subset (mem_range_self _) hq
    rcases r with x | y <;> simp only [OneCobordism.boundary] at h' <;> split_ifs at h'
  · intro h0 p
    rcases p with ⟨t, s⟩ | ⟨j, _⟩
    · have hc : IsPreconnected (range fun u : unitInterval => (Sum.inl ⟨t, u⟩ : c.space)) :=
        isPreconnected_range (continuous_inl.comp continuous_sigmaMk)
      refine ⟨.inl ⟨t, 0⟩, hc.subset_connectedComponent ⟨s, rfl⟩ ⟨0, rfl⟩, ?_⟩
      rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨.inl x, by simp [OneCobordism.boundary, hx]⟩
      · exact ⟨.inr y, by simp [OneCobordism.boundary, hy]⟩
    · exact absurd j.2 (by omega)

/-- Example. The vertical cobordism is basic. -/
theorem isBasic_vert (M : OrientedZeroManifold) : (vert M).IsBasic :=
  (isBasic_iff_no_circles _).2 rfl

/-- Non-example. The vertical cobordism on the oriented 0-manifold `1` together with one circle
is not basic. -/
theorem not_isBasic_vert_with_circle :
    ¬ ({ arc := (vert (OrientedZeroManifold.std 1)).arc, circles := 1 } :
      OneCobordism (OrientedZeroManifold.std 1) (OrientedZeroManifold.std 1)).IsBasic := fun h =>
  absurd ((isBasic_iff_no_circles _).1 h) (by decide)

/-- Non-example. A single circle, as a cobordism from the empty 0-manifold to itself, is not
basic. -/
theorem not_isBasic_circle :
    ¬ ({ arc := Equiv.equivOfIsEmpty _ _, circles := 1 } :
      OneCobordism (OrientedZeroManifold.std 0) (OrientedZeroManifold.std 0)).IsBasic := fun h =>
  absurd ((isBasic_iff_no_circles _).1 h) (by decide)

/-- Property. Flipping a cobordism upside down keeps it basic. -/
theorem isBasic_flip_iff (c : OneCobordism M N) : c.flip.IsBasic ↔ c.IsBasic := by
  rw [isBasic_iff_no_circles, isBasic_iff_no_circles]
  rfl

/-- Value. There are `(n + m)!` basic `(m, n)`-cobordisms. -/
theorem card_basic_stdCobordism (m n : ℕ) :
    Nat.card {c : StdCobordism m n // c.IsBasic} = (n + m).factorial := by
  classical
  let e : {c : StdCobordism m n // c.IsBasic} ≃
      (Tail (OrientedZeroManifold.std n) (OrientedZeroManifold.std m) ≃
        Head (OrientedZeroManifold.std n) (OrientedZeroManifold.std m)) :=
    { toFun := fun c => c.1.arc
      invFun := fun a => ⟨{ arc := a, circles := 0 }, (isBasic_iff_no_circles _).2 rfl⟩
      left_inv := fun c =>
        Subtype.ext (OneCobordism.ext rfl ((isBasic_iff_no_circles _).1 c.2).symm)
      right_inv := fun _ => rfl }
  have hT : Fintype.card
      (Tail (OrientedZeroManifold.std n) (OrientedZeroManifold.std m)) = n + m := by
    simp only [Fintype.card_sum, card_plus_std, card_minus_std]
  have hH : Fintype.card
      (Head (OrientedZeroManifold.std n) (OrientedZeroManifold.std m)) = n + m := by
    simp only [Fintype.card_sum, card_plus_std, card_minus_std]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq (hT.trans hH.symm)), hT]

/-- Value. There are two basic `(1, 1)`-cobordisms, and the only basic `(0, 0)`-cobordism is the
empty one. -/
theorem card_basic_stdCobordism_small :
    Nat.card {c : StdCobordism 1 1 // c.IsBasic} = 2 ∧
      Nat.card {c : StdCobordism 0 0 // c.IsBasic} = 1 :=
  ⟨card_basic_stdCobordism 1 1, card_basic_stdCobordism 0 0⟩

/-- Example. There is a basic cobordism from the empty 0-manifold to the 0-manifold `1`: one arc
with both ends on the target. -/
theorem exists_isBasic_stdCobordism_one_zero : ∃ c : StdCobordism 1 0, c.IsBasic := by
  have h := card_basic_stdCobordism 1 0
  obtain ⟨c⟩ := (Nat.card_pos_iff.1 (by rw [h]; decide)).1
  exact ⟨c.1, c.2⟩

/-- Value. An `(m, n)`-cobordism has the `2 n` points of the 0-manifold `n` on its source and
the `2 m` points of the 0-manifold `m` on its target: the index of the target is written
first. -/
theorem card_source_card_target {m n : ℕ} (c : StdCobordism m n) :
    Nat.card (range fun x : Fin (2 * n) => c.boundary (Sum.inl x)) = 2 * n ∧
      Nat.card (range fun y : Fin (2 * m) => c.boundary (Sum.inr y)) = 2 * m := by
  constructor
  · exact (Nat.card_range_of_injective (f := fun x : Fin (2 * n) => c.boundary (Sum.inl x))
      fun _ _ h => Sum.inl_injective (boundary_injective c h)).trans (Nat.card_fin _)
  · exact (Nat.card_range_of_injective (f := fun y : Fin (2 * m) => c.boundary (Sum.inr y))
      fun _ _ h => Sum.inr_injective (boundary_injective c h)).trans (Nat.card_fin _)

/-- Value. The source of a `(2, 3)`-cobordism has six points and its target has four. -/
theorem card_source_card_target_two_three (c : StdCobordism 2 3) :
    Nat.card (range fun x : Fin 6 => c.boundary (Sum.inl x)) = 6 ∧
      Nat.card (range fun y : Fin 4 => c.boundary (Sum.inr y)) = 4 :=
  card_source_card_target c

/-- Example. A `(1, 0)`-cobordism has empty source, and its arc joins the two points of its
target, the 0-manifold `1`. -/
theorem boundary_connected_stdCobordism_one_zero (c : StdCobordism 1 0) :
    c.boundary (Sum.inr (0 : Fin 2)) ∈ connectedComponent (c.boundary (Sum.inr (1 : Fin 2))) := by
  have key := arc_eq_iff_boundary_connected c (Sum.inr ⟨(1 : Fin 2), by decide⟩)
    (Sum.inr ⟨(0 : Fin 2), by decide⟩)
  refine key.1 ?_
  rcases c.arc (Sum.inr ⟨(1 : Fin 2), by decide⟩) with ⟨x, -⟩ | ⟨y, hy⟩
  · exact x.elim0
  · have hlt : decide (@Fin.val (2 * 1) y < 1) = true := hy
    have hy0 : y = (0 : Fin 2) := Fin.ext (by simpa using hlt)
    subst hy0
    rfl

/-- The plus points of the oriented 0-manifold `n`, numbered from the left. -/
def plusEquiv (n : ℕ) :
    {x : (OrientedZeroManifold.std n).Pt // (OrientedZeroManifold.std n).isPlus x = true} ≃
      Fin n where
  toFun x := ⟨Fin.val (n := 2 * n) x.1, by simpa [OrientedZeroManifold.std] using x.2⟩
  invFun i := ⟨(⟨i, by omega⟩ : Fin (2 * n)), by simp [OrientedZeroManifold.std]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The minus points of the oriented 0-manifold `n`, numbered from the left. -/
def minusEquiv (n : ℕ) :
    {x : (OrientedZeroManifold.std n).Pt // (OrientedZeroManifold.std n).isPlus x = false} ≃
      Fin n where
  toFun x := ⟨Fin.val (n := 2 * n) x.1 - n, by
    have h1 := Fin.isLt (n := 2 * n) x.1
    have h2 : n ≤ Fin.val (n := 2 * n) x.1 := by simpa [OrientedZeroManifold.std] using x.2
    omega⟩
  invFun i := ⟨(⟨i + n, by omega⟩ : Fin (2 * n)), by simp [OrientedZeroManifold.std]⟩
  left_inv x := by
    have h2 : n ≤ Fin.val (n := 2 * n) x.1 := by simpa [OrientedZeroManifold.std] using x.2
    exact Subtype.ext (Fin.ext (Nat.sub_add_cancel h2))
  right_inv i := Fin.ext (Nat.add_sub_cancel (n := i) (m := n))

/-- The basic `(m, n)`-cobordism with given arcs: the arc which starts at the `i`-th plus point
of the source, or at the `j`-th minus point of the target, ends where `σ` says, at a minus point
of the source or at a plus point of the target. -/
def ofArcs {m n : ℕ} (σ : Fin n ⊕ Fin m ≃ Fin n ⊕ Fin m) : StdCobordism m n where
  arc := (Equiv.sumCongr (plusEquiv n) (minusEquiv m)).trans
    (σ.trans (Equiv.sumCongr (minusEquiv n) (plusEquiv m)).symm)
  circles := 0

/-- The arcs of a `(2, 3)`-cobordism as in the figure of the source: the first two plus points of
the source are joined to the two plus points of the target, the third plus point of the source
to its first minus point, and the two minus points of the target to the other two minus points
of the source. -/
def figureArcs : Fin 3 ⊕ Fin 2 ≃ Fin 3 ⊕ Fin 2 where
  toFun := Sum.elim ![.inr 0, .inr 1, .inl 0] ![.inl 1, .inl 2]
  invFun := Sum.elim ![.inl 2, .inr 0, .inr 1] ![.inl 0, .inl 1]
  left_inv := by decide
  right_inv := by decide

/-- Example. A `(2, 3)`-cobordism, from the 0-manifold `3` to the 0-manifold `2`: five arcs, of
which four go through and one turns back. -/
def figureCobordism : StdCobordism 2 3 :=
  ofArcs figureArcs

/-- Example. The `(2, 3)`-cobordism of the example is basic. -/
theorem isBasic_figureCobordism : figureCobordism.IsBasic :=
  (isBasic_iff_no_circles _).2 rfl

/-- Value. In the `(2, 3)`-cobordism of the example the first plus point of the source is joined
to the first plus point of the target, the third plus point of the source to the first minus
point of the source, and the second minus point of the target to the third minus point of the
source. -/
theorem figureCobordism_boundary_connected :
    figureCobordism.boundary (Sum.inr (0 : Fin 4)) ∈
        connectedComponent (figureCobordism.boundary (Sum.inl (0 : Fin 6))) ∧
      figureCobordism.boundary (Sum.inl (3 : Fin 6)) ∈
        connectedComponent (figureCobordism.boundary (Sum.inl (2 : Fin 6))) ∧
      figureCobordism.boundary (Sum.inl (5 : Fin 6)) ∈
        connectedComponent (figureCobordism.boundary (Sum.inr (3 : Fin 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (arc_eq_iff_boundary_connected figureCobordism (Sum.inl ⟨(0 : Fin 6), by decide⟩)
      (Sum.inr ⟨(0 : Fin 4), by decide⟩)).1 rfl
  · exact (arc_eq_iff_boundary_connected figureCobordism (Sum.inl ⟨(2 : Fin 6), by decide⟩)
      (Sum.inl ⟨(3 : Fin 6), by decide⟩)).1 rfl
  · exact (arc_eq_iff_boundary_connected figureCobordism (Sum.inr ⟨(3 : Fin 4), by decide⟩)
      (Sum.inl ⟨(5 : Fin 6), by decide⟩)).1 rfl

/-- Non-example. In the `(2, 3)`-cobordism of the example the first plus point of the source is
not joined to the second plus point of the target. -/
theorem figureCobordism_not_boundary_connected :
    figureCobordism.boundary (Sum.inr (1 : Fin 4)) ∉
      connectedComponent (figureCobordism.boundary (Sum.inl (0 : Fin 6))) := by
  intro h
  have h1 := (arc_eq_iff_boundary_connected figureCobordism (Sum.inl ⟨(0 : Fin 6), by decide⟩)
    (Sum.inr ⟨(1 : Fin 4), by decide⟩)).2 h
  have h2 : figureCobordism.arc (Sum.inl ⟨(0 : Fin 6), by decide⟩) =
      Sum.inr ⟨(0 : Fin 4), by decide⟩ := rfl
  rw [h2] at h1
  exact absurd (congrArg (fun y : Fin 4 => (y : ℕ)) (congrArg Subtype.val (Sum.inr_injective h1)))
    (by decide)

/-- Value. Flipping the `(2, 3)`-cobordism of the example gives a `(3, 2)`-cobordism in which
all orientations are changed: the arc that turned back from the third plus point of the source
to its first minus point now runs, on the target, from that minus point to that plus point. -/
theorem flip_figureCobordism_arc :
    (figureCobordism.flip : StdCobordism 3 2).arc (Sum.inr ⟨(3 : Fin 6), by decide⟩) =
      Sum.inr ⟨(2 : Fin 6), by decide⟩ :=
  rfl

/-- Example. The cup: there is a basic `(1, 0)`-cobordism; it has no boundary point on its
source end, and its arc joins two distinct points of its target end. The two ends are read from
the cobordism itself, so that the statement can be read with the two indices of a cobordism
exchanged; it is then false, since a cobordism with empty target has no boundary point there. -/
theorem exists_cup_stdCobordism_one_zero :
    ∃ c : StdCobordism 1 0, c.IsBasic ∧ (range fun x => c.boundary (Sum.inl x)) = ∅ ∧
      ∃ y y', y ≠ y' ∧
        c.boundary (Sum.inr y) ∈ connectedComponent (c.boundary (Sum.inr y')) := by
  obtain ⟨c, hc⟩ := exists_isBasic_stdCobordism_one_zero
  exact ⟨c, hc, range_eq_empty _, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) ≠ 1 by decide,
    boundary_connected_stdCobordism_one_zero c⟩

/-- Example. The cap: the flip of a `(1, 0)`-cobordism is a `(0, 1)`-cobordism, the evaluation
of a point and its dual. Its target is empty, and its arc runs from the plus point of its source
to the minus point. -/
theorem flip_boundary_connected_stdCobordism_one_zero (c : StdCobordism 1 0) :
    (c.flip : StdCobordism 0 1).boundary (Sum.inl (1 : Fin 2)) ∈
      connectedComponent ((c.flip : StdCobordism 0 1).boundary (Sum.inl (0 : Fin 2))) := by
  have key := arc_eq_iff_boundary_connected (c.flip : StdCobordism 0 1)
    (Sum.inl ⟨(0 : Fin 2), by decide⟩) (Sum.inl ⟨(1 : Fin 2), by decide⟩)
  refine key.1 ?_
  rcases (c.flip : StdCobordism 0 1).arc (Sum.inl ⟨(0 : Fin 2), by decide⟩) with
    ⟨x, hx⟩ | ⟨y, -⟩
  · have hlt : decide (@Fin.val (2 * 1) x < 1) = false := hx
    have hx1 : x = (1 : Fin 2) := Fin.ext (by
      have h1 : ¬ (@Fin.val (2 * 1) x < 1) := by simpa using hlt
      have h2 : @Fin.val (2 * 1) x < 2 * 1 := x.2
      show @Fin.val (2 * 1) x = 1
      omega)
    subst hx1
    rfl
  · exact y.elim0

end OneCobordism.CornersSanity
