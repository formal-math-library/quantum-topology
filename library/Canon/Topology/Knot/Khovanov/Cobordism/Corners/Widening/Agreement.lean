import Canon.Topology.Knot.Khovanov.Cobordism.Corners

open Set

namespace OneCobordism

variable {M N : OrientedZeroManifold}

/-- The printed form of a basic 1-cobordism: it does not contain circles, i.e. the normal form
has no circle component.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered (printed page 727). -/
def ContainsNoCircles (c : OneCobordism M N) : Prop :=
  c.circles = 0

/-- A 1-cobordism is basic (every component meets the boundary) iff it has no circles. -/
theorem isBasic_iff_circles_eq_zero (c : OneCobordism M N) : c.IsBasic ↔ c.circles = 0 := by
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

/-- The module's `IsBasic` agrees with the printed form: basic iff it does not contain circles. -/
theorem isBasic_iff_containsNoCircles (c : OneCobordism M N) :
    c.IsBasic ↔ c.ContainsNoCircles :=
  isBasic_iff_circles_eq_zero c

/-- The boundary of a 1-cobordism is the set of the arc endpoints: the start `0` and the end `1`
of each arc's interval. -/
theorem range_boundary (c : OneCobordism M N) :
    range c.boundary = {p | ∃ t, p = .inl ⟨t, 0⟩ ∨ p = .inl ⟨t, 1⟩} := by
  ext p
  constructor
  · rintro ⟨x | y, rfl⟩
    · by_cases h : M.isPlus x = true
      · exact ⟨.inl ⟨x, h⟩, .inl (by simp [OneCobordism.boundary, h])⟩
      · exact ⟨c.arc.symm (.inl ⟨x, by simpa using h⟩), .inr (by simp [OneCobordism.boundary, h])⟩
    · by_cases h : N.isPlus y = true
      · exact ⟨c.arc.symm (.inr ⟨y, h⟩), .inr (by simp [OneCobordism.boundary, h])⟩
      · exact ⟨.inr ⟨y, by simpa using h⟩, .inl (by simp [OneCobordism.boundary, h])⟩
  · rintro ⟨t, rfl | rfl⟩
    · rcases t with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact ⟨.inl x, by simp [OneCobordism.boundary, hx]⟩
      · exact ⟨.inr y, by simp [OneCobordism.boundary, hy]⟩
    · rcases h : c.arc t with ⟨x, hx⟩ | ⟨y, hy⟩
      · have ht : c.arc.symm (.inl ⟨x, hx⟩) = t := c.arc.symm_apply_eq.2 h.symm
        exact ⟨.inl x, by simp [OneCobordism.boundary, hx, ht]⟩
      · have ht : c.arc.symm (.inr ⟨y, hy⟩) = t := c.arc.symm_apply_eq.2 h.symm
        exact ⟨.inr y, by simp [OneCobordism.boundary, hy, ht]⟩

variable {E : OrientedZeroManifold} [IsEmpty E.Pt]

/-- For a cobordism `b` from the empty `E`, the arc ending at the plus point `x` of `N` starts at
the minus point `cap.symm x`. -/
theorem arc_symm_inr (b : OneCobordism E N) (x : {y : N.Pt // N.isPlus y = true}) :
    b.arc.symm (.inr x) = .inr (b.cap.symm x) := by
  rcases h : b.arc.symm (.inr x) with e | y
  · exact isEmptyElim e.1
  · simp [OneCobordism.cap, h]

/-- The corners of `S(b)` match, for every cobordism `b` from an empty `E`: the source `b W(b)`
and the target `Vert` of `S(b)` agree at each point of `N ⊔ N`. -/
theorem contractionSource_boundary (b : OneCobordism E N) (p : N.Pt ⊕ N.Pt) :
    b.contractionSource (b.capCup.boundary p) =
      b.contractionTarget ((OneCobordism.vert N).boundary p) := by
  rcases p with x | x <;> cases h : N.isPlus x <;>
    simp [OneCobordism.boundary, OneCobordism.contractionSource, OneCobordism.contractionTarget,
      OneCobordism.capCup, OneCobordism.vert, h, unitInterval.symm_zero, unitInterval.symm_one]

/-- The two maps of `S(b)` together cover exactly the boundary of the surface `b × [0, 1]`: the
bottom `b × {0}`, the top `b × {1}` and the sides `∂b × [0, 1]`. -/
theorem range_contractionSource_union_range_contractionTarget (b : OneCobordism E N) :
    Set.range b.contractionSource ∪ Set.range b.contractionTarget =
      {p : b.contraction | p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ Set.range b.boundary} := by
  ext ⟨q, s⟩
  constructor
  · rintro (⟨⟨x | y, t⟩ | ⟨j, θ⟩, h⟩ | ⟨⟨x | y, t⟩ | ⟨j, θ⟩, h⟩)
    · simp only [OneCobordism.contractionSource] at h
      exact .inl (Prod.ext_iff.1 h).2.symm
    · simp only [OneCobordism.contractionSource] at h
      exact .inr (.inl (Prod.ext_iff.1 h).2.symm)
    · obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
      rcases k with k | k <;>
        simp only [OneCobordism.contractionSource, Equiv.symm_apply_apply, Sum.elim_inl,
          Sum.elim_inr] at h
      · exact .inl (Prod.ext_iff.1 h).2.symm
      · exact .inr (.inl (Prod.ext_iff.1 h).2.symm)
    · simp only [OneCobordism.contractionTarget] at h
      refine .inr (.inr ⟨.inr x.1, ?_⟩)
      rw [← (Prod.ext_iff.1 h).1]
      simp [OneCobordism.boundary, x.2, arc_symm_inr]
    · simp only [OneCobordism.contractionTarget] at h
      refine .inr (.inr ⟨.inr y.1, ?_⟩)
      rw [← (Prod.ext_iff.1 h).1]
      simp [OneCobordism.boundary, y.2]
    · exact j.elim0
  · rintro (h0 | h1 | ⟨r, hr⟩)
    · left
      simp only at h0
      subst h0
      rcases q with ⟨e | y, u⟩ | ⟨j, θ⟩
      · exact isEmptyElim e.1
      · exact ⟨.inl ⟨.inl (b.cap y), unitInterval.symm u⟩,
          by simp [OneCobordism.contractionSource, unitInterval.symm_symm]⟩
      · exact ⟨.inr ⟨finSumFinEquiv (.inl j), -θ⟩, by
          simp only [OneCobordism.contractionSource, Equiv.symm_apply_apply, Sum.elim_inl,
            neg_neg]⟩
    · left
      simp only at h1
      subst h1
      rcases q with ⟨e | y, u⟩ | ⟨j, θ⟩
      · exact isEmptyElim e.1
      · exact ⟨.inl ⟨.inr y, u⟩, by simp [OneCobordism.contractionSource]⟩
      · exact ⟨.inr ⟨finSumFinEquiv (.inr j), θ⟩, by
          simp only [OneCobordism.contractionSource, Equiv.symm_apply_apply, Sum.elim_inr]⟩
    · right
      simp only at hr
      subst hr
      rcases r with e | y
      · exact isEmptyElim e
      · by_cases h : N.isPlus y = true
        · exact ⟨.inl ⟨.inl ⟨y, h⟩, s⟩,
            by simp [OneCobordism.contractionTarget, OneCobordism.boundary, h, arc_symm_inr]⟩
        · exact ⟨.inl ⟨.inr ⟨y, by simpa using h⟩, unitInterval.symm s⟩,
            by simp [OneCobordism.contractionTarget, OneCobordism.boundary, h,
              unitInterval.symm_symm]⟩

/-- The source map of `S(b)`, from `b W(b)` onto `b × {0, 1}`, is injective. -/
theorem contractionSource_injective (b : OneCobordism E N) :
    Function.Injective b.contractionSource := by
  have hs : ∀ a a' : unitInterval, unitInterval.symm a = unitInterval.symm a' ↔ a = a' :=
    fun a a' => ⟨fun h => by simpa [unitInterval.symm_symm] using congrArg unitInterval.symm h,
      fun h => h ▸ rfl⟩
  rintro (⟨x | y, t⟩ | ⟨j, θ⟩) (⟨x' | y', t'⟩ | ⟨j', θ'⟩) h <;>
    (try obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j) <;>
    (try obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective j') <;>
    (try rcases k with k | k) <;> (try rcases k' with k' | k') <;>
    simp only [OneCobordism.contractionSource, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr] at h <;>
    simp_all

/-- The target map of `S(b)`, from `Vert` onto `∂b × [0, 1]`, is injective. -/
theorem contractionTarget_injective (b : OneCobordism E N) :
    Function.Injective b.contractionTarget := by
  rintro (⟨x | y, t⟩ | ⟨j, θ⟩) (⟨x' | y', t'⟩ | ⟨j', θ'⟩) h <;>
    (try exact j.elim0) <;> (try exact j'.elim0) <;>
    simp_all [OneCobordism.contractionTarget]

end OneCobordism

namespace StdCobordism

open OrientedZeroManifold

/-- The model `n` has exactly `n` plus points. -/
theorem card_plus_std_eq (n : ℕ) : Fintype.card {x // (std n).isPlus x = true} = n := by
  show Fintype.card {k : Fin (2 * n) // decide ((k : ℕ) < n) = true} = n
  simp [Fintype.card_subtype, Fin.card_filter_val_lt]; omega

/-- The model `n` has exactly `n` minus points. -/
theorem card_minus_std_eq (n : ℕ) : Fintype.card {x // (std n).isPlus x = false} = n :=
  (std n).balanced.symm.trans (card_plus_std_eq n)

/-- The printed count: there are `(n + m)!` basic 1-cobordisms in `cob m n`.
See more: Khovanov, A functor-valued invariant of tangles, §6.4, unnumbered (printed page 727). -/
theorem nat_card_cob_eq_factorial (m n : ℕ) : Nat.card (cob m n) = (n + m).factorial := by
  classical
  let e : cob m n ≃ (OneCobordism.Tail (std n) (std m) ≃ OneCobordism.Head (std n) (std m)) :=
    { toFun := fun c => c.1.arc
      invFun := fun a => ⟨⟨a, 0⟩, (OneCobordism.isBasic_iff_circles_eq_zero _).2 rfl⟩
      left_inv := fun c =>
        Subtype.ext (OneCobordism.ext rfl
          ((OneCobordism.isBasic_iff_circles_eq_zero _).1 c.2).symm)
      right_inv := fun _ => rfl }
  have hT : Fintype.card (OneCobordism.Tail (std n) (std m)) = n + m := by
    simp only [Fintype.card_sum, card_plus_std_eq, card_minus_std_eq]
  have hH : Fintype.card (OneCobordism.Head (std n) (std m)) = n + m := by
    simp only [Fintype.card_sum, card_plus_std_eq, card_minus_std_eq]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq (hT.trans hH.symm)), hT]

end StdCobordism
