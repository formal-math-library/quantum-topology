import Canon.Lemmas.Links2.Pseudomanifold.PositiveFacets
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation
import Canon.Published2.Pseudomanifold.Basic.Sanity
import Canon.Published2.Pseudomanifold.Oriented

/-!
# Tests for closed oriented pseudomanifolds

The boundary of a simplex is a closed oriented pseudomanifold; an infinite line is not closed, and
the projective plane with six vertices is a pseudomanifold without orientation. In dimension two or
more, a closed oriented pseudomanifold is the same as its family of positively listed facets. In
dimension zero it consists of two points with signs, or of none.
-/

namespace Published2.Pseudomanifold.OrientedSanity

open Geometry.SimplicialComplex PureComplex

/-- The boundary of the simplex with vertices `0, …, n + 1` is a closed oriented pseudomanifold of
dimension `n`: the facet opposite to `i`, with the vertices in order, has the sign `(-1) ^ i`. -/
theorem exists_simplexBoundary (n : ℕ) : ∃ X : ClosedOriented (Fin (n + 2)) n,
    (∀ s, s ∈ X.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      ∀ i : Fin (n + 2), X.orientation.toFun (fun k => Finsupp.single (i.succAbove k) 1) =
        (-1) ^ (i : ℕ) := by
  let K : PreAbstractSimplicialComplex (Fin (n + 2)) :=
    { faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
      isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hrs hr => ⟨hr, fun h =>
        hs.2 (Finset.univ_subset_iff.1 (h ▸ hrs))⟩⟩ }
  exact ⟨⟨K, Set.toFinite _, BasicSanity.isPseudomanifold_simplexBoundary fun _ => Iff.rfl,
    stdSimplexBoundary.orientation n⟩, fun _ => Iff.rfl,
      stdSimplexBoundary.orientation_toFun_succAbove⟩

/-- In dimension zero a closed oriented pseudomanifold has two points or none, with any signs: the
points with the sign `1` and those with the sign `-1` can be any two disjoint sets that have two
elements together, or none. -/
theorem exists_closedOriented_zero_iff {V : Type*} [DecidableEq V] {P N : Set V} :
    (∃ X : ClosedOriented V 0, ∀ v,
      (v ∈ P ↔ X.orientation.toFun (fun _ => Finsupp.single v 1) = 1) ∧
        (v ∈ N ↔ X.orientation.toFun (fun _ => Finsupp.single v 1) = -1)) ↔
    Disjoint P N ∧ (P ∪ N = ∅ ∨ (P ∪ N).ncard = 2) := by
  classical
  have hfacets {K : PreAbstractSimplicialComplex V} (hK : ∀ v, {v} ∈ K.faces ↔ v ∈ P ∪ N) :
      {s ∈ facets K 0 | ∅ ⊆ s}.ncard = (P ∪ N).ncard := by
    rw [← Set.ncard_image_of_injective (P ∪ N) Finset.singleton_injective]
    congr 1
    ext s
    constructor
    · rintro ⟨⟨hs, h1⟩, -⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      exact ⟨v, (hK v).1 hs, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨(hK v).2 hv, Finset.card_singleton v⟩, Finset.empty_subset _⟩
  constructor
  · rintro ⟨X, hX⟩
    have hface (v : V) : {v} ∈ X.complex.faces ↔ v ∈ P ∪ N := by
      rw [Set.mem_union, (hX v).1, (hX v).2]
      have h := isOrderedFace_single (K := X.complex) fun _ : Fin 1 => v
      refine ⟨fun hv => X.orientation.toFun_eq_one_or _ (h.2
        ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, hv⟩),
        fun hv => (h.1 (by_contra fun h' => ?_)).2⟩
      rw [X.orientation.toFun_eq_zero _ h'] at hv
      exact absurd hv (by decide)
    refine ⟨Set.disjoint_left.2 fun v hP hN => absurd
      (((hX v).1.1 hP).symm.trans ((hX v).2.1 hN)) (by decide), ?_⟩
    refine (P ∪ N).eq_empty_or_nonempty.imp_right fun ⟨v, hv⟩ => ?_
    exact (hfacets hface).symm.trans (X.isPseudomanifold.ncard_facets ∅
      ⟨⟨{v}, ⟨(hface v).2 hv, Finset.card_singleton v⟩, Finset.empty_subset _⟩, rfl⟩)
  · rintro ⟨hd, h2⟩
    let K : PreAbstractSimplicialComplex V :=
      { faces := {s | ∃ v ∈ P ∪ N, s = {v}}
        isRelLowerSet_faces := by
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨Finset.singleton_nonempty v, fun r hr hne =>
            ⟨v, hv, hne.subset_singleton_iff.1 hr⟩⟩ }
    let e (v : V) : V →₀ ℝ := Finsupp.single v 1
    have he : Function.Injective e := single_one_injective
    have hK (p : Fin 1 → V →₀ ℝ) : K.realization.IsOrderedFace p ↔ p 0 ∈ e '' (P ∪ N) := by
      have himage : Finset.univ.image p = {p 0} := by simp
      constructor
      · rintro ⟨-, _, ⟨v, hv, rfl⟩, h⟩
        exact ⟨v, hv, Finset.singleton_injective ((Finset.image_singleton _ v).symm.trans
          (h.trans himage))⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨Function.injective_of_subsingleton p, {v}, ⟨v, hv, rfl⟩,
          (Finset.image_singleton _ v).trans ((congrArg _ h).trans himage.symm)⟩
    let ω : K.realization.Orientation 0 :=
      { toFun := fun p => if p 0 ∈ e '' P then 1 else if p 0 ∈ e '' N then -1 else 0
        toFun_eq_zero := fun p hp => by
          rw [hK, Set.image_union, Set.mem_union, not_or] at hp
          rw [if_neg hp.1, if_neg hp.2]
        toFun_eq_one_or := fun p hp => by
          rw [hK, Set.image_union, Set.mem_union] at hp
          split_ifs with h₁ h₂
          exacts [.inl rfl, .inr rfl, (hp.elim h₁ h₂).elim]
        toFun_comp_perm := fun p π => by
          obtain rfl : π = 1 := Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
          rw [Equiv.Perm.sign_one, Units.val_one, one_mul]
          rfl
        opposite := fun _ _ _ _ h => ((K.realization.isRelLowerSet_faces h).1.ne_empty rfl).elim }
    have hfin : (P ∪ N).Finite := h2.elim (fun h => h ▸ Set.finite_empty) fun h =>
      Set.finite_of_ncard_ne_zero (by omega)
    refine ⟨⟨K, (hfin.image fun v => {v}).subset ?_, ⟨fun s hs => ?_, fun r hr => ?_⟩, ω⟩,
      fun v => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hs
      exact ⟨_, ⟨⟨v, hv, rfl⟩, Finset.card_singleton v⟩, subset_rfl⟩
    · obtain ⟨⟨_, ⟨⟨v, hv, -⟩, -⟩, -⟩, hr⟩ := hr
      rw [Finset.card_eq_zero.1 hr]
      exact (hfacets (K := K) fun w => ⟨fun ⟨v, hv, h⟩ => Finset.singleton_injective h ▸ hv,
        fun hw => ⟨w, hw, rfl⟩⟩).trans (h2.resolve_left (Set.Nonempty.ne_empty ⟨v, hv⟩))
    · change (v ∈ P ↔ (if e v ∈ e '' P then (1 : ℤ) else if e v ∈ e '' N then -1 else 0) = 1) ∧
        (v ∈ N ↔ (if e v ∈ e '' P then (1 : ℤ) else if e v ∈ e '' N then -1 else 0) = -1)
      rw [he.mem_set_image, he.mem_set_image]
      have h : v ∈ P → v ∉ N := fun h => Set.disjoint_left.1 hd h
      split_ifs <;> simp_all

/-- An infinite line is not closed. -/
theorem not_exists_line : ¬ ∃ X : ClosedOriented ℤ 1, ∀ s,
    s ∈ X.complex.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1} := by
  rintro ⟨X, hX⟩
  refine Set.infinite_range_of_injective (Finset.singleton_injective (α := ℤ))
    (X.finite.subset ?_)
  rintro _ ⟨i, rfl⟩
  exact (hX _).2 ⟨Finset.singleton_nonempty i, i, by simp⟩

/-- The projective plane with six vertices is a pseudomanifold of dimension two that has no
orientation. -/
theorem not_orientable_projectivePlane {K : PreAbstractSimplicialComplex (Fin 6)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5},
        {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} : Finset (Finset (Fin 6))), s ⊆ t) :
    IsPseudomanifold K 2 ∧ ¬ ∃ X : ClosedOriented (Fin 6) 2, X.complex = K := by
  constructor
  · have hfacet : ∀ s, s ∈ facets K 2 ↔ s ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
        {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} :
          Finset (Finset (Fin 6))) := fun s => by
      refine (and_congr_left' (hK s)).trans ?_
      revert s
      decide
    refine ⟨fun s hs => ?_, fun r hr => ?_⟩
    · obtain ⟨-, t, ht, hst⟩ := (hK s).1 hs
      exact ⟨t, (hfacet t).2 ht, hst⟩
    · have h : {s ∈ facets K 2 | r ⊆ s} = ((({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
          {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} :
            Finset (Finset (Fin 6))).filter (r ⊆ ·) : Finset (Finset (Fin 6))) :
              Set (Finset (Fin 6))) := by
        ext s
        simp only [Set.mem_ofPred_eq, hfacet, Finset.coe_filter]
      rw [h, Set.ncard_coe_finset]
      have hcard := hr.2
      clear h hr
      revert r
      decide
  · rintro ⟨X, rfl⟩
    let ω : Fin 6 → Fin 6 → Fin 6 → ℤ := fun a b c =>
      X.orientation.toFun fun i => Finsupp.single (![a, b, c] i) 1
    have hface : ∀ a b c : Fin 6, Function.Injective ![a, b, c] → ({a, b, c} : Finset (Fin 6)) ∈
        ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5},
          {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} : Finset (Finset (Fin 6))) →
        X.complex.realization.IsOrderedFace fun i => Finsupp.single (![a, b, c] i) (1 : ℝ) :=
      fun a b c hinj h => (isOrderedFace_single _).2 ⟨hinj, (hK _).2
        ⟨Finset.univ_nonempty.image _, _, h, fun x hx => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          fin_cases i <;> simp⟩⟩
    have hopp : ∀ a b c d : Fin 6, a ≠ b ∧ Function.Injective ![a, c, d] ∧
        Function.Injective ![b, c, d] ∧ (∀ x ∈ ({a, b} : Finset (Fin 6)), {x, c, d} ∈
          ({{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5},
            {1, 3, 4}, {2, 4, 5}, {1, 3, 5}} : Finset (Finset (Fin 6)))) →
        ω a c d = -ω b c d := by
      rintro a b c d ⟨hab, ha, hb, h⟩
      have h1 := hface a c d ha (h a (by simp))
      have h2 := hface b c d hb (h b (by simp))
      have hcons : ∀ x, (fun i => Finsupp.single (![x, c, d] i) (1 : ℝ)) =
          Fin.cons (Finsupp.single x 1) fun i => Finsupp.single (![c, d] i) 1 := fun x => by
        funext i
        fin_cases i <;> rfl
      simp only [ω, hcons] at h1 h2 ⊢
      refine X.orientation.opposite _ _ _ (fun h => hab (single_one_injective h)) ?_ h1 h2
      refine X.complex.realization.down_closed h1.2 (fun y hy => ?_) (Finset.univ_nonempty.image _)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩
    have hswap : ∀ a b c : Fin 6, ω b a c = -ω a b c := fun a b c => by
      have h := X.orientation.toFun_comp_perm (fun i => Finsupp.single (![a, b, c] i) 1)
        (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_one_mul] at h
      refine (congrArg X.orientation.toFun (funext fun i => ?_)).trans h
      fin_cases i <;> rfl
    have hcyc : ∀ a b c : Fin 6, ω b c a = ω a b c := fun a b c => by
      have h := X.orientation.toFun_comp_perm (fun i => Finsupp.single (![a, b, c] i) 1)
        (finRotate 3)
      rw [show Equiv.Perm.sign (finRotate 3) = 1 by decide, Units.val_one, one_mul] at h
      refine (congrArg X.orientation.toFun (funext fun i => ?_)).trans h
      fin_cases i <;> rfl
    have h₀ := X.orientation.toFun_eq_one_or _ (hface 0 1 2 (by decide) (by decide))
    change ω 0 1 2 = 1 ∨ ω 0 1 2 = -1 at h₀
    have h₁ := hopp 1 3 0 2 (by decide)
    have h₂ := hopp 2 4 0 3 (by decide)
    have h₃ := hopp 0 1 3 4 (by decide)
    have h₄ := hopp 3 2 1 4 (by decide)
    have h₅ := hopp 4 0 1 2 (by decide)
    have e₁ := hswap 0 1 2
    have e₂ := hcyc 3 0 2
    have e₃ := hswap 0 2 3
    have e₄ := hcyc 4 0 3
    have e₅ := hswap 1 3 4
    have e₆ := hswap 1 2 4
    have e₇ := hcyc 4 1 2
    omega

variable {V : Type*} [DecidableEq V] {n : ℕ} {P : Set (Fin (n + 3) → V)}

/-- In dimension two or more, a family `P` of lists of vertices consists of the positive lists of
the facets of a closed oriented pseudomanifold exactly when it is finite, its members have no
repetition, it is closed under even and never under odd permutations, and for each member that
consists of `a` and a list `g` of a ridge there is exactly one `b` for which the list of `b` and
`g` is negative: one facet induces the opposite orientation on the ridge. -/
theorem exists_closedOriented_iff : (∃ X : ClosedOriented V (n + 2), ∀ v : Fin (n + 3) → V,
      v ∈ P ↔ X.orientation.toFun (fun i => Finsupp.single (v i) 1) = 1) ↔
    P.Finite ∧ (∀ v ∈ P, Function.Injective v) ∧
      (∀ v ∈ P, ∀ π : Equiv.Perm (Fin (n + 3)), v ∘ π ∈ P ↔ Equiv.Perm.sign π = 1) ∧
      ∀ (a : V) (g : Fin (n + 2) → V), Fin.cons a g ∈ P →
        ∃! b, (Fin.cons b g : Fin (n + 3) → V) ∘ Equiv.swap 0 1 ∈ P :=
  Pseudomanifold.exists_closedOriented_iff

end Published2.Pseudomanifold.OrientedSanity
