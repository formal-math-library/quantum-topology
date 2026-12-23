import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Burnside.PointFunctor
import Canon.Lemmas.Khovanov.BurnsideUnique
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Lemmas.Published5.AddCoordinate
import Canon.Lemmas.Published5.BurnsideEdge
import Canon.Published5.Burnside.Restriction

/-!
# Tests for the restriction of diagrams and of their refinements

* Which families are convex: exactly those for which the formulas of the source give a functor.
* The Khovanov functor: its parts in sets of quantum gradings, and the parts `F₊` and `F₋` of a
  diagram with a marked point, are restrictions; the last two are isomorphic.
* Refinements: the maps of a restriction, and a restriction of a functor of the source.
-/

namespace Published5

namespace Burnside

namespace RestrictionSanity

open CategoryTheory BoxMap _root_.Burnside

universe w v u₁ u

/-- The elements of a correspondence that lead from `x` to `y`. -/
abbrev Between {X Y : FiniteSet.{u}} (A : X ⟶ Y) (x : X.carrier) (y : Y.carrier) : Type u :=
  {t : A.carrier // A.source t = x ∧ A.target t = y}

/-- The number of elements of a composite correspondence from `x` to `z` is the sum over `y` of the
products of the numbers of elements from `x` to `y` and from `y` to `z`. -/
theorem card_between_comp {X Y Z : FiniteSet.{u}} [Fintype Y.carrier] (A : X ⟶ Y) (B : Y ⟶ Z)
    (x : X.carrier) (z : Z.carrier) :
    Nat.card (Between (A ≫ B) x z) = ∑ y, Nat.card (Between A x y) * Nat.card (Between B y z) := by
  have := A.finite
  have := B.finite
  simp_rw [← Nat.card_prod]
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p => ⟨A.target p.1.1.2, ⟨p.1.1.2, p.2.1, rfl⟩, ⟨p.1.1.1, p.1.2.symm, p.2.2⟩⟩
      invFun := fun q => ⟨⟨(q.2.2.1, q.2.1.1), q.2.1.2.2.trans q.2.2.2.1.symm⟩,
        q.2.1.2.1, q.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_, ⟨s, hs, rfl⟩, t⟩
        rfl }

section Diagram

variable {B : Type u₁} [Bicategory.{w, v} B] {F : StrictlyUnitaryLaxFunctor B FiniteSet.{u}}
  {S : ∀ b : B, Set (F.obj b).carrier}

/-- Value (Notation 9.7). The restriction to `S` has the set `S b` at `b`. -/
theorem carrier_restrict_obj (hS : IsConvex F S) (b : B) : ((restrict hS).obj b).carrier = S b :=
  rfl

/-- Value (Notation 9.7). The elements from `x` to `y` in the correspondences of the restriction
are those of the diagram. -/
theorem card_between_restrict (hS : IsConvex F S) {a b : B} (f : a ⟶ b) (x : S a) (y : S b) :
    Nat.card (Between ((restrict hS).map f) x y) = Nat.card (Between (F.map f) x.1 y.1) :=
  Nat.card_congr
    { toFun := fun t => ⟨t.1.1, congrArg Subtype.val t.2.1, congrArg Subtype.val t.2.2⟩
      invFun := fun t => ⟨⟨t.1, by rw [t.2.1]; exact x.2, by rw [t.2.2]; exact y.2⟩,
        Subtype.ext t.2.1, Subtype.ext t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Property. The convex families are exactly those for which the construction of the source can
give a functor: those for which some strictly unitary lax 2-functor has the sets `S b` and the
same numbers of elements between the elements of these sets as the diagram. -/
theorem isConvex_iff : IsConvex F S ↔
    ∃ (G : StrictlyUnitaryLaxFunctor B FiniteSet.{u}) (e : ∀ b, (G.obj b).carrier ≃ S b),
      ∀ ⦃a b : B⦄ (f : a ⟶ b) (x : (G.obj a).carrier) (y : (G.obj b).carrier),
        Nat.card (Between (G.map f) x y) = Nat.card (Between (F.map f) (e a x).1 (e b y).1) := by
  classical
  refine ⟨fun hS => ⟨restrict hS, fun _ => Equiv.refl _, fun _ _ => card_between_restrict hS⟩, ?_⟩
  rintro ⟨G, e, h⟩ a b c f g p hp hp'
  have h1 : ∀ (H : StrictlyUnitaryLaxFunctor B FiniteSet.{u}) x z,
      Nat.card (Between (H.map f ≫ H.map g) x z) = Nat.card (Between (H.map (f ≫ g)) x z) :=
    fun H x z => Nat.card_congr ((H.mapComp f g).toEquiv.subtypeEquiv fun t => by
      rw [(H.mapComp f g).source_comm, (H.mapComp f g).target_comm])
  have := (F.obj b).finite
  have := (G.obj b).finite
  let := Fintype.ofFinite (F.obj b).carrier
  let := Fintype.ofFinite (G.obj b).carrier
  have h2 := (h (f ≫ g) ((e a).symm ⟨_, hp⟩) ((e c).symm ⟨_, hp'⟩)).symm
  simp only [← h1, card_between_comp, h, Equiv.apply_symm_apply] at h2
  by_contra hb
  have := (F.map f).finite
  have := (F.map g).finite
  let T y := Nat.card (Between (F.map f) ((F.map f).source p.1.2) y) *
    Nat.card (Between (F.map g) y ((F.map g).target p.1.1))
  let ι : (G.obj b).carrier ↪ (F.obj b).carrier :=
    ⟨fun y => (e b y).1, Subtype.val_injective.comp (e b).injective⟩
  have h3 : ∑ y ∈ Finset.univ.map ι, T y < ∑ y, T y := by
    refine Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
      (Finset.mem_univ ((F.map f).target p.1.2)) (fun hy => ?_)
      (Nat.mul_pos (Nat.card_pos_iff.2 ⟨⟨p.1.2, rfl, rfl⟩, inferInstance⟩)
        (Nat.card_pos_iff.2 ⟨⟨p.1.1, p.2.symm, rfl⟩, inferInstance⟩)) fun _ _ _ => Nat.zero_le _
    obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hy
    exact hb (hy ▸ (e b y).2)
  exact h2.not_gt ((Finset.sum_map Finset.univ ι T).symm.trans_lt h3)

/-- Property. A family is convex if every element that begins in it ends in it. -/
theorem isConvex_of_target_mem
    (h : ∀ ⦃a b : B⦄ (f : a ⟶ b) (t : (F.map f).carrier),
      (F.map f).source t ∈ S a → (F.map f).target t ∈ S b) : IsConvex F S :=
  fun _ _ _ f _ p hp _ => h f p.1.2 hp

/-- Property. A family is convex if every element that ends in it begins in it. -/
theorem isConvex_of_source_mem
    (h : ∀ ⦃a b : B⦄ (f : a ⟶ b) (t : (F.map f).carrier),
      (F.map f).target t ∈ S b → (F.map f).source t ∈ S a) : IsConvex F S :=
  fun _ _ _ _ g p _ hp => p.2 ▸ h g p.1.1 hp

/-- Property. So the restriction exists for every such family. -/
theorem exists_restrict_of_source_mem
    (h : ∀ ⦃a b : B⦄ (f : a ⟶ b) (t : (F.map f).carrier),
      (F.map f).target t ∈ S b → (F.map f).source t ∈ S a) :
    ∃ hS : IsConvex F S, ∀ b, ((restrict hS).obj b).carrier = S b :=
  ⟨isConvex_of_source_mem h, fun _ => rfl⟩

end Diagram

section Khovanov

open KhovanovB Diagram

variable {D : PD}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}

/-- The bijections `e` identify the elements of the sets of `F` with the Khovanov generators, and
the correspondences of the edges with the Khovanov differential. -/
def IsKhovanov (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (D.Circle s → Bool)) : Prop :=
  ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card (Between (F.map f) x y) =
        if differentialCoeff D ⟨Function.update s c true, e _ x⟩ ⟨s, e s y⟩ = 0 then 0 else 1

/-- Example. A Khovanov functor has such bijections. -/
theorem exists_isKhovanov {o : D.Orientation} (h : IsBurnsideFunctor D o Set.univ F) :
    ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (D.Circle s → Bool), IsKhovanov e := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨fun s => (e s).trans (Equiv.subtypeUnivEquiv fun _ => trivial), he⟩

variable (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (D.Circle s → Bool))

/-- The subsets of Notation 9.7: the generators whose circle through the marked arc `p` has the
label `b`, which is `false` for `x₊` and `true` for `x₋`. -/
def marked (p : D.Edge) (b : Bool) (c : LocallyDiscrete (Cube D.numCrossings)) :
    Set (F.obj c).carrier :=
  {x | e c.as.vertex x (D.circleOf c.as.vertex p) = b}

variable {e}

/-- The elements of the correspondences of the edges that begin in `F₊` end in `F₊`. -/
theorem mem_marked_of_edge (he : IsKhovanov e) (p : D.Edge) (s : D.State) (c : D.Crossing)
    (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) (ht : (F.map f).source t ∈ marked e p false _) :
    (F.map f).target t ∈ marked e p false _ := by
  by_contra h
  have := (F.map f).finite
  exact (Nat.card_pos_iff.2 ⟨⟨⟨t, rfl, rfl⟩⟩, inferInstance⟩).ne' ((he s c hc f _ _).trans
    (if_pos (incidence_marked_eq_zero D.isPlanar p ⟨s, e s ((F.map f).target t)⟩
      ⟨_, e _ ((F.map f).source t)⟩ (Bool.eq_true_of_not_eq_false h) ht)))

/-- Property (Notation 9.7). No element of a correspondence leads from `F₊` to `F₋`. -/
theorem target_mem_marked (he : IsKhovanov e) (p : D.Edge)
    ⦃a b : LocallyDiscrete (Cube D.numCrossings)⦄ (f : a ⟶ b) (t : (F.map f).carrier)
    (ht : (F.map f).source t ∈ marked e p false a) : (F.map f).target t ∈ marked e p false b :=
  Cube.target_mem_of_edges (P := fun _ => Set.univ) (Q := fun v => marked e p false ⟨v⟩)
    (fun _ => Set.subset_univ _) (fun _ _ _ _ _ => trivial)
    (fun s c hc f t h _ => mem_marked_of_edge he p s c hc f t h) f.as t ht trivial

/-- Example (Notation 9.7). For a diagram with a marked point both families `F₊` and `F₋` are
convex, so that the Khovanov functor has the restrictions `F₊` and `F₋`. -/
theorem isConvex_marked (he : IsKhovanov e) (p : D.Edge) (b : Bool) :
    IsConvex F (marked e p b) := by
  intro u v w f g q hs ht
  cases b with
  | false => exact target_mem_marked he p f q.1.2 hs
  | true =>
    refine Bool.eq_true_of_not_eq_false fun h => ?_
    have h1 := target_mem_marked he p g q.1.1 (q.2 ▸ h)
    exact Bool.false_ne_true (h1.symm.trans ht)

/-- Example (Definition 9.17). For a diagram with two marked points the generators with given labels
on the two marked circles form a convex family. -/
theorem isConvex_marked_inter (he : IsKhovanov e) (p q : D.Edge) (b c : Bool) :
    IsConvex F fun v => marked e p b v ∩ marked e q c v :=
  fun _ _ _ f g t hs ht =>
    ⟨isConvex_marked he p b f g t hs.1 ht.1, isConvex_marked he q c f g t hs.2 ht.2⟩

/-- Example (Notation 9.19). For a diagram with two marked points the generators with the label `x₋`
on at least one of the two marked circles form a convex family. -/
theorem isConvex_marked_union (he : IsKhovanov e) (p q : D.Edge) :
    IsConvex F fun v => marked e p true v ∪ marked e q true v :=
  isConvex_of_source_mem fun _ _ f t ht => ht.imp
    (fun h => Bool.eq_true_of_not_eq_false fun h' =>
      Bool.false_ne_true ((target_mem_marked he p f t h').symm.trans h))
    fun h => Bool.eq_true_of_not_eq_false fun h' =>
      Bool.false_ne_true ((target_mem_marked he q f t h').symm.trans h)

/-- On a ladybug face the circle through the two crossings is labelled `x₊` in the generators from
which the Khovanov differential leads around the face. -/
theorem label_eq_false_of_isLadybug {s : D.State} {a b : D.Crossing} (hl : IsLadybug D s a b)
    {l : D.Circle s → Bool} {m : D.Circle (Function.update s a true) → Bool}
    {l' : D.Circle (Function.update (Function.update s a true) b true) → Bool}
    (h : incidence D ⟨s, l⟩ ⟨Function.update s a true, m⟩ ≠ 0)
    (h' : incidence D ⟨Function.update s a true, m⟩
      ⟨Function.update (Function.update s a true) b true, l'⟩ ≠ 0) :
    l (D.dartCircle s (a, 0)) = false := by
  obtain ⟨h1, h2⟩ := BurnsideBridge.ladybug_of_isLadybug D.isPlanar hl 0 0
  exact (CubeChains.ladybug_mid (D.isPlanar.mergeOrSplit_dart s a hl.2.1 0) h1.1 h2
    ((BurnsideBridge.incidence_ne_zero_iff_edge D.isPlanar s a hl.2.1 0 _ _).1 h)
    ((BurnsideBridge.incidence_ne_zero_iff_edge D.isPlanar _ b
      ((Function.update_of_ne hl.1.symm _ _).trans hl.2.2.1) 0 _ _).1 h')).1

/-- The generators of `F₋`, with the label of the marked circle changed from `x₋` to `x₊`. -/
def relabelEquiv (p : D.Edge) (s : D.State) :
    marked e p true ⟨⟨s⟩⟩ ≃ {l : D.Circle s → Bool // l (D.circleOf s p) = false} where
  toFun x := ⟨Function.update (e s x.1) (D.circleOf s p) false, Function.update_self ..⟩
  invFun l := ⟨(e s).symm (Function.update l.1 (D.circleOf s p) true), by
    change e s _ _ = true
    rw [Equiv.apply_symm_apply, Function.update_self]⟩
  left_inv x := Subtype.ext ((e s).symm_apply_eq.2 (by
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact x.2.symm))
  right_inv l := Subtype.ext (by
    change Function.update (e s ((e s).symm _)) _ _ = _
    rw [Equiv.apply_symm_apply, Function.update_idem, Function.update_eq_self_iff]
    exact l.2.symm)

/-- Property (Notation 9.7). The functors `F₊` and `F₋` are isomorphic by the maps that relabel the
marked circle from `x₊` to `x₋`. -/
theorem exists_laxIso_marked {o : D.Orientation} (h : IsBurnsideFunctor D o Set.univ F)
    (p : D.Edge) :
    ∃ (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (D.Circle s → Bool)) (he : IsKhovanov e)
      (Ψ : LaxIso (restrict (isConvex_marked he p false)) (restrict (isConvex_marked he p true))),
      ∀ (s : D.State) (x : marked e p false ⟨⟨s⟩⟩),
        e s (Ψ.obj ⟨s⟩ x).1 = Function.update (e s x.1) (D.circleOf s p) true := by
  obtain ⟨e', he', hf⟩ := h
  let e (s : D.State) := (e' s).trans (Equiv.subtypeUnivEquiv fun _ => trivial)
  have he : IsKhovanov e := he'
  obtain ⟨Ψ, hΨ⟩ := exists_laxIso_of_clauses
    (F := restrict (isConvex_marked he p false)) (F' := restrict (isConvex_marked he p true))
    (P := fun s l => l (D.circleOf s p) = false)
    (e := fun s => (e s).subtypeEquiv fun _ => Iff.rfl) (e' := fun s => relabelEquiv p s)
    (fun s c hc f x y => (card_between_restrict _ f x y).trans (he s c hc f x.1 y.1))
    (fun s a b hab f₁ f₂ g₁ g₂ q r hqr => hf s a b hab f₁ f₂ g₁ g₂
      ⟨(q.1.1.1, q.1.2.1), congrArg Subtype.val q.2⟩
      ⟨(r.1.1.1, r.1.2.1), congrArg Subtype.val r.2⟩ (congrArg Subtype.val hqr))
    (fun s c hc f x y => (card_between_restrict _ f x y).trans ((he s c hc f x.1 y.1).trans (by
      have hx : Function.update (e _ x.1) (D.circleOf _ p) true = e _ x.1 :=
        Function.update_eq_self_iff.2 x.2.symm
      have hy : Function.update (e s y.1) (D.circleOf s p) true = e s y.1 :=
        Function.update_eq_self_iff.2 y.2.symm
      have h1 := PlanarCube.incidence_update_marked D.isPlanar p
        ⟨s, Function.update (e s y.1) (D.circleOf s p) false⟩
        ⟨_, Function.update (e _ x.1) (D.circleOf _ p) false⟩ (Function.update_self ..)
        (Function.update_self ..)
      rw [Function.update_idem, Function.update_idem, hx, hy] at h1
      have h2 := (incidence_eq_planarCube D.isPlanar ⟨s, e s y.1⟩ ⟨_, e _ x.1⟩).trans
        (h1.trans (incidence_eq_planarCube D.isPlanar ⟨s, _⟩ ⟨_, _⟩).symm)
      exact congrArg (fun i : ℤ => if i = 0 then 0 else 1) h2)))
    (fun s a b hab f₁ f₂ g₁ g₂ q r hqr Z₁ Z₂ hZ => by
      have h1 := hf s a b hab f₁ f₂ g₁ g₂
        ⟨(q.1.1.1, q.1.2.1), congrArg Subtype.val q.2⟩
        ⟨(r.1.1.1, r.1.2.1), congrArg Subtype.val r.2⟩ (congrArg Subtype.val hqr) Z₁ Z₂ hZ
      obtain ⟨i, -, rfl, rfl⟩ := hZ
      have h2 := incidence_ne_zero_of_edges he' hab.2.1 rfl f₂ q.1.1.1
      rw [← show (F.map f₁).target q.1.2.1 = (F.map f₂).source q.1.1.1 from
        congrArg Subtype.val q.2] at h2
      have h3 := label_eq_false_of_isLadybug hab h2 (incidence_ne_zero_of_edges he'
        ((Function.update_of_ne hab.1.symm _ _).trans hab.2.2.1) rfl f₁ q.1.2.1)
      have h4 : D.dartCircle s (a, i) ≠ D.circleOf s p := fun h => by
        have h5 : e s ((F.map f₂).target q.1.1.1) (D.circleOf s p) = true := q.1.1.2.2
        rw [← h, hab.2.2.2.1 i 0, ← hab.2.2.2.1 0 0] at h5
        exact Bool.false_ne_true (h3.symm.trans h5)
      obtain ⟨h5, h6⟩ := BurnsideBridge.ladybug_of_isLadybug D.isPlanar hab 0 0
      have h7 := ((D.isPlanar.mergeOrSplit_dart s a hab.2.1 0).split h5.1).of_fine_eq
        (u := D.edgeOf (a, i)) (v := p)
      have h8 := ((D.isPlanar.mergeOrSplit_dart s b hab.2.2.1 0).split h6.1).of_fine_eq
        (u := D.edgeOf (a, i)) (v := p)
      exact (Function.update_of_ne (fun h => h4 (h7 h)) _ _).trans
        (h1.trans (Function.update_of_ne (fun h => h4 (h8 h)) _ _).symm))
  refine ⟨e, he, Ψ, fun s x => ?_⟩
  have h1 : Function.update (Function.update (e s (Ψ.obj ⟨s⟩ x).1) (D.circleOf s p) false)
      (D.circleOf s p) true = Function.update (e s x.1) (D.circleOf s p) true :=
    congrArg (fun l => Function.update l.1 (D.circleOf s p) true) (hΨ s x)
  rw [Function.update_idem, Function.update_eq_self_iff.2 (Ψ.obj ⟨s⟩ x).2.symm] at h1
  exact h1

/-- Property (Notation 9.7). The correspondences of the Khovanov functor are the disjoint unions of
those of `F₊`, those of `F₋` and some elements that lead from `F₋` to `F₊`. -/
theorem card_map_eq (he : IsKhovanov e) (p : D.Edge)
    ⦃a b : LocallyDiscrete (Cube D.numCrossings)⦄ (f : a ⟶ b) :
    Nat.card (F.map f).carrier =
      Nat.card ((restrict (isConvex_marked he p false)).map f).carrier +
      Nat.card ((restrict (isConvex_marked he p true)).map f).carrier +
      Nat.card {t : (F.map f).carrier // (F.map f).source t ∈ marked e p true a ∧
        (F.map f).target t ∈ marked e p false b} := by
  have := (F.map f).finite
  have := ((restrict (isConvex_marked he p false)).map f).finite
  have := ((restrict (isConvex_marked he p true)).map f).finite
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective
    (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val) ⟨?_, fun t => ?_⟩)).symm
  · rintro ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) ((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩) (rfl : s = t)
    all_goals first | rfl | exact absurd (hs.1.symm.trans ht.1) (by decide) |
      exact absurd (hs.2.symm.trans ht.2) (by decide)
  · rcases h : e _ ((F.map f).source t) (D.circleOf _ p) with - | -
    · exact ⟨.inl (.inl ⟨t, h, target_mem_marked he p f t h⟩), rfl⟩
    · rcases h' : e _ ((F.map f).target t) (D.circleOf _ p) with - | -
      · exact ⟨.inr ⟨t, h, h'⟩, rfl⟩
      · exact ⟨.inl (.inr ⟨t, h, h'⟩), rfl⟩

/-- The number of elements of the correspondence of an edge in `F₊` or `F₋` is the number of nonzero
entries of the matrix of the Khovanov differential between generators with the label `b` on the
marked circle. -/
theorem card_restrict_map (he : IsKhovanov e) (p : D.Edge) (b : Bool) (s : D.State)
    (c : D.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    Nat.card ((restrict (isConvex_marked he p b)).map f).carrier =
      (Finset.univ.filter fun q : (D.Circle (Function.update s c true) → Bool) ×
          (D.Circle s → Bool) => (q.1 (D.circleOf _ p) = b ∧ q.2 (D.circleOf _ p) = b) ∧
        differentialCoeff D ⟨Function.update s c true, q.1⟩ ⟨s, q.2⟩ ≠ 0).card := by
  have := (F.map f).finite
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hne : ∀ t : (F.map f).carrier, differentialCoeff D
      ⟨Function.update s c true, e _ ((F.map f).source t)⟩ ⟨s, e s ((F.map f).target t)⟩ ≠ 0 :=
    fun t h0 => (Nat.card_pos_iff.2 ⟨⟨⟨t, rfl, rfl⟩⟩, inferInstance⟩).ne'
      ((he s c hc f _ _).trans (if_pos h0))
  refine Nat.card_congr (Equiv.ofBijective (fun t => ⟨(e _ ((F.map f).source t.1),
    e s ((F.map f).target t.1)), t.2, hne t.1⟩) ⟨?_, ?_⟩)
  · intro t t' h
    have h1 := congrArg Subtype.val h
    have h2 := (he s c hc f _ _).trans (if_neg (hne t.1))
    have h3 := (Nat.card_eq_one_iff_unique.1 h2).1.elim ⟨t.1, rfl, rfl⟩
      ⟨t'.1, ((e _).injective (congrArg Prod.fst h1)).symm,
        ((e s).injective (congrArg Prod.snd h1)).symm⟩
    exact Subtype.ext (congrArg Subtype.val h3 :)
  · rintro ⟨⟨x, y⟩, hxy, h0⟩
    have h2 := he s c hc f ((e _).symm x) ((e s).symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_neg h0] at h2
    obtain ⟨t, h3, h4⟩ := (Nat.card_eq_one_iff_unique.1 h2).2
    have h5 := (e _).apply_symm_apply x
    have h6 := (e s).apply_symm_apply y
    rw [← h3] at h5
    rw [← h4] at h6
    refine ⟨⟨t, ?_, ?_⟩, Subtype.ext (Prod.ext h5 h6)⟩
    · exact (congrFun h5 _).trans hxy.1
    · exact (congrFun h6 _).trans hxy.2

/-- Value. For the diagram of the unknot with one positive crossing and any marked point, `F₊` and
`F₋` have one element in the correspondence of the edge of the cube. -/
theorem card_restrict_map_kink {F : StrictlyUnitaryLaxFunctor
      (LocallyDiscrete (Cube Example.kink.numCrossings)) FiniteSet.{0}}
    {e : ∀ s : Example.kink.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ (Example.kink.Circle s → Bool)}
    (he : IsKhovanov e) (p : Example.kink.Edge) (b : Bool) (s : Example.kink.State)
    (c : Example.kink.Crossing) (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube Example.kink.numCrossings)) ⟶
      ⟨⟨s⟩⟩) :
    Nat.card ((restrict (isConvex_marked he p b)).map f).carrier = 1 := by
  rw [card_restrict_map he p b s c hc f]
  clear f he e F
  revert s c
  revert p b
  decide +kernel

/-- Example (Proposition 9.1). The part of the Khovanov functor in a set `J` of quantum gradings is
a restriction of the Khovanov functor. -/
theorem exists_isBurnsideFunctor_restrict {o : D.Orientation}
    (h : IsBurnsideFunctor D o Set.univ F) (J : Set ℤ) :
    ∃ (S : ∀ c, Set (F.obj c).carrier) (hS : IsConvex F S),
      IsBurnsideFunctor D o J (restrict hS) := by
  obtain ⟨e, he, hf⟩ := h
  let S (c : LocallyDiscrete (Cube D.numCrossings)) : Set (F.obj c).carrier :=
    {x | (EnhancedState.mk c.as.vertex (e c.as.vertex x).1).qDegree +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J}
  have hS : IsConvex F S := fun _ _ _ f _ p hp _ =>
    Cube.target_mem_of_edges (P := fun _ => Set.univ) (Q := fun v => S ⟨v⟩)
      (fun _ => Set.subset_univ _) (fun _ _ _ _ _ => trivial) (fun s c hc f t ht _ => by
        have := (F.map f).finite
        have h0 := fun h0 => (Nat.card_pos_iff.2 ⟨⟨⟨t, rfl, rfl⟩⟩, inferInstance⟩).ne'
          ((he s c hc f _ _).trans (if_pos h0))
        have hq := (incidence_ne_zero D.isPlanar h0).2
        change _ + _ - _ ∈ J
        rw [← hq]
        exact ht) f.as p.1.2 hp trivial
  refine ⟨S, hS, fun s => ((e s).trans (Equiv.subtypeUnivEquiv fun _ => trivial)).subtypeEquiv
    fun x => Iff.rfl, fun s c hc f x y => ?_, fun s a b hab f₁ f₂ g₁ g₂ p q hpq => ?_⟩
  · exact (card_between_restrict hS f x y).trans (he s c hc f x.1 y.1)
  · exact hf s a b hab f₁ f₂ g₁ g₂ ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩
      ⟨(q.1.1.1, q.1.2.1), congrArg Subtype.val q.2⟩ (congrArg Subtype.val hpq)

end Khovanov

section Refinement

variable {C : Type u₁} [Category.{v} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}}
  {S : ∀ c : LocallyDiscrete C, Set (F.obj c).carrier} {k : ℕ}

/-- The family of the whole sets is convex. -/
theorem isConvex_univ : IsConvex F fun _ => Set.univ :=
  fun _ _ _ _ _ _ _ _ => trivial

/-- Degenerate case. The restriction of a diagram to the whole sets is isomorphic to the diagram. -/
theorem nonempty_laxIso_restrict_univ : Nonempty (LaxIso (restrict (isConvex_univ (F := F))) F) :=
  ⟨{ obj := fun _ => Equiv.Set.univ _
     map := fun _ => Equiv.subtypeUnivEquiv fun _ => ⟨trivial, trivial⟩
     source_map := fun _ _ => rfl
     target_map := fun _ _ => rfl
     map_comp := fun f g p => by
      rw [compHom_restrict]
      rfl }⟩

/-- The structure 2-morphisms of the restriction are those of the diagram. -/
theorem coe_compHom_restrict (hS : IsConvex F S) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (p : ((restrict hS).map f.toLoc ≫ (restrict hS).map g.toLoc).carrier) :
    ((compHom (restrict hS) f g (f ≫ g) rfl).toEquiv p).1 =
      (compHom F f g (f ≫ g) rfl).toEquiv ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩ := by
  rw [compHom_restrict]
  rfl

/-- Property (Definition 9.17). Restricting to two families one after the other is restricting to
their intersections. -/
theorem exists_laxIso_restrict_restrict {T : ∀ c : LocallyDiscrete C, Set (F.obj c).carrier}
    (hS : IsConvex F S) (hT : IsConvex F T) :
    ∃ (h : IsConvex (restrict hS) fun c => {x : S c | x.1 ∈ T c})
      (h' : IsConvex F fun c => S c ∩ T c), Nonempty (LaxIso (restrict h) (restrict h')) :=
  ⟨fun _ _ _ f g p hp hp' => hT f g ⟨(p.1.1.1, p.1.2.1), congrArg Subtype.val p.2⟩ hp hp',
    fun _ _ _ f g p hp hp' => ⟨hS f g p hp.1 hp'.1, hT f g p hp.2 hp'.2⟩,
    ⟨{ obj := fun _ =>
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
       map := fun _ =>
        { toFun := fun t => ⟨t.1.1, ⟨t.1.2.1, t.2.1⟩, t.1.2.2, t.2.2⟩
          invFun := fun t => ⟨⟨t.1, t.2.1.1, t.2.2.1⟩, t.2.1.2, t.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
       source_map := fun _ _ => rfl
       target_map := fun _ _ => rfl
       map_comp := fun f g p => Subtype.ext <|
        (congrArg Subtype.val (coe_compHom_restrict _ f g p)).trans
          ((coe_compHom_restrict hS f g _).trans (coe_compHom_restrict _ f g _).symm) }⟩⟩

/-- The inclusion of the wedge of the spheres of the elements of `T` in the wedge of all spheres. -/
def inclWedge {X : Type u} (T : Set X) : Wedge T k → Wedge X k :=
  liftWedge Wedge.base (fun x q => Wedge.mk x.1 q) fun x _ h => Wedge.mk_eq_base x.1 h

open scoped Classical in
/-- The map that collapses the spheres of the elements outside `T`. -/
noncomputable def collWedge {X : Type u} (T : Set X) : Wedge X k → Wedge T k :=
  liftWedge Wedge.base (fun x q => if h : x ∈ T then Wedge.mk ⟨x, h⟩ q else Wedge.base)
    fun x q h => by
      split_ifs with hx
      exacts [Wedge.mk_eq_base _ h, rfl]

/-- The spheres of the elements of `T` are kept. -/
theorem collWedge_mk {X : Type u} {T : Set X} {x : X} (h : x ∈ T) (q : Fin k → unitInterval) :
    collWedge T (Wedge.mk x q) = Wedge.mk ⟨x, h⟩ q :=
  dif_pos h

/-- The spheres of the other elements are collapsed. -/
theorem collWedge_mk_of_notMem {X : Type u} {T : Set X} {x : X} (h : x ∉ T)
    (q : Fin k → unitInterval) : collWedge T (Wedge.mk x q) = Wedge.base :=
  dif_neg h

/-- Property (Definition 9.8). The maps of the restricted refinement are those of the refinement
between the remaining spheres: include these spheres in the wedge of all spheres, apply the map of
the refinement, and collapse the spheres of the elements outside `S`. -/
theorem map_restrict (hS : IsConvex F S) (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (z : Wedge (S ⟨x⟩) k) :
    (SpatialRefinement.restrict hS R).diagram.map p (t, z) =
      collWedge (S ⟨y⟩) (R.diagram.map p (t, inclWedge (S ⟨x⟩) z)) := by
  rw [R.map_eq]
  refine ((SpatialRefinement.restrict hS R).map_eq p t z).trans ?_
  let e := R.boxes p t
  induction z using Wedge.ind with
  | hbase => exact congrArg (collWedge _) (induced_base _ _ e).symm
  | hmk a q =>
    obtain ⟨a, ha⟩ := a
    change _ = collWedge (S ⟨y⟩) (induced _ _ e (Wedge.mk a q))
    by_cases h : ∃ α, (F.map (composePath p).toLoc).source α = a ∧
        ∀ j, e.lower α j < q j ∧ (q j : ℝ) < e.upper α j
    · obtain ⟨α, rfl, hq⟩ := h
      rw [induced_mk_of_mem _ _ e α q hq]
      by_cases hα : (F.map (composePath p).toLoc).target α ∈ S ⟨y⟩
      · exact (induced_mk_of_mem _ _ ((SpatialRefinement.restrict hS R).boxes p t) ⟨α, ha, hα⟩ q
          hq).trans (collWedge_mk hα _).symm
      · refine (induced_mk_of_forall_not _ _ _ _ _ fun β hβ hq' => hα ?_).trans
          (collWedge_mk_of_notMem hα _).symm
        obtain rfl : β.1 = α := by
          by_contra hne
          exact Set.disjoint_left.1 (e.disjoint _ _ hne (congrArg Subtype.val hβ))
            (show (fun j => (q j : ℝ)) ∈ Set.Icc _ _ from
              ⟨fun j => (hq' j).1.le, fun j => (hq' j).2.le⟩)
            ⟨fun j => (hq j).1.le, fun j => (hq j).2.le⟩
        exact β.2.2
    · rw [induced_mk_of_forall_not _ _ e a q fun α hα hq => h ⟨α, hα, hq⟩]
      exact induced_mk_of_forall_not _ _ _ _ _ fun α hα hq => h ⟨α.1, congrArg Subtype.val hα, hq⟩

/-- Value (Definition 9.8). If the map of the refinement sends the point `q` of the sphere of `a` to
the point `q'` of the sphere of `b`, and `a` and `b` lie in `S`, then so does the map of the
restricted refinement. -/
theorem map_restrict_of_map_eq_mk (hS : IsConvex F S) (R : SpatialRefinement F k) {x y : C}
    (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (a : S ⟨x⟩) (b : S ⟨y⟩)
    {q q' : Fin k → unitInterval}
    (h : R.diagram.map p (t, Wedge.mk a.1 q) = Wedge.mk b.1 q') :
    (SpatialRefinement.restrict hS R).diagram.map p (t, Wedge.mk a q) = Wedge.mk b q' :=
  (map_restrict hS R p t _).trans ((congrArg (collWedge _) h).trans (collWedge_mk b.2 q'))

/-- Non-example. For the constant diagram of a one-point set on the ordered set `0 < 1 < 2` the
family with the empty set at `1` and the whole set at `0` and `2` is not convex: the pair of the
elements for `0 < 1` and `1 < 2` leaves it. -/
theorem not_isConvex :
    ¬ IsConvex (pointFunctor.{u} (Fin 3)) fun c => {_x | c.as ≠ 1} := by
  intro h
  have key : ∀ {a b : LocallyDiscrete (Fin 3)} (f : a ⟶ b),
      Nonempty ((pointFunctor.{u} (Fin 3)).map f).carrier := fun f => by
    rw [pointFunctor_map]
    exact ⟨PUnit.unit⟩
  let f : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  let g : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  obtain ⟨s⟩ := key f.toLoc
  obtain ⟨t⟩ := key g.toLoc
  exact h f.toLoc g.toLoc ⟨(t, s), Subsingleton.elim (α := PUnit) _ _⟩
    (show (0 : Fin 3) ≠ 1 by decide) (show (2 : Fin 3) ≠ 1 by decide) rfl

end Refinement

section Edge

open BurnsideEdge

/-- Degenerate case. For a diagram on the cube `2^1`, which has no pair of composable morphisms
without an identity, every family of subsets is convex. -/
theorem isConvex_cube_one (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{u})
    (S : ∀ c, Set (F.obj c).carrier) : IsConvex F S := by
  rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ f g p hs ht
  have h : ∀ a b c : Bool, b ≤ a → c ≤ b → a = b ∨ b = c := by decide
  rcases h _ _ _ (f.as.down.down 0) (g.as.down.down 0) with h | h
  · obtain rfl : x = y := funext fun i => by rwa [Subsingleton.elim i 0]
    exact Cube.source_eq_target_of_endo F _ f.as p.1.2 ▸ hs
  · obtain rfl : y = z := funext fun i => by rwa [Subsingleton.elim i 0]
    exact p.2 ▸ Cube.source_eq_target_of_endo F _ g.as p.1.1 ▸ ht

/-- The family of subsets with the element `y` at the vertex `1` and the element `z` at the vertex
`0`, for the functor of Example 4.32 of the source. -/
def yz (c : LocallyDiscrete (Cube 1)) : Set ((cubeArrowFunctor fourArrows).obj c).carrier :=
  Bool.rec (motive := fun b => Set (bif b then twoSet else twoSet).carrier) {false} {true}
    (c.as.vertex 0)

/-- Example. The functor of Example 4.32 of the source, with the elements `a : x ⟶ z`,
`b, c : y ⟶ z` and `d : y ⟶ w`, restricted to `y` and `z`, has the two elements `b` and `c` in its
correspondence. -/
theorem card_restrict_fourArrows :
    Nat.card ((restrict (isConvex_cube_one _ yz)).map edge.toLoc).carrier = 2 := by
  have key : ∀ A : twoSet ⟶ twoSet, A = fourArrows →
      Nat.card {t : A.carrier // A.source t = true ∧ A.target t = false} = 2 := by
    rintro _ rfl
    change Nat.card {t : Fin 4 // (![false, true, true, true] : Fin 4 → Bool) t = true ∧
      (![false, false, false, true] : Fin 4 → Bool) t = false} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  exact key _ (cubeArrowFunctor_map fourArrows edge.toLoc)

/-- Example. In the refinement of that functor in which the element `i` of the correspondence has
the interval `[2i/7, (2i+1)/7]`, the restriction to `y` and `z` keeps the intervals of `b` and `c`,
which are stretched over the sphere of `z`, and forgets that of `d`, which goes to the base
point. -/
theorem exists_restrict_map_edge :
    ∃ R : SpatialRefinement (cubeArrowFunctor fourArrows) 1,
      ∀ (i : Fin 4) (q r : unitInterval), (7 : ℝ) * q = 2 * i + r →
        ((i = 1 ∨ i = 2) → (SpatialRefinement.restrict (isConvex_cube_one _ yz) R).diagram.map
          edge.toPath (fun _ => 0, Wedge.mk ⟨true, rfl⟩ fun _ => q) =
            Wedge.mk ⟨false, rfl⟩ fun _ => r) ∧
        (i = 3 → (SpatialRefinement.restrict (isConvex_cube_one _ yz) R).diagram.map
          edge.toPath (fun _ => 0, Wedge.mk ⟨true, rfl⟩ fun _ => q) = Wedge.base) := by
  obtain ⟨R, hR⟩ := exists_boxes_eq fourArrows intervals
  refine ⟨R, fun i q r h => ?_⟩
  have h1 := (map_eq_induced fourArrows intervals R (fun _ => 0) (hR _) _).trans
    (induced_intervals i h)
  refine ⟨?_, ?_⟩
  · have h2 : false ∈ yz ⟨⟨fun _ => false⟩⟩ := rfl
    rintro (rfl | rfl) <;>
    exact (map_restrict _ R _ _ _).trans ((congrArg (collWedge _) h1).trans (collWedge_mk h2 _))
  · have h2 : true ∉ yz ⟨⟨fun _ => false⟩⟩ := fun h => Bool.noConfusion (show true = false from h)
    rintro rfl
    exact (map_restrict _ R _ _ _).trans ((congrArg (collWedge _) h1).trans
      (collWedge_mk_of_notMem h2 _))

end Edge

end RestrictionSanity

end Burnside

end Published5
