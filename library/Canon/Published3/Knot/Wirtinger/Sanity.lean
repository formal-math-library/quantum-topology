/-
Tests for the Wirtinger presentation of the link group.
-/
import Canon.Published3.Knot.Wirtinger
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Component
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

namespace Published3.Wirtinger

open Diagram Diagram.Example Multiplicative

variable {D : PD}

/-! ### Arcs -/

/-- What is constant along edges and across overcrossings is constant on arcs. -/
theorem eq_of_arcSetoid {α : Type*} {f : D.Dart → α} (he : ∀ d, f (D.edge d) = f d)
    (ho : ∀ d, D.isOver d = true → f (D.opp d) = f d) {a b : D.Dart} (h : (arcSetoid D).r a b) :
    f a = f b := by
  have h' : Relation.EqvGen (fun d e => e = D.edge d ∨ D.isOver d = true ∧ e = D.opp d) a b := h
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hx, rfl⟩
    · exact (he x).symm
    · exact (ho x hx).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- A function on the arcs, given by its values at the darts and at the components without
crossings. -/
def liftArc {α : Type*} (f : D.Dart → α) (he : ∀ d, f (D.edge d) = f d)
    (ho : ∀ d, D.isOver d = true → f (D.opp d) = f d) (l : Fin D.loops → α) : Arc D → α :=
  Sum.elim (Quotient.lift f fun _ _ h => eq_of_arcSetoid he ho h) l

/-- An edge of the diagram lies on one arc. -/
theorem arcOf_edge (d : D.Dart) : arcOf (D.edge d) = arcOf d :=
  congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))))

/-- An arc passes over at a crossing. -/
theorem arcOf_opp {d : D.Dart} (h : D.isOver d = true) : arcOf (D.opp d) = arcOf d :=
  congrArg Sum.inl (Quotient.sound
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩))))

/-- Every arc runs through a dart or is a component without crossings. -/
theorem arc_cases {p : Arc D → Prop} (h : ∀ d, p (arcOf d)) (h' : ∀ k, p (loopArc k)) (a : Arc D) :
    p a := by
  rcases a with q | k
  · exact Quotient.inductionOn q h
  · exact h' k

/-- The component that an arc lies on. -/
def component : Arc D → D.Component :=
  liftArc D.componentOf D.componentOf_edge (fun d _ => D.componentOf_opp d) D.loopComponent

/-- Every component has an arc. -/
theorem component_surjective : Function.Surjective (component : Arc D → D.Component) := by
  rintro (q | k)
  · exact Quotient.inductionOn q fun d => ⟨arcOf d, rfl⟩
  · exact ⟨loopArc k, rfl⟩

/-- The crossingless diagram of the unlink has one arc for each component. -/
theorem card_arc_unlink (n : ℕ) : Nat.card (Arc (unlink n)) = n := by
  have : IsEmpty (Quotient (arcSetoid (unlink n))) :=
    ⟨fun q => Quotient.inductionOn q fun d => d.1.elim0⟩
  rw [Arc, Nat.card_congr (Equiv.emptySum _ _)]
  exact Nat.card_eq_fintype_card.trans (Fintype.card_fin n)

/-! ### The relations -/

/-- The relator of a positive crossing is `g_j g_i g_k⁻¹ g_i⁻¹`. -/
theorem relator_of_positive (o : D.Orientation) {d : D.Dart} (hs : D.sign o d.1 = 1) :
    relator o d = FreeGroup.of (arcOf d) * FreeGroup.of (arcOf (D.rot d)) *
      (FreeGroup.of (arcOf (D.opp d)))⁻¹ * (FreeGroup.of (arcOf (D.rot d)))⁻¹ := by
  rw [relator, hs, zpow_one, zpow_neg_one]

/-- The relator of a negative crossing is `g_j g_i⁻¹ g_k⁻¹ g_i`. -/
theorem relator_of_negative (o : D.Orientation) {d : D.Dart} (hs : D.sign o d.1 = -1) :
    relator o d = FreeGroup.of (arcOf d) * (FreeGroup.of (arcOf (D.rot d)))⁻¹ *
      (FreeGroup.of (arcOf (D.opp d)))⁻¹ * FreeGroup.of (arcOf (D.rot d)) := by
  rw [relator, hs, neg_neg, zpow_neg_one, zpow_one]

/-- A map from the arcs to a group takes all relators to `1` exactly if it is a Wirtinger
labelling. -/
theorem isLabelling_iff {G : Type*} [Group G] {o : D.Orientation} {x : Arc D → G} :
    IsLabelling o x ↔ ∀ r ∈ relators D o, FreeGroup.lift x r = 1 := by
  have key : ∀ d : D.Dart, FreeGroup.lift x (relator o d) = 1 ↔
      x (arcOf d) * x (arcOf (D.rot d)) ^ D.sign o d.1 =
        x (arcOf (D.rot d)) ^ D.sign o d.1 * x (arcOf (D.opp d)) := fun d => by
    simp only [relator, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, zpow_neg]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro h r ⟨d, hd, ho, rfl⟩
    exact (key d).2 (h d hd ho)
  · exact fun h d hd ho => (key d).1 (h _ ⟨d, hd, ho, rfl⟩)

/-- The homomorphism given by a Wirtinger labelling. -/
def homOf {G : Type*} [Group G] {o : D.Orientation} {x : Arc D → G} (h : IsLabelling o x) :
    LinkGroup D o →* G :=
  PresentedGroup.toGroup (isLabelling_iff.1 h)

/-- The homomorphism of a labelling takes every meridian to its label. -/
theorem homOf_meridian {G : Type*} [Group G] {o : D.Orientation} {x : Arc D → G}
    (h : IsLabelling o x) (a : Arc D) : homOf h (meridian o a) = x a :=
  PresentedGroup.toGroup.of _

/-- Every Wirtinger labelling comes from a homomorphism that takes each meridian to its label. -/
theorem exists_hom_of_isLabelling {G : Type} [Group G] (o : D.Orientation) (x : Arc D → G)
    (h : IsLabelling o x) : ∃ f : LinkGroup D o →* G, ∀ a, f (meridian o a) = x a :=
  ⟨homOf h, homOf_meridian h⟩

/-- The meridians satisfy the relations of all crossings. -/
theorem isLabelling_meridian (o : D.Orientation) : IsLabelling o (meridian o) := by
  refine isLabelling_iff.2 fun r hr => ?_
  have h : FreeGroup.lift (meridian o) = PresentedGroup.mk (relators D o) :=
    FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of
  rw [h]
  exact PresentedGroup.one_of_mem hr

/-- At every crossing one strand arrives that passes under, so each crossing gives one relator. -/
theorem existsUnique_arrives_under (o : D.Orientation) (c : D.Crossing) :
    ∃! d : D.Dart, d.1 = c ∧ D.isOver d = false ∧ o.out d = false := by
  have key : ∀ (b : Bool) (f : ZMod 4 → Bool), (∀ i, f (i + 2) = !f i) →
      ∃ i : ZMod 4, ((decide (i = 1 ∨ i = 3) == b) = false ∧ f i = false) ∧
        ∀ j, (decide (j = 1 ∨ j = 3) == b) = false ∧ f j = false → j = i := by decide
  obtain ⟨i, hi, hu⟩ := key (D.oddOver c) (fun i => o.out (c, i)) fun i => o.out_opp (c, i)
  refine ⟨(c, i), ⟨rfl, (D.isOver_eq c i).trans hi.1, hi.2⟩, ?_⟩
  rintro ⟨c', j⟩ ⟨rfl, h1, h2⟩
  exact Prod.ext rfl (hu j ⟨(D.isOver_eq _ j).symm.trans h1, h2⟩)

/-- At a positive crossing `x_k = x_i⁻¹ x_j x_i` for the meridians of the arc `j` that arrives at
the undercrossing, the arc `k` that leaves it and the arc `i` that passes over. -/
theorem meridian_of_positive (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = false)
    (ho : o.out d = false) (hs : D.sign o d.1 = 1) :
    meridian o (arcOf (D.opp d)) =
      (meridian o (arcOf (D.rot d)))⁻¹ * meridian o (arcOf d) * meridian o (arcOf (D.rot d)) := by
  have h := isLabelling_meridian o d hd ho
  rw [hs, zpow_one] at h
  rw [mul_assoc, h, inv_mul_cancel_left]

/-- At a negative crossing `x_k = x_i x_j x_i⁻¹`. -/
theorem meridian_of_negative (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = false)
    (ho : o.out d = false) (hs : D.sign o d.1 = -1) :
    meridian o (arcOf (D.opp d)) =
      meridian o (arcOf (D.rot d)) * meridian o (arcOf d) * (meridian o (arcOf (D.rot d)))⁻¹ := by
  have h := isLabelling_meridian o d hd ho
  rw [hs, zpow_neg_one] at h
  rw [mul_assoc, h, mul_inv_cancel_left]

/-- The meridians generate the link group. -/
theorem closure_range_meridian (o : D.Orientation) :
    Subgroup.closure (Set.range (meridian o)) = ⊤ :=
  PresentedGroup.closure_range_of _

/-- Homomorphisms from the link group agree when they agree on the meridians. -/
theorem hom_ext {G : Type*} [Group G] {o : D.Orientation} {f g : LinkGroup D o →* G}
    (h : ∀ a, f (meridian o a) = g (meridian o a)) : f = g :=
  PresentedGroup.ext h

/-- The two ends of a strand at a crossing are both over or both under. -/
theorem isOver_opp (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  rw [← D.rot_rot d]
  exact (D.isOver_rot _ _).trans ((congrArg (!·) (D.isOver_rot _ _)).trans (Bool.not_not _))

/-- The meridians at two consecutive undercrossing arcs are conjugate. -/
theorem isConj_meridian_opp (o : D.Orientation) (d : D.Dart) :
    IsConj (meridian o (arcOf d)) (meridian o (arcOf (D.opp d))) := by
  have key : ∀ e : D.Dart, D.isOver e = false → o.out e = false →
      IsConj (meridian o (arcOf e)) (meridian o (arcOf (D.opp e))) := fun e he ho =>
    isConj_iff.2 ⟨(meridian o (arcOf (D.rot e)) ^ D.sign o e.1)⁻¹, by
      rw [inv_inv, mul_assoc, isLabelling_meridian o e he ho, inv_mul_cancel_left]⟩
  cases h : D.isOver d
  · cases h' : o.out d
    · exact key d h h'
    · have e : D.opp (D.opp d) = d := D.opp_opp d
      have h1 : D.isOver (D.opp d) = false := by rw [isOver_opp, h]
      have h2 : o.out (D.opp d) = false := by rw [o.out_opp, h']; rfl
      have := key _ h1 h2
      rw [e] at this
      exact this.symm
  · rw [arcOf_opp h]

/-- The meridians of the arcs of one component are conjugate to each other. -/
theorem isConj_meridian (o : D.Orientation) {d e : D.Dart} (h : D.componentOf d = D.componentOf e) :
    IsConj (meridian o (arcOf d)) (meridian o (arcOf e)) := by
  have key := D.eq_of_componentOf_eq (fun x => ConjClasses.mk (meridian o (arcOf x)))
    (fun x => by rw [arcOf_edge]) (fun x => ConjClasses.mk_eq_mk_iff_isConj.2
      (isConj_meridian_opp o x).symm) h
  exact ConjClasses.mk_eq_mk_iff_isConj.1 key

/-- The abelianisation of the link group is free abelian on the components of the link, every
meridian going to the component around which it runs. -/
theorem exists_abelianization_equiv (o : D.Orientation) :
    ∃ e : Abelianization (LinkGroup D o) ≃* Multiplicative (D.Component →₀ ℤ),
      ∀ a, e (Abelianization.of (meridian o a)) = ofAdd (Finsupp.single (component a) 1) := by
  have hx : IsLabelling o fun a : Arc D => ofAdd (Finsupp.single (component a) (1 : ℤ)) :=
    fun d _ _ => by
      show _ * _ = _ * ofAdd (Finsupp.single (D.componentOf (D.opp d)) (1 : ℤ))
      rw [D.componentOf_opp, mul_comm]
      rfl
  let m : D.Component → Additive (Abelianization (LinkGroup D o)) := fun c =>
    Sum.elim (Quotient.lift (fun d => Additive.ofMul (Abelianization.of (meridian o (arcOf d))))
      fun d e h => congrArg Additive.ofMul (isConj_iff_eq.1
        (Abelianization.of.map_isConj (isConj_meridian o (congrArg Sum.inl (Quotient.sound h))))))
      (fun k => Additive.ofMul (Abelianization.of (meridian o (loopArc k)))) c
  have hm : ∀ a, m (component a) = Additive.ofMul (Abelianization.of (meridian o a)) :=
    arc_cases (fun _ => rfl) fun _ => rfl
  let f := Abelianization.lift (homOf hx)
  have hf : ∀ a, f (Abelianization.of (meridian o a)) = ofAdd (Finsupp.single (component a) 1) :=
    fun a => (Abelianization.lift_apply_of _ _).trans (homOf_meridian hx a)
  let g : Multiplicative (D.Component →₀ ℤ) →* Abelianization (LinkGroup D o) :=
    AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun c => zmultiplesHom _ (m c))
  have hg : ∀ a, g (ofAdd (Finsupp.single (component a) 1)) = Abelianization.of (meridian o a) :=
    fun a => by
      show Additive.toMul (Finsupp.liftAddHom (fun c => zmultiplesHom _ (m c))
        (Finsupp.single (component a) 1)) = _
      rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul, hm]
      rfl
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, hf⟩
  · refine Abelianization.hom_ext _ _ (hom_ext fun a => ?_)
    show g (f (Abelianization.of (meridian o a))) = Abelianization.of (meridian o a)
    rw [hf, hg]
  · refine AddMonoidHom.toMultiplicative.symm.injective (Finsupp.addHom_ext' fun c => ?_)
    obtain ⟨a, rfl⟩ := component_surjective c
    refine AddMonoidHom.ext_int (congrArg toAdd ?_)
    show f (g (ofAdd (Finsupp.single (component a) 1))) = ofAdd (Finsupp.single (component a) 1)
    rw [hg, hf]

/-- The abelianisation of the group of a knot is infinite cyclic, generated by the class of every
meridian. -/
theorem exists_abelianization_equiv_int (o : D.Orientation) (h : D.numComponentsB = 1) :
    ∃ e : Abelianization (LinkGroup D o) ≃* Multiplicative ℤ,
      ∀ a, e (Abelianization.of (meridian o a)) = ofAdd 1 := by
  obtain ⟨e, he⟩ := exists_abelianization_equiv o
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 (D.card_component.trans h)
  have : Subsingleton D.Component := ⟨fun x y => (hc x).trans (hc y).symm⟩
  let f : Multiplicative (D.Component →₀ ℤ) ≃* Multiplicative ℤ :=
    AddEquiv.toMultiplicative (Finsupp.uniqueAddEquiv c)
  refine ⟨e.trans f, fun a => (congrArg f (he a)).trans (congrArg ofAdd ?_)⟩
  show Finsupp.single (component a) (1 : ℤ) c = 1
  rw [hc (component a), Finsupp.single_eq_same]

/-! ### Standard diagrams -/

/-- A diagram without crossings has the free group on the meridians of its circles. -/
theorem exists_freeGroup_equiv [IsEmpty D.Dart] (o : D.Orientation) :
    ∃ e : LinkGroup D o ≃* FreeGroup (Fin D.loops),
      ∀ k, e (meridian o (loopArc k)) = FreeGroup.of k := by
  have hx : IsLabelling o (liftArc (D := D) isEmptyElim isEmptyElim isEmptyElim FreeGroup.of) :=
    isEmptyElim
  let g : FreeGroup (Fin D.loops) →* LinkGroup D o := FreeGroup.lift fun k => meridian o (loopArc k)
  refine ⟨MonoidHom.toMulEquiv (homOf hx) g ?_ ?_, fun k => homOf_meridian hx (loopArc k)⟩
  · refine hom_ext (arc_cases isEmptyElim fun k => ?_)
    exact (congrArg g (homOf_meridian hx (loopArc k))).trans FreeGroup.lift_apply_of
  · exact FreeGroup.ext_hom _ _ fun k =>
      (congrArg (homOf hx) FreeGroup.lift_apply_of).trans (homOf_meridian hx (loopArc k))

/-- The group of the standard diagram of the unlink with `n` components is free of rank `n`. -/
theorem exists_unlink_equiv (n : ℕ) (o : (unlink n).Orientation) :
    Nonempty (LinkGroup (unlink n) o ≃* FreeGroup (Fin n)) :=
  haveI : IsEmpty (unlink n).Dart := ⟨fun d => d.1.elim0⟩
  ⟨(exists_freeGroup_equiv o).choose⟩

/-- The values at the darts of the trefoil diagram of a function on its three arcs. -/
def trefoilValue {G : Type*} (x y z : G) : Fin 3 × ZMod 4 → G
  | (0, 0) | (0, 2) | (1, 3) | (2, 1) => x
  | (2, 0) | (2, 2) | (0, 3) | (1, 1) => y
  | (1, 0) | (1, 2) | (2, 3) | (0, 1) => z

/-- The function on the three arcs of the right-handed trefoil diagram with given values. -/
def trefoilLabel {G : Type*} (x y z : G) : Arc trefoilRight → G :=
  liftArc (D := trefoilRight) (trefoilValue x y z) (fun d => by fin_cases d <;> rfl)
    (fun d => by fin_cases d <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide))
    fun k => k.elim0

/-- The right-handed trefoil diagram has three arcs, each passing over once. -/
theorem arcOf_trefoil (d : trefoilRight.Dart) :
    arcOf d = trefoilValue (arcOf ((0 : Fin 3), 0)) (arcOf ((2 : Fin 3), 0))
      (arcOf ((1 : Fin 3), 0)) d := by
  have e (d : trefoilRight.Dart) := arcOf_edge d
  have o (c : Fin 3) : arcOf (D := trefoilRight) (c, 2) = arcOf (c, 0) :=
    arcOf_opp (D := trefoilRight) (d := (c, 0)) (by fin_cases c <;> rfl)
  fin_cases d
  exacts [rfl, (e ((1 : Fin 3), 2)).trans (o 1), o 0, e ((2 : Fin 3), 0), rfl,
    (e ((2 : Fin 3), 2)).trans (o 2), o 1, e ((0 : Fin 3), 0), rfl,
    (e ((0 : Fin 3), 2)).trans (o 0), o 2, e ((1 : Fin 3), 0)]

/-- All crossings of the right-handed trefoil are positive. -/
theorem sign_trefoilRight : ∀ c, trefoilRight.sign trefoilRightOrientation c = 1 := by decide

/-- A Wirtinger labelling of the right-handed trefoil is given by three elements of the group with
`z x = x y = y z`. -/
theorem isLabelling_trefoil {G : Type*} [Group G] (x y z : G) :
    IsLabelling trefoilRightOrientation (trefoilLabel x y z) ↔ z * x = x * y ∧ x * y = y * z := by
  have key : ∀ a b c : G, ∀ i : Fin 3,
      (a * b ^ trefoilRight.sign trefoilRightOrientation i =
        b ^ trefoilRight.sign trefoilRightOrientation i * c ↔ a * b = b * c) := fun a b c i => by
    rw [sign_trefoilRight i, zpow_one]
  constructor
  · exact fun h => ⟨(key z x y 0).1 (h ((0 : Fin 3), 1) rfl rfl),
      (key x y z 2).1 (h ((2 : Fin 3), 1) rfl rfl)⟩
  · rintro ⟨h1, h2⟩ d
    fin_cases d
    all_goals first
      | exact fun h => absurd h (by decide)
      | exact fun _ h => absurd h (by decide)
      | exact fun _ _ => (key z x y 0).2 h1
      | exact fun _ _ => (key y z x 1).2 (h2.symm.trans h1.symm)
      | exact fun _ _ => (key x y z 2).2 h2

/-- A function on the arcs of the right-handed trefoil diagram is given by its three values. -/
theorem eq_trefoilLabel {G : Type*} (m : Arc trefoilRight → G) :
    m = trefoilLabel (m (arcOf ((0 : Fin 3), 0))) (m (arcOf ((2 : Fin 3), 0)))
      (m (arcOf ((1 : Fin 3), 0))) := by
  refine funext (arc_cases (fun d => (congrArg m (arcOf_trefoil d)).trans ?_) fun k => k.elim0)
  fin_cases d <;> rfl

/-- The group of the trefoil, as an abstract group: two generators `x`, `y` with
`x y x = y x y`. -/
abbrev TrefoilGroup : Type :=
  PresentedGroup {FreeGroup.of false * FreeGroup.of true * FreeGroup.of false *
    (FreeGroup.of true * FreeGroup.of false * FreeGroup.of true)⁻¹}

/-- The group of the right-handed trefoil has the presentation `⟨x, y | x y x = y x y⟩`, where `x`
and `y` are meridians. -/
theorem exists_trefoil_equiv :
    ∃ e : LinkGroup trefoilRight trefoilRightOrientation ≃* TrefoilGroup,
      e (meridian _ (arcOf ((0 : Fin 3), 0))) = PresentedGroup.of false ∧
        e (meridian _ (arcOf ((2 : Fin 3), 0))) = PresentedGroup.of true := by
  let x : TrefoilGroup := PresentedGroup.of false
  let y : TrefoilGroup := PresentedGroup.of true
  have hxy : x * y * x = y * x * y :=
    mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Set.mem_singleton _))
  have hx : IsLabelling trefoilRightOrientation (trefoilLabel x y (x * y * x⁻¹)) :=
    (isLabelling_trefoil _ _ _).2 ⟨by group, by
      rw [← mul_assoc, ← mul_assoc, ← hxy, mul_inv_cancel_right]⟩
  let X := meridian trefoilRightOrientation (arcOf ((0 : Fin 3), 0))
  let Y := meridian trefoilRightOrientation (arcOf ((2 : Fin 3), 0))
  let Z := meridian trefoilRightOrientation (arcOf ((1 : Fin 3), 0))
  have hm : meridian trefoilRightOrientation = trefoilLabel X Y Z := eq_trefoilLabel _
  have hl := isLabelling_meridian trefoilRightOrientation
  rw [hm] at hl
  obtain ⟨h1, h2⟩ := (isLabelling_trefoil _ _ _).1 hl
  have hZ : Z = X * Y * X⁻¹ := eq_mul_inv_of_mul_eq h1
  let g : TrefoilGroup →* LinkGroup trefoilRight trefoilRightOrientation :=
    PresentedGroup.toGroup (f := fun b => cond b Y X) (by
      rintro _ rfl
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, cond_true, cond_false]
      rw [mul_inv_eq_one, h2, hZ]
      group)
  have gx : g x = X := PresentedGroup.toGroup.of _
  have gy : g y = Y := PresentedGroup.toGroup.of _
  have fX : (homOf hx) X = x := homOf_meridian hx (arcOf ((0 : Fin 3), 0))
  have fY : (homOf hx) Y = y := homOf_meridian hx (arcOf ((2 : Fin 3), 0))
  refine ⟨MonoidHom.toMulEquiv (homOf hx) g (hom_ext fun a => ?_) (PresentedGroup.ext fun b => ?_),
    fX, fY⟩
  · show g ((homOf hx) (meridian _ a)) = meridian _ a
    rw [homOf_meridian hx]
    refine (congrFun (eq_trefoilLabel fun a => g (trefoilLabel x y (x * y * x⁻¹) a)) a).trans ?_
    rw [hm]
    show trefoilLabel (g x) (g y) (g (x * y * x⁻¹)) a = _
    rw [map_mul, map_mul, map_inv, gx, gy, ← hZ]
  · cases b
    · exact (congrArg (homOf hx) gx).trans fX
    · exact (congrArg (homOf hx) gy).trans fY

/-- The right-handed trefoil is knotted: its group is not commutative, as it maps onto the
permutations of three points. -/
theorem exists_mul_ne_mul_trefoil :
    ∃ a b : LinkGroup trefoilRight trefoilRightOrientation, a * b ≠ b * a := by
  have h : IsLabelling trefoilRightOrientation (trefoilLabel (Equiv.swap (0 : Fin 3) 1)
      (Equiv.swap 1 2) (Equiv.swap 0 2)) := (isLabelling_trefoil _ _ _).2 ⟨by decide, by decide⟩
  refine ⟨meridian _ (arcOf ((0 : Fin 3), 0)), meridian _ (arcOf ((2 : Fin 3), 0)), fun hab => ?_⟩
  have := congrArg (homOf h) hab
  rw [map_mul, map_mul, homOf_meridian h, homOf_meridian h] at this
  exact absurd this (show ¬ Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1
    by decide)

/-- A diagram with a single arc has an infinite cyclic group, generated by the meridian. -/
theorem exists_int_equiv [Subsingleton (Arc D)] (o : D.Orientation) (a : Arc D) :
    ∃ e : LinkGroup D o ≃* Multiplicative ℤ, e (meridian o a) = ofAdd 1 := by
  have hx : IsLabelling o fun _ : Arc D => ofAdd (1 : ℤ) := fun d _ _ => mul_comm _ _
  have h1 : (homOf hx) (meridian o a) = ofAdd 1 := homOf_meridian hx a
  refine ⟨MonoidHom.toMulEquiv (homOf hx) (zpowersHom _ (meridian o a)) (hom_ext fun b => ?_)
    (MonoidHom.ext_mint ?_), h1⟩
  · rw [Subsingleton.elim b a]
    refine (congrArg (zpowersHom _ (meridian o a)) h1).trans ?_
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rfl
  · show (homOf hx) (zpowersHom _ (meridian o a) (ofAdd 1)) = ofAdd 1
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, h1]

/-- The diagram of the unknot with one positive crossing has a single arc. -/
theorem subsingleton_arc_kink : Subsingleton (Arc kink) := by
  have e (d : kink.Dart) := arcOf_edge d
  have o : arcOf (D := kink) ((0 : Fin 1), 3) = arcOf ((0 : Fin 1), 1) :=
    arcOf_opp (D := kink) (d := ((0 : Fin 1), 1)) rfl
  have h : ∀ a : Arc kink, a = arcOf ((0 : Fin 1), 1) := arc_cases (fun d => by
    fin_cases d
    exacts [e ((0 : Fin 1), 1), rfl, (e ((0 : Fin 1), 3)).trans o, o]) fun k => k.elim0
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- The group of the unknot, from its diagram with one positive crossing, is infinite cyclic. -/
theorem exists_kink_equiv :
    ∃ e : LinkGroup kink kinkOrientation ≃* Multiplicative ℤ,
      e (meridian _ (arcOf ((0 : Fin 1), 1))) = ofAdd 1 :=
  have := subsingleton_arc_kink
  exists_int_equiv _ _

/-- The values at the darts of the figure-eight diagram of a function on its four arcs. -/
def figureEightValue {G : Type*} (g : Fin 4 → G) : Fin 4 × ZMod 4 → G
  | (0, 1) | (0, 3) | (3, 0) | (1, 2) => g 1
  | (1, 1) | (1, 3) | (2, 0) | (0, 2) => g 3
  | (2, 1) | (2, 3) | (3, 2) | (0, 0) => g 2
  | (3, 1) | (3, 3) | (2, 2) | (1, 0) => g 0

/-- The function on the four arcs of the figure-eight diagram with given values. -/
def figureEightLabel {G : Type*} (g : Fin 4 → G) : Arc figureEight → G :=
  liftArc (D := figureEight) (figureEightValue g) (fun d => by fin_cases d <;> rfl)
    (fun d => by fin_cases d <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide))
    fun k => k.elim0

/-- Two crossings of the figure-eight diagram are positive and two are negative. -/
theorem sign_figureEight (c : Fin 4) :
    figureEight.sign figureEightOrientation c = if c.1 < 2 then 1 else -1 := by
  have h : ∀ c, figureEight.sign figureEightOrientation c = if c.1 < 2 then 1 else -1 := by decide
  exact h c

/-- The relations of the figure-eight knot with the meridians `g₁, g₂, g₃, g₄` of its four arcs are
`g₂ g₁⁻¹ g₃⁻¹ g₁ = 1`, `g₄ g₃⁻¹ g₁⁻¹ g₃ = 1`, `g₃ g₂ g₄⁻¹ g₂⁻¹ = 1` and `g₁ g₄ g₂⁻¹ g₄⁻¹ = 1`. -/
theorem isLabelling_figureEight {G : Type*} [Group G] (g : Fin 4 → G) :
    IsLabelling figureEightOrientation (figureEightLabel g) ↔
      g 1 * (g 0)⁻¹ * (g 2)⁻¹ * g 0 = 1 ∧ g 3 * (g 2)⁻¹ * (g 0)⁻¹ * g 2 = 1 ∧
        g 2 * g 1 * (g 3)⁻¹ * (g 1)⁻¹ = 1 ∧ g 0 * g 3 * (g 1)⁻¹ * (g 3)⁻¹ = 1 := by
  have pos : ∀ a b c : G, ∀ i : Fin 4, i.1 < 2 →
      (a * b ^ figureEight.sign figureEightOrientation i =
        b ^ figureEight.sign figureEightOrientation i * c ↔ a * b * c⁻¹ * b⁻¹ = 1) :=
    fun a b c i hi => by
      rw [sign_figureEight i, if_pos hi, zpow_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  have neg : ∀ a b c : G, ∀ i : Fin 4, ¬ i.1 < 2 →
      (a * b ^ figureEight.sign figureEightOrientation i =
        b ^ figureEight.sign figureEightOrientation i * c ↔ a * b⁻¹ * c⁻¹ * b = 1) :=
    fun a b c i hi => by
      rw [sign_figureEight i, if_neg hi, zpow_neg_one, ← mul_inv_eq_one (a := _ * _),
        mul_inv_rev, inv_inv, mul_assoc _ c⁻¹ b]
  constructor
  · intro h
    exact ⟨(neg (g 1) (g 0) (g 2) 3 (by decide)).1 (h ((3 : Fin 4), 0) rfl rfl),
      (neg (g 3) (g 2) (g 0) 2 (by decide)).1 (h ((2 : Fin 4), 0) rfl rfl),
      (pos (g 2) (g 1) (g 3) 0 (by decide)).1 (h ((0 : Fin 4), 0) rfl rfl),
      (pos (g 0) (g 3) (g 1) 1 (by decide)).1 (h ((1 : Fin 4), 0) rfl rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩ d
    fin_cases d
    all_goals first
      | exact fun h => absurd h (by decide)
      | exact fun _ h => absurd h (by decide)
      | exact fun _ _ => (neg (g 1) (g 0) (g 2) 3 (by decide)).2 h1
      | exact fun _ _ => (neg (g 3) (g 2) (g 0) 2 (by decide)).2 h2
      | exact fun _ _ => (pos (g 2) (g 1) (g 3) 0 (by decide)).2 h3
      | exact fun _ _ => (pos (g 0) (g 3) (g 1) 1 (by decide)).2 h4

/-- The values at the darts of the Hopf diagram of a function on its two arcs. -/
def hopfValue {G : Type*} (x y : G) : Fin 2 × ZMod 4 → G
  | (0, 1) | (0, 3) | (1, 0) | (1, 2) => x
  | (1, 1) | (1, 3) | (0, 0) | (0, 2) => y

/-- The function on the two arcs of the Hopf diagram with given values. -/
def hopfLabel {G : Type*} (x y : G) : Arc hopf → G :=
  liftArc (D := hopf) (hopfValue x y) (fun d => by fin_cases d <;> rfl)
    (fun d _ => by fin_cases d <;> rfl) fun k => k.elim0

/-- The Wirtinger labellings of the Hopf link are the pairs of commuting elements: its group is free
abelian of rank two. -/
theorem isLabelling_hopf {G : Type*} [Group G] (x y : G) :
    IsLabelling hopfOrientation (hopfLabel x y) ↔ x * y = y * x := by
  have hs : ∀ c, hopf.sign hopfOrientation c = 1 := by decide
  have key : ∀ a b c : G, ∀ i : Fin 2, (a * b ^ hopf.sign hopfOrientation i =
      b ^ hopf.sign hopfOrientation i * c ↔ a * b = b * c) := fun a b c i => by
    rw [hs i, zpow_one]
  constructor
  · exact fun h => (key x y x 1).1 (h ((1 : Fin 2), 2) rfl rfl)
  · intro h d
    fin_cases d
    all_goals first
      | exact fun h => absurd h (by decide)
      | exact fun _ h => absurd h (by decide)
      | exact fun _ _ => (key y x y 0).2 h.symm
      | exact fun _ _ => (key x y x 1).2 h

end Published3.Wirtinger
