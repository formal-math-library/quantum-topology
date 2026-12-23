import Canon.Topology.Category.GSpace.PointedGSpaces
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for the category of pointed `G`-spaces

The examples are the free orbit `G₊`, the sphere `ℝ ∪ {∞}` with trivial action and the sphere of
the sign representation of the group of units of `ℤ`.
-/

noncomputable section

namespace KTopStar.PointedGSpaces.Sanity

universe u

open CategoryTheory MonoidalCategory KTop Topology OnePoint

attribute [local instance] KTopStar.instMonoidal KTopStar.instBraided KTopStar.instSymmetric
  KTopStar.instMonoidalT KTopStar.instSymmetricT KTopStar.monoidalClosed PointedGSpaces.enriched

variable {G : Type u} [Group G]

/-- The k-ification of a Hausdorff space is weak Hausdorff. -/
theorem wh_kify (T : Type u) [TopologicalSpace T] [T2Space T] :
    WeakHausdorffSpace.{u} (kify T) := by
  refine ⟨fun K g => ?_⟩
  have hc : Continuous fun k => fromK (T := T) (g k) :=
    (WithGeneratedByTopology.continuous_equiv (X := KTest.{u}) (Y := T)).comp g.continuous
  have hr : Set.range g = fromK ⁻¹' Set.range fun k => fromK (T := T) (g k) :=
    Set.ext fun x => ⟨fun ⟨k, hk⟩ => ⟨k, congrArg (fromK (T := T)) hk⟩,
      fun ⟨k, hk⟩ => ⟨k, (WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)).injective hk⟩⟩
  rw [hr]
  exact (isCompact_range hc).isClosed.preimage WithGeneratedByTopology.continuous_equiv

/-- A Hausdorff space with an action by continuous maps and a fixed point, as a pointed
`G`-space. -/
def ofAction (T : Type u) [TopologicalSpace T] [T2Space T] (ρ : G →* Function.End T) (t₀ : T)
    (h₀ : ∀ g, ρ g t₀ = t₀) (hρ : ∀ g, Continuous (ρ g)) : SingleObj G ⥤ TObj.{u} where
  obj _ := ⟨ofPt (kify T) (toK t₀), wh_kify T⟩
  map g := ObjectProperty.homMk (bmk (A := ofPt (kify T) (toK t₀)) (B := ofPt (kify T) (toK t₀))
    (fun x => toK (ρ g (fromK x)))
    (continuous_toK_comp _ ((hρ g).comp WithGeneratedByTopology.continuous_equiv))
    (congrArg toK (h₀ g)))
  map_id _ := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext' fun x =>
    congrArg toK (congrFun (map_one ρ) (fromK x))))
  map_comp f g := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext' fun x =>
    congrArg toK (congrFun (map_mul ρ g f) (fromK x))))

section Objects

variable [Finite G]

/-- The underlying space of a pointed `G`-space. -/
abbrev spaceOf (X : (pointedGSpaces.Carrier G)) : Obj.{u} := space (G := G) X

/-- A group element acts continuously, fixing the basepoint, and the actions compose as a left
action. -/
theorem act_mul (X : (pointedGSpaces.Carrier G)) (g h : G) (x : (spaceOf X).right) :
    act X (g * h) x = act X g (act X h x) ∧ act X g (base (spaceOf X)) = base (spaceOf X) :=
  ⟨congrArg (fun k : (CategoryTheory.Functor.obj X (SingleObj.star G)) ⟶
        CategoryTheory.Functor.obj X (SingleObj.star G) =>
      ap k.hom.right x) (CategoryTheory.Functor.map_comp X (X := SingleObj.star G)
        (Y := SingleObj.star G)
        (Z := SingleObj.star G) h g),
    ap_base _⟩

/-- For the discrete topology on `G` the action map `G × X → X` is continuous. -/
theorem continuous_act (X : (pointedGSpaces.Carrier G)) [TopologicalSpace G] [DiscreteTopology G] :
    Continuous fun p : G × (spaceOf X).right => act X p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun g =>
    (CategoryTheory.Functor.map X (X := SingleObj.star G)
      (Y := SingleObj.star G) g).hom.right.hom.hom.continuous

/-- The group acts diagonally on a smash product. -/
theorem act_tensor (X Y : (pointedGSpaces.Carrier G)) (g : G) (a : (spaceOf X).right)
    (b : (spaceOf Y).right) :
    act (X ⊗ Y) g (smk a b) = smk (act X g a) (act Y g b) :=
  rfl

/-- The underlying space of a product is the smash product, in which two pairs give one point
exactly when they are equal or both have a coordinate at the basepoint. -/
theorem smk_eq_iff_tensor (X Y : (pointedGSpaces.Carrier G)) (a a' : (spaceOf X).right)
    (b b' : (spaceOf Y).right) :
    spaceOf (X ⊗ Y) = smash (spaceOf X) (spaceOf Y) ∧
      (smk a b = smk a' b' ↔ (a = a' ∧ b = b') ∨
        ((a = base (spaceOf X) ∨ b = base (spaceOf Y)) ∧
          (a' = base (spaceOf X) ∨ b' = base (spaceOf Y)))) :=
  ⟨rfl, smashMkEqIff (spaceOf X) (spaceOf Y) a a' b b'⟩

/-- The symmetry exchanges the factors, and the unit acts as `S⁰` does. -/
theorem braiding_apply (X Y : (pointedGSpaces.Carrier G)) (a : (spaceOf X).right)
    (b : (spaceOf Y).right) :
    ap (NatTrans.app (β_ X Y).hom (SingleObj.star G)).hom.right (smk a b) = smk b a ∧
      ap (NatTrans.app (λ_ X).hom (SingleObj.star G)).hom.right (smk s0one a) = a :=
  ⟨rfl, rfl⟩

/-- The unit is the two-point space with trivial action. -/
theorem unit_eq (g : G) (x : (spaceOf (𝟙_ (pointedGSpaces.Carrier G))).right) :
    spaceOf (𝟙_ (pointedGSpaces.Carrier G)) = S0 ∧ act (𝟙_ (pointedGSpaces.Carrier G)) g x = x :=
  ⟨rfl, rfl⟩

/-- The underlying space of the internal hom is the space of all based maps. -/
theorem spaceOf_ihom (X Y : (pointedGSpaces.Carrier G)) :
    spaceOf ((ihom X).obj Y) = FStar (spaceOf X) (spaceOf Y) :=
  rfl

/-- The group acts on the internal hom by conjugation. -/
theorem act_ihom (X Y : (pointedGSpaces.Carrier G)) (g : G)
    (v : FStarK (spaceOf X) (spaceOf Y)) (a : (spaceOf X).right) :
    fn (fromK (act ((ihom X).obj Y) g v)).1 a = act Y g (fn (fromK v).1 (act X g⁻¹ a)) :=
  rfl

/-- A map into a space of morphisms is continuous exactly when the map of two variables that
belongs to it is continuous on the k-product. -/
theorem continuous_iff_uncurry (A : KTop.{u}) (X Y : (pointedGSpaces.Carrier G))
    (F : A → (X ⟶[KTop.{u}] Y : KTop.{u})) :
    Continuous F ↔ Continuous fun w : Pr (spaceOf X).right A =>
      fn (ap (inclusion (G := G) X Y) (F (fromP w).2)) (fromP w).1 := by
  constructor
  · intro h
    exact (uncurryK (KTop.mk F h ≫ inclusion (G := G) X Y)).hom.hom.continuous
  · intro h
    let φ : A ⟶ Map (spaceOf X).right (spaceOf Y).right :=
      curryK (KTop.mk (A := Pr (spaceOf X).right A) _ h)
    have hφ : ∀ a, ap φ a = ap (inclusion (G := G) X Y) (F a) := fun a => map_ext fun x => rfl
    have h' : ∀ a, IsEquivariant (G := G) X Y (ap φ a) := fun a => hφ a ▸ (fromK (F a)).2
    have e : F = ap (liftHom φ h') := funext fun a =>
      (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext (hφ a).symm)
    rw [e]
    exact (liftHom φ h').hom.hom.continuous

/-- The spaces of morphisms are weak Hausdorff. -/
theorem wh_hom (X Y : (pointedGSpaces.Carrier G)) :
    WeakHausdorffSpace.{u} (X ⟶[KTop.{u}] Y : KTop.{u}) :=
  wh_of_jointly_injective (X := homSpace (G := G) X Y)
    (fun _ => (CategoryTheory.Functor.obj Y (SingleObj.star G)).property)
    (fun a => KTop.mk (fun v => fn (fromK v).1 a) ((continuous_fn_apply a).comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)))
    fun _ _ h => (WithGeneratedByTopology.equiv (X := KTest.{u})).injective
      (Subtype.ext (map_ext h))

/-- Composition in the enrichment is composition of maps. -/
theorem eComp_apply (X Y Z : (pointedGSpaces.Carrier G))
    (w : Pr (X ⟶[KTop.{u}] Y : KTop.{u}) (Y ⟶[KTop.{u}] Z : KTop.{u})) (x : (spaceOf X).right) :
    fn (ap (inclusion (G := G) X Z) (ap (eComp KTop.{u} X Y Z) w)) x =
      fn (fromK (fromP w).2).1 (fn (fromK (fromP w).1).1 x) :=
  compMap_apply (G := G) w x

/-- The smash product of equivariant maps is continuous for the spaces of morphisms. -/
theorem continuous_tensorHom (X X' Y Y' : (pointedGSpaces.Carrier G)) :
    Continuous fun w : Pr (X ⟶[KTop.{u}] X' : KTop.{u}) (Y ⟶[KTop.{u}] Y' : KTop.{u}) =>
      homPoint (G := G) (pointHom (G := G) (X := X) (Y := X') (fromP w).1 ⊗ₘ
        pointHom (G := G) (X := Y) (Y := Y') (fromP w).2) := by
  refine (continuous_iff_uncurry _ (X ⊗ Y) (X' ⊗ Y') _).2 ?_
  let A := (spaceOf X).right
  let B := (spaceOf Y).right
  let W := Pr (homSpace (G := G) X X') (homSpace (G := G) Y Y')
  refine KTopStar.tensorQuotLeft (Pr A B) W _ (wedgeRel (spaceOf X) (spaceOf Y)) _ ?_
  let e₁ : Pr (Pr A B) W ⟶ (spaceOf X').right :=
    plift (pfst _ _ ≫ pfst A B) (psnd _ _ ≫ pfst _ _ ≫ inclusion (G := G) X X') ≫
      uncurryK (𝟙 (Map A (spaceOf X').right))
  let e₂ : Pr (Pr A B) W ⟶ (spaceOf Y').right :=
    plift (pfst _ _ ≫ psnd A B) (psnd _ _ ≫ psnd _ _ ≫ inclusion (G := G) Y Y') ≫
      uncurryK (𝟙 (Map B (spaceOf Y').right))
  exact continuous_quot_mk.comp (plift e₁ e₂).hom.hom.continuous

end Objects

/-! ### Examples -/

/-- The action of `G` on `G₊` by left translation. -/
def orbitPlusAction (G : Type u) [Group G] : G →* Function.End (OnePoint G) where
  toFun g := OnePoint.map (g * ·)
  map_one' := funext fun x => by cases x <;> simp <;> rfl
  map_mul' g h := funext fun x => by
    cases x with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (mul_assoc g h a)

/-- The free orbit `G₊`. -/
def orbitPlus (G : Type u) [Group G] [Finite G] : (pointedGSpaces.Carrier G) :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  haveI : Finite (OnePoint G) := inferInstanceAs (Finite (Option G))
  ofAction (OnePoint G) (orbitPlusAction G) ∞ (fun _ => rfl) fun _ => continuous_of_discreteTopology

/-- A map from `S⁰` is determined by the image of the point other than the basepoint. -/
theorem hom_unit_ext [Finite G] {X : (pointedGSpaces.Carrier G)}
    {η η' : 𝟙_ (pointedGSpaces.Carrier G) ⟶ X}
    (h : ap (NatTrans.app η (SingleObj.star G)).hom.right s0one =
      ap (NatTrans.app η' (SingleObj.star G)).hom.right s0one) : η = η' := by
  refine NatTrans.ext (funext fun j => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun x => ?_)))
  obtain ⟨p, rfl⟩ : ∃ p, toK (T := OnePoint PUnit.{u + 1}) p = x := ⟨fromK x, rfl⟩
  cases p with
  | infty =>
    exact (ap_base (NatTrans.app η j).hom).trans (ap_base (NatTrans.app η' j).hom).symm
  | coe a =>
    cases a
    exact h

/-- The image of the point other than the basepoint of `S⁰` is fixed by the group. -/
theorem act_hom_unit [Finite G] {X : (pointedGSpaces.Carrier G)}
    (η : 𝟙_ (pointedGSpaces.Carrier G) ⟶ X) (g : G) :
    act X g (ap (NatTrans.app η (SingleObj.star G)).hom.right s0one) =
      ap (NatTrans.app η (SingleObj.star G)).hom.right s0one :=
  (congrArg (fun k : CategoryTheory.Functor.obj (𝟙_ (pointedGSpaces.Carrier G)) (SingleObj.star G) ⟶
      CategoryTheory.Functor.obj X (SingleObj.star G) => ap k.hom.right s0one)
    (NatTrans.naturality η (X := SingleObj.star G) (Y := SingleObj.star G) g)).symm

/-- The point of a map from `S⁰` that goes with a fixed point. -/
def ofFixed [Finite G] (X : (pointedGSpaces.Carrier G)) (x : (spaceOf X).right)
    (hx : ∀ g, act X g x = x) : 𝟙_ (pointedGSpaces.Carrier G) ⟶ X where
  app _ := ObjectProperty.homMk (bmk (A := S0) (B := spaceOf X)
    (fun p => (fromK (T := OnePoint PUnit.{u + 1}) p).elim (base (spaceOf X)) fun _ => x)
    (by
      have : DiscreteTopology (OnePoint PUnit.{u + 1}) := by
        have : Finite (OnePoint PUnit.{u + 1}) := inferInstanceAs (Finite (Option PUnit.{u + 1}))
        infer_instance
      exact (continuous_of_discreteTopology
        (f := fun p : OnePoint PUnit.{u + 1} => p.elim (base (spaceOf X)) fun _ => x)).comp
        WithGeneratedByTopology.continuous_equiv)
    rfl)
  naturality := fun _ _ g => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext' fun p => by
    obtain ⟨q, rfl⟩ : ∃ q, toK (T := OnePoint PUnit.{u + 1}) q = p := ⟨fromK p, rfl⟩
    cases q with
    | infty => exact ((act_mul X g g (base (spaceOf X))).2).symm
    | coe a => exact (hx g).symm))

/-- Maps from `S⁰` correspond to fixed points. -/
def homUnitEquiv [Finite G] (X : (pointedGSpaces.Carrier G)) :
    (𝟙_ (pointedGSpaces.Carrier G) ⟶ X) ≃ {x : (spaceOf X).right // ∀ g, act X g x = x} where
  toFun η := ⟨_, act_hom_unit η⟩
  invFun x := ofFixed X x.1 x.2
  left_inv _ := hom_unit_ext rfl
  right_inv _ := rfl

/-- For a non-trivial finite group the free orbit has one map from `S⁰` and one endomorphism for
each of its points: the maps are the equivariant ones. -/
theorem exists_card_hom (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ X : (pointedGSpaces.Carrier G), Nat.card (𝟙_ (pointedGSpaces.Carrier G) ⟶ X) = 1 ∧
      Nat.card (X ⟶ X) = Nat.card G + 1 := by
  let : TopologicalSpace G := ⊥
  let T := OnePoint G
  let X := orbitPlus G
  have hfix : Unique {x : (spaceOf X).right // ∀ g, act X g x = x} :=
    { default := ⟨base (spaceOf X), fun g => (act_mul X g g (base (spaceOf X))).2⟩
      uniq := by
        rintro ⟨x, hx⟩
        refine Subtype.ext ?_
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        obtain ⟨q, rfl⟩ : ∃ q, toK (T := T) q = x := ⟨fromK x, rfl⟩
        induction q using OnePoint.rec with
        | infty => rfl
        | coe a =>
          have h := congrArg (fromK (T := T)) (hx g)
          exact absurd (mul_right_cancel ((OnePoint.coe_injective h).trans (one_mul a).symm)) hg }
  refine ⟨X, (Nat.card_congr (homUnitEquiv X)).trans Nat.card_unique, ?_⟩
  let e₀ : (X ⟶ X) → T := fun η => fromK (ap (NatTrans.app η (SingleObj.star G)).hom.right
    (toK (T := T) ((1 : G) : T)))
  have nat : ∀ (η : X ⟶ X) (g : G) (x : (spaceOf X).right),
      ap (NatTrans.app η (SingleObj.star G)).hom.right (act X g x) =
        act X g (ap (NatTrans.app η (SingleObj.star G)).hom.right x) := fun η g x =>
    congrArg (fun k : CategoryTheory.Functor.obj X (SingleObj.star G) ⟶
        CategoryTheory.Functor.obj X (SingleObj.star G) =>
      ap k.hom.right x) (NatTrans.naturality η (X := SingleObj.star G) (Y := SingleObj.star G) g)
  have inj : Function.Injective e₀ := by
    intro η η' h
    refine NatTrans.ext (funext fun j => ObjectProperty.hom_ext _
      (Under.UnderMorphism.ext (hom_ext' fun x => ?_)))
    obtain ⟨q, rfl⟩ : ∃ q, toK (T := T) q = x := ⟨fromK x, rfl⟩
    induction q using OnePoint.rec with
    | infty =>
      exact (ap_base (NatTrans.app η j).hom).trans (ap_base (NatTrans.app η' j).hom).symm
    | coe a =>
      have ha : (toK (T := T) ((a : G) : T) : (spaceOf X).right) =
          act X a (toK (T := T) ((1 : G) : T)) :=
        congrArg (toK (T := T)) (congrArg OnePoint.some (mul_one a).symm)
      exact (congrArg _ ha).trans ((nat η a _).trans ((congrArg (act X a)
        ((WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)).injective h)).trans
          ((nat η' a _).symm.trans (congrArg _ ha).symm)))
  have surj : Function.Surjective e₀ := by
    have : DiscreteTopology G := ⟨rfl⟩
    have : Finite T := inferInstanceAs (Finite (Option G))
    intro t
    let f : T → T := fun s => s.elim ∞ fun a => OnePoint.map (a * ·) t
    refine ⟨{ app := fun _ => ObjectProperty.homMk (bmk (A := spaceOf X) (B := spaceOf X)
        (fun p => toK (f (fromK p))) (continuous_toK_comp _
          ((continuous_of_discreteTopology (f := f)).comp
            WithGeneratedByTopology.continuous_equiv)) rfl), naturality := fun _ _ g => ?_ }, ?_⟩
    · refine ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext' fun x => ?_))
      obtain ⟨q, rfl⟩ : ∃ q, toK (T := T) q = x := ⟨fromK x, rfl⟩
      induction q using OnePoint.rec with
      | infty => rfl
      | coe a =>
        exact congrArg toK (congrFun (map_mul (orbitPlusAction G) g a) t)
    · exact congrFun (map_one (orbitPlusAction G)) t
  rw [Nat.card_congr (Equiv.ofBijective e₀ ⟨inj, surj⟩)]
  exact Nat.card_congr (Equiv.refl (Option G)) |>.trans (by
    have := Fintype.ofFinite G
    simp [Nat.card_eq_fintype_card])

/-- The sphere `ℝ ∪ {∞}` with trivial action. -/
def trivialSphere (G : Type) [Group G] [Finite G] : (pointedGSpaces.Carrier G) :=
  ofAction (OnePoint ℝ) 1 ∞ (fun _ => rfl) fun _ => continuous_id

/-- A space of morphisms can be connected: there is a path in it with two different ends. -/
theorem exists_path (G : Type) [Group G] [Finite G] :
    ∃ (X Y : (pointedGSpaces.Carrier G)) (φ : Iobj ⟶ (X ⟶[KTop.{0}] Y)),
      ap φ (ULift.up 0) ≠ ap φ (ULift.up 1) := by
  let X := 𝟙_ (pointedGSpaces.Carrier G)
  let Y := trivialSphere G
  let P : Iobj.{0} → (spaceOf Y).right := fun t => toK (T := OnePoint ℝ) ((t.down : ℝ) : OnePoint ℝ)
  have hP : Continuous P := continuous_toK_comp _
    (OnePoint.continuous_coe.comp (continuous_subtype_val.comp continuous_uliftDown))
  let F : Iobj.{0} → (X ⟶[KTop.{0}] Y : KTop.{0}) := fun t =>
    homPoint (G := G) (ofFixed Y (P t) fun _ => rfl)
  have hF : Continuous F := by
    refine (continuous_iff_uncurry Iobj X Y F).2 ?_
    have h : Continuous fun p : OnePoint PUnit × Iobj.{0} =>
        p.1.elim (base (spaceOf Y)) fun _ => P p.2 := by
      have : DiscreteTopology (OnePoint PUnit) := by
        have : Finite (OnePoint PUnit) := inferInstanceAs (Finite (Option PUnit))
        infer_instance
      refine continuous_prod_of_discrete_left.2 fun q => ?_
      cases q with
      | infty => exact continuous_const
      | coe a => exact hP
    have hq : Continuous fun z : WithGeneratedByTopology KTest.{0} (OnePoint PUnit) × Iobj.{0} =>
        (fromK (T := OnePoint PUnit) z.1, z.2) :=
      (WithGeneratedByTopology.continuous_equiv.comp continuous_fst).prodMk continuous_snd
    exact (h.comp hq).comp WithGeneratedByTopology.continuous_equiv
  refine ⟨X, Y, KTop.mk F hF, fun h => zero_ne_one (α := ℝ) ?_⟩
  have h' := congrArg (fun v => fn (fromK v).1 s0one) h
  exact OnePoint.coe_injective (congrArg fromK h')

/-- The group of two units of `ℤ` acting on the sphere of its sign representation. -/
def signSphere : (pointedGSpaces.Carrier ℤˣ) :=
  ofAction (OnePoint ℝ)
    { toFun := fun s => OnePoint.map (fun x => ((s : ℤ) : ℝ) * x)
      map_one' := funext fun x => by cases x <;> simp <;> rfl
      map_mul' := fun s t => funext fun x => by
        cases x with
        | infty => rfl
        | coe a => exact congrArg OnePoint.some (by simp [mul_assoc]) }
    ∞ (fun _ => rfl) fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp only [map_one]
        exact continuous_id
      · have e : (fun x : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * x) = Homeomorph.neg ℝ :=
          funext fun x => by simp
        show Continuous (OnePoint.map fun x : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * x)
        rw [e]
        exact (Homeomorph.neg ℝ).onePointCongr.continuous

/-- The fixed points of the sign sphere are `0` and `∞`, so there are two maps to it from
`S⁰`, though there is a map of based spaces for each of its points. -/
theorem card_hom_unit_signSphere :
    Nat.card (𝟙_ (pointedGSpaces.Carrier ℤˣ) ⟶ signSphere) = 2 := by
  rw [Nat.card_congr (homUnitEquiv signSphere)]
  have h0 : ∀ g, act signSphere g (toK (T := OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ)) =
      toK (T := OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) := fun g =>
    congrArg toK (congrArg OnePoint.some (mul_zero _))
  refine Nat.card_eq_two_iff.2 ⟨⟨base (spaceOf signSphere), fun g =>
    (act_mul signSphere g g (base (spaceOf signSphere))).2⟩, ⟨_, h0⟩, fun h => ?_, ?_⟩
  · exact OnePoint.infty_ne_coe _ (congrArg (fun x => fromK x.1) h)
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ : ∃ q, toK (T := OnePoint ℝ) q = x := ⟨fromK x, rfl⟩
    cases q with
    | infty => exact Or.inl rfl
    | coe a =>
      have h : (((-1 : ℤˣ) : ℤ) : ℝ) * a = a := OnePoint.coe_injective (congrArg fromK (hx (-1)))
      have ha : a = 0 := by simp at h; linarith
      subst ha
      exact Or.inr rfl

end KTopStar.PointedGSpaces.Sanity

end
