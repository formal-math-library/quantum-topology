/-
Tests for `Canon.Published2.TwoGroupHom`.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.Picard.LabelClass
import Canon.Lemmas.TensorCat.Vec
import Canon.Published2.TwoGroupHom
import Canon.TensorCat.Picard.BrauerPicardGroup
import Canon.TensorCat.TC.Vect

/-!
# Tests for homomorphisms from a group to the Brauer–Picard 2-group

* Homomorphisms from `G` to the 2-group of the labels in a group `H` are given by the homomorphisms
  `G → H`.
* The object of the neutral element is `C`, and the unit object of `C` acts as the identity.
* On classes a homomorphism to the Brauer–Picard 2-group is a homomorphism of groups.
* Over vector spaces the associator may be multiplied by the values of a function on the triples of
  elements of the group exactly when the function is a 3-cocycle.
-/

noncomputable section

namespace Published2.TwoGroupHomSanity

open CategoryTheory MonoidalCategory TensorCat BimodClass groupCohomology

universe w t s

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- A homomorphism of groups `G → H` gives a homomorphism from `G` to the labels in `H`. -/
def ofMonoidHom {G H : Type} [Group G] [Group H] (f : G →* H) : TwoGroupHom (labelClass C H) G where
  obj := f
  product _ := FinBimodCat.Composite.leftUnit _
  isComposite_product p := ⟨(f.map_mul _ _).symm.trans (congrArg f p), isInduced_leftUnit C⟩
  assoc _ _ _ _ := leftUnitAssocIso (FinBimodCat.regular C)
  pentagon _ _ _ _ _ _ _ _ _ _ (a : C.carrier) (b : C.carrier) (c : C.carrier) (d : C.carrier) :=
    (MonoidalCategory.pentagon a b c d).symm
  unit := 𝟙 (FinBimodCat.regular C)
  isEquivalence_unit := inferInstanceAs (𝟭 C.carrier).IsEquivalence
  unitIso (a : C.carrier) (b : C.carrier) := Iso.refl (a ⊗ b)
  isInducedIso_unitIso := (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).isInducedIso_refl

/-- Every homomorphism to the labels is a homomorphism of groups. -/
theorem obj_mul {G H : Type} [Group G] [Group H] (F : TwoGroupHom (labelClass C H) G) (g h : G) :
    (show H from F.obj (g * h)) = (show H from F.obj g) * (show H from F.obj h) :=
  (F.isComposite_product rfl).1.symm

/-- The object of the neutral element is `C`. -/
theorem isEquivalent_obj_one (S : BimodClass.{w, w, w + 1, t} k C) {G : Type s} [Group G]
    (F : TwoGroupHom S G) : (FinBimodCat.regular C).IsEquivalent (S.toBimod (F.obj 1)) :=
  ⟨F.unit, F.isEquivalence_unit⟩

/-- The unit law: the object of `M_1` that corresponds to the unit object of `C` acts as the
identity. -/
theorem nonempty_unit_product (S : BimodClass.{w, w, w + 1, t} k C) {G : Type s} [Group G]
    (F : TwoGroupHom S G) (g : G) (x : (S.toBimod (F.obj g)).carrier) :
    Nonempty (((F.product (one_mul g)).functor.functor.obj
      (F.unit.toFunctor.obj (𝟙_ C.carrier))).obj x ≅ x) := by
  let M := S.toBimod (F.obj g)
  let P := (F.product (one_mul g)).functor.functor
  let I : C.carrier := 𝟙_ C.carrier
  let l : I ⊗ I ≅ I := λ_ I
  obtain ⟨H, ⟨e, -⟩, hH⟩ := (FinBimodCat.Composite.leftUnit M).exists_isInduced_isEquivalence
    (F.product (one_mul g)) F.unit (𝟙 M) F.isEquivalence_unit
    (inferInstanceAs (𝟭 M.carrier).IsEquivalence)
  -- the action of the unit object is an equivalence
  let i (y : M.carrier) : H.toFunctor.obj y ≅ (P.obj (F.unit.toFunctor.obj I)).obj y :=
    H.toFunctor.mapIso (MonoidalLeftAction.actionUnitIso y).symm ≪≫ e I y
  -- its square is itself
  let j : (P.obj (F.unit.toFunctor.obj I)).obj ((P.obj (F.unit.toFunctor.obj I)).obj x) ≅
      (P.obj (F.unit.toFunctor.obj I)).obj x :=
    ((F.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso _ _ x).symm ≪≫
      (P.mapIso ((F.unitIso I I).symm ≪≫ F.unit.toFunctor.mapIso l)).app x
  exact ⟨(i x).symm ≪≫ H.toFunctor.preimageIso
    (H.toFunctor.mapIso (i x) ≪≫ i _ ≪≫ j ≪≫ (i x).symm)⟩

attribute [local instance] BrauerPicardClasses.group

/-- On classes a homomorphism to the Brauer–Picard 2-group is a homomorphism of groups. -/
theorem mk_obj_mul {G : Type s} [Group G] (F : TwoGroupHom (brauerPicardClass k C) G) (g h : G) :
    BrauerPicardClasses.mk (F.obj (g * h)) =
      BrauerPicardClasses.mk (F.obj g) * BrauerPicardClasses.mk (F.obj h) := by
  apply BrauerPicardClasses.toUnit_bijective.1
  refine Eq.trans ?_
    ((Equiv.ofBijective _ BrauerPicardClasses.toUnit_bijective).apply_symm_apply _).symm
  obtain ⟨e⟩ := EquivClassCat.nonempty_iso_of_composite (M := ⟨(F.obj g).1⟩) (N := ⟨(F.obj h).1⟩)
    (L := ⟨(F.obj (g * h)).1⟩) (F.product rfl)
  refine Units.ext ?_
  change toSkeleton (⟨(F.obj (g * h)).1⟩ : EquivClassCat C C) =
    toSkeleton ⟨(F.obj g).1⟩ * toSkeleton ⟨(F.obj h).1⟩
  rw [← Skeleton.toSkeleton_tensorObj]
  refine Eq.symm ?_
  exact _root_.Quotient.sound ⟨e⟩

end General

/-- The homomorphisms whose objects are all `C`, with the tensor product as product and the
associator multiplied by the values of `ω`, exist exactly when `ω` is a 3-cocycle. -/
theorem exists_smul_iff {G : Type} [Group G] (ω : G → G → G → ℚˣ) :
    (∃ F : TwoGroupHom (labelClass (FinTensorCat.vect ℚ) PUnit.{1}) G,
      ∃ _ : ∀ {g h m : G} (p : g * h = m), F.product p = FinBimodCat.Composite.leftUnit _,
        ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m),
          HEq (F.assoc p q p' q')
            ((leftUnitAssocIso (FinBimodCat.regular (FinTensorCat.vect ℚ))).smul (ω g h l))) ↔
      IsMulCocycle₃B ω := by
  let V := (FinTensorCat.vect ℚ).carrier
  have hl (r : ℚˣ) {x y : V} (f : x ⟶ y) (z : V) : ((r : ℚ) • f) ▷ z = (r : ℚ) • (f ▷ z) :=
    (tensorRight z).map_smul _ _
  have hr (r : ℚˣ) {x y : V} (f : x ⟶ y) (z : V) : z ◁ ((r : ℚ) • f) = (r : ℚ) • (z ◁ f) :=
    (tensorLeft z).map_smul _ _
  constructor
  · rintro ⟨⟨o, t, ti, a, pen, _, _, _, _⟩, ht, ha⟩ g₁ g₂ g₃ g₄
    obtain rfl : @t = fun {g h m} _ => FinBimodCat.Composite.leftUnit _ := by
      funext g h m p
      exact ht p
    dsimp only at ha
    let I : V := 𝟙_ V
    have h := pen (g := g₁) (h := g₂) (l := g₃) (n := g₄) rfl rfl rfl rfl (mul_assoc _ _ _).symm rfl
      (mul_assoc _ _ _).symm rfl (mul_assoc _ _ _).symm (by group) I I I I
    simp only [eq_of_heq (ha _ _ _ _)] at h
    change (((ω (g₁ * g₂) g₃ g₄ : ℚˣ) : ℚ) • (α_ (I ⊗ I) I I).hom) ≫
        (((ω g₁ g₂ (g₃ * g₄) : ℚˣ) : ℚ) • (α_ I I (I ⊗ I)).hom) =
      (((ω g₁ g₂ g₃ : ℚˣ) : ℚ) • (α_ I I I).hom) ▷ I ≫
        (((ω g₁ (g₂ * g₃) g₄ : ℚˣ) : ℚ) • (α_ I (I ⊗ I) I).hom) ≫
          I ◁ (((ω g₂ g₃ g₄ : ℚˣ) : ℚ) • (α_ I I I).hom) at h
    simp only [hl, hr, Linear.comp_smul, Linear.smul_comp, smul_smul, MonoidalCategory.pentagon] at h
    have : Simple I := fgModuleCat_simple_field
    let e : I ⊗ I ⊗ I ⊗ I ≅ I := λ_ _ ≪≫ λ_ _ ≪≫ λ_ I
    have hI : (α_ (I ⊗ I) I I).hom ≫ (α_ I I (I ⊗ I)).hom ≠ 0 := fun h0 => id_nonzero I <| by
      simpa using congrArg (e.inv ≫ inv ((α_ (I ⊗ I) I I).hom ≫ (α_ I I (I ⊗ I)).hom) ≫ · ≫ e.hom) h0
    have h' := smul_left_injective ℚ hI h
    refine Units.ext ?_
    push_cast
    linear_combination h'
  · intro hω
    refine ⟨{ obj := fun _ => PUnit.unit
              product := fun _ => FinBimodCat.Composite.leftUnit _
              isComposite_product := fun _ => ⟨rfl, isInduced_leftUnit _⟩
              assoc := fun {g h l _ _ _} _ _ _ _ => (leftUnitAssocIso _).smul (ω g h l)
              pentagon := ?_
              unit := 𝟙 (FinBimodCat.regular (FinTensorCat.vect ℚ))
              isEquivalence_unit := inferInstanceAs (𝟭 V).IsEquivalence
              unitIso := fun (a : V) (b : V) => Iso.refl (a ⊗ b)
              isInducedIso_unitIso := (FinBimodCat.Composite.leftUnit
                (FinBimodCat.regular (FinTensorCat.vect ℚ))).isInducedIso_refl },
      fun _ => rfl, fun _ _ _ _ => HEq.rfl⟩
    rintro g₁ g₂ g₃ g₄ _ _ _ _ _ _ rfl rfl rfl rfl _ rfl _ rfl _ _ (a : V) (b : V) (c : V) (d : V)
    change (((ω (g₁ * g₂) g₃ g₄ : ℚˣ) : ℚ) • (α_ (a ⊗ b) c d).hom) ≫
        (((ω g₁ g₂ (g₃ * g₄) : ℚˣ) : ℚ) • (α_ a b (c ⊗ d)).hom) =
      (((ω g₁ g₂ g₃ : ℚˣ) : ℚ) • (α_ a b c).hom) ▷ d ≫
        (((ω g₁ (g₂ * g₃) g₄ : ℚˣ) : ℚ) • (α_ a (b ⊗ c) d).hom) ≫
          a ◁ (((ω g₂ g₃ g₄ : ℚˣ) : ℚ) • (α_ b c d).hom)
    simp only [hl, hr, Linear.comp_smul, Linear.smul_comp, smul_smul, MonoidalCategory.pentagon]
    have h := congrArg Units.val (hω g₁ g₂ g₃ g₄)
    push_cast at h
    congr 1
    linear_combination h

end Published2.TwoGroupHomSanity

end
