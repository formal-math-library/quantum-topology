import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.VecTrace

/-!
# Tests for the pivotal structure of a twist

A pivotal structure is passed to its pivotal isomorphisms, traces and dimensions as an explicit
argument (`isoHom`, `rightTraceOf`, `leftTraceOf`, `dimOf`, `IsSphericalOf`), so that each
statement shows which structure it is about.

General properties, in any braided monoidal category with duals: every pivotal structure is
the pivotal structure of exactly one twist; if the isomorphisms `u_X ∘ θ_X`, with `u` the
Drinfeld morphism, are those of a pivotal structure, then `θ` is a twist; the right trace of the
pivotal structure of a twist `θ` is the trace `TensorCat.ribbonTrace θ`, the left trace is that
trace of the dual morphism, and the structure is spherical when `θ` is a ribbon structure.

Examples: finite-dimensional vector spaces with the trivial twist, where the pivotal
isomorphism is the evaluation map to the double dual and both traces are the trace of linear
algebra; and the pointed braided category of a bicharacter `b`, where the pivotal isomorphism
of the twist with scalars `t` is the scalar `t(x) b(x, -x)`. For the twist of the quadratic
form `b(x, x)` this is `1`. The values are computed for `b(x, y) = 2^(xy)` on `ℤ/3` with values
in `(ℤ/7)ˣ`, where the quadratic twist multiplied by the character `x ↦ 2^x` is a twist whose
pivotal structure is not spherical, and where no twist has the Drinfeld morphisms alone as
pivotal isomorphisms.
-/

namespace TensorCat

namespace TwistPivotalSanity

open CategoryTheory MonoidalCategory PivotalCategoryB Pointed

universe v u

/-! ### A pivotal structure as an explicit argument -/

section Explicit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism `X ⟶ Xᘁᘁ` of the pivotal isomorphism of `X` for the pivotal structure `P`. -/
def isoHom (P : PivotalCategoryB C) (X : C) : X ⟶ ((Xᘁ : C)ᘁ : C) :=
  (@pivotalIso C _ _ _ P X).hom

/-- The right trace of an endomorphism for the pivotal structure `P`. -/
def rightTraceOf (P : PivotalCategoryB C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @rightTrace C _ _ _ P X f

/-- The left trace of an endomorphism for the pivotal structure `P`. -/
def leftTraceOf (P : PivotalCategoryB C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @leftTrace C _ _ _ P X f

/-- The dimension of an object for the pivotal structure `P`. -/
def dimOf (P : PivotalCategoryB C) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  @dim C _ _ _ P X

/-- The pivotal structure `P` is spherical. -/
def IsSphericalOf (P : PivotalCategoryB C) : Prop :=
  @IsSpherical C _ _ _ P

/-- A pivotal structure is determined by its pivotal isomorphisms. -/
theorem pivotalCategory_eq_of_isoHom_eq {P Q : PivotalCategoryB C}
    (h : ∀ X : C, isoHom P X = isoHom Q X) : P = Q := by
  obtain ⟨p, _, _⟩ := P
  obtain ⟨q, _, _⟩ := Q
  have hpq : p = q := funext fun X => Iso.ext (h X)
  subst hpq
  rfl

end Explicit

/-! ### General properties -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The Drinfeld morphism is an isomorphism. -/
theorem isIso_drinfeldMorphism (X : C) : IsIso (drinfeldMorphism X) :=
  ⟨⟨(drinfeldIso X).inv, (drinfeldIso X).hom_inv_id, (drinfeldIso X).inv_hom_id⟩⟩

/-- Every isomorphism `ψ_X : X ≅ Xᘁᘁ` natural in `X` is `u_X ∘ θ_X` for exactly one
automorphism `θ` of the identity functor. -/
theorem existsUnique_comp_drinfeldMorphism_eq (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (hψ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (ψ Y).hom = (ψ X).hom ≫ (fᘁ)ᘁ) :
    ∃! θ : 𝟭 C ≅ 𝟭 C, ∀ X : C, θ.hom.app X ≫ drinfeldMorphism X = (ψ X).hom := by
  have hu : ∀ X : C, (drinfeldIso X).inv ≫ drinfeldMorphism X = 𝟙 _ := fun X =>
    (drinfeldIso X).inv_hom_id
  refine ⟨NatIso.ofComponents (fun X => ψ X ≪≫ (drinfeldIso X).symm) (fun {X Y} f => ?_),
    fun X => ?_, fun θ hθ => ?_⟩
  · have h₁ : (fᘁ)ᘁ ≫ (drinfeldIso Y).inv = (drinfeldIso X).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (drinfeldMorphism_naturality f).symm
    simp only [Functor.id_obj, Functor.id_map, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← h₁, ← Category.assoc, hψ, Category.assoc]
  · change ((ψ X).hom ≫ (drinfeldIso X).inv) ≫ drinfeldMorphism X = (ψ X).hom
    rw [Category.assoc, hu, Category.comp_id]
  · ext X
    rw [← cancel_mono (drinfeldMorphism X), hθ]
    change (ψ X).hom = ((ψ X).hom ≫ (drinfeldIso X).inv) ≫ drinfeldMorphism X
    rw [Category.assoc, hu, Category.comp_id]

/-- If the isomorphisms `u_X ∘ θ_X` are the pivotal isomorphisms of a pivotal structure `P`,
then `θ` is a twist and `P` is the pivotal structure of `θ`. -/
theorem exists_isTwist_of_isoHom_eq (P : PivotalCategoryB C) (θ : 𝟭 C ≅ 𝟭 C)
    (hP : ∀ X : C, isoHom P X = θ.hom.app X ≫ drinfeldMorphism X) :
    ∃ h : IsTwist θ, twistPivotal θ h = P := by
  have h : IsTwist θ := isTwist_of_comp_drinfeldMorphism_tensor θ fun X Y => by
    rw [← hP, ← hP, ← hP]
    exact P.pivotalIso_tensor X Y
  exact ⟨h, pivotalCategory_eq_of_isoHom_eq fun X => (hP X).symm⟩

/-- Every pivotal structure of a braided monoidal category with duals is the pivotal structure
of exactly one twist. -/
theorem existsUnique_twistPivotal_eq (P : PivotalCategoryB C) :
    ∃! θ : 𝟭 C ≅ 𝟭 C, ∃ h : IsTwist θ, twistPivotal θ h = P := by
  obtain ⟨θ, hθ, huniq⟩ :=
    existsUnique_comp_drinfeldMorphism_eq P.pivotalIso P.pivotalIso_naturality
  refine ⟨θ, exists_isTwist_of_isoHom_eq P θ fun X => (hθ X).symm, ?_⟩
  rintro θ' ⟨h', rfl⟩
  exact huniq θ' fun X => rfl

/-- The pivotal isomorphism of the pivotal structure of a twist `θ` is `u_X ∘ θ_X`. -/
theorem isoHom_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) (X : C) :
    isoHom (twistPivotal θ h) X = θ.hom.app X ≫ drinfeldMorphism X :=
  rfl

/-- The right trace of the pivotal structure of a twist `θ` is the trace with respect to
`θ`. -/
theorem rightTraceOf_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    rightTraceOf (twistPivotal θ h) f = ribbonTrace θ f :=
  rfl

/-- The left trace of the pivotal structure of a twist `θ` is the trace with respect to `θ`
of the dual morphism. -/
theorem leftTraceOf_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) {X : C} (f : X ⟶ X) :
    leftTraceOf (twistPivotal θ h) f = ribbonTrace θ (fᘁ) :=
  leftTrace_twistPivotal θ h f

/-- The dimension of an object for the pivotal structure of a twist `θ` is the dimension of
its dual with respect to `θ`. -/
theorem dimOf_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) (X : C) :
    dimOf (twistPivotal θ h) X = ribbonDim θ (Xᘁ : C) := by
  have h₁ := leftTraceOf_twistPivotal θ h (𝟙 X)
  rw [rightAdjointMate_id] at h₁
  exact h₁

/-- The pivotal structure of a ribbon structure is spherical. -/
theorem isSphericalOf_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    IsSphericalOf (twistPivotal θ h.1) :=
  isSpherical_twistPivotal h

/-- The dimension of an object for the pivotal structure of a ribbon structure `θ` is its
dimension with respect to `θ`. -/
theorem dimOf_twistPivotal_of_isRibbon {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) :
    dimOf (twistPivotal θ h.1) X = ribbonDim θ X :=
  @IsSpherical.leftTrace_eq_rightTrace C _ _ _ (twistPivotal θ h.1)
    (isSphericalOf_twistPivotal h) X (𝟙 X)

end General

/-! ### Finite-dimensional vector spaces with the trivial twist -/

section Vec

variable (K : Type u) [Field K]

/-- The trivial automorphism is a twist of the category of finite-dimensional vector spaces,
whose braiding is symmetric. -/
theorem isTwist_refl_fgModuleCat : IsTwist (Iso.refl (𝟭 (FGModuleCat.{u} K))) := fun X Y => by
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, SymmetricCategory.symmetry]

/-- The trivial automorphism is a ribbon structure of the category of finite-dimensional
vector spaces. -/
theorem isRibbon_refl_fgModuleCat : IsRibbon (Iso.refl (𝟭 (FGModuleCat.{u} K))) :=
  ⟨isTwist_refl_fgModuleCat K, fun _ => rightAdjointMate_id⟩

/-- On finite-dimensional vector spaces the pivotal isomorphism of the pivotal structure of
the trivial twist is the evaluation map to the double dual. -/
theorem isoHom_twistPivotal_fgModuleCat (V : FGModuleCat.{u} K) :
    (isoHom (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isTwist_refl_fgModuleCat K))
      V).hom.hom = Module.Dual.eval K V :=
  congrArg (fun e : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K) => e.hom.hom.hom)
    (fgModuleCat_doubleDualIso_unique K
      (@pivotalIso _ _ _ _ (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K)))
        (isTwist_refl_fgModuleCat K)))
      (@pivotalIso_naturality _ _ _ _ (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K)))
        (isTwist_refl_fgModuleCat K)))
      (@pivotalIso_tensor _ _ _ _ (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K)))
        (isTwist_refl_fgModuleCat K))) V)

/-- On finite-dimensional vector spaces the right trace of the pivotal structure of the
trivial twist is the trace of linear algebra. -/
theorem rightTraceOf_twistPivotal_fgModuleCat (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    rightTraceOf (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isTwist_refl_fgModuleCat K))
        f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [rightTraceOf_twistPivotal, ribbonTrace_eq_braiding_comp_evaluation]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, Category.comp_id]
  exact fgModuleCat_loop_braiding K V f

/-- On finite-dimensional vector spaces the left trace of the pivotal structure of the
trivial twist is the trace of linear algebra. -/
theorem leftTraceOf_twistPivotal_fgModuleCat (V : FGModuleCat.{u} K) (f : V ⟶ V) :
    leftTraceOf (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isTwist_refl_fgModuleCat K))
        f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  ((isSphericalOf_twistPivotal (isRibbon_refl_fgModuleCat K)).leftTrace_eq_rightTrace f).trans
    (rightTraceOf_twistPivotal_fgModuleCat K V f)

/-- The dimension of a finite-dimensional vector space for the pivotal structure of the
trivial twist is its dimension. -/
theorem dimOf_twistPivotal_fgModuleCat (V : FGModuleCat.{u} K) :
    dimOf (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} K))) (isTwist_refl_fgModuleCat K)) V =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have h := leftTraceOf_twistPivotal_fgModuleCat K V (𝟙 V)
  rw [FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
  exact h

end Vec

/-! ### The pointed braided category of a bicharacter -/

section PointedModel

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- The Drinfeld morphism of the object of degree `x` is the scalar `b(x, -x)`. -/
theorem scalar_drinfeldMorphism (x : Pointed b) :
    scalar (drinfeldMorphism x) = b.toFun x.deg (-x.deg) := by
  simp [drinfeldMorphism]

/-- For the twist with scalars `t`, the pivotal isomorphism of the object of degree `x` is the
scalar `t(x) b(x, -x)`. -/
theorem scalar_isoHom_twistPivotal (t : G → Rˣ) (ht : IsTwist (autOfUnits (b := b) t))
    (x : Pointed b) :
    scalar (isoHom (twistPivotal (autOfUnits t) ht) x) = t x.deg * b.toFun x.deg (-x.deg) := by
  rw [isoHom_twistPivotal, scalar_comp, scalar_autOfUnits_hom_app]
  exact congrArg _ (scalar_drinfeldMorphism x)

/-- When the quadratic form `θ_x = b(x, x)` is a twist, its pivotal structure is the trivial
one: every pivotal isomorphism is the scalar `1`. -/
theorem scalar_isoHom_twistPivotal_quadratic (b : Bicharacter G R)
    (ht : IsTwist (autOfUnits (b := b) fun x => b.toFun x x)) (x : Pointed b) :
    scalar (isoHom (twistPivotal (autOfUnits fun x => b.toFun x x) ht) x) = 1 := by
  rw [scalar_isoHom_twistPivotal, ← Units.val_mul, ← b.map_add_right, add_neg_cancel,
    Bicharacter.zero_right, Units.val_one]

end PointedModel

/-! ### The example `b(x, y) = 2^(xy)` on `ℤ/3` with values in `(ℤ/7)ˣ` -/

section Example

/-- The unit `2` of `ℤ/7`, a primitive cube root of unity. -/
def two : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- The bicharacter `b(x, y) = 2^(xy)` on `ℤ/3` with values in `(ℤ/7)ˣ`. -/
def b37 : Bicharacter (ZMod 3) (ZMod 7) where
  toFun x y := two ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The object of degree `x` of the example category. -/
def ob (x : ZMod 3) : Pointed b37 := ⟨x⟩

/-- The twist of the quadratic form: `θ_x = b(x, x)`. -/
def qTwist : 𝟭 (Pointed b37) ≅ 𝟭 (Pointed b37) := autOfUnits fun x => b37.toFun x x

/-- The twist of the quadratic form multiplied by the character `x ↦ 2^x`. -/
def chiTwist : 𝟭 (Pointed b37) ≅ 𝟭 (Pointed b37) :=
  autOfUnits fun x => b37.toFun x x * two ^ x.val

/-- The quadratic form of the example bicharacter is a ribbon structure. -/
theorem isRibbon_qTwist : IsRibbon qTwist := by
  refine ⟨fun X Y => hom_ext ?_, fun X => hom_ext ?_⟩
  · obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    revert x y
    decide
  · obtain ⟨x⟩ := X
    revert x
    decide

/-- The quadratic form times the character is a twist. -/
theorem isTwist_chiTwist : IsTwist chiTwist := fun X Y => hom_ext (by
  obtain ⟨x⟩ := X
  obtain ⟨y⟩ := Y
  revert x y
  decide)

/-- The quadratic form times the character is not a ribbon structure. -/
theorem not_isRibbon_chiTwist : ¬ IsRibbon chiTwist := by
  intro h
  have := congrArg scalar (h.2 (ob 1))
  revert this
  decide

/-- The pivotal isomorphisms of the second twist, at the objects of degrees `0`, `1`, `2`, are
the values `1`, `2`, `4` of the character. -/
theorem scalar_isoHom_chiTwist :
    scalar (isoHom (twistPivotal chiTwist isTwist_chiTwist) (ob 0)) = 1 ∧
      scalar (isoHom (twistPivotal chiTwist isTwist_chiTwist) (ob 1)) = 2 ∧
      scalar (isoHom (twistPivotal chiTwist isTwist_chiTwist) (ob 2)) = 4 := by
  decide

/-- The dimensions for the second twist: `1`, `4`, `2`. -/
theorem scalar_dimOf_chiTwist :
    scalar (dimOf (twistPivotal chiTwist isTwist_chiTwist) (ob 0)) = 1 ∧
      scalar (dimOf (twistPivotal chiTwist isTwist_chiTwist) (ob 1)) = 4 ∧
      scalar (dimOf (twistPivotal chiTwist isTwist_chiTwist) (ob 2)) = 2 := by
  decide

/-- The traces of the scalar `3` at the object of degree `1` for the second twist: on the left
`4 · 3 = 5`, on the right `2 · 3 = 6`. -/
theorem scalar_traceOf_three_chiTwist :
    scalar (leftTraceOf (twistPivotal chiTwist isTwist_chiTwist)
        (ofScalar 3 rfl : ob 1 ⟶ ob 1)) = 5 ∧
      scalar (rightTraceOf (twistPivotal chiTwist isTwist_chiTwist)
        (ofScalar 3 rfl : ob 1 ⟶ ob 1)) = 6 := by
  decide

/-- The pivotal structure of a twist that is not a ribbon structure need not be spherical. -/
theorem not_isSphericalOf_twistPivotal_chiTwist :
    ¬ IsSphericalOf (twistPivotal chiTwist isTwist_chiTwist) := by
  intro h
  have := congrArg scalar (@IsSpherical.leftTrace_eq_rightTrace _ _ _ _
    (twistPivotal chiTwist isTwist_chiTwist) h (ob 1) (𝟙 _))
  revert this
  decide

/-- The dimensions for the quadratic twist, a ribbon structure, are `1`, `1`, `1`. -/
theorem scalar_dimOf_qTwist :
    scalar (dimOf (twistPivotal qTwist isRibbon_qTwist.1) (ob 0)) = 1 ∧
      scalar (dimOf (twistPivotal qTwist isRibbon_qTwist.1) (ob 1)) = 1 ∧
      scalar (dimOf (twistPivotal qTwist isRibbon_qTwist.1) (ob 2)) = 1 := by
  decide

/-- The trivial automorphism is not a twist of the example category, whose braiding is not
symmetric. -/
theorem not_isTwist_refl : ¬ IsTwist (Iso.refl (𝟭 (Pointed b37))) := by
  intro h
  have := congrArg scalar (h (ob 1) (ob 1))
  revert this
  decide

/-- In the example no twist has the Drinfeld morphisms alone as the pivotal isomorphisms of
its pivotal structure. -/
theorem not_exists_isoHom_twistPivotal_eq_drinfeldMorphism :
    ¬ ∃ (θ : 𝟭 (Pointed b37) ≅ 𝟭 (Pointed b37)) (h : IsTwist θ),
      ∀ x : Pointed b37, isoHom (twistPivotal θ h) x = drinfeldMorphism x := by
  rintro ⟨θ, h, hθ⟩
  have h₁ : θ = Iso.refl _ := by
    refine Iso.ext (NatTrans.ext (funext fun x => ?_))
    exact (cancel_mono (drinfeldMorphism x)).1 ((hθ x).trans (Category.id_comp _).symm)
  exact not_isTwist_refl (h₁ ▸ h)

end Example

end TwistPivotalSanity

end TensorCat
