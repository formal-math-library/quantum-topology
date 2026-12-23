import Canon.RepresentationTheory.GeometricLanglands.LocSys
import Canon.RepresentationTheory.GeometricLanglands.LocSys.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys

/-- Nondegeneracy: `D(2) ≠ Spec ℤ`, since `ȷ^*(ℤ/2) = ℤ[1/2] ⊗_ℤ ℤ/2 = 0` (`ℤ/2` is supported at
the closed point `(2)`).
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
theorem restrict_zmod_two :
    Subsingleton (OpenRestriction.awayTwo.restrict (ModuleCat.of ℤ (ZMod 2))) := by
  have h2 (x : OpenRestriction.awayTwo.restrict (ModuleCat.of ℤ (ZMod 2))) : x + x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => exact add_zero _
    | tmul s m =>
      have hm : m + m = 0 := by
        revert m; decide
      exact (TensorProduct.tmul_add s m m).symm.trans (hm ▸ TensorProduct.tmul_zero _ s)
    | add x y hx hy =>
      exact (add_add_add_comm x y x y).trans (hx ▸ hy ▸ add_zero _)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : (IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ) *
      algebraMap ℤ (Localization.Away (2 : ℤ)) 2) • x = x := by
    rw [mul_comm, IsLocalization.Away.mul_invSelf, one_smul]
  rw [← hx, mul_smul, map_ofNat, two_smul, h2, smul_zero]

section MapMod

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (A M : C) [MonObj A] [ModObj A M]

/-- A monoidal functor carries an `A`-module `M` to an `F A`-module `F M`, with action
`F A ⊗ F M ⟶ F (A ⊗ M) ⟶ F M`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
abbrev modObjMap : letI := F.monObjObj A; ModObj (F.obj A) (F.obj M) :=
  letI := F.monObjObj A
  { smul := Functor.LaxMonoidal.μ F A M ≫ F.map (ModObj.smul (M := A) (X := M))
    one_smul := by
      have h : η[A] ▷ M ≫ ModObj.smul (M := A) (X := M) = (λ_ M).hom := by
        simp
      change (Functor.LaxMonoidal.ε F ≫ F.map η[A]) ▷ F.obj M ≫
        Functor.LaxMonoidal.μ F A M ≫ F.map (ModObj.smul (M := A) (X := M)) = (λ_ (F.obj M)).hom
      simp only [comp_whiskerRight, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, h,
        Functor.LaxMonoidal.left_unitality]
    mul_smul := by
      have h : μ[A] ▷ M ≫ ModObj.smul (M := A) (X := M) =
          (α_ A A M).hom ≫ A ◁ ModObj.smul (M := A) (X := M) ≫ ModObj.smul (M := A) (X := M) := by
        simp
      change (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ▷ F.obj M ≫
          Functor.LaxMonoidal.μ F A M ≫ F.map (ModObj.smul (M := A) (X := M)) =
        (α_ (F.obj A) (F.obj A) (F.obj M)).hom ≫ F.obj A ◁ (Functor.LaxMonoidal.μ F A M ≫
          F.map (ModObj.smul (M := A) (X := M))) ≫ Functor.LaxMonoidal.μ F A M ≫
          F.map (ModObj.smul (M := A) (X := M))
      simp only [comp_whiskerRight, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
        MonoidalCategory.whiskerLeft_comp, ← F.map_comp, h]
      simp only [F.map_comp, Functor.LaxMonoidal.associativity_assoc] }

/-- A monoidal functor carries `A`-linear maps to `F A`-linear maps.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem isModHom_map {N : C} [ModObj A N] (g : M ⟶ N) [IsModHom A g] :
    letI := F.monObjObj A
    letI := modObjMap F A M
    letI := modObjMap F A N
    IsModHom (F.obj A) (F.map g) :=
  letI := F.monObjObj A
  letI := modObjMap F A M
  letI := modObjMap F A N
  { smul_hom := by
      change (Functor.LaxMonoidal.μ F A M ≫ F.map (ModObj.smul (M := A) (X := M))) ≫ F.map g =
        F.obj A ◁ F.map g ≫ Functor.LaxMonoidal.μ F A N ≫ F.map (ModObj.smul (M := A) (X := N))
      have h : ModObj.smul (M := A) (X := M) ≫ g = A ◁ g ≫ ModObj.smul (M := A) (X := N) := by
        simp
      rw [Category.assoc, ← F.map_comp, h, F.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc] }

end MapMod

section Restriction

open AlgebraicGeometry Limits

attribute [local instance] Over.grpObjMkPullbackSnd Functor.monObjObj

attribute [local simp] pullback.lift_fst pullback.lift_fst_assoc pullback.lift_snd
  pullback.lift_snd_assoc

variable {X S U G : Scheme.{u}} (p : X ⟶ S) (j : U ⟶ X) (f : G ⟶ S) [GrpObj (Over.mk f)]

/-- `inv (B ×_B A → A) ≫ (B ×_B A → B) = g`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem inv_snd_fst_id {A B : Scheme.{u}} (g : A ⟶ B) :
    inv (pullback.snd (𝟙 B) g) ≫ pullback.fst (𝟙 B) g = g := by
  rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]

/-- `Over.μ_pullback_left_fst_fst'`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_fst {T Y Z : Scheme.{u}} (q : T ⟶ S) (g₁ : Y ⟶ S) (g₂ : Z ⟶ S) :
    (Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk g₁) (Over.mk g₂)).left ≫
      pullback.fst (pullback.fst g₁ g₂ ≫ g₁) q ≫ pullback.fst g₁ g₂ =
        pullback.fst _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_fst' g₁ g₂

/-- `Over.μ_pullback_left_fst_snd'`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_snd {T Y Z : Scheme.{u}} (q : T ⟶ S) (g₁ : Y ⟶ S) (g₂ : Z ⟶ S) :
    (Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk g₁) (Over.mk g₂)).left ≫
      pullback.fst (pullback.fst g₁ g₂ ≫ g₁) q ≫ pullback.snd g₁ g₂ =
        pullback.snd _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_snd' g₁ g₂

/-- `Over.μ_pullback_left_snd'`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_snd {T Y Z : Scheme.{u}} (q : T ⟶ S) (g₁ : Y ⟶ S) (g₂ : Z ⟶ S) :
    (Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk g₁) (Over.mk g₂)).left ≫
      pullback.snd (pullback.fst g₁ g₂ ≫ g₁) q = pullback.snd _ _ ≫ pullback.snd _ _ :=
  Over.μ_pullback_left_snd' g₁ g₂

/-- The unit of the pulled-back group `G ×_S Y → Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem one_pullbackSnd {Y : Scheme.{u}} (q : Y ⟶ S) :
    η[Over.mk (pullback.snd f q)] =
      Functor.LaxMonoidal.ε (Over.pullback q) ≫ (Over.pullback q).map η[Over.mk f] := rfl

/-- The multiplication of the pulled-back group `G ×_S Y → Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem mul_pullbackSnd {Y : Scheme.{u}} (q : Y ⟶ S) :
    μ[Over.mk (pullback.snd f q)] = Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk f)
      (Over.mk f) ≫ (Over.pullback q).map μ[Over.mk f] := rfl

/-- The unit of the image `(G ×_S X) ×_X U` of a group under `Over.pullback j`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem one_pullbackObj (A : Over X) [MonObj A] :
    η[(Over.pullback j).obj A] =
      Functor.LaxMonoidal.ε (Over.pullback j) ≫ (Over.pullback j).map η[A] := rfl

/-- The multiplication of the image of a group under `Over.pullback j`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem mul_pullbackObj (A : Over X) [MonObj A] :
    μ[(Over.pullback j).obj A] =
      Functor.LaxMonoidal.μ (Over.pullback j) A A ≫ (Over.pullback j).map μ[A] := rfl

/-- The comparison `G ×_S U ⟶ (G ×_S X) ×_X U` of group schemes over `U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def groupComparison :
    Over.mk (pullback.snd f (j ≫ p)) ⟶ (Over.pullback j).obj (Over.mk (pullback.snd f p)) :=
  Over.homMk (pullback.lift (pullback.map f (j ≫ p) f p (𝟙 G) j (𝟙 S) (by simp) (by simp))
    (pullback.snd f (j ≫ p)) (pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)

omit [GrpObj (Over.mk f)] in
/-- The underlying map of `groupComparison`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[simp]
theorem groupComparison_left_eq : (groupComparison p j f).left =
    pullback.lift (pullback.map f (j ≫ p) f p (𝟙 G) j (𝟙 S) (by simp) (by simp))
      (pullback.snd f (j ≫ p)) (pullback.lift_snd _ _ _) := rfl

omit [GrpObj (Over.mk f)] in
/-- `groupComparison` is the inverse of `pullbackLeftPullbackSndIso`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem groupComparison_left :
    (groupComparison p j f).left = (pullbackLeftPullbackSndIso f p j).inv := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp
    · simp
  · simp

instance : IsIso (groupComparison p j f) := by
  have : IsIso ((Over.forget U).map (groupComparison p j f)) := by
    change IsIso (groupComparison p j f).left
    rw [groupComparison_left]; infer_instance
  exact isIso_of_reflects_iso _ (Over.forget U)

omit [GrpObj (Over.mk f)] in
/-- First component of `groupComparison ⊗ groupComparison`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem tensor_groupComparison_fst :
    (groupComparison p j f ⊗ₘ groupComparison p j f).left ≫
      pullback.fst (pullback.snd (pullback.snd f p) j) (pullback.snd (pullback.snd f p) j) =
    pullback.fst (pullback.snd f (j ≫ p)) (pullback.snd f (j ≫ p)) ≫
      (groupComparison p j f).left :=
  limit.lift_π _ _

omit [GrpObj (Over.mk f)] in
/-- Second component of `groupComparison ⊗ groupComparison`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem tensor_groupComparison_snd :
    (groupComparison p j f ⊗ₘ groupComparison p j f).left ≫
      pullback.snd (pullback.snd (pullback.snd f p) j) (pullback.snd (pullback.snd f p) j) =
    pullback.snd (pullback.snd f (j ≫ p)) (pullback.snd f (j ≫ p)) ≫
      (groupComparison p j f).left :=
  limit.lift_π _ _

omit [GrpObj (Over.mk f)] in
/-- First component of `groupComparison ▷ Q|_U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem whisker_groupComparison_fst (Q : Over X) :
    (groupComparison p j f ▷ (Over.pullback j).obj Q).left ≫
      pullback.fst (pullback.snd (pullback.snd f p) j) (pullback.snd Q.hom j) =
    pullback.fst (pullback.snd f (j ≫ p)) (pullback.snd Q.hom j) ≫ (groupComparison p j f).left :=
  limit.lift_π _ _

omit [GrpObj (Over.mk f)] in
/-- Second component of `groupComparison ▷ Q|_U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem whisker_groupComparison_snd (Q : Over X) :
    (groupComparison p j f ▷ (Over.pullback j).obj Q).left ≫
      pullback.snd (pullback.snd (pullback.snd f p) j) (pullback.snd Q.hom j) =
    pullback.snd (pullback.snd f (j ≫ p)) (pullback.snd Q.hom j) :=
  (limit.lift_π _ _).trans (Category.comp_id _)

instance : IsMonHom (groupComparison p j f) where
  one_hom := by
    rw [one_pullbackSnd, one_pullbackObj, one_pullbackSnd]
    ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [groupComparison]
      · simp [groupComparison]
    · simp [groupComparison]
  mul_hom := by
    rw [mul_pullbackSnd, mul_pullbackObj, mul_pullbackSnd]
    have key : (Functor.LaxMonoidal.μ (Over.pullback (j ≫ p)) (Over.mk f) (Over.mk f)).left ≫
        pullback.fst (pullback.fst f f ≫ f) (j ≫ p) =
        (groupComparison p j f ⊗ₘ groupComparison p j f).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback j) (Over.mk (pullback.snd f p))
          (Over.mk (pullback.snd f p))).left ≫
        pullback.fst (pullback.fst (pullback.snd f p) (pullback.snd f p) ≫ pullback.snd f p) j ≫
        (Functor.LaxMonoidal.μ (Over.pullback p) (Over.mk f) (Over.mk f)).left ≫
        pullback.fst (pullback.fst f f ≫ f) p := by
      apply pullback.hom_ext
      · simp
      · simp
    ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [reassoc_of% key]
      · simp
    · simp

/-- `Over.μ_pullback_left_fst_fst` at `Over.mk g`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_fst_mk {T Y : Scheme.{u}} (q : T ⟶ X) (g : Y ⟶ X) (R' : Over X) :
    (Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk g) R').left ≫
      pullback.fst (pullback.fst g R'.hom ≫ g) q ≫ pullback.fst g R'.hom =
        pullback.fst _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_fst _ _

/-- `Over.μ_pullback_left_fst_snd` at `Over.mk g`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_snd_mk {T Y : Scheme.{u}} (q : T ⟶ X) (g : Y ⟶ X) (R' : Over X) :
    (Functor.LaxMonoidal.μ (Over.pullback q) (Over.mk g) R').left ≫
      pullback.fst (pullback.fst g R'.hom ≫ g) q ≫ pullback.snd g R'.hom =
        pullback.snd _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_snd _ _

/-- `Over.μ_pullback_left_fst_fst`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_fst' {T : Scheme.{u}} (q : T ⟶ X) (R R' : Over X) :
    (Functor.LaxMonoidal.μ (Over.pullback q) R R').left ≫
      pullback.fst (R ⊗ R').hom q ≫ pullback.fst R.hom R'.hom =
        pullback.fst _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_fst R R'

/-- `Over.μ_pullback_left_fst_snd`, reassociated.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
@[reassoc (attr := simp)]
theorem μ_pullback_fst_snd' {T : Scheme.{u}} (q : T ⟶ X) (R R' : Over X) :
    (Functor.LaxMonoidal.μ (Over.pullback q) R R').left ≫
      pullback.fst (R ⊗ R').hom q ≫ pullback.snd R.hom R'.hom =
        pullback.snd _ _ ≫ pullback.fst _ _ :=
  Over.μ_pullback_left_fst_snd R R'

/-- The base `(X ×_S T) ×_X U ≅ U ×_S T` of the restricted torsor.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def baseIso (T : Over S) :
    (Over.pullback j).obj ((Over.pullback p).obj T) ≅ (Over.pullback (j ≫ p)).obj T :=
  Over.isoMk (pullbackLeftPullbackSndIso T.hom p j) (pullbackLeftPullbackSndIso_hom_snd _ _ _)

instance (T : Over S) : IsIso (baseIso p j T).hom.left :=
  inferInstanceAs (IsIso ((Over.forget _).map (baseIso p j T).hom))

/-- The image of `Over.pullback j` of a map `(Over.pullback p).map g`, over `baseIso`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem baseIso_naturality {T T' : Over S} (g : T ⟶ T') :
    (Over.pullback j).map ((Over.pullback p).map g) ≫ (baseIso p j T').hom =
      (baseIso p j T).hom ≫ (Over.pullback (j ≫ p)).map g := by
  ext
  apply pullback.hom_ext
  · simp [baseIso, pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_fst]
  · simp [baseIso, pullbackLeftPullbackSndIso_hom_snd]

/-- `baseIso` followed by `U ×_S T → X ×_S T` is the first projection.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem baseIso_map (T : Over S) :
    (baseIso p j T).hom.left ≫ pullback.map T.hom (j ≫ p) T.hom p (𝟙 _) j (𝟙 S)
      (by simp) (by simp) = pullback.fst _ _ := by
  apply pullback.hom_ext
  · simp [baseIso]
  · simp [baseIso, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.condition]

section Torsor

variable {T : Over S} (P : Scheme.Torsor (Over.mk (pullback.snd f p)) ((Over.pullback p).obj T))

/-- `P ×_X U → P` lies over `(X ×_S T) ×_X U → X ×_S T` by a cartesian square.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
theorem isPullback_pullback_map_proj :
    IsPullback (pullback.fst P.tot.hom j) ((Over.pullback j).map P.proj).left P.proj.left
      (pullback.fst ((Over.pullback p).obj T).hom j) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ j) (v₂₂ := ((Over.pullback p).obj T).hom) ?_
    (by simp) (IsPullback.of_hasPullback _ _)
  have e1 : ((Over.pullback j).map P.proj).left ≫ pullback.snd _ j = pullback.snd P.tot.hom j := by
    simp
  rw [e1, Over.w P.proj]
  exact IsPullback.of_hasPullback _ _

attribute [local instance] modObjMap

/-- The restriction `P|_{U ×_S T}` of a `G ×_S X`-torsor to a `G ×_S U`-torsor.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def torsorRestrict : Scheme.Torsor (Over.mk (pullback.snd f (j ≫ p)))
    ((Over.pullback (j ≫ p)).obj T) where
  tot := (Over.pullback j).obj P.tot
  modObj := Mod.scalarRestriction (groupComparison p j f) _
  proj := (Over.pullback j).map P.proj ≫ (baseIso p j T).hom
  smul_proj := by
    change (groupComparison p j f ▷ _ ≫ Functor.LaxMonoidal.μ (Over.pullback j) _ P.tot ≫
      (Over.pullback j).map (ModObj.smul (M := Over.mk (pullback.snd f p)) (X := P.tot))) ≫ _ = _
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, P.smul_proj, Functor.map_comp_assoc,
      Functor.Monoidal.μ_snd_assoc, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  isIso_act := by
    have := P.isIso_act
    have h : IsIso (groupComparison p j f ▷ (Over.pullback j).obj P.tot ≫
        Functor.LaxMonoidal.μ (Over.pullback j) _ P.tot ≫
        (Over.pullback j).map (pullback.lift _ _ P.smul_proj) ≫
        (PreservesPullback.iso (Over.pullback j) P.proj P.proj).hom ≫
        pullback.map _ _ ((Over.pullback j).map P.proj ≫ (baseIso p j T).hom)
          ((Over.pullback j).map P.proj ≫ (baseIso p j T).hom) (𝟙 _) (𝟙 _)
          (baseIso p j T).hom (by simp) (by simp)) := inferInstance
    convert h using 1
    · rfl
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp only [Category.assoc, pullback.map, pullback.lift_fst, Category.comp_id,
        PreservesPullback.iso_hom_fst]
      rw [← Functor.map_comp, pullback.lift_fst]
      rfl
    · rw [pullback.lift_snd]
      simp only [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id,
        PreservesPullback.iso_hom_snd]
      rw [← Functor.map_comp, pullback.lift_snd, Functor.Monoidal.μ_snd,
        CartesianMonoidalCategory.whiskerRight_snd]
  flat := by
    rw [Over.comp_left]
    have := MorphismProperty.of_isPullback (P := @Flat) (isPullback_pullback_map_proj p j f P)
      P.flat
    infer_instance
  surjective := by
    rw [Over.comp_left]
    have := MorphismProperty.of_isPullback (P := @Surjective) (isPullback_pullback_map_proj p j f P)
      P.surjective
    infer_instance
  locallyOfFinitePresentation := by
    rw [Over.comp_left]
    have := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (isPullback_pullback_map_proj p j f P) P.locallyOfFinitePresentation
    infer_instance

end Torsor

attribute [local instance] modObjMap

/-- `Bun_G(X) ⥤ Bun_G(U)`, `(T, P) ↦ (T, P ×_X U)`, for `j : U ⟶ X` over `S`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def restrictFunctor : BunG p f ⥤ BunG (j ≫ p) f where
  obj a := ⟨a.base, torsorRestrict p j f a.torsor⟩
  map {a b} g :=
    { base := g.base
      tot := (Over.pullback j).map g.tot
      isModHom := by
        have := isModHom_map (Over.pullback j) (Over.mk (pullback.snd f p)) a.torsor.tot g.tot
        exact Mod.scalarRestriction_hom (groupComparison p j f) ((Over.pullback j).obj a.torsor.tot)
          ((Over.pullback j).obj b.torsor.tot) ((Over.pullback j).map g.tot)
      isPullback := by
        have h1 := Functor.map_isPullback (Over.pullback j) g.isPullback
        have h2 : IsPullback ((Over.pullback j).map ((Over.pullback p).map g.base))
            (baseIso p j a.base).hom (baseIso p j b.base).hom
            ((Over.pullback (j ≫ p)).map g.base) :=
          IsPullback.of_vert_isIso ⟨baseIso_naturality p j g.base⟩
        exact h1.paste_vert h2 }
  map_id a := Bun.Hom.ext rfl ((Over.pullback j).map_id _)
  map_comp g h := Bun.Hom.ext rfl ((Over.pullback j).map_comp _ _)

/-- The restriction `Bun_G(X) → Bun_G(U)` along an open immersion `j : U ⟶ X` over `S`,
`(T, P) ↦ (T, P ×_X U)` with `ι : P ×_X U → P` the first projection.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def bunGRestriction [IsOpenImmersion j] : BunGRestriction p j (j ≫ p) f rfl where
  functor := restrictFunctor p j f
  overBase := Iso.refl _
  «ι» a := pullback.fst a.torsor.tot.hom j
  ι_w a := pullback.condition.symm
  isPullback a := by
    have sq2 : IsPullback (pullback.fst ((Over.pullback p).obj a.base).hom j)
        (baseIso p j a.base).hom.left (𝟙 _)
        (pullback.map a.base.hom (j ≫ p) a.base.hom p (𝟙 _) j (𝟙 S) (by simp) (by simp)) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, baseIso_map]⟩
    have := (isPullback_pullback_map_proj p j f a.torsor).paste_vert sq2
    rw [Category.comp_id] at this
    exact this
  smul_ι a := by
    change (groupComparison p j f ▷ _ ≫ Functor.LaxMonoidal.μ (Over.pullback j) _ a.torsor.tot ≫
      (Over.pullback j).map (ModObj.smul (M := Over.mk (pullback.snd f p))
        (X := a.torsor.tot))).left ≫ pullback.fst a.torsor.tot.hom j = _
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    apply pullback.hom_ext
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      simp
      rfl
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      simp
      rfl
  ι_naturality g := pullback.lift_fst _ _ _

end Restriction

section Model

open AlgebraicGeometry Limits

/-- The multiplicative group `𝔾_m = Spec ℤ[t, t⁻¹]` over `Spec ℤ`, the spectrum of the
group algebra `ℤ[ℤ]`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
abbrev gmToSpecInt : Spec (.of (MonoidAlgebra ℤ (Multiplicative ℤ))) ⟶ Spec (.of ℤ) :=
  ((Spec (.of (MonoidAlgebra ℤ (Multiplicative ℤ)))).asOver (Spec (.of ℤ))).hom

/-- The group structure of `𝔾_m` over `Spec ℤ` (Mathlib's `Spec` of a Hopf algebra).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
instance gmGrpObj : GrpObj (Over.mk gmToSpecInt) :=
  inferInstanceAs (GrpObj ((Spec (.of (MonoidAlgebra ℤ (Multiplicative ℤ)))).asOver (Spec (.of ℤ))))

/-- The affine line `𝔸¹ = Spec ℤ[x] → Spec ℤ`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
abbrev affineLineToSpecInt : Spec (.of (Polynomial ℤ)) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))

/-- The open immersion `𝔾_m = D(x) = Spec ℤ[x, x⁻¹] ↪ 𝔸¹ = Spec ℤ[x]`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
abbrev puncturedLineToLine :
    Spec (.of (Localization.Away (Polynomial.X : Polynomial ℤ))) ⟶ Spec (.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℤ) (Localization.Away Polynomial.X)))

/-- The restriction `Bun_{𝔾_m}(𝔸¹) → Bun_{𝔾_m}(𝔸¹ ∖ 0)` over `Spec ℤ`, along the open immersion
`D(x) ↪ 𝔸¹`: a family `(T, P)` of `𝔾_m`-torsors on `𝔸¹ ×_ℤ T` goes to `(T, P ×_{𝔸¹} D(x))`,
with `ι : P ×_{𝔸¹} D(x) → P` the first projection. The torsor structure is carried along
`Over.pullback` (monoidal, as a right adjoint) and restricted along `𝔾_m ×_ℤ D(x) ≅
(𝔾_m ×_ℤ 𝔸¹) ×_{𝔸¹} D(x)`; flatness, surjectivity and finite presentation of `P ×_{𝔸¹} D(x) →
D(x) ×_ℤ T` are base change.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
def bunGRestriction_gm_affineLine :
    BunGRestriction affineLineToSpecInt puncturedLineToLine
      (puncturedLineToLine ≫ affineLineToSpecInt) gmToSpecInt rfl :=
  bunGRestriction _ _ _

end Model

end RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys
