import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Group
import Canon.CategoryTheory.Monoidal.Fusion.Extension.Obstruction
import Mathlib.Data.ZMod.Basic


open CategoryTheory MonoidalCategory Functor.LaxMonoidal groupCohomology

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.Extension.Obstruction


section Outer

variable (A : Type) [CommGroup A]

instance discrete_hom_subsingleton (X Y : Discrete A) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl⟩

omit [CommGroup A] in
variable {A} in
theorem discrete_eq_of_hom {X Y : Discrete A} (f : X ⟶ Y) : X = Y :=
  Discrete.ext (Discrete.eq_of_hom f)

omit [CommGroup A] in
variable {A} in
theorem discrete_eq_of_toSkeleton {X Y : Discrete A} (h : toSkeleton X = toSkeleton Y) : X = Y :=
  (Quotient.exact h).elim fun e => discrete_eq_of_hom e.hom

instance center_hom_subsingleton (X Y : Center (Discrete A)) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => Center.ext f g (Subsingleton.elim _ _)⟩

def central (X : Discrete A) : Center (Discrete A) :=
  ⟨X, { β := fun U => eqToIso (Discrete.ext (mul_comm X.as U.as))
        monoidal := fun _ _ => Subsingleton.elim _ _
        naturality := fun _ => Subsingleton.elim _ _ }⟩

variable {A} in
def centerIsoOfEq {X Y : Center (Discrete A)} (h : X.1 = Y.1) : X ≅ Y where
  hom := { f := eqToHom h, comm := fun _ => Subsingleton.elim _ _ }
  inv := { f := eqToHom h.symm, comm := fun _ => Subsingleton.elim _ _ }
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

noncomputable def forgetClass : Skeleton (Center (Discrete A)) →* Skeleton (Discrete A) :=
  Skeleton.monoidHom (Center.forget (Discrete A))

variable {A} in
theorem forgetClass_toSkeleton (Z : Center (Discrete A)) :
    forgetClass A (toSkeleton Z) = toSkeleton Z.1 :=
  Functor.mapSkeleton_obj_toSkeleton _ _

variable {A} in
theorem forgetClass_apply (z : Skeleton (Center (Discrete A))) :
    forgetClass A z = toSkeleton ((fromSkeleton _).obj z).1 := by
  conv_lhs => rw [← toSkeleton_fromSkeleton_obj z]
  exact forgetClass_toSkeleton _

theorem forgetClass_bijective : Function.Bijective (forgetClass A) := by
  refine ⟨fun z w h => ?_, fun u => ⟨toSkeleton (central A ((fromSkeleton _).obj u)), ?_⟩⟩
  · rw [forgetClass_apply, forgetClass_apply] at h
    rw [← toSkeleton_fromSkeleton_obj z, ← toSkeleton_fromSkeleton_obj w]
    exact congr_toSkeleton_of_iso (centerIsoOfEq (discrete_eq_of_toSkeleton h))
  · rw [forgetClass_toSkeleton]
    exact toSkeleton_fromSkeleton_obj u

noncomputable def invEquiv : Center.InvGroup (Discrete A) ≃* (Skeleton (Discrete A))ˣ :=
  Units.mapEquiv (MulEquiv.ofBijective (forgetClass A) (forgetClass_bijective A))

variable {A} in
theorem invEquiv_val (z : Center.InvGroup (Discrete A)) :
    (invEquiv A z).val = toSkeleton (Center.InvGroup.centralRep (Discrete A) z).1 :=
  forgetClass_apply z.val

variable {A} in
theorem inducedAut_val (x : TensorAut (Discrete A)) (u : (Skeleton (Discrete A))ˣ) :
    (TensorAut.inducedAut (Discrete A) x u).val =
      toSkeleton ((TensorAut.rep (Discrete A) x).obj ((fromSkeleton _).obj u.val)) :=
  (congrArg _ (toSkeleton_fromSkeleton_obj u.val).symm).trans
    (Functor.mapSkeleton_obj_toSkeleton _ _)

noncomputable def tensorAutAction :
    TensorAut (Discrete A) →* MulAut (Center.InvGroup (Discrete A)) where
  toFun x := ((invEquiv A).trans (TensorAut.inducedAut (Discrete A) x)).trans (invEquiv A).symm
  map_one' := MulEquiv.ext fun z => by simp
  map_mul' x y := MulEquiv.ext fun z => by simp [MulAut.mul_apply]

theorem inner_le_ker :
    Subgroup.normalClosure (innerTensorAut (Discrete A)) ≤ (tensorAutAction A).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨F, V, hx, ⟨c⟩⟩
  have hF (X : Discrete A) : (TensorAut.rep (Discrete A) x).obj X = X := by
    have e : (fromSkeleton _).obj x.val ≅ F :=
      (fromSkeleton _).mapIso (eqToIso hx.symm) ≪≫ fromSkeletonToSkeletonIso F
    have h₁ := discrete_eq_of_hom (((ObjectProperty.ι _).map e.hom).hom.app X)
    have h₂ := Discrete.eq_of_hom (c.iso.hom.app X)
    refine h₁.trans (Discrete.ext ?_)
    change V.as * X.as = (F.obj.toFunctor.obj X).as * V.as at h₂
    exact (mul_right_cancel (h₂.symm.trans (mul_comm _ _))).trans rfl
  have h : TensorAut.inducedAut (Discrete A) x = 1 := MulEquiv.ext fun u => Units.ext (by
    rw [inducedAut_val, hF, toSkeleton_fromSkeleton_obj]; rfl)
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  exact MulEquiv.ext fun z => by simp [tensorAutAction, h]

noncomputable def outerAction : Center.OuterAction (Discrete A) where
  act := QuotientGroup.lift _ (tensorAutAction A) (inner_le_ker A)
  iso F z := eqToIso (discrete_eq_of_toSkeleton (by
    rw [← invEquiv_val]
    change (invEquiv A ((invEquiv A).symm (TensorAut.inducedAut _ F (invEquiv A z)))).val = _
    rw [MulEquiv.apply_symm_apply, inducedAut_val]
    congr 2
    exact discrete_eq_of_toSkeleton ((toSkeleton_fromSkeleton_obj _).trans (invEquiv_val z))))
  braiding _ _ _ := Subsingleton.elim _ _

end Outer


section Split

variable {D : Type*} [Category D] [MonoidalCategory D]

variable (D) in
def unitConjugationIso : (𝟭 D).ConjugationIso (𝟙_ D) where
  exists_inverse := ⟨𝟙_ D, ⟨λ_ _⟩, ⟨λ_ _⟩⟩
  iso := NatIso.ofComponents (fun X => λ_ X ≪≫ (ρ_ X).symm) (fun f => by simp)
  iso_hom_tensor := fun X Y => by
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
      Functor.LaxMonoidal.id_μ, Functor.id_obj, id_whiskerRight, Category.comp_id]
    monoidal
  iso_hom_unit := by
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
      Functor.LaxMonoidal.id_ε, Functor.id_obj, id_whiskerRight, Category.comp_id]
    monoidal

noncomputable def repMulIso (x y : TensorAut D) :
    TensorAut.rep D x ⊗ TensorAut.rep D y ≅ TensorAut.rep D (x * y) :=
  (ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso
    ((fromSkeleton _).obj x.val ⊗ (fromSkeleton _).obj y.val)).symm

end Split


section Model

variable (A : Type) [CommGroup A]

abbrev inversion : LaxMonoidalFunctor (Discrete A) (Discrete A) :=
  LaxMonoidalFunctor.of (Discrete.monoidalFunctor (invMonoidHom : A →* A))

def inversionStrong : (LaxMonoidalFunctor.isStrong (Discrete A)).FullSubcategory :=
  ⟨inversion A, ⟨inferInstance, fun _ _ => inferInstance⟩⟩

def inversionSqIso : inversionStrong A ⊗ inversionStrong A ≅ 𝟙_ _ :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (LaxMonoidalFunctor.isoOfComponents
      (fun X => eqToIso (Discrete.ext (inv_inv X.as)))
      (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (fun _ _ => Subsingleton.elim _ _))

theorem inversionClass_mul_self :
    toSkeleton (inversionStrong A) * toSkeleton (inversionStrong A) = 1 :=
  (Skeleton.toSkeleton_tensorObj _ _).symm.trans
    (congr_toSkeleton_of_iso (inversionSqIso A))

noncomputable def inversionAut : TensorAut (Discrete A) :=
  ⟨toSkeleton (inversionStrong A), toSkeleton (inversionStrong A),
    inversionClass_mul_self A, inversionClass_mul_self A⟩

theorem inversionAut_mul_self : inversionAut A * inversionAut A = 1 :=
  Units.ext (inversionClass_mul_self A)

theorem zmod_two_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g; decide

noncomputable def inversionHom : Multiplicative (ZMod 2) →* TensorAut (Discrete A) where
  toFun g := if g = 1 then 1 else inversionAut A
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases zmod_two_cases g with rfl | rfl <;> rcases zmod_two_cases h with rfl | rfl <;>
      simp [inversionAut_mul_self, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide,
        show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide]

abbrev Cyclic3 : Type := Discrete (Multiplicative (ZMod 3))






noncomputable def cyclicOuterAction : Center.OuterAction Cyclic3 :=
  outerAction _

theorem extensionObstruction_one {G N : Type*} [Group G] [Group N] (φ : G → MulAut N) :
    extensionObstruction φ (fun _ _ => 1) = 1 := by
  funext x
  simp [extensionObstruction]

theorem mulAutCoboundary_three_one {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M) :
    mulAutCoboundary σ 3 1 = 1 := by
  funext g
  simp [mulAutCoboundary]

def simpleUnit (a : A) : (Skeleton (Discrete A))ˣ where
  val := toSkeleton ⟨a⟩
  inv := toSkeleton ⟨a⁻¹⟩
  val_inv := (Skeleton.toSkeleton_tensorObj (C := Discrete A) ⟨a⟩ ⟨a⁻¹⟩).symm.trans
    (congrArg toSkeleton (Discrete.ext (mul_inv_cancel a)))
  inv_val := (Skeleton.toSkeleton_tensorObj (C := Discrete A) ⟨a⁻¹⟩ ⟨a⟩).symm.trans
    (congrArg toSkeleton (Discrete.ext (inv_mul_cancel a)))

theorem rep_inversionAut_obj (X : Discrete A) :
    (TensorAut.rep (Discrete A) (inversionAut A)).obj X = ⟨X.as⁻¹⟩ :=
  discrete_eq_of_hom
    (((ObjectProperty.ι _).map (fromSkeletonToSkeletonIso (inversionStrong A)).hom).hom.app X)

theorem symmetricDatum_c_ne_one :
    TensorAut.toOuter Cyclic3
      (inversionHom (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) ≠ 1 := by
  intro h
  have hψ : inversionHom (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) =
      inversionAut _ := by
    rw [inversionHom, MonoidHom.coe_mk, OneHom.coe_mk, if_neg (by decide)]
  have h' : TensorAut.toOuter Cyclic3 (inversionAut _) = 1 := by
    rw [← hψ]
    exact h
  have h1 : tensorAutAction _ (inversionAut (Multiplicative (ZMod 3))) = 1 := by
    have := congrArg (outerAction (Multiplicative (ZMod 3))).act h'
    simpa only [outerAction, TensorAut.toOuter, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
      map_one] using this
  set a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have h2 := congrArg
    (fun f => invEquiv _ (f ((invEquiv _).symm (simpleUnit _ a)))) h1
  simp only [tensorAutAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, MulAut.one_apply] at h2
  have h3 := congrArg Units.val h2
  rw [inducedAut_val, rep_inversionAut_obj] at h3
  have hY : (fromSkeleton (Discrete (Multiplicative (ZMod 3)))).obj (simpleUnit _ a).val = ⟨a⟩ :=
    discrete_eq_of_toSkeleton (toSkeleton_fromSkeleton_obj _)
  rw [hY] at h3
  have h4 := congrArg Discrete.as (discrete_eq_of_toSkeleton h3)
  exact absurd h4 (by decide)

end Model

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.Extension.Obstruction
