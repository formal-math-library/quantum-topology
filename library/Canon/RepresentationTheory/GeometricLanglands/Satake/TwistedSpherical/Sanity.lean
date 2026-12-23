import Canon.DerivedGeometry.ClassicalDeRham.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.RepresentationTheory.GeometricLanglands.Satake.TwistedSpherical

/-!
# Tests of the twisted spherical category

* A point `p` of the torsor over the base ring identifies the twisted spherical category with the
  category of the `L⁺G`-equivariant D-modules on `Gr_G` (`nonempty_iso_of_point`).
* The points of the twisted Hecke stack over an algebra `R` are those of `Gr_G(R)`, and the
  isomorphisms from `y` to `z` are the elements `g` of `L⁺G(R)` with `g y = z` (`exists_groupoid`).
* For the trivial group `G` the D-modules on the point are left (`nonempty_iso_trivial`).
* The arc group `L⁺M` acts simply transitively on itself, as on the trivial bundle
  (`isSimplyTransitive_translations`); on a point only the trivial group does
  (`isSimplyTransitive_point_iff`).
-/

namespace AlgebraicGeometry.AffineGrassmannian.TwistedSphericalSanity

universe u

open ComplementaryLemmas CategoryTheory DerivedGeometry HopfAlgebra Simplicial

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Torsors -/

section Torsors

variable (K : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- A functor of groups acts on itself by left translations. -/
def translations : ActedFunctor K where
  space := K ⋙ forget GrpCat
  act R := MulAction.toEndHom (α := K.obj R)
  natural f g h := map_mul (K.map f).hom g h

/-- A functor of groups acts simply transitively on itself. -/
instance isSimplyTransitive_translations : IsSimplyTransitive (translations K) where
  nonempty R := ⟨(1 : K.obj R)⟩
  existsUnique R (p q : K.obj R) :=
    ⟨p * q⁻¹, inv_mul_cancel_right p q, fun _ h => eq_mul_inv_of_mul_eq h⟩

/-- Only the trivial group acts simply transitively on a point. -/
theorem isSimplyTransitive_point_iff :
    IsSimplyTransitive (ActedFunctor.point K) ↔ ∀ R, Subsingleton (K.obj R) := by
  refine ⟨fun h R => ⟨fun g g' => ?_⟩, fun h => ⟨fun _ => ⟨PUnit.unit⟩, fun R _ _ => ?_⟩⟩
  · exact (h.existsUnique R PUnit.unit PUnit.unit).unique rfl rfl
  · exact ⟨1, rfl, fun _ _ => (h R).elim _ _⟩

end Torsors

/-! ### Quotient prestacks -/

section Quotients

variable {G G' : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : ActedFunctor G} {A' : ActedFunctor G'}

theorem basedFunctor_ext {X Y : BasedCategory.{u, u + 1} (CommAlgCat.{u} k)} {F F' : X ⥤ᵇ Y}
    (h : F.toFunctor = F'.toFunctor) : F = F' := by
  obtain ⟨F, hF⟩ := F
  obtain ⟨F', hF'⟩ := F'
  obtain rfl : F = F' := h
  rfl

theorem quotientMapOver_comp (φ : G ⟶ G') (ψ : G' ⟶ G) (t : A.space ⟶ A'.space)
    (s : A'.space ⟶ A.space)
    (ht : ∀ R g x, t.app R (A.act R g x) = A'.act R (φ.app R g) (t.app R x))
    (hs : ∀ R g x, s.app R (A'.act R g x) = A.act R (ψ.app R g) (s.app R x)) (h : φ ≫ ψ = 𝟙 G)
    (h' : t ≫ s = 𝟙 A.space) :
    (ClassicalPrestack.quotientMapOver φ t ht).comp (ClassicalPrestack.quotientMapOver ψ s hs) =
      BasedFunctor.id _ := by
  refine basedFunctor_ext (ActedFunctor.QuotientPoint.functor_ext (A := A) (fun a => ?_)
    (fun _ => HEq.rfl) fun {a b} f => heq_of_eq ?_)
  · exact congrArg (ActedFunctor.QuotientPoint.mk a.base) (ConcreteCategory.congr_hom
      (congrArg (fun f : A.space ⟶ A.space => f.app a.base) h') a.point)
  · exact ConcreteCategory.congr_hom (congrArg (fun f : G ⟶ G => f.app b.base) h) f.elem

/-- Isomorphic actions have isomorphic quotients. -/
theorem nonempty_deRham_iso (φ : G ≅ G') (t : A.space ≅ A'.space)
    (ht : ∀ R g x, t.hom.app R (A.act R g x) = A'.act R (φ.hom.app R g) (t.hom.app R x)) :
    Nonempty ((ClassicalPrestack.quotient A).deRham ≅ (ClassicalPrestack.quotient A').deRham) := by
  have hs (R : CommAlgCat.{u} k) (g : G'.obj R) (x : A'.space.obj R) :
      t.inv.app R (A'.act R g x) = A.act R (φ.inv.app R g) (t.inv.app R x) := by
    have h₁ : t.hom.app R (t.inv.app R x) = x := t.inv_hom_id_app_apply R x
    have h₂ : φ.hom.app R (φ.inv.app R g) = g := φ.inv_hom_id_app_apply R g
    have h₃ := congrArg (t.inv.app R) (ht R (φ.inv.app R g) (t.inv.app R x))
    rw [h₁, h₂] at h₃
    exact h₃.symm.trans (t.hom_inv_id_app_apply R _)
  refine ⟨⟨ClassicalPrestack.deRhamMap (ClassicalPrestack.quotientMapOver φ.hom t.hom ht),
    ClassicalPrestack.deRhamMap (ClassicalPrestack.quotientMapOver φ.inv t.inv hs), ?_, ?_⟩⟩
  · rw [← ClassicalDeRhamSanity.deRhamMap_comp,
      quotientMapOver_comp φ.hom φ.inv t.hom t.inv ht hs φ.hom_inv_id t.hom_inv_id]
    exact ClassicalDeRhamSanity.deRhamMap_id _
  · rw [← ClassicalDeRhamSanity.deRhamMap_comp,
      quotientMapOver_comp φ.inv φ.hom t.inv t.hom hs ht φ.inv_hom_id t.inv_hom_id]
    exact ClassicalDeRhamSanity.deRhamMap_id _

/-- The quotient of a point by the trivial group is the point. -/
theorem nonempty_deRham_iso_point (A : ActedFunctor G) [hG : ∀ R, Subsingleton (G.obj R)]
    [hA : ∀ R, Unique (A.space.obj R)] :
    Nonempty ((ClassicalPrestack.quotient A).deRham ≅ (ClassicalPrestack.base k).deRham) := by
  let F : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient A).toBasedCategory :=
    { obj := fun R : CommAlgCat.{u} k => (⟨R, (hA R).default⟩ : A.QuotientPoint)
      map := fun {R S} f => (⟨f, 1, (hA S).eq_default _⟩ :
        (⟨R, (hA R).default⟩ : A.QuotientPoint) ⟶ ⟨S, (hA S).default⟩)
      map_id := fun R => ActedFunctor.QuotientPoint.Hom.ext rfl rfl
      map_comp := fun _ _ => ActedFunctor.QuotientPoint.Hom.ext rfl (Subsingleton.elim _ _)
      w := rfl }
  refine ⟨⟨ClassicalPrestack.deRhamMap (ClassicalPrestack.toFinal _), ClassicalPrestack.deRhamMap F,
    ?_, rfl⟩⟩
  rw [← ClassicalDeRhamSanity.deRhamMap_comp]
  refine (congrArg _ (basedFunctor_ext ?_)).trans (ClassicalDeRhamSanity.deRhamMap_id _)
  refine ActedFunctor.QuotientPoint.functor_ext (A := A) (fun a => ?_) (fun _ => HEq.rfl)
    fun f => heq_of_eq (Subsingleton.elim _ _)
  exact congrArg (ActedFunctor.QuotientPoint.mk a.base) (Subsingleton.elim _ _)

theorem underlyingPullback_id [Algebra ℚ k] (Y : Prestack k) :
    Prestack.underlyingPullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCoh Y).ι, (QCohSanity.underlyingPullback_comp (𝟙 Y) (𝟙 Y)).2,
    QCohSanity.pullback_id, Category.comp_id, Category.id_comp]

theorem nonempty_QCoh_iso [Algebra ℚ k] {X Y : Prestack k} (e : X ≅ Y) :
    Nonempty ((Prestack.QCoh Y : SSet.{u + 1}) ≅ Prestack.QCoh X) :=
  ⟨⟨Prestack.underlyingPullback e.hom, Prestack.underlyingPullback e.inv, by
    rw [(QCohSanity.underlyingPullback_comp _ _).1, e.inv_hom_id, underlyingPullback_id], by
    rw [(QCohSanity.underlyingPullback_comp _ _).1, e.hom_inv_id, underlyingPullback_id]⟩⟩

theorem base_eq_id {R : CommAlgCat.{u} k} {x y : A.space.obj R}
    (f : (⟨R, x⟩ : A.QuotientPoint) ⟶ ⟨R, y⟩)
    (hf : (ClassicalPrestack.quotient A).p.IsHomLift (𝟙 R) f) : f.base = 𝟙 R :=
  (IsHomLift.fac' (ClassicalPrestack.quotient A).p (𝟙 R) f).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The isomorphisms of points of a quotient over `R` are the group elements that carry one to the
other. -/
def isosOver (A : ActedFunctor G) {R : CommAlgCat.{u} k} (x y : A.space.obj R) :
    {f : (⟨R, x⟩ : A.QuotientPoint) ⟶ ⟨R, y⟩ //
      (ClassicalPrestack.quotient A).p.IsHomLift (𝟙 R) f} ≃ {g : G.obj R // A.act R g x = y} where
  toFun f := ⟨f.1.elem, by
    have h := f.1.act_map
    rw [base_eq_id f.1 f.2, A.space.map_id_apply] at h
    exact h⟩
  invFun g := ⟨⟨𝟙 R, g.1, by rw [A.space.map_id_apply]; exact g.2⟩,
    IsHomLift.map (ClassicalPrestack.quotient A).p (⟨𝟙 R, g.1, by
      rw [A.space.map_id_apply]; exact g.2⟩ : (⟨R, x⟩ : A.QuotientPoint) ⟶ ⟨R, y⟩)⟩
  left_inv f := Subtype.ext (ActedFunctor.QuotientPoint.Hom.ext (base_eq_id f.1 f.2).symm rfl)
  right_inv g := rfl

end Quotients

/-! ### Twists -/

section Untwist

variable {K G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (ι : K ⟶ G) (P : ActedFunctor K)

/-- A point of `P` over the base ring, over every algebra. -/
def pointOver (p : P.space.obj (.of k k)) (R : CommAlgCat.{u} k) : P.space.obj R :=
  P.space.map (CommAlgCat.ofHom (Algebra.ofId k R)) p

theorem map_pointOver (p : P.space.obj (.of k k)) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    P.space.map f (pointOver P p R) = pointOver P p S := by
  refine (P.space.map_comp_apply _ f p).symm.trans (congrArg (fun g => P.space.map g p) ?_)
  exact CommAlgCat.hom_ext (Subsingleton.elim _ _)

theorem bijective_mk {K P Y : Type*} [Group K] [Torsor K P] [MulAction K Y] (p : P) :
    Function.Bijective (MulAction.DiagonalTwist.mk p : Y → MulAction.DiagonalTwist K P Y) := by
  refine ⟨fun x y h => ?_, DiagonalTwist.exists_mk p⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h₁ : g • p = p := congrArg Prod.fst hg
  have h₂ : g • y = x := congrArg Prod.snd hg
  rw [← h₂, show g = 1 by simpa using congrArg (· /ₛ p) h₁, one_smul]

variable [IsSimplyTransitive P]

/-- The bijection `x ↦ [p, x]` of the points over `R` with those of the twist, for `p ∈ P(R)`. -/
def twistEquiv (X : ActedFunctor K) {R : CommAlgCat.{u} k} (p : P.space.obj R) :
    X.space.obj R ≃ (twistedSpace P X).obj R :=
  letI := IsSimplyTransitive.torsor P R
  letI := pointsMulAction X R
  .ofBijective _ (bijective_mk (K := K.obj R) (Y := X.space.obj R) p)

/-- The isomorphism `g ↦ [p, g]` of `G(R)` with the twisted group, for `p ∈ P(R)`. -/
def twistMulEquiv {R : CommAlgCat.{u} k} (p : P.space.obj R) :
    G.obj R ≃* (twistedGroup ι P).obj R :=
  letI := IsSimplyTransitive.torsor P R
  letI := conjAction ι R
  { twistEquiv P (conjugation ι) p with
    map_mul' := fun g h => (DiagonalTwist.mk_mul_mk (K := K.obj R) (Y := G.obj R) p g h).symm }

/-- These bijections respect the actions. -/
theorem twistEquiv_act (A : ActedFunctor G) {R : CommAlgCat.{u} k} (p : P.space.obj R) (g : G.obj R)
    (x : A.space.obj R) : twistEquiv P (A.comap ι) p (A.act R g x) =
      (twisted ι P A).act R (twistMulEquiv ι P p g) (twistEquiv P (A.comap ι) p x) :=
  letI := conjAction ι R
  letI := pointsMulAction A R
  letI : MulAction (K.obj R) (A.space.obj R) := pointsMulAction (A.comap ι) R
  letI := IsSimplyTransitive.torsor P R
  letI := smulDistribClass_comap ι A R
  (DiagonalTwist.smul_mk (K := K.obj R) p g x).symm

variable (p : P.space.obj (.of k k))

/-- A point of a torsor over the base ring trivialises the twist of a functor. -/
def twistIso (X : ActedFunctor K) : X.space ≅ twistedSpace P X :=
  NatIso.ofComponents (fun R => (twistEquiv P X (pointOver P p R)).toIso) fun f =>
    ConcreteCategory.hom_ext _ _ fun x =>
      (congrArg (fun q => twistEquiv P X q (X.space.map f x)) (map_pointOver P p f)).symm

/-- A point of a torsor over the base ring trivialises the twist of a functor of groups. -/
def twistGroupIso : G ≅ twistedGroup ι P :=
  NatIso.ofComponents (fun R => (twistMulEquiv ι P (pointOver P p R)).toGrpIso) fun f =>
    GrpCat.hom_ext (MonoidHom.ext fun x =>
      (congrArg (fun q => twistEquiv P (conjugation ι) q (G.map f x)) (map_pointOver P p f)).symm)

end Untwist

/-! ### The twisted spherical category -/

variable {HG HM : Type u} [CommRing HG] [HopfAlgebra k HG] [CommRing HM]
  [HopfAlgebra k HM] (ι : HG →ₐc[k] HM) (P : ActedFunctor (arcGroupFunctor k HM))
  [IsSimplyTransitive P]

/-- **Untwisting**: a point of the torsor over the base ring identifies the twisted spherical
category with the category of the equivariant D-modules on the affine Grassmannian. -/
theorem nonempty_iso_of_point [Algebra ℚ k] (p : P.space.obj (.of k k)) :
    Nonempty (TwistedSphericalHecke ι P ≅
      Prestack.QCoh (ClassicalPrestack.quotient (arcTranslations k HG)).deRham) :=
  let ⟨e⟩ := nonempty_deRham_iso (twistGroupIso (arcGroupMap ι) P p)
    (twistIso P p ((arcTranslations k HG).comap (arcGroupMap ι)))
    fun _ => twistEquiv_act (arcGroupMap ι) P (arcTranslations k HG) _
  nonempty_QCoh_iso e

/-- The points of the twisted Hecke stack over an algebra `R` are those of the affine Grassmannian,
and an isomorphism from `y` to `z` is an element `g` of the arc group with `g y = z`. -/
theorem exists_groupoid (R : CommAlgCat.{u} k) :
    ∃ o : AffineGrassmannian k HG R → (twistedHeckeStack ι P).obj,
      (∀ X, (twistedHeckeStack ι P).p.obj X = R → ∃ y, o y = X) ∧
      ∀ y z, Nonempty ({f : o y ⟶ o z // (twistedHeckeStack ι P).p.IsHomLift (𝟙 R) f} ≃
        {g : ArcGroup k HG R // ArcGroup.toLoopGroup k HG R g • y = z}) := by
  obtain ⟨p⟩ := IsSimplyTransitive.nonempty (P := P) R
  let o := twistEquiv P ((arcTranslations k HG).comap (arcGroupMap ι)) p
  refine ⟨fun y => (⟨R, o y⟩ : (ParabolicTwisted ι P).QuotientPoint), ?_, fun y z => ⟨?_⟩⟩
  · rintro ⟨S, x⟩ hX
    obtain rfl : R = S := hX.symm
    exact ⟨o.symm x, congrArg (ActedFunctor.QuotientPoint.mk R) (o.apply_symm_apply x)⟩
  · refine (isosOver _ _ _).trans
      ((twistMulEquiv (arcGroupMap ι) P p).toEquiv.subtypeEquiv fun g => ?_).symm
    exact (o.injective.eq_iff (a := (arcTranslations k HG).act R g y)).symm.trans
      (iff_of_eq (congrArg (· = o z)
        (twistEquiv_act (arcGroupMap ι) P (arcTranslations k HG) p g y)))

/-- The twisted spherical category has objects. -/
theorem nonempty_objects [Algebra ℚ k] : Nonempty ((TwistedSphericalHecke ι P) _⦋0⦌) :=
  QCohSanity.nonempty_QCoh _

theorem subsingleton_points (R : Type*) [CommRing R] [Algebra k R] : Subsingleton (Points k k R) :=
  ⟨fun _ _ => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩

/-- For the trivial group `G` the twisted spherical category is that of the D-modules on the point.
-/
theorem nonempty_iso_trivial [Algebra ℚ k] (ι : k →ₐc[k] HM) :
    Nonempty (TwistedSphericalHecke ι P ≅ Prestack.QCoh (Prestack.deRham (Prestack.point k))) := by
  have hG (R : CommAlgCat.{u} k) : Subsingleton ((TwistedArcGroup ι P).obj R) := by
    obtain ⟨p⟩ := IsSimplyTransitive.nonempty (P := P) R
    have : Subsingleton ((arcGroupFunctor k k).obj R) := subsingleton_points (PowerSeries R)
    exact (twistMulEquiv (arcGroupMap ι) P p).symm.injective.subsingleton
  have hA (R : CommAlgCat.{u} k) : Unique ((ParabolicTwisted ι P).space.obj R) := by
    have := subsingleton_points (k := k) (LaurentSeries R)
    have : Subsingleton (AffineGrassmannian k k R) :=
      ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => congrArg _ (Subsingleton.elim _ _)⟩
    let e := twistEquiv P ((arcTranslations k k).comap (arcGroupMap ι))
      (IsSimplyTransitive.nonempty (P := P) R).some
    exact @Unique.mk' _ ⟨e (QuotientGroup.mk 1 : AffineGrassmannian k k R)⟩
      (e.symm.injective.subsingleton (α := (ParabolicTwisted ι P).space.obj R)
        (β := AffineGrassmannian k k R))
  obtain ⟨e⟩ := nonempty_deRham_iso_point (ParabolicTwisted ι P)
  obtain ⟨e'⟩ := ClassicalDeRhamSanity.nonempty_deRham_point_iso (k := k)
  exact nonempty_QCoh_iso (e' ≪≫ e.symm)

end

end AlgebraicGeometry.AffineGrassmannian.TwistedSphericalSanity
