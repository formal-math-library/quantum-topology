import Canon.Published2.ClopenHomology
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.CirclePower

/-!
# Tests for the homology over a clopen subset

The projection keeps the classes that come from the subset and kills those that come from its
complement, so it is idempotent, and the projections for the subset and for the complement add up to
the identity. In cohomology it is the dual projection. In the disjoint union of two circles the
fundamental class of the first circle is kept and that of the second is killed.
-/

namespace Published2.ClopenHomologyTests

universe u v w

open CategoryTheory AlgebraicTopology SingularHomology ClopenHomology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Set X} (hU : IsClopen U) (n : ℕ)

/-- A class that comes from the subset is its own part over the subset. -/
theorem homologyPart_map (a : (singularHomologyB R n).obj (TopCat.of U)) :
    homologyPart R hU n (((singularHomologyB R n).map (subspaceι U)).hom a) =
      ((singularHomologyB R n).map (subspaceι U)).hom a := by
  have h : (prodEquiv R hU n).symm (((singularHomologyB R n).map (subspaceι U)).hom a) =
      (a, 0) := by
    rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, map_zero, add_zero]
  rw [homologyPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- A class that comes from the complement of the subset has part zero over the subset. -/
theorem homologyPart_map_compl (b : (singularHomologyB R n).obj (TopCat.of ↥Uᶜ)) :
    homologyPart R hU n (((singularHomologyB R n).map (subspaceι Uᶜ)).hom b) = 0 := by
  have h : (prodEquiv R hU n).symm (((singularHomologyB R n).map (subspaceι Uᶜ)).hom b) =
      (0, b) := by
    rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, map_zero, zero_add]
  rw [homologyPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    LinearMap.fst_apply, map_zero]

/-- A class is the sum of its parts over the subset and over the complement. -/
theorem homologyPart_add_homologyPart_compl (x : (singularHomologyB R n).obj (TopCat.of X)) :
    homologyPart R hU n x + homologyPart R hU.compl n x = x := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (prodEquiv R hU n).surjective x
  rw [prodEquiv_apply, map_add, map_add, homologyPart_map, homologyPart_map_compl,
    homologyPart_map, add_zero]
  have h : homologyPart R hU.compl n (((singularHomologyB R n).map (subspaceι U)).hom a) = 0 := by
    have e : U = Uᶜᶜ := (compl_compl U).symm
    have key : ∀ {V : Set X} (_ : V = Uᶜᶜ) (c : (singularHomologyB R n).obj (TopCat.of V)),
        homologyPart R hU.compl n (((singularHomologyB R n).map (subspaceι V)).hom c) = 0 := by
      rintro _ rfl c
      exact homologyPart_map_compl R hU.compl n c
    exact key e a
  rw [h, zero_add]

/-- The image of a class under a map into the subset is its own part over the subset. -/
theorem homologyPart_map_of_forall_mem (f : C(Y, X)) (hf : ∀ y, f y ∈ U)
    (y : (singularHomologyB R n).obj (TopCat.of Y)) :
    homologyPart R hU n (((singularHomologyB R n).map (TopCat.ofHom f)).hom y) =
      ((singularHomologyB R n).map (TopCat.ofHom f)).hom y := by
  have e : TopCat.ofHom f =
      TopCat.ofHom (⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩ : C(Y, U)) ≫
        subspaceι U := rfl
  rw [e, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, homologyPart_map]

/-- The image of a class under a map that avoids the subset has part zero over the subset. -/
theorem homologyPart_map_of_forall_notMem (f : C(Y, X)) (hf : ∀ y, f y ∉ U)
    (y : (singularHomologyB R n).obj (TopCat.of Y)) :
    homologyPart R hU n (((singularHomologyB R n).map (TopCat.ofHom f)).hom y) = 0 := by
  have e : TopCat.ofHom f =
      TopCat.ofHom (⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩ : C(Y, ↥Uᶜ)) ≫
        subspaceι Uᶜ := rfl
  rw [e, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, homologyPart_map_compl]

/-- In the disjoint union of two circles the fundamental class of the first circle, which is not
zero, is its own part over the first circle, and that of the second circle has part zero. -/
theorem two_circles : ∃ c : (singularHomologyB ℤ 1).obj (TopCat.of Circle),
    let i₁ := ((singularHomologyB ℤ 1).map (TopCat.ofHom
      (⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Circle)))).hom
    let i₂ := ((singularHomologyB ℤ 1).map (TopCat.ofHom
      (⟨Sum.inr, continuous_inr⟩ : C(Circle, Circle ⊕ Circle)))).hom
    homologyPart ℤ isClopen_range_inl 1 (i₁ c) = i₁ c ∧ i₁ c ≠ 0 ∧
      homologyPart ℤ isClopen_range_inl 1 (i₂ c) = 0 ∧ i₂ c ≠ 0 := by
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ)) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let e : (singularHomologyB ℤ 1).obj (TopCat.of Circle) ≃ₗ[ℤ] ℤ :=
    Hurewicz.circleHomologyOneEquiv ψ
  have hfold : ∀ f : C(Circle, Circle ⊕ Circle), (∀ z, Sum.elim id id (f z) = z) →
      ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (e.symm 1) ≠ 0 := by
    intro f hf h
    have h' := congrArg ((singularHomologyB ℤ 1).map (TopCat.ofHom
      (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(Circle ⊕ Circle, Circle)))).hom h
    have e' : TopCat.ofHom f ≫ TopCat.ofHom
        (⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩ : C(Circle ⊕ Circle, Circle)) =
        𝟙 _ := by
      ext z
      exact congrArg _ (hf z)
    rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, e',
      CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h'
    have h₁ := congrArg e h'
    rw [LinearEquiv.apply_symm_apply, map_zero] at h₁
    exact one_ne_zero h₁
  exact ⟨e.symm 1, homologyPart_map_of_forall_mem ℤ isClopen_range_inl 1 _ Set.mem_range_self _,
    hfold _ fun _ => rfl, homologyPart_map_of_forall_notMem ℤ isClopen_range_inl 1 _ (by
      rintro z ⟨w, hw⟩
      exact Sum.inl_ne_inr hw) _, hfold _ fun _ => rfl⟩

variable (A : Type w) [AddCommGroup A] [Module R A]

/-- The part of a cohomology class over the subset has the same restriction to the subset. -/
theorem map_cohomologyPart (a : singularCohomologyB R X A n) :
    singularCohomologyB.map R A n (subspaceι U).hom (cohomologyPart R A hU n a) =
      singularCohomologyB.map R A n (subspaceι U).hom a :=
  congrArg Prod.fst ((cohomologyEquivProd R A hU n).apply_symm_apply
    (singularCohomologyB.map R A n (subspaceι U).hom a, 0))

/-- The part of a cohomology class over the subset vanishes on the complement. -/
theorem map_compl_cohomologyPart (a : singularCohomologyB R X A n) :
    singularCohomologyB.map R A n (subspaceι Uᶜ).hom (cohomologyPart R A hU n a) = 0 :=
  congrArg Prod.snd ((cohomologyEquivProd R A hU n).apply_symm_apply
    (singularCohomologyB.map R A n (subspaceι U).hom a, 0))

/-- The part of a cohomology class has the same pull-back along a map into the subset. -/
theorem map_cohomologyPart_of_forall_mem (f : C(Y, X)) (hf : ∀ y, f y ∈ U)
    (a : singularCohomologyB R X A n) :
    singularCohomologyB.map R A n f (cohomologyPart R A hU n a) =
      singularCohomologyB.map R A n f a := by
  let g : C(Y, U) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
  have h := singularCohomologyB.map_comp R A n (subspaceι U).hom g
  exact (DFunLike.congr_fun h _).trans ((congrArg _ (map_cohomologyPart R hU n A a)).trans
    (DFunLike.congr_fun h a).symm)

/-- The part of a cohomology class has pull-back zero along a map that avoids the subset. -/
theorem map_cohomologyPart_of_forall_notMem (f : C(Y, X)) (hf : ∀ y, f y ∉ U)
    (a : singularCohomologyB R X A n) :
    singularCohomologyB.map R A n f (cohomologyPart R A hU n a) = 0 := by
  let g : C(Y, ↥Uᶜ) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩
  have h := singularCohomologyB.map_comp R A n (subspaceι Uᶜ).hom g
  exact (DFunLike.congr_fun h _).trans ((congrArg _ (map_compl_cohomologyPart R hU n A a)).trans
    (map_zero _))

/-- On a space with two points, the part over one point of the class of the constant function `1`
is not zero at that point and is zero at the other one. -/
theorem two_points : ∃ a : singularCohomologyB ℤ Bool ℤ 0,
    singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const Unit true)
        (cohomologyPart ℤ ℤ (isClopen_discrete {true}) 0 a) ≠ 0 ∧
      singularCohomologyB.map ℤ ℤ 0 (ContinuousMap.const Unit false)
        (cohomologyPart ℤ ℤ (isClopen_discrete {true}) 0 a) = 0 := by
  let φ : singularCocyclesB ℤ Bool ℤ 0 := ⟨fun _ => 1, by
    refine LinearMap.mem_ker.2 (funext fun σ => ?_)
    change ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • (1 : ℤ) = 0
    rw [Fin.sum_univ_two]
    rfl⟩
  refine ⟨Submodule.Quotient.mk φ, fun h => ?_, map_cohomologyPart_of_forall_notMem ℤ _ 0 ℤ _
    (fun _ => Bool.false_ne_true) _⟩
  have h' := (Submodule.Quotient.mk_eq_zero _).1 ((map_cohomologyPart_of_forall_mem ℤ
    (isClopen_discrete {true}) 0 ℤ (ContinuousMap.const Unit true)
    (fun _ => Set.mem_singleton true) (Submodule.Quotient.mk φ)).symm.trans h)
  exact one_ne_zero (congrFun ((Submodule.mem_bot ℤ).1 h')
    ((TopCat.toSSetObjEquiv (TopCat.of Unit) _).symm (ContinuousMap.const _ ())))

/-- The two projections are dual to each other: the functional on homology that the part of a
cohomology class gives is that of the class after the projection of homology. -/
theorem kronecker_cohomologyPart (a : singularCohomologyB R X A n) :
    singularCohomologyB.kronecker R X A n (cohomologyPart R A hU n a) =
      LinearMap.comp (singularCohomologyB.kronecker R X A n a) (homologyPart R hU n) := by
  let K (c : singularCohomologyB R X A n) : (singularHomologyB R n).obj (TopCat.of X) →ₗ[R] A :=
    singularCohomologyB.kronecker R X A n c
  refine LinearMap.ext fun x =>
    show K (cohomologyPart R A hU n a) x = K a (homologyPart R hU n x) from ?_
  obtain ⟨⟨b, c⟩, rfl⟩ := (prodEquiv R hU n).surjective x
  rw [prodEquiv_apply, map_add, map_add, homologyPart_map, homologyPart_map_compl, add_zero]
  have h₁ := singularCohomologyB.kronecker_map R (subspaceι U).hom (cohomologyPart R A hU n a) b
  have h₂ := singularCohomologyB.kronecker_map R (subspaceι Uᶜ).hom (cohomologyPart R A hU n a) c
  have h₃ := singularCohomologyB.kronecker_map R (subspaceι U).hom a b
  rw [map_cohomologyPart, h₃] at h₁
  rw [map_compl_cohomologyPart, map_zero] at h₂
  exact (congrArg₂ (· + ·) h₁.symm h₂.symm).trans (add_zero _)

end Published2.ClopenHomologyTests
