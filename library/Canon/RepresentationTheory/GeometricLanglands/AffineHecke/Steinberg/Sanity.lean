import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg
import Canon.Lemmas.AlgebraicGroup.Trivial
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.BorelTorus
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.ConjugationPoints
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearPlane
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.PointGeometry
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

universe w v u v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ComplementaryLemmas.SpringerDatumTest

open AlgebraicGeometry AffineGroupScheme ConjugationPoints SpecialLinearBorel Opposite

section General

attribute [local instance] SpringerDatum.isCorepresentable

variable {C : Type 1} [Category.{1} C] (S : SpringerDatum C)

/-- A point of `B/B` that comes from an element of `B` is in the unipotent locus exactly if the
element is in the unipotent radical, the kernel of the map to the Cartan group. -/
theorem exists_comp_unipotentι_iff {a : TrivialTorsor S.group}
    (h : S.borelSubgroup.group.obj a.base) :
    (∃ y, y ≫ S.unipotentι = S.borelQuotient.point a h) ↔ (S.toCartan.app a.base).hom h = 1 := by
  rw [S.exists_unipotent_iff]
  refine ⟨fun H => H a (𝟙 a) h (by simp), fun H b f h' hh => ?_⟩
  obtain ⟨y, -, rfl⟩ := (S.borelQuotient.map_comp_point_eq_iff f h h').1 hh
  rw [app_conj]
  exact app_map_eq_one S.toCartan f.base H

/-- The unipotent locus is not all of `B/B`, unless the Cartan group is trivial. -/
theorem not_isIso_unipotentι {a : TrivialTorsor S.group} (h : S.borelSubgroup.group.obj a.base)
    (hh : (S.toCartan.app a.base).hom h ≠ 1) : ¬ IsIso S.unipotentι := fun _ =>
  hh ((exists_comp_unipotentι_iff S h).1 ⟨S.borelQuotient.point a h ≫ inv S.unipotentι, by simp⟩)

/-- A homomorphism of algebras takes a point of `B/B` to its restriction. -/
theorem map_ofAlgebra_comp_point {a b : TrivialTorsor S.group} (f : a.base ⟶ b.base)
    (h : S.borelSubgroup.group.obj a.base) :
    S.torsor.map (ofAlgebra (a := a) (b := b) f).op ≫ S.borelQuotient.point a h =
      S.borelQuotient.point b ((S.borelSubgroup.group.map f).hom h) :=
  (S.borelQuotient.map_comp_point_eq_iff _ _ _).2 ⟨1, map_one _, by simp; rfl⟩

/-- A morphism of trivial torsors restricts a point of `B/B` and changes its trivialisation. -/
theorem map_comp_point {a b : TrivialTorsor S.group} (f : a ⟶ b)
    (h : S.borelSubgroup.group.obj a.base) : S.torsor.map f.op ≫ S.borelQuotient.point a h =
      S.torsor.map (translation b f.elem).op ≫
        S.borelQuotient.point b ((S.borelSubgroup.group.map f.base).hom h) := by
  rw [← map_ofAlgebra_comp_point, ← Category.assoc, ← Functor.map_comp, ← op_comp,
    ofAlgebra_comp_translation]

/-- A point of `B/B` that comes from an element of `B` is in the completion exactly if the element
is in the unipotent radical over every reduced ring. -/
theorem exists_comp_completedι_iff {a : TrivialTorsor S.group}
    (h : S.borelSubgroup.group.obj a.base) :
    (∃ y, y ≫ S.completedι = S.borelQuotient.point a h) ↔
      ∀ (R : CommAlgCat.{0} ℂ) (f : a.base ⟶ R), IsReduced R →
        (S.toCartan.app R).hom ((S.borelSubgroup.group.map f).hom h) = 1 := by
  rw [S.exists_completed_iff]
  refine ⟨fun H R f hR => ?_, fun H b f hb => ?_⟩
  · obtain ⟨y, hy⟩ := H ⟨R, ⟨⟩⟩ (ofAlgebra f) hR
    exact (exists_comp_unipotentι_iff S (a := ⟨R, ⟨⟩⟩) _).1
      ⟨y, hy.trans (map_ofAlgebra_comp_point S (b := ⟨R, ⟨⟩⟩) f h)⟩
  · obtain ⟨y, hy⟩ := (exists_comp_unipotentι_iff S _).2 (H b.base f.base hb)
    exact ⟨S.torsor.map (translation b f.elem).op ≫ y, by
      rw [Category.assoc, hy, map_comp_point S f]⟩

variable {a : TrivialTorsor S.group}

/-- An automorphism of the trivial torsor fixes its reduction to `B` exactly if it is in `B`. -/
theorem map_translation_comp_point_one_iff (g : S.group.obj a.base) :
    S.torsor.map (translation a g).op ≫ S.borelQuotient.point a 1 = S.borelQuotient.point a 1 ↔
      ∃ y, (S.borelSubgroup.ι.app a.base).hom y = g := by
  rw [S.borelQuotient.map_comp_point_eq_iff]
  exact exists_congr fun y => and_iff_left (by simp)

/-- The point of `B/B` that belongs to a coset of `B`: the trivial torsor with the trivial
automorphism and the reduction to `B` given by the coset. -/
def flag (g : S.group.obj a.base) : S.torsor.obj (op a) ⟶ S.borel :=
  S.torsor.map (translation a g).op ≫ S.borelQuotient.point a 1

theorem map_translation_comp_flag (t g : S.group.obj a.base) :
    S.torsor.map (translation a t).op ≫ flag S g = flag S (t * g) := by
  rw [flag, flag, ← Category.assoc, ← Functor.map_comp, ← op_comp, translation_comp_translation]

/-- These points lie over the unit of `G/G`. -/
theorem flag_comp_springer (g : S.group.obj a.base) :
    flag S g ≫ S.springer = S.adjointQuotient.point a 1 := by
  rw [flag, Category.assoc, S.point_springer, S.adjointQuotient.map_comp_point_eq_iff]
  exact ⟨g, rfl, by simp⟩

/-- Two cosets give the same point only if they are equal. -/
theorem flag_eq_flag_iff (g g' : S.group.obj a.base) :
    flag S g = flag S g' ↔ ∃ y, g' * (S.borelSubgroup.ι.app a.base).hom y = g := by
  have h₁ : flag S 1 = S.borelQuotient.point a 1 :=
    (map_translation_comp_point_one_iff S 1).2 ⟨1, map_one _⟩
  have h₂ : flag S g = flag S g' ↔ flag S (g'⁻¹ * g) = flag S 1 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← map_translation_comp_flag, h, map_translation_comp_flag, inv_mul_cancel]
    · have := congrArg (S.torsor.map (translation a g').op ≫ ·) h
      simpa [map_translation_comp_flag] using this
  rw [h₂, h₁, flag, map_translation_comp_point_one_iff]
  exact exists_congr fun y => eq_inv_mul_iff_mul_eq

/-- The points of the Steinberg stack given by the pairs of cosets of `1`, `g` and of `1`, `g'` are
isomorphic. -/
def IsSamePosition (g g' : S.group.obj a.base) : Prop :=
  ∃ t, S.torsor.map (translation a t).op ≫ flag S 1 = flag S 1 ∧
    S.torsor.map (translation a t).op ≫ flag S g = flag S g'

/-- **The Weyl group.** Over the unit of `G/G`, the points of the Steinberg stack are the double
cosets of `B`. -/
theorem isSamePosition_iff (g g' : S.group.obj a.base) : IsSamePosition S g g' ↔ ∃ y z,
    (S.borelSubgroup.ι.app a.base).hom y * g * (S.borelSubgroup.ι.app a.base).hom z = g' := by
  simp only [IsSamePosition, map_translation_comp_flag, flag_eq_flag_iff, mul_one, one_mul]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, z, hz⟩
    exact ⟨y, z⁻¹, by rw [← hz, map_inv, mul_inv_cancel_right]⟩
  · rintro ⟨y, z, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, z⁻¹, by rw [map_inv, mul_inv_cancel_right]⟩

end General

/-- The functor of the points of `H/H` over the trivial `G`-torsors is the quotient of `H` by
conjugation. -/
def pointsQuotient {G H : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}} (ι : H ⟶ G) :
    ConjugationQuotient coyoneda ι (points ι) where
  point := point ι
  map_comp_point_eq_iff := map_comp_point_eq_iff ι
  exists_point {a} x := by
    obtain ⟨g, h, hx⟩ := exists_mk_eq ι (coyonedaEquiv x)
    exact ⟨a, translation a g⁻¹, .of_bijective Function.bijective_id, .id a.base, h,
      map_translation_comp_eq_point ι hx⟩

/-- The trivial torsors over the spectra of reduced rings. -/
def reduced (G : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}) : ObjectProperty (TrivialTorsor G) :=
  fun a => _root_.IsReduced a.base

/-- The Springer datum of a reductive group with a Borel subgroup. The stacks are given by the
functors of their points over the trivial torsors. -/
def ofBorel {G : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}} [(G ⋙ forget GrpCat).IsCorepresentable]
    (hG : AlgebraicGroup.IsReductive G) (hc : IsConnected G) {B : ClosedSubgroup G}
    (hB : B.IsBorel) {H : CommAlgCat.{0} ℂ ⥤ CommGrpCat.{0}}
    {π : B.group ⟶ H ⋙ forget₂ CommGrpCat GrpCat}
    (hπ : AlgebraicGroup.IsQuotientByDerivedGroup π) :
    SpringerDatum (TrivialTorsor G ⥤ Type) where
  group := G
  isReductive := hG
  isConnected := hc
  borelSubgroup := B
  isBorel := hB
  cartan := H
  toCartan := π
  isQuotient := hπ
  torsor := coyoneda
  borel := points B.ι
  borelQuotient := pointsQuotient B.ι
  adjoint := points (𝟙 G)
  adjointQuotient := pointsQuotient (𝟙 G)
  springer := map (Category.comp_id B.ι)
  point_springer _ h := point_comp_map (Category.comp_id B.ι) h
  unipotent := (kernel B.ι π).toFunctor
  unipotentι := (kernel B.ι π).ι
  exists_unipotent_iff := exists_comp_kernel_iff B.ι π
  completed := (completion (reduced G) (kernel B.ι π)).toFunctor
  completedι := (completion (reduced G) (kernel B.ι π)).ι
  exists_completed_iff := exists_comp_completion_iff _ (kernel B.ι π)
  toCompleted := Subfunctor.homOfLe (le_completion _ (kernel B.ι π))
  toCompleted_comp := rfl

/-- The Springer datum of `SL₂` with the upper triangular matrices. -/
def specialLinear : SpringerDatum (TrivialTorsor (AlgebraicGroup.SL2.functor ℂ) ⥤ Type) :=
  ofBorel (SpecialLinearPlane.isReductive_functor ℂ) (AlgebraicGroup.SL2.isConnected_functor ℂ)
    (isBorel_borel ℂ) (isQuotientByDerivedGroup_toUnits ℂ two_ne_zero (by norm_num))

/-- For `SL₂` the unipotent locus consists of the matrices with the upper left entry one. -/
theorem specialLinear_unipotent_iff {R : CommAlgCat.{0} ℂ} (b : upperTriangular R) :
    (∃ y, y ≫ specialLinear.unipotentι = specialLinear.borelQuotient.point ⟨R, ⟨⟩⟩ b) ↔
      b.1.1 0 0 = 1 :=
  (exists_comp_unipotentι_iff specialLinear (a := ⟨R, ⟨⟩⟩) b).trans Units.ext_iff

/-- For `SL₂` the completion consists of the matrices whose upper left entry differs from one by a
nilpotent element. -/
theorem specialLinear_completed_iff {R : CommAlgCat.{0} ℂ} (b : upperTriangular R) :
    (∃ y, y ≫ specialLinear.completedι = specialLinear.borelQuotient.point ⟨R, ⟨⟩⟩ b) ↔
      IsNilpotent (b.1.1 0 0 - 1) := by
  refine (exists_comp_completedι_iff specialLinear (a := ⟨R, ⟨⟩⟩) b).trans
    ⟨fun h => ?_, fun h T f _ => ?_⟩
  · have hi := h (.of ℂ (R ⧸ nilradical R)) (CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℂ _))
      (Ideal.isRadical_iff_quotient_reduced _ |>.1 (Ideal.radical_isRadical _))
    exact mem_nilradical.1 (Ideal.Quotient.eq.1 (congrArg Units.val hi :
      Ideal.Quotient.mk (nilradical R) (b.1.1 0 0) = Ideal.Quotient.mk _ 1))
  · have := (h.map f.hom).eq_zero
    rw [map_sub, map_one, sub_eq_zero] at this
    exact Units.ext this

/-- For `SL₂` the completion is not all of `B/B`: it does not contain the diagonal matrix with the
upper left entry two. -/
theorem specialLinear_not_isIso_completedι : ¬ IsIso specialLinear.completedι := fun _ => by
  let b : upperTriangular ℂ := diagonal (Units.mk0 2 two_ne_zero)
  have h := (specialLinear_completed_iff (R := .of ℂ ℂ) b).1
    ⟨specialLinear.borelQuotient.point _ b ≫ inv specialLinear.completedι, by simp⟩
  have : (2 : ℂ) - 1 = 0 := h.eq_zero
  norm_num at this

/-- For `SL₂` the completion is larger than the unipotent locus: over the dual numbers it contains
the diagonal matrix with the upper left entry `1 + ε`. -/
theorem specialLinear_not_isIso_toCompleted : ¬ IsIso specialLinear.toCompleted := fun _ => by
  have hε : (DualNumber.eps : DualNumber ℂ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  let b : upperTriangular (DualNumber ℂ) := diagonal ⟨1 + DualNumber.eps, 1 - DualNumber.eps,
    by linear_combination -hε, by linear_combination -hε⟩
  obtain ⟨y, hy⟩ := (specialLinear_completed_iff (R := .of ℂ (DualNumber ℂ)) b).2
    ⟨2, by change (1 + DualNumber.eps - 1 : DualNumber ℂ) ^ 2 = 0; linear_combination hε⟩
  have h : (1 + DualNumber.eps : DualNumber ℂ) = 1 :=
    (specialLinear_unipotent_iff (R := .of ℂ (DualNumber ℂ)) b).1
      ⟨y ≫ inv specialLinear.toCompleted, by
        rw [← specialLinear.toCompleted_comp, Category.assoc, IsIso.inv_hom_id_assoc, hy]⟩
  simpa using congrArg TrivSqZeroExt.snd h

/-- Two matrices in `SL₂` over a field belong to the same double coset of the upper triangular
matrices exactly if both are upper triangular or both are not. -/
theorem exists_mul_mul_eq_iff {F : Type*} [Field F] (g g' : Matrix.SpecialLinearGroup (Fin 2) F) :
    (∃ y z : upperTriangular F, y.1 * g * z.1 = g') ↔
      (g ∈ upperTriangular F ↔ g' ∈ upperTriangular F) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, z, rfl⟩
    rw [Subgroup.mul_mem_cancel_right _ z.2, Subgroup.mul_mem_cancel_left _ y.2]
  by_cases hg : g ∈ upperTriangular F
  · exact ⟨⟨g' * g⁻¹, mul_mem (h.1 hg) (inv_mem hg)⟩, 1, by simp⟩
  have hc : g 1 0 ≠ 0 := hg
  have hc' : g' 1 0 ≠ 0 := mt h.2 hg
  let y : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![g 1 0 / g' 1 0, (g' 0 0 - g 1 0 / g' 1 0 * g 0 0) / g 1 0; 0, g' 1 0 / g 1 0],
      by simp [hc, hc']⟩
  let z : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![1, (g 1 0 / g' 1 0 * g' 1 1 - g 1 1) / g 1 0; 0, 1], by simp⟩
  have e := mul_mul_eq hc hc' (g.1.det_fin_two.symm.trans g.2) (g'.1.det_fin_two.symm.trans g'.2)
  rw [← Matrix.eta_fin_two, ← Matrix.eta_fin_two] at e
  exact ⟨⟨y, rfl⟩, ⟨z, rfl⟩, Subtype.ext e⟩

/-- For `SL₂` two points of the flag variety have two relative positions. -/
theorem specialLinear_isSamePosition_iff (g g' : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsSamePosition specialLinear (a := ⟨.of ℂ ℂ, ⟨⟩⟩) g g' ↔
      (g ∈ upperTriangular ℂ ↔ g' ∈ upperTriangular ℂ) :=
  (isSamePosition_iff specialLinear (a := ⟨.of ℂ ℂ, ⟨⟩⟩) g g').trans (exists_mul_mul_eq_iff g g')

open TrivialGroupScheme

/-- The point is the quotient of the trivial group by conjugation. -/
def pointQuotient (ι : trivialGroup ℂ ⟶ trivialGroup ℂ) :
    ConjugationQuotient ((Functor.const _).obj ⟨⟩) ι PUnit.unit where
  point _ _ := 𝟙 _
  map_comp_point_eq_iff _ _ _ := ⟨fun _ => ⟨⟨⟩, rfl, rfl⟩, fun _ => rfl⟩
  exists_point {a} _ := ⟨a, 𝟙 a, .of_bijective Function.bijective_id, .id a.base, ⟨⟩, rfl⟩

/-- The trivial group is its own quotient by the derived group. -/
theorem isQuotientByDerivedGroup_trivialGroup :
    AlgebraicGroup.IsQuotientByDerivedGroup (G := trivialGroup ℂ)
      (D := (Functor.const _).obj (.of PUnit.{1})) (𝟙 _) :=
  ⟨(trivialGroupCorep ℂ).isCorepresentable,
    fun T _ φ => ⟨{ app R := CommGrpCat.ofHom 1 },
      NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        (map_one (φ.app R).hom).symm)),
      fun ψ _ => NatTrans.ext (funext fun R => CommGrpCat.hom_ext (MonoidHom.ext fun _ =>
        map_one (ψ.app R).hom))⟩⟩

end ComplementaryLemmas.SpringerDatumTest

namespace AlgebraicGeometry

namespace DerivedGeometry

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C)

/-- `St^u = Ñ^∨/G^∨ ×_{G^∨/G^∨} Ñ^∨/G^∨` projects to the unipotent locus `Ñ^∨/G^∨`. -/
theorem unipotentSteinbergStack_proj (S : SpringerDatum C) :
    Nonempty (G.DSch.Edge (G.unipotentSteinbergStack S) (G.inclObj S.unipotent)) :=
  ⟨derivedFiberProduct.fst G _ _⟩

/-- `St^û = N̂^∨/G^∨ ×_{G^∨/G^∨} N̂^∨/G^∨` projects to the completion `N̂^∨/G^∨`. -/
theorem completedSteinbergStack_proj (S : SpringerDatum C) :
    Nonempty (G.DSch.Edge (G.completedSteinbergStack S) (G.inclObj S.completed)) :=
  ⟨derivedFiberProduct.snd G _ _⟩

variable {G} {S : SpringerDatum C}

/-- The convolution on `D(St)` is associative up to isomorphism:
`(F₁ * F₂) * F₃ ≅ F₁ * (F₂ * F₃)`. -/
theorem SteinbergConcatenation.convolution_assoc (T : G.SteinbergConcatenation S)
    (F₁ F₂ F₃ : G.qcoh.D (G.hoObj (G.steinbergStack S))) :
    Nonempty (((G.selfIntersectionConvolution S.springer).obj
        (((G.selfIntersectionConvolution S.springer).obj F₁).obj F₂)).obj F₃ ≅
      ((G.selfIntersectionConvolution S.springer).obj F₁).obj
        (((G.selfIntersectionConvolution S.springer).obj F₂).obj F₃)) := by
  let _ := T.monoidal
  let e (F₁ F₂ : G.qcoh.D (G.hoObj (G.steinbergStack S))) :
      F₁ ⊗ F₂ ≅ ((G.selfIntersectionConvolution S.springer).obj F₁).obj F₂ :=
    (T.tensorIso.app F₁).app F₂
  exact ⟨((G.selfIntersectionConvolution S.springer).mapIso (e F₁ F₂)).symm.app F₃ ≪≫
    (e _ F₃).symm ≪≫ α_ F₁ F₂ F₃ ≪≫ e F₁ _ ≪≫
    ((G.selfIntersectionConvolution S.springer).obj F₁).mapIso (e F₂ F₃)⟩

/-- `H_{G^∨} = Coh(St)` is a monoidal category (a monoidal subcategory of `D(St)`). -/
theorem SteinbergConcatenation.affineHecke_monoidal (T : G.SteinbergConcatenation S) :
    Nonempty (MonoidalCategory (G.affineHecke S)) := by
  let _ := T.monoidal
  have : ObjectProperty.IsMonoidal (G.isCoh (G.hoObj (G.steinbergStack S))) :=
    { prop_unit := T.isCoh_unit
      prop_tensor := fun _ _ h₁ h₂ => T.isCoh_tensor h₁ h₂ }
  exact ⟨ObjectProperty.fullMonoidalSubcategory (P := G.isCoh (G.hoObj (G.steinbergStack S)))⟩

/-- Surface operators are compatible with convolution: `(F₁ * F₂) · M ≅ F₁ · (F₂ · M)`. -/
theorem SurfaceOperator.act_convolution {T : G.SteinbergConcatenation S} (O : SurfaceOperator T)
    (F₁ F₂ : G.qcoh.D (G.hoObj (G.steinbergStack S))) (M : G.qcoh.D (G.hoObj O.surface)) :
    Nonempty (O.act (((G.selfIntersectionConvolution S.springer).obj F₁).obj F₂) M ≅
      O.act F₁ (O.act F₂ M)) := by
  let _ := T.monoidal
  let _ := O.action
  exact ⟨((MonoidalLeftAction.curriedAction _ _).mapIso
    ((T.tensorIso.app F₁).app F₂)).symm.app M ≪≫
    MonoidalLeftActionStruct.actionAssocIso F₁ F₂ M⟩

/-- The unit of `H_{G^∨}` (the trivial cylinder) acts trivially: `𝟙 · M ≅ M`. -/
theorem SurfaceOperator.act_unit {T : G.SteinbergConcatenation S} (O : SurfaceOperator T)
    (M : G.qcoh.D (G.hoObj O.surface)) :
    Nonempty (O.act (@MonoidalCategoryStruct.tensorUnit _ _ T.monoidal.toMonoidalCategoryStruct)
      M ≅ M) := by
  let _ := T.monoidal
  let _ := O.action
  exact ⟨MonoidalLeftActionStruct.actionUnitIso M⟩

end DerivedGeometry

namespace SteinbergSanity

open ComplementaryLemmas TensorComplexes SSet

section

open AffineGroupScheme TrivialGroupScheme ComplementaryLemmas.SpringerDatumTest

/-- The Springer datum of the trivial group. All stacks are the point. -/
def springerDatumPoint : SpringerDatum PUnit.{1} where
  group := trivialGroup ℂ
  isReductive := ⟨(isSmooth_trivialGroup ℂ).1, (isSmooth_trivialGroup ℂ).2,
    fun _ _ _ _ _ _ _ => Subsingleton.elim (α := Subgroup PUnit.{1}) _ _⟩
  isConnected := isConnected_trivialGroup ℂ
  borelSubgroup := ⟨_, unitHom ℂ _, isClosedEmbedding_unitHom ℂ _⟩
  isBorel := ⟨isSmooth_trivialGroup ℂ, isConnected_trivialGroup ℂ,
    inferInstanceAs (Group.IsSolvable PUnit.{1}), fun _ _ _ _ _ _ _ _ => ⟨⟨⟩, rfl⟩⟩
  cartan := (Functor.const _).obj (.of PUnit.{1})
  toCartan := 𝟙 _
  isQuotient := isQuotientByDerivedGroup_trivialGroup
  torsor := (Functor.const _).obj ⟨⟩
  borel := ⟨⟩
  borelQuotient := pointQuotient _
  adjoint := ⟨⟩
  adjointQuotient := pointQuotient _
  springer := 𝟙 _
  point_springer _ _ := rfl
  unipotent := ⟨⟩
  unipotentι := 𝟙 _
  exists_unipotent_iff _ := ⟨fun _ _ _ _ _ => rfl, fun _ => ⟨𝟙 _, rfl⟩⟩
  completed := ⟨⟩
  completedι := 𝟙 _
  exists_completed_iff _ := ⟨fun _ _ _ _ => ⟨𝟙 _, rfl⟩, fun _ => ⟨𝟙 _, rfl⟩⟩
  toCompleted := 𝟙 _
  toCompleted_comp := rfl

/-- For the trivial group all of `B/B` is unipotent: `St^u = St`. -/
theorem unipotentSteinbergStack_point (G : DerivedGeometry.{0, 0, v₂, u₂} PUnit.{1}) :
    G.unipotentSteinbergStack springerDatumPoint = G.steinbergStack springerDatumPoint :=
  rfl

/-- For the trivial group the completion is all of `B/B`: `St^û = St`. -/
theorem completedSteinbergStack_point (G : DerivedGeometry.{0, 0, v₂, u₂} PUnit.{1}) :
    G.completedSteinbergStack springerDatumPoint = G.steinbergStack springerDatumPoint :=
  rfl

end

/-- The homotopy category of the nerve of a point is thin. -/
theorem hoNervePUnit_hom_ext {a b : ((truncation 2).obj (nerve PUnit.{1})).HomotopyCategory}
    (f g : a ⟶ b) : f = g := by
  have h : IsTerminal (nerve PUnit.{1}) := IsTerminal.ofUniqueHom
    (fun _ => SSet.const (nerveEquiv.symm PUnit.unit))
    fun _ _ => nerve_hom_ext_of_vertices fun _ => nervePUnit_simplex_eq _ _
  exact (Cat.equivOfIso (hoFunctor.mapIso
    (h.uniqueUpToIso stdSimplex.isTerminalObj₀))).functor.map_injective
    (@Subsingleton.elim _
      (IsDiscrete.subsingleton (C := ((truncation 2).obj Δ[0]).HomotopyCategory) _ _) _ _)

attribute [local instance] derivedMonoidal derivedSymmetric

variable (k : Type u) [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

/-- For the trivial group over a field `k` the Steinberg stack is `Spec k`, and the convolution on
it is the derived tensor product of complexes of vector spaces. -/
def steinbergConcatenationPoint : (pointOfField k).SteinbergConcatenation springerDatumPoint where
  monoidal := derivedMonoidal k
  tensorIso := Iso.refl _
  isCoh_tensor h h' :=
    letI P := isBoundedPseudoCoherent.{u} (DerivedCategory (ModuleCat.{u} k))
    ObjectProperty.prop_tensor (P₁ := P) (P₂ := P) (Q := P) h h'
  isCoh_unit := ObjectProperty.prop_unit
    (isBoundedPseudoCoherent.{u} (DerivedCategory (ModuleCat.{u} k)))

/-- For the trivial group the complexes of vector spaces act on themselves by the derived tensor
product. -/
def surfaceOperatorPoint : DerivedGeometry.SurfaceOperator (steinbergConcatenationPoint k) where
  surface := (pointOfField k).inclObj PUnit.unit
  restrict := (pointOfField k).inclEdge (𝟙 _)
  glue := .mk ((pointOfField k).inclEdge (𝟙 PUnit.unit)).edge (nervePUnit_simplex_eq _ _)
    (nervePUnit_simplex_eq _ _)
  glue_restrict := hoNervePUnit_hom_ext _ _
  action := selfLeftAction (DerivedCategory (ModuleCat.{u} k))
  actionIso := Iso.refl _
  isCoh_action h h' :=
    letI P := isBoundedPseudoCoherent.{u} (DerivedCategory (ModuleCat.{u} k))
    ObjectProperty.prop_tensor (P₁ := P) (P₂ := P) (Q := P) h h'

end SteinbergSanity

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism

open Pretriangulated

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [BraidedCategory S]
  {D : S → Type u₁} [∀ X, Category.{v₁} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (P : PerverseFourFunctorFormalism S D) (A : S) {X : S} [GrpObj A] [IsCommMonObj A]

section

variable [ModObj A X]

/-- Every `A`-equivariant perverse sheaf is unipotently monodromic. -/
theorem unipotentlyMonodromic_of_isEquivariant {M : D X} (hM : (P.perverse X).heart M)
    (h : Nonempty ((P.pullback (ModObj.smul (M := A) (X := X))).obj M ≅
      (P.pullback (snd A X)).obj M)) : P.unipotentlyMonodromic A M :=
  ⟨hM, fun _ hQ _ => hQ M hM h⟩

/-- `P_mon` is closed under extensions in `Perv(X)`: the middle vertex of a distinguished
triangle in the heart whose outer vertices are unipotently monodromic is one. -/
theorem unipotentlyMonodromic_isClosedUnderExtensions (T : Triangle (D X))
    (hT : T ∈ distTriang (D X)) (h₂ : (P.perverse X).heart T.obj₂)
    (h₁ : P.unipotentlyMonodromic A T.obj₁) (h₃ : P.unipotentlyMonodromic A T.obj₃) :
    P.unipotentlyMonodromic A T.obj₂ :=
  ⟨h₂, fun Q hQ hc => hc T hT h₁.1 h₂ h₃.1 (h₁.2 Q hQ hc) (h₃.2 Q hQ hc)⟩

/-- `P_mon` is the smallest class containing the equivariant perverse sheaves and closed under
extensions in `Perv(X)`. -/
theorem unipotentlyMonodromic_le {Q : ObjectProperty (D X)}
    (hQ : ∀ N, (P.perverse X).heart N →
      Nonempty ((P.pullback (ModObj.smul (M := A) (X := X))).obj N ≅
        (P.pullback (snd A X)).obj N) → Q N)
    (hc : ∀ T ∈ distTriang (D X), (P.perverse X).heart T.obj₁ → (P.perverse X).heart T.obj₂ →
      (P.perverse X).heart T.obj₃ → Q T.obj₁ → Q T.obj₃ → Q T.obj₂) :
    P.unipotentlyMonodromic A ≤ Q :=
  fun _ hM => hM.2 Q hQ hc

/-- Exclusion: `P_mon ⊆ Perv(X)`, unipotently monodromic objects are perverse sheaves (objects
of `D(X)` outside the heart, e.g. nonzero shifts of perverse sheaves, are excluded). -/
theorem unipotentlyMonodromic_le_heart : P.unipotentlyMonodromic A ≤ (P.perverse X).heart :=
  fun _ hM => hM.1

end

/-- `pr₂ : A × X → X` is an action of the monoid object `A` on `X` (unital and
associative), the trivial action. -/
@[instance_reducible]
def trivialModObj (X : S) : ModObj A X where
  smul := snd A X
  one_smul := by
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft, whiskerRight_snd,
      selfLeftAction_actionUnitIso, leftUnitor_hom]
  mul_smul := by
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft, whiskerRight_snd,
      selfLeftAction_actionAssocIso, selfLeftAction_actionHomRight, whiskerLeft_snd,
      associator_hom_snd_snd]

/-- Degenerate case: for the trivial action `pr₂ : A × X → X` (an action, `trivialModObj`) every
perverse sheaf is unipotently monodromic. -/
theorem unipotentlyMonodromic_snd {M : D X} (hM : (P.perverse X).heart M) :
    letI := trivialModObj A X
    P.unipotentlyMonodromic A M :=
  letI := trivialModObj A X
  unipotentlyMonodromic_of_isEquivariant P A hM ⟨Iso.refl _⟩

end CategoryTheory.Triangulated.PerverseFourFunctorFormalism

namespace CoxeterMatrix.Realization

variable {k : Type*} [CommRing k] {n : ℕ}

/-- `e₁(1, …, 1) = n + 1`. -/
theorem firstElementarySymmetric_eval_one :
    SymmetricAlgebra.lift (Module.Dual.eval k (Fin (n + 1) → k) fun _ => 1)
      (firstElementarySymmetric k n) = n + 1 := by
  simp only [firstElementarySymmetric, map_sum, SymmetricAlgebra.lift_ι_apply,
    Module.Dual.eval_apply, LinearMap.coe_proj, Function.eval, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]

/-- `e₁` is Mathlib's first elementary symmetric polynomial `esymm (Fin (n + 1)) k 1` under
`Sym(Dual(k^{n+1})) ≃ k[x₁, …, x_{n+1}]` for the dual basis of the standard basis. -/
theorem equivMvPolynomial_firstElementarySymmetric :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (n + 1))).dualBasis
      (firstElementarySymmetric k n) = MvPolynomial.esymm (Fin (n + 1)) k 1 := by
  have h : ∀ i, LinearMap.proj (R := k) (φ := fun _ ↦ k) i =
      (Pi.basisFun k (Fin (n + 1))).dualBasis i := fun i => by
    ext j
    simp only [LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.coe_single, Function.comp_apply,
      Function.eval, Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Pi.basisFun_repr]
  rw [firstElementarySymmetric, map_sum, MvPolynomial.esymm_one]
  exact Finset.sum_congr rfl fun i _ => by rw [h, SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- Degenerate case `n = 0` (`S₁`, one variable): `e₁ = x₁`. -/
theorem firstElementarySymmetric_zero :
    firstElementarySymmetric k 0 =
      SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) 0) := by
  rw [firstElementarySymmetric, Fin.sum_univ_one]

namespace DiagrammaticHeckeModel

variable [IsDomain k] {P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  {hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ}
  {W : Type*} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}

/-- `e₁ = 0` in `DC₁/(e₁)`. -/
theorem map_e1Action (X : EliasKhovanovCategory P hP cs) :
    (Quotient.functor (e1Ideal hP cs)).map (e1Action hP cs X) = 0 := by
  rw [← (Quotient.functor (e1Ideal hP cs)).map_zero X X, Quotient.functor_map_eq_iff]
  exact ⟨𝟙 X, by simp only [sub_zero, Category.comp_id]⟩

/-- A morphism dies in `DC₁/(e₁)` exactly when it is a multiple of `e₁`. -/
theorem map_eq_zero_iff {X Y : EliasKhovanovCategory P hP cs} (f : X ⟶ Y) :
    (Quotient.functor (e1Ideal hP cs)).map f = 0 ↔ ∃ h, f = e1Action hP cs X ≫ h := by
  rw [← (Quotient.functor (e1Ideal hP cs)).map_zero X Y, Quotient.functor_map_eq_iff]
  simp only [e1Ideal, sub_zero]

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization
