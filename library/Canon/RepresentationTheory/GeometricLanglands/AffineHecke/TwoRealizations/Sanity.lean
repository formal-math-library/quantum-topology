import Canon.Lemmas.ComplementaryLemmas.Koszul.PointSheaves
import Canon.Lemmas.ComplementaryLemmas.Koszul.TwoTerm
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations

namespace CategoryTheory

noncomputable section

universe u v u₁ v₁

open Limits MonoidalCategory Triangulated

namespace KoszulModule.ComplementaryLemmas

open _root_.ComplementaryLemmas.KoszulTwoTerm

variable {k : Type*} [CommRing k]

/-- Quasi-isomorphisms can be tested after an exact functor that reflects isomorphisms, for example
an exact embedding in a larger abelian category. -/
theorem quasiIso_iff_map {V : Type*} [AddCommGroup V] [Module k V] {B B' : Type*} [Category* B]
    [Abelian B] [Linear k B] [Category* B'] [Abelian B'] {ρ : V →ₗ[k] (𝟭 B ⟶ 𝟭 B)} (F : B ⥤ B')
    [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms] {M N : KoszulModule ρ}
    (f : M ⟶ N) : quasiIso f ↔ QuasiIso ((F.mapHomologicalComplex _).map f.1) :=
  (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.1 F).symm

section Induced

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] (ρ : k →ₗ[k] (𝟭 C ⟶ 𝟭 C))

theorem app_eq_smul (c : k) (M : C) : (ρ c).app M = c • (ρ 1).app M := by
  rw [← NatTrans.app_smul, ← map_smul, smul_eq_mul, mul_one]

theorem app_eq_conj {M N : C} (e : M ≅ N) : (ρ 1).app M = e.hom ≫ (ρ 1).app N ≫ e.inv := by
  have h := (ρ 1).naturality e.hom
  dsimp at h
  rw [← Category.assoc, h, Category.assoc, e.hom_inv_id, Category.comp_id]

variable [HasZeroObject C]

/-- The complex `M ⟶ M` with its contraction: the module over the Koszul algebra of a line that is
induced from `M`, on which the line acts by `ρ`. -/
def induced (M : C) : KoszulModule ρ where
  complex := twoTerm ((ρ 1).app M)
  ι c := nullHomotopy _ c _
    ((app_eq_smul ρ c _).trans (congrArg (c • ·) (app_eq_conj ρ (isoZero _))))
    ((app_eq_smul ρ c _).trans (congrArg (c • ·) (app_eq_conj ρ (isoNegOne _))))
  ι_add x y i j := add_smul x y _
  ι_smul c x i j := mul_smul c x _
  ι_comp_self x i j l := by
    change (x • contraction _ i j) ≫ (x • contraction _ j l) = 0
    rw [Linear.smul_comp, Linear.comp_smul, contraction_comp, smul_zero, smul_zero]

/-- An object on which the line acts by zero, placed in degree `0`. -/
def constant (N : C) (hN : (ρ 1).app N = 0) : KoszulModule ρ where
  complex := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N
  ι c := Homotopy.ofEq (HomologicalComplex.to_single_hom_ext (by
    change (ρ c).app _ = 0
    rw [app_eq_smul, app_eq_conj ρ (HomologicalComplex.singleObjXSelf _ _ _), hN]
    simp))
  ι_add _ _ _ _ := (add_zero _).symm
  ι_smul c _ _ _ := (smul_zero c).symm
  ι_comp_self _ _ _ _ := comp_zero

/-- A map from `M` to `N` that kills `ρ M`, as a map from the induced module. -/
def toConstant {M N : C} (hN : (ρ 1).app N = 0) (p : M ⟶ N) (hp : (ρ 1).app M ≫ p = 0) :
    induced ρ M ⟶ constant ρ N hN :=
  ⟨projection _ p hp, fun x i j => by
    change (x • contraction ((ρ 1).app M) i j) ≫ (projection ((ρ 1).app M) p hp).f j =
      _ ≫ (0 : _ ⟶ _)
    rw [Linear.smul_comp, contraction_comp_projection, smul_zero]
    exact comp_zero.symm⟩

theorem isFinite_induced (M : C) : isFinite (induced ρ M) :=
  ⟨-1, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_X _ (by lia) (by lia),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => isZero_X _ (by lia) (by lia)⟩

theorem isFinite_constant (N : C) (hN : (ρ 1).app N = 0) : isFinite (constant ρ N hN) :=
  ⟨0, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)⟩

end Induced

section Abelian

variable {B : Type*} [Category* B] [Abelian B] [Linear k B] (ρ : k →ₗ[k] (𝟭 B ⟶ 𝟭 B)) (M : B)

theorem app_cokernel : (ρ 1).app (cokernel ((ρ 1).app M)) = 0 := by
  rw [← cancel_epi (cokernel.π ((ρ 1).app M)), comp_zero]
  exact ((ρ 1).naturality (cokernel.π _)).trans (cokernel.condition _)

/-- The induced module of `M` projects to the quotient of `M` by the action. -/
def toCokernel : induced ρ M ⟶ constant ρ (cokernel ((ρ 1).app M)) (app_cokernel ρ M) :=
  toConstant ρ _ (cokernel.π _) (cokernel.condition _)

/-- If `ρ` acts injectively on `M`, the induced module of `M` is a resolution of the quotient. -/
theorem quasiIso_toCokernel [Mono ((ρ 1).app M)] : quasiIso (toCokernel ρ M) :=
  quasiIso_map_projection _ _ (cokernel.condition _) (𝟭 B) (cokernel.condition ((ρ 1).app M))
    (cokernelIsCokernel _)

end Abelian

open _root_.ComplementaryLemmas.PointSheaves in
/-- The complex `ℚ[X] ⟶ ℚ[X]` with differential `X` is a resolution of `ℚ = ℚ[X] / (X)`. -/
theorem quasiIso_toCokernel_mulX : quasiIso (toCokernel mulX free) :=
  quasiIso_toCokernel _ _

end KoszulModule.ComplementaryLemmas

namespace Triangulated.PerverseFourFunctorFormalism.ComplementaryLemmas

section General

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [BraidedCategory S]
  {D : S → Type u₁} [∀ X, Category.{v₁} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (P : PerverseFourFunctorFormalism S D) (A : S) (X : S) [GrpObj A] [IsCommMonObj A] [ModObj A X]
  {k : Type*} [CommRing k] [∀ X, Linear k (D X)] {a : Type*} [AddCommGroup a] [Module k a]
  (ρ : a →ₗ[k] (𝟭 (P.unipotentlyMonodromic A (X := X)).FullSubcategory ⟶ 𝟭 _))
  [IsTriangulated (D X)]

attribute [local instance] _root_.ComplementaryLemmas.HeartAbelian.abelianFullSubcategory

/-- The cohomology of a complex in `P^eq`, in the category of perverse sheaves. -/
def cohomology (n : ℤ) : P.EquivariantMonodromic A X ρ ⥤ (P.perverse X).heart.FullSubcategory where
  obj F := (((toPerverse P A X).mapHomologicalComplex _).obj F.obj.complex).homology n
  map f :=
    HomologicalComplex.homologyMap (((toPerverse P A X).mapHomologicalComplex _).map f.hom.1) n
  map_id _ := by
    refine Eq.trans ?_ (HomologicalComplex.homologyMap_id _ n)
    exact congrArg (HomologicalComplex.homologyMap · n) (Functor.map_id _ _)
  map_comp _ _ := by
    refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
    exact congrArg (HomologicalComplex.homologyMap · n) (Functor.map_comp _ _ _)

theorem equivariantQuasiIso_iff {F G : P.EquivariantMonodromic A X ρ} (f : F ⟶ G) :
    equivariantQuasiIso P A X ρ f ↔ ∀ n, IsIso ((cohomology P A X ρ n).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun n => quasiIsoAt_iff_isIso_homologyMap _ n)

/-- A map of `P^eq` becomes invertible in `D(P^eq)` if and only if it induces isomorphisms on all
cohomology objects. So a complex becomes zero if and only if it is an exact sequence of perverse
sheaves. -/
theorem isIso_map_iff {F G : P.EquivariantMonodromic A X ρ} (f : F ⟶ G) :
    IsIso ((equivariantQuasiIso P A X ρ).Q.map f) ↔ ∀ n, IsIso ((cohomology P A X ρ n).map f) := by
  refine ⟨fun h n => ?_, fun h => (equivariantQuasiIso P A X ρ).Q_inverts f
    ((equivariantQuasiIso_iff P A X ρ f).2 h)⟩
  let L := Localization.Construction.lift (cohomology P A X ρ n) fun _ _ g hg =>
    (equivariantQuasiIso_iff P A X ρ g).1 hg n
  have e : (equivariantQuasiIso P A X ρ).Q ⋙ L = cohomology P A X ρ n :=
    Localization.Construction.fac _ _
  rw [← e]
  exact inferInstanceAs (IsIso (L.map ((equivariantQuasiIso P A X ρ).Q.map f)))

end General

section Point

open _root_.ComplementaryLemmas.PointSheaves _root_.ComplementaryLemmas.Perverse

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.ComplementaryLemmas.HeartAbelian.abelianFullSubcategory
attribute [local instance] pointAction

/-- The projection of the complex `ℚ[X] ⟶ ℚ[X]` to `ℚ`, in `P^eq`. -/
def resolution :
    (⟨_, KoszulModule.ComplementaryLemmas.isFinite_induced logMonodromy (single.obj free)⟩ :
      modules.EquivariantMonodromic (𝟙_ PointCategory) .point logMonodromy) ⟶
    ⟨_, KoszulModule.ComplementaryLemmas.isFinite_constant logMonodromy _ logMonodromy_residue⟩ :=
  ObjectProperty.homMk (KoszulModule.ComplementaryLemmas.toConstant logMonodromy logMonodromy_residue
    toResidue logMonodromy_comp_toResidue)

/-- In `D(P^eq)` the complex `ℚ[X] ⟶ ℚ[X]` with differential `X` is isomorphic to `ℚ`. -/
theorem isIso_resolution :
    IsIso ((equivariantQuasiIso modules (𝟙_ PointCategory) .point logMonodromy).Q.map resolution) := by
  refine MorphismProperty.Q_inverts _ _ ?_
  have := shortExact_free.mono_f
  exact _root_.ComplementaryLemmas.KoszulTwoTerm.quasiIso_map_projection _ _ logMonodromy_comp_toResidue
    _root_.ComplementaryLemmas.PointSheaves.inclusion inclusion_comp shortExact_free.gIsCokernel

end Point

end Triangulated.PerverseFourFunctorFormalism.ComplementaryLemmas

end

end CategoryTheory
