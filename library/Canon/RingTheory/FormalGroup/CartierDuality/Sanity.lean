import Canon.RingTheory.FormalGroup.CartierDuality
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.NormNum

noncomputable section

namespace CartierDuality.Sanity

open CategoryTheory Limits MonoidalCategory Opposite TensorProduct
open scoped MonObj

universe u v

/-- The group algebra `ℤ[G]`, with basis the group-like elements `g` and the finite
subsets of `G` as directed family, lies in `Clg_ℤ`. -/
theorem groupAlgebra_hasFiniteSubcoalgebraBasis (G : Type) [Group G] :
    Coalgebra.HasFiniteSubcoalgebraBasis ℤ (MonoidAlgebra ℤ G) := by
  refine ⟨inferInstance, G, MonoidAlgebra.basis G ℤ, {K | K.Finite}, fun K hK ↦ hK,
    fun K hK L hL ↦ ⟨K ∪ L, hK.union hL, Set.subset_union_left, Set.subset_union_right⟩,
    Set.eq_univ_of_forall fun g ↦ ⟨{g}, Set.finite_singleton g, Set.mem_singleton g⟩,
    fun K _ ↦ ?_⟩
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  have hmem : MonoidAlgebra.basis G ℤ g ∈ Submodule.span ℤ (MonoidAlgebra.basis G ℤ '' K) :=
    Submodule.subset_span ⟨g, hg, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨⟨_, hmem⟩ ⊗ₜ ⟨_, hmem⟩, ?_⟩
  simp

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- `ℤ[ℤ] = ℤ[T, T⁻¹]`, the coordinate ring of `𝔾_m`. -/
abbrev LaurentInt : Type := MonoidAlgebra ℤ (Multiplicative ℤ)

/-- `ℤ[ℤ]` as an object of `GClg_ℤ`. -/
def groupAlgebraInt : FiniteSubcoalgebraHopfAlgCat.{0, 0} ℤ :=
  ⟨HopfAlgCat.of ℤ LaurentInt, groupAlgebra_hasFiniteSubcoalgebraBasis _⟩

/-- The group algebra `ℤ[S₃]` of a nonabelian group is a group object in `Clg_ℤ`. -/
theorem groupAlgebra_perm_mem :
    ∃ U : FiniteSubcoalgebraHopfAlgCat.{0, 0} ℤ, U.obj = HopfAlgCat.of ℤ (MonoidAlgebra ℤ S3) :=
  ⟨⟨_, groupAlgebra_hasFiniteSubcoalgebraBasis S3⟩, rfl⟩

/-- Non-instance: `ℤ[S₃]` is not commutative, so it is not a commutative group object in
`Clg_ℤ` (although it is cocommutative). -/
theorem groupAlgebra_perm_not_comm :
    ¬ ∃ U : FiniteSubcoalgebraCommHopfAlgCat.{0, 0} ℤ,
      U.obj.obj = HopfAlgCat.of ℤ (MonoidAlgebra ℤ S3) := by
  rintro ⟨⟨⟨H, hH⟩, hc⟩, h⟩
  dsimp only at h
  subst h
  have e : MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℤ) *
      MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 =
      MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 *
        MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := hc _ _
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at e
  exact absurd (MonoidAlgebra.single_left_injective one_ne_zero e) (by decide)

/-- `ℤ[ℤ]` is a commutative group object in `Clg_ℤ`. -/
theorem groupAlgebraInt_mem_comm :
    ∃ U : FiniteSubcoalgebraCommHopfAlgCat.{0, 0} ℤ, U.obj = groupAlgebraInt :=
  ⟨⟨groupAlgebraInt, fun x y ↦ @mul_comm LaurentInt _ x y⟩, rfl⟩

section AIT

variable {A : Type u} [CommRing A] [CartesianMonoidalCategory (PseudobasisAlgCat.{u, v} A)ᵒᵖ]

/-- Degenerate case: the chosen initial object of `AIT_A` (the coproduct of nothing) is a cogroup
object. -/
theorem initial_mem_cogrp : ∃ X : CogrpPseudobasisAlgCat.{u, v} A, X.unop.X = 𝟙_ _ :=
  ⟨op ⟨𝟙_ _⟩, rfl⟩

/-- Characterisation: for a morphism `φ : X → X'` of `CAIT_A` (an `AIT_A`-map compatible with the
comultiplications, counits and coinverses), precomposition with `φ` is a group homomorphism
`AIT_A(X', Y) → AIT_A(X, Y)` of the hom-groups (`f * g = ∇(f ⊔ g)μ`, `f⁻¹ = f ∘ ι`): it preserves
products and inverses. -/
theorem comp_hom_mul_inv {X X' : CogrpPseudobasisAlgCat.{u, v} A} (φ : X ⟶ X')
    (Y : PseudobasisAlgCat.{u, v} A) (f g : op Y ⟶ X'.unop.X) :
    (f * g) ≫ φ.unop.hom.hom = (f ≫ φ.unop.hom.hom) * (g ≫ φ.unop.hom.hom) ∧
      f⁻¹ ≫ φ.unop.hom.hom = (f ≫ φ.unop.hom.hom)⁻¹ :=
  ⟨MonObj.mul_comp _ _ _, GrpObj.inv_comp _ _⟩

variable [BraidedCategory (PseudobasisAlgCat.{u, v} A)ᵒᵖ]

/-- Degenerate case: the initial object of `AIT_A` is a cocommutative cogroup object. -/
theorem initial_mem_cocomm :
    ∃ X : CocommCogrpPseudobasisAlgCat.{u, v} A, X.obj.unop.X = 𝟙_ _ :=
  ⟨⟨op ⟨𝟙_ _⟩, inferInstance⟩, rfl⟩

/-- Characterisation: for `X ∈ CcAIT_A` all the groups `AIT_A(X, Y)` are abelian. -/
theorem hom_mul_comm (X : CocommCogrpPseudobasisAlgCat.{u, v} A) (Y : PseudobasisAlgCat.{u, v} A)
    (f g : op Y ⟶ X.obj.unop.X) : f * g = g * f := by
  have := X.property
  exact mul_comm f g

end AIT

/-- Degenerate case: base change along the identity of `A` returns `U`, `A ⊗_A U ≅ U` as Hopf
algebras. -/
theorem baseChange_self {A : Type u} [CommRing A] (U : FiniteSubcoalgebraHopfAlgCat.{u, u} A) :
    Nonempty (FiniteSubcoalgebraHopfAlgCat.baseChange A U ≅ HopfAlgCat.of A U.obj) :=
  ⟨(Bialgebra.TensorProduct.lid A U.obj).toHopfAlgIso⟩

/-- The antipode of `ℚ ⊗ ℤ[ℤ]` is `1 ⊗ ι`: it sends `1 ⊗ T` to `1 ⊗ T⁻¹`. -/
theorem baseChange_antipode :
    HopfAlgebra.antipode ℚ (A := FiniteSubcoalgebraHopfAlgCat.baseChange ℚ groupAlgebraInt)
      ((1 : ℚ) ⊗ₜ[ℤ] MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ)) =
      (1 : ℚ) ⊗ₜ[ℤ] MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) (1 : ℤ) := by
  change AlgebraTensorModule.map (HopfAlgebra.antipode ℚ) (HopfAlgebra.antipode ℤ)
    ((1 : ℚ) ⊗ₜ[ℤ] (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ) : LaurentInt)) = _
  rw [AlgebraTensorModule.map_tmul, MonoidAlgebra.antipode_single]
  rfl

section Formal

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

/-- `Spec ℤ = Hom(ℤ, -)`. -/
abbrev specInt : CommRingCat.{0} ⥤ Type := coyoneda.obj (op (CommRingCat.of ℤ))

/-- The unique object of `Discrete PUnit` is terminal. -/
def isTerminalStar : IsTerminal (⟨PUnit.unit⟩ : Discrete PUnit.{1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ⟨⟨rfl⟩⟩) fun _ _ ↦ rfl

/-- Degenerate case: over `Spec ℤ` the trivial group (the base itself, the colimit of a
one-object diagram of affine schemes) is a formal group scheme. -/
theorem trivial_mem_formalGroupScheme :
    ∃ G : FormalGroupScheme specInt, G.obj = CommGrp.trivial (Over specInt) :=
  ⟨⟨CommGrp.trivial _, Discrete PUnit.{1}, inferInstance, inferInstance,
    (Functor.const _).obj (op (CommRingCat.of ℤ)), coconeOfDiagramTerminal isTerminalStar _,
    ⟨colimitOfDiagramTerminal isTerminalStar _⟩, ⟨Iso.refl _⟩⟩, rfl⟩

/-- Characterisation: a formal group scheme has at most one point over the zero ring (every
`Hom(R, -)` has one and filtered colimits keep it); so a group functor like `R ↦ ℤ/2` is not
formal. -/
theorem subsingleton_zero (S : CommRingCat.{u} ⥤ Type u) (G : FormalGroupScheme S) :
    Subsingleton (G.obj.X.left.obj (CommRingCat.of PUnit)) := by
  obtain ⟨J, _, _, D, c, ⟨hc⟩, ⟨e⟩⟩ := G.property
  let Z := CommRingCat.of.{u} PUnit
  have hc' := isColimitOfPreserves ((evaluation _ (Type u)).obj Z) hc
  have key : Subsingleton (c.pt.obj Z) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc' x
    obtain ⟨j', b, rfl⟩ := Types.jointly_surjective_of_isColimit hc' y
    change (c.ι.app j).app Z a = (c.ι.app j').app Z b
    rw [← c.w (IsFiltered.leftToMax j j'), ← c.w (IsFiltered.rightToMax j j')]
    simp only [NatTrans.comp_app, types_comp_apply]
    congr 1
  exact ⟨fun x y ↦ (e.app Z).toEquiv.symm.injective (Subsingleton.elim _ _)⟩

/-- Over a field `k` the constant formal group scheme `G_S` has points `S(k) × G`
(`Spec k` is a point, so a locally constant map `Spec k → G` is an element of `G`). -/
theorem constantFormalGroupScheme_points_field (S : CommRingCat.{u} ⥤ Type u) (G : Type u)
    [CommGroup G] [Finite G] (k : Type u) [Field k] :
    Nonempty ((constantFormalGroupScheme S G).X.left.obj (CommRingCat.of k) ≃
      S.obj (CommRingCat.of k) × G) :=
  ⟨(Equiv.prodCongr (Equiv.refl (S.obj (CommRingCat.of k)))
    { toFun f := f default
      invFun g := LocallyConstant.const _ g
      left_inv f := LocallyConstant.ext fun p ↦ by simp [Subsingleton.elim p default]
      right_inv _ := rfl } :
    S.obj (CommRingCat.of k) × LocallyConstant (PrimeSpectrum k) G ≃ _)⟩

/-- Degenerate case: over the zero ring `G_S` has only the points of the base, `G_S(0) ≃ S(0)`
(`Spec 0` is empty, so `G(Spec 0)` is a point), unlike the constant functor with value `G`. -/
theorem constantFormalGroupScheme_points_zero (S : CommRingCat.{u} ⥤ Type u) (G : Type u)
    [CommGroup G] [Finite G] :
    Nonempty ((constantFormalGroupScheme S G).X.left.obj (CommRingCat.of PUnit) ≃
      S.obj (CommRingCat.of PUnit)) :=
  letI : Unique (LocallyConstant (PrimeSpectrum PUnit.{u + 1}) G) :=
    ⟨⟨1⟩, fun _ ↦ LocallyConstant.ext fun p ↦ isEmptyElim p⟩
  ⟨(Equiv.prodUnique (S.obj (CommRingCat.of PUnit)) (LocallyConstant (PrimeSpectrum PUnit) G) :
    S.obj (CommRingCat.of PUnit) × LocallyConstant (PrimeSpectrum PUnit) G ≃ _)⟩

/-- Degenerate case: the constant formal group scheme of the trivial group is the base itself:
the structure map `1_S → S` is an isomorphism. -/
theorem constantFormalGroupScheme_trivial (S : CommRingCat.{u} ⥤ Type u) :
    IsIso (constantFormalGroupScheme S PUnit.{u + 1}).X.hom := by
  have (R : CommRingCat.{u}) : IsIso ((constantFormalGroupScheme S PUnit.{u + 1}).X.hom.app R) :=
    (isIso_iff_bijective _).mpr
      ⟨fun x y h ↦ Prod.ext h (LocallyConstant.ext (X := PrimeSpectrum R) fun _ ↦ rfl),
        fun s ↦ ⟨(s, 1), rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

end Formal

/-- Agreement: the points functor `B ↦ Alg_A(H, B)` of a commutative Hopf algebra is an affine
group scheme, corepresented by `H`. -/
theorem pointsFunctor_mem {A : Type u} [CommRing A] (H : Type u) [CommRing H]
    [HopfAlgebra A H] : ∃ G : AffineGroupScheme A, G.obj = HopfAlgebra.pointsFunctor A H :=
  ⟨⟨HopfAlgebra.pointsFunctor A H, Functor.IsCorepresentable.mk' (X := CommAlgCat.of A H)
    (NatIso.ofComponents (fun B ↦ Equiv.toIso (opEquiv (op B) (op (CommAlgCat.of A H))).symm)
      fun _ ↦ rfl)⟩, rfl⟩

/-- `𝔾_m(ℚ) = ℚ^×` is nontrivial: `T ↦ 2` and `T ↦ 1` are distinct points. -/
theorem multiplicative_points_nontrivial :
    Nontrivial ((HopfAlgebra.pointsFunctor ℤ LaurentInt).obj (CommAlgCat.of ℤ ℚ)) := by
  let χ : Multiplicative ℤ →* ℚ :=
    (Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
  refine ⟨⟨(CommAlgCat.ofHom (MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ) χ)).op,
    (CommAlgCat.ofHom (MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ) 1)).op, fun h ↦ ?_⟩⟩
  have : MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ) χ
      (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
      MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ) 1
        (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) :=
    congrArg (fun f : op (CommAlgCat.of ℤ ℚ) ⟶ op (CommAlgCat.of ℤ LaurentInt) ↦
      f.unop.hom (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)) h
  rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single] at this
  norm_num [χ] at this

/-- Non-instance: the constant functor with value `ℤ/2` is not an affine group scheme: a
corepresentable functor has exactly one value on the zero algebra. -/
theorem const_not_mem :
    ¬ ∃ G : AffineGroupScheme ℤ,
      G.obj = (Functor.const (CommAlgCat.{0} ℤ)).obj (GrpCat.of (Multiplicative (ZMod 2))) := by
  rintro ⟨⟨G, hG⟩, h⟩
  dsimp only at h
  subst h
  obtain ⟨X, ⟨e⟩⟩ := hG.has_corepresentation
  have hsub : Subsingleton (X ⟶ CommAlgCat.of ℤ PUnit) :=
    ⟨fun f g ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have := (e.homEquiv (Y := CommAlgCat.of ℤ PUnit)).symm.injective
    (hsub.elim ((e.homEquiv (Y := CommAlgCat.of ℤ PUnit)).symm (Multiplicative.ofAdd (0 : ZMod 2)))
      ((e.homEquiv (Y := CommAlgCat.of ℤ PUnit)).symm (Multiplicative.ofAdd (1 : ZMod 2))))
  have h2 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd this
  exact absurd h2 (by decide)

/-- `𝔾_m = Hom(ℤ[T, T⁻¹], -)` lies in Hazewinkel's `GA_ℤ`: `ℤ[ℤ]` satisfies the finiteness
condition of `Clg_ℤ`. -/
theorem multiplicative_mem :
    ∃ G : FiniteSubcoalgebraAffineGroupScheme ℤ,
      G.obj.obj = HopfAlgebra.pointsFunctor ℤ LaurentInt := by
  obtain ⟨G, hG⟩ := pointsFunctor_mem (A := ℤ) LaurentInt
  obtain ⟨-, I, u, 𝒦, h₁, h₂, h₃, h₄⟩ := groupAlgebra_hasFiniteSubcoalgebraBasis (Multiplicative ℤ)
  exact ⟨⟨G, LaurentInt, inferInstance, inferInstance, I, u, 𝒦, h₁, h₂, h₃, h₄, ⟨eqToIso hG⟩⟩,
    hG⟩

/-- `𝔾_m` is commutative, an object of `GA_ℤ^c` (its groups of points are abelian). -/
theorem multiplicative_mem_comm :
    ∃ G : FiniteSubcoalgebraCommAffineGroupScheme ℤ,
      G.obj.obj.obj = HopfAlgebra.pointsFunctor ℤ LaurentInt := by
  obtain ⟨⟨⟨F, hF⟩, hF'⟩, h⟩ := multiplicative_mem
  dsimp only at h
  subst h
  exact ⟨⟨⟨⟨_, hF⟩, hF'⟩, fun B x y ↦
    @mul_comm (op B ⟶ op (CommAlgCat.of ℤ LaurentInt)) _ x y⟩, rfl⟩

section FunctionsOnGroup

variable (R : Type) [CommRing R] (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The indicator function `e_g ∈ R^G` of `g`. -/
abbrev ind (g : G) : G → R := Pi.single g 1

omit [Group G] [Fintype G] in
/-- `e_a e_b = δ_{ab} e_a`. -/
lemma ind_mul_ind (a b : G) : ind R G a * ind R G b = if a = b then ind R G a else 0 := by
  funext x
  simp only [Pi.mul_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The comultiplication of `R^G`, dual to the multiplication of `G`:
`e_k ↦ Σ_g e_g ⊗ e_{g⁻¹k}`. -/
def funComul : (G → R) →ₗ[R] (G → R) ⊗[R] (G → R) :=
  (Pi.basisFun R G).constr R fun k ↦ ∑ g, ind R G g ⊗ₜ ind R G (g⁻¹ * k)

/-- `R^G` with `Δ e_k = Σ_g e_g ⊗ e_{g⁻¹k}` and `ε f = f(1)`. -/
@[instance_reducible]
def funCoalgebraStruct : CoalgebraStruct R (G → R) where
  comul := funComul R G
  counit := LinearMap.proj 1

attribute [local instance] funCoalgebraStruct

/-- `Δ e_k = Σ_g e_g ⊗ e_{g⁻¹k}`. -/
lemma comul_ind (k : G) : CoalgebraStruct.comul (R := R) (ind R G k) =
    ∑ g, ind R G g ⊗ₜ ind R G (g⁻¹ * k) := by
  change funComul R G _ = _
  rw [funComul, show ind R G k = Pi.basisFun R G k from (Pi.basisFun_apply R G k).symm,
    Module.Basis.constr_basis]

/-- `ε f = f(1)`. -/
lemma counit_apply (f : G → R) : CoalgebraStruct.counit (R := R) f = f 1 := rfl

/-- `R^G` is a coalgebra. -/
@[instance_reducible]
def funCoalgebra : Coalgebra R (G → R) where
  coassoc := by
    ext k
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply,
      LinearEquiv.coe_coe]
    simp only [comul_ind, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sum_tmul,
      tmul_sum, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    ext k
    simp [comul_ind, counit_apply, Pi.single_apply, ite_tmul]
  lTensor_counit_comp_comul := by
    ext k
    simp [comul_ind, counit_apply, Pi.single_apply, tmul_ite, inv_mul_eq_one, eq_comm]

attribute [local instance] funCoalgebra

/-- `R^G` is a bialgebra (`Δ` and `ε` are multiplicative). -/
@[instance_reducible]
def funBialgebra : Bialgebra R (G → R) where
  counit_one := rfl
  mul_compr₂_counit := by ext; rfl
  comul_one := by
    rw [← Finset.univ_sum_single (1 : G → R)]
    simp only [Pi.one_apply, map_sum, comul_ind]
    rw [Finset.sum_comm]
    have h1 : ∑ y, ind R G y = 1 := Finset.univ_sum_single 1
    have h : ∀ x : G, ∑ a, ind R G (x⁻¹ * a) = 1 := fun x ↦
      (Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun k ↦ ind R G k)).trans h1
    simp_rw [← tmul_sum, h, ← sum_tmul, h1, Algebra.TensorProduct.one_def]
  mul_compr₂_comul := by
    ext k l
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply]
    rw [ind_mul_ind]
    simp only [comul_ind, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ind_mul_ind,
      ite_tmul, tmul_ite]
    split_ifs with h
    · subst h
      simp [comul_ind]
    · rw [map_zero]; symm
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro j _
      split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd (mul_left_cancel h1) h)

attribute [local instance] funBialgebra

omit [Fintype G] in
/-- The antipode `f ↦ f ∘ (·)⁻¹` sends `e_x` to `e_{x⁻¹}`. -/
lemma funLeft_ind (x : G) :
    LinearMap.funLeft R R (fun g : G ↦ g⁻¹) (ind R G x) = ind R G x⁻¹ := by
  funext y
  simp [LinearMap.funLeft_apply, Pi.single_apply, inv_eq_iff_eq_inv]

/-- `Σ_x e_{x⁻¹} = 1`. -/
lemma sum_ind_inv : ∑ x : G, ind R G x⁻¹ = 1 :=
  (Equiv.sum_comp (Equiv.inv G) (fun k ↦ ind R G k)).trans (Finset.univ_sum_single 1)

/-- The commutative Hopf algebra `R^G` of functions on a finite group `G`, with antipode
`f ↦ f ∘ (·)⁻¹`; it is cocommutative only for abelian `G`. -/
@[instance_reducible]
def funHopfAlgebra : HopfAlgebra R (G → R) where
  antipode := LinearMap.funLeft R R (fun g : G ↦ g⁻¹)
  mul_antipode_rTensor_comul := by
    ext k y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply]
    simp only [comul_ind, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply, funLeft_ind,
      ind_mul_ind, counit_apply, left_eq_mul, Finset.sum_ite_irrel]
    by_cases hk : k = 1
    · subst hk; simpa using congrFun (sum_ind_inv R G) y
    · simp [hk]
  mul_antipode_lTensor_comul := by
    ext k
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply]
    simp only [comul_ind, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply, funLeft_ind,
      ind_mul_ind, counit_apply, mul_inv_rev, inv_inv]
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk]

attribute [local instance] funHopfAlgebra

/-- The finite constant group scheme `S₃ = Hom(ℤ^{S₃}, -)` lies in Hazewinkel's `GA_ℤ`:
`ℤ^{S₃}` is commutative (not cocommutative), free of finite rank, and its whole basis spans a
subcoalgebra. -/
theorem funPerm_mem :
    ∃ G : FiniteSubcoalgebraAffineGroupScheme ℤ,
      G.obj.obj = HopfAlgebra.pointsFunctor ℤ (S3 → ℤ) := by
  obtain ⟨G, hG⟩ := pointsFunctor_mem (A := ℤ) (S3 → ℤ)
  have hp : ∀ a : S3 → ℤ, a ∈ Submodule.span ℤ (Pi.basisFun ℤ S3 '' Set.univ) := fun a ↦ by
    rw [Set.image_univ, (Pi.basisFun ℤ S3).span_eq]
    exact Submodule.mem_top
  refine ⟨⟨G, S3 → ℤ, inferInstance, inferInstance, S3, Pi.basisFun ℤ S3, {Set.univ},
    by simp [Set.toFinite], by rintro _ rfl _ rfl; exact ⟨_, rfl, subset_rfl, subset_rfl⟩,
    by simp, ?_, ⟨eqToIso hG⟩⟩, hG⟩
  rintro K rfl x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b => exact ⟨⟨a, hp a⟩ ⊗ₜ ⟨b, hp b⟩, rfl⟩
  | add x y hx hy => exact add_mem hx hy

/-- Non-instance: the points of `S₃ = Hom(ℤ^{S₃}, -)` are not abelian (over `ℤ` the evaluations at
the transpositions `(0 1)` and `(1 2)` do not commute), so this object of `GA_ℤ` is not in
`GA_ℤ^c`. -/
theorem funPerm_not_mem_comm :
    ¬ ∃ G : FiniteSubcoalgebraCommAffineGroupScheme ℤ,
      G.obj.obj.obj = HopfAlgebra.pointsFunctor ℤ (S3 → ℤ) := by
  rintro ⟨⟨⟨⟨G, hG₀⟩, hG⟩, hc⟩, h⟩
  dsimp only at h
  subst h
  let ev (a : S3) : op (CommAlgCat.of ℤ ℤ) ⟶ op (CommAlgCat.of ℤ (S3 → ℤ)) :=
    (CommAlgCat.ofHom (Pi.evalAlgHom ℤ (fun _ ↦ ℤ) a)).op
  have e₀ : CartesianMonoidalCategory.lift (ev (Equiv.swap 0 1)) (ev (Equiv.swap 1 2)) ≫
      μ[op (CommAlgCat.of ℤ (S3 → ℤ))] =
      CartesianMonoidalCategory.lift (ev (Equiv.swap 1 2)) (ev (Equiv.swap 0 1)) ≫ μ :=
    hc (CommAlgCat.of ℤ ℤ) (ev (Equiv.swap 0 1)) (ev (Equiv.swap 1 2))
  have e := congrArg (fun f : op (CommAlgCat.of ℤ ℤ) ⟶ op (CommAlgCat.of ℤ (S3 → ℤ)) ↦
    f.unop.hom (ind ℤ S3 (Equiv.swap 0 1 * Equiv.swap 1 2))) e₀
  simp only [ev, unop_comp, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom,
    Quiver.Hom.unop_op, CommAlgCat.hom_ofHom, CommAlgCat.mul_op_of_unop_hom, AlgHom.coe_comp,
    Function.comp_apply] at e
  have hΔ (x : S3 → ℤ) : Bialgebra.comulAlgHom ℤ (S3 → ℤ) x = CoalgebraStruct.comul (R := ℤ) x :=
    rfl
  simp only [hΔ, comul_ind, map_sum] at e
  simp [Pi.single_apply] at e
  rw [Fintype.sum_eq_single (Equiv.swap 0 1) fun x hx ↦ by simp [Ne.symm hx],
    Fintype.sum_eq_single (Equiv.swap 1 2) fun x hx ↦ by simp [Ne.symm hx]] at e
  simp at e
  exact absurd e (by decide)

end FunctionsOnGroup

end CartierDuality.Sanity

