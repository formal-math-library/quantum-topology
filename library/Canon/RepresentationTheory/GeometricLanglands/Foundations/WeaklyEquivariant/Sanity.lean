import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Finite
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Cohomology
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Connected
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.OperatorModule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Pi
import Canon.RepresentationTheory.GeometricLanglands.Foundations.Conventions.Sanity
import Canon.RepresentationTheory.GeometricLanglands.Foundations.WeaklyEquivariant
import Mathlib.CategoryTheory.Limits.Shapes.Products

section

universe v u

open ComplementaryLemmas.RegularFunctions CategoryTheory DiffOpCat HopfAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section TensorObject

open Limits TensorProduct

namespace ComplementaryLemmas

/-- A coproduct of copies of `X` over a basis of `V` is a tensor product of `V` and `X`. -/
noncomputable def tensorObjectOfBasis {k C : Type*} [Field k] [Category* C] [Preadditive C]
    [Linear k C] {V ι : Type*} [AddCommGroup V] [Module k V] (b : Module.Basis ι k V) (X : C)
    [HasCoproduct fun _ : ι ↦ X] : TensorObject k V X where
  obj := ∐ fun _ : ι ↦ X
  incl := b.constr k (Sigma.ι fun _ : ι ↦ X)
  desc φ := Sigma.desc fun i ↦ φ (b i)
  incl_desc φ v := by
    have h : (Linear.rightComp k X (Sigma.desc fun i ↦ φ (b i))) ∘ₗ
        b.constr k (Sigma.ι fun _ : ι ↦ X) = φ := b.ext fun i ↦ by
      simp [Module.Basis.constr_basis]
    exact LinearMap.congr_fun h v
  hom_ext h := Sigma.hom_ext _ _ fun i ↦ by
    have := h (b i)
    rwa [Module.Basis.constr_basis] at this

/-- The tensor product of vector spaces is the tensor product in the category of vector spaces. -/
noncomputable def tensorObjectModuleCat {k : Type*} [Field k] (V : Type v) [AddCommGroup V]
    [Module k V] (X : ModuleCat.{v} k) : TensorObject k V X where
  obj := ModuleCat.of k (X ⊗[k] V)
  incl :=
    { toFun v := ModuleCat.ofHom ((TensorProduct.mk k X V).flip v)
      map_add' v w := by rw [map_add]; rfl
      map_smul' c v := by rw [map_smul]; rfl }
  desc φ := ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.flip (ModuleCat.homLinearEquiv (S := k).toLinearMap ∘ₗ φ)))
  incl_desc φ v := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    simp)
  hom_ext h := ModuleCat.hom_ext (TensorProduct.ext' fun x v ↦
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h v)) x)

/-- A linear form on two tensor products of the same data. -/
theorem TensorObject.desc_incl_apply {k C : Type*} [Field k] [Category* C] [Preadditive C]
    [Linear k C] {V : Type*} [AddCommGroup V] [Module k V] {X : C} (T T' : TensorObject k V X)
    (ℓ : Module.Dual k V) : T.desc T'.incl ≫ T'.apply ℓ = T.apply ℓ :=
  T.hom_ext fun v ↦ by
    rw [← Category.assoc, T.incl_desc, TensorObject.apply, T'.incl_desc, TensorObject.apply,
      T.incl_desc]

/-- The values of a linear form on a tensor product of vector spaces. -/
theorem tensorObjectModuleCat_apply {k : Type*} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X : ModuleCat.{v} k} (ℓ : Module.Dual k V) (t : X ⊗[k] V) :
    ((tensorObjectModuleCat V X).apply ℓ).hom t = TensorProduct.rid k X (ℓ.lTensor X t) := by
  let F : X ⊗[k] V →ₗ[k] X := ((tensorObjectModuleCat V X).apply ℓ).hom
  have h : F = (TensorProduct.rid k X).toLinearMap ∘ₗ ℓ.lTensor X := TensorProduct.ext' fun x v ↦ by
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((tensorObjectModuleCat V X).incl_desc (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X) ∘ₗ ℓ) v)) x
  exact LinearMap.congr_fun h t

section ModuleCat

variable {k K : Type v} [Field k] [Group K] {S : RegularFunctions k K} {X : ModuleCat.{v} k}

/-- An action on an object of the category of vector spaces as a representation. -/
noncomputable def endRepresentation (ρ : K →* End X) : Representation k K X :=
  (ModuleCat.endRingEquiv X : End X →* Module.End k X).comp ρ

/-- **In the category of vector spaces** an action on an object is algebraic exactly when it is an
algebraic representation. -/
theorem actsAlgebraically_iff {ρ : K →* End X} {a : PointDerivation k S.Ring → End X} :
    S.ActsAlgebraically ρ a ↔ S.IsAlgebraic (endRepresentation ρ) fun ξ ↦ (a ξ).hom := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨T, c, hρ, ha⟩
    let T' := tensorObjectModuleCat S.Ring X
    refine RegularFunctions.isAlgebraic_of_forall_exists fun v ↦
      ⟨(c ≫ T.desc T'.incl).hom v, fun x ↦ ?_, fun ξ ↦ ?_⟩
    · refine (tensorObjectModuleCat_apply _ _).symm.trans ?_
      change ((c ≫ T.desc T'.incl) ≫ T'.apply _).hom v = (ρ x).hom v
      rw [Category.assoc, T.desc_incl_apply T', hρ]
    · refine (tensorObjectModuleCat_apply _ _).symm.trans ?_
      change ((c ≫ T.desc T'.incl) ≫ T'.apply _).hom v = (a ξ).hom v
      rw [Category.assoc, T.desc_incl_apply T', ha]
  · refine ⟨tensorObjectModuleCat S.Ring X, ModuleCat.ofHom h.comodule.coact,
      fun x ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_),
      fun ξ ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)⟩
    · exact ((h.isExpansion_coact v).1 x).symm.trans (tensorObjectModuleCat_apply _ _).symm
    · exact ((h.isExpansion_coact v).2 ξ).symm.trans (tensorObjectModuleCat_apply _ _).symm

end ModuleCat

end ComplementaryLemmas

end TensorObject

namespace LieAlgebra.GKAction

section General

variable {k g K : Type*} {A : Type u} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} [CommRing A] [Algebra k A] {a : GKAction P A}

/-- The zero vector field is the zero operator. -/
theorem derivationOp_zero' : derivationOp (0 : Derivation k A A) = 0 :=
  Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- Translations are `σ`-semilinear over `O_Y`: `κ (f m) = σ(κ)(f) κ(m)`.
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.act_mulOp_smul (M : a.WeaklyEquivariantDModule) (κ : K) (f : A)
    (m : M.obj) : M.act κ (mulOp k A f • m) = mulOp k A (a.groupAction κ f) • M.act κ m := by
  obtain ⟨Q, hQ, hm⟩ := M.act_smul κ (mulOp k A f)
  rw [hm]
  congr 1
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  rw [hQ]
  change a.groupAction κ (f * (a.groupAction κ).symm x) = a.groupAction κ f * x
  rw [map_mul, AlgEquiv.apply_symm_apply]

/-- The infinitesimal action is `K`-equivariant: `Lie_{Ad κ ξ} ∘ κ = κ ∘ Lie_ξ`.
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.lie_Ad (M : a.WeaklyEquivariantDModule) (κ : K)
    (ξ : PointDerivation k P.regular.Ring) (m : M.obj) :
    M.lie (PointDerivation.adjoint (P.regular.eval κ) ξ) (M.act κ m) = M.act κ (M.lie ξ m) :=
  (M.isAlgebraic.apply_derivative κ ξ m).symm

/-- The infinitesimal action is determined by the action of the group.
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.lie_unique (M : a.WeaklyEquivariantDModule)
    {lie : PointDerivation k P.regular.Ring → Module.End k M.obj}
    (h : P.regular.IsAlgebraic M.act lie) : lie = M.lie :=
  h.derivative_unique M.isAlgebraic

/-- For `Y` of finite type the formula for `Lie_ξ (P m)` follows from the other conditions.
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.lie_smul_of_finiteType [Algebra.FiniteType k A]
    {M : ModuleCat.{u} (DiffOps k A)} [Module k M] [IsScalarTower k (DiffOps k A) M]
    {act : Representation k K M} {lie : PointDerivation k P.regular.Ring → Module.End k M}
    (h : P.regular.IsAlgebraic act lie)
    (hact : ∀ κ (Q : DiffOps k A), ∃ Q' : DiffOps k A,
      (∀ f : A, Q'.1 f = a.groupAction κ (Q.1 ((a.groupAction κ).symm f))) ∧
        ∀ m : M, act κ (Q • m) = Q' • act κ m)
    (ξ : PointDerivation k P.regular.Ring) (Q : DiffOps k A) (m : M) :
    lie ξ (Q • m) = (derivationOp (a.vectorField (P.lieEquiv ξ)) * Q -
      Q * derivationOp (a.vectorField (P.lieEquiv ξ))) • m + Q • lie ξ m := by
  have e : a.isAlgebraic.vectorField ξ = a.vectorField (P.lieEquiv ξ) :=
    Derivation.ext (LinearMap.congr_fun (a.isAlgebraic.vectorField_apply ξ))
  rw [← e]
  refine ComplementaryLemmas.DifferentialOperators.derivative_smul a.isAlgebraic h (fun κ Q m ↦ ?_) ξ Q m
  obtain ⟨Q', hQ, hm⟩ := hact κ Q
  exact (hm m).trans (congrArg (· • act κ m) (ComplementaryLemmas.DifferentialOperators.operator_ext hQ))

/-- Morphisms of `M̂(K\Y)` commute with the infinitesimal actions.
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.hom_lie {M N : a.WeaklyEquivariantDModule} (f : M ⟶ N)
    (ξ : PointDerivation k P.regular.Ring) (m : M.obj) :
    f.1.hom (M.lie ξ m) = N.lie ξ (f.1.hom m) := by
  have h (X : a.WeaklyEquivariantDModule) (c : k) (x : X.obj) :
      c • x = algebraMap k (DiffOps k A) c • x := by
    have := X.isScalarTower
    rw [algebraMap_smul]
  let F : M.obj →ₗ[k] N.obj :=
    { f.1.hom.toAddMonoidHom with
      map_smul' := fun c x => by
        change f.1.hom (c • x) = c • f.1.hom x
        rw [h, map_smul, h] }
  exact M.isAlgebraic.map_derivative N.isAlgebraic F (fun κ x => f.2 κ x) ξ m

/-- Identities of `K̂(K\Y, D)` are quasi-isomorphisms (they become identities in `D̂(K\Y, D)`).
Catalogue: rt-def-weakly-equivariant-d-module. -/
theorem WeaklyEquivariantDModule.quasiIso_id
    (X : HomotopyCategory a.WeaklyEquivariantDModule (.up ℤ)) :
    WeaklyEquivariantDModule.quasiIso a (𝟙 X) := by
  unfold WeaklyEquivariantDModule.quasiIso
  exact MorphismProperty.id_mem _ X

/-- Test (FG): when the Lie algebra of `H` is zero, `C^H = C^{w,H}`: every object is strongly
equivariant.
Catalogue: rt-def-strongly-equivariant-object. -/
theorem WeaklyEquivariantDModule.isStronglyEquivariant_of_subsingleton
    [Subsingleton (PointDerivation k P.regular.Ring)] (M : a.WeaklyEquivariantDModule) :
    WeaklyEquivariantDModule.isStronglyEquivariant a M := fun ξ => by
  have h : M.lie ξ = 0 := by
    rw [Subsingleton.elim ξ 0, ← zero_smul k (0 : PointDerivation k P.regular.Ring),
      M.isAlgebraic.map_smul, zero_smul]
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  change M.lie ξ m - derivationOp (a.vectorField (P.lieEquiv ξ)) • m = 0
  rw [h, Subsingleton.elim ξ 0, map_zero, ZeroMemClass.coe_zero, map_zero, derivationOp_zero',
    zero_smul, LinearMap.zero_apply, sub_zero]

/-- On the point, a strongly equivariant D-module for the multiplicative group is a vector space
with the trivial action: the other characters are weakly, and not strongly, equivariant.
Catalogue: rt-def-strongly-equivariant-object. -/
theorem WeaklyEquivariantDModule.act_units_of_isStronglyEquivariant
    (M : (GKAction.trivial (units ℚ).ownPair).WeaklyEquivariantDModule)
    (hM : WeaklyEquivariantDModule.isStronglyEquivariant _ M) (t : ℚˣ) (m : M.obj) :
    M.act t m = m := by
  have h : M.lie = fun _ => 0 := funext fun ξ => LinearMap.ext fun m => by
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hM ξ)) m
    change M.lie ξ m - derivationOp 0 • m = 0 at this
    rwa [derivationOp_zero', zero_smul, sub_zero] at this
  exact (h ▸ M.isAlgebraic : (units ℚ).IsAlgebraic M.act fun _ => 0).apply_of_derivative_eq_zero t m

/-- A `K`-equivariant D-complex concentrated in degree `p` has a strongly equivariant `N^p`
(`ξ♮ = d i_ξ + i_ξ d` factors through the zero neighbours).
Catalogue: rt-def-equivariant-d-module. -/
theorem EquivariantDComplex.isStronglyEquivariant_of_concentrated (X : a.EquivariantDComplex)
    (p : ℤ) [Subsingleton (X.N.X (p - 1)).obj] [Subsingleton (X.N.X (p + 1)).obj] :
    WeaklyEquivariantDModule.isStronglyEquivariant a (X.N.X p) := fun ξ => by
  rw [← X.d_ι ξ p,
    show X.ι ξ p (p - 1) = 0 from ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
    show (X.N.d p (p + 1)).1 = 0 from
      ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _),
    Limits.zero_comp, Limits.zero_comp, add_zero]

/-- Identities of `C(B, D)` are `H`-quasi-isomorphisms.
Catalogue: rt-def-equivariant-d-module. -/
theorem EquivariantDComplex.quasiIso_id (X : a.EquivariantDComplex) :
    EquivariantDComplex.quasiIso a (𝟙 X) := by
  change QuasiIso (((WeaklyEquivariantDModule.toDModule a).mapHomologicalComplex (.up ℤ)).map
    (𝟙 X.N))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- `M` in every degree with zero differential. -/
def constZero (M : a.WeaklyEquivariantDModule) : CochainComplex a.WeaklyEquivariantDModule ℤ where
  X _ := M
  d _ _ := 0

/-- Characterisation (BD 7.6.11): a strongly equivariant `M` with `i_ξ = 0` (and zero
differential) is a `K`-equivariant D-complex.
Catalogue: rt-def-equivariant-d-module. -/
theorem EquivariantDComplex.exists_of_isStronglyEquivariant (M : a.WeaklyEquivariantDModule)
    (hM : WeaklyEquivariantDModule.isStronglyEquivariant a M) :
    ∃ E : a.EquivariantDComplex, E.N = constZero M ∧ ∀ ξ p q, E.ι ξ p q = 0 :=
  ⟨{ N := constZero M
     ι := fun _ _ _ => 0
     shape := fun _ _ _ _ => rfl
     ι_add := fun _ _ _ _ => (add_zero _).symm
     ι_smul := fun _ _ _ _ _ => (smul_zero _).symm
     ι_Ad := fun _ _ _ _ _ => (map_zero _).symm
     ι_lie := fun _ _ _ _ _ => by simp
     ι_ι := fun _ _ _ _ => Limits.zero_comp
     d_ι := fun ξ p => by
       rw [show ((constZero M).X p).natural ξ = 0 from hM ξ]
       simp only [Limits.comp_zero, Limits.zero_comp, zero_add] }, rfl, fun _ _ _ => rfl⟩

/-- Over the trivial group a D-module with the trivial action. -/
noncomputable def WeaklyEquivariantDModule.ofUnit
    (a : GKAction (ComplementaryLemmas.HarishChandraPair.trivial k g) A)
    (M : ModuleCat.{u} (DiffOps k A)) : a.WeaklyEquivariantDModule :=
  letI : Module k M := Module.compHom M (algebraMap k (DiffOps k A))
  { obj := M
    isScalarTower := ⟨fun c P m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    act := 1
    act_smul := fun κ P => ⟨P, fun f => by rw [show κ = 1 from rfl, map_one]; rfl, fun _ => rfl⟩
    lie := 0
    isAlgebraic := isAlgebraic_trivial
    lie_smul := fun ξ P m => by
      have h : a.vectorField ((ComplementaryLemmas.HarishChandraPair.trivial k g).lieEquiv ξ) = 0 :=
        map_zero a.vectorField
      rw [h, derivationOp_zero', zero_mul, mul_zero, sub_zero, zero_smul, zero_add]
      exact (smul_zero P).symm }

/-- Test (FG §20.4, second half): for `H` trivial, `C^{w,H} = C`: the forgetful functor
`M̂(K\Y) ⥤ M(Y)` is an equivalence.
Catalogue: rt-def-strongly-equivariant-object. -/
theorem WeaklyEquivariantDModule.toDModule_isEquivalence
    (a : GKAction (ComplementaryLemmas.HarishChandraPair.trivial k g) A) :
    (WeaklyEquivariantDModule.toDModule a).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext h⟩
  full := ⟨fun {M N} f => ⟨⟨f, fun κ m => by
    rw [show κ = 1 from rfl, map_one, map_one]; rfl⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨WeaklyEquivariantDModule.ofUnit a M, ⟨Iso.refl _⟩⟩⟩

end General

section Point

open Limits (HasFilteredColimits IsZero)

variable {k K : Type v} [Field k] [Group K] {S : ComplementaryLemmas.RegularFunctions k K}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [HasFilteredColimits C] [AB5 C]

/-- In `C(pt/H ⊗ C)`, an object concentrated in one degree has trivial `𝔥`-action
(`Lie_ξ = d i_ξ + i_ξ d`).
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
theorem PointEquivariantComplex.lie_eq_zero_of_concentrated (X : PointEquivariantComplex S C)
    (p : ℤ) (h₁ : IsZero (X.N.X (p - 1))) (h₂ : IsZero (X.N.X (p + 1)))
    (ξ : PointDerivation k S.Ring) : X.lie p ξ = 0 := by
  rw [← X.d_ι ξ p, h₁.eq_of_tgt (X.ι ξ p (p - 1)) 0, h₂.eq_of_tgt (X.N.d p (p + 1)) 0,
    Limits.zero_comp, Limits.zero_comp, add_zero]

/-- The Lie algebra acts by chain maps. -/
theorem PointEquivariantComplex.lie_d (X : PointEquivariantComplex S C)
    (ξ : PointDerivation k S.Ring) (p q : ℤ) : X.lie p ξ ≫ X.N.d p q = X.N.d p q ≫ X.lie q ξ := by
  by_cases h : p + 1 = q
  · subst h
    have h1 := X.d_ι ξ (p + 1)
    rw [add_sub_cancel_right] at h1
    rw [← X.d_ι ξ p, ← h1, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      HomologicalComplex.d_comp_d, Limits.comp_zero, zero_add, Category.assoc,
      HomologicalComplex.d_comp_d_assoc, Limits.zero_comp, add_zero]
  · rw [X.N.shape p q h, Limits.comp_zero, Limits.zero_comp]

/-- `Lie_ξ` as a chain endomorphism of `N`. -/
def PointEquivariantComplex.lieHom (X : PointEquivariantComplex S C)
    (ξ : PointDerivation k S.Ring) : X.N ⟶ X.N where
  f p := X.lie p ξ
  comm' p q _ := X.lie_d ξ p q

/-- `i_ξ` is a null-homotopy of `Lie_ξ`. -/
def PointEquivariantComplex.lieHomotopy (X : PointEquivariantComplex S C)
    (ξ : PointDerivation k S.Ring) : Homotopy (X.lieHom ξ) 0 where
  hom p q := X.ι ξ p q
  zero p q h := X.shape ξ p q h
  comm p := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1),
      HomologicalComplex.zero_f, add_zero, add_comm]
    exact (X.d_ι ξ p).symm

/-- Characterisation (FG §20.9): `𝔥` acts by zero on the cohomology of an object of
`C(pt/H ⊗ C)`.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
theorem PointEquivariantComplex.homologyMap_lieHom (X : PointEquivariantComplex S C)
    (ξ : PointDerivation k S.Ring) (p : ℤ) :
    HomologicalComplex.homologyMap (X.lieHom ξ) p = 0 := by
  rw [(X.lieHomotopy ξ).homologyMap_eq, HomologicalComplex.homologyMap_zero]

/-- The action of an element of `H` as a chain endomorphism of `N`. -/
def PointEquivariantComplex.actHom (X : PointEquivariantComplex S C) (κ : K) : X.N ⟶ X.N where
  f p := X.act p κ
  comm' p q _ := X.act_d κ p q

/-- The action of `H` on cohomology. -/
noncomputable def PointEquivariantComplex.homologyRep (X : PointEquivariantComplex.Vect S) (p : ℤ) :
    Representation k K (X.N.homology p) where
  toFun κ := (HomologicalComplex.homologyMap (X.actHom κ) p).hom
  map_one' := by
    have h : X.actHom 1 = 𝟙 X.N := HomologicalComplex.hom_ext _ _ fun q => map_one (X.act q)
    rw [h, HomologicalComplex.homologyMap_id]
    rfl
  map_mul' κ κ' := by
    have h : X.actHom (κ * κ') = X.actHom κ' ≫ X.actHom κ :=
      HomologicalComplex.hom_ext _ _ fun q => map_mul (X.act q) κ κ'
    rw [h, HomologicalComplex.homologyMap_comp]
    rfl

/-- The action of `H` on the cohomology of an object of `C(pt/H ⊗ Vect)` is algebraic, with
derivative zero.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
theorem PointEquivariantComplex.isAlgebraic_homologyRep (X : PointEquivariantComplex.Vect S)
    (p : ℤ) : S.IsAlgebraic (X.homologyRep p) fun _ => 0 :=
  (ComplementaryLemmas.actsAlgebraically_iff.1 (X.isAlgebraic p)).homology (r := X.actHom)
    (fun _ _ => rfl) (d := X.lieHom) (fun _ _ => rfl) (fun _ _ => rfl) fun ξ v => by
      rw [X.homologyMap_lieHom]
      rfl

/-- A connected group acts trivially on the cohomology of an object of `C(pt/H ⊗ Vect)`.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
theorem PointEquivariantComplex.homologyRep_eq_one [CharZero k] [Algebra.FiniteType k S.Ring]
    [IsDomain S.Ring] (X : PointEquivariantComplex.Vect S) (p : ℤ) (κ : K) :
    X.homologyRep p κ = 1 :=
  LinearMap.ext fun v => (X.isAlgebraic_homologyRep p).apply_of_derivative_eq_zero κ v

/-- The multiplicative group acts trivially on an object of `C(pt/G_m ⊗ Vect)` in a single degree.
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
theorem PointEquivariantComplex.act_units_of_concentrated
    (X : PointEquivariantComplex.Vect (units ℚ)) (p : ℤ) (h₁ : IsZero (X.N.X (p - 1)))
    (h₂ : IsZero (X.N.X (p + 1))) (κ : ℚˣ) : X.act p κ = 𝟙 (X.N.X p) := by
  have h := ComplementaryLemmas.actsAlgebraically_iff.1 (X.isAlgebraic p)
  simp only [X.lie_eq_zero_of_concentrated p h₁ h₂, ModuleCat.hom_zero] at h
  exact ModuleCat.hom_ext (LinearMap.ext fun v => h.apply_of_derivative_eq_zero κ v)

end Point

section Conj

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Conjugation `P ↦ e ∘ P ∘ e⁻¹` of an additive endomorphism of `A` by an automorphism. -/
def conjAddHom (e : A ≃ₐ[k] A) (P : A →+ A) : A →+ A :=
  (e : A →+ A).comp (P.comp (e.symm : A →+ A))

lemma conjAddHom_zero (e : A ≃ₐ[k] A) : conjAddHom e 0 = 0 := by
  ext; simp [conjAddHom]

/-- `[e P e⁻¹, a] = e [P, e⁻¹ a] e⁻¹`. -/
lemma adSMul_conjAddHom (e : A ≃ₐ[k] A) (a : A) (P : A →+ A) :
    Module.adSMul a (conjAddHom e P) = conjAddHom e (Module.adSMul (e.symm a) P) := by
  ext m
  simp [Module.adSMul, conjAddHom, map_mul]

lemma conjAddHom_mem_order (e : A ≃ₐ[k] A) :
    ∀ (n : ℕ) (P : A →+ A), P ∈ Module.diffOpsOfOrder A A A n →
      conjAddHom e P ∈ Module.diffOpsOfOrder A A A n
  | 0, P, hP => Module.mem_diffOpsOfOrder_zero.2 fun a => by
      rw [adSMul_conjAddHom, Module.mem_diffOpsOfOrder_zero.1 hP, conjAddHom_zero]
  | n + 1, P, hP => (Module.mem_diffOpsOfOrder_succ n).2 fun a => by
      rw [adSMul_conjAddHom]
      exact conjAddHom_mem_order e n _ ((Module.mem_diffOpsOfOrder_succ n).1 hP _)

/-- Conjugates of differential operators by automorphisms of `A` are differential operators. -/
def conjDiffOp (e : A ≃ₐ[k] A) (P : DiffOps k A) : DiffOps k A :=
  ⟨conjAddHom e P.1, by
    obtain ⟨h₁, n, h₂⟩ := Module.mem_diffOps.1 P.2
    refine Module.mem_diffOps.2 ⟨fun c => ?_, n, conjAddHom_mem_order e n _ h₂⟩
    rw [adSMul_conjAddHom, AlgEquiv.commutes, h₁, conjAddHom_zero]⟩

end Conj

section DModule

/-- `ℚ ⊆ D_A` acts on `O_{𝔸¹}` through `ℚ ⊆ ℚ[X]`. -/
lemma lineSmul_assoc (c : ℚ) (P : DiffOps ℚ ℚ[X]) (f : ℚ[X]) : (c • P) • f = c • (P • f) := by
  rw [Algebra.smul_def, mul_smul]
  exact (Polynomial.smul_eq_C_mul (p := P • f) c).symm

/-- `ℚ ⊆ D_A` acts through `ℚ`: differential operators on `𝔸¹` are `ℚ`-linear. -/
lemma diffOp_smul (P : DiffOps ℚ ℚ[X]) (b : ℚ) (y : ℚ[X]) : P.1 (b • y) = b • P.1 y := by
  have h := congrArg (fun Q : ℚ[X] →+ ℚ[X] => Q y) ((Module.mem_diffOps.1 P.2).1 b)
  change P.1 (algebraMap ℚ ℚ[X] b • y) - algebraMap ℚ ℚ[X] b • P.1 y = 0 at h
  rwa [algebraMap_smul, algebraMap_smul, sub_eq_zero] at h

/-- `O^n` as a left `D_A`-module. -/
noncomputable abbrev linePowObj (n : ℕ) : ModuleCat.{0} (DiffOps ℚ ℚ[X]) :=
  ModuleCat.of (DiffOps ℚ ℚ[X]) (Fin n → ℚ[X])

/-- Translations on `O^n`, coordinatewise. -/
noncomputable def linePowAct (n : ℕ) : Representation ℚ (Multiplicative ℚ) (Fin n → ℚ[X]) where
  toFun t := (lineTranslate t : ℚ[X] →ₗ[ℚ] ℚ[X]).compLeft (Fin n)
  map_one' := LinearMap.ext fun v => funext fun i => by
    change lineTranslate 1 (v i) = v i
    rw [map_one]; rfl
  map_mul' s t := LinearMap.ext fun v => funext fun i => by
    change lineTranslate (s * t) (v i) = lineTranslate s (lineTranslate t (v i))
    rw [map_mul]; rfl

/-- The translations on `O^n` are algebraic, with derivative `d/dX` in each coordinate. -/
theorem isAlgebraic_linePowAct (n : ℕ) : (additive ℚ).IsAlgebraic (linePowAct n)
    fun ξ => additiveLieEquiv ℚ ξ • (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).compLeft (Fin n) :=
  isAlgebraic_lineTranslate.pi (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- The vector field of `ξ` under translations, as a differential operator. -/
noncomputable def lineField (ξ : PointDerivation ℚ (additive ℚ).Ring) : DiffOps ℚ ℚ[X] :=
  derivationOp (lineTranslationAction.vectorField ((additive ℚ).ownPair.lieEquiv ξ))

/-- The vector fields of the translations are the multiples of `d/dX`. -/
theorem lineField_smul (ξ : PointDerivation ℚ (additive ℚ).Ring) (f : ℚ[X]) :
    lineField ξ • f = additiveLieEquiv ℚ ξ • derivative f :=
  lineTranslationAction_vectorField ξ f

/-- The derivative of the translations satisfies the condition of a D-module. -/
theorem lineField_commutator (ξ : PointDerivation ℚ (additive ℚ).Ring) (Q : DiffOps ℚ ℚ[X])
    (f : ℚ[X]) : additiveLieEquiv ℚ ξ • derivative (Q • f) =
      (lineField ξ * Q - Q * lineField ξ) • f + Q • (additiveLieEquiv ℚ ξ • derivative f) := by
  rw [sub_smul, mul_smul, mul_smul, lineField_smul, lineField_smul, sub_add_cancel]

/-- The free weakly `G_a`-equivariant D-module `O^n` on `𝔸¹`: translations coordinatewise, with
infinitesimal action `c d/dX`. -/
noncomputable def linePow (n : ℕ) : lineTranslationAction.WeaklyEquivariantDModule where
  obj := linePowObj n
  module := inferInstanceAs (Module ℚ (Fin n → ℚ[X]))
  isScalarTower := ⟨fun c P v => funext fun i => lineSmul_assoc c P (v i)⟩
  act := linePowAct n
  act_smul t P := ⟨conjDiffOp (lineTranslate t) P, fun _ => rfl, fun v => funext fun i => by
    change lineTranslate t (P.1 (v i)) =
      lineTranslate t (P.1 ((lineTranslate t).symm (lineTranslate t (v i))))
    rw [AlgEquiv.symm_apply_apply]⟩
  lie := fun ξ : PointDerivation ℚ (additive ℚ).Ring =>
    additiveLieEquiv ℚ ξ • (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).compLeft (Fin n)
  isAlgebraic := isAlgebraic_linePowAct n
  lie_smul ξ Q v := _root_.funext fun i => lineField_commutator ξ Q (v i)

/-- `O^n` is strongly equivariant: `ξ♮ = c d/dX − c d/dX = 0`. -/
theorem linePow_natural (n : ℕ) (ξ : PointDerivation ℚ (additive ℚ).Ring) :
    (linePow n).natural ξ = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  exact sub_eq_zero.2 (lineField_smul ξ (v i)).symm

/-- The structure sheaf `O_{𝔸¹} = ℚ[X]` of the affine line with the translation action of the
additive group, `t · f = f(X + t)`: a weakly, indeed strongly, `G_a`-equivariant D-module (BD
§7.6.9: `O_Y` for a group acting on `Y`; translations are D-morphisms over `t`, `κ P κ⁻¹` being the
conjugate operator).
Catalogue: rt-def-weakly-equivariant-d-module. -/
noncomputable def lineTranslationO : lineTranslationAction.WeaklyEquivariantDModule where
  obj := ModuleCat.of (DiffOps ℚ ℚ[X]) ℚ[X]
  module := inferInstanceAs (Module ℚ ℚ[X])
  isScalarTower := ⟨lineSmul_assoc⟩
  act := (AlgEquiv.toLinearMapHom ℚ ℚ[X]).comp lineTranslate
  act_smul t P := ⟨conjDiffOp (lineTranslate t) P, fun _ => rfl, fun m => by
    change lineTranslate t (P.1 m) =
      lineTranslate t (P.1 ((lineTranslate t).symm (lineTranslate t m)))
    rw [AlgEquiv.symm_apply_apply]⟩
  lie := fun ξ : PointDerivation ℚ (additive ℚ).Ring => additiveLieEquiv ℚ ξ • derivative
  isAlgebraic := isAlgebraic_lineTranslate
  lie_smul := lineField_commutator

/-- Translations act non-trivially on `O_{𝔸¹}`: `1 · X = X + 1`. -/
theorem lineTranslationO_act_X :
    lineTranslationO.act (Multiplicative.ofAdd 1) (X : ℚ[X]) = X + 1 := by
  change lineTranslate (Multiplicative.ofAdd 1) X = X + 1
  rw [lineTranslate_apply, X_comp, toAdd_ofAdd, map_one]

/-- `O_{𝔸¹}` with translations is strongly equivariant (`ξ♮ = 0`).
Catalogue: rt-def-strongly-equivariant-object. -/
theorem lineTranslationO_isStronglyEquivariant :
    WeaklyEquivariantDModule.isStronglyEquivariant lineTranslationAction lineTranslationO :=
  fun ξ => by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    exact sub_eq_zero.2 (lineField_smul ξ f).symm

end DModule

section DComplex

/-- The complex `O_{𝔸¹}[0]` of weakly equivariant D-modules: `O = O¹` in degree `0`, the zero
module `O⁰` elsewhere, zero differential. -/
noncomputable def lineTranslationComplex :
    CochainComplex lineTranslationAction.WeaklyEquivariantDModule ℤ where
  X p := linePow (if p = 0 then 1 else 0)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- The structure sheaf `O_{𝔸¹}` of the affine line with the translation action of `G_a(ℚ)`,
placed in degree `0` with `i_ξ = 0`: a `G_a`-equivariant D-complex (BD §7.6.11; a strongly
equivariant D-module in degree `0`, where `d i_ξ + i_ξ d = 0 = ξ♮`).
Catalogue: rt-def-equivariant-d-module. -/
noncomputable def lineEquivariantComplex : lineTranslationAction.EquivariantDComplex where
  N := lineTranslationComplex
  ι _ _ _ := 0
  shape _ _ _ _ := rfl
  ι_add _ _ _ _ := (add_zero 0).symm
  ι_smul _ _ _ _ _ := (smul_zero _).symm
  ι_Ad κ _ _ _ _ := (map_zero ((lineTranslationComplex.X _).act κ)).symm
  ι_lie η _ _ _ _ := by
    change (lineTranslationComplex.X _).lie η 0 = 0 + 0
    rw [map_zero, add_zero]
  ι_ι _ _ _ _ := Limits.zero_comp
  d_ι ξ p := by
    rw [Limits.zero_comp, Limits.comp_zero, add_zero]
    exact (linePow_natural _ ξ).symm

/-- The degree-`0` term of `lineEquivariantComplex` is `O_{𝔸¹}` (as `O¹`), with translations. -/
theorem lineEquivariantComplex_X_zero (t : Multiplicative ℚ) (v : Fin 1 → ℚ[X]) :
    (lineEquivariantComplex.N.X 0).act t v = fun i => lineTranslate t (v i) :=
  rfl

end DComplex

section Koszul

/-- Ranks of the Koszul complex `𝔨 ⊗ V → V` for `dim 𝔨 = 1`: `1` in degrees `-1, 0`. -/
def koszulRank (p : ℤ) : ℕ := if p = -1 ∨ p = 0 then 1 else 0

/-- The coefficient of the Koszul differential `N^{-1} → N^0`. -/
def koszulD (lam : ℚ) (p q : ℤ) : ℚ := if p = -1 ∧ q = 0 then lam else 0

/-- The coefficient of `i_c : N^0 → N^{-1}`. -/
def koszulI (c : ℚ) (p q : ℤ) : ℚ := if p = 0 ∧ q = -1 then c else 0

lemma koszulD_of_ne (lam : ℚ) {p q : ℤ} (h : p + 1 ≠ q) : koszulD lam p q = 0 :=
  if_neg fun h' => h (by omega)

lemma koszulI_of_ne (c : ℚ) {p q : ℤ} (h : q + 1 ≠ p) : koszulI c p q = 0 :=
  if_neg fun h' => h (by omega)

lemma koszulD_mul_koszulD (lam : ℚ) (p q r : ℤ) : koszulD lam p q * koszulD lam q r = 0 := by
  unfold koszulD; split_ifs <;> first | omega | simp

lemma koszulI_mul_koszulI (c : ℚ) (p q r : ℤ) : koszulI c p q * koszulI c q r = 0 := by
  unfold koszulI; split_ifs <;> first | omega | simp

lemma koszulI_add (c d : ℚ) (p q : ℤ) : koszulI (c + d) p q = koszulI c p q + koszulI d p q := by
  unfold koszulI; split_ifs <;> simp

lemma koszulI_mul (c d : ℚ) (p q : ℤ) : koszulI (c * d) p q = c * koszulI d p q := by
  unfold koszulI; split_ifs <;> simp

lemma koszulI_zero (p q : ℤ) : koszulI 0 p q = 0 := by
  unfold koszulI; split_ifs <;> rfl

/-- The two Koszul coefficients of the Cartan formula in degree `p`: `c λ` in degrees `-1, 0`. -/
lemma koszul_cartan (lam c : ℚ) (p : ℤ) :
    koszulI c p (p - 1) * koszulD lam (p - 1) p * (koszulRank (p - 1) : ℚ) +
      koszulD lam p (p + 1) * koszulI c (p + 1) p * (koszulRank (p + 1) : ℚ) =
        if p = -1 ∨ p = 0 then c * lam else 0 := by
  unfold koszulI koszulD koszulRank
  by_cases h0 : p = 0
  · subst h0; norm_num
  by_cases h1 : p = -1
  · subst h1; norm_num; ring
  simp only [h0, h1, or_self, if_false]
  split_ifs <;> first | omega | simp

/-- A sum over `Fin 1` is its unique term. -/
lemma sum_fin_one' {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1) (v : Fin n → M)
    (i : Fin n) : ∑ j, v j = v i := by
  subst hn
  rw [Fin.sum_univ_one, Subsingleton.elim i 0]

/-- In degrees other than `-1, 0` the Koszul complex is zero. -/
lemma fin_koszulRank_elim {p : ℤ} (h : ¬ (p = -1 ∨ p = 0)) (i : Fin (koszulRank p)) : False := by
  have := i.isLt
  simp only [koszulRank, h, if_false] at this
  omega

/-- The adjoint action of the multiplicative group is trivial. -/
theorem unitsLieEquiv_adjoint (t : ℚˣ) (ξ : PointDerivation ℚ (units ℚ).Ring) :
    unitsLieEquiv ℚ (PointDerivation.adjoint ((units ℚ).eval t) ξ) = unitsLieEquiv ℚ ξ := by
  have h := congrArg (Polynomial.eval 0) ((isAlgebraic_scaleTwist 1).apply_derivative t ξ 1)
  have h1 (η : PointDerivation ℚ (units ℚ).Ring) (f : ℚ[X]) :
      (unitsLieEquiv ℚ η • eulerOp 1) f = unitsLieEquiv ℚ η • eulerOp 1 f := rfl
  rw [h1, h1, map_smul, scaleTwist_apply, scaleTwist_apply] at h
  simp only [eulerOp_apply, map_smul, map_one, derivative_one, mul_zero, zero_add, zpow_one,
    Int.cast_one, one_smul, eval_smul, eval_one, smul_eq_mul, mul_one] at h
  exact (mul_right_cancel₀ t.ne_zero h).symm

end Koszul

section KoszulDComplex

/-- The vector field of `ξ` under scalings, as a differential operator. -/
noncomputable def scaleField (ξ : PointDerivation ℚ (units ℚ).Ring) : DiffOps ℚ ℚ[X] :=
  derivationOp (lineScalingAction.vectorField ((units ℚ).ownPair.lieEquiv ξ))

/-- The vector fields of the scalings are the multiples of `X d/dX`. -/
theorem scaleField_smul (ξ : PointDerivation ℚ (units ℚ).Ring) (f : ℚ[X]) :
    scaleField ξ • f = unitsLieEquiv ℚ ξ • eulerOp 0 f :=
  lineScalingAction_vectorField ξ f

/-- `X d/dX + m` on a multiple of the identity. -/
theorem eulerOp_eq (m : ℤ) (f : ℚ[X]) : eulerOp m f = eulerOp 0 f + (m : ℚ) • f := by
  rw [eulerOp_apply, eulerOp_apply, Int.cast_zero, zero_smul, add_zero]

/-- The derivative of the twisted scalings satisfies the condition of a D-module. -/
theorem scaleField_commutator (m : ℤ) (ξ : PointDerivation ℚ (units ℚ).Ring) (Q : DiffOps ℚ ℚ[X])
    (f : ℚ[X]) : unitsLieEquiv ℚ ξ • eulerOp m (Q • f) =
      (scaleField ξ * Q - Q * scaleField ξ) • f + Q • (unitsLieEquiv ℚ ξ • eulerOp m f) := by
  have hQ (b : ℚ) (y : ℚ[X]) : Q • (b • y) = b • (Q • y) := diffOp_smul Q b y
  rw [sub_smul, mul_smul, mul_smul, scaleField_smul, scaleField_smul, eulerOp_eq m, eulerOp_eq m,
    smul_add, smul_add, smul_add, hQ, hQ, hQ, ← add_assoc, sub_add_cancel]

/-- Twisted scalings on `O^n`, coordinatewise. -/
noncomputable def scalePowAct (m : ℤ) (n : ℕ) : Representation ℚ ℚˣ (Fin n → ℚ[X]) where
  toFun t := (scaleTwist m t).compLeft (Fin n)
  map_one' := LinearMap.ext fun v => _root_.funext fun i => by
    change scaleTwist m 1 (v i) = v i
    rw [map_one]; rfl
  map_mul' s t := LinearMap.ext fun v => _root_.funext fun i => by
    change scaleTwist m (s * t) (v i) = scaleTwist m s (scaleTwist m t (v i))
    rw [map_mul]; rfl

/-- The twisted scalings on `O^n` are algebraic, with derivative `X d/dX + m` in each coordinate. -/
theorem isAlgebraic_scalePowAct (m : ℤ) (n : ℕ) : (units ℚ).IsAlgebraic (scalePowAct m n)
    fun ξ => unitsLieEquiv ℚ ξ • (eulerOp m).compLeft (Fin n) :=
  (isAlgebraic_scaleTwist m).pi (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- `O^n` on `𝔸¹` with the action `f ↦ tᵐ f(tX)` of the multiplicative group: weakly equivariant,
with `ξ♮ = c m`, so strongly equivariant for `m = 0` only. -/
noncomputable def twistPow (m : ℤ) (n : ℕ) : lineScalingAction.WeaklyEquivariantDModule where
  obj := linePowObj n
  module := inferInstanceAs (Module ℚ (Fin n → ℚ[X]))
  isScalarTower := ⟨fun c P v => _root_.funext fun i => lineSmul_assoc c P (v i)⟩
  act := scalePowAct m n
  act_smul t P := ⟨conjDiffOp (lineScale t) P, fun _ => rfl, fun v => _root_.funext fun i => by
    change ((t ^ m : ℚˣ) : ℚ) • lineScale t (P.1 (v i)) =
      lineScale t (P.1 ((lineScale t).symm (((t ^ m : ℚˣ) : ℚ) • lineScale t (v i))))
    rw [map_smul, AlgEquiv.symm_apply_apply, diffOp_smul, map_smul]⟩
  lie := fun ξ : PointDerivation ℚ (units ℚ).Ring =>
    unitsLieEquiv ℚ ξ • (eulerOp m).compLeft (Fin n)
  isAlgebraic := isAlgebraic_scalePowAct m n
  lie_smul ξ Q v := _root_.funext fun i => scaleField_commutator m ξ Q (v i)

/-- The discrepancy of `O^n` with the action `f ↦ tᵐ f(tX)` is `ξ♮ = c m` (BD's
sign, `♮ = Lie − σ`).
Catalogue: rt-con-discrepancy-action-between-infinitesimal-d-module-lifts-k-ac. -/
theorem twistPow_natural (m : ℤ) (n : ℕ) (ξ : PointDerivation ℚ (units ℚ).Ring)
    (v : Fin n → ℚ[X]) : ((twistPow m n).natural ξ).hom v = (unitsLieEquiv ℚ ξ * m) • v := by
  refine _root_.funext fun i => ?_
  have h : unitsLieEquiv ℚ ξ • eulerOp m (v i) - scaleField ξ • v i =
      (unitsLieEquiv ℚ ξ * m) • v i := by
    rw [scaleField_smul, eulerOp_eq, smul_add, add_sub_cancel_left, smul_smul]
  exact h

/-- `v ↦ (s • ∑ⱼ vⱼ)ᵢ`, a `D`-linear map `O^m → O^n`. -/
noncomputable def sumLin (m n : ℕ) (s : ℚ) : linePowObj m ⟶ linePowObj n :=
  ModuleCat.ofHom
    { toFun := fun v _ => s • ∑ j, v j
      map_add' := fun v w => _root_.funext fun _ => by
        change s • ∑ j, (v j + w j) = s • ∑ j, v j + s • ∑ j, w j
        rw [Finset.sum_add_distrib, smul_add]
      map_smul' := fun P v => _root_.funext fun _ => by
        change s • ∑ j, P.1 (v j) = P.1 (s • ∑ j, v j)
        rw [diffOp_smul, map_sum] }

lemma sumLin_apply (m n : ℕ) (s : ℚ) (v : Fin m → ℚ[X]) (i : Fin n) :
    (sumLin m n s).hom v i = s • ∑ j, v j := rfl

lemma sumLin_zero (m n : ℕ) : sumLin m n 0 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [sumLin_apply, zero_smul]
  rfl

lemma sumLin_add (m n : ℕ) (s t : ℚ) : sumLin m n (s + t) = sumLin m n s + sumLin m n t := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [sumLin_apply, add_smul]
  rfl

lemma sumLin_comp (m n l : ℕ) (s t : ℚ) :
    sumLin m n s ≫ sumLin n l t = sumLin m l (s * t * n) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  change t • ∑ _j : Fin n, s • ∑ j, v j = (s * t * n) • ∑ j, v j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, smul_smul]
  congr 1
  ring

/-- A linear map applied coordinatewise commutes with `sumLin`. -/
lemma sumLin_compLeft (F : ℚ[X] →ₗ[ℚ] ℚ[X]) (m n : ℕ) (s : ℚ) (v : Fin m → ℚ[X]) :
    (sumLin m n s).hom (F.compLeft (Fin m) v) = F.compLeft (Fin n) ((sumLin m n s).hom v) :=
  _root_.funext fun _ => by
    change s • ∑ j, F (v j) = F (s • ∑ j, v j)
    rw [map_smul, map_sum]

/-- `sumLin` as a morphism of weakly equivariant D-modules. -/
noncomputable def twistHom (l : ℤ) (m n : ℕ) (s : ℚ) : twistPow l m ⟶ twistPow l n :=
  ⟨sumLin m n s, fun t v => sumLin_compLeft (scaleTwist l t) m n s v⟩

lemma twistHom_zero (l : ℤ) (m n : ℕ) : twistHom l m n 0 = 0 :=
  Subtype.ext (sumLin_zero m n)

/-- `Lie_η i_s = i_0 + i_s Lie_η` for the scalar maps `sumLin`. -/
lemma sumLin_ι_lie (l : ℤ) (η : PointDerivation ℚ (units ℚ).Ring) (s : ℚ) (m n : ℕ)
    (v : Fin m → ℚ[X]) : (twistPow l n).lie η ((sumLin m n s).hom v) =
      (sumLin m n 0).hom v + (sumLin m n s).hom ((twistPow l m).lie η v) := by
  have h := sumLin_compLeft (unitsLieEquiv ℚ η • eulerOp l) m n s v
  rw [sumLin_zero]
  exact h.symm.trans (zero_add _).symm

/-- The Cartan formula `d i_ξ + i_ξ d = ξ♮` on the Koszul complex, degree `p`. -/
lemma sumLin_cartan (l : ℤ) (ξ : PointDerivation ℚ (units ℚ).Ring) (p : ℤ) :
    sumLin (koszulRank p) (koszulRank (p - 1)) (koszulI (unitsLieEquiv ℚ ξ) p (p - 1)) ≫
        sumLin _ (koszulRank p) (koszulD l (p - 1) p) +
      sumLin (koszulRank p) (koszulRank (p + 1)) (koszulD l p (p + 1)) ≫
        sumLin _ (koszulRank p) (koszulI (unitsLieEquiv ℚ ξ) (p + 1) p) =
      (twistPow l (koszulRank p)).natural ξ := by
  rw [sumLin_comp, sumLin_comp, ← sumLin_add, koszul_cartan]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  refine Eq.trans ?_ (congrFun (twistPow_natural l (koszulRank p) ξ v) i).symm
  rw [sumLin_apply]
  by_cases h : p = -1 ∨ p = 0
  · rw [if_pos h, Pi.smul_apply, sum_fin_one' (by simp [koszulRank, h]) v i]
  · exact (fin_koszulRank_elim h i).elim

/-- The Koszul complex `𝔨 ⊗ M → M` (degrees `-1, 0`) of weakly equivariant D-modules, with `d = ♮`.
-/
noncomputable def lineKoszulComplex (l : ℤ) :
    CochainComplex lineScalingAction.WeaklyEquivariantDModule ℤ where
  X p := twistPow l (koszulRank p)
  d p q := twistHom l _ _ (koszulD l p q)
  shape p q h := by
    rw [koszulD_of_ne l h]
    exact twistHom_zero l _ _
  d_comp_d' p q r _ _ := Subtype.ext <| by
    change sumLin _ _ _ ≫ sumLin _ _ _ = 0
    rw [sumLin_comp, koszulD_mul_koszulD, zero_mul]
    exact sumLin_zero _ _

/-- The Koszul complex `𝔨 ⊗ M → M` of the weakly `G_m`-equivariant D-module `M = O_{𝔸¹}` with the
action `f ↦ tˡ f(tX)` and `ξ♮ = c l`: `d (c ⊗ m) = c♮ m` and the interior product `i_c m = c ⊗ m`, a
`G_m`-equivariant D-complex with `i_c ≠ 0` (BD §7.6.11: `d i_c + i_c d = c♮`).  For `l ≠ 0` its
terms are not strongly equivariant.
Catalogue: rt-def-equivariant-d-module. -/
noncomputable def lineKoszul (l : ℤ) : lineScalingAction.EquivariantDComplex where
  N := lineKoszulComplex l
  ι := fun (ξ : PointDerivation ℚ (units ℚ).Ring) p q =>
    sumLin _ _ (koszulI (unitsLieEquiv ℚ ξ) p q)
  shape ξ p q h := by
    rw [koszulI_of_ne _ h]
    exact sumLin_zero _ _
  ι_add := fun (ξ η : PointDerivation ℚ (units ℚ).Ring) p q =>
    (congrArg (sumLin _ _) ((congrArg (koszulI · p q) (map_add (unitsLieEquiv ℚ) ξ η)).trans
      (koszulI_add _ _ p q))).trans (sumLin_add _ _ _ _)
  ι_smul := fun c (ξ : PointDerivation ℚ (units ℚ).Ring) p q v => _root_.funext fun _ => by
    change koszulI (unitsLieEquiv ℚ (c • ξ)) p q • ∑ j, v j =
      c • koszulI (unitsLieEquiv ℚ ξ) p q • ∑ j, v j
    rw [map_smul, smul_eq_mul, koszulI_mul, mul_smul]
  ι_Ad := fun t (ξ : PointDerivation ℚ (units ℚ).Ring) p q v => by
    refine Eq.trans ?_ (sumLin_compLeft (scaleTwist l t) _ _ _ v)
    exact congrArg (fun c => (sumLin _ _ (koszulI c p q)).hom _) (unitsLieEquiv_adjoint t ξ)
  ι_lie := fun (η ξ : PointDerivation ℚ (units ℚ).Ring) p q v => by
    refine (sumLin_ι_lie l η _ _ _ v).trans ?_
    have h : koszulI (unitsLieEquiv ℚ ⁅η, ξ⁆) p q = 0 := by
      rw [trivial_lie_zero, map_zero, koszulI_zero]
    exact congrArg (fun c => (sumLin _ _ c).hom v + _) h.symm
  ι_ι ξ p q r := by
    change sumLin _ _ _ ≫ sumLin _ _ _ = 0
    rw [sumLin_comp, koszulI_mul_koszulI, zero_mul]
    exact sumLin_zero _ _
  d_ι := sumLin_cartan l

end KoszulDComplex

section KoszulPoint

/-- The scalar `s` as an endomorphism of `V` in `Vect_ℚ`. -/
lemma algebraMap_end_eq (V : ModuleCat.{0} ℚ) (s : ℚ) : algebraMap ℚ (End V) s = s • 𝟙 V := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- Scalars commute with every morphism. -/
lemma algebraMap_comm {V W : ModuleCat.{0} ℚ} (s : ℚ) (f : V ⟶ W) :
    algebraMap ℚ (End V) s ≫ f = f ≫ algebraMap ℚ (End W) s := by
  rw [algebraMap_end_eq, algebraMap_end_eq, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- `ℚ^{r p}` in degree `p`. -/
abbrev vecObj (n : ℕ) : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin n → ℚ)

/-- `v ↦ (s • ∑ⱼ vⱼ)ᵢ`, a linear map `ℚ^m → ℚ^n`. -/
def vecLin (m n : ℕ) (s : ℚ) : vecObj m ⟶ vecObj n :=
  ModuleCat.ofHom
    { toFun := fun v _ => s * ∑ j, v j
      map_add' := fun v w => _root_.funext fun _ => by
        change s * ∑ j, (v j + w j) = s * ∑ j, v j + s * ∑ j, w j
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c v => _root_.funext fun _ => by
        change s * ∑ j, c * v j = c * (s * ∑ j, v j)
        rw [← Finset.mul_sum]
        ring }

lemma vecLin_apply (m n : ℕ) (s : ℚ) (v : Fin m → ℚ) (i : Fin n) :
    (vecLin m n s).hom v i = s * ∑ j, v j := rfl

lemma vecLin_zero (m n : ℕ) : vecLin m n 0 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [vecLin_apply, zero_mul]
  rfl

lemma vecLin_add (m n : ℕ) (s t : ℚ) : vecLin m n (s + t) = vecLin m n s + vecLin m n t := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [vecLin_apply, add_mul]
  rfl

lemma vecLin_smul (m n : ℕ) (c s : ℚ) : vecLin m n (c * s) = c • vecLin m n s := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [vecLin_apply, mul_assoc]
  rfl

lemma vecLin_comp (m n l : ℕ) (s t : ℚ) :
    vecLin m n s ≫ vecLin n l t = vecLin m l (s * t * n) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  change t * ∑ _j : Fin n, s * ∑ j, v j = s * t * n * ∑ j, v j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The tautological character `t ↦ t` of the multiplicative group on `V`. -/
noncomputable def gmAct (V : ModuleCat.{0} ℚ) : ℚˣ →* End V :=
  (algebraMap ℚ (End V) : ℚ →* End V).comp (Units.coeHom ℚ)

/-- Its derivative on `V`: the tangent vector with coordinate `c` acts by `c`. -/
noncomputable def gmLie (V : ModuleCat.{0} ℚ) (ξ : PointDerivation ℚ (units ℚ).Ring) : End V :=
  algebraMap ℚ (End V) (unitsLieEquiv ℚ ξ)

/-- The tautological character is algebraic. -/
theorem actsAlgebraically_gmAct (V : ModuleCat.{0} ℚ) :
    (units ℚ).ActsAlgebraically (gmAct V) (gmLie V) :=
  ComplementaryLemmas.actsAlgebraically_iff.2 <| isAlgebraic_of_forall_exists fun v =>
    ⟨v ⊗ₜ (unitsCoordinate ℚ : (units ℚ).Ring), fun _ => TensorProduct.rid_tmul _ _,
      fun _ => TensorProduct.rid_tmul _ _⟩

/-- `i_s Lie_η = i_0 + Lie_η i_s` for the scalar maps `vecLin`. -/
lemma vecLin_ι_lie (m n : ℕ) (s : ℚ) (η : PointDerivation ℚ (units ℚ).Ring) :
    vecLin m n s ≫ gmLie (vecObj n) η = vecLin m n 0 + gmLie (vecObj m) η ≫ vecLin m n s := by
  rw [vecLin_zero, zero_add]
  exact (algebraMap_comm _ _).symm

/-- The Cartan formula `d i_ξ + i_ξ d = Lie_ξ` on the Koszul complex of `χ`, degree `p`. -/
lemma vecLin_cartan (ξ : PointDerivation ℚ (units ℚ).Ring) (p : ℤ) :
    vecLin (koszulRank p) (koszulRank (p - 1)) (koszulI (unitsLieEquiv ℚ ξ) p (p - 1)) ≫
        vecLin _ (koszulRank p) (koszulD 1 (p - 1) p) +
      vecLin (koszulRank p) (koszulRank (p + 1)) (koszulD 1 p (p + 1)) ≫
        vecLin _ (koszulRank p) (koszulI (unitsLieEquiv ℚ ξ) (p + 1) p) =
      gmLie (vecObj (koszulRank p)) ξ := by
  rw [vecLin_comp, vecLin_comp, ← vecLin_add, koszul_cartan, gmLie, algebraMap_end_eq]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => _root_.funext fun i => ?_)
  rw [vecLin_apply, ModuleCat.hom_smul]
  by_cases h : p = -1 ∨ p = 0
  · rw [if_pos h, mul_one, sum_fin_one' (by simp [koszulRank, h]) v i]
    rfl
  · exact (fin_koszulRank_elim h i).elim

/-- The Koszul complex `𝔥 ⊗ χ → χ` (degrees `-1, 0`) in `Vect_ℚ`, `d = Lie_1 = 1`. -/
noncomputable def gmKoszulComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X p := vecObj (koszulRank p)
  d p q := vecLin _ _ (koszulD 1 p q)
  shape p q h := by
    rw [koszulD_of_ne 1 h]
    exact vecLin_zero _ _
  d_comp_d' p q r _ _ := by
    change vecLin _ _ _ ≫ vecLin _ _ _ = 0
    rw [vecLin_comp, koszulD_mul_koszulD, zero_mul]
    exact vecLin_zero _ _

/-- The Koszul complex `𝔥 ⊗ χ → χ` of the tautological character `χ` of `H = G_m` in `C = Vect_ℚ`:
`d (c ⊗ v) = c v`, with the `𝔥[1]`-action `i_c v = c ⊗ v`, an object of `C(pt/H ⊗ Vect)` (FG §20.9)
with `H`, `𝔥` and `i_c` all acting non-trivially (`d i_c + i_c d = Lie_c`).
Catalogue: rt-def-equivariant-dg-category-coefficients-c. -/
noncomputable def gmKoszul : PointEquivariantComplex (units ℚ) (ModuleCat.{0} ℚ) where
  N := gmKoszulComplex
  act p := gmAct _
  act_d κ p q := algebraMap_comm _ _
  lie p := gmLie _
  isAlgebraic p := actsAlgebraically_gmAct _
  ι ξ p q := vecLin _ _ (koszulI (unitsLieEquiv ℚ ξ) p q)
  shape ξ p q h := by
    rw [koszulI_of_ne _ h]
    exact vecLin_zero _ _
  ι_add ξ η p q := by
    rw [map_add, koszulI_add]
    exact vecLin_add _ _ _ _
  ι_smul c ξ p q := by
    rw [map_smul, smul_eq_mul, koszulI_mul]
    exact vecLin_smul _ _ _ _
  ι_Ad t ξ p q := by
    rw [unitsLieEquiv_adjoint]
    exact algebraMap_comm _ _
  ι_lie η ξ p q := by
    rw [trivial_lie_zero, map_zero, koszulI_zero]
    exact vecLin_ι_lie _ _ _ _
  ι_ι ξ p q r := by
    change vecLin _ _ _ ≫ vecLin _ _ _ = 0
    rw [vecLin_comp, koszulI_mul_koszulI, zero_mul]
    exact vecLin_zero _ _
  d_ι ξ p := vecLin_cartan ξ p

/-- `i_ξ ≠ 0` on `gmKoszul`: for `ξ` with coordinate `1`, `i_ξ : N^0 → N^{-1}` sends `1` to `1`. -/
theorem gmKoszul_ι_one :
    (gmKoszul.ι ((unitsLieEquiv ℚ).symm 1) 0 (-1)).hom (fun _ => 1) = fun _ => 1 := by
  refine _root_.funext fun i => ?_
  change koszulI (unitsLieEquiv ℚ ((unitsLieEquiv ℚ).symm 1)) 0 (-1) *
    ∑ _j : Fin (koszulRank 0), (1 : ℚ) = 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, LieEquiv.apply_symm_apply]
  simp [koszulI, koszulRank]

/-- `G_m` acts non-trivially on `gmKoszul`: `2 · 1 = 2` in degree `0`. -/
theorem gmKoszul_act_two :
    (gmKoszul.act 0 (Units.mk0 2 two_ne_zero)).hom (fun _ => 1) = fun _ => 2 := by
  change (algebraMap ℚ (End (vecObj (koszulRank 0))) 2).hom (fun _ => 1) = fun _ => 2
  rw [algebraMap_end_eq, ModuleCat.hom_smul]
  refine _root_.funext fun i => ?_
  change (2 : ℚ) * 1 = 2
  rw [mul_one]

/-- On the point, a `G_m`-equivariant D-complex on which the multiplicative group acts by scaling is
exact.
Catalogue: rt-def-equivariant-d-module. -/
theorem EquivariantDComplex.exact_of_act_eq_smul
    (X : (GKAction.trivial (units ℚ).ownPair).EquivariantDComplex)
    (h : ∀ p (t : ℚˣ) (m : (X.N.X p).obj), (X.N.X p).act t m = (t : ℚ) • m) (p : ℤ)
    (m : (X.N.X p).obj) (hm : (X.N.d p (p + 1)).1.hom m = 0) :
    ∃ n, (X.N.d (p - 1) p).1.hom n = m := by
  let ξ : PointDerivation ℚ (units ℚ).Ring := (unitsLieEquiv ℚ).symm 1
  have hl : (fun η : PointDerivation ℚ (units ℚ).Ring =>
      unitsLieEquiv ℚ η • (1 : Module.End ℚ (X.N.X p).obj)) = (X.N.X p).lie :=
    (X.N.X p).lie_unique <| isAlgebraic_of_forall_exists fun v =>
      ⟨v ⊗ₜ (unitsCoordinate ℚ : (units ℚ).Ring),
        fun t => (TensorProduct.rid_tmul _ _).trans (h p t v).symm,
        fun _ => TensorProduct.rid_tmul _ _⟩
  have hξ : (X.N.X p).lie ξ m = m := by
    rw [← hl]
    simp [ξ]
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (X.d_ι ξ p)) m
  refine ⟨(X.ι ξ p (p - 1)).hom m, ?_⟩
  change (X.N.d (p - 1) p).1.hom ((X.ι ξ p (p - 1)).hom m) +
    (X.ι ξ (p + 1) p).hom ((X.N.d p (p + 1)).1.hom m) =
      (X.N.X p).lie ξ m - derivationOp (0 : Derivation ℚ ℚ ℚ) • m at hc
  rwa [hm, map_zero, add_zero, hξ, derivationOp_zero', zero_smul, sub_zero] at hc

end KoszulPoint

end LieAlgebra.GKAction

namespace DiffOpCat.WeaklyEquivariantOmegaComplex

open LieAlgebra

open scoped ModuleCat

variable {k g K : Type*} {A : Type u} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
  {P : HarishChandraPair k g K} [CommRing A] [Algebra k A] {a : GKAction P A}

/-- The `K`-action preserves cocycles (so `K` acts on cohomology).
Catalogue: rt-def-weakly-equivariant-complex. -/
theorem act_mem_ker_d (F : WeaklyEquivariantOmegaComplex a) (κ : K) (i j : ℤ)
    (x : (F.toOmegaComplex.toComplex.X i).module)
    (hx : (F.toOmegaComplex.toComplex.d i j).1 x = 0) :
    (F.toOmegaComplex.toComplex.d i j).1 (F.act κ i x) = 0 := by
  rw [F.act_d, hx, map_zero]

/-- Degenerate case: for the trivial action on the point, every Ω-complex is weakly equivariant with
the trivial `K`-action.
Catalogue: rt-def-weakly-equivariant-complex. -/
theorem exists_trivial {k : Type u} {g K : Type*} [Field k] [LieRing g] [LieAlgebra k g] [Group K]
    (P : HarishChandraPair k g K) (F : OmegaComplex k k) :
    ∃ W : WeaklyEquivariantOmegaComplex (GKAction.trivial P), W.toOmegaComplex = F :=
  ⟨{ toOmegaComplex := F, act := 1, isAlgebraic := fun _ => ⟨_, isAlgebraic_trivial⟩,
     act_smul := fun _ _ _ _ => rfl, act_d := fun _ _ _ _ => rfl }, rfl⟩

/-- On the point the multiplicative group cannot act by the absolute value, which is not algebraic.
Catalogue: rt-def-weakly-equivariant-complex. -/
theorem not_exists_act_abs :
    ¬ ∃ (F : WeaklyEquivariantOmegaComplex (GKAction.trivial (units ℚ).ownPair)) (n : ℤ)
      (x : (F.toOmegaComplex.toComplex.X n).module),
      x ≠ 0 ∧ ∀ t : ℚˣ, F.act t n x = |(t : ℚ)| • x := by
  rintro ⟨F, n, x, hx, h⟩
  obtain ⟨lie, hl⟩ := F.isAlgebraic n
  exact not_isAlgebraic_of_apply_eq_abs hx h lie hl

/-- Identities of `K̂(K\Y, Ω)` are D-quasi-isomorphisms.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
theorem quasiIso_id (X : HomotopyCat a) : quasiIso a (𝟙 X) := by
  unfold quasiIso DiffOpCat.dQuasiIso
  exact MorphismProperty.id_mem _ X

/-- The forgetful functor `Ĉ(1\Y, Ω) ⥤ C(Y, Ω)` for the trivial group. -/
def forgetUnit (a : GKAction (ComplementaryLemmas.HarishChandraPair.trivial k g) A) :
    WeaklyEquivariantOmegaComplex a ⥤ OmegaComplex k A where
  obj F := F.toOmegaComplex
  map f := f.1

/-- Degenerate case: for `K` trivial, `Ĉ(K\Y, Ω) ⥤ C(Y, Ω)` is an equivalence.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
theorem forgetUnit_isEquivalence (a : GKAction (ComplementaryLemmas.HarishChandraPair.trivial k g) A) :
    (forgetUnit a).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext h⟩
  full := ⟨fun {F G} f => ⟨⟨f, fun κ n x => by
    rw [show κ = 1 from rfl, map_one, map_one]; rfl⟩, rfl⟩⟩
  essSurj := ⟨fun F => ⟨⟨F, 1, fun _ => ⟨_, isAlgebraic_trivial⟩, fun κ _ _ _ => by
    rw [show κ = 1 from rfl, map_one, map_one]; rfl, fun _ _ _ _ => rfl⟩, ⟨Iso.refl _⟩⟩⟩

end DiffOpCat.WeaklyEquivariantOmegaComplex

namespace DiffOpCat

section OmegaComplex

open LieAlgebra.GKAction

open scoped ModuleCat

/-- Ranks of the de Rham complex of `𝔸¹`: `Ω⁰ = O`, `Ω¹ = O dX`, zero elsewhere. -/
def lineDeRhamRank (n : ℤ) : ℕ := if n = 0 ∨ n = 1 then 1 else 0

lemma lineDeRhamRank_eq_zero_or (n : ℤ) :
    lineDeRhamRank n = 0 ∨ lineDeRhamRank (n + 1 + 1) = 0 := by
  unfold lineDeRhamRank
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega

/-- The term `Ωⁿ = O^{rank n}`. -/
noncomputable abbrev lineDeRhamX (n : ℤ) : DiffOpCat ℚ ℚ[X] :=
  DiffOpCat.of (ModuleCat.of ℚ[X] (Fin (lineDeRhamRank n) → ℚ[X]))

/-- The de Rham differential `f ↦ f' dX` on coordinates: `v ↦ (∑ⱼ vⱼ')`. -/
noncomputable def lineDeRhamHom (m n : ℕ) : (Fin m → ℚ[X]) →+ (Fin n → ℚ[X]) where
  toFun v _ := ∑ j, derivative (v j)
  map_zero' := _root_.funext fun _ => by simp
  map_add' v w := _root_.funext fun _ => by simp [Finset.sum_add_distrib]

lemma adSMul_lineDeRhamHom (m n : ℕ) (a : ℚ[X]) (v : Fin m → ℚ[X]) :
    Module.adSMul a (lineDeRhamHom m n) v = fun _ => ∑ j, derivative a * v j := by
  refine _root_.funext fun i => ?_
  change ∑ j, derivative (a * v j) - a * ∑ j, derivative (v j) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_mul]; ring

lemma lineDeRhamHom_mem_order (m n : ℕ) :
    lineDeRhamHom m n ∈ Module.diffOpsOfOrder ℚ[X] (Fin m → ℚ[X]) (Fin n → ℚ[X]) 1 :=
  (Module.mem_diffOpsOfOrder_succ 0).2 fun a =>
    Module.mem_diffOpsOfOrder_zero.2 fun b => AddMonoidHom.ext fun v => by
      change Module.adSMul a (lineDeRhamHom m n) (b • v) -
        b • Module.adSMul a (lineDeRhamHom m n) v = 0
      rw [adSMul_lineDeRhamHom, adSMul_lineDeRhamHom]
      refine _root_.funext fun i => ?_
      change ∑ j, derivative a * (b * v j) - b * ∑ j, derivative a * v j = 0
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring

/-- The de Rham differential as a differential operator of order `1`. -/
noncomputable def lineDeRhamD (n : ℤ) : lineDeRhamX n ⟶ lineDeRhamX (n + 1) :=
  ⟨lineDeRhamHom _ _, Module.mem_diffOps.2 ⟨fun c => AddMonoidHom.ext fun v => by
    rw [adSMul_lineDeRhamHom]
    refine _root_.funext fun i => ?_
    simp [Polynomial.algebraMap_eq]
    rfl, 1, lineDeRhamHom_mem_order _ _⟩⟩

/-- A map out of `Fin 0 → M` or into `Fin 0 → M` kills everything. -/
lemma eq_zero_of_lineRank {m n : ℕ} (h : m = 0 ∨ n = 0) (f : (Fin m → ℚ[X]) →+ (Fin n → ℚ[X]))
    (v : Fin m → ℚ[X]) : f v = 0 := by
  rcases h with rfl | rfl
  · rw [show v = 0 from _root_.funext fun i => i.elim0, map_zero]
  · exact _root_.funext fun i => i.elim0

/-- The complex of differential operators `O →∂ O dX` (degrees `0, 1`). -/
noncomputable def lineDeRhamComplex : CochainComplex (DiffOpCat ℚ ℚ[X]) ℤ :=
  CochainComplex.of lineDeRhamX lineDeRhamD fun n => Subtype.ext <| AddMonoidHom.ext fun v =>
    eq_zero_of_lineRank (lineDeRhamRank_eq_zero_or n) _ v

/-- The de Rham complex `O →∂ O dX` of `𝔸¹` as an Ω-complex. -/
noncomputable def lineDeRhamOmega : OmegaComplex ℚ ℚ[X] where
  toComplex := lineDeRhamComplex
  hasOrder_d i j := by
    by_cases h : i + 1 = j
    · subst h
      change HasOrder 1 (CochainComplex.of.d lineDeRhamX lineDeRhamD i (i + 1))
      rw [CochainComplex.of_d]
      exact lineDeRhamHom_mem_order _ _
    · rw [lineDeRhamComplex.shape i j h]
      exact HasOrder.zero 1 _ _
  commutator_commutator i a := AddMonoidHom.ext fun v =>
    eq_zero_of_lineRank (lineDeRhamRank_eq_zero_or i) _ v

lemma lineDeRhamOmega_d (i : ℤ) : lineDeRhamOmega.toComplex.d i (i + 1) = lineDeRhamD i :=
  CochainComplex.of_d lineDeRhamX lineDeRhamD i

/-- An additive map of `O^{rank n}` as a linear map of `Ωⁿ`. -/
noncomputable def lineDeRhamEnd (n : ℤ)
    (f : (Fin (lineDeRhamRank n) → ℚ[X]) →+ (Fin (lineDeRhamRank n) → ℚ[X])) :
    Module.End ℚ (lineDeRhamOmega.toComplex.X n).module :=
  AddMonoidHom.toRatLinearMap f

/-- Translations on the de Rham complex, coordinatewise. -/
noncomputable def lineDeRhamAct :
    Multiplicative ℚ →* ((n : ℤ) → Module.End ℚ (lineDeRhamOmega.toComplex.X n).module) where
  toFun t n := lineDeRhamEnd n (linePowAct (lineDeRhamRank n) t).toAddMonoidHom
  map_one' := _root_.funext fun n => LinearMap.ext fun v =>
    LinearMap.congr_fun (map_one (linePowAct (lineDeRhamRank n))) v
  map_mul' s t := _root_.funext fun n => LinearMap.ext fun v =>
    LinearMap.congr_fun (map_mul (linePowAct (lineDeRhamRank n)) s t) v

/-- Translations on `Ωⁿ` are algebraic. -/
theorem isAlgebraic_lineDeRhamAct (n : ℤ) :
    ∃ lie, (additive ℚ).IsAlgebraic ((Pi.evalMonoidHom _ n).comp lineDeRhamAct) lie :=
  ⟨fun ξ => lineDeRhamEnd n (additiveLieEquiv ℚ ξ •
      (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]).compLeft (Fin (lineDeRhamRank n))).toAddMonoidHom,
    (isAlgebraic_linePowAct (lineDeRhamRank n)).of_injective
      (AddMonoidHom.toRatLinearMap
        (AddMonoidHom.id (Fin (lineDeRhamRank n) → ℚ[X])) :
        (lineDeRhamOmega.toComplex.X n).module →ₗ[ℚ] (Fin (lineDeRhamRank n) → ℚ[X]))
      (fun _ _ h => h) (fun _ _ => rfl) fun _ _ => rfl⟩

/-- The de Rham complex `O →∂ O dX` of the affine line with the translation action of `G_a(ℚ)`
(coordinatewise on `Ω⁰ = O` and `Ω¹ = O dX`, since `d(X + t) = dX`): a weakly
`G_a`-equivariant Ω-complex (BD §7.6.4: `Ω_Y` for a group acting on `Y`).
Catalogue: rt-def-weakly-equivariant-complex. -/
noncomputable def lineDeRhamEquivariant : WeaklyEquivariantOmegaComplex lineTranslationAction where
  toOmegaComplex := lineDeRhamOmega
  act := lineDeRhamAct
  isAlgebraic := isAlgebraic_lineDeRhamAct
  act_smul t n f v := _root_.funext fun i => map_mul (lineTranslate t) f (v i)
  act_d t i j v := by
    by_cases h : i + 1 = j
    · subst h
      rw [lineDeRhamOmega_d]
      refine _root_.funext fun l => ?_
      change ∑ j, derivative (lineTranslate t (v j)) = lineTranslate t (∑ j, derivative (v j))
      simp only [derivative_lineTranslate, map_sum]
    · rw [lineDeRhamOmega.toComplex.shape i j h]
      exact (map_zero _).symm

/-- The de Rham differential of `lineDeRhamEquivariant` is `∂`: `d (X²) = 2X dX`. -/
theorem lineDeRhamEquivariant_d_X_sq :
    (lineDeRhamEquivariant.toOmegaComplex.toComplex.d 0 1).1 (fun _ => (X ^ 2 : ℚ[X])) =
      fun _ => 2 * X := by
  rw [show (1 : ℤ) = 0 + 1 from rfl]
  erw [lineDeRhamOmega_d]
  refine _root_.funext fun i => ?_
  change ∑ j : Fin 1, derivative (X ^ 2 : ℚ[X]) = _
  simp
  norm_num

/-- Non-instance: the de Rham complex of `𝔸¹` with the identity `K`-action is not weakly
`G_a`-equivariant over translations, since the action must be `σ`-semilinear and
`t (X v) = (X + t) t(v)`.
Catalogue: rt-def-weakly-equivariant-complex. -/
theorem lineDeRham_not_exists_act_one :
    ¬ ∃ W : WeaklyEquivariantOmegaComplex lineTranslationAction,
      W.toOmegaComplex = lineDeRhamOmega ∧ W.act = 1 := by
  intro ⟨W, hT, hact⟩
  cases W with
  | mk T act isAlgebraic act_smul act_d => ?_
  subst hT
  replace hact : act = 1 := hact
  subst hact
  have h := congrFun (act_smul (Multiplicative.ofAdd 1) 0 X (fun _ => 1))
    (⟨0, by simp [lineDeRhamRank]⟩ : Fin (lineDeRhamRank 0))
  change X * 1 = lineTranslate (Multiplicative.ofAdd 1) X * 1 at h
  rw [lineTranslate_apply, X_comp, toAdd_ofAdd, map_one, mul_one, mul_one] at h
  exact one_ne_zero (left_eq_add.1 h)

/-- The identity of `O` on coordinates: `v ↦ (∑ⱼ vⱼ)`. -/
noncomputable def lineConeHom (m n : ℕ) : (Fin m → ℚ[X]) →+ (Fin n → ℚ[X]) where
  toFun v _ := ∑ j, v j
  map_zero' := _root_.funext fun _ => Finset.sum_const_zero
  map_add' _ _ := _root_.funext fun _ => Finset.sum_add_distrib

lemma lineConeHom_mem_order (m n : ℕ) :
    lineConeHom m n ∈ Module.diffOpsOfOrder ℚ[X] (Fin m → ℚ[X]) (Fin n → ℚ[X]) 0 :=
  Module.mem_diffOpsOfOrder_zero.2 fun a => AddMonoidHom.ext fun v => _root_.funext fun _ => by
    change ∑ j, a * v j - a * ∑ j, v j = 0
    rw [Finset.mul_sum, sub_self]

/-- `lineConeHom` as an `A`-linear morphism of `DiffOpCat`. -/
noncomputable def lineConeMap (m n : ℤ) : lineDeRhamX m ⟶ lineDeRhamX n :=
  ⟨lineConeHom _ _, Module.mem_diffOps_of_order_zero (Module.mem_diffOpsOfOrder_zero.1
    (lineConeHom_mem_order _ _))⟩

lemma lineConeMap_hasOrder (m n : ℤ) : HasOrder 0 (lineConeMap m n) :=
  lineConeHom_mem_order _ _

/-- The cone `O →id O` of the identity of `O` (degrees `0, 1`). -/
noncomputable def lineConeComplex : CochainComplex (DiffOpCat ℚ ℚ[X]) ℤ :=
  CochainComplex.of lineDeRhamX (fun n => lineConeMap n (n + 1)) fun n =>
    Subtype.ext <| AddMonoidHom.ext fun v => eq_zero_of_lineRank (lineDeRhamRank_eq_zero_or n) _ v

/-- The cone `O →id O` of `𝔸¹` as an Ω-complex (`d` of order `0`). -/
noncomputable def lineConeOmega : OmegaComplex ℚ ℚ[X] where
  toComplex := lineConeComplex
  hasOrder_d i j := by
    by_cases h : i + 1 = j
    · subst h
      change HasOrder 1 (CochainComplex.of.d lineDeRhamX (fun n => lineConeMap n (n + 1)) i (i + 1))
      rw [CochainComplex.of_d]
      exact (Module.mem_diffOpsOfOrder_succ 0).2 fun a => by
        rw [Module.mem_diffOpsOfOrder_zero.1 (lineConeMap_hasOrder i (i + 1)) a]
        exact zero_mem _
    · rw [lineConeComplex.shape i j h]
      exact HasOrder.zero 1 _ _
  commutator_commutator i a := AddMonoidHom.ext fun v =>
    eq_zero_of_lineRank (lineDeRhamRank_eq_zero_or i) _ v

lemma lineConeOmega_d (i : ℤ) : lineConeOmega.toComplex.d i (i + 1) = lineConeMap i (i + 1) :=
  CochainComplex.of_d lineDeRhamX (fun n => lineConeMap n (n + 1)) i

/-- The cone of the identity of `O_{𝔸¹}` with translations acting coordinatewise: a contractible
weakly `G_a`-equivariant Ω-complex. -/
noncomputable def lineConeEquivariant : WeaklyEquivariantOmegaComplex lineTranslationAction where
  toOmegaComplex := lineConeOmega
  act := lineDeRhamAct
  isAlgebraic := isAlgebraic_lineDeRhamAct
  act_smul t n f v := _root_.funext fun i => map_mul (lineTranslate t) f (v i)
  act_d t i j v := by
    by_cases h : i + 1 = j
    · subst h
      rw [lineConeOmega_d]
      refine _root_.funext fun l => ?_
      change ∑ j, lineTranslate t (v j) = lineTranslate t (∑ j, v j)
      exact (map_sum _ _ _).symm
    · rw [lineConeOmega.toComplex.shape i j h]
      exact (map_zero _).symm

/-- The zero endomorphism of `lineConeEquivariant`. -/
noncomputable def lineConeZero : lineConeEquivariant ⟶ lineConeEquivariant :=
  ⟨0, fun _ _ _ => (map_zero _).symm⟩

/-- The contracting homotopy `h = id : Ω¹ → Ω⁰`. -/
noncomputable def lineConeHtpy (i j : ℤ) : lineDeRhamX i ⟶ lineDeRhamX j :=
  if j + 1 = i then lineConeMap i j else 0

lemma lineDeRhamRank_of {n : ℤ} (h : n = 0 ∨ n = 1) : lineDeRhamRank n = 1 := if_pos h

lemma lineDeRhamRank_of_not {n : ℤ} (h : ¬ (n = 0 ∨ n = 1)) : lineDeRhamRank n = 0 := if_neg h

lemma lineConeHom_round_one {m n : ℕ} (hm : m = 1) (hn : n = 1) (v : Fin m → ℚ[X]) :
    lineConeHom n m (lineConeHom m n v) = v := by
  subst hm hn
  refine _root_.funext fun l => ?_
  change ∑ _j : Fin 1, ∑ j, v j = v l
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Subsingleton.elim l 0]

lemma lineConeHom_round_zero {m n : ℕ} (hn : n = 0) (v : Fin m → ℚ[X]) :
    lineConeHom n m (lineConeHom m n v) = 0 := by
  subst hn
  rw [show lineConeHom m 0 v = 0 from _root_.funext fun i => i.elim0, map_zero]

/-- `homotopic` is the `A`-linear `K`-equivariant homotopy: the identity of the contractible
weakly equivariant Ω-complex `lineConeEquivariant` (the cone of `id_O` on `𝔸¹`, translations
acting) is zero in `K̂(K\Y, Ω)`, by the equivariant contraction `h = id : Ω¹ → Ω⁰`.
Catalogue: rt-def-category-weakly-k-equivariant-complexes-derived-category. -/
theorem lineCone_id_eq_zero :
    (CategoryTheory.Quotient.functor
      (WeaklyEquivariantOmegaComplex.homotopic lineTranslationAction)).map (𝟙 lineConeEquivariant) =
    (CategoryTheory.Quotient.functor
      (WeaklyEquivariantOmegaComplex.homotopic lineTranslationAction)).map lineConeZero := by
  refine CategoryTheory.Quotient.sound _ ⟨
    { hom := lineConeHtpy
      zero := fun i j h => if_neg h
      comm := fun i => ?_ }, fun i j => ?_, fun t i j v => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl)]
    erw [lineConeOmega_d, lineConeOmega_d]
    rw [lineConeHtpy, if_pos rfl, lineConeHtpy, if_pos rfl]
    refine DiffOpCat.hom_ext fun (v : Fin (lineDeRhamRank (j + 1)) → ℚ[X]) => ?_
    show v = lineConeHom _ _ (lineConeHom _ _ v) + lineConeHom _ _ (lineConeHom _ _ v) + 0
    by_cases h0 : j + 1 = 0
    · rw [lineConeHom_round_one (lineDeRhamRank_of (by omega)) (lineDeRhamRank_of (by omega)),
        lineConeHom_round_zero (lineDeRhamRank_of_not (by omega)), add_zero, add_zero]
    by_cases h1 : j + 1 = 1
    · rw [lineConeHom_round_zero (lineDeRhamRank_of_not (by omega)),
        lineConeHom_round_one (lineDeRhamRank_of (by omega)) (lineDeRhamRank_of (by omega)),
        zero_add, add_zero]
    have hr : lineDeRhamRank (j + 1) = 0 := lineDeRhamRank_of_not (by omega)
    exact _root_.funext fun l => absurd l.isLt (by omega)
  · change HasOrder 0 (lineConeHtpy i j)
    unfold lineConeHtpy; split_ifs
    · exact lineConeMap_hasOrder i j
    · exact HasOrder.zero 0 _ _
  · change (lineConeHtpy i j).1 _ = lineConeEquivariant.act t j ((lineConeHtpy i j).1 v)
    by_cases h : j + 1 = i
    · rw [lineConeHtpy, if_pos h]
      refine _root_.funext fun l => ?_
      change ∑ x, lineTranslate t (v x) = lineTranslate t (∑ x, v x)
      exact (map_sum _ _ _).symm
    · rw [lineConeHtpy, if_neg h]
      exact (map_zero _).symm

end OmegaComplex

end DiffOpCat

end
