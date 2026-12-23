import Canon.RepresentationTheory.GeometricLanglands.MonoidalAction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

section Eigenobject

open MonoidalLeftAction

/-- The trivial action of a monoidal category `C` on a category `D`. -/
@[instance_reducible]
def trivialMonoidalLeftAction (C D : Type*) [Category C] [MonoidalCategory C] [Category D] :
    MonoidalLeftAction C D where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- `Discrete PUnit` is symmetric monoidal. -/
instance : SymmetricCategory (Discrete PUnit.{1}) where
  symmetry _ _ := Subsingleton.elim _ _

/-- Coherence forces the unit eigenvalue to act by the identity. For the trivial action and
`σ = 𝟭` on `Discrete PUnit`, every eigenobject structure on `Bool` has `γ = 𝟙`, so the swap of
`Bool` (a natural but incoherent `γ`) is excluded.
Catalogue: rt-def-eigenobject-tensor-category-acting-category. -/
theorem eigenobject_trivialAction_iso_eq_id :
    letI := trivialMonoidalLeftAction (Discrete PUnit.{1} × Discrete PUnit.{1}) Type
    ∀ E : MonoidalCategory.Eigenobject (𝟭 (Discrete PUnit.{1})) (W := Type) Bool,
      (E.iso ⟨⟨⟩⟩).hom = 𝟙 Bool := by
  let := trivialMonoidalLeftAction (Discrete PUnit.{1} × Discrete PUnit.{1}) Type
  intro E
  have h : 𝟙 Bool ≫ 𝟙 Bool ≫ (E.iso ⟨⟨⟩⟩).hom ≫ 𝟙 Bool =
      (E.iso ⟨⟨⟩⟩).hom ≫ 𝟙 Bool ≫ 𝟙 Bool ≫ 𝟙 Bool ≫ (E.iso ⟨⟨⟩⟩).hom ≫ 𝟙 Bool ≫ 𝟙 Bool :=
    E.coherence ⟨⟨⟩⟩ ⟨⟨⟩⟩
  simp only [Category.id_comp] at h
  exact (cancel_epi (E.iso ⟨⟨⟩⟩).hom).1 (h.symm.trans (Category.comp_id _).symm)

/-- An eigenobject needs `a(w) ≅ σ(a) ⊗ w` for every `a`. For `Type × Type` acting on itself
with `σ = 𝟭 Type`, `w = (∅, Bool)` is no eigenobject: at `a = ∅` the second factors are
`1 × Bool` and `∅ × Bool`.
Catalogue: rt-def-eigenobject-tensor-category-acting-category. -/
theorem eigenobject_isEmpty_empty_bool :
    IsEmpty (MonoidalCategory.Eigenobject (𝟭 Type) (W := Type × Type)
      ((PEmpty, Bool) : Type × Type)) :=
  ⟨fun E ↦ (Prod.fst ((E.iso PEmpty).hom.2 (⟨⟨⟩, true⟩ : PUnit × Bool) : PEmpty × Bool)).elim⟩

end Eigenobject

section Intertwining

/-- `f^*` in the support model, `φ ↦ φ ∘ f`, as a monoid map. -/
def supportPull {X Y : Type} (f : X ⟶ Y) : (Y → Bool) →* (X → Bool) :=
  MonoidHom.pi fun x ↦ Pi.evalMonoidHom (fun _ : Y ↦ Bool) (f x)

/-- The trivial shift of the support model. -/
def supportShift (X : Type) : ShiftMkCore (Discrete (X → Bool)) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

open Classical in
/-- Supports of sheaves on types. `D(X) = X → Bool` (discrete), `⊗` is pointwise `&&`,
`f^*` is precomposition and `f_!` is the image. -/
noncomputable def supportModel : ShriekSheafFormalism.{0} Type where
  D X := Discrete (X → Bool)
  monoidal X := Discrete.monoidal (X → Bool)
  hasShift X := hasShiftMk _ _ (supportShift X)
  pull f := Discrete.monoidalFunctor (supportPull f)
  pullMonoidal f := Discrete.monoidalFunctorMonoidal (supportPull f)
  pushShriek f := Discrete.functor fun φ ↦ ⟨fun y ↦ decide (∃ x, f x = y ∧ φ x = true)⟩
  pullId _ := Discrete.natIso fun _ ↦ Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ ↦ Iso.refl _
  pushShriekId _ := Discrete.natIso fun φ ↦ eqToIso (Discrete.ext (funext fun y ↦
    Bool.eq_iff_iff.2 (by
      change decide (∃ x, x = y ∧ φ.as x = true) = true ↔ φ.as y = true
      simp only [decide_eq_true_eq, exists_eq_left])))

/-- The indicator of `(false, false)` in `Bool × Bool`. -/
def deltaFF (x : Bool × Bool) : Bool := decide (x = (false, false))

/-- The support of `I_{w₀}(φ)` in the support model, with `B̃ = Bool`. -/
noncomputable def toyIntertwining (U : Type) (u : U ⟶ Bool ⊗ Bool) (φ : Bool × Bool → Bool) :
    Bool × Bool → Bool :=
  ((supportModel.intertwiningFunctor Bool U u).obj (Discrete.mk φ)).as

/-- `U = {(false, true)}`. -/
def pairFT : PUnit.{1} ⟶ Bool ⊗ Bool := TypeCat.ofHom fun _ ↦ ((false, true) : Bool × Bool)

/-- `I_{w₀}` moves along `U` from `x₂` to `y₂` and keeps `x₁`: `I(δ_{(f,f)})` contains
`(false, true)`.
Catalogue: rt-def-intertwining-functor. -/
theorem toyIntertwining_delta_mem : toyIntertwining PUnit pairFT deltaFF (false, true) = true :=
  @decide_eq_true _ (Classical.propDecidable _) ⟨(false, PUnit.unit), rfl, rfl⟩

/-- `I_{w₀}` keeps `x₁ = y₁`: `I(δ_{(f,f)})` does not contain `(true, true)`.
Catalogue: rt-def-intertwining-functor. -/
theorem toyIntertwining_delta_not_mem :
    toyIntertwining PUnit pairFT deltaFF (true, true) = false :=
  @decide_eq_false _ (Classical.propDecidable _) fun ⟨v, h1, h2⟩ ↦ by
    have e1 : (show Bool × PUnit from v).1 = true := congrArg Prod.fst h1
    have e2 : (show Bool × PUnit from v).1 = false := congrArg Prod.fst (of_decide_eq_true h2)
    exact Bool.false_ne_true (e2.symm.trans e1)

/-- Degenerate case: for an empty orbit `U = ∅`, `I_{w₀}` is zero.
Catalogue: rt-def-intertwining-functor. -/
theorem toyIntertwining_empty (φ : Bool × Bool → Bool) (x : Bool × Bool) :
    toyIntertwining PEmpty (TypeCat.ofHom (PEmpty.elim : PEmpty → Bool × Bool)) φ x = false :=
  @decide_eq_false _ (Classical.propDecidable _) fun ⟨v, _, _⟩ ↦
    (Prod.snd (show Bool × PEmpty from v)).elim

end Intertwining

section ProVect

variable {k : Type u} [Field k]

/-- The unit of `⊗→` is the constant pro-object `k`: `Hom_{Pro}(𝟙, c(M)) ≃ M`. This combines
`homForget` at `𝟙` with the unit isomorphism `Hom(𝟙, -) ≅ 𝟭` of `homMonoidal`.
Catalogue: rt-con-convolution-tensor-product-pro. -/
theorem ProVectConvolution.proHom_unit_equiv (T : ProVectConvolution k) (M : ModuleCat.{u} k) :
    letI := T.monoidal
    Nonempty ((𝟙_ (Ind (ModuleCat.{u} k)ᵒᵖ)ᵒᵖ ⟶
      (Ind.yoneda (C := (ModuleCat.{u} k)ᵒᵖ)).rightOp.obj M) ≃ M) := by
  let := T.monoidal
  let := endofunctorMonoidalCategory (ModuleCat.{u} k)
  let := T.homMonoidal
  exact ⟨(((T.homForget.app (op (𝟙_ _))).app M).symm ≪≫
    (forget (ModuleCat.{u} k)).mapIso ((Functor.Monoidal.εIso T.homFunctor).app M).symm).toEquiv⟩

/-- `⊗→` corresponds to composition in the source's order, on pro-Hom sets:
`Hom_{Pro}(V ⊗→ W, c(M)) ≃ Hom_{Pro}(W, c(Hom(V, M)))`. This combines `homForget` at `V ⊗→ W`
and at `W` with the tensor isomorphism of `homMonoidal`.
Catalogue: rt-con-convolution-tensor-product-pro. -/
theorem ProVectConvolution.proHom_tensor_equiv (T : ProVectConvolution k)
    (P Q : (Ind (ModuleCat.{u} k)ᵒᵖ)ᵒᵖ) (M : ModuleCat.{u} k) :
    letI := T.monoidal
    Nonempty ((P ⊗ Q ⟶ (Ind.yoneda (C := (ModuleCat.{u} k)ᵒᵖ)).rightOp.obj M) ≃
      (Q ⟶ (Ind.yoneda (C := (ModuleCat.{u} k)ᵒᵖ)).rightOp.obj
        ((T.homFunctor.obj (op P)).obj M))) := by
  let := T.monoidal
  let := endofunctorMonoidalCategory (ModuleCat.{u} k)
  let := T.homMonoidal
  exact ⟨(((T.homForget.app (op (P ⊗ Q))).app M).symm ≪≫
    (forget (ModuleCat.{u} k)).mapIso
      ((Functor.Monoidal.μIso T.homFunctor (op P) (op Q)).app M).symm ≪≫
    (T.homForget.app (op Q)).app ((T.homFunctor.obj (op P)).obj M)).toEquiv⟩

/-- On a constant pro-object `c(M')`, `Hom(c(M'), -)` is `Hom(M', -)` pointwise on underlying
sets. This combines `homForget` with full faithfulness of Mathlib's `Ind.yoneda`.
Catalogue: rt-con-convolution-tensor-product-pro. -/
theorem ProVectConvolution.homFunctor_constant_equiv (T : ProVectConvolution k)
    (M' M : ModuleCat.{u} k) :
    Nonempty ((forget (ModuleCat.{u} k)).obj ((T.homFunctor.obj
      (op ((Ind.yoneda (C := (ModuleCat.{u} k)ᵒᵖ)).rightOp.obj M'))).obj M) ≃ (M' ⟶ M)) :=
  ⟨((T.homForget.app _).app M).toEquiv.trans ((opEquiv _ _).trans
    ((Functor.FullyFaithful.ofFullyFaithful Ind.yoneda).homEquiv.symm.trans (opEquiv _ _)))⟩

end ProVect

section HarishChandra

variable {U : Type u} [Ring U] {HC : Type*} [Category HC] [MonoidalCategory HC] {E : Type*}
  [Category E]

/-- The transferred tensor product has the underlying `U`-module of the bimodule tensor product,
in the same order: `M ⊗ N` has underlying module that of `e⁻¹M ⊗ e⁻¹N`.
Catalogue: rt-con-monoidal-structures-equivariant-u-sym-module-categories. -/
theorem HarishChandraTransfer.forget_tensor (T : HarishChandraTransfer.{u} U HC E) (X Y : E) :
    letI := T.monoidal
    Nonempty (T.forgetEquivariance.obj (X ⊗ Y) ≅
      T.forgetRight.obj (T.equiv.inverse.obj X ⊗ T.equiv.inverse.obj Y)) :=
  ⟨T.underlying.app _⟩

/-- The transferred unit has the underlying module of the unit bimodule (`Uℏ` itself).
Catalogue: rt-con-monoidal-structures-equivariant-u-sym-module-categories. -/
theorem HarishChandraTransfer.forget_unit (T : HarishChandraTransfer.{u} U HC E) :
    letI := T.monoidal
    Nonempty (T.forgetEquivariance.obj (𝟙_ E) ≅ T.forgetRight.obj (𝟙_ HC)) :=
  ⟨T.underlying.app _⟩

/-- Degenerate witness: the trivial group `Ǧ = 1`, so `ǧ = 0` and `U = Sym(ǧ) = ℚ`. A
Harish-Chandra bimodule is then a `ℚ`-module (both actions agree), with `⊗_ℚ`, and an
equivariant module is a `ℚ`-module; `equiv` and both forgetful functors are identities.
Catalogue: rt-con-monoidal-structures-equivariant-u-sym-module-categories. -/
def harishChandraTransfer_trivialGroup :
    HarishChandraTransfer ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  equiv := CategoryTheory.Equivalence.refl
  forgetRight := 𝟭 _
  forgetEquivariance := 𝟭 _
  underlying := Iso.refl _

end HarishChandra

section Lambda

open DualNumber

variable (k : Type u) [Field k]

/-- Test (module-level part). `Λ` is a projective `Λ`-module and the augmentation `k` is not:
`ε • 1 = 0` in `k`, but `ε` kills no lift of `1` to `Λ`.
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
theorem DualNumber.augmentationModule_not_projective :
    Module.Projective k[ε] k[ε] ∧ ¬ Module.Projective k[ε] (DualNumber.augmentationModule k) := by
  refine ⟨inferInstance, fun hP ↦ ?_⟩
  let π : k[ε] →ₗ[k[ε]] DualNumber.augmentationModule k :=
    { toFun := fun x ↦ (TrivSqZeroExt.fst x : k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id
    (fun y ↦ ⟨TrivSqZeroExt.inl (y : k), rfl⟩)
  have h1 : TrivSqZeroExt.fst (s (1 : k)) = 1 := LinearMap.congr_fun hs (1 : k)
  have h3 : (DualNumber.eps : k[ε]) • (show DualNumber.augmentationModule k from (1 : k)) = 0 :=
    show (0 : k) * 1 = 0 from zero_mul _
  have h2 := s.map_smul (DualNumber.eps : k[ε]) (show DualNumber.augmentationModule k from (1 : k))
  rw [h3, map_zero] at h2
  have h4 := congrArg TrivSqZeroExt.snd h2
  simp [h1] at h4

/-- `ε = y₋₁` sits in cohomological degree `-1` and weight `2`, and `1` in bidegree `(0, 0)`.
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
theorem DualNumber.eps_mem_koszulBigrading :
    (DualNumber.eps : k[ε]) ∈ DualNumber.koszulBigrading k (-1, 2) ∧
      (1 : k[ε]) ∈ DualNumber.koszulBigrading k (0, 0) := by
  refine ⟨?_, ?_⟩
  · rw [DualNumber.koszulBigrading, if_neg (by decide), if_pos rfl]
    exact Submodule.mem_span_singleton_self _
  · rw [DualNumber.koszulBigrading, if_pos rfl]
    exact Submodule.mem_span_singleton_self _

/-- Non-instance: `ε` is not in cohomological degree `+1` (the degree of the Koszul dual
generator of `S^♮`).
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
theorem DualNumber.eps_not_mem_koszulBigrading_one :
    (DualNumber.eps : k[ε]) ∉ DualNumber.koszulBigrading k (1, 2) := by
  rw [DualNumber.koszulBigrading, if_neg (by decide), if_neg (by decide), Submodule.mem_bot]
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

/-- `ε` acts by zero on the augmentation module, and it is one-dimensional over `k` (for the
`k`-structure restricted along `k → k[ε]`).
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
theorem DualNumber.eps_smul_augmentationModule_finrank :
    (∀ x : DualNumber.augmentationModule k, (DualNumber.eps : k[ε]) • x = 0) ∧
      letI : Module k (DualNumber.augmentationModule k) := Module.compHom _ (algebraMap k k[ε])
      Module.finrank k (DualNumber.augmentationModule k) = 1 := by
  refine ⟨fun x ↦ show (0 : k) * (show k from x) = 0 from zero_mul _, ?_⟩
  let : Module k (DualNumber.augmentationModule k) := Module.compHom _ (algebraMap k k[ε])
  let e : DualNumber.augmentationModule k ≃ₗ[k] k :=
    { toFun := fun x ↦ (show k from x)
      invFun := fun x ↦ (show DualNumber.augmentationModule k from x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- The short exact sequence `0 → k →ε Λ → k → 0` of `Λ`-modules (`a ↦ aε`, then `fst`);
its outer terms are `augmentationModule k`. -/
noncomputable def DualNumber.augmentationShortComplex : ShortComplex (ModuleCat.{u} k[ε]) :=
  letI : Module k[ε] k := Module.compHom k (TrivSqZeroExt.fstHom k k k).toRingHom
  ModuleCat.shortComplexOfCompEqZero (M := k) (L := k)
    ({ toFun := fun x ↦ TrivSqZeroExt.inr x
       map_add' := fun x y ↦ by ext <;> simp
       map_smul' := fun r x ↦ by
        change TrivSqZeroExt.inr (TrivSqZeroExt.fst r * x) = r * TrivSqZeroExt.inr x
        ext <;> simp [mul_comm] } : k →ₗ[k[ε]] k[ε])
    ({ toFun := fun x ↦ TrivSqZeroExt.fst x
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : k[ε] →ₗ[k[ε]] k)
    (by ext x; rfl)

/-- `0 → k →ε Λ → k → 0` is short exact. -/
theorem DualNumber.augmentationShortComplex_shortExact :
    (DualNumber.augmentationShortComplex k).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    constructor
    · intro hy
      have hy' : TrivSqZeroExt.fst y = 0 := hy
      exact ⟨TrivSqZeroExt.snd y, TrivSqZeroExt.ext hy'.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  · intro x y h
    exact congrArg TrivSqZeroExt.snd h
  · intro x
    exact ⟨TrivSqZeroExt.inl x, rfl⟩

/-- Test, module-level form. The augmentation `k` has infinite projective dimension over
`Λ = k[ε]`, so it is not perfect, while `Λ` has projective dimension `0`. Proof: the periodic
resolution `… → Λ →ε Λ → k`, i.e. `0 → k → Λ → k → 0` with `Λ` projective, gives
`pd k < n + 2 ↔ pd k < n + 1`, and `k` is not projective.
Catalogue: rt-con-koszul-dual-exterior-algebra-modules. -/
theorem DualNumber.projectiveDimension_augmentationModule :
    projectiveDimension (DualNumber.augmentationModule k) = ⊤ ∧
      projectiveDimension (ModuleCat.of k[ε] k[ε]) = 0 := by
  have hS := DualNumber.augmentationShortComplex_shortExact k
  have hP : Projective (DualNumber.augmentationShortComplex k).X₂ :=
    (ModuleCat.of k[ε] k[ε]).projective_of_categoryTheory_projective
  have key : ∀ n : ℕ, ¬ HasProjectiveDimensionLT (DualNumber.augmentationModule k) (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      have : Projective (DualNumber.augmentationModule k) :=
        projective_iff_hasProjectiveDimensionLT_one.2 h
      exact (DualNumber.augmentationModule_not_projective k).2
        (DualNumber.augmentationModule k).projective_of_module_projective
    | succ n ih =>
      intro h
      exact ih ((hS.hasProjectiveDimensionLT_X₃_iff n hP).1 h)
  refine ⟨?_, ModuleCat.projectiveDimension_eq_zero_of_projective _⟩
  by_contra h
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).1 h
  exact key n hn

end Lambda

