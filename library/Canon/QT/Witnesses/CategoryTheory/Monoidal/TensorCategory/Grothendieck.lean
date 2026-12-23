import Canon.CategoryTheory.Monoidal.TensorCategory.Grothendieck
import Mathlib.RepresentationTheory.FDRep
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Algebra.Category.ModuleCat.Free

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Grothendieck

section TensorSubcategory

variable {V : Type*} [Category* V] [MonoidalCategory V] {G : Type*} [Group G]

/-- The `G`-objects on which every element of `N` acts trivially. -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action V G) := fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- Helper (zig-zag): an endomorphism `f` of `B` with `η ≫ A ◁ f = η` is the identity. -/
theorem zigzag_right {A B : V} (η : 𝟙_ V ⟶ A ⊗ B) (ε : B ⊗ A ⟶ 𝟙_ V) (f : B ⟶ B)
    (hz : B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B = (ρ_ B).hom ≫ (λ_ B).inv)
    (hη : η ≫ A ◁ f = η) : f = 𝟙 B := by
  have key : (B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B) ≫ 𝟙_ V ◁ f =
      B ◁ η ≫ (α_ B A B).inv ≫ ε ▷ B := by
    simp only [Category.assoc, ← whisker_exchange]
    rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, hη]
  rw [hz, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc] at key
  have := (cancel_mono (λ_ B).inv).1 key
  rw [← cancel_epi (ρ_ B).hom, this, Category.comp_id]

/-- Helper (zig-zag): an endomorphism `f` of `A` with `η ≫ f ▷ B = η` is the identity. -/
theorem zigzag_left {A B : V} (η : 𝟙_ V ⟶ A ⊗ B) (ε : B ⊗ A ⟶ 𝟙_ V) (f : A ⟶ A)
    (hz : η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε = (λ_ A).hom ≫ (ρ_ A).inv)
    (hη : η ≫ f ▷ B = η) : f = 𝟙 A := by
  have key : (η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε) ≫ f ▷ 𝟙_ V =
      η ▷ A ≫ (α_ A B A).hom ≫ A ◁ ε := by
    simp only [Category.assoc, whisker_exchange, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, hη]
  rw [hz, Category.assoc, ← rightUnitor_inv_naturality, ← Category.assoc] at key
  have := (cancel_mono (ρ_ A).inv).1 key
  rw [← cancel_epi (λ_ A).hom, this, Category.comp_id]

/-- If `n` acts trivially on `X` and `X ⊣ Y`, it acts trivially on `Y`. -/
theorem ρ_eq_id_right {X Y : Action V G} [ExactPairing X Y] {n : G} (hX : X.ρ n = 𝟙 X.V) :
    Y.ρ n = 𝟙 Y.V := by
  have hz := congrArg Action.Hom.hom (ExactPairing.coevaluation_evaluation X Y)
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
    Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom] at hz
  refine zigzag_right (η_ X Y).hom (ε_ X Y).hom _ hz ?_
  have h := (η_ X Y).comm n
  rw [Action.tensor_ρ, hX, id_tensorHom] at h
  exact h.symm.trans (by simp)

/-- If `n` acts trivially on `Y` and `X ⊣ Y`, it acts trivially on `X`. -/
theorem ρ_eq_id_left {X Y : Action V G} [ExactPairing X Y] {n : G} (hY : Y.ρ n = 𝟙 Y.V) :
    X.ρ n = 𝟙 X.V := by
  have hz := congrArg Action.Hom.hom (ExactPairing.evaluation_coevaluation X Y)
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
    Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at hz
  refine zigzag_left (η_ X Y).hom (ε_ X Y).hom _ hz ?_
  have h := (η_ X Y).comm n
  rw [Action.tensor_ρ, hY, tensorHom_id] at h
  exact h.symm.trans (by simp)

/-- The subcategory `Rep(S₃/A₃)` is proper: the permutation representation of `S₃` on `ℚ³` is not
in it (the 3-cycle `finRotate 3 ∈ A₃` moves the basis vector `e₀` to `e₁`). -/
theorem permRep_not_trivialOn :
    ¬ trivialOn (V := FGModuleCat.{0} ℚ) (alternatingGroup (Fin 3))
      (FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))) := by
  intro h
  have hc : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have h1 := LinearMap.congr_fun (congrArg (fun f => ModuleCat.Hom.hom f.hom) (h _ hc))
    (show (FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))).V from
      MonoidAlgebra.single (0 : Fin 3) (1 : ℚ))
  change Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3)
    (MonoidAlgebra.single 0 1) = MonoidAlgebra.single 0 1 at h1
  rw [Representation.ofMulAction_single] at h1
  have h2 := (MonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h1
  exact absurd h2 (by decide)

end TensorSubcategory

section Categorification

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `Vec_ℚ`: finite-dimensional `ℚ`-vector spaces. -/
abbrev VecQ : Type 1 := FGModuleCat.{0} ℚ

/-- Left duals in `Vec_ℚ` through the symmetry. -/
noncomputable instance : RigidCategory VecQ := BraidedCategory.rigidCategoryOfRightRigidCategory

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℚ`, `f ↦ f 1`. -/
def homUnitEquiv (W : VecQ) : (𝟙_ VecQ ⟶ W) ≃ₗ[ℚ] W where
  toFun f := f.hom.hom (1 : ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℚ _))
  right_inv w := one_smul ℚ w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `ℚ`-modules. -/
noncomputable def homBiproductEquiv {n : ℕ} (X : VecQ) (S : Fin n → VecQ) :
    (X ⟶ ⨁ S) ≃ₗ[ℚ] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec_ℚ` is injective. -/
theorem injective_of_mono {X Y : VecQ} (f : Y ⟶ X) [Mono f] : Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of ℚ (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `ℚ` of `Vec_ℚ` is simple. -/
instance simple_unit : Simple (𝟙_ VecQ) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ VecQ)
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := ℚ) (congrArg (fun g => g.hom.hom (1 : ℚ)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        let a : ℚ := f.hom.hom y
        have ha : a ≠ 0 := hy
        refine ⟨a⁻¹ • (show ℚ from c) • y, ?_⟩
        rw [map_smul, map_smul]
        change a⁻¹ * ((show ℚ from c) * a) = (show ℚ from c)
        rw [mul_comm (show ℚ from c), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec_ℚ` is isomorphic to the unit `ℚ`. -/
theorem nonempty_iso_unit_of_simple (X : VecQ) [Simple X] : Nonempty (X ≅ 𝟙_ VecQ) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ VecQ ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective ℚ hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul ℚ x).symm.trans (congrArg (fun u => u.hom.hom (1 : ℚ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `dim ⨁_{i < n} ℚ = n` in `Vec_ℚ`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank ℚ (⨁ fun _ : Fin n => 𝟙_ VecQ : VecQ) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => homUnitEquiv (𝟙_ VecQ)).finrank_eq]
  exact Module.finrank_fin_fun ℚ

/-- `Vec_ℚ` is a (multi)fusion category. -/
instance : IsMultifusionCategory ℚ VecQ where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X :=
    ⟨Module.finrank ℚ X, fun _ => 𝟙_ _, fun _ => inferInstance,
      ⟨(LinearEquiv.ofFinrankEq X _ (finrank_biproduct_unit _).symm).toFGModuleCatIso⟩⟩
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit_of_simple X⟩⟩

/-- The Z₊-ring `ℤ` with basis `{1}` (indexed by `Unit`). -/
noncomputable def intZPlusRing : ZPlusRing Unit ℤ where
  basis := Module.Basis.singleton Unit ℤ
  isZPlusBasis _ _ _ := by simp
  repr_one_nonneg _ := by simp

theorem intZPlusRing_basis (i : Unit) : intZPlusRing.basis i = 1 :=
  Module.Basis.singleton_apply _ _ _

/-- The trivial involution induces the identity. -/
theorem intZPlusRing_dualMap_id : intZPlusRing.dualMap id = LinearMap.id :=
  intZPlusRing.basis.constr_self ℤ LinearMap.id

/-- `τ(1) = 1`. -/
theorem intZPlusRing_tau_one : intZPlusRing.tau 1 = 1 := by
  have h := intZPlusRing.basis.constr_basis ℤ (intZPlusRing.unitIndices.indicator (1 : Unit → ℤ)) ()
  rw [intZPlusRing_basis] at h
  rw [ZPlusRing.tau, h]
  refine Set.indicator_of_mem (s := intZPlusRing.unitIndices) (f := (1 : Unit → ℤ)) ?_
  change intZPlusRing.basis.repr 1 () ≠ 0
  simp [intZPlusRing]

/-- The based ring `ℤ` with basis `{1}` (indexed by `Unit`), trivial involution: the Grothendieck
ring of `Vec`. -/
noncomputable def intBasedRing : BasedRing Unit ℤ where
  toZPlusRing := intZPlusRing
  dual := id
  dual_involutive _ := rfl
  dualMap_mul a b := by rw [intZPlusRing_dualMap_id, LinearMap.id_apply, LinearMap.id_apply,
    LinearMap.id_apply, mul_comm]
  tau_mul_dual i := by
    change intZPlusRing.tau (intZPlusRing.basis i * intZPlusRing.basis i) = 1
    rw [intZPlusRing_basis, mul_one, intZPlusRing_tau_one]
  tau_mul_of_ne i j h := absurd (Subsingleton.elim i j) h

/-- Dimension is additive on short exact sequences of `Vec_ℚ`. -/
theorem finrank_shortExact {S : ShortComplex VecQ} (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have h := hS.map_of_exact (forget₂ VecQ (ModuleCat.{0} ℚ))
  have : Module.Finite ℚ (S.map (forget₂ VecQ (ModuleCat.{0} ℚ))).X₁ :=
    inferInstanceAs (Module.Finite ℚ S.X₁)
  have : Module.Finite ℚ (S.map (forget₂ VecQ (ModuleCat.{0} ℚ))).X₃ :=
    inferInstanceAs (Module.Finite ℚ S.X₃)
  exact ModuleCat.free_shortExact_finrank_add h rfl rfl

/-- Isomorphic objects of `Vec_ℚ` have the same dimension. -/
theorem finrank_eq_of_iso {X Y : VecQ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

/-- The dimension, as a monoid homomorphism on isomorphism classes. -/
noncomputable def dimSkeleton : Skeleton VecQ →* ℤ where
  toFun := Quotient.lift (fun X : VecQ => (Module.finrank ℚ X : ℤ))
    fun _ _ ⟨e⟩ => congrArg Nat.cast (finrank_eq_of_iso e)
  map_one' := by
    rw [Skeleton.one_eq]
    change ((Module.finrank ℚ ℚ : ℕ) : ℤ) = 1
    simp
  map_mul' x y := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rename_i X Y
    rw [← Skeleton.toSkeleton_tensorObj]
    change ((Module.finrank ℚ (X ⊗[ℚ] Y) : ℕ) : ℤ) = (Module.finrank ℚ X : ℤ) * Module.finrank ℚ Y
    rw [Module.finrank_tensorProduct, Nat.cast_mul]

theorem dimSkeleton_toSkeleton (X : VecQ) :
    dimSkeleton (toSkeleton X) = Module.finrank ℚ X := rfl

/-- The dimension `K₀(Vec_ℚ) → ℤ`. -/
noncomputable def dimK0 : GrothendieckRing VecQ →+* ℤ :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ ℤ (Skeleton VecQ) dimSkeleton).toRingHom, by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of,
      dimSkeleton_toSkeleton, finrank_shortExact hS, Nat.cast_add]⟩

/-- A zero object has class `0`. -/
theorem cls_of_isZero {Z : VecQ} (hZ : IsZero Z) : GrothendieckRing.cls Z = 0 := by
  let S : ShortComplex VecQ := ShortComplex.mk (𝟙 Z) (𝟙 Z) (hZ.eq_of_src _ _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ (S := S) hZ
      mono_f := ⟨fun g h _ => hZ.eq_of_tgt g h⟩
      epi_g := ⟨fun g h _ => hZ.eq_of_src g h⟩ }
  have h : GrothendieckRing.cls Z = GrothendieckRing.cls Z + GrothendieckRing.cls Z := by
    have := RingQuot.mkRingHom_rel (r := grothendieckRel VecQ)
      (x := MonoidAlgebra.of ℤ _ (toSkeleton Z))
      (y := MonoidAlgebra.of ℤ _ (toSkeleton Z) + MonoidAlgebra.of ℤ _ (toSkeleton Z))
      ⟨S, hS, rfl, rfl⟩
    rw [map_add] at this
    exact this
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- `[X₂] = [X₁] + [X₃]` for a short exact sequence. -/
theorem cls_shortExact {S : ShortComplex VecQ} (hS : S.ShortExact) :
    GrothendieckRing.cls S.X₂ = GrothendieckRing.cls S.X₁ + GrothendieckRing.cls S.X₃ := by
  have := RingQuot.mkRingHom_rel (r := grothendieckRel VecQ)
    (x := MonoidAlgebra.of ℤ _ (toSkeleton S.X₂))
    (y := MonoidAlgebra.of ℤ _ (toSkeleton S.X₁) + MonoidAlgebra.of ℤ _ (toSkeleton S.X₃))
    ⟨S, hS, rfl, rfl⟩
  rw [map_add] at this
  exact this

/-- `[𝟙] = 1`. -/
theorem cls_tensorUnit : GrothendieckRing.cls (𝟙_ VecQ) = 1 := by
  simp only [GrothendieckRing.cls, ← Skeleton.one_eq, map_one]

/-- The class of `X` in `K₀(Vec_ℚ)` is `dim X`. -/
theorem cls_eq_finrank (X : VecQ) :
    GrothendieckRing.cls X = (Module.finrank ℚ X : GrothendieckRing VecQ) := by
  induction h : Module.finrank ℚ X generalizing X with
  | zero =>
    rw [Nat.cast_zero]
    refine cls_of_isZero ((IsZero.iff_id_eq_zero X).2 ?_)
    have : Subsingleton X := Module.finrank_zero_iff.1 h
    ext x
    exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra! h'
      have : Subsingleton X := ⟨fun a b => (h' a).trans (h' b).symm⟩
      rw [Module.finrank_zero_of_subsingleton] at h
      exact absurd h (Nat.succ_ne_zero n).symm
    let f : 𝟙_ VecQ ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
    have : Mono f := ⟨fun g h hgh => by
      ext y
      exact smul_left_injective ℚ hx (congrArg (fun u => u.hom.hom y) hgh)⟩
    have hS : (ShortComplex.cokernelSequence f).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) ‹_› inferInstance
    have hd := finrank_shortExact hS
    have h1 : Module.finrank ℚ (𝟙_ VecQ) = 1 := Module.finrank_self ℚ
    change Module.finrank ℚ X =
      Module.finrank ℚ (𝟙_ VecQ) + Module.finrank ℚ (show VecQ from cokernel f) at hd
    have hc : Module.finrank ℚ (show VecQ from cokernel f) = n := by omega
    change GrothendieckRing.cls (ShortComplex.cokernelSequence f).X₂ = _
    rw [cls_shortExact hS]
    change GrothendieckRing.cls (𝟙_ VecQ) + GrothendieckRing.cls (show VecQ from cokernel f) = _
    rw [cls_tensorUnit, ih _ hc, Nat.cast_succ, add_comm]

/-- `K₀(Vec_ℚ) ≅ ℤ`. -/
noncomputable def grothendieckRingEquiv : ℤ ≃+* GrothendieckRing VecQ := by
  refine RingEquiv.ofBijective (Int.castRingHom _) ⟨fun a b hab => ?_, fun z => ?_⟩
  · have := congrArg dimK0 hab
    simpa only [eq_intCast, map_intCast, Int.cast_id] using this
  · obtain ⟨a, rfl⟩ := RingQuot.mkRingHom_surjective (grothendieckRel VecQ) z
    induction a using MonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨X, rfl⟩ := Quotient.exists_rep x
      exact ⟨Module.finrank ℚ X, by
        rw [eq_intCast, Int.cast_natCast, ← cls_eq_finrank]; rfl⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [map_add, map_add, hm, hn]⟩
    | smul r a ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨r * m, by rw [map_mul, hm, map_zsmul, zsmul_eq_mul, eq_intCast]⟩

/-- `Vec_ℚ` has exactly one simple class, `[ℚ]`. -/
noncomputable instance : Unique (SimpleClass VecQ) where
  default := ⟨⟦𝟙_ VecQ⟧, Simple.of_iso (Classical.choice (Quotient.mk_out (s :=
    isIsomorphicSetoid VecQ) (𝟙_ VecQ)))⟩
  uniq := by
    rintro ⟨x, hx⟩
    refine Subtype.ext ?_
    change x = ⟦𝟙_ VecQ⟧
    rw [← Quotient.out_eq x]
    exact Quotient.sound (nonempty_iso_unit_of_simple x.out)

/-- The simple object of `Vec_ℚ` has class `1`. -/
theorem cls_simpleClass (i : SimpleClass VecQ) : GrothendieckRing.cls i.1.out = 1 := by
  have : Simple i.1.out := i.2
  have h1 : Module.finrank ℚ (𝟙_ VecQ) = 1 := Module.finrank_self ℚ
  rw [cls_eq_finrank, finrank_eq_of_iso (nonempty_iso_unit_of_simple i.1.out).some, h1,
    Nat.cast_one]

/-- Inhabitant: `Vec_ℚ` is a categorification of the based ring `ℤ` (basis `{1}`): the dimension
identifies `K₀(Vec_ℚ)` with `ℤ`, and the basis element `1` goes to the class `[ℚ]` of the unique
simple object (EGNO §4.10: `Vec` categorifies `ℤ`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.10.1.
Catalogue: qt-def-categorification-of-a-based-ring. -/
noncomputable def vecCategorification : intBasedRing.Categorification ℚ VecQ where
  ringEquiv := grothendieckRingEquiv
  basisEquiv := Equiv.ofUnique Unit (SimpleClass VecQ)
  ringEquiv_basis i := by
    rw [cls_simpleClass]
    change grothendieckRingEquiv (intZPlusRing.basis i) = 1
    rw [intZPlusRing_basis, map_one]
  basisEquiv_dual i := by
    set X := (Equiv.ofUnique Unit (SimpleClass VecQ) i).1.out
    have : Simple X := (Equiv.ofUnique Unit (SimpleClass VecQ) i).2
    have hX : Module.finrank ℚ X = 1 :=
      (finrank_eq_of_iso (nonempty_iso_unit_of_simple X).some).trans (Module.finrank_self ℚ)
    exact ⟨(LinearEquiv.ofFinrankEq X (Module.Dual ℚ X)
      Subspace.dual_finrank_eq.symm).toFGModuleCatIso⟩

end Categorification

end QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Grothendieck
