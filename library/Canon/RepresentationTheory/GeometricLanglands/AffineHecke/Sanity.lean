import Canon.RepresentationTheory.GeometricLanglands.AffineHecke
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Canon.Models.Given_389036b4

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w v₁ u₁ v u

namespace CategoryTheory.AbelianPullbackFormalism

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S]
  (F : AbelianPullbackFormalism.{v₁, u₁} S) {I X : S}

/-- `H(G((t)), I)` is stable under every shift `[n]` (as `Hᵃ(K[n]) ≅ H^{n+a}(K)`).
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
theorem categoricalAffineHecke_shift [HasDerivedCategory.{w} (F.Mod X)] (act : I ⊗ X ⟶ X)
    {K : DerivedCategory (F.Mod X)} (hK : F.categoricalAffineHecke act K) (n : ℤ) :
    F.categoricalAffineHecke act ((shiftFunctor _ n).obj K) := fun a => by
  obtain ⟨e⟩ := hK (n + a)
  let iso : (DerivedCategory.homologyFunctor _ a).obj ((shiftFunctor _ n).obj K) ≅
      (DerivedCategory.homologyFunctor _ (n + a)).obj K :=
    ((DerivedCategory.homologyFunctor (F.Mod X) 0).shiftIso n a (n + a) rfl).app K
  exact ⟨(F.pull act).mapIso iso ≪≫ e ≪≫ (F.pull (snd I X)).mapIso iso.symm⟩

/-- For the trivial action `act = pr₂` every complex lies in `H(G((t)), I)`.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
theorem categoricalAffineHecke_snd [HasDerivedCategory.{w} (F.Mod X)]
    (K : DerivedCategory (F.Mod X)) : F.categoricalAffineHecke (snd I X) K :=
  fun _ => ⟨Iso.refl _⟩

/-- A zero complex lies in `H(G((t)), I)`: its cohomology objects are zero, and so are their
(additive) inverse images.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
theorem categoricalAffineHecke_of_isZero [HasDerivedCategory.{w} (F.Mod X)] (act : I ⊗ X ⟶ X)
    {K : DerivedCategory (F.Mod X)} (hK : IsZero K) : F.categoricalAffineHecke act K :=
  fun n => by
    have h := (DerivedCategory.homologyFunctor (F.Mod X) n).map_isZero hK
    exact ⟨((F.pull act).map_isZero h).iso ((F.pull (snd I X)).map_isZero h)⟩

/-- A zero complex is Iwahori–Whittaker: the tensor product on `Mod(I × X)` is additive in each
variable, so `L ⊠ 0 = 0`.
Catalogue: rt-con-categorification-antispherical-module-iwahori-whittaker-shea. -/
theorem iwahoriWhittaker_of_isZero [HasDerivedCategory.{w} (F.Mod X)] {Ga : S}
    (act : I ⊗ X ⟶ X) (χ : I ⟶ Ga) (L : F.Mod Ga) {K : DerivedCategory (F.Mod X)}
    (hK : IsZero K) :
    F.iwahoriWhittaker act χ L K :=
  fun n => by
    have h := (DerivedCategory.homologyFunctor (F.Mod X) n).map_isZero hK
    refine ⟨((F.pull act).map_isZero h).iso ?_⟩
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id,
      ((F.pull (snd I X)).map_isZero h).eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]

/-- With the trivial character sheaf `L = 𝟙`, Iwahori–Whittaker complexes are exactly the
`I⁺`-equivariant complexes.
Catalogue: rt-con-categorification-antispherical-module-iwahori-whittaker-shea. -/
theorem iwahoriWhittaker_unit_iff [HasDerivedCategory.{w} (F.Mod X)] {Ga : S}
    (act : I ⊗ X ⟶ X) (χ : I ⟶ Ga) (K : DerivedCategory (F.Mod X)) :
    F.iwahoriWhittaker act χ (𝟙_ _) K ↔ F.categoricalAffineHecke act K := by
  refine forall_congr' fun n => ?_
  let N := (F.pull (snd I X)).obj ((DerivedCategory.homologyFunctor _ n).obj K)
  let e : (F.pull (fst I X)).obj ((F.pull χ).obj (𝟙_ _)) ⊗ N ≅ N :=
    whiskerRightIso ((F.pull (fst I X)).mapIso (Functor.Monoidal.εIso (F.pull χ)).symm ≪≫
      (Functor.Monoidal.εIso (F.pull (fst I X))).symm) N ≪≫ λ_ N
  exact ⟨fun ⟨e'⟩ => ⟨e' ≪≫ e⟩, fun ⟨e'⟩ => ⟨e' ≪≫ e.symm⟩⟩

end CategoryTheory.AbelianPullbackFormalism

namespace CategoryTheory

/-- The toy formalism on `Type`: `Mod(X) = ModuleCat ℚ` for every `X`, every `f^* = 𝟭`. -/
abbrev toyFormalism : AbelianPullbackFormalism.{0, 1} (Type) where
  Mod _ := ModuleCat.{0} ℚ
  pull _ := 𝟭 _
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm

instance : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

/-- In the toy formalism, for the rank-two twist `L = ℚ²`, the complex `ℚ[0]` is not
Iwahori–Whittaker: `ℚ ≇ ℚ² ⊗ ℚ`.
Catalogue: rt-con-categorification-antispherical-module-iwahori-whittaker-shea. -/
theorem not_iwahoriWhittaker_toy :
    ¬ toyFormalism.iwahoriWhittaker (I := Unit) (X := Unit) (Ga := Unit) (snd Unit Unit) (𝟙 Unit)
      (ModuleCat.of ℚ (Fin 2 → ℚ))
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) := by
  intro h
  obtain ⟨e⟩ := h 0
  let e0 : (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) ≅
        ModuleCat.of ℚ ℚ :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
  let e' : ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ ℚ :=
    e0.symm ≪≫ e ≪≫ whiskerLeftIso _ e0
  have key : Module.finrank ℚ ℚ = Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ) ℚ) :=
    e'.toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_self] at key
  norm_num at key

/-- The inverse image along `f : X → Y` of sheaves on discrete sets: precomposition with the
induced functor `Discrete X ⥤ Discrete Y`. -/
abbrev discretePull {X Y : Type} (f : X ⟶ Y) :
    (Discrete Y ⥤ ModuleCat.{0} ℚ) ⥤ (Discrete X ⥤ ModuleCat.{0} ℚ) :=
  (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun x => Discrete.mk (f x))

instance {X Y : Type} (f : X ⟶ Y) : (discretePull f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := NatIso.ofComponents fun _ => Iso.refl _
      μIso := fun _ _ => NatIso.ofComponents fun _ => Iso.refl _
      associativity := by intros; ext : 2; simp [NatIso.ofComponents]
      left_unitality := by intros; ext : 2; simp [NatIso.ofComponents]
      right_unitality := by intros; ext : 2; simp [NatIso.ofComponents] }

/-- The pointwise tensor product of sheaves on a discrete set is additive in each variable. -/
instance (X : Type) : MonoidalPreadditive (Discrete X ⥤ ModuleCat.{0} ℚ) where
  whiskerLeft_zero := by
    intros; ext : 2
    simp only [Monoidal.whiskerLeft_app, zero_app, MonoidalPreadditive.whiskerLeft_zero]; rfl
  zero_whiskerRight := by
    intros; ext : 2
    simp only [Monoidal.whiskerRight_app, zero_app, MonoidalPreadditive.zero_whiskerRight]; rfl
  whiskerLeft_add := by
    intros; ext : 2
    simp only [Monoidal.whiskerLeft_app, NatTrans.app_add, MonoidalPreadditive.whiskerLeft_add]
    rfl
  add_whiskerRight := by
    intros; ext : 2
    simp only [Monoidal.whiskerRight_app, NatTrans.app_add, MonoidalPreadditive.add_whiskerRight]
    rfl

/-- Sheaves on discrete sets: `Mod(X) = Discrete X ⥤ ModuleCat ℚ` (pointwise tensor product),
`f^*` precomposition with `Discrete X ⥤ Discrete Y`. -/
abbrev discreteFormalism : AbelianPullbackFormalism.{0, 1} (Type) where
  Mod X := Discrete X ⥤ ModuleCat.{0} ℚ
  pull f := discretePull f
  pullId _ := NatIso.ofComponents fun _ => Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := NatIso.ofComponents fun _ => Discrete.natIso fun _ => Iso.refl _

instance (X : Type) : HasDerivedCategory.{1} (Discrete X ⥤ ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

/-- The skyscraper `ℚ` at `0` on the discrete set `ZMod 2`. -/
def skyscraperZero : Discrete (ZMod 2) ⥤ ModuleCat.{0} ℚ :=
  Discrete.functor fun x => if x = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit.{1}

/-- For sheaves on discrete sets and `ZMod 2` acting on itself by addition, the skyscraper at `0`
placed in degree `0` is not in `H(G((t)), I)`: at `(1, 0)`, `act^*` gives `0` and `pr₂^*` gives `ℚ`.
Catalogue: rt-con-categorical-affine-hecke-algebra-h-i. -/
theorem not_categoricalAffineHecke_skyscraperZero :
    ¬ discreteFormalism.categoricalAffineHecke (I := ZMod 2) (X := ZMod 2)
      (TypeCat.ofHom fun p : ZMod 2 × ZMod 2 => p.1 + p.2)
      ((DerivedCategory.singleFunctor _ 0).obj skyscraperZero) := by
  intro h
  obtain ⟨e⟩ := h 0
  let e0 := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (Discrete (ZMod 2) ⥤ ModuleCat.{0} ℚ) 0).app skyscraperZero
  let e' := (discreteFormalism.pull _).mapIso e0.symm ≪≫ e ≪≫
    (discreteFormalism.pull (snd (ZMod 2) (ZMod 2))).mapIso e0
  let e1 := e'.app (Discrete.mk ((1 : ZMod 2), (0 : ZMod 2)))
  have key : Module.finrank ℚ PUnit.{1} = Module.finrank ℚ ℚ :=
    e1.toLinearEquiv.finrank_eq
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_self] at key
  exact zero_ne_one key

section FreeMonodromic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w₀ : W)
  {FM D : Type*} [Category FM] [Category D] [HasZeroMorphisms FM] [HasShift FM ℤ]

/-- The lift `T̃_1` of a free-monodromic datum is never zero (it receives `ξ ≠ 0`).
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
theorem FreeMonodromicLift.not_isZero_liftOne {forget : FM ⥤ D} {T₀ T₁ : D}
    (L : FreeMonodromicLift cs w₀ forget T₀ T₁) : ¬ IsZero L.liftOne :=
  fun h => L.ξ_ne_zero (h.eq_of_tgt _ _)

end FreeMonodromic

/-- The graded line: `ℚ` in degree `0`, zero elsewhere. -/
def gradedLine : GradedObjectWithShift (1 : ℤ) (ModuleCat.{0} ℚ) :=
  fun t => if t = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit.{1}

/-- In type `A₁` (`ℓ(w₀) = 1`), `P̃ = T̃⟨-1⟩` of the line in degree `0` is the line in degree `1`.
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
theorem bigFreeMonodromicTilting_gradedLine :
    bigFreeMonodromicTilting (CoxeterMatrix.A 1).toCoxeterSystem
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) gradedLine 1 = ModuleCat.of ℚ ℚ := by
  rw [bigFreeMonodromicTilting, GradedObject.shiftFunctor_obj_apply, CoxeterSystem.length_simple]
  simp [gradedLine]

namespace FreeMonodromicToy

open Polynomial

/-- The free-monodromic side in type `A₁`: `ℤ`-graded `ℚ[X]`-modules (`ℚ[X] = R`, `X` the
monodromy), with `⟨1⟩` the degree shift; `freeGraded n` is free of rank `n t` in degree `t`. -/
def freeGraded (n : ℤ → ℕ) : GradedObjectWithShift (1 : ℤ) (ModuleCat.{0} ℚ[X]) :=
  fun t => ModuleCat.of ℚ[X] (Fin (n t) → ℚ[X])

/-- The mixed side: `ℤ`-graded `ℚ`-vector spaces, `ℚ^{n t}` in degree `t`. -/
def vecGraded (n : ℤ → ℕ) : GradedObject ℤ (ModuleCat.{0} ℚ) :=
  fun t => ModuleCat.of ℚ (Fin (n t) → ℚ)

/-- `For`: killing the monodromy, `M ↦ ℚ ⊗_{ℚ[X]} M` along `X ↦ 0`, degreewise. -/
def killMonodromy : GradedObjectWithShift (1 : ℤ) (ModuleCat.{0} ℚ[X]) ⥤
    GradedObject ℤ (ModuleCat.{0} ℚ) :=
  Functor.pi fun _ => ModuleCat.extendScalars (Polynomial.evalRingHom 0)

/-- `For(freeGraded n) ≅ vecGraded n`: `ℚ ⊗_{ℚ[X]} ℚ[X]^n ≅ ℚ^n` in each degree. -/
def killMonodromyFree (n : ℤ → ℕ) : killMonodromy.obj (freeGraded n) ≅ vecGraded n :=
  GradedObject.isoMk _ _ fun t =>
    letI := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
    (TensorProduct.piScalarRight ℚ[X] ℚ ℚ (Fin (n t))).toModuleIso

/-- The head map `ℚ[X]^a → ℚ[X]^b`, `f ↦ (f₀, …, f₀)` (zero when `a = 0`). -/
def headMap (a b : ℕ) : (Fin a → ℚ[X]) →ₗ[ℚ[X]] (Fin b → ℚ[X]) :=
  LinearMap.pi fun _ => if h : 0 < a then LinearMap.proj ⟨0, h⟩ else 0

theorem headMap_ne_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : headMap a b ≠ 0 := by
  intro h
  have := congrArg (fun g => g (fun _ => 1) ⟨0, hb⟩) h
  simp [headMap, ha] at this

/-- Ranks of `T̃_s` (`s = w₀` in `A₁`): one in degrees `0` and `-1` (its two standard pieces). -/
def rankS (t : ℤ) : ℕ := if t = 0 ∨ t = -1 then 1 else 0

/-- Ranks of `T̃_1`: one in degree `0`. -/
def rankOne (t : ℤ) : ℕ := if t = 0 then 1 else 0

end FreeMonodromicToy

open FreeMonodromicToy in
/-- Inhabitant of `FreeMonodromicLift` in type `A₁` (`w₀ = s`, `ℓ(w₀) = 1`): `T̃_s` free of rank one
over `R = ℚ[X]` in degrees `0, -1`, `T̃_1 = R` in degree `0`, `For = ℚ ⊗_R -`, and
`ξ : P̃ = T̃_s⟨-1⟩ ⟶ T̃_1` the nonzero head projection in degree `0`.
Catalogue: rt-con-free-monodromic-lift-p-p-fixed-morphism. -/
theorem nonempty_freeMonodromicLift_A₁ :
    Nonempty (FreeMonodromicLift (CoxeterMatrix.A 1).toCoxeterSystem
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) killMonodromy (vecGraded rankS)
      (vecGraded rankOne)) := ⟨{
  liftW₀ := freeGraded rankS
  liftOne := freeGraded rankOne
  forgetW₀ := killMonodromyFree rankS
  forgetOne := killMonodromyFree rankOne
  ξ := fun _ => ModuleCat.ofHom (headMap _ _)
  ξ_ne_zero := fun h => by
    have hl : (CoxeterMatrix.A 1).toCoxeterSystem.length
        ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) = 1 := CoxeterSystem.length_simple _ _
    have h0 := congrArg (fun g => (g 0).hom) h
    simp only at h0
    exact headMap_ne_zero (by rw [hl]; decide) (by decide) h0 }⟩

end CategoryTheory

namespace LinearMap.GeneralLinearGroup

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- For `u = 0` the class of `1` lies in `C_0`.
Catalogue: rt-con-central-character-locus-c-u-nilpotent-element. -/
theorem one_mem_centralCharacterLocus_zero (LG : Subgroup (GeneralLinearGroup k V)) (q : k) :
    ConjClasses.mk 1 ∈ centralCharacterLocus LG q 0 :=
  ⟨1, rfl, Module.End.isSemisimple_id, by simp⟩

/-- For `q ≠ 1` and `u ≠ 0` the class of `1` is not in `C_u`.
Catalogue: rt-con-central-character-locus-c-u-nilpotent-element. -/
theorem one_not_mem_centralCharacterLocus (LG : Subgroup (GeneralLinearGroup k V)) {q : k}
    (hq : q ≠ 1) {u : Module.End k V} (hu : u ≠ 0) :
    ConjClasses.mk 1 ∉ centralCharacterLocus LG q u := by
  rintro ⟨γ, hγ, -, h⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at hγ
  subst hγ
  have h' : u = q • u := by simpa using h
  have h0 : (1 - q) • u = 0 := by rw [sub_smul, one_smul, ← h', sub_self]
  exact hu ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hq.symm))

/-- The subgroup `{1} × G_m` of `GL(V) × G_m` is Zariski closed. -/
theorem isZariskiClosed_fst_eq_one :
    IsZariskiClosed (((⊥ : Subgroup (GeneralLinearGroup k V)).prod (⊤ : Subgroup kˣ) :
      Subgroup (GeneralLinearGroup k V × kˣ)) : Set (GeneralLinearGroup k V × kˣ)) := by
  refine ⟨Set.range (fun (φ : Module.Dual k (Module.End k V)) x => φ x.1 - φ 1), ?_, ?_⟩
  · rintro f ⟨φ, rfl⟩
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨φ, rfl⟩)))
      (Subalgebra.algebraMap_mem _ (φ 1))
  · ext x
    simp only [Subgroup.coe_prod, Subgroup.coe_bot, Subgroup.coe_top, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun h φ => by simp [h], fun h => Units.ext ?_⟩
    rw [← sub_eq_zero]
    exact (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => by simpa using h φ

/-- `{(1, 1)}` is Zariski closed. -/
theorem isZariskiClosed_bot : IsZariskiClosed ((⊥ : Subgroup (GeneralLinearGroup k V × kˣ)) :
    Set (GeneralLinearGroup k V × kˣ)) := by
  refine ⟨Set.range (fun (φ : Module.Dual k (Module.End k V)) x => φ x.1 - φ 1) ∪
    {fun x => (x.2 : k) - 1}, ?_, ?_⟩
  · rintro f (⟨φ, rfl⟩ | rfl)
    · exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨φ, rfl⟩)))
        (Subalgebra.algebraMap_mem _ (φ 1))
    · exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
        (Subalgebra.one_mem _)
  · ext x
    simp only [Subgroup.coe_bot, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl f (⟨φ, rfl⟩ | rfl) <;> simp
    · intro h
      have h1 : (x.1 : Module.End k V) = 1 := by
        rw [← sub_eq_zero]
        exact (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => by
          simpa using h _ (Or.inl ⟨φ, rfl⟩)
      have h2 : (x.2 : k) = 1 := sub_eq_zero.mp (h _ (Or.inr rfl))
      exact Prod.ext (Units.ext h1) (Units.ext h2)

/-- `A(1, 1)` is the trivial group.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
theorem generatedAlgebraicSubgroup_one_one :
    generatedAlgebraicSubgroup (1 : GeneralLinearGroup k V) (1 : kˣ) = ⊥ :=
  le_bot_iff.mp (sInf_le ⟨isZariskiClosed_bot, Subgroup.one_mem _⟩)

/-- Every element of `A(1, q)` has first component `1`: `A(1, q) ⊆ {1} × G_m`.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
theorem generatedAlgebraicSubgroup_one_fst (q : kˣ) {x : GeneralLinearGroup k V × kˣ}
    (hx : x ∈ generatedAlgebraicSubgroup 1 q) : x.1 = 1 := by
  have hle : generatedAlgebraicSubgroup 1 q ≤
      (⊥ : Subgroup (GeneralLinearGroup k V)).prod (⊤ : Subgroup kˣ) :=
    sInf_le ⟨isZariskiClosed_fst_eq_one, Subgroup.mem_prod.mpr
      ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩⟩
  exact Subgroup.mem_bot.mp (Subgroup.mem_prod.mp (hle hx)).1

end LinearMap.GeneralLinearGroup

open Polynomial

/-- Specialising `ℚ[X]` at `X = 2`: `1 ⊗ X = 2 ⊗ 1` in `ℚ ⊗_{ℚ[X]} ℚ[X]`.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
theorem Module.Specialization.one_tmul_X :
    letI : Algebra ℚ[X] ℚ := (Polynomial.evalRingHom 2).toAlgebra
    ((1 : ℚ) ⊗ₜ (X : ℚ[X]) : Module.Specialization ℚ[X] ℚ ℚ[X]) = (2 : ℚ) ⊗ₜ (1 : ℚ[X]) := by
  let _ : Algebra ℚ[X] ℚ := (Polynomial.evalRingHom 2).toAlgebra
  have h2 : (X : ℚ[X]) • (1 : ℚ) = 2 := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    simp
  apply (TensorProduct.rid ℚ[X] ℚ).injective
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, h2]

/-- The specialisation of `ℚ[X]` at `X = 2` is nonzero: `1 ⊗ 1 ≠ 0`.
Catalogue: rt-con-group-specialized-equivariant-k-theory-springer-fiber. -/
theorem Module.Specialization.one_tmul_one_ne_zero :
    letI : Algebra ℚ[X] ℚ := (Polynomial.evalRingHom 2).toAlgebra
    ((1 : ℚ) ⊗ₜ (1 : ℚ[X]) : Module.Specialization ℚ[X] ℚ ℚ[X]) ≠ 0 := by
  let _ : Algebra ℚ[X] ℚ := (Polynomial.evalRingHom 2).toAlgebra
  intro h
  have := congrArg (TensorProduct.rid ℚ[X] ℚ) h
  rw [TensorProduct.rid_tmul, map_zero, one_smul] at this
  exact one_ne_zero this

/-- Evaluation at `X = 2` on the centre of `ℚ[X]` (a central character). -/
def evalTwoCenter : Subalgebra.center ℚ ℚ[X] →ₐ[ℚ] ℚ :=
  (Polynomial.aeval (2 : ℚ)).comp (Subalgebra.center ℚ ℚ[X]).val

/-- In `ℚ[X]` specialised at the central character `X ↦ 2`, the class of `X` is `2`.
Catalogue: rt-con-affine-hecke-algebra-specialized-central-character. -/
theorem Algebra.CentralSpecialization.mk_X :
    (RingQuot.mkAlgHom ℚ _ (X : ℚ[X]) : Algebra.CentralSpecialization evalTwoCenter) =
      algebraMap ℚ _ 2 := by
  have hX : (X : ℚ[X]) ∈ Subalgebra.center ℚ ℚ[X] :=
    Subalgebra.mem_center_iff.mpr fun b => mul_comm b X
  have w : (fun x y : ℚ[X] => ∃ z : Subalgebra.center ℚ ℚ[X],
      x = z ∧ y = algebraMap ℚ ℚ[X] (evalTwoCenter z)) X (algebraMap ℚ ℚ[X] 2) :=
    ⟨⟨X, hX⟩, rfl, by simp [evalTwoCenter]⟩
  exact (RingQuot.mkAlgHom_rel ℚ w).trans (AlgHom.commutes _ _)

/-- The specialisation of `ℚ[X]` at the central character `X ↦ 2` is nonzero.
Catalogue: rt-con-affine-hecke-algebra-specialized-central-character. -/
theorem Algebra.CentralSpecialization.one_ne_zero :
    (1 : Algebra.CentralSpecialization evalTwoCenter) ≠ 0 := by
  intro h
  have hresp : ∀ ⦃x y : ℚ[X]⦄, (∃ z : Subalgebra.center ℚ ℚ[X],
      x = z ∧ y = algebraMap ℚ ℚ[X] (evalTwoCenter z)) →
        Polynomial.aeval (2 : ℚ) x = Polynomial.aeval (2 : ℚ) y := by
    rintro x y ⟨z, rfl, rfl⟩
    simp [evalTwoCenter]
  have := congrArg (RingQuot.liftAlgHom ℚ ⟨Polynomial.aeval (2 : ℚ), hresp⟩) h
  rw [map_one, map_zero] at this
  exact _root_.one_ne_zero this

namespace Given_389036b4

namespace GivenExample

def target : Prop :=
    ∃ (S : Type)
      (inst1 : CategoryTheory.Category.{0, 0} S),
      Nontrivial.{0} S ∧
      ∃ (s : CategoryTheory.AbelianPullbackFormalism.{0, 0, 0, 0} S),
      ∃ (X : S) (Y : S) (f : X ⟶ Y) (M : s.Mod Y),
        (¬ @CategoryTheory.Limits.IsZero (s.Mod X) (s.category X) (@CategoryTheory.Functor.obj (s.Mod Y) (s.category Y) (s.Mod X) (s.category X) (s.pull f) M)) ∧
        ¬ @CategoryTheory.Functor.IsEquivalence (s.Mod Y) (s.category Y) (s.Mod X) (s.category X) (s.pull f)

end GivenExample

open CategoryTheory Limits

namespace GivenExample

section SplitFac

variable {C : Type u} [Category.{v} C]

variable [Preadditive C]

end SplitFac

namespace Mat

variable {k : Type}

section Cat

variable [CommRing k]

end Cat

section Products

variable [CommRing k]

section Generic

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

end Generic

end Products

section RankFactorization

end RankFactorization

section Abelian

variable [Field k]

end Abelian

section Perm

open scoped Kronecker

variable [CommRing k] {α β γ δ : Type}

end Perm

section KronLemmas

open scoped Kronecker

variable [CommRing k] {α α' β β' γ γ' δ : Type}

end KronLemmas

section Monoidal

open scoped Kronecker
open MonoidalCategory

variable [CommRing k]

end Monoidal

section MapFunctor

open scoped Kronecker
open MonoidalCategory

variable {K : Type} [CommRing k] [CommRing K] {α β γ δ : Type}

end MapFunctor

section Final

variable {K : Type} [CommRing k] [CommRing K]

end Final

end Mat

/-- The formalism: matrices over the field of the point, with base change. -/
noncomputable def formalism : AbelianPullbackFormalism Pt where
  Mod X := Mat X.K
  category _ := inferInstance
  abelian _ := inferInstance
  monoidal _ := inferInstance
  monoidalPreadditive _ := inferInstance
  pull f := Mat.mapF f
  pullMonoidal _ := inferInstance
  pullAdditive _ := inferInstance
  pullId _ := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => Mat.mapF_id_nat f)
  pullComp f g := NatIso.ofComponents (fun _ => Iso.refl _) (fun h => Mat.mapF_comp_nat g f h)

theorem solution : target := by
  refine ⟨Pt, inferInstance, ⟨⟨Pt.small, Pt.big, by simp⟩⟩, formalism, Pt.big, Pt.small, toBig,
    (⟨.fin 1⟩ : Mat ℚ), ?_, ?_⟩
  · exact Mat.not_isZero_fin_one
  · exact fun h => Mat.not_full_mapF toBig _ toBig_ne h.full

end GivenExample

end Given_389036b4

