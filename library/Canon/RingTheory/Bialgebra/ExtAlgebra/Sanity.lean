import Canon.Algebra.Homology.ExtAlgebra.Sanity
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the cohomology algebra of a bialgebra and its action on self-extensions

* `H` acts on the trivial module by the counit and diagonally on tensor products; the product is
  that of the cohomology of an augmented algebra, in the order of composition of maps.
* The action on `Ext^•(k, k)` itself is the identity in every degree; on every module it sends
  extensions to extensions and has graded-central image; it is injective in each degree when `k`
  is a direct summand and kills positive degrees on projective modules.
* A skew primitive element shows that the classes act through the left factor of the diagonal
  action: over `ℚ[g, x]` a class acts as a nonzero class on a line where `g` and `x` are zero.
* For `H = k` the cohomology algebra is `k`; for the group of order two in characteristic two it
  is the polynomial algebra on a class of degree one, which acts on `k ⊕ H` as a nonzero class
  and on `H` as zero.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open Coalgebra (counit comul)
open scoped TensorProduct ModuleCat

namespace Bialgebra.ExtAlgebraSanity

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- `H` acts on the trivial module by the counit. -/
theorem trivialModule_smul (a : H) (c : trivialModule k H) :
    trivialModuleEquiv k H (a • c) = counit (R := k) a • trivialModuleEquiv k H c :=
  trivialModuleEquiv_smul a c

/-- The tensor product is diagonal: a sum `∑ a₁ ⊗ a₂` for `Δ a` acts on `n ⊗ m` by
`∑ a₁ n ⊗ a₂ m`. -/
theorem tensorObj_smul_tmul (N M : ModuleCat.{u} H) (a : H) {ι : Type u} (s : Finset ι)
    (a₁ a₂ : ι → H) (ha : comul (R := k) a = ∑ i ∈ s, a₁ i ⊗ₜ[k] a₂ i) (n : N) (m : M) :
    (a • (show TensorCarrier k N M from n ⊗ₜ[k] m) : TensorCarrier k N M) =
      (show TensorCarrier k N M from ∑ i ∈ s, (a₁ i • n) ⊗ₜ[k] (a₂ i • m)) := by
  show Hopf.tensorRep (moduleRep N) (moduleRep M) a (n ⊗ₜ[k] m) = _
  rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_apply, ha, map_sum,
    map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [Module.endTensorEndAlgHom_apply, moduleRep]

/-- The product agrees with the Yoneda product on the cohomology of the augmented algebra `H`:
`α` followed by `β` is `β * α`. -/
theorem of_augmentedExtMul {a b : ℕ} (α : (counitAlgHom k H).AugmentedExt a)
    (β : (counitAlgHom k H).AugmentedExt b) :
    (ExtAlgebra.of (a + b) ((counitAlgHom k H).augmentedExtMul α β) : CohomologyAlgebra k H) =
      ExtAlgebra.of b β * ExtAlgebra.of a α :=
  (ExtAlgebraSanity.of_mul_of_eq β α rfl).symm

/-- A scalar in degree zero acts by that scalar. -/
theorem extAction_algebraMap (M : ModuleCat.{u} H) (r : k) :
    extAction M (algebraMap k (CohomologyAlgebra k H) r) =
      ExtAlgebra.of 0 (Ext.mk₀ (r • 𝟙 M)) := by
  rw [AlgHom.commutes, ExtAlgebraSanity.algebraMap_eq]

/-- The action keeps the degree. -/
theorem extAction_mem_degree (M : ModuleCat.{u} H) (n : ℕ)
    (a : Ext (trivialModule k H) (trivialModule k H) n) :
    ∃ b : Ext M M n, extAction M (ExtAlgebra.of n a) = ExtAlgebra.of n b :=
  ExtAlgebraSanity.mapTo_mem_degree k (tensorRightFunctor k M) (trivialTensorIso k M) n a

/-- The value of the action on a class is its component. -/
theorem extAction_of (M : ModuleCat.{u} H) (n : ℕ)
    (a : Ext (trivialModule k H) (trivialModule k H) n) :
    extAction M (ExtAlgebra.of n a) = ExtAlgebra.of n
      (ExtAlgebra.mapToComponent k (tensorRightFunctor k M) (trivialTensorIso k M) n a) := by
  rw [extAction, ExtAlgebra.mapTo_of, ExtAlgebra.mapToComponent_apply]

/-- The action on `Ext^•(k, k)` itself is the identity, in every degree. -/
theorem extAction_trivialModule :
    extAction (trivialModule k H) = AlgHom.id k (CohomologyAlgebra k H) :=
  ExtAlgebra.algHom_ext k fun n a => by
    rw [extAction_of, mapToComponent_trivialModule, AlgHom.id_apply]

/-- The action on `Ext^•(k, k)` itself fixes the class of every extension of `k` by `k`. -/
theorem extAction_trivialModule_of_extClass {E : ModuleCat.{u} H} (i : trivialModule k H ⟶ E)
    (p : E ⟶ trivialModule k H) (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    extAction (trivialModule k H) (ExtAlgebra.of 1 hS.extClass) = ExtAlgebra.of 1 hS.extClass := by
  rw [extAction_trivialModule, AlgHom.id_apply]

/-- **The image is in the graded centre.**  On every module `M` the image of a class of degree `i`
commutes with every class of degree `j` up to the sign `(-1) ^ (i * j)`. -/
theorem extAction_graded_central (M : ModuleCat.{u} H) {i j : ℕ}
    (a : Ext (trivialModule k H) (trivialModule k H) i) (v : Ext M M j) :
    extAction M (ExtAlgebra.of i a) * ExtAlgebra.of j v =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * extAction M (ExtAlgebra.of i a)) :=
  extAction_mul_of M a v

/-- On a module with `k` as a direct summand the action is injective in each degree. -/
theorem extAction_eq_zero_iff_of_retract {M : ModuleCat.{u} H} (g : trivialModule k H ⟶ M)
    (r : M ⟶ trivialModule k H) (hgr : g ≫ r = 𝟙 _) (n : ℕ)
    (a : Ext (trivialModule k H) (trivialModule k H) n) :
    extAction M (ExtAlgebra.of n a) = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero]⟩
  rw [extAction_of] at h
  have h0 := ExtAlgebraSanity.of_injective n (h.trans (map_zero _).symm)
  have h1 := mapToComponent_comp_comm a (Ext.mk₀ g)
  rw [h0, mapToComponent_trivialModule, Ext.comp_zero, smul_zero] at h1
  have h2 := congrArg (fun y => Ext.comp y (Ext.mk₀ r) (add_zero n)) h1
  simp only [Ext.zero_comp] at h2
  rwa [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hgr, Ext.comp_mk₀_id] at h2

/-- On a projective module the action kills every class of positive degree. -/
theorem extAction_eq_zero_of_projective (M : ModuleCat.{u} H) [Projective M] (n : ℕ)
    (a : Ext (trivialModule k H) (trivialModule k H) (n + 1)) :
    extAction M (ExtAlgebra.of (n + 1) a) = 0 := by
  rw [extAction_of]
  exact (congrArg (ExtAlgebra.of (n + 1))
    (Ext.eq_zero_of_projective _)).trans (map_zero _)

/-- The trivial module has only the scalar endomorphisms. -/
theorem bijective_smul_id_trivialModule :
    Function.Bijective fun r : k => r • 𝟙 (trivialModule k H) := by
  refine ⟨fun r s h => ?_, fun f =>
    ⟨trivialModuleEquiv k H (f.hom ((trivialModuleEquiv k H).symm 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
      ((trivialModuleEquiv k H).symm 1)
    simpa using congrArg (trivialModuleEquiv k H) h1
  · refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    apply (trivialModuleEquiv k H).injective
    have hc : c = (trivialModuleEquiv k H c) • (trivialModuleEquiv k H).symm 1 := by
      apply (trivialModuleEquiv k H).injective
      simp
    rw [hc]
    simp [mul_comm]

/-- On every module `M` the action sends the class of an extension `k → E → k` to the class of
the extension `M → E ⊗ M → M` got by tensoring it with `M` on the right, the diagonal action on
`E ⊗ M`. -/
theorem extAction_of_extClass (M : ModuleCat.{u} H) {E : ModuleCat.{u} H}
    (i : trivialModule k H ⟶ E) (p : E ⟶ trivialModule k H) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact)
    (w' : ((trivialTensorIso k M).inv ≫ tensorMap i M) ≫
      tensorMap p M ≫ (trivialTensorIso k M).hom = 0)
    (hS' : (ShortComplex.mk ((trivialTensorIso k M).inv ≫ tensorMap i M)
      (tensorMap p M ≫ (trivialTensorIso k M).hom) w').ShortExact) :
    extAction M (ExtAlgebra.of 1 hS.extClass) = ExtAlgebra.of 1 hS'.extClass := by
  let F := tensorRightFunctor k M
  let e := trivialTensorIso k M
  let ψ : (ShortComplex.mk i p w).map F ⟶
      ShortComplex.mk (e.inv ≫ tensorMap i M) (tensorMap p M ≫ e.hom) w' :=
    { τ₁ := e.hom
      τ₂ := 𝟙 _
      τ₃ := e.hom
      comm₁₂ := (e.hom_inv_id_assoc (tensorMap i M)).trans (Category.comp_id _).symm
      comm₂₃ := Category.id_comp _ }
  have hψ := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) hS' ψ
  rw [extAction, ExtAlgebraSanity.mapTo_of_extClass]
  refine congrArg (ExtAlgebra.of 1)
    ((congrArg (fun y => (Ext.mk₀ e.inv).comp y (zero_add 1)) hψ).trans ?_)
  show (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp hS'.extClass (zero_add 1)) (zero_add 1) =
    hS'.extClass
  rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- If `x` is skew primitive, `Δ x = x ⊗ 1 + g ⊗ x`, kills `M`, and does not kill an extension
`E` of `k` by `k`, then the class of `E` acts on `M` as a nonzero class: `x` still acts on
`E ⊗ M`, as `x ⊗ 1`, so the tensored extension has no section. -/
theorem extAction_ne_zero_of_skewPrimitive (M : ModuleCat.{u} H) {E : ModuleCat.{u} H}
    (i : trivialModule k H ⟶ E) (p : E ⟶ trivialModule k H) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) (g x : H)
    (hΔ : comul (R := k) x = x ⊗ₜ[k] 1 + g ⊗ₜ[k] x) (hε : counit (R := k) x = 0)
    (hxM : ∀ m : M, x • m = 0) (hM : ∃ m : M, m ≠ 0) (hxE : ∃ e : E, x • e ≠ 0) :
    extAction M (ExtAlgebra.of 1 hS.extClass) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := hM
  obtain ⟨e', he'⟩ := hxE
  let F := tensorRightFunctor k M
  let θ := trivialTensorIso k M
  have w' : (θ.inv ≫ tensorMap i M) ≫ tensorMap p M ≫ θ.hom = 0 := by
    have h0 : tensorMap (k := k) i M ≫ tensorMap p M = 0 :=
      ((ShortComplex.mk i p w).map F).zero
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (θ.inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ.hom) h0).trans zero_comp))).trans comp_zero
  let ψ : (ShortComplex.mk i p w).map F ≅
      ShortComplex.mk (θ.inv ≫ tensorMap i M) (tensorMap p M ≫ θ.hom) w' :=
    ShortComplex.isoMk θ (Iso.refl _) θ
      ((θ.hom_inv_id_assoc (tensorMap i M)).trans (Category.comp_id _).symm)
      (Category.id_comp _)
  have hS' := ShortComplex.shortExact_of_iso ψ (hS.map_of_exact F)
  rw [extAction_of_extClass M i p w hS w' hS'] at h
  have h1 : hS'.extClass = 0 := ExtAlgebraSanity.of_injective 1 (h.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (X := M) hS'
    (Ext.mk₀ (𝟙 M)) (zero_add 1) (by rw [h1]; simp)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  have hsec := (Ext.mk₀_bijective _ _).1 hy
  let t := trivialModuleEquiv k H
  obtain ⟨e₀, he₀⟩ := (ModuleCat.epi_iff_surjective p).1 hS.epi_g (t.symm 1)
  have hxe : ∀ e : E, x • e = t (p.hom e) • (x • e₀) := by
    intro e
    have hker : p.hom (e - t (p.hom e) • e₀) = 0 := by
      have hs : p.hom (t (p.hom e) • e₀) = t (p.hom e) • p.hom e₀ :=
        (p.hom.restrictScalars k).map_smul _ _
      apply t.injective
      rw [map_sub, hs, he₀, map_sub, map_smul, LinearEquiv.apply_symm_apply]
      simp
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS.exact _ hker
    have hc' : x • c = 0 := t.injective <| by
      rw [trivialModuleEquiv_smul, hε, zero_mul, map_zero]
    have h2 : x • (e - t (p.hom e) • e₀) = 0 :=
      (congrArg (x • ·) hc.symm).trans
        ((i.hom.map_smul x c).symm.trans ((congrArg i.hom hc').trans (map_zero _)))
    rwa [smul_sub, sub_eq_zero, smul_comm] at h2
  have hval : ∀ v : E ⊗[k] M, Hopf.tensorRep (moduleRep E) (moduleRep M) x v =
      (x • e₀) ⊗ₜ[k] trivialTensorEquiv (k := k) M (rTensorHom p M v) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul e m =>
      rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_apply, hΔ]
      simp [moduleRep, Module.endTensorEndAlgHom_apply, hxM, hxe e, TensorProduct.smul_tmul, t]
    | add a b ha hb => simp [ha, hb, TensorProduct.tmul_add]
  let v : E ⊗[k] M := s.hom m
  have hv : trivialTensorEquiv (k := k) M (rTensorHom p M v) = m :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsec) m
  have hzero : Hopf.tensorRep (moduleRep E) (moduleRep M) x v = 0 :=
    (s.hom.map_smul x m).symm.trans ((congrArg s.hom (hxM m)).trans (map_zero _))
  rw [hval, hv] at hzero
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k M m)
    (LinearMap.ker_eq_bot.2 (smul_left_injective k hm))
  have hf1 : f m = 1 := by simpa using LinearMap.congr_fun hf 1
  have h3 : x • e₀ = 0 := by
    simpa [hf1] using congrArg (fun u => _root_.TensorProduct.rid k E (f.lTensor E u)) hzero
  exact he' (by rw [hxe, h3, smul_zero])

/-- For `H = k` the cohomology algebra is `k`. -/
theorem cohomologyAlgebra_self (k : Type) [Field k] :
    Function.Bijective (algebraMap k (CohomologyAlgebra k k)) := by
  obtain ⟨hinj, hsurj⟩ := ExtAlgebraSanity.bijective_of_mk₀_of_field k (trivialModule k k)
  have hfun : ⇑(algebraMap k (CohomologyAlgebra k k)) = fun r : k =>
      ExtAlgebra.of 0 (Ext.mk₀ (r • 𝟙 (trivialModule k k))) :=
    funext (ExtAlgebraSanity.algebraMap_eq k)
  rw [hfun]
  refine ⟨fun r s h => bijective_smul_id_trivialModule.1 (hinj h), fun x => ?_⟩
  obtain ⟨f, rfl⟩ := hsurj x
  obtain ⟨r, rfl⟩ := bijective_smul_id_trivialModule.2 f
  exact ⟨r, rfl⟩

/-- The map `k → H` to an element on which `H` acts by the counit. -/
def invariantHom (ν : H) (hν : ∀ y : H, y * ν = counit (R := k) y • ν) :
    trivialModule k H ⟶ ModuleCat.of H H :=
  ModuleCat.ofHom (X := trivialModule k H) (Y := H)
    { toFun := fun c => trivialModuleEquiv k H c • ν
      map_add' := fun a b => by rw [map_add, add_smul]
      map_smul' := fun a c =>
        ((congrArg (· • ν) (trivialModule_smul a c)).trans
          (by rw [smul_eq_mul, mul_smul, smul_comm, ← hν, ← mul_smul_comm, smul_eq_mul,
            RingHom.id_apply])).trans rfl }

/-- The counit as a map `H → k` of modules. -/
def counitHom : ModuleCat.of H H ⟶ trivialModule k H :=
  ModuleCat.ofHom (X := H) (Y := trivialModule k H)
    { toFun := fun y => (trivialModuleEquiv k H).symm (counit y)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a y => (trivialModuleEquiv k H).injective
        ((((trivialModuleEquiv k H).apply_symm_apply _).trans
          (by simp)).trans (trivialModule_smul a _).symm) }

section SkewPrimitive

/-- The polynomials in `g = X true` and `x = X false`. -/
abbrev SkewCoordinate : Type := MvPolynomial Bool ℚ

/-- `Δ g = g ⊗ g` and `Δ x = x ⊗ 1 + g ⊗ x`. -/
def skewComul : SkewCoordinate →ₐ[ℚ] SkewCoordinate ⊗[ℚ] SkewCoordinate :=
  MvPolynomial.aeval fun b => bif b then MvPolynomial.X true ⊗ₜ MvPolynomial.X true
    else MvPolynomial.X false ⊗ₜ 1 + MvPolynomial.X true ⊗ₜ MvPolynomial.X false

/-- `ε g = 1` and `ε x = 0`. -/
def skewCounit : SkewCoordinate →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun b => bif b then 1 else 0

/-- `ℚ[g, x]` with these maps is a bialgebra, not cocommutative. -/
@[reducible] def skewBialgebra : Bialgebra ℚ SkewCoordinate :=
  Bialgebra.ofAlgHom skewComul skewCounit
    (by
      refine MvPolynomial.algHom_ext fun b => ?_
      cases b
      · simp [skewComul, Algebra.TensorProduct.one_def, TensorProduct.add_tmul,
          TensorProduct.tmul_add]
        abel
      · simp [skewComul])
    (by
      refine MvPolynomial.algHom_ext fun b => ?_
      cases b <;> simp [skewComul, skewCounit])
    (by
      refine MvPolynomial.algHom_ext fun b => ?_
      cases b <;> simp [skewComul, skewCounit])

attribute [local instance] skewBialgebra

/-- The character `g ↦ 0`, `x ↦ 0`. -/
def killingChar : SkewCoordinate →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun _ => (0 : ℚ)

/-- `ℚ[g, x]` acts on `ℚ[ε]`, `g` by `1` and `x` by `ε`. -/
def shearHom : SkewCoordinate →ₐ[ℚ] DualNumber ℚ :=
  MvPolynomial.aeval fun b => bif b then 1 else DualNumber.eps

/-- `ℚ[ε]` as a module over `ℚ[g, x]`. -/
def DualShear : Type := DualNumber ℚ

instance : AddCommGroup DualShear := inferInstanceAs (AddCommGroup (DualNumber ℚ))

instance : Module SkewCoordinate DualShear :=
  Module.compHom (DualNumber ℚ) shearHom.toRingHom

/-- `ℚ[ε]` as an object of the category of `ℚ[g, x]`-modules. -/
def dualShearModule : ModuleCat.{0} SkewCoordinate :=
  ModuleCat.of SkewCoordinate DualShear

/-- `ℚ[ε]` is an extension of the trivial module by itself, on which `x` is not zero. -/
theorem exists_dualShear_extension :
    ∃ (i : trivialModule ℚ SkewCoordinate ⟶ dualShearModule)
      (p : dualShearModule ⟶ trivialModule ℚ SkewCoordinate) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
        (p.hom (show dualShearModule from (1 : DualNumber ℚ)) =
          (trivialModuleEquiv ℚ SkewCoordinate).symm 1) ∧
        ∃ e : dualShearModule, (MvPolynomial.X false : SkewCoordinate) • e ≠ 0 := by
  let T := trivialModule ℚ SkewCoordinate
  let t := trivialModuleEquiv ℚ SkewCoordinate
  have hfst : ∀ y, TrivSqZeroExt.fst (shearHom y) = skewCounit y := by
    intro y
    have : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp shearHom = skewCounit := by
      refine MvPolynomial.algHom_ext fun b => ?_
      cases b <;> simp [shearHom, skewCounit]
    simpa using! AlgHom.congr_fun this y
  let i : T ⟶ dualShearModule := ModuleCat.ofHom (X := T) (Y := DualShear)
    { toFun := fun c => (show DualShear from TrivSqZeroExt.inr (t c))
      map_add' := fun a b => (congrArg (TrivSqZeroExt.inr (R := ℚ)) (map_add t a b)).trans
        (TrivSqZeroExt.inr_add ℚ (t a) (t b))
      map_smul' := fun y c => by
        show TrivSqZeroExt.inr (t (y • c)) = shearHom y * TrivSqZeroExt.inr (t c)
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, hfst]
          rw [show t (y • c) = skewCounit y * t c from trivialModuleEquiv_smul y c]
          simp }
  let p : dualShearModule ⟶ T := ModuleCat.ofHom (X := DualShear) (Y := T)
    { toFun := fun v => t.symm (TrivSqZeroExt.fst (show DualNumber ℚ from v))
      map_add' := fun a b => map_add t.symm (TrivSqZeroExt.fst (show DualNumber ℚ from a))
        (TrivSqZeroExt.fst (show DualNumber ℚ from b))
      map_smul' := fun y v => t.injective <| by
        show t (t.symm (TrivSqZeroExt.fst (shearHom y * (show DualNumber ℚ from v)))) =
          t (y • t.symm (TrivSqZeroExt.fst (show DualNumber ℚ from v)))
        rw [trivialModuleEquiv_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          TrivSqZeroExt.fst_mul, hfst]
        rfl }
  have w : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun c => map_zero t.symm)
  refine ⟨i, p, w, ShortComplex.ShortExact.mk' ?_ ?_ ?_, rfl,
    (show dualShearModule from (1 : DualNumber ℚ)), ?_⟩
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun (v : DualNumber ℚ) hv => ?_
    have h0 : TrivSqZeroExt.fst v = 0 := t.symm.injective (hv.trans (map_zero t.symm).symm)
    refine ⟨t.symm (TrivSqZeroExt.snd v), ?_⟩
    show (TrivSqZeroExt.inr (t (t.symm (TrivSqZeroExt.snd v))) : DualNumber ℚ) = v
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [h0]
    · simp
  · exact (ModuleCat.mono_iff_injective _).2 fun a b
      (hab : (TrivSqZeroExt.inr (t a) : DualNumber ℚ) = TrivSqZeroExt.inr (t b)) =>
      t.injective (TrivSqZeroExt.inr_injective hab)
  · refine (ModuleCat.epi_iff_surjective _).2 fun c =>
      ⟨(show DualShear from TrivSqZeroExt.inl (t c)), ?_⟩
    exact t.symm_apply_apply c
  · show shearHom (MvPolynomial.X false) * (1 : DualNumber ℚ) ≠ 0
    intro h
    simpa [shearHom] using congrArg TrivSqZeroExt.snd h

/-- Value. Over `ℚ[g, x]` with `Δ x = x ⊗ 1 + g ⊗ x` there is a class of degree one that acts as
a nonzero class on the line where `g` and `x` are zero; it would act as zero there if the factors
of `Δ x` were exchanged. -/
theorem exists_extAction_killingChar_ne_zero :
    ∃ a : Ext (trivialModule ℚ SkewCoordinate) (trivialModule ℚ SkewCoordinate) 1,
      extAction killingChar.augmentationModule (ExtAlgebra.of 1 a) ≠ 0 := by
  obtain ⟨i, p, w, hS, -, hE⟩ := exists_dualShear_extension
  refine ⟨hS.extClass, extAction_ne_zero_of_skewPrimitive _ i p w hS (MvPolynomial.X true)
    (MvPolynomial.X false) ?_ ?_ (fun m => ?_) ⟨(1 : ℚ), one_ne_zero (α := ℚ)⟩ hE⟩
  · show skewComul (MvPolynomial.X false) = _
    simp [skewComul]
  · show skewCounit (MvPolynomial.X false) = 0
    simp [skewCounit]
  · show killingChar (MvPolynomial.X false) * (show ℚ from m) = 0
    simp only [killingChar, MvPolynomial.aeval_X]
    exact zero_mul _

end SkewPrimitive

section GroupOfOrderTwo

/-- `k[ℤ/2]` over the field with two elements. -/
abbrev TwoGroupAlgebra : Type :=
  MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

/-- The coefficient at the unit of `r + s g`. -/
theorem coeff_one (r s : ZMod 2) :
    (r • (1 : TwoGroupAlgebra) + s • MonoidAlgebra.single (Multiplicative.ofAdd 1) 1).coeff 1 = r :=
  by simp

/-- Two facts about the field with two elements. -/
theorem zmod_two_facts : (∀ r s : ZMod 2, r + s = 0 → s = r) ∧
    ∀ r t : ZMod 2, r + t = 1 → t = r → False := by decide

/-- **Computation.**  The cohomology algebra of the group of order two in characteristic two is
the polynomial algebra on a class of degree one, so every degree is a line. -/
theorem exists_bijective_aeval :
    ∃ x : Ext (trivialModule (ZMod 2) TwoGroupAlgebra) (trivialModule (ZMod 2) TwoGroupAlgebra) 1,
      Function.Bijective (Polynomial.aeval (R := ZMod 2)
        (ExtAlgebra.of 1 x : CohomologyAlgebra (ZMod 2) TwoGroupAlgebra)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := TwoGroupAlgebra
  let T := trivialModule (ZMod 2) H
  let e := trivialModuleEquiv (ZMod 2) H
  let g : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  have hgg : g * g = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
    rfl
  let ν : H := 1 + g
  have htwo : (2 : H) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) H) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have hcoord : ∀ y : H, ∃ r s : ZMod 2, y = r • 1 + s • g := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of a =>
      fin_cases a
      · exact ⟨1, 0, by simp; rfl⟩
      · exact ⟨0, 1, by simp [g]; rfl⟩
    | add y z hy hz =>
      obtain ⟨r, s, rfl⟩ := hy
      obtain ⟨r', s', rfl⟩ := hz
      exact ⟨r + r', s + s', by simp only [add_smul]; abel⟩
    | smul t y hy =>
      obtain ⟨r, s, rfl⟩ := hy
      exact ⟨t * r, t * s, by simp only [smul_add, smul_smul]⟩
  have hεg : counit (R := ZMod 2) g = 1 := MonoidAlgebra.counit_single _ _ |>.trans (by simp)
  have hε : ∀ r s : ZMod 2, counit (R := ZMod 2) (r • (1 : H) + s • g) = r + s := fun r s => by
    simp [hεg]
  have hyν : ∀ y : H, y * ν = counit (R := ZMod 2) y • ν := by
    intro y
    obtain ⟨r, s, rfl⟩ := hcoord y
    rw [hε]
    simp only [ν, add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hgg, add_smul, smul_add]
    abel
  let i : T ⟶ ModuleCat.of H H := invariantHom ν hyν
  let p : ModuleCat.of H H ⟶ T := counitHom
  have hεν : counit (R := ZMod 2) ν = 0 := by
    show counit (R := ZMod 2) ((1 : H) + g) = 0
    rw [map_add, Bialgebra.counit_one, hεg]
    rfl
  have w : i ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun c => by
    show e.symm (counit (R := ZMod 2) (e c • ν)) = 0
    rw [map_smul, hεν, smul_zero, map_zero])
  have hν : ν ≠ 0 := fun h => by
    have h1 : ((1 : ZMod 2) • (1 : H) + (1 : ZMod 2) • g).coeff 1 = (0 : H).coeff 1 :=
      congrArg (fun y : H => y.coeff 1) (by rw [one_smul, one_smul]; exact h)
    exact one_ne_zero ((coeff_one 1 1).symm.trans h1)
  have hS : (ShortComplex.mk i p w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine (ShortComplex.moduleCat_exact_iff _).2 fun (y : H) (hy : e.symm (counit y) = 0) => ?_
      obtain ⟨r, s, rfl⟩ := hcoord y
      rw [LinearEquiv.map_eq_zero_iff, hε] at hy
      refine ⟨e.symm r, ?_⟩
      show e (e.symm r) • ν = _
      rw [LinearEquiv.apply_symm_apply, show s = r from zmod_two_facts.1 r s hy]
      simp [ν, smul_add]
    · refine (ModuleCat.mono_iff_injective _).2 fun a b (h : e a • ν = e b • ν) => ?_
      exact e.injective (smul_left_injective _ hν h)
    · refine (ModuleCat.epi_iff_surjective _).2 fun c => ⟨e c • (1 : H), ?_⟩
      show e.symm (counit (R := ZMod 2) (e c • (1 : H))) = c
      simp
  have : Projective (ModuleCat.of H H) :=
    (IsProjective.iff_projective (R := H) (ModuleCat.of H H)).1 (Module.Projective.of_free)
  refine ⟨hS.extClass, ExtAlgebraSanity.bijective_aeval_extClass (ZMod 2) hS (fun f => ?_)
    bijective_smul_id_trivialModule⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  show f.hom (e c • ν : H) = 0
  have h1 : f.hom ν = ν • f.hom (1 : H) :=
    (congrArg f.hom (mul_one ν).symm).trans (f.hom.map_smul ν (1 : H))
  apply e.injective
  rw [show (e c • ν : H) = algebraMap (ZMod 2) H (e c) * ν from Algebra.smul_def _ _]
  refine ((congrArg e (f.hom.map_smul (algebraMap (ZMod 2) H (e c)) ν)).trans ?_).trans
    (map_zero e).symm
  rw [h1, trivialModuleEquiv_smul, trivialModuleEquiv_smul, hεν, zero_mul, mul_zero]

/-- The cohomology algebra of the group of order two in characteristic two has a class of degree
one that is not zero and that acts as a nonzero class on the self-extensions of `k ⊕ H`, though
not on those of `H`. -/
theorem exists_degree_one_ne_zero :
    ∃ x : Ext (trivialModule (ZMod 2) TwoGroupAlgebra) (trivialModule (ZMod 2) TwoGroupAlgebra) 1,
      ExtAlgebra.of 1 x ≠ 0 ∧
        extAction (trivialModule (ZMod 2) TwoGroupAlgebra) (ExtAlgebra.of 1 x) ≠ 0 ∧
        extAction (trivialModule (ZMod 2) TwoGroupAlgebra ⊞
          ModuleCat.of TwoGroupAlgebra TwoGroupAlgebra) (ExtAlgebra.of 1 x) ≠ 0 ∧
        extAction (ModuleCat.of TwoGroupAlgebra TwoGroupAlgebra) (ExtAlgebra.of 1 x) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_bijective_aeval
  have hne : ExtAlgebra.of 1 x ≠ (0 : CohomologyAlgebra (ZMod 2) TwoGroupAlgebra) := fun h =>
    Polynomial.X_ne_zero (R := ZMod 2) (hx.1 (by rw [Polynomial.aeval_X, h, map_zero]))
  have : Projective (ModuleCat.of TwoGroupAlgebra TwoGroupAlgebra) :=
    (IsProjective.iff_projective (R := TwoGroupAlgebra) (ModuleCat.of TwoGroupAlgebra
      TwoGroupAlgebra)).1 (Module.Projective.of_free)
  refine ⟨x, hne, ?_, fun h => ?_, extAction_eq_zero_of_projective _ 0 x⟩
  · rwa [extAction_trivialModule, AlgHom.id_apply]
  · exact hne (by
      rw [(extAction_eq_zero_iff_of_retract biprod.inl biprod.fst biprod.inl_fst 1 x).1 h,
        map_zero])

/-- The cohomology algebra of the group of order two in characteristic two is not `k`: it is
computed over the group algebra, not over the field. -/
theorem not_bijective_algebraMap :
    ¬ Function.Bijective
      (algebraMap (ZMod 2) (CohomologyAlgebra (ZMod 2) TwoGroupAlgebra)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx, -⟩ := exists_degree_one_ne_zero
  intro h
  obtain ⟨r, hr⟩ := h.2 (ExtAlgebra.of 1 x)
  rw [ExtAlgebraSanity.algebraMap_eq] at hr
  exact hx (by rw [ExtAlgebraSanity.of_eq_of_ne one_ne_zero x _ hr.symm, map_zero])

/-- Value. The cohomology algebra of the group of order two in characteristic two has more
elements than the field. -/
theorem isEmpty_equiv_field :
    IsEmpty (CohomologyAlgebra (ZMod 2) TwoGroupAlgebra ≃ ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun e => not_bijective_algebraMap ?_⟩
  have : Nontrivial (CohomologyAlgebra (ZMod 2) TwoGroupAlgebra) := e.nontrivial
  have : Finite (CohomologyAlgebra (ZMod 2) TwoGroupAlgebra) := Finite.of_equiv _ e.symm
  exact (algebraMap (ZMod 2) _).injective.bijective_of_nat_card_le (Nat.card_congr e).le

end GroupOfOrderTwo

end Bialgebra.ExtAlgebraSanity

end
