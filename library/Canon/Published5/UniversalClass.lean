import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Lemmas.Hopf.ComoduleRep
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The universal classes of Friedlander and Suslin

A representation of an affine group scheme `G = Spec O` over a field `k` is a comodule over the
coordinate ring `O`, and the cohomology of `G` is that of the category of all comodules.  A finite
group scheme with group algebra `H` maps to `G` by a homomorphism `H → O^*` of algebras, along which
representations of `G` restrict to `H`-modules.

## Main definitions

* `Published5.restrictRep ψ`: the restriction of representations along `ψ : H → O^*`.
* `Published5.frobeniusTwist p r hg`: the `r`-th Frobenius twist of the representation on `k^n` by
  the matrix `g` over `O`.
* `Published5.IsUniversalClass p r hg e`: the universal classes of Friedlander and Suslin, for the
  group scheme `GL_n` with the coordinate functions `g`.
* `Published5.matrixCoefficient hM v l e`: the matrix coefficients of a class `e` in the cohomology
  of a group scheme that acts trivially.
-/

noncomputable section

open CategoryTheory Abelian Limits
open scoped TensorProduct

universe u

namespace Published5

variable {k : Type u} [Field k] {O : Type u}

section Restriction

variable [AddCommMonoid O] [Module k O] [Coalgebra k O]

/-- The dual algebra `O^*` acts on a comodule over the coalgebra `O`: a linear form `φ` sends `m` to
`(id ⊗ φ)` of the coaction at `m`. -/
def dualAction (M : Comod.{u, u, u} k O) : Hopf.Dual k O →ₐ[k] Module.End k M :=
  Hopf.Dual.comoduleRep M.coact M.coassoc (LinearMap.ext fun v => by simp [M.counit_apply])

/-- Maps of comodules commute with the action of the dual algebra. -/
theorem map_dualAction {M N : Comod.{u, u, u} k O} (f : M ⟶ N) (φ : Hopf.Dual k O) (m : M) :
    Comod.Hom.toLinearMap f (dualAction M φ m) = dualAction N φ (Comod.Hom.toLinearMap f m) := by
  rw [dualAction, dualAction, Hopf.Dual.comoduleRep_apply, Hopf.Dual.comoduleRep_apply,
    Comod.Hom.comm_apply]
  induction M.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable {H : Type u} [Ring H] [Algebra k H] (ψ : H →ₐ[k] Hopf.Dual k O)

/-- The vector space of a comodule over `O`, with the action of `H` through `ψ : H → O^*`. -/
def RestrictedCarrier (_ψ : H →ₐ[k] Hopf.Dual k O) (M : Comod.{u, u, u} k O) : Type u := M

instance (M : Comod.{u, u, u} k O) : AddCommGroup (RestrictedCarrier ψ M) :=
  inferInstanceAs (AddCommGroup M)

instance (M : Comod.{u, u, u} k O) : Module H (RestrictedCarrier ψ M) :=
  Module.compHom M ((dualAction M).comp ψ).toRingHom

/-- The restriction of the representations of `G = Spec O` to modules over an algebra `H`, for
instance the group algebra of a finite group scheme, along a homomorphism `ψ : H → O^*`. -/
def restrictRep : Comod.{u, u, u} k O ⥤ ModuleCat.{u} H where
  obj M := ModuleCat.of H (RestrictedCarrier ψ M)
  map {M N} f := ModuleCat.ofHom (X := RestrictedCarrier ψ M) (Y := RestrictedCarrier ψ N)
    { toFun := Comod.Hom.toLinearMap f
      map_add' := map_add _
      map_smul' := fun h m => map_dualAction f (ψ h) m }

instance : (restrictRep ψ).Additive where
  map_add := rfl

/-- Restriction keeps short exact sequences. -/
theorem shortExact_map_restrictRep {S : ShortComplex (Comod.{u, u, u} k O)} (hS : S.ShortExact) :
    (S.map (restrictRep ψ)).ShortExact := by
  have h := hS.map_of_exact (Comod.forget k O)
  have h₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact
  have h₂ := (ModuleCat.mono_iff_injective _).1 h.mono_f
  have h₃ := (ModuleCat.epi_iff_surjective _).1 h.epi_g
  exact .mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h₁)
    ((ModuleCat.mono_iff_injective _).2 h₂) ((ModuleCat.epi_iff_surjective _).2 h₃)

/-- Restriction is exact. -/
theorem preserves_restrictRep :
    PreservesFiniteLimits (restrictRep ψ) ∧ PreservesFiniteColimits (restrictRep ψ) :=
  ((restrictRep ψ).exact_tfae.out 0 3).1 fun _ hS => shortExact_map_restrictRep ψ hS

instance : PreservesFiniteLimits (restrictRep ψ) := (preserves_restrictRep ψ).1

instance : PreservesFiniteColimits (restrictRep ψ) := (preserves_restrictRep ψ).2

/-- The homomorphism `B^* → O^*` of dual algebras of a homomorphism `O → B` of coalgebras. -/
def dualMap {B : Type u} [AddCommMonoid B] [Module k B] [Coalgebra k B] (φ : O →ₗc[k] B) :
    Hopf.Dual k B →ₐ[k] Hopf.Dual k O :=
  AlgHom.ofLinearMap ((Hopf.Dual.linearEquiv k O).symm.toLinearMap ∘ₗ φ.toLinearMap.dualMap ∘ₗ
      (Hopf.Dual.linearEquiv k B).toLinearMap)
    (congrArg WithConv.toConv (LinearMap.ext fun a => by
      change (1 : WithConv (B →ₗ[k] k)) (φ a) = (1 : WithConv (O →ₗ[k] k)) a
      simp))
    (fun f g => congrArg WithConv.toConv (LinearMap.convMul_comp_coalgHom_distrib f g φ))

end Restriction

section FrobeniusKernel

open HopfAlgebra Coalgebra

variable [CommRing O] [HopfAlgebra k O] (p r : ℕ)

variable (k O) in
/-- The ideal of the `r`-th Frobenius kernel of `G = Spec O`: it is generated by the powers
`x ^ p ^ r` of the functions `x` that vanish at the unit element. -/
def frobeniusKernelIdeal : Ideal O :=
  Ideal.span ((· ^ p ^ r) '' {x | counit (R := k) x = 0})

variable [Fact p.Prime]

/-- The counit vanishes on the ideal of a Frobenius kernel. -/
theorem frobeniusKernelIdeal_le :
    frobeniusKernelIdeal k O p r ≤ RingHom.ker (Bialgebra.counitAlgHom k O) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx, (Fact.out : p.Prime).ne_zero]

instance : Nontrivial (O ⧸ frobeniusKernelIdeal k O p r) :=
  Ideal.Quotient.nontrivial_iff.2 fun h => RingHom.ker_ne_top (Bialgebra.counitAlgHom k O)
    (top_le_iff.1 (h ▸ frobeniusKernelIdeal_le p r))

variable [CharP k p]

/-- On a Frobenius kernel the power `y ^ p ^ r` of a function is a constant. -/
theorem mk_pow_eq (y : O) : Ideal.Quotient.mk (frobeniusKernelIdeal k O p r) y ^ p ^ r =
    algebraMap k _ (counit (R := k) y ^ p ^ r) := by
  have := charP_of_injective_algebraMap' k (A := O ⧸ frobeniusKernelIdeal k O p r) p
  have h : (y - algebraMap k O (counit (R := k) y)) ^ p ^ r ∈ frobeniusKernelIdeal k O p r :=
    Ideal.subset_span ⟨_, by simp, rfl⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, sub_pow_char_pow, sub_eq_zero] at h
  rw [h, map_pow]
  rfl

/-- The same for two variables. -/
theorem map_mk_pow_eq (t : O ⊗[k] O) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (frobeniusKernelIdeal k O p r))
        (Ideal.Quotient.mkₐ k (frobeniusKernelIdeal k O p r)) t ^ p ^ r =
      algebraMap k _ (LinearMap.mul' k k (TensorProduct.map counit counit t) ^ p ^ r) := by
  have := RingHom.domain_nontrivial
    (Algebra.TensorProduct.lmul' k (S := O ⧸ frobeniusKernelIdeal k O p r)).toRingHom
  have := charP_of_injective_algebraMap' k
    (A := (O ⧸ frobeniusKernelIdeal k O p r) ⊗[k] (O ⧸ frobeniusKernelIdeal k O p r)) p
  induction t using TensorProduct.induction_on with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | add s t hs ht =>
    rw [map_add, add_pow_char_pow, hs, ht, map_add, map_add, ← map_add, add_pow_char_pow]
  | tmul y z =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_pow, Ideal.Quotient.mkₐ_eq_mk,
      mk_pow_eq, mk_pow_eq, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul_smul, ← Algebra.TensorProduct.one_def,
      ← Algebra.algebraMap_eq_smul_one, TensorProduct.map_tmul, LinearMap.mul'_apply, mul_pow]

/-- The Frobenius kernels are group schemes. -/
instance : (frobeniusKernelIdeal k O p r).IsHopfIdeal k where
  counit_eq_zero _ hx := frobeniusKernelIdeal_le p r hx
  map_mkQ_comul_eq_zero x hx := by
    have h : frobeniusKernelIdeal k O p r ≤ RingHom.ker ((Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ k (frobeniusKernelIdeal k O p r))
        (Ideal.Quotient.mkₐ k (frobeniusKernelIdeal k O p r))).comp
          (Bialgebra.comulAlgHom k O)) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      have hε : LinearMap.mul' k k (TensorProduct.map (counit (R := k)) (counit (R := k))
          (Bialgebra.comulAlgHom k O y)) = 0 := by
        rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Bialgebra.comulAlgHom_apply,
          rTensor_counit_comul, LinearMap.lTensor_tmul, show counit (R := k) y = 0 from hy,
          TensorProduct.tmul_zero, map_zero]
      rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, AlgHom.comp_apply, map_mk_pow_eq, hε,
        zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]
    exact h hx
  antipode_mem x hx := by
    have h : frobeniusKernelIdeal k O p r ≤
        (frobeniusKernelIdeal k O p r).comap (antipodeAlgHom k O) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_pow]
      exact Ideal.subset_span ⟨_, (counit_antipode y).trans hy, rfl⟩
    exact h hx

/-- The Frobenius kernels of an algebraic group scheme are finite. -/
instance [Algebra.FiniteType k O] : Module.Finite k (O ⧸ frobeniusKernelIdeal k O p r) := by
  have : Algebra.IsIntegral k (O ⧸ frobeniusKernelIdeal k O p r) := ⟨fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos r) ?_
    rw [mk_pow_eq]
    exact isIntegral_algebraMap⟩
  exact Algebra.IsIntegral.finite

variable (k O) in
/-- The map to `O^*` from the group algebra of the `r`-th Frobenius kernel of `G = Spec O`, the dual
of its coordinate ring. -/
def frobeniusKernelHom : Hopf.Dual k (O ⧸ frobeniusKernelIdeal k O p r) →ₐ[k] Hopf.Dual k O :=
  dualMap (Bialgebra.Quotient.mkBialgHom (frobeniusKernelIdeal k O p r)).toCoalgHom

end FrobeniusKernel

section UniversalClass

variable [CommRing O] [HopfAlgebra k O] (p r : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
  {g : Fin n → Fin n → O}

/-- The `p ^ r`-th powers of the entries of a comatrix form a comatrix. -/
theorem isComatrix_pow (hg : FDComod.IsComatrix (k := k) g) :
    FDComod.IsComatrix (k := k) fun i j => g i j ^ p ^ r := by
  have := RingHom.domain_nontrivial (Bialgebra.counitAlgHom k O).toRingHom
  have := RingHom.domain_nontrivial (Algebra.TensorProduct.lmul' k (S := O)).toRingHom
  have := charP_of_injective_algebraMap' k (A := O ⊗[k] O) p
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, hg.1, sum_pow_char_pow]
    simp [Algebra.TensorProduct.tmul_pow]
  · rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, hg.2]
    split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

/-- The `r`-th Frobenius twist `V^(r)` of the representation of `G = Spec O` on `V = k^n` by the
matrix `g`: the representation on `k^n` by the matrix of the powers `g_ij ^ p ^ r`. -/
def frobeniusTwist (hg : FDComod.IsComatrix (k := k) g) : Comod.{u, u, u} k O :=
  (FDComod.ofMatrix _ (isComatrix_pow p r hg)).toComod

variable (k) in
/-- The functions `g_ij` are the coordinates of the group scheme `GL_n = Spec O`: they multiply as
matrices, and the homomorphisms from `O` to a commutative algebra `A` are the invertible matrices
over `A`. -/
def IsGeneralLinear (g : Fin n → Fin n → O) : Prop :=
  FDComod.IsComatrix (k := k) g ∧ ∀ (A : Type u) [CommRing A] [Algebra k A]
    (x : (Matrix (Fin n) (Fin n) A)ˣ), ∃! f : O →ₐ[k] A, ∀ i j, f (g i j) = x.val i j

/-- The **universal classes of Friedlander and Suslin**: for `V = k^n` over a field `k` of
characteristic `p`, the classes of degree `2 p ^ r` in the rational cohomology
`H^*(GL_n, 𝔤𝔩_n^(r+1)) = Ext^*(V^(r+1), V^(r+1))` that do not vanish on the first Frobenius kernel
of `GL_n`.  Here `O` is the coordinate ring of `GL_n`, and `g` is the matrix of the coordinate
functions.

See more: Friedlander–Suslin, Cohomology of finite group schemes over a field, Theorem 1.2
Convention: the index of the source is `r + 1`. -/
def IsUniversalClass (hg : IsGeneralLinear k g)
    (e : Ext (frobeniusTwist p (r + 1) hg.1) (frobeniusTwist p (r + 1) hg.1) (2 * p ^ r)) : Prop :=
  e.mapExactFunctor (restrictRep (frobeniusKernelHom k O p 1)) ≠ 0

end UniversalClass

section Coefficient

variable [AddCommMonoid O] [Module k O] [Coalgebra k O] {H : Type u} [Ring H] [Bialgebra k H]
  {ψ : H →ₐ[k] Hopf.Dual k O} {M : Comod.{u, u, u} k O}

/-- The bialgebra `H` acts trivially, that is through its counit, on the representation `M` of
`G = Spec O`. -/
def IsTrivialOn (ψ : H →ₐ[k] Hopf.Dual k O) (M : Comod.{u, u, u} k O) : Prop :=
  ∀ (h : H) (m : M), dualAction M (ψ h) m = Coalgebra.counit (R := k) h • m

/-- A vector of a trivial representation, as a map from `k`. -/
def vectorHom (hM : IsTrivialOn ψ M) (v : M) :
    Bialgebra.trivialModule k H ⟶ (restrictRep ψ).obj M :=
  ModuleCat.ofHom (X := Bialgebra.trivialModule k H) (Y := RestrictedCarrier ψ M)
    { toFun := fun c => (Bialgebra.trivialModuleEquiv k H c • v : M)
      map_add' := fun c d => (congrArg (· • v)
        (map_add (Bialgebra.trivialModuleEquiv k H) c d)).trans (add_smul _ _ v)
      map_smul' := fun h c => (congrArg (· • v) (Bialgebra.trivialModuleEquiv_smul h c)).trans
        ((mul_smul _ _ v).trans (hM h _).symm) }

/-- A linear form on a trivial representation, as a map to `k`. -/
def formHom (hM : IsTrivialOn ψ M) (l : M →ₗ[k] k) :
    (restrictRep ψ).obj M ⟶ Bialgebra.trivialModule k H :=
  ModuleCat.ofHom (X := RestrictedCarrier ψ M) (Y := Bialgebra.trivialModule k H)
    { toFun := fun m => (Bialgebra.trivialModuleEquiv k H).symm (l m)
      map_add' := fun m m' => (congrArg (Bialgebra.trivialModuleEquiv k H).symm
        (l.map_add m m')).trans (map_add _ _ _)
      map_smul' := fun h m => (Bialgebra.trivialModuleEquiv k H).injective <| by
        refine Eq.trans ?_ (Bialgebra.trivialModuleEquiv_smul h _).symm
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact (congrArg l (hM h m)).trans (l.map_smul _ _) }

/-- The **matrix coefficient** at the vector `v` and the linear form `l` of a class `e` in
`Ext_G^d(M, M)`, on a finite group scheme with group algebra `H` that acts trivially on `M`: the
composite `k → M → M → k` of `v`, the restriction of `e` and `l`, a class of degree `d` in the
cohomology `Ext_H^*(k, k)`.  The universal classes, where `M = V^(r+1)`, have such coefficients on
the `(r+1)`-th Frobenius kernel of `GL_n` and on its subgroups.

See more: Friedlander–Suslin, Cohomology of finite group schemes over a field, Section 1 -/
def matrixCoefficient (hM : IsTrivialOn ψ M) (v : M) (l : M →ₗ[k] k) {d : ℕ} (e : Ext M M d) :
    Ext (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) d :=
  (Ext.mk₀ (vectorHom hM v)).comp ((e.mapExactFunctor (restrictRep ψ)).comp
    (Ext.mk₀ (formHom hM l)) (add_zero d)) (zero_add d)

end Coefficient

end Published5
