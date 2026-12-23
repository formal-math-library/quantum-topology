import Canon.RepresentationTheory.Modular.ProjectiveCover
import Canon.RepresentationTheory.Modular.Graded
import Canon.Algebra.Module.GradedModule.Basic
import Canon.RingTheory.HopfAlgebra.Braided.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.SimpleModule.Basic

universe u w

namespace GradedModule

/-- The grading shift `M[n]`: the grading `i ↦ ℳ (i + n)` on the same module, so
`(M[n])_i = M_{i+n}` and `(R[n])_{-n} = R_0`. Soergel's `M[n]` and Fiebig's `M{n}`.
See more: Soergel, Kazhdan–Lusztig polynomials and indecomposable bimodules, Notation 1.2.
Catalogue: rt-not-grading-shift-functor. -/
def shift {M σ : Type*} [SetLike σ M] (ℳ : ℤ → σ) (n : ℤ) : ℤ → σ := fun i => ℳ (i + n)

/-- The pieces of the shifted grading: `(M[n])_i = M_{i+n}`.
See more: Soergel, Kazhdan–Lusztig polynomials and indecomposable bimodules, Notation 1.2.
Catalogue: rt-not-grading-shift-functor. -/
@[simp] lemma shift_apply {M σ : Type*} [SetLike σ M] (ℳ : ℤ → σ) (n i : ℤ) :
    shift ℳ n i = ℳ (i + n) := rfl

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- `Hom^n_A(M, N) = Hom_A(M, N{n})`: the `A`-linear maps `f` of degree `n`, i.e. degree-preserving
into the shift `N{n}`, so `f(M_i) ⊆ N_{i+n}`. An `R`-submodule of `Hom_A(M, N)`; `n = 0` gives the
morphisms of graded modules.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §3.4, unnumbered.
Catalogue: rt-not-degree-n-homomorphisms-hom-n-s. -/
def homOfDegree (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) (n : ℤ) :
    Submodule R (M →ₗ[A] N) where
  carrier := {f | ∀ i, ∀ m ∈ ℳ i, f m ∈ shift 𝒩 n i}
  add_mem' hf hg i m hm := add_mem (hf i m hm) (hg i m hm)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf i m hm := Submodule.smul_mem _ c (hf i m hm)

/-- The graded dual `DM = ⊕_{n ∈ ℤ} Hom^n_S(M, S)` of a graded `S`-module `M` (`S` graded by `𝒜`),
the `S`-submodule of `Hom_S(M, S)` spanned by the homogeneous maps; its degree-`n` part is
`homOfDegree ℳ 𝒜 n`. Then `DS ≅ S` and `D(M{l}) ≅ (DM){-l}`.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §3.4, unnumbered.
Catalogue: rt-con-graded-dual-module. -/
def dual {S : Type*} [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    (𝒜 : ℤ → Submodule R S) (ℳ : ℤ → Submodule R M) : Submodule S (M →ₗ[S] S) :=
  Submodule.span S (⋃ n, (homOfDegree (A := S) ℳ 𝒜 n : Set (M →ₗ[S] S)))

/-- The `Z`-module structure of the graded dual `DM`, `(z·f)(m) = f(z·m)` (precomposition), for a
commutative `S`-algebra `Z` acting on `M` compatibly with the gradings: `Z = ⊕_d 𝒵 d` and
`𝒵_d M_i ⊆ M_{d+i}` (a `z ∈ 𝒵 d` sends `Hom^n` to `Hom^{n+d}`; `𝒵` concentrated in degree `0` is
the case of `Z` acting by degree-`0` maps). The module is `Module.compHom (dual 𝒜 ℳ)` of this
ring homomorphism; a ring homomorphism because `Z` is commutative.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §3.4, unnumbered.
Catalogue: rt-con-graded-dual-module. -/
def dualAction {S : Type*} [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    (𝒜 : ℤ → Submodule R S) (ℳ : ℤ → Submodule R M) (Z : Type*) [CommSemiring Z]
    [Algebra S Z] [Module Z M] [IsScalarTower S Z M] [Module R Z] (𝒵 : ℤ → Submodule R Z)
    [DirectSum.Decomposition 𝒵] [SetLike.GradedSMul 𝒵 ℳ] :
    Z →+* Module.End S (dual 𝒜 ℳ) where
  toFun z := (DistribSMul.toLinearMap S M z).dualMap.restrict fun f hf => by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hg⟩ := Set.mem_iUnion.1 hg
      induction z using DirectSum.Decomposition.inductionOn 𝒵 with
      | zero =>
        have h0 : (DistribSMul.toLinearMap S M (0 : Z)).dualMap g = 0 :=
          LinearMap.ext fun m => by
            simp only [LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply, zero_smul,
              map_zero, LinearMap.zero_apply]
        rw [h0]
        exact zero_mem _
      | @homogeneous d z =>
        refine Submodule.subset_span (Set.mem_iUnion.2 ⟨n + d, fun i m hm => ?_⟩)
        have h := hg (d + i) _ (SetLike.GradedSMul.smul_mem (A := 𝒵) z.2 hm)
        rwa [shift_apply, show d + i + n = i + (n + d) by ring] at h
      | add z w hz hw =>
        have hzw : (DistribSMul.toLinearMap S M (z + w)).dualMap g =
            (DistribSMul.toLinearMap S M z).dualMap g +
              (DistribSMul.toLinearMap S M w).dualMap g :=
          LinearMap.ext fun m => by
            simp only [LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply, add_smul,
              map_add, LinearMap.add_apply]
        rw [hzw]
        exact add_mem hz hw
    | zero => rw [map_zero]; exact zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  map_one' := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun m => by
    simp only [LinearMap.restrict_apply, LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply,
      one_smul, Module.End.one_apply]
  map_mul' z w := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun m => by
    simp only [LinearMap.restrict_apply, LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply,
      Module.End.mul_apply, mul_comm z w, mul_smul]
  map_zero' := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun m => by
    simp only [LinearMap.restrict_apply, LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply,
      zero_smul, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  map_add' z w := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun m => by
    simp only [LinearMap.restrict_apply, LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply,
      add_smul, map_add, LinearMap.add_apply, Submodule.coe_add]

/-- The graded duality functor `D` on degree-`0` maps: a morphism `φ : M → N` of graded
`S`-modules (`φ ∈ Hom^0_S(M, N)`) gives `Dφ : DN → DM`, `f ↦ f ∘ φ` (precomposition, as
`LinearMap.dualMap`); `Dφ` keeps the degree of `f`.
See more: Fiebig, An upper bound on the exceptional characteristics for Lusztig's character
formula, §3.4, unnumbered.
Catalogue: rt-con-graded-dual-module. -/
def dualMap {S : Type*} [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    [Module S N] [IsScalarTower R S N] (𝒜 : ℤ → Submodule R S) (ℳ : ℤ → Submodule R M)
    (𝒩 : ℤ → Submodule R N) (φ : M →ₗ[S] N) (hφ : φ ∈ homOfDegree (A := S) ℳ 𝒩 0) :
    dual 𝒜 𝒩 →ₗ[S] dual 𝒜 ℳ :=
  φ.dualMap.restrict fun f hf => by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, hg⟩ := Set.mem_iUnion.1 hg
      refine Submodule.subset_span (Set.mem_iUnion.2 ⟨n, fun i m hm => ?_⟩)
      have h := hφ i m hm
      rw [shift_apply, add_zero] at h
      exact hg i _ h
    | zero => rw [map_zero]; exact zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

end GradedModule

namespace GradedModuleCat

open CategoryTheory

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- The grading shift `M ↦ M[n]` on `A-modfZ` (`GradedModuleCat 𝒜` at `ι = ℤ`): the same finitely
generated module with the grading `(M[n])_i = M_{i+n}` (`GradedModule.shift`), and the same maps.
The convention of `GradedLeftModule.shift` (Soergel.PolynomialRing), on finitely generated modules.
See more: Soergel, Kazhdan–Lusztig polynomials and indecomposable bimodules, Notation 1.2.
Catalogue: rt-not-grading-shift-functor. -/
noncomputable def shift (n : ℤ) : GradedModuleCat.{w} 𝒜 ⥤ GradedModuleCat.{w} 𝒜 where
  obj M :=
    { carrier := M.carrier
      grading := GradedModule.shift M.grading n
      decomposition := DirectSum.IsInternal.chooseDecomposition _ <| by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top M.grading).1
          (DirectSum.Decomposition.isInternal M.grading)
        exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨h.1.comp (add_left_injective n),
            ((Equiv.addRight n).iSup_comp (g := M.grading)).trans h.2⟩
      gradedSMul := ⟨fun i j _ _ ha hm => by
        have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := M.grading) ha hm
        rwa [vadd_eq_add, ← add_assoc] at h⟩ }
  map f := ⟨f.hom, fun i => f.map_grading (i + n)⟩

/-- `M ↦ M[n]` is an automorphism of `A-modfZ`, with inverse `M ↦ M[-n]`; the unit and counit are
the identity maps.
See more: Soergel, Kazhdan–Lusztig polynomials and indecomposable bimodules, Notation 1.2.
Catalogue: rt-not-grading-shift-functor. -/
noncomputable def shiftEquiv (n : ℤ) : GradedModuleCat.{w} 𝒜 ≌ GradedModuleCat.{w} 𝒜 where
  functor := shift n
  inverse := shift (-n)
  unitIso := NatIso.ofComponents fun M =>
    { hom := ⟨LinearMap.id, fun i x hx => show x ∈ M.grading (i + -n + n) by
        rwa [neg_add_cancel_right]⟩
      inv := ⟨LinearMap.id, fun i x hx => by
        rwa [show i = i + -n + n by rw [neg_add_cancel_right]]⟩ }
  counitIso := NatIso.ofComponents fun M =>
    { hom := ⟨LinearMap.id, fun i x hx => by
        rwa [show i = i + n + -n by rw [add_neg_cancel_right]]⟩
      inv := ⟨LinearMap.id, fun i x hx => show x ∈ M.grading (i + n + -n) by
        rwa [add_neg_cancel_right]⟩ }

end GradedModuleCat

/-- The AJS grading on `S = k[h_α]` (a polynomial ring on a basis `σ` of linear forms), regraded
so that every variable, hence every `h_α`, has degree `2`: `S = ⊕_{d ≥ 0} S^{(d)}` with
`S^{(d)}` in degree `2d`; odd and negative degrees are zero. A `GradedAlgebra` by
`MvPolynomial.weightedGradedAlgebra`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.1.
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories. -/
def MvPolynomial.doubledGrading (σ R : Type*) [CommSemiring R] (n : ℤ) :
    Submodule R (MvPolynomial σ R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (fun _ : σ => (2 : ℤ)) n

/-- The induced grading on the localization `T⁻¹A` of a `ℤ`-graded `R`-algebra `A` at a
submonoid `T` (of homogeneous elements, as `A_β`, `A^∅` of AJS §15.1): the degree-`n` part is
spanned by the fractions `a / s` with `a ∈ A_i`, `s ∈ T ∩ A_j` and `i - j = n`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §15.1.
Catalogue: rt-def-grading-conventions-graded-combinatorial-categories. -/
def Localization.grading {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) (T : Submonoid A) (n : ℤ) : Submodule R (Localization T) :=
  Submodule.span R {x | ∃ i j : ℤ, ∃ a ∈ 𝒜 i, ∃ s : T, (s : A) ∈ 𝒜 j ∧ i - j = n ∧
    Localization.mk a s = x}

/-- The homogeneous fraction field `Q'` of a `ℤ`-graded ring `A`: the localization at the
homogeneous non-zero-divisors (for a domain, all nonzero homogeneous elements), graded by
`Localization.grading`. It is not a field; `Q' ≅ Q'(2)` when `A` has a homogeneous non-zero-divisor
of degree `2`.
See more: Elias–Williamson, Soergel calculus, Remark 3.21.
Catalogue: rt-def-homogeneous-fraction-field. -/
abbrev HomogeneousFractionField {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [SetLike.GradedMonoid 𝒜] : Type _ :=
  Localization (SetLike.homogeneousSubmonoid 𝒜 ⊓ nonZeroDivisors A)

namespace Module

/-- The contravariant dual `M^τ = Hom_A(M, A)` of a module `M` with commuting actions of `U` and a
commutative ring `A`, where `τ : U → Uᵐᵒᵖ` is an antiautomorphism; `U` acts by
`(u f)(m) = f(τ(u) m)` (the `Module U` instance below).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
def ContravariantDual {U : Type*} [Ring U] (_τ : U →+* Uᵐᵒᵖ) (A M : Type*) [CommRing A]
    [AddCommGroup M] [Module A M] : Type _ :=
  Module.Dual A M

namespace ContravariantDual

variable {U A M : Type*} [Ring U] [CommRing A] [AddCommGroup M] [Module A M] [Module U M]
  [SMulCommClass U A M] (τ : U →+* Uᵐᵒᵖ)

/-- The additive group of `M^τ = Hom_A(M, A)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
instance : AddCommGroup (ContravariantDual τ A M) := inferInstanceAs (AddCommGroup (Dual A M))

/-- The `A`-module structure of `M^τ = Hom_A(M, A)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
instance : Module A (ContravariantDual τ A M) := inferInstanceAs (Module A (Dual A M))

/-- The action of `U` on `Hom_A(M, A)` through `τ`: `u` acts as the transpose of `τ(u)`, so
`(u f)(m) = f(τ(u) m)`; a ring homomorphism because `τ` reverses products.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
def action : U →+* Module.End A (Dual A M) where
  toFun u := (DistribSMul.toLinearMap A M (τ u).unop).dualMap
  map_one' := LinearMap.ext fun f => LinearMap.ext fun m => by
    simp only [map_one, MulOpposite.unop_one, LinearMap.dualMap_apply,
      DistribSMul.toLinearMap_apply, one_smul, End.one_apply]
  map_mul' u v := LinearMap.ext fun f => LinearMap.ext fun m => by
    simp only [map_mul, MulOpposite.unop_mul, LinearMap.dualMap_apply,
      DistribSMul.toLinearMap_apply, mul_smul, End.mul_apply]
  map_zero' := LinearMap.ext fun f => LinearMap.ext fun m => by
    simp only [map_zero, MulOpposite.unop_zero, LinearMap.dualMap_apply,
      DistribSMul.toLinearMap_apply, zero_smul, LinearMap.zero_apply]
  map_add' u v := LinearMap.ext fun f => LinearMap.ext fun m => by
    simp only [map_add, MulOpposite.unop_add, LinearMap.dualMap_apply,
      DistribSMul.toLinearMap_apply, add_smul, LinearMap.add_apply]

/-- The `U`-module structure of `M^τ`: `(u f)(m) = f(τ(u) m)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
instance : Module U (ContravariantDual τ A M) :=
  Module.compHom (Dual A M) (action (A := A) (M := M) τ)

/-- The weight-`μ` part `M^τ_μ = {f : f(M_ν) = 0 for all ν ≠ μ}` of `M^τ` for a module with weight
spaces `ℳ ν`; it is identified with the dual of `M_μ` when `M = ⊕ M_ν`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.5, equations (1)-(3).
Catalogue: rt-con-contravariant-dual. -/
def weightSpace {X : Type*} (ℳ : X → Submodule A M) (μ : X) :
    Submodule A (ContravariantDual τ A M) :=
  ⨅ (ν) (_ : ν ≠ μ), (ℳ ν).dualAnnihilator

end ContravariantDual

end Module

/-- Lusztig's involutory antiautomorphism `Ω` of `U = U_{A'}` with respect to generators `E_β`,
`F_β`, units `K_β` and the (central) unit `v`: an antiautomorphism `U ≃ Uᵐᵒᵖ` with `Ω² = id`,
`Ω(E_β) = F_β`, `Ω(K_β) = K_β⁻¹` and `Ω(v) = v⁻¹`. Its existence is [Lu7, 1.1].
See more: Andersen–Jantzen–Soergel, Astérisque 220, §C.3, unnumbered.
Catalogue: rt-def-involutory-antiautomorphism. -/
structure LusztigOmega (U : Type*) [Ring U] {ι : Type*} (v : Uˣ) (E F : ι → U) (K : ι → Uˣ)
    extends U ≃+* Uᵐᵒᵖ where
  /-- `Ω` is an involution. -/ involutive : ∀ u, (toFun (toFun u).unop).unop = u
  /-- `Ω(E_β) = F_β`. -/ map_E : ∀ β, toFun (E β) = MulOpposite.op (F β)
  /-- `Ω(K_β) = K_β⁻¹`. -/ map_K : ∀ β, toFun (K β) = MulOpposite.op ((K β)⁻¹ : Uˣ).1
  /-- `Ω(v) = v⁻¹`. -/ map_v : toFun v = MulOpposite.op (v⁻¹ : Uˣ).1

namespace GradedRing

variable {A : Type u} {σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)

/-- The ideal `A_{>0}` of a `ℤ`-graded ring, generated by the homogeneous elements of positive
degree; for a positively graded ring `A/A_{>0} = A_0`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §F.1, Definition 1.
Catalogue: rt-def-koszul-ring. -/
def positivePart : Ideal A := Ideal.span (⋃ i > 0, (𝒜 i : Set A))

/-- A linear graded projective resolution `… → P_1 → P_0 → A_0 → 0` of `A_0 = A/A_{>0}` (graded in
degree `0`): graded projective `A`-modules `P_n` (internal `ℤ`-gradings), degree-`0` maps, exact,
with each `P_n` generated by its degree-`n` part.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §F.1, Definition 1.
Catalogue: rt-def-koszul-ring. -/
structure LinearResolution where
  /-- The modules `P_n`. -/ P : ℕ → Type u
  /-- The additive groups `P_n`. -/ [addCommGroup : ∀ n, AddCommGroup (P n)]
  /-- The `A`-modules `P_n`. -/ [module : ∀ n, Module A (P n)]
  /-- The grading of `P_n`. -/ grading : ∀ n, ℤ → AddSubgroup (P n)
  /-- `P_n = ⊕_i (P_n)_i`. -/ isInternal : ∀ n, DirectSum.IsInternal (grading n)
  /-- `A_i (P_n)_j ⊆ (P_n)_{i+j}`. -/ gradedSMul : ∀ n, SetLike.GradedSMul 𝒜 (grading n)
  /-- Each `P_n` is projective. -/ projective : ∀ n, Module.Projective A (P n)
  /-- The differentials `P_{n+1} → P_n`. -/ d : ∀ n, P (n + 1) →ₗ[A] P n
  /-- The augmentation `P_0 → A_0`. -/ ε : P 0 →ₗ[A] A ⧸ positivePart 𝒜
  /-- The differentials preserve degree. -/
  d_degree : ∀ n i, ∀ p ∈ grading (n + 1) i, d n p ∈ grading n i
  /-- The augmentation preserves degree (`A_0` sits in degree `0`). -/
  ε_degree : ∀ i ≠ 0, ∀ p ∈ grading 0 i, ε p = 0
  /-- Exactness at `A_0`. -/ ε_surjective : Function.Surjective ε
  /-- Exactness at `P_0`. -/ exact_zero : LinearMap.range (d 0) = LinearMap.ker ε
  /-- Exactness at `P_{n+1}`. -/ exact_succ : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)
  /-- Linearity: `P_n = A · (P_n)_n`. -/
  linear : ∀ n, Submodule.span A (grading n n : Set (P n)) = ⊤

/-- A Koszul ring: a positively `ℤ`-graded ring `A = ⊕_{i ≥ 0} A_i` with `A_0` semisimple (as the
`A`-module `A/A_{>0}`) with a linear graded projective resolution of `A_0`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §F.1, Definition 1.
Catalogue: rt-def-koszul-ring. -/
def IsKoszul [GradedRing 𝒜] : Prop :=
  (∀ i < 0, ∀ a ∈ 𝒜 i, a = 0) ∧ IsSemisimpleModule A (A ⧸ positivePart 𝒜) ∧
    Nonempty (LinearResolution 𝒜)

end GradedRing
