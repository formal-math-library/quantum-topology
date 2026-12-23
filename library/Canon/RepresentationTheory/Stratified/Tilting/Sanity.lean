import Canon.Lemmas.Stratified.BlockFive
import Canon.Lemmas.Stratified.TriangularTwoOppositeModules
import Canon.Lemmas.Stratified.TriangularTwoStratification
import Canon.Lemmas.Stratified.Trivial
import Canon.Lemmas.Stratified.TwistedDual
import Canon.RepresentationTheory.Stratified.Tilting

/-!
# Tests for tilting modules over a standardly stratified algebra

`StandardStratification.IsTilting S ψ M`: the module `M` has a filtration by standard modules and
its dual `M⋆`, twisted by the anti-automorphism `ψ`, has a filtration by standardizations.

General properties:

* the zero module is tilting, a module isomorphic to a tilting module is tilting, and the
  direct sum of two tilting modules is tilting;
* a module with a filtration by standard modules that is isomorphic to its dual is tilting;
* a tilting module has a filtration by standardizations.

The stratification with one stratum (any algebra, any anti-automorphism): the stratum algebra is
the algebra, every module is a standardization and the standard modules are the projective
modules, so that the tilting modules are exactly the projective modules.

The upper triangular `2 × 2` matrices over a field, with the transposition along the
anti-diagonal. The indecomposable modules are the first column `S₁` (simple, projective; a matrix
acts through its entry `(1, 1)`), the second column `P₂` (projective and injective) and its simple
quotient `S₂ = S₁⋆` (a matrix acts through its entry `(2, 2)`). This duality exchanges the two
simple modules, no anti-automorphism of the algebra fixing both `e₁₁` and `e₂₂`: the tilting
modules below are those of this duality, not the characteristic tilting modules that a duality
fixing the simple modules would give.

* For the stratification by `e₂₂`, then `e₁₁`, the standard modules are `P₂` and `S₁`. The second
  column `P₂` is tilting: it is standard and isomorphic to its dual. The first column `S₁`, and
  every nonzero module on which the matrices act through the entry `(1, 1)`, is not tilting,
  although `S₁` is a standard module: its dual is not filtered by standardizations. A nonzero
  module on which the matrices act through the entry `(2, 2)` is not tilting: it has no filtration
  by standard modules.
* For the stratification by `e₁₁`, then `e₂₂`, the standard modules are `S₁` and the quotient
  `S₂` of the algebra by the first row `J₁`, not the second column `A e₂₂`: here the quotient by
  `J₁` in the standardization matters. The first column `S₁` is tilting for this chain: it is
  standard, and its dual `S₂` is a standardization.
* For the stratification with one stratum, the two columns are tilting and the dual `S₂` of the
  first column is not: it is a standardization and not projective.

The algebra `BlockFive k` of the matrices `[[a, 0, 0], [b, a, c], [d, 0, e]]`, stratified by
`u` (`e = 1`), then `g` (`a = 1`), with the anti-automorphism exchanging `c` and `d`, which fixes
both idempotents and so both simple modules. The simple module of the stratum of `g` is standard,
self-dual and not projective, and it is tilting. The standard module `A u` of the first stratum is
projective and not tilting: its dual has no filtration by standardizations.
-/

namespace StandardStratification

namespace TiltingSanity

universe u

open TriangularTwo

section General

variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k A] (S : StandardStratification A)
  (ψ : A ≃ₐ[k] Aᵐᵒᵖ)

/-- Property. The zero module is tilting: both filtrations are empty. -/
theorem isTilting_of_subsingleton (M : Type*) [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [Subsingleton M] : S.IsTilting ψ M :=
  haveI := Module.TwistedDual.subsingleton ψ (M := M)
  ⟨Tilting.hasFiltration_of_subsingleton _, Tilting.hasFiltration_of_subsingleton _⟩

/-- Property. A module isomorphic to a tilting module is tilting. -/
theorem IsTilting.of_linearEquiv {M M' : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    (e : M ≃ₗ[A] M') (h : S.IsTilting ψ M) : S.IsTilting ψ M' :=
  ⟨h.1.of_linearEquiv e, h.2.of_linearEquiv (Module.TwistedDual.congr ψ e)⟩

/-- Property. The direct sum of two tilting modules is tilting. -/
theorem IsTilting.prod {M M' : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']
    (h : S.IsTilting ψ M) (h' : S.IsTilting ψ M') : S.IsTilting ψ (M × M') :=
  ⟨h.1.prod h'.1, (h.2.prod h'.2).of_linearEquiv (Module.TwistedDual.prodEquiv ψ).symm⟩

/-- Property. A tilting module has a filtration by standardizations as well: standard modules
are standardizations. -/
theorem IsTilting.hasFiltration_standardizationModule {M : Type*} [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] (h : S.IsTilting ψ M) :
    Tilting.HasFiltration A (fun x => S.standardizationModule x) M :=
  S.hasFiltration_standardizationModule_of_standardModule h.1

/-- Property. A module with a filtration by standard modules that is isomorphic to its dual is
tilting: the dual inherits the filtration, and standard modules are standardizations. -/
theorem isTilting_of_twistedDual_equiv {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (h : Tilting.HasFiltration A (fun x => S.standardModule x) M)
    (e : Module.TwistedDual ψ M ≃ₗ[A] M) : S.IsTilting ψ M :=
  ⟨h, (S.hasFiltration_standardizationModule_of_standardModule h).of_linearEquiv e.symm⟩

end General

section OneStratum

variable {k : Type u} [Field k]

/-- Value. For the stratification with one stratum the tilting modules are the projective
modules: every module is a standardization, and the standard modules are the projective ones. -/
theorem isTilting_trivial_iff {A : Type u} [Ring A] [Algebra k A] (ψ : A ≃ₐ[k] Aᵐᵒᵖ) (M : Type u)
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    (trivial A).IsTilting ψ M ↔ Module.Projective A M :=
  ⟨fun h => (hasFiltration_standardModule_trivial_iff A M).1 h.1, fun h =>
    ⟨(hasFiltration_standardModule_trivial_iff A M).2 h,
      hasFiltration_standardizationModule_trivial A _⟩⟩

/-- Example. For the stratification with one stratum of the upper triangular matrices, the
first column, a simple projective module, is tilting. -/
theorem isTilting_trivial_colOne :
    (trivial (TriangularTwo k)).IsTilting (flip k) (colOne k) :=
  (isTilting_trivial_iff (flip k) (colOne k)).2 (projective_colOne k)

/-- Example. For the stratification with one stratum of the upper triangular matrices, the
second column is tilting. -/
theorem isTilting_trivial_colTwo :
    (trivial (TriangularTwo k)).IsTilting (flip k) (colTwo k) :=
  (isTilting_trivial_iff (flip k) (colTwo k)).2 (projective_colTwo k)

/-- Non-example. For the stratification with one stratum of the upper triangular matrices, the
dual of the first column is not tilting: it is a standardization, as every module, but the
matrices act on it through the entry `(2, 2)` and it is not projective. -/
theorem not_isTilting_trivial_twistedDual_colOne :
    ¬ (trivial (TriangularTwo k)).IsTilting (flip k)
      (Module.TwistedDual (flip k) (colOne k)) := fun h =>
  haveI := nontrivial_colOne k
  haveI := nontrivial_twistedDual k (M := colOne k)
  not_projective_of_smul_eq_c k (smul_twistedDual_of_smul_eq_a k (smul_colOne k))
    ((isTilting_trivial_iff (flip k) _).1 h)

end OneStratum

section TriangularTwo

variable (k : Type u) [Field k]

/-- Example. For the upper triangular matrices stratified by `e₂₂`, then `e₁₁`, the second
column is tilting: it is the standard module of the first stratum, and it is isomorphic to its
dual. -/
theorem isTilting_colTwo : (stratification k).IsTilting (flip k) (colTwo k) :=
  isTilting_of_twistedDual_equiv _ _ (hasFiltration_standardModule_colTwo k)
    (twistedDualColTwoEquiv k)

/-- Non-example. For the upper triangular matrices stratified by `e₂₂`, then `e₁₁`, a nonzero
module on which every matrix acts through its entry `(1, 1)` is not tilting: on its dual the
matrices act through the entry `(2, 2)`, and the dual has no filtration by standardizations. -/
theorem not_isTilting_of_smul_eq_a {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M] [Nontrivial M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.a • m) :
    ¬ (stratification k).IsTilting (flip k) M := fun h =>
  not_hasFiltration_standardizationModule_twistedDual k hM h.2

/-- Non-example. For the upper triangular matrices stratified by `e₂₂`, then `e₁₁`, the first
column is not tilting, though it is tilting for the stratification with one stratum. -/
theorem not_isTilting_colOne : ¬ (stratification k).IsTilting (flip k) (colOne k) :=
  haveI := nontrivial_colOne k
  not_isTilting_of_smul_eq_a k (smul_colOne k)

/-- Example. For the upper triangular matrices stratified by `e₁₁`, then `e₂₂`, the first column
is tilting, though it is not for the chain `e₂₂`, `e₁₁`: it is the standard module of the first
stratum, and its dual, on which the matrices act through the entry `(2, 2)`, is a standardization
of the second stratum, whose bimodule is the quotient of the algebra by the first row `J₁` and not
the second column `A e₂₂`. -/
theorem isTilting_opposite_colOne : (stratificationOpposite k).IsTilting (flip k) (colOne k) :=
  ⟨hasFiltration_standardModule_opposite_colOne k,
    hasFiltration_standardizationModule_opposite_of_smul_eq_c k
      (smul_twistedDual_of_smul_eq_a k (smul_colOne k))⟩

/-- Non-example. The standard module `(A / J₁) ē₁` of the second stratum of the upper triangular
matrices has a filtration by standard modules, as every standard module, and is not tilting:
the clause on the dual is not implied by the clause on the module. -/
theorem not_isTilting_standardBimodule_stratumOne :
    ¬ (stratification k).IsTilting (flip k)
      ((stratification k).standardBimodule (stratumOne k)) :=
  haveI := nontrivial_standardBimodule_stratumOne k
  not_isTilting_of_smul_eq_a k (smul_standardBimodule_stratumOne k)

/-- Non-example. For the upper triangular matrices stratified by `e₂₂`, then `e₁₁`, a nonzero
module on which every matrix acts through its entry `(2, 2)` is not tilting: it has no
filtration by standard modules. -/
theorem not_isTilting_of_smul_eq_c {M : Type*} [AddCommGroup M] [Module k M]
    [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M] [Nontrivial M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.c • m) :
    ¬ (stratification k).IsTilting (flip k) M := fun h =>
  not_hasFiltration_standardizationModule_of_smul_eq_c k hM
    ((stratification k).hasFiltration_standardizationModule_of_standardModule h.1)

end TriangularTwo

section FixedStrata

variable (k : Type u) [Field k]

/-- Value. In the five-dimensional algebra the anti-automorphism fixes the idempotent of each
stratum. -/
theorem swap_fixes_strata (i : Fin (BlockFive.stratification k).length) :
    BlockFive.swap k ((BlockFive.stratification k).idem i) =
      MulOpposite.op ((BlockFive.stratification k).idem i) :=
  BlockFive.swap_idem k i

/-- Example. For a duality that fixes the strata, the simple standard module of the last stratum
is tilting, and it is not projective. -/
theorem isTilting_and_not_projective_stratumG :
    (BlockFive.stratification k).IsTilting (BlockFive.swap k)
        ((BlockFive.stratification k).standardBimodule (BlockFive.stratumG k)) ∧
      ¬ Module.Projective (BlockFive k)
        ((BlockFive.stratification k).standardBimodule (BlockFive.stratumG k)) :=
  haveI : Nontrivial ((BlockFive.stratification k).standardBimodule (BlockFive.stratumG k)) :=
    nontrivial_of_ne _ _ (BlockFive.classOne_ne_zero k)
  ⟨isTilting_of_twistedDual_equiv _ _
      ((BlockFive.stratification k).hasFiltration_standardModule_standardBimodule _)
      (BlockFive.twistedDualStratumGEquiv k),
    BlockFive.not_projective_of_smul_eq_a k (BlockFive.smul_standardBimodule_stratumG k)⟩

/-- Non-example. For a duality that fixes the strata, the standard module of the first stratum
is not tilting. -/
theorem not_isTilting_standardBimodule_stratumU :
    ¬ (BlockFive.stratification k).IsTilting (BlockFive.swap k)
      ((BlockFive.stratification k).standardBimodule (BlockFive.stratumU k)) := fun h =>
  BlockFive.not_hasFiltration_standardizationModule_twistedDual_stratumU k h.2

end FixedStrata

end TiltingSanity

end StandardStratification
