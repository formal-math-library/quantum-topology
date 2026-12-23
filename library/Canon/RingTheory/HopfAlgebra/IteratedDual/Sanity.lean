import Canon.RingTheory.HopfAlgebra.IteratedDual
import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
Tests for the left, right and iterated duals of a module over a Hopf algebra with invertible
antipode: the action formulas, the first values of `X^(m∨)`, the identification of a
finite-dimensional module with `(∨X)^∨` and `∨(X^∨)` (and of no other module), the trivial
module, the modules of a group algebra (both duals are the contragredient), the two-dimensional
module of Sweedler's Hopf algebra (whose two duals differ), and the agreement with the iterated
duals of finite-dimensional representations.
-/

noncomputable section

namespace HopfAlgebra.HModule.IteratedDualSanity

universe u v w

open HopfAlgebra

section General

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (X : HModule.{u, v, w} k H)

/-- The inverse of the antipode, applied to a value of the antipode. -/
theorem antipodeInv_antipode (h : H) : antipodeInv hS (antipode k h) = h :=
  (LinearEquiv.ofBijective (antipode k) hS).symm_apply_apply h

/-- Value: in the left dual `h` acts by the transpose of the action of `γ(h)` on `X`, that is
`(h.ξ)(x) = ξ(γ(h).x)`. -/
theorem leftDual_ρ (h : H) : (leftDual X).ρ h = (X.ρ (antipode k h)).dualMap := rfl

/-- Value: in the right dual the element `γ(h)` acts by the transpose of the action of `h` on
`X`, `(γ(h).ξ)(x) = ξ(h.x)`; that is, an element acts through the inverse of the antipode. -/
theorem rightDual_ρ_antipode (h : H) :
    (rightDual hS X).ρ (antipode k h) = (X.ρ h).dualMap := by
  show (X.ρ (antipodeInv hS (antipode k h))).dualMap = (X.ρ h).dualMap
  rw [antipodeInv_antipode]

/-- Value: the same two formulas for `X^(1∨)` and `X^(-1∨)`. -/
theorem iterDual_one_ρ_antipode (h : H) :
    (iterDual hS X 1).ρ (antipode k h) = (X.ρ h).dualMap ∧
      (iterDual hS X (-1)).ρ h = (X.ρ (antipode k h)).dualMap :=
  ⟨rightDual_ρ_antipode hS X h, rfl⟩

/-- Values: `X^(0∨) = X`, `X^(1∨) = X^∨`, `X^(2∨) = (X^∨)^∨`, `X^(-1∨) = ∨X` and
`X^(-2∨) = ∨(∨X)`. -/
theorem iterDual_values :
    iterDual hS X 0 = X ∧ iterDual hS X 1 = rightDual hS X ∧
      iterDual hS X 2 = rightDual hS (rightDual hS X) ∧ iterDual hS X (-1) = leftDual X ∧
        iterDual hS X (-2) = leftDual (leftDual X) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Property: for `n ≥ 0`, `X^((n+1)∨)` is the right dual of `X^(n∨)`, and `X^(-(n+1)∨)` is the
left dual of `X^(-n∨)`. -/
theorem iterDual_succ (n : ℕ) :
    iterDual hS X ((n + 1 : ℕ) : ℤ) = rightDual hS (iterDual hS X (n : ℤ)) ∧
      iterDual hS X (-((n + 1 : ℕ) : ℤ)) = leftDual (iterDual hS X (-(n : ℤ))) := by
  refine ⟨Function.iterate_succ_apply' _ _ _, ?_⟩
  cases n with
  | zero => rfl
  | succ n => exact Function.iterate_succ_apply' _ _ _

/-- Property: the evaluation map `x ↦ (ξ ↦ ξ(x))` from `X` to `(∨X)^∨` commutes with the
actions of `H`. -/
theorem eval_rightDual_leftDual (h : H) (x : X.carrier) :
    Module.Dual.eval k X.carrier (X.ρ h x) =
      (rightDual hS (leftDual X)).ρ h (Module.Dual.eval k X.carrier x) := by
  refine LinearMap.ext fun ξ => ?_
  show ξ (X.ρ h x) = ξ (X.ρ (antipode k (antipodeInv hS h)) x)
  rw [antipode_antipodeInv]

/-- Property: the evaluation map from `X` to `∨(X^∨)` commutes with the actions of `H`. -/
theorem eval_leftDual_rightDual (h : H) (x : X.carrier) :
    Module.Dual.eval k X.carrier (X.ρ h x) =
      (leftDual (rightDual hS X)).ρ h (Module.Dual.eval k X.carrier x) := by
  refine LinearMap.ext fun ξ => ?_
  show ξ (X.ρ h x) = ξ (X.ρ (antipodeInv hS (antipode k h)) x)
  rw [antipodeInv_antipode]

/-- Property: for a finite-dimensional module the evaluation map, which identifies `X` with
`(∨X)^∨` and with `∨(X^∨)`, is bijective. -/
theorem eval_bijective [Module.Finite k X.carrier] :
    Function.Bijective (Module.Dual.eval k X.carrier) :=
  Module.bijective_dual_eval k X.carrier

/-- The evaluation map `x ↦ (ξ ↦ ξ(x))` of a module `X` into `(X^(-1∨))^(1∨) = (∨X)^∨`. -/
def evalLeftRight : X.carrier →ₗ[k] (iterDual hS (iterDual hS X (-1)) 1).carrier :=
  Module.Dual.eval k X.carrier

/-- The evaluation map `x ↦ (ξ ↦ ξ(x))` of a module `X` into `(X^(1∨))^(-1∨) = ∨(X^∨)`. -/
def evalRightLeft : X.carrier →ₗ[k] (iterDual hS (iterDual hS X 1) (-1)).carrier :=
  Module.Dual.eval k X.carrier

/-- Property: the evaluation map of `X` into `(X^(-1∨))^(1∨)` commutes with the actions of
`H`. -/
theorem evalLeftRight_ρ (h : H) (x : X.carrier) :
    evalLeftRight hS X (X.ρ h x) =
      (iterDual hS (iterDual hS X (-1)) 1).ρ h (evalLeftRight hS X x) :=
  eval_rightDual_leftDual hS X h x

/-- Property: the evaluation map of `X` into `(X^(1∨))^(-1∨)` commutes with the actions of
`H`. -/
theorem evalRightLeft_ρ (h : H) (x : X.carrier) :
    evalRightLeft hS X (X.ρ h x) =
      (iterDual hS (iterDual hS X 1) (-1)).ρ h (evalRightLeft hS X x) :=
  eval_leftDual_rightDual hS X h x

/-- The evaluation map of a vector space into its double dual is bijective only if the
space is finite-dimensional (the dual of a space of infinite dimension has larger dimension). -/
theorem finite_of_bijective_eval {V : Type (max u w)} [AddCommGroup V] [Module k V]
    (hb : Function.Bijective (Module.Dual.eval k V)) : Module.Finite k V := by
  by_contra hfin
  have h0 : Cardinal.aleph0 ≤ Module.rank k V := by
    by_contra hlt
    exact hfin (Module.rank_lt_aleph0_iff.1 (not_le.1 hlt))
  have h1 := lift_rank_lt_rank_dual h0
  rw [Cardinal.lift_id'] at h1
  have h2 := lift_rank_lt_rank_dual (h0.trans h1.le)
  rw [Cardinal.lift_id'] at h2
  exact (h1.trans h2).ne (LinearEquiv.rank_eq (LinearEquiv.ofBijective _ hb))

/-- Property (the identification exists exactly in finite dimension): the evaluation map of
`X` into `(X^(-1∨))^(1∨) = (∨X)^∨` is bijective if and only if `X` is finite-dimensional. -/
theorem bijective_evalLeftRight_iff :
    Function.Bijective (evalLeftRight hS X) ↔ Module.Finite k X.carrier :=
  ⟨fun hb => finite_of_bijective_eval.{u, w} hb, fun _ => eval_bijective X⟩

/-- Property: the evaluation map of `X` into `(X^(1∨))^(-1∨) = ∨(X^∨)` is bijective if and only
if `X` is finite-dimensional. -/
theorem bijective_evalRightLeft_iff :
    Function.Bijective (evalRightLeft hS X) ↔ Module.Finite k X.carrier :=
  ⟨fun hb => finite_of_bijective_eval.{u, w} hb, fun _ => eval_bijective X⟩

end General

section Examples

/-- The trivial module: the field `k`, on which `h` acts by the scalar `ε(h)`. -/
def trivialModule (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] :
    HModule.{u, v, u} k H :=
  HModule.of k ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H))

/-- The transpose of a scalar operator on `k` is the same scalar. -/
theorem dualMap_smul_one {k : Type u} [Field k] (c : k) :
    (c • (1 : Module.End k k)).dualMap = c • (1 : Module.End k (Module.Dual k k)) :=
  LinearMap.ext fun ξ => LinearMap.ext fun x => by
    show ξ (c • x) = c • ξ x
    rw [map_smul]

/-- Example: both duals of the trivial module are trivial: `h` acts on the functionals by the
scalar `ε(h)`. -/
theorem dual_trivialModule {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (h : H) :
    (leftDual (trivialModule k H)).ρ h =
        Coalgebra.counit (R := k) h • (1 : Module.End k (Module.Dual k k)) ∧
      (rightDual hS (trivialModule k H)).ρ h =
        Coalgebra.counit (R := k) h • (1 : Module.End k (Module.Dual k k)) := by
  have hρ : ∀ b : H, (trivialModule k H).ρ b =
      Coalgebra.counit (R := k) b • (1 : Module.End k k) := fun b =>
    LinearMap.ext fun x => by
      show Coalgebra.counit (R := k) b • x = Coalgebra.counit (R := k) b • x
      rfl
  constructor
  · show ((trivialModule k H).ρ (antipode k h)).dualMap = _
    rw [hρ, counit_antipode]
    exact dualMap_smul_one _
  · have h2 := rightDual_ρ_antipode hS (trivialModule k H) (antipodeInv hS h)
    rw [antipode_antipodeInv] at h2
    rw [h2, hρ, ← counit_antipode (R := k) (antipodeInv hS h), antipode_antipodeInv]
    exact dualMap_smul_one _

/-- The antipode of Sweedler's four-dimensional Hopf algebra is bijective: its fourth power is
the identity. -/
theorem bijective_antipode_sweedler :
    Function.Bijective (antipode ℚ : Hopf.Sweedler ℚ →ₗ[ℚ] Hopf.Sweedler ℚ) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun a => antipode ℚ (antipode ℚ (antipode ℚ a)),
      fun a => Hopf.Sweedler.antipode_pow_four a, fun a => Hopf.Sweedler.antipode_pow_four a⟩

/-- The two-dimensional module of Sweedler's Hopf algebra over `ℚ`: `g` acts by `diag(1, -1)` and
`x` by the elementary matrix `E₁₂`. -/
def sweedlerModule : HModule.{0, 0, 0} ℚ (Hopf.Sweedler ℚ) :=
  HModule.of (Fin 2 → ℚ) Hopf.Sweedler.rep

/-- `g * x` acts on `ℚ²` by an operator with nonzero transpose. -/
theorem dualMap_rep_gx_ne_zero :
    (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h (LinearMap.proj 0)) (Pi.single 1 1)
  rw [LinearMap.dualMap_apply, Hopf.Sweedler.rep_apply] at h1
  simp [Hopf.Sweedler.repMatrix_apply, Hopf.Sweedler.gx] at h1

/-- The transpose of the opposite operator. -/
theorem dualMap_neg (f : Module.End ℚ (Fin 2 → ℚ)) : (-f).dualMap = -f.dualMap :=
  LinearMap.ext fun ξ => LinearMap.ext fun v => by
    simp [LinearMap.dualMap_apply]

/-- Value: on the left dual of the module of Sweedler's algebra `x` acts by the transpose of the
action of `γ(x) = g * x`; on the right dual it acts by the transpose of the action of
`γ⁻¹(x) = -(g * x)`.  The two actions differ. -/
theorem dual_sweedlerModule :
    (leftDual sweedlerModule).ρ Hopf.Sweedler.x =
        (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap ∧
      (rightDual bijective_antipode_sweedler sweedlerModule).ρ Hopf.Sweedler.x =
        -(Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap ∧
      (rightDual bijective_antipode_sweedler sweedlerModule).ρ Hopf.Sweedler.x ≠
        (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap := by
  have h1 : (leftDual sweedlerModule).ρ Hopf.Sweedler.x =
      (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap := by
    rw [leftDual_ρ, Hopf.Sweedler.antipode_x]
    rfl
  have h2 : (rightDual bijective_antipode_sweedler sweedlerModule).ρ Hopf.Sweedler.x =
      -(Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap := by
    have h := rightDual_ρ_antipode bijective_antipode_sweedler sweedlerModule
      (-(Hopf.Sweedler.gx : Hopf.Sweedler ℚ))
    rw [map_neg, Hopf.Sweedler.antipode_gx, neg_neg] at h
    rw [h]
    show (Hopf.Sweedler.rep (-(Hopf.Sweedler.gx : Hopf.Sweedler ℚ))).dualMap = _
    rw [map_neg]
    exact dualMap_neg _
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h2] at h
  have h3 : (2 : ℚ) • (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact dualMap_rep_gx_ne_zero ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- Example: the iterated duals `k^(1∨)` and `k^(-1∨)` of the trivial module are trivial: an
element `h` acts on the functionals by the scalar `ε(h)`. -/
theorem iterDual_trivialModule {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) (h : H) :
    (iterDual hS (trivialModule k H) 1).ρ h =
        Coalgebra.counit (R := k) h • (1 : Module.End k (Module.Dual k k)) ∧
      (iterDual hS (trivialModule k H) (-1)).ρ h =
        Coalgebra.counit (R := k) h • (1 : Module.End k (Module.Dual k k)) :=
  ⟨(dual_trivialModule hS h).2, (dual_trivialModule hS h).1⟩

/-- Example (an antipode of order four): for the two-dimensional module `X` of Sweedler's Hopf
algebra, `x` acts on `X^(-1∨)` by the transpose of the action of `γ(x) = g * x` and on `X^(1∨)`
by the transpose of the action of `γ⁻¹(x) = -(g * x)`; so `X^(1∨)` and `X^(-1∨)` are two
different module structures on the same space of functionals. -/
theorem iterDual_sweedlerModule :
    (iterDual bijective_antipode_sweedler sweedlerModule (-1)).ρ Hopf.Sweedler.x =
        (Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap ∧
      (iterDual bijective_antipode_sweedler sweedlerModule 1).ρ Hopf.Sweedler.x =
        -(Hopf.Sweedler.rep (Hopf.Sweedler.gx : Hopf.Sweedler ℚ)).dualMap ∧
      iterDual bijective_antipode_sweedler sweedlerModule 1 ≠
        iterDual bijective_antipode_sweedler sweedlerModule (-1) := by
  refine ⟨dual_sweedlerModule.1, dual_sweedlerModule.2.1, fun h => dual_sweedlerModule.2.2 ?_⟩
  rw [← dual_sweedlerModule.1]
  exact congrFun (congrArg DFunLike.coe (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) Hopf.Sweedler.x

/-- The antipode `g ↦ g⁻¹` of a group algebra is an involution, hence bijective. -/
theorem bijective_antipode_monoidAlgebra (k : Type u) (G : Type v) [Field k] [Group G] :
    Function.Bijective (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) := by
  have hcomp : (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) ∘ₗ antipode k =
      LinearMap.id := by
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, MonoidAlgebra.antipode_single,
      inv_inv, LinearMap.id_apply, CommSemiring.antipode_eq_id]
  have hinv : Function.Involutive (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) :=
    fun x => LinearMap.congr_fun hcomp x
  exact hinv.bijective

/-- Example (a group algebra, whose antipode `g ↦ g⁻¹` is an involution): on `X^(1∨)` and on
`X^(-1∨)` a group element `g` acts by the transpose of the action of `g⁻¹` on `X`; both are the
contragredient representation. -/
theorem iterDual_monoidAlgebra {k : Type u} {G : Type v} [Field k] [Group G]
    (X : HModule.{u, max u v, w} k (MonoidAlgebra k G)) (g : G) :
    (iterDual (bijective_antipode_monoidAlgebra k G) X 1).ρ (MonoidAlgebra.single g 1) =
        (X.ρ (MonoidAlgebra.single g⁻¹ 1)).dualMap ∧
      (iterDual (bijective_antipode_monoidAlgebra k G) X (-1)).ρ (MonoidAlgebra.single g 1) =
        (X.ρ (MonoidAlgebra.single g⁻¹ 1)).dualMap := by
  have h1 : ∀ a : G, antipode k (MonoidAlgebra.single a (1 : k)) =
      MonoidAlgebra.single a⁻¹ (1 : k) := fun a => by
    rw [MonoidAlgebra.antipode_single, antipode_one]
  refine ⟨?_, ?_⟩
  · have h := rightDual_ρ_antipode (bijective_antipode_monoidAlgebra k G) X
      (MonoidAlgebra.single g⁻¹ 1)
    rwa [h1, inv_inv] at h
  · show (X.ρ (antipode k (MonoidAlgebra.single g 1))).dualMap = _
    rw [h1]

end Examples

section Link

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (antipode k : H →ₗ[k] H))

/-- A finite-dimensional representation, as a module. -/
def ofFDRep (X : FDRep k H) : HModule.{u, v, u} k H :=
  HModule.of X.carrier X.ρ

end Link

end HopfAlgebra.HModule.IteratedDualSanity

end
