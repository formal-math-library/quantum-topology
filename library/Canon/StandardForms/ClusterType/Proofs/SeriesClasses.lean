/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StandardForms.ClusterType
import Canon.StandardForms.ClusterType.Proofs.FiniteSeries

/-!
# Strongly isomorphic series and the type of a series of finite type

Series are strongly isomorphic exactly when their matrices are of one exchange type, and a series
is of finite type exactly when this exchange type has a matrix with Cartan counterpart of finite
type; so the Cartan–Killing type gives a bijection on the classes of series of finite type.

## Main results

* `StandardForms.ClusterType.isStronglyIsomorphicSeries_iff`: strong isomorphism of series.
* `StandardForms.ClusterType.isFiniteTypeSeries_iff`: series of finite type.
* `StandardForms.ClusterType.exists_bijective_type`: the type is a bijection.
-/

namespace StandardForms.ClusterType

open Cluster ClusterAlgebra Cluster.FiniteType Matrix

attribute [local instance] CoefficientSemifield.isDomain_groupRing

universe u

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F]

/-- A seed is strongly isomorphic to every seed reached from a renumbering of it. -/
theorem isStronglyIsomorphic_of_transports {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι ≃ κ} {S : SemifieldSeed P F ι} {T U : SemifieldSeed P F κ}
    (hT : SemifieldSeed.Transports (AlgHom.id (MonoidAlgebra ℤ P) F) e S T)
    (hU : T.Reachable U) : IsStronglyIsomorphic S U := by
  refine ⟨AlgEquiv.refl, fun S₁ hS₁ => ?_⟩
  obtain ⟨V, hV, hSV⟩ := hT.exists_reachable hS₁
  refine ⟨V, hU.symm.trans hV, e.symm, funext fun i => ?_, funext fun i => ?_, hSV.B_eq.symm⟩
  · simpa using (hSV.x_eq (e.symm i)).symm
  · simpa using (hSV.y_eq (e.symm i)).symm

omit [Field F] [Algebra (MonoidAlgebra ℤ P) F] in
/-- The matrices of the exchange type of a skew-symmetrizable matrix are skew-symmetrizable. -/
theorem isSkewSymmetrizable_of_sameExchangeType {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {B : Matrix ι ι ℤ} {C : Matrix κ κ ℤ} (hB : B.IsSkewSymmetrizable)
    (h : SameExchangeType B C) : C.IsSkewSymmetrizable := by
  obtain ⟨e, h⟩ := h
  induction h with
  | refl =>
    obtain ⟨d, hd, hs⟩ := hB
    exact ⟨d ∘ e.symm, fun i => hd _, fun i j => hs _ _⟩
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    exact isSkewSymmetrizable_matrixMutation ih k

variable {n n' : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {B' : Matrix (Fin n') (Fin n') ℤ}

/-- The matrices reached from a matrix by mutations have its exchange type. -/
theorem sameExchangeType_of_reach {ι : Type*} [DecidableEq ι] {A A' : Matrix ι ι ℤ}
    (h : Quiv.Reach A A') : SameExchangeType A A' :=
  ⟨Equiv.refl _, h⟩

/-- Two series are strongly isomorphic exactly when their matrices are skew-symmetrizable and of
one exchange type. -/
theorem isStronglyIsomorphicSeries_iff {Q : Type u} [CoefficientSemifield Q] :
    IsStronglyIsomorphicSeries Q B B' ↔
      B.IsSkewSymmetrizable ∧ B'.IsSkewSymmetrizable ∧ SameExchangeType B B' := by
  constructor
  · rintro ⟨hB, hB', h, -⟩
    obtain ⟨S, -, hS⟩ := exists_seed (P := Q) (fun _ => 1) B hB
    subst hS
    obtain ⟨F', _, _, S', rfl, φ, hφ⟩ := h _ S rfl
    obtain ⟨T, hT, e, -, -, hTB⟩ := hφ S (SemifieldSeed.Reachable.refl S)
    refine ⟨hB, hB', e.symm, ?_⟩
    rw [show reindex e.symm e.symm S.B = T.B from hTB.symm]
    exact hT.reach_B.symm
  · rintro ⟨hB, hB', h⟩
    refine ⟨hB, hB', fun K _ _ S hS => ?_, fun K _ _ S hS => ?_⟩
    · obtain ⟨e, T, U, hT, hU, hUB⟩ := exists_transports_of_sameExchangeType S (hS ▸ h)
      exact ⟨K, _, _, U, hUB, isStronglyIsomorphic_of_transports hT hU⟩
    · obtain ⟨e, T, U, hT, hU, hUB⟩ := exists_transports_of_sameExchangeType S (hS ▸ h.symm)
      exact ⟨K, _, _, U, hUB, isStronglyIsomorphic_of_transports hT hU⟩

/-- A series is of finite type exactly when its matrix is skew-symmetrizable and of the exchange
type of a matrix with Cartan counterpart of finite type. -/
theorem isFiniteTypeSeries_iff :
    IsFiniteTypeSeries.{u} B ↔ B.IsSkewSymmetrizable ∧
      ∃ C : Matrix (Fin n) (Fin n) ℤ, C.IsSkewSymmetrizable ∧ SameExchangeType B C ∧
        C.cartanCounterpart.IsFiniteTypeCartan := by
  constructor
  · rintro ⟨Q, _, K, _, _, S, rfl, h⟩
    exact ⟨S.skewSymmetrizable, (isFiniteType_iff_exists_sameExchangeType S).1 h⟩
  · rintro ⟨hB, h⟩
    obtain ⟨S, -, hS⟩ := exists_seed (P := TropicalSemifield PEmpty.{u + 1}) (fun _ => 1) B hB
    subst hS
    exact ⟨_, _, _, _, _, S, rfl, (isFiniteType_iff_exists_sameExchangeType S).2 h⟩

/-- All members of a series of finite type are of finite type. -/
theorem isFiniteType_of_isFiniteTypeSeries (S : SemifieldSeed P F (Fin n))
    (h : IsFiniteTypeSeries.{u} S.B) : S.IsFiniteType :=
  (isFiniteType_iff_exists_sameExchangeType S).2 (isFiniteTypeSeries_iff.1 h).2

omit [Field F] [Algebra (MonoidAlgebra ℤ P) F] in
/-- Two Cartan matrices of finite type give the same type exactly when one is a renumbering of
the other. -/
theorem cartanKillingType_mk_eq_iff {C : Matrix (Fin n) (Fin n) ℤ}
    {C' : Matrix (Fin n') (Fin n') ℤ} {h : C.IsFiniteTypeCartan} {h' : C'.IsFiniteTypeCartan} :
    CartanKillingType.mk C h = CartanKillingType.mk C' h' ↔ C.SameCartanKillingType C' := by
  refine ⟨fun e => ?_, fun e => Quot.sound e⟩
  have hequiv : Equivalence fun A A' : Σ n, {C : Matrix (Fin n) (Fin n) ℤ // C.IsFiniteTypeCartan} =>
      A.2.1.SameCartanKillingType A'.2.1 :=
    ⟨fun _ => sameCartanKillingType_refl _, sameCartanKillingType_symm,
      sameCartanKillingType_trans⟩
  exact hequiv.eqvGen_iff.1 (Quot.eqvGen_exact e)

/-- Matrices with counterparts of finite type in exchange types of two matrices that agree have
counterparts of one type. -/
theorem sameCartanKillingType_of_sameExchangeType₂ {C : Matrix (Fin n) (Fin n) ℤ}
    {C' : Matrix (Fin n') (Fin n') ℤ} (hC : C.IsSkewSymmetrizable) (h : SameExchangeType B C)
    (h' : SameExchangeType B' C') (hBB' : SameExchangeType B B')
    (hf : C.cartanCounterpart.IsFiniteTypeCartan) (hf' : C'.cartanCounterpart.IsFiniteTypeCartan) :
    C.cartanCounterpart.SameCartanKillingType C'.cartanCounterpart :=
  sameCartanKillingType_of_sameExchangeType hC (h.symm.trans (hBB'.trans h')) hf hf'

/-- Sending a series to the type of its algebras is a bijection from the classes of series of
finite type onto the Cartan–Killing types. -/
theorem exists_bijective_type :
    ∃ type : FiniteTypeSeriesClass.{u} → CartanKillingType, Function.Bijective type ∧
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsFiniteTypeSeries.{u} B) (P : Type u)
        [CoefficientSemifield P] (F : Type u) [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S : SemifieldSeed P F (Fin n)), S.B = B →
        ∀ T, S.Reachable T → ∀ hT : T.B.cartanCounterpart.IsFiniteTypeCartan,
          type (FiniteTypeSeriesClass.mk B hB) =
            CartanKillingType.mk T.B.cartanCounterpart hT := by
  classical
  choose C hC using fun X : Σ n, {B : Matrix (Fin n) (Fin n) ℤ // IsFiniteTypeSeries.{u} B} =>
    (isFiniteTypeSeries_iff.1 X.2.2).2
  let f : FiniteTypeSeriesClass.{u} → CartanKillingType :=
    Quot.lift (fun X => CartanKillingType.mk (C X).cartanCounterpart (hC X).2.2) fun X Y hXY =>
      cartanKillingType_mk_eq_iff.2 (sameCartanKillingType_of_sameExchangeType₂ (hC X).1
        (hC X).2.1 (hC Y).2.1 (isStronglyIsomorphicSeries_iff.1 (hXY (TropicalSemifield PEmpty.{u + 1}))).2.2 (hC X).2.2 (hC Y).2.2)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X⟩ ⟨Y⟩ h
    refine Quot.sound fun Q _ => (isStronglyIsomorphicSeries_iff.2
      ⟨(isFiniteTypeSeries_iff.1 X.2.2).1, (isFiniteTypeSeries_iff.1 Y.2.2).1, ?_⟩)
    exact (hC X).2.1.trans (((sameExchangeType_iff_sameCartanKillingType (hC X).1 (hC Y).1
      (hC X).2.2 (hC Y).2.2).2 (cartanKillingType_mk_eq_iff.1 h)).trans (hC Y).2.1.symm)
  · rintro ⟨m, A, hA⟩
    obtain ⟨B, ⟨d, hd⟩, rfl⟩ := exists_symmetrizes_of_isFiniteTypeCartan hA
    have hB : IsFiniteTypeSeries.{u} B :=
      isFiniteTypeSeries_iff.2 ⟨⟨d, hd⟩, B, ⟨d, hd⟩, SameExchangeType.refl B, hA⟩
    exact ⟨FiniteTypeSeriesClass.mk B hB, cartanKillingType_mk_eq_iff.2
      (sameCartanKillingType_of_sameExchangeType₂ (hC ⟨m, B, hB⟩).1 (hC ⟨m, B, hB⟩).2.1
        (SameExchangeType.refl B) (SameExchangeType.refl B) (hC ⟨m, B, hB⟩).2.2 hA)⟩
  · intro m B hB Q _ K _ _ S hSB T hT hTf
    exact cartanKillingType_mk_eq_iff.2
      (sameCartanKillingType_of_sameExchangeType₂ (hC ⟨m, B, hB⟩).1 (hC ⟨m, B, hB⟩).2.1
        (sameExchangeType_of_reach hT.reach_B) (hSB ▸ SameExchangeType.refl S.B)
        (hC ⟨m, B, hB⟩).2.2 hTf)

end StandardForms.ClusterType
