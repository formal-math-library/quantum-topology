/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed.Proofs.FiniteType
import Canon.Lemmas.StandardForms.ClusterType.Orientation
import Canon.Lemmas.StandardForms.ClusterType.Series

/-!
# Exchange types and Cartan–Killing types

The matrices of one exchange type that have Cartan counterparts of finite type have them of one
Cartan–Killing type, and one Cartan–Killing type comes from one exchange type.

## Main results

* `StandardForms.ClusterType.sameExchangeType_iff_sameCartanKillingType`: the classification of
  matrices of finite type up to mutation and renumbering.
-/

namespace StandardForms.ClusterType

open Cluster ClusterAlgebra Matrix

variable {ι κ μ : Type*}

/-- A matrix is of its own Cartan–Killing type. -/
theorem sameCartanKillingType_refl (A : Matrix ι ι ℤ) : A.SameCartanKillingType A :=
  ⟨Equiv.refl ι, by simp⟩

/-- Having the same Cartan–Killing type is symmetric. -/
theorem sameCartanKillingType_symm {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ}
    (h : A.SameCartanKillingType A') : A'.SameCartanKillingType A := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.symm, by ext i j; simp⟩

/-- Having the same Cartan–Killing type is transitive. -/
theorem sameCartanKillingType_trans {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ} {A'' : Matrix μ μ ℤ}
    (h : A.SameCartanKillingType A') (h' : A'.SameCartanKillingType A'') :
    A.SameCartanKillingType A'' := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := h'
  exact ⟨e.trans f, by ext i j; simp⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Being a Cartan matrix of finite type passes to every matrix of the same Cartan–Killing
type. -/
theorem isFiniteTypeCartan_of_sameCartanKillingType {A : Matrix ι ι ℤ} {A' : Matrix κ κ ℤ}
    (hA : A.IsFiniteTypeCartan) (h : A.SameCartanKillingType A') : A'.IsFiniteTypeCartan := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hA
  refine ⟨⟨fun i => by simpa using h1 (e.symm i),
    fun i j hij => by simpa using h2 (e.symm i) (e.symm j) (e.symm.injective.ne hij),
    fun i j => by simpa using h3 (e.symm i) (e.symm j)⟩, fun s => ?_⟩
  let f : s ≃ (s.map e.symm.toEmbedding : Finset ι) :=
    e.symm.subtypeEquiv fun i => by simp
  have hsub : (reindex e e A).submatrix (fun i : s => (i : κ)) (fun i : s => (i : κ)) =
      (A.submatrix (fun i : (s.map e.symm.toEmbedding : Finset ι) => (i : ι))
        (fun i : (s.map e.symm.toEmbedding : Finset ι) => (i : ι))).submatrix f f := by
    ext i j
    simp [f]
  rw [hsub, det_submatrix_equiv_self]
  exact h4 _

/-- Matrices of one exchange type with Cartan counterparts of finite type have counterparts of
one Cartan–Killing type. -/
theorem sameCartanKillingType_of_sameExchangeType {B : Matrix ι ι ℤ} {C : Matrix κ κ ℤ}
    (hB : B.IsSkewSymmetrizable) (h : SameExchangeType B C)
    (hfB : B.cartanCounterpart.IsFiniteTypeCartan) (hfC : C.cartanCounterpart.IsFiniteTypeCartan) :
    B.cartanCounterpart.SameCartanKillingType C.cartanCounterpart := by
  let := CoefficientSemifield.isDomain_groupRing (TropicalSemifield PEmpty.{1})
  obtain ⟨S, -, hS⟩ := exists_seed (P := TropicalSemifield PEmpty.{1}) (fun _ => 1) B hB
  subst hS
  obtain ⟨e, T, U, hT, hU, rfl⟩ := exists_transports_of_sameExchangeType S h
  have hST : S.B.cartanCounterpart.SameCartanKillingType T.B.cartanCounterpart :=
    ⟨e, by rw [← cartanCounterpart_reindex, hT.B_eq]⟩
  exact sameCartanKillingType_trans hST
    (sameCartanKillingType_of_reachable hU (isFiniteTypeCartan_of_sameCartanKillingType hfB hST)
      hfC)

/-- Matrices with Cartan counterparts of finite type have the same exchange type exactly when
the counterparts have the same Cartan–Killing type. -/
theorem sameExchangeType_iff_sameCartanKillingType {B : Matrix ι ι ℤ} {C : Matrix κ κ ℤ}
    (hB : B.IsSkewSymmetrizable) (hC : C.IsSkewSymmetrizable)
    (hfB : B.cartanCounterpart.IsFiniteTypeCartan) (hfC : C.cartanCounterpart.IsFiniteTypeCartan) :
    SameExchangeType B C ↔ B.cartanCounterpart.SameCartanKillingType C.cartanCounterpart :=
  ⟨fun h => sameCartanKillingType_of_sameExchangeType hB h hfB hfC,
    sameExchangeType_of_sameCartanKillingType hB hC hfB⟩

end StandardForms.ClusterType
