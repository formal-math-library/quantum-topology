/-
Charges given on the three types of each listed tetrahedron.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Edges
import Canon.Lemmas.SpineCalculus.Dilogarithm.TetAction

/-!
# Charges by types

A charge is alike on opposite edges, so in a listed tetrahedron it is a value on each of the three
types of pairs of edges.  The moves build charges from such values: they are charges modulo `N`
when the three values of each tetrahedron have sum `1` and the pairing with the edges gives the
totals `0` on the link and `2` off it.

## Main definitions

* `SpineCalculus.TetComplex.ofTypeCharge`: values on the edges from values on the types.

## Main results

* `SpineCalculus.TetComplex.isChargeMod_ofTypeCharge`: when they are charges.
* `SpineCalculus.TetComplex.IsChargeMod.sum_typeCharge`,
  `SpineCalculus.TetComplex.IsChargeMod.edgePairing_single`: charges by types.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {K : TetComplex} {ℓ : K.Tet → Equiv.Perm (Fin 4)} {N : ℕ}

variable (K) in
/-- The values on the edges of the tetrahedra of values on the three types. -/
def ofTypeCharge {A : Type*} (ℓ : K.Tet → Equiv.Perm (Fin 4)) (T : K.Tet → Fin 3 → A) (t : K.Tet)
    (a b : Fin 4) : A :=
  T t (pairIndex ((ℓ t).symm a) ((ℓ t).symm b))

/-- The values on the types are recovered. -/
theorem typeCharge_ofTypeCharge {A : Type*} (T : K.Tet → Fin 3 → A) :
    K.typeCharge ℓ (K.ofTypeCharge ℓ T) = T := by
  funext t i
  fin_cases i <;> simp [typeCharge, ofTypeCharge, pairIndex]

/-- Values on the types with sum `1` and the totals of a charge give a charge. -/
theorem isChargeMod_ofTypeCharge {T : K.Tet → Fin 3 → ZMod N}
    (hsum : ∀ t, T t 0 + T t 1 + T t 2 = 1)
    (htot : ∀ e, K.edgePairing ℓ T (fun x => if x = e then (1 : ZMod N) else 0) =
      if e ∈ K.link then 0 else 2) :
    K.IsChargeMod N (K.ofTypeCharge ℓ T) := by
  have h1 : ∀ a b : Fin 4, pairIndex b a = pairIndex a b := by decide
  have h2 : ∀ π : Equiv.Perm (Fin 4), pairIndex (π 0) (π 1) = pairIndex (π 2) (π 3) ∧
      Function.Injective
        ![pairIndex (π 0) (π 1), pairIndex (π 0) (π 2), pairIndex (π 0) (π 3)] := by
    decide
  have hsymm : ∀ t a b, a ≠ b → K.ofTypeCharge ℓ T t b a = K.ofTypeCharge ℓ T t a b :=
    fun t a b _ => by rw [ofTypeCharge, ofTypeCharge, h1]
  have hopp : ∀ (t : K.Tet) (τ : Equiv.Perm (Fin 4)),
      K.ofTypeCharge ℓ T t (τ 0) (τ 1) = K.ofTypeCharge ℓ T t (τ 2) (τ 3) := fun t τ =>
    congrArg (T t) (h2 (τ.trans (ℓ t).symm)).1
  refine ⟨hsymm, fun t τ => ⟨hopp t τ, ?_⟩, fun e => ?_⟩
  · have h := (h2 (τ.trans (ℓ t).symm)).2
    have e := h.bijective_of_finite.sum_comp (T t)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at e
    exact e.trans (hsum t)
  · rw [← edgePairing_single (ℓ := ℓ) _ hsymm hopp, typeCharge_ofTypeCharge, htot]

/-- The values of a charge on the types of a tetrahedron have sum `1`. -/
theorem IsChargeMod.sum_typeCharge {c : K.Tet → Fin 4 → Fin 4 → ZMod N} (hc : K.IsChargeMod N c)
    (t : K.Tet) :
    K.typeCharge ℓ c t 0 + K.typeCharge ℓ c t 1 + K.typeCharge ℓ c t 2 = 1 := by
  have h23 := (hc.2.1 t (ℓ t)).2
  have h03 := (hc.2.1 t (((Equiv.swap 2 3).trans (Equiv.swap 1 3)).trans (ℓ t))).1
  simp [Equiv.trans_apply, Equiv.swap_apply_def] at h03
  simp only [typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h23 - h03

/-- The pairing of a charge by types with the indicator of an edge is `0` on the link and `2` off
it. -/
theorem IsChargeMod.edgePairing_single {c : K.Tet → Fin 4 → Fin 4 → ZMod N}
    (hc : K.IsChargeMod N c) (e : K.Edge) :
    K.edgePairing ℓ (K.typeCharge ℓ c) (fun x => if x = e then (1 : ZMod N) else 0) =
      if e ∈ K.link then 0 else 2 := by
  rw [TetComplex.edgePairing_single c hc.1 (fun t τ => (hc.2.1 t τ).1), hc.2.2]

end SpineCalculus.TetComplex

end
