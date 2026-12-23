import Canon.Other.Proofs.QuantumInvariant.Hennings.BeadCalculus
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Beads of a braid word

The beads that a word of crossings puts on strands with names, as an element of a tensor power of
the Hopf algebra. The names of the positions are given before the first letter; each letter puts
the two legs of its crossing element on the strands in its two positions, later beads to the left
of earlier ones, and exchanges their names. The left position gets the first leg of `R` at a
positive letter and the second leg of `R⁻¹` at a negative one.

## Main definitions

* `Canon.BraidBeads.legs`: two legs on two strands.
* `Canon.BraidBeads.strandBeads`: the beads of a word.
* `Canon.BraidBeads.endNames`: the names of the positions after a word.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BraidBeads

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
  {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

variable (k) in
/-- A bead on one strand. -/
abbrev single (p : ι) : H →ₐ[k] ⨂[k] _ : ι, H :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => H) p

variable (k) in
/-- The two legs of `z` on the strands `p` and `q`. -/
def legs (p q : ι) : H ⊗[k] H →ₗ[k] ⨂[k] _ : ι, H :=
  LinearMap.mul' k (⨂[k] _ : ι, H) ∘ₗ
    TensorProduct.map (single k p).toLinearMap (single k q).toLinearMap

@[simp]
theorem legs_tmul (p q : ι) (a b : H) :
    legs k p q (a ⊗ₜ[k] b) = single k p a * single k q b := by
  simp [legs]

/-- Beads on different strands commute. -/
theorem commute_single {p q : ι} (h : p ≠ q) (a b : H) :
    Commute (single k p a)
      (single k q b) :=
  Commute.tprod (Pi.mulSingle_commute (f := fun _ : ι => H) h a b)

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The names of the positions after a word of crossings. -/
def endNames {α : Type*} : List (ℕ × Bool) → (ℕ → α) → ℕ → α
  | [], ν => ν
  | a :: w, ν => endNames w (ν ∘ Equiv.swap a.1 (a.1 + 1))

@[simp] theorem endNames_nil {α : Type*} (ν : ℕ → α) : endNames [] ν = ν := rfl

theorem endNames_append {α : Type*} : ∀ (u w : List (ℕ × Bool)) (ν : ℕ → α),
    endNames (u ++ w) ν = endNames w (endNames u ν)
  | [], _, _ => rfl
  | _ :: u, w, _ => endNames_append u w _

/-- The beads of one letter on the strands in its left and right positions. -/
def letterBeads (o : Bool) (p q : ι) : ⨂[k] _ : ι, H :=
  if o then legs k p q (BeadCalculus.crossingElement hv o)
  else legs k q p (BeadCalculus.crossingElement hv o)

/-- The beads of a word of crossings, later ones to the left. -/
def strandBeads : List (ℕ × Bool) → (ℕ → ι) → ⨂[k] _ : ι, H
  | [], _ => 1
  | a :: w, ν => strandBeads w (ν ∘ Equiv.swap a.1 (a.1 + 1)) *
      letterBeads hv a.2 (ν a.1) (ν (a.1 + 1))

@[simp] theorem strandBeads_nil (ν : ℕ → ι) : strandBeads hv [] ν = 1 := rfl

theorem strandBeads_append : ∀ (u w : List (ℕ × Bool)) (ν : ℕ → ι),
    strandBeads hv (u ++ w) ν = strandBeads hv w (endNames u ν) * strandBeads hv u ν
  | [], _, _ => by simp
  | a :: u, w, ν => by
    simp [strandBeads, endNames, strandBeads_append u w, mul_assoc]

/-- The algebra map that renames the strands. -/
def rename (e : ι ≃ κ) : (⨂[k] _ : ι, H) →ₐ[k] ⨂[k] _ : κ, H :=
  AlgHom.ofLinearMap (PiTensorProduct.reindex k (fun _ : ι => H) e).toLinearMap
    (by
      show PiTensorProduct.reindex k (fun _ : ι => H) e (PiTensorProduct.tprod k 1) = _
      simp only [PiTensorProduct.reindex_tprod, PiTensorProduct.one_def]
      rfl)
    fun x y => by
      refine LinearMap.map_mul_iff _ |>.mpr ?_ x y
      ext f g
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.mul_apply', LinearEquiv.coe_coe,
        PiTensorProduct.tprod_mul_tprod, PiTensorProduct.reindex_tprod]
      rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem rename_tprod (e : ι ≃ κ) (f : ι → H) :
    rename e (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k (f ∘ e.symm) := by
  simp [rename]
  rfl

theorem rename_single (e : ι ≃ κ) (p : ι) (a : H) :
    rename e (single k p a) = single k (e p) a := by
  simp only [PiTensorProduct.singleAlgHom_apply, rename_tprod]
  congr 1
  funext x
  simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, Equiv.symm_apply_eq]

theorem rename_legs (e : ι ≃ κ) (p q : ι) (z : H ⊗[k] H) :
    rename e (legs k p q z) = legs k (e p) (e q) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [legs_tmul, map_mul, rename_single]
  | add x y hx hy => simp [hx, hy]

/-- Renaming the strands renames their beads. -/
theorem rename_strandBeads (e : ι ≃ κ) : ∀ (w : List (ℕ × Bool)) (ν : ℕ → ι),
    rename e (strandBeads hv w ν) = strandBeads hv w (e ∘ ν)
  | [], _ => map_one _
  | (i, o) :: w, ν => by
    rw [strandBeads, map_mul, rename_strandBeads e w]
    cases o <;> simp [strandBeads, letterBeads, rename_legs] <;> rfl

end Canon.BraidBeads

end
