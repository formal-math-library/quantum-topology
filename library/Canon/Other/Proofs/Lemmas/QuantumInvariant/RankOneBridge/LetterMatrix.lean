import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.CrossingEntry
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Letters of a braid on coloured labels

Each position of a braid carries a label: a colour and a divided lowering in it. The matrix of a
letter on such labels is that of a pair of positions put in place, the two signs of a letter are
inverse to one another, and as an endomorphism of a tensor power it is the `pairMap` of the map of
the pair.

## Main results

* `Canon.RankOneBridge.pairMatrix_mul_pairMatrix`
* `Canon.RankOneBridge.toMatrix_pairMap_toLin`
-/

noncomputable section

open Finset Module TensorProduct
open scoped Matrix

namespace Canon.RankOneBridge

variable {J : Type*} [DecidableEq J] (g : J → ℕ)

/-- A colour and a number of divided lowerings from its highest weight. -/
abbrev Label : Type _ := Σ j : J, Fin (g j + 1)

variable {R S : Type*} [CommRing R] [CommRing S] (A : Rˣ)

/-- The entry of a crossing on coloured labels: each strand keeps its colour. -/
def colouredEntry (pos : Bool) (u l u' l' : Label g) : R :=
  if u.1 = u'.1 ∧ l.1 = l'.1 then crossingEntry A pos (g u.1) (g l.1) u.2 l.2 u'.2 l'.2 else 0

/-- The entries of a letter on the labels of its two positions, left first, from the top to the
bottom. -/
def pairMatrix (pos : Bool) : Matrix (Label g × Label g) (Label g × Label g) R :=
  Matrix.of fun x y =>
    if pos then colouredEntry g A pos x.2 x.1 y.1 y.2 else colouredEntry g A pos x.1 x.2 y.2 y.1

theorem map_colouredEntry (φ : R →+* S) (pos : Bool) (u l u' l' : Label g) :
    φ (colouredEntry g A pos u l u' l') =
      colouredEntry g (Units.map φ.toMonoidHom A) pos u l u' l' := by
  rw [colouredEntry, colouredEntry, apply_ite φ, map_crossingEntry, map_zero]

variable {n : ℕ}

open MelvinMorton in
/-- The matrix of a letter is that of its two positions, put in place. -/
theorem letterMatrix_colouredEntry (a : Fin (n - 1) × Bool) (s t : Fin n → Label g) :
    letterMatrix (colouredEntry g A) a s t =
      if ∀ p, p ≠ BraidGroup.left a.1 → p ≠ BraidGroup.right a.1 → t p = s p then
        pairMatrix g A a.2 (s (BraidGroup.left a.1), s (BraidGroup.right a.1))
          (t (BraidGroup.left a.1), t (BraidGroup.right a.1))
      else 0 := rfl

variable [Fintype J]

/-- The two signs of a letter are inverse to one another. -/
theorem pairMatrix_mul_pairMatrix {K : Type*} [Field K] [CharZero K] (A : Kˣ) :
    pairMatrix g A true * pairMatrix g A false = 1 := by
  ext ⟨⟨jl, l⟩, ⟨ju, u⟩⟩ ⟨⟨jz', z'⟩, ⟨jz, z⟩⟩
  simp only [Matrix.mul_apply, pairMatrix, Matrix.of_apply, if_true, Bool.false_eq_true, if_false,
    colouredEntry, Fintype.sum_prod_type, Fintype.sum_sigma]
  rw [sum_eq_single ju]
  rotate_left
  · intro j _ hj
    refine sum_eq_zero fun a _ => sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_
    rw [if_neg (fun h => hj h.1.symm), zero_mul]
  · simp
  rw [sum_congr rfl fun a _ => sum_eq_single jl
    (fun i _ hi => sum_eq_zero fun b _ => by rw [if_neg (fun h => hi h.2.symm), zero_mul])
    (by simp)]
  by_cases hc : ju = jz ∧ jl = jz'
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [and_self, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b : Fin (g jl + 1),
      crossingEntry A true (g ju) (g jl) u l a b * crossingEntry A false (g ju) (g jl) a b z z'),
      sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (fun b =>
        crossingEntry A true (g ju) (g jl) u l a b * crossingEntry A false (g ju)
            (g jl) a b z z') _,
      sum_crossingEntry_true_mul_false A (Nat.lt_succ_iff.1 l.isLt) (Nat.lt_succ_iff.1 z.isLt),
      Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    simp [Prod.ext_iff, Fin.ext_iff, and_comm, eq_comm]
  · rw [sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [if_neg hc, mul_zero],
      Matrix.one_apply_ne]
    rintro h
    simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
    exact hc ⟨h.2.1, h.1.1⟩

section Places

variable {k M ι : Type*} [CommRing k] [AddCommGroup M] [Module k M] [Fintype ι] [DecidableEq ι]

/-- In the basis of tuples a map on two places has the matrix of the pair, put in place. -/
theorem toMatrix_pairMap_toLin (b : Basis ι k M) (P : Matrix (ι × ι) (ι × ι) k) {l r : Fin n}
    (h : l ≠ r) (s t : Fin n → ι) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ => b) (Basis.piTensorProduct fun _ => b)
        (pairMap (Matrix.toLin (b.tensorProduct b) (b.tensorProduct b) P) h) s t =
      if ∀ p, p ≠ l → p ≠ r → t p = s p then P (s l, s r) (t l, t r) else 0 := by
  set B := Basis.piTensorProduct fun _ : Fin n => b
  have hB : ∀ u, B u = PiTensorProduct.tprod k fun p => b (u p) :=
    fun u => Basis.piTensorProduct_apply _ u
  have hupd : ∀ y : ι × ι, PiTensorProduct.tprod k
      (Function.update (Function.update (fun p => b (t p)) l (b y.1)) r (b y.2)) =
        B (Function.update (Function.update t l y.1) r y.2) := fun y => by
    rw [hB]
    congr 1
    funext p
    simp only [Function.update_apply]
    split_ifs <;> rfl
  rw [LinearMap.toMatrix_apply, hB, pairMap_tprod, ← Basis.tensorProduct_apply, Matrix.toLin_self,
    map_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Basis.tensorProduct_apply', insertPair_tmul, hupd, Finsupp.smul_apply,
    Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hoff
  · rw [sum_eq_single (s l, s r)]
    · rw [if_pos]
      funext p
      rcases eq_or_ne p r with rfl | hr
      · simp
      rcases eq_or_ne p l with rfl | hl
      · simp [hr]
      · simp [hr, hl, hoff p hl hr]
    · intro y _ hy
      rw [if_neg]
      intro e
      refine hy (Prod.ext ?_ ?_)
      · simpa [h] using congrFun e l
      · simpa using congrFun e r
    · simp
  · refine sum_eq_zero fun y _ => if_neg fun e => hoff fun p hl hr => ?_
    simpa [hl, hr] using congrFun e p

end Places

end Canon.RankOneBridge

end
