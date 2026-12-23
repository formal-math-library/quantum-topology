import Canon.RingTheory.NilHecke.PermutationElement
import Mathlib.GroupTheory.Perm.Sign


noncomputable section

open Equiv MvPolynomial

namespace NilHeckeAlgebra

theorem polynomialRep_partialOfPerm_and_demazureOfPerm_sign (R : Type*) [CommRing R] [IsDomain R]
    {n : ℕ} (w : Perm (Fin (n + 1))) :
    polynomialRep R n (partialOfPerm R w) = divDiffOfPerm R w ∧
      demazureOfPerm R w = (-1) ^ Perm.coxeterLength n w * divDiffOfPerm R w := by
  have hspec : Perm.IsReducedWord n (Perm.reducedWord n w) ∧
      ((Perm.reducedWord n w).map (Perm.coxeterGen n)).prod = w :=
    Perm.reducedWord_spec n w
  have hlen' : (Perm.reducedWord n w).length = Perm.coxeterLength n w := by
    have h1 := hspec.1
    unfold Perm.IsReducedWord at h1
    rw [hspec.2] at h1
    exact h1.symm
  have hsign (k : List (Fin n)) :
      (k.map (demazure R)).prod = (-1) ^ k.length * (k.map (divDiff R)).prod := by
    induction k with
    | nil => simp
    | cons a k ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, List.length_cons,
        ← mul_assoc, ((Commute.neg_one_right (demazure R a)).pow_right k.length).eq, mul_assoc,
        pow_succ, mul_assoc]
      congr 1
      refine LinearMap.ext fun P => ?_
      simp [divDiff, Module.End.mul_apply]
  have hrep : polynomialRep R n (partialOfPerm R w) = divDiffOfPerm R w := by
    rw [partialOfPerm, divDiffOfPerm, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, polynomialRep, u, RingQuot.liftAlgHom_mkAlgHom_apply, nilHeckeAction,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  refine ⟨hrep, ?_⟩
  rw [demazureOfPerm, hsign, hlen', divDiffOfPerm]

end NilHeckeAlgebra
