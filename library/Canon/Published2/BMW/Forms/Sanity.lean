/-
Tests for the isomorphism between the two forms of the Birman–Wenzl–Murakami algebra.
-/
import Canon.Published2.BMW.Forms
import Canon.BMW.Braid
import Canon.BMW.Tower
import Canon.Lemmas.BMW.MinusTower
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the two forms of the Birman–Wenzl–Murakami algebra

The values on the generators and on braids, and the towers of the algebras.
-/

namespace Published2.BMW.FormsSanity

variable {R : Type*} [CommRing R] (a z : Rˣ) {j : Rˣ} (hj : j ^ 2 = -1) {n : ℕ}

/-- Value. The crossing `g i` goes to `j g i`. -/
theorem toBirmanWenzl_g (i : Fin (n - 1)) :
    toBirmanWenzl a z hj n
        (BWMAlgebra.g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i) =
      (j : R) • (BMWAlgebraB.g a z i : BMWAlgebraB R a z n) :=
  BWMAlgebra.lift_g _ i

/-- Value. The generator `e i` goes to `-e i`. -/
theorem toBirmanWenzl_e (i : Fin (n - 1)) :
    toBirmanWenzl a z hj n
        (BWMAlgebra.e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i) =
      -BMWAlgebraB.e a z i :=
  BWMAlgebra.lift_e _ i

/-- Value. The inverse isomorphism takes `g i` to `-j g i`, and `e i` to `-e i`. -/
theorem toBirmanWenzl_symm (i : Fin (n - 1)) :
    (toBirmanWenzl a z hj n).symm (BMWAlgebraB.g a z i) =
        -(j : R) • (BWMAlgebra.g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i :
          BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n) ∧
      (toBirmanWenzl a z hj n).symm (BMWAlgebraB.e a z i) =
        -BWMAlgebra.e (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i := by
  have hjj : -(j : R) * j = 1 := by
    rw [neg_mul, ← sq, ← Units.val_pow_eq_pow_val, hj, Units.val_neg, Units.val_one, neg_neg]
  constructor
  · rw [AlgEquiv.symm_apply_eq, map_smul, toBirmanWenzl_g, smul_smul, hjj, one_smul]
  · rw [AlgEquiv.symm_apply_eq, map_neg, toBirmanWenzl_e, neg_neg]

/-- Property. An algebra map that takes each crossing `g i` to `j g i` is the isomorphism. -/
theorem eq_toBirmanWenzl
    (f : BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n →ₐ[R]
      BMWAlgebraB R a z n)
    (h : ∀ i : Fin (n - 1),
      f (BWMAlgebra.g (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) i) =
      (j : R) • (BMWAlgebraB.g a z i : BMWAlgebraB R a z n)) (x) :
    f x = toBirmanWenzl a z hj n x := by
  let F := (toBirmanWenzl a z hj n).toAlgHom
  have hg := fun i => (h i).trans (toBirmanWenzl_g a z hj i).symm
  have key : f = F := BWMAlgebra.algHom_ext hg fun i => by
    have hs := (BWMAlgebra.relations (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R)
      (n := n)).skein i
    have hu : Units.map f.toRingHom.toMonoidHom (BWMAlgebra.g _ _ _ i) =
        Units.map F.toRingHom.toMonoidHom (BWMAlgebra.g _ _ _ i) := Units.ext (hg i)
    have hf := congrArg f hs
    have hF := congrArg F hs
    rw [map_sub, map_smul, map_sub, map_one] at hf hF
    have := hf.symm.trans ((congrArg₂ (· - ·) (hg i)
      (congrArg (fun u : (BMWAlgebraB R a z n)ˣ => (u⁻¹).val) hu)).trans hF)
    exact sub_left_injective ((j⁻¹ * z).isUnit.smul_left_cancel.1 this)
  exact DFunLike.congr_fun key x

/-- Property. A braid with exponent sum `w` in the first algebra goes to `j ^ w` times the same
braid in the second one. -/
theorem toBirmanWenzl_ofBraid (b : Braid.BraidGroup n) :
    toBirmanWenzl a z hj n
        (BWMAlgebra.ofBraid (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) n b) =
      ((j ^ (Braid.BraidGroup.exponentSum n b).toAdd : Rˣ) : R) •
        (BMWAlgebraB.ofBraid a z n b : BMWAlgebraB R a z n) := by
  let c : Rˣ →* (BMWAlgebraB R a z n)ˣ := Units.map (algebraMap R (BMWAlgebraB R a z n))
  let ψ : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ :=
    .mk' (fun b => c (j ^ (Braid.BraidGroup.exponentSum n b).toAdd) * BMWAlgebraB.ofBraid a z n b)
      fun b b' => by
        have hc : Commute (BMWAlgebraB.ofBraid a z n b)
            (c (j ^ (Braid.BraidGroup.exponentSum n b').toAdd)) :=
          Units.ext (Algebra.commutes _ _).symm
        rw [Braid.BraidGroup.toAdd_exponentSum_mul, zpow_add, map_mul, map_mul, mul_assoc,
          mul_assoc, ← mul_assoc (BMWAlgebraB.ofBraid a z n b), hc.eq, mul_assoc]
  have h : (Units.map (toBirmanWenzl a z hj n).toAlgHom.toRingHom.toMonoidHom).comp
      (BWMAlgebra.ofBraid _ _ _ n) = ψ := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    show toBirmanWenzl a z hj n (BWMAlgebra.ofBraid _ _ _ n (Braid.BraidGroup.σ i)).val =
      algebraMap R _ (j ^ (Braid.BraidGroup.exponentSum n (.σ i)).toAdd : Rˣ) *
        BMWAlgebraB.ofBraid a z n (.σ i)
    rw [Braid.BraidGroup.toAdd_exponentSum_σ, zpow_one, ← Algebra.smul_def, BWMAlgebra.ofBraid,
      BMWAlgebraB.ofBraid, Braid.BraidGroup.lift_σ, Braid.BraidGroup.lift_σ, toBirmanWenzl_g]
  refine (congrArg (fun f : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ => (f b).1) h).trans ?_
  exact (Algebra.smul_def _ _).symm

/-- Property. The isomorphisms respect the standard maps of the two towers. -/
theorem toBirmanWenzl_incl {m : ℕ} (h : m ≤ n)
    (x : BWMAlgebra R (j⁻¹ * a) (-BMWAlgebraB.delta a z) ((j⁻¹ * z : Rˣ) : R) m) :
    toBirmanWenzl a z hj n (BWMAlgebra.incl _ _ _ h x) =
      BMWAlgebraB.incl a z h (toBirmanWenzl a z hj m x) := by
  have key : (toBirmanWenzl a z hj n).toAlgHom.comp (BWMAlgebra.incl _ _ _ h) =
      (BMWAlgebraB.incl a z h).comp (toBirmanWenzl a z hj m).toAlgHom :=
    BWMAlgebra.algHom_ext
      (fun i => by
        show toBirmanWenzl a z hj n (BWMAlgebra.incl _ _ _ h (BWMAlgebra.g _ _ _ i).val) =
          BMWAlgebraB.incl a z h (toBirmanWenzl a z hj m (BWMAlgebra.g _ _ _ i).val)
        rw [BWMAlgebra.incl_g, toBirmanWenzl_g, toBirmanWenzl_g, map_smul, BMWAlgebraB.incl,
          BMWAlgebraB.lift_g])
      (fun i => by
        show toBirmanWenzl a z hj n (BWMAlgebra.incl _ _ _ h (BWMAlgebra.e _ _ _ i)) =
          BMWAlgebraB.incl a z h (toBirmanWenzl a z hj m (BWMAlgebra.e _ _ _ i))
        rw [BWMAlgebra.incl_e, toBirmanWenzl_e, toBirmanWenzl_e, map_neg, BMWAlgebraB.incl,
          BMWAlgebraB.lift_e])
  exact DFunLike.congr_fun key x

/-- Example. Over the integers modulo `5` the square of `2` is `-1`. On three strands, for the
parameters `a = 1` and `z = 2`, the crossing `g 0` goes to `2 g 0`, which is not `2 g 1`. -/
theorem three_strands (u : (ZMod 5)ˣ) (hu : u.val = 2) (hu' : u ^ 2 = -1) :
    toBirmanWenzl 1 u hu' 3 (BWMAlgebra.g _ _ _ 0).val = (2 : ZMod 5) • (BMWAlgebraB.g 1 u 0).val ∧
      toBirmanWenzl 1 u hu' 3 (BWMAlgebra.g _ _ _ 0).val ≠
        (2 : ZMod 5) • (BMWAlgebraB.g 1 u 1).val := by
  have h0 : toBirmanWenzl 1 u hu' 3 (BWMAlgebra.g _ _ _ 0).val =
      (2 : ZMod 5) • (BMWAlgebraB.g 1 u 0).val := by
    rw [toBirmanWenzl_g, hu]
  refine ⟨h0, fun h => ?_⟩
  let G : Fin (3 - 1) → (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ :=
    ![⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩,
      ⟨!![1, 0; -1, 1], !![1, 0; 1, 1], by decide, by decide⟩]
  let f := BMWAlgebraB.lift 1 u G (fun _ => 0) (by rw [hu]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf := congrArg f (h0.symm.trans h)
  rw [map_smul, map_smul, BMWAlgebraB.lift_g, BMWAlgebraB.lift_g] at hf
  exact absurd hf (by decide)

end Published2.BMW.FormsSanity
