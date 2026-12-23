import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Links3.Braid.CyclicProduct
import Canon.Published3.Braid.SphereHalfTwist
import Mathlib.Tactic

/-!
# Tests of the half twists of a sphere with cone points

Six cone points of order two; the relations of the braid group; the comparison with the Hurwitz
moves of a free product of cyclic groups; two and three cone points, where the full twist is
trivial, as it is on every sphere.
-/

namespace Published3.SphereHalfTwistSanity

open Quandle Seifert

variable {n k : ℕ}

/-- The half twist sends the tuple of the loops round the cone points to its Hurwitz move. -/
theorem halfTwist_coneLoop (i : Fin (n - 1)) (j : Fin n) :
    halfTwist i (coneLoop (fun _ => k) j) = hurwitzMove (Conj _) i (coneLoop fun _ => k) j :=
  sphereLift_coneLoop (p := fun _ => k) _ (hurwitzMove_pow i coneLoop_pow)
    ((prod_hurwitzMove i _).trans prod_coneLoop) j

/-- The homomorphism from the free product of cyclic groups of order `k` that sends the generators
to the loops round the cone points carries the Hurwitz moves to the half twists. -/
theorem halfTwist_lift (i : Fin (n - 1)) (x : CyclicProduct (Fin n) k) :
    halfTwist i (CyclicProduct.lift (coneLoop fun _ : Fin n => k) coneLoop_pow x) =
      CyclicProduct.lift (coneLoop fun _ : Fin n => k) coneLoop_pow
        (CyclicProduct.twist ⟨i, by omega⟩ ⟨i + 1, by omega⟩ x) := by
  set f : CyclicProduct (Fin n) k →* OrbifoldGroup true 0 fun _ : Fin n => k :=
    CyclicProduct.lift (coneLoop fun _ : Fin n => k) coneLoop_pow with hf
  refine DFunLike.congr_fun (f := (halfTwist i).toMonoidHom.comp f)
    (g := f.comp (CyclicProduct.twist _ _).toMonoidHom) (CyclicProduct.hom_ext fun j => ?_) x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, hf, CyclicProduct.lift_gen, halfTwist_coneLoop]
  rcases eq_or_ne j ⟨i, by omega⟩ with rfl | h₁
  · rw [hurwitzMove_left, CyclicProduct.twist_gen_left]
    simp
  rcases eq_or_ne j ⟨i + 1, by omega⟩ with rfl | h₂
  · rw [hurwitzMove_right, CyclicProduct.twist_gen_right, CyclicProduct.lift_gen]
  · rw [hurwitzMove_of_ne h₁ h₂, CyclicProduct.twist_gen_of_ne h₁ h₂, CyclicProduct.lift_gen]

/-- The half twists satisfy the relations of the braid group, so that it acts on the orbifold
fundamental group. -/
theorem exists_braidAction (n k : ℕ) :
    ∃ f : Braid.BraidGroup n →* MulAut (OrbifoldGroup true 0 fun _ : Fin n => k),
      ∀ i, f (Braid.BraidGroup.σ i) = halfTwist i := by
  have hext {f g : MulAut (OrbifoldGroup true 0 fun _ : Fin n => k)}
      (h : (fun j => f (coneLoop _ j)) = fun j => g (coneLoop _ j)) : f = g :=
    MulEquiv.toMonoidHom_injective (sphere_hom_ext (congrFun h))
  have h1 (f : MulAut (OrbifoldGroup true 0 fun _ : Fin n => k)) (i : Fin (n - 1)) :
      (fun j => (f * halfTwist i : MulAut _) (coneLoop _ j)) =
        hurwitzMove (Conj _) i fun j => f (coneLoop _ j) := by
    refine Eq.trans (funext fun j => ?_) (map_hurwitzMove f.toMonoidHom i _)
    rw [MulAut.mul_apply, halfTwist_coneLoop]
    rfl
  have h2 (i : Fin (n - 1)) : (fun j => halfTwist i (coneLoop (fun _ : Fin n => k) j)) =
      hurwitzMove (Conj _) i (coneLoop _) := funext (halfTwist_coneLoop i)
  refine ⟨Braid.BraidGroup.lift halfTwist (fun i j h => hext ?_) fun i j h => hext ?_,
    fun i => Braid.BraidGroup.lift_σ _ _ _ i⟩
  · rw [h1, h1, h2, h2]
    exact DFunLike.congr_fun (hurwitzMove_comm (Conj _) i j h).symm _
  · rw [h1, h1, h1, h1, h2, h2]
    exact DFunLike.congr_fun (hurwitzMove_braid (Conj _) i j h) _

/-- Six cone points of order two: the first half twist sends `a_0, a_1` to `a_0 a_1 a_0, a_0` and
fixes the other four loops. -/
theorem halfTwist_six :
    let a : Fin 6 → OrbifoldGroup true 0 (fun _ : Fin 6 => 2) := coneLoop _
    halfTwist 0 (a 0) = a 0 * a 1 * a 0 ∧ halfTwist 0 (a 1) = a 0 ∧ halfTwist 0 (a 2) = a 2 ∧
      halfTwist 0 (a 3) = a 3 ∧ halfTwist 0 (a 4) = a 4 ∧ halfTwist 0 (a 5) = a 5 := by
  intro a
  have h (j) : halfTwist 0 (a j) = hurwitzMove (Conj _) 0 a j := halfTwist_coneLoop 0 j
  have h0 : (a 0)⁻¹ = a 0 := inv_eq_of_mul_eq_one_left ((sq _).symm.trans (coneLoop_pow 0))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  · exact (hurwitzMove_left 0 a).trans (congrArg _ h0)
  · exact hurwitzMove_right 0 a
  all_goals exact hurwitzMove_of_ne (by decide) (by decide) a

/-- With six cone points of order two the square of a half twist is not trivial: it moves `a_1`. -/
theorem halfTwist_six_sq_ne :
    halfTwist 0 (halfTwist 0 (coneLoop (fun _ : Fin 6 => 2) 1)) ≠ coneLoop _ 1 := by
  obtain ⟨h0, h1, -⟩ := halfTwist_six
  rw [h1, h0]
  intro h
  have h' := congrArg (sphereLift (p := fun _ : Fin 6 => 2)
    (![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2, Equiv.swap 0 1, 1, 1] :
      Fin 6 → Equiv.Perm (Fin 3)) (by decide) (by decide)) h
  rw [map_mul, map_mul, sphereLift_coneLoop, sphereLift_coneLoop] at h'
  revert h'
  decide

/-- Two cone points: the half twist inverts the generator of the orbifold fundamental group. -/
theorem halfTwist_two :
    halfTwist 0 (coneLoop (fun _ : Fin 2 => k) 0) = (coneLoop _ 0)⁻¹ := by
  have h : coneLoop (fun _ : Fin 2 => k) 0 * coneLoop _ 1 = 1 := by
    simpa [List.ofFn_succ] using prod_coneLoop (p := fun _ : Fin 2 => k)
  refine (halfTwist_coneLoop 0 0).trans ((hurwitzMove_left (n := 2) 0 _).trans ?_)
  change coneLoop (fun _ : Fin 2 => k) 0 * coneLoop _ 1 * _ = _
  rw [h, one_mul]
  rfl

/-- Three cone points: the full twist, the cube of the product of the two half twists, is trivial.
-/
theorem fullTwist_three :
    (halfTwist 0 * halfTwist 1 : MulAut (OrbifoldGroup true 0 fun _ : Fin 3 => k)) ^ 3 = 1 := by
  set a : Fin 3 → OrbifoldGroup true 0 (fun _ : Fin 3 => k) := coneLoop _ with ha
  have h : a 0 * (a 1 * a 2) = 1 := by
    simpa [List.ofFn_succ] using prod_coneLoop (p := fun _ : Fin 3 => k)
  have h00 : halfTwist 0 (a 0) = a 0 * a 1 * (a 0)⁻¹ :=
    (halfTwist_coneLoop 0 0).trans (hurwitzMove_left (n := 3) 0 a)
  have h01 : halfTwist 0 (a 1) = a 0 :=
    (halfTwist_coneLoop 0 1).trans (hurwitzMove_right (n := 3) 0 a)
  have h02 : halfTwist 0 (a 2) = a 2 :=
    (halfTwist_coneLoop 0 2).trans (hurwitzMove_of_ne (n := 3) (by decide) (by decide) a)
  have h10 : halfTwist 1 (a 0) = a 0 :=
    (halfTwist_coneLoop 1 0).trans (hurwitzMove_of_ne (n := 3) (by decide) (by decide) a)
  have h11 : halfTwist 1 (a 1) = a 1 * a 2 * (a 1)⁻¹ :=
    (halfTwist_coneLoop 1 1).trans (hurwitzMove_left (n := 3) 1 a)
  have h12 : halfTwist 1 (a 2) = a 1 :=
    (halfTwist_coneLoop 1 2).trans (hurwitzMove_right (n := 3) 1 a)
  have h2 : a 0 * a 1 = (a 2)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).trans h)
  set S : MulAut (OrbifoldGroup true 0 fun _ : Fin 3 => k) := halfTwist 0 * halfTwist 1 with hS
  have hS0 : S (a 0) = a 0 * a 1 * (a 0)⁻¹ := by rw [hS, MulAut.mul_apply, h10, h00]
  have hS1 : S (a 1) = a 0 * a 2 * (a 0)⁻¹ := by
    rw [hS, MulAut.mul_apply, h11, map_mul, map_mul, map_inv, h01, h02]
  have hS2 : S (a 2) = a 0 := by rw [hS, MulAut.mul_apply, h12, h01]
  have hS00 : S (S (a 0)) = a 2 := by
    rw [hS0, map_mul, map_mul, map_inv, hS0, hS1, h2]
    group
  refine MulEquiv.toMonoidHom_injective (sphere_hom_ext fun j => ?_)
  change S (S (S (a j))) = a j
  fin_cases j
  · exact (congrArg S hS00).trans hS2
  · change S (S (S (a 1))) = a 1
    rw [hS1, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hS00, hS2, hS0, h2,
      mul_inv_cancel_left, ← h2, inv_mul_cancel_left]
  · exact (congrArg (fun x => S (S x)) hS2).trans hS00

end Published3.SphereHalfTwistSanity
