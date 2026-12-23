import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.Pure
import Canon.Published3.ConfigurationSpace.FullTurn

/-!
# Tests for the full twist of two neighbouring points

The direction from the first moving point to the second turns once around the unit circle,
counterclockwise, while their midpoint and the other points stay.  Without the order of the points
the loop is the half twist run through twice, and under the isomorphism with Artin's group it is the
generator `A_{j+1,j+2}` of the pure braid group.  Two points: the class has infinite order.
-/

namespace Published3.ConfigurationSpace.FullTurnSanity

open Braid MulOpposite unitInterval

variable {n : ℕ}

/-- The points at the time `t`. -/
theorem fullTurn_apply (j : Fin (n - 1)) (t : I) (k : Fin n) :
    (fullTurn j t).1 k = halfTwistPoints j (2 * t) k :=
  rfl

/-- Value: the vector from the first moving point to the second is `exp (2πit)` at the time `t`. -/
theorem fullTurn_sub (j : Fin (n - 1)) (t : I) :
    (fullTurn j t).1 ⟨j + 1, by omega⟩ - (fullTurn j t).1 ⟨j, by omega⟩ =
      Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I) := by
  have h : 2 * (Real.pi : ℂ) * (t : ℝ) * Complex.I =
      Real.pi * ((2 * (t : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [fullTurn_apply, fullTurn_apply, halfTwistPoints, halfTwistPoints, if_neg (by simp),
    if_pos rfl, if_pos rfl, h]
  ring

/-- Value: the midpoint of the two moving points stays. -/
theorem fullTurn_add (j : Fin (n - 1)) (t : I) :
    (fullTurn j t).1 ⟨j, by omega⟩ + (fullTurn j t).1 ⟨j + 1, by omega⟩ = 2 * (j : ℕ) + 3 := by
  rw [fullTurn_apply, fullTurn_apply, halfTwistPoints, halfTwistPoints, if_pos rfl,
    if_neg (by simp), if_pos rfl, slot]
  ring

/-- Value: the other points stay. -/
theorem fullTurn_of_ne (j : Fin (n - 1)) (t : I) (k : Fin n) (h : k.val ≠ j) (h' : k.val ≠ j + 1) :
    (fullTurn j t).1 k = (k : ℕ) + 1 := by
  rw [fullTurn_apply, halfTwistPoints, if_neg h, if_neg h', slot]

/-- The class of the full twist in the pure braid group. -/
noncomputable def fullTurnClass (j : Fin (n - 1)) : ConfigPureBraidGroup n :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fullTurn j)))

/-- Half a turn later the two moving points have changed places. -/
theorem mk_halfTwistPoints_add_one (j : Fin (n - 1)) (t : ℝ) :
    UnorderedConfigurationSpace.mk
        ⟨halfTwistPoints j (t + 1), halfTwistPoints_injective j (t + 1)⟩ =
      UnorderedConfigurationSpace.mk ⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩ := by
  have h : Complex.exp (Real.pi * ((t + 1 : ℝ) : ℂ) * Complex.I) =
      - Complex.exp (Real.pi * t * Complex.I) := by
    rw [show (Real.pi : ℂ) * ((t + 1 : ℝ) : ℂ) * Complex.I =
      Real.pi * t * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]
  refine UnorderedConfigurationSpace.mk_eq_mk_iff.2
    ⟨Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩, funext fun k => ?_⟩
  simp only [Function.comp_apply, halfTwistPoints, h, Equiv.swap_apply_def, Fin.ext_iff,
    apply_ite Fin.val]
  split_ifs <;> first | omega | ring

/-- Property. Without the order of the points the full twist is the half twist run through twice. -/
theorem forgetOrder_fullTurn (j : Fin (n - 1)) (t : I) :
    forgetOrder n (fullTurn j t) = (halfTwistLoop j).trans (halfTwistLoop j) t := by
  rw [Path.trans_apply]
  split_ifs with ht
  · rfl
  · refine Eq.trans ?_ (mk_halfTwistPoints_add_one j (2 * (t : ℝ) - 1))
    refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext ?_)
    exact congrArg (halfTwistPoints j) (sub_add_cancel _ _).symm

/-- Property. As a braid the full twist is the square of the half twist. -/
theorem toBraid_fullTurnClass (j : Fin (n - 1)) :
    ConfigPureBraidGroup.toBraid n (fullTurnClass j) = halfTwistClass j ^ 2 := by
  rw [pow_two]
  exact congrArg (fun p => op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
    (Path.ext (funext (forgetOrder_fullTurn j)))

/-- Property. Under an isomorphism of Artin's pure braid group with the fundamental group of the
ordered configurations the full twist is the generator `A_{j+1,j+2}`. -/
theorem exists_presented (n : ℕ) :
    ∃ ψ : ↥(PureBraidGroup n) →* ConfigPureBraidGroup n, Function.Bijective ψ ∧
      ∀ j : Fin (n - 1), ψ ⟨PureBraidGroup.A ⟨j, by omega⟩ ⟨j + 1, by omega⟩,
        PureBraidGroup.A_mem _ _⟩ = fullTurnClass j := by
  obtain ⟨φ, ψ, hφ, hψ, hcomp, hσ⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  have hj : ∀ j : Fin (n - 1), φ (BraidGroup.σ j) = halfTwistClass j := fun j =>
    hσ j (halfTwistLoop j) fun t =>
      ⟨⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩, rfl, fun k => by
        show halfTwistPoints j t k = ConfigurationSpace.halfTurnPoint j k t
        rw [halfTwistPoints, ConfigurationSpace.halfTurnPoint, slot, slot]
        split_ifs <;> ring⟩
  have hinj : Function.Injective (ConfigPureBraidGroup.toBraid n) :=
    op_injective.comp ((ConfigurationSpace.map_mk_injective _).comp unop_injective)
  exact ⟨ψ, hψ, fun j => hinj <| (hcomp _).trans <|
    ((congrArg φ (PureBraidGroup.A_adjacent j)).trans (map_pow φ _ 2)).trans
      ((congrArg (· ^ 2) (hj j)).trans (toBraid_fullTurnClass j).symm)⟩

/-- Non-example. For two neighbouring points the full twist is not trivial, and no power of it is.
-/
theorem fullTurnClass_pow_ne_one (j : Fin (n - 1)) (k : ℕ) : fullTurnClass j ^ (k + 1) ≠ 1 := by
  obtain ⟨ψ, hψ, hA⟩ := exists_presented n
  rw [← hA, ← map_pow, ← map_one ψ]
  intro h
  have h1 := congrArg (fun b : ↥(PureBraidGroup n) => BraidGroup.exponentSum n b.1) (hψ.1 h)
  simp only [SubmonoidClass.coe_pow, PureBraidGroup.A_adjacent, map_pow, OneMemClass.coe_one,
    map_one, BraidGroup.exponentSum, BraidGroup.lift_σ, ← ofAdd_nsmul, ofAdd_eq_one] at h1
  simp at h1
  omega

end Published3.ConfigurationSpace.FullTurnSanity
