import Canon.Lemmas.SingularCohomology.One
import Canon.Published3.AlgebraicTopology.TurnClass
import Canon.Published3.Braid.ArnoldHom

/-!
# Tests for the class of a function without zeros

The class counts turns: its value for `z ↦ z ^ n` on the circle is `n`, it is additive under
products of functions, and constants have the class zero.  For the difference of two of `n` distinct
points of the plane it is the class of Arnold.
-/

namespace Published3.TurnClassSanity

open AlgebraicTopology

universe w

variable (R : Type w) [CommRing R]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Classes of functions pull back to the classes of the composites. -/
theorem map_turnClass (f : C(Y, X)) (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) :
    singularCohomologyB.map R R 1 f (turnClass R h hne) =
      turnClass R (h.comp f) fun y => hne (f y) :=
  map_directionClass R f h hne

/-- **The number of turns.** The function `z ↦ z ^ n` makes `n` turns along the circle. -/
theorem value_zpow (n : ℤ) (h : C(Circle, ℂ)) (hne : ∀ z, h z ≠ 0)
    (hz : ∀ z : Circle, h z = (z : ℂ) ^ n) :
    singularCohomologyOneCircle R R (turnClass R h hne) = n := by
  have e : Circle.unitDirection h hne = Circle.zpowMap n := by
    refine ContinuousMap.ext fun z => Circle.ext ?_
    rw [Circle.coe_unitDirection, hz, norm_zpow, Circle.norm_coe, one_zpow, Complex.ofReal_one,
      div_one]
    simp [Circle.zpowMap]
  rw [turnClass, directionClass, e, singularCohomologyOneCircle_map_zpow,
    singularCohomologyOneCircle_circleGenerator]
  simp

/-- The turns of a product add up. -/
theorem turnClass_mul (h k : C(X, ℂ)) (hh : ∀ x, h x ≠ 0) (hk : ∀ x, k x ≠ 0) :
    turnClass R (h * k) (fun x => mul_ne_zero (hh x) (hk x)) =
      turnClass R h hh + turnClass R k hk :=
  directionClass_mul R h k hh hk

/-- A constant function makes no turn. -/
theorem turnClass_const (c : ℂ) (hc : c ≠ 0) :
    turnClass R (ContinuousMap.const X c) (fun _ => hc) = 0 :=
  directionClass_const R c hc

/-- **The classes of Arnold**: the class of the difference of two of `n` distinct points. -/
theorem turnClass_sub_eq_arnoldClass {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (h : C(TopCat.configurationSpace (Fin n) ℂ, ℂ)) (hz : ∀ z, h z = z.1 i - z.1 j) :
    turnClass ℤ h (fun z => by rw [hz]; exact sub_ne_zero.2 fun e => hij (z.2 e)) =
      Braid.arnoldClass i j := by
  rw [arnoldClass_eq_directionClass, ConfigurationSpace.pairClass_of_ne ℤ n hij]
  exact directionClass_congr ℤ hz

end Published3.TurnClassSanity
