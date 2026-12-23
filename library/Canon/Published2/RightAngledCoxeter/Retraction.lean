/-
Retractions of right-angled Coxeter groups onto parabolic subgroups.
-/
import Canon.Published2.RightAngledCoxeter

/-!
# Retractions of right-angled Coxeter groups

In a right-angled Coxeter group the only relations between two generators are that they commute.  So
the generators outside a set of vertices can be killed without a new relation between the others.

## Main definitions

* `Published2.RightAngledCoxeter.retraction G U`: the retraction onto the parabolic subgroup of `U`.
-/

noncomputable section

namespace Published2.RightAngledCoxeter

variable {V : Type*} (G : SimpleGraph V)

open Classical in
/-- The relations still hold when the generators outside `U` are replaced by `1`. -/
private theorem isLiftable_ite (U : Set V) : (coxeterMatrix G).IsLiftable fun v =>
    if v ∈ U then (coxeterMatrix G).toCoxeterSystem.simple v else 1 := by
  have key {v w : V} (h : v ≠ w) {x : (coxeterMatrix G).Group} (hx : x * x = 1) :
      x ^ coxeterMatrix G v w = 1 := by
    simp only [coxeterMatrix, if_neg h]
    split_ifs
    exacts [(pow_two x).trans hx, pow_zero x]
  intro v w
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp only [hv, hw, if_true, if_false]
  · exact (coxeterMatrix G).toCoxeterSystem.simple_mul_simple_pow v w
  · rw [mul_one]
    exact key (v := v) (w := w) (fun h => hw (h ▸ hv)) (CoxeterSystem.simple_mul_simple_self _ v)
  · rw [one_mul]
    exact key (v := v) (w := w) (fun h => hv (h ▸ hw)) (CoxeterSystem.simple_mul_simple_self _ w)
  · rw [mul_one, one_pow]

open Classical in
/-- The **retraction** of the right-angled Coxeter group of a graph `G` onto its parabolic subgroup
for a set `U` of vertices, the subgroup that the generators in `U` generate: the homomorphism that
is the identity on the generators in `U` and sends all the others to `1`.

See more: standard textbooks
Convention: the retraction is an endomorphism of the group; its image is the parabolic subgroup. -/
def retraction (U : Set V) : (coxeterMatrix G).Group →* (coxeterMatrix G).Group :=
  (coxeterMatrix G).toCoxeterSystem.lift
    ⟨fun v => if v ∈ U then (coxeterMatrix G).toCoxeterSystem.simple v else 1, isLiftable_ite G U⟩

end Published2.RightAngledCoxeter
