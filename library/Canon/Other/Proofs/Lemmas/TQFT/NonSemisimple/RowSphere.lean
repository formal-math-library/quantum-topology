import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpherePairWinding

/-!
# Spheres with a row of points

A row of tangle ends at places on the real axis, with degrees of the colours whose signed sum is
zero, gives a decorated sphere: the points lie on the great circle through the base point in the
order of their places, framed along it, an upward end negative and a downward end positive. Read
upwards, the identity cylinder of the sphere shows the row.

## Main definitions

* `Canon.SphereRow r`, with `Canon.SphereRow.sphere`.

## Main results

* `Canon.SphereRow.omega_meridian_eq`: the value of the class on each meridian.
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff Real

namespace Canon

open SphereCurves (sphere₂ southPole)
open SpherePlane

variable (r : ℕ) [r.AtLeastTwo]

/-- A row of tangle ends on the real axis with degrees of the colours of signed sum zero. -/
structure SphereRow where
  /-- The ends, from left to right. -/
  ends : List (TangleEnd (UnrolledWeightModule r))
  /-- The places of the ends. -/
  place : Fin ends.length → ℝ
  strictMono_place : StrictMono place
  /-- The degrees of the colours. -/
  degree : Fin ends.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)
  weightDegree_degree : ∀ j, UnrolledWeightModule.weightDegree (degree j) (ends.get j).1
  sum_signedDegree : ∑ j, (if (ends.get j).2 then degree j else -degree j) = 0

namespace SphereRow

variable {r} (R : SphereRow r)

/-- The degree of an end, negated for a downward end. -/
def signedDegree (j : Fin R.ends.length) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  if (R.ends.get j).2 then R.degree j else -R.degree j

/-- The framed point of an end. -/
def point (j : Fin R.ends.length) : TangentBundle (𝓡 2) (UnitSphere 2) :=
  ⟨axisPoint (R.place j),
    differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[R.place j, 0] (EuclideanSpace.single 0 1)⟩

/-- The set of the points. -/
abbrev pointSet : Set (UnitSphere 2) := range fun j ↦ (R.point j).proj

omit [r.AtLeastTwo] in
/-- The hom to the degrees that sends a full turn to the given degree. -/
def turn (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft (v.out / (2 * π * Complex.I)))

omit [r.AtLeastTwo] in
lemma turn_two_pi (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    turn v (2 * π * Complex.I) = v := by
  refine (congrArg QuotientAddGroup.mk ?_).trans v.out_eq'
  have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact div_mul_cancel₀ _ this

/-- The last end of a row that has the end `j`. -/
def lastEnd (j : Fin R.ends.length) : Fin R.ends.length :=
  ⟨R.ends.length - 1, Nat.sub_lt (j.pos) one_pos⟩

lemma lastEnd_eq (i j : Fin R.ends.length) : R.lastEnd i = R.lastEnd j := rfl

/-- The function about an end and the last one, off the points. -/
def pairUnit (j : Fin R.ends.length) (hj : j ≠ R.lastEnd j) :
    C(↥R.pointSetᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun X ↦ ⟨pairFunction (R.place j) (R.place (R.lastEnd j)) X.1, fun h ↦ by
    rcases (pairFunction_eq_zero_iff (R.strictMono_place.injective.ne hj) X.1).1 h with e | e
    exacts [X.2 ⟨_, e.symm⟩, X.2 ⟨_, e.symm⟩]⟩,
    ((continuous_pairFunction _ _).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

lemma subsingleton_base :
    (Subtype.val ⁻¹' range (fun _ : Fin 1 ↦ southPole) : Set ↥R.pointSetᶜ).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (hi.symm.trans hj)

/-- The class: the signed degree of each end times the winding about it and the last end. -/
def omega : RelativeCohomologyOne ↥R.pointSetᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' range fun _ : Fin 1 ↦ southPole) :=
  ∑ j, if hj : j = R.lastEnd j then 0
    else CircleWinding.logClass (R.pairUnit j hj) R.subsingleton_base (turn (R.signedDegree j))

/-- The class has the signed degree of an end on every meridian of its point. -/
theorem omega_meridian_eq (i : Fin R.ends.length) (γ : C(Circle, ↥R.pointSetᶜ))
    (hγ : IsPointMeridian sphere₂ R.pointSet (R.point i).proj γ) :
    RelativeCohomologyOne.toHomologyHom R.omega (loopHomologyClass γ) = R.signedDegree i := by
  set l := R.lastEnd i with hl
  have hterm : ∀ j, RelativeCohomologyOne.toHomologyHom (if hj : j = R.lastEnd j then 0
      else CircleWinding.logClass (R.pairUnit j hj) R.subsingleton_base
        (turn (R.signedDegree j))) (loopHomologyClass γ) =
      (if i = j then R.signedDegree j else 0) - if i = l then R.signedDegree j else 0 := fun j ↦ by
    by_cases hj : j = R.lastEnd j
    · rw [dif_pos hj, map_zero, AddMonoidHom.zero_apply]
      rw [show l = j from (R.lastEnd_eq i j).trans hj.symm, sub_self]
    rw [dif_neg hj, CircleWinding.toHomologyHom_logClass]
    by_cases h1 : i = j
    · subst h1
      rw [hγ.increment_pairFunction_left (R.strictMono_place.injective.ne hj) _ fun X ↦ rfl,
        turn_two_pi, if_pos rfl, if_neg hj, sub_zero]
    by_cases h2 : i = l
    · have e : R.lastEnd j = i := (R.lastEnd_eq j i).trans h2.symm
      rw [IsPointMeridian.increment_pairFunction_right (b := R.place (R.lastEnd j))
        (a := R.place j) (by rw [e]; exact hγ) (R.strictMono_place.injective.ne hj) _ fun X ↦ rfl,
        map_neg, turn_two_pi, if_neg h1, if_pos h2, zero_sub]
    · rw [hγ.increment_pairFunction_eq_zero (fun h ↦ ?_) _ fun X ↦ rfl, map_zero, if_neg h1,
        if_neg h2, sub_zero]
      rcases (pairFunction_eq_zero_iff (R.strictMono_place.injective.ne hj) _).1 h with e | e
      · exact h1 (R.strictMono_place.injective (axisPoint_injective e))
      · exact h2 ((R.strictMono_place.injective (axisPoint_injective e)).trans (R.lastEnd_eq j i))
  rw [omega, map_sum, AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun j _ ↦ hterm j,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  have hsum : ∑ j, R.signedDegree j = 0 := R.sum_signedDegree
  split_ifs <;> simp [hsum]

/-- The decorated sphere of a row. -/
def sphere : DecoratedSurface r where
  surface := sphere₂
  lagrangian := (DecoratedSurface.gradingSphere r 0).lagrangian
  isLagrangian := (DecoratedSurface.gradingSphere r 0).isLagrangian
  numComponents := 1
  basePoint := fun _ ↦ southPole
  bijective_component := (DecoratedSurface.gradingSphere r 0).bijective_component
  numPoints := R.ends.length
  point := R.point
  vector_ne_zero j := SpherePlane.differential_point_ne_zero _ _ (by simp)
  injective_point := axisPoint_injective.comp R.strictMono_place.injective
  point_ne_basePoint j _ := axisPoint_ne_southPole _
  sign j := !(R.ends.get j).2
  colour j := (R.ends.get j).1
  omega := R.omega
  omega_meridian j γ hγ := by
    rw [R.omega_meridian_eq j γ hγ, signedDegree]
    refine (congrArg (UnrolledWeightModule.weightDegree · _) ?_).mpr (R.weightDegree_degree j)
    cases (R.ends.get j).2 <;> simp

end SphereRow

end Canon

end
