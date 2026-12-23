import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.PairRow

/-!
# The grading spheres of degree not zero as spheres of rows

For `n ≠ 0` the sphere `Ŝ_n` is the sphere of the row of the downward ends `V₀` and `σ^n` and an
upward end `V₀` at the places `-1/2`, `0` and `1/2`: the middle end has degree zero, so the class
is that of the outer pair.

## Main definitions

* `Canon.SphereRow.bundle r n`, with `Canon.SphereRow.exists_bundleRelabelling`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon

namespace SphereRow

open SpherePlane DecoratedSurface

variable (r : ℕ) [r.AtLeastTwo]

/-- The row of downward ends coloured by `V₀` and `σ^n` and an upward end coloured by `V₀`. -/
@[reducible]
def bundle (n : ℤ) : SphereRow r where
  ends := [(UnrolledWeightModule.highestWeightModule r 0, false),
    ((UnrolledWeightModule.periodicity r).obj ⟨n⟩, false),
    (UnrolledWeightModule.highestWeightModule r 0, true)]
  place := ![-1 / 2, 0, 1 / 2]
  strictMono_place := by
    intro i j h
    fin_cases i <;> fin_cases j <;> (try simp at h ⊢) <;> norm_num
  degree := ![(pair r).degree 0, 0, (pair r).degree 0]
  weightDegree_degree j := by
    fin_cases j
    exacts [(pair r).weightDegree_degree 0, weightDegree_periodicity r n,
      (pair r).weightDegree_degree 0]
  sum_signedDegree := by simp [Fin.sum_univ_three]

/-- The sphere of the bundle is `Ŝ_n`. -/
theorem exists_bundleRelabelling {n : ℤ} (hn : n ≠ 0) :
    Nonempty (Relabelling (bundle r n).sphere (gradingSphere r n)) := by
  have hs : gradingSlots n = [0, 1, 2] := if_neg hn
  have hlen : (bundle r n).ends.length = (gradingSlots n).length := by rw [hs]; rfl
  have hslot : ∀ p : Fin (bundle r n).ends.length, (gradingSlots n).get (finCongr hlen p) =
      ([0, 1, 2] : List (Fin 3)).get p := fun p ↦ by
    simp [hs]
  have hpt : ∀ p, (bundle r n).point p = gradingPoint ((gradingSlots n).get (finCongr hlen p)) :=
    fun p ↦ by
      rw [hslot]
      fin_cases p <;> rfl
  refine ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    preserves := isOrientationPreserving_id _
    pointEquiv := finCongr hlen
    range_basePoint := image_id _
    point_eq := fun p ↦ ((hpt p).symm).trans
      (congrFun (tangentMap_id (I := 𝓡 2) (M := UnitSphere 2)) _).symm
    sign_eq := fun p ↦ by
      show (![true, true, false] : Fin 3 → Bool) ((gradingSlots n).get (finCongr hlen p)) = _
      refine (congrArg _ (hslot p)).trans ?_
      match p with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    colour_eq := fun p ↦ by
      show gradingColour r n ((gradingSlots n).get (finCongr hlen p)) = _
      refine (congrArg _ (hslot p)).trans ?_
      match p with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    omega_eq := fun g h hg ↦ ?_
    lagrangian_eq := by
      show (gradingSphere r n).lagrangian = _
      exact Submodule.ext fun u ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩ }⟩
  have hne : (0 : Fin (bundle r n).ends.length) ≠ (bundle r n).lastEnd 0 := by
    intro e
    simpa [lastEnd, bundle] using congrArg Fin.val e
  have hω : (bundle r n).omega = CircleWinding.logClass ((bundle r n).pairUnit _ hne)
      (bundle r n).subsingleton_base (turn ((bundle r n).signedDegree 0)) := by
    refine (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun j _ hj ↦ ?_).trans (dif_neg hne)
    split_ifs with hl
    · rfl
    have h0 : (bundle r n).signedDegree j = 0 := by
      fin_cases j
      · exact absurd rfl hj
      · show (if false = true then (0 : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) else -0) = 0
        simp
      · exact absurd rfl hl
    rw [h0, CircleWinding.logClass_congr_hom _ _ (χ' := 0) (by rw [turn_two_pi]; rfl)]
    refine RelativeCohomologyOne.mk_eq_zero.2 ⟨0, zero_mem _, ?_⟩
    funext τ
    simp [CircleWinding.logCocycle]
  show RelativeCohomologyOne.map g h (bundle r n).omega = gradingOmega r n
  refine (congrArg _ hω).trans
    ((CircleWinding.map_logClass _ _ _ g h (subsingleton_southPole n)).trans ?_)
  refine (CircleWinding.logClass_congr_hom _ _ (χ' := DecoratedSurface.turnDegree r) ?_).trans
    (CircleWinding.logClass_eq_of_div_mem_slitPlane _ _ _ fun y ↦ ?_)
  · rw [turn_two_pi]
    simp [signedDegree]
  · show pairFunction (-1 / 2) (1 / 2) (Subtype.val (p := _) ((g y).1 : UnitSphere 2)) /
      gradingFunction y.1 ∈ Complex.slitPlane
    rw [show ((g y).1 : UnitSphere 2) = y.1 from hg y]
    exact pairFunction_div_gradingFunction_mem_slitPlane (gradingUnit n y).2

end SphereRow

end Canon

end
