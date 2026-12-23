/-
Tests for the canonical trace of a group von Neumann algebra.
-/
import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Published2.GroupVonNeumann.Algebra.Sanity
import Canon.Published2.GroupVonNeumann.Trace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Tests for the canonical trace of a group von Neumann algebra

* The trace is `1` at the neutral element of the group and `0` at every other one.
* It is a tracial state: weakly continuous, positive, faithful and zero on commutators. For a finite
  group it is the usual trace of operators, divided by the order of the group.
* It is the trace that the examples of the library use.
-/

namespace Published2.GroupVonNeumann.TraceSanity

open _root_.GroupVonNeumann (GroupL2 delta)
open AlgebraSanity
open scoped InnerProductSpace ComplexOrder

variable {G : Type*} [Group G]

/-- Link. The trace is the one of the examples of the library. -/
theorem groupTrace_eq (x : (algebra G).toStarSubalgebra) :
    _root_.GroupVonNeumann.groupTrace (x : GroupL2 G →L[ℂ] GroupL2 G) = groupTrace G x :=
  rfl

/-- Value. The trace of an element of the group is `1` for the neutral element and `0` for every
other one. -/
theorem trace_ofGroup [DecidableEq G] (g : G) :
    groupTrace G (ofGroup G g) = if g = 1 then 1 else 0 :=
  groupTrace_ofGroup g

/-- Property. The trace of `x* x` is the square of the norm of `x δ₁`, so it is not negative. -/
theorem trace_star_mul_self (x : (algebra G).toStarSubalgebra) :
    groupTrace G (star x * x) = (‖(x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)‖ : ℂ) ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1))
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).trans h

/-- Property. The basis vectors of all elements of the group give the same functional. -/
theorem inner_delta (x : (algebra G).toStarSubalgebra) (g : G) :
    ⟪delta g, (x : GroupL2 G →L[ℂ] GroupL2 G) (delta g)⟫_ℂ = groupTrace G x := by
  obtain ⟨F, hF⟩ := mem_algebra_iff_exists.1 x.2
  change _ = ⟪delta 1, (x : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)⟫_ℂ
  rw [_root_.GroupVonNeumann.inner_delta_left, _root_.GroupVonNeumann.inner_delta_left, hF, hF,
    mul_inv_cancel, mul_inv_cancel]

/-- A positive operator vanishes at the vectors at which its quadratic form does. -/
private theorem apply_eq_zero_of_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : 0 ≤ A) {v : H}
    (h : ⟪v, A v⟫_ℂ = 0) : A v = 0 := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA
  change ⟪v, ContinuousLinearMap.adjoint b (b v)⟫_ℂ = 0 at h
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at h
  change ContinuousLinearMap.adjoint b (b v) = 0
  rw [h, map_zero]

/-- Property. The canonical trace is a tracial state. -/
theorem isTracialState_trace : (algebra G).IsTracialState (groupTrace G) where
  continuous_wot := by
    let : TopologicalSpace (algebra G).toStarSubalgebra := TopologicalSpace.induced
      (fun x => ContinuousLinearMapWOT.ofCLM (x : GroupL2 G →L[ℂ] GroupL2 G)) inferInstance
    have h : Continuous fun A : GroupL2 G →WOT[ℂ] GroupL2 G => innerSL ℂ (delta 1) (A (delta 1)) :=
      ContinuousLinearMapWOT.continuous_dual_apply _ _
    exact h.comp (f := fun A : (algebra G).toStarSubalgebra =>
      ContinuousLinearMapWOT.ofCLM (A : GroupL2 G →L[ℂ] GroupL2 G)) continuous_induced_dom
  pos A hA := by
    refine lt_of_le_of_ne ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hA.le
      |>.inner_nonneg_right _) fun h => hA.ne' ?_
    have h₁ := apply_eq_zero_of_inner_eq_zero hA.le h.symm
    obtain ⟨F, hF⟩ := mem_algebra_iff_exists.1 A.2
    refine _root_.GroupVonNeumann.ext_delta fun s => ?_
    ext r
    rw [hF, ← mul_one (r * s⁻¹), ← inv_one, ← hF, h₁]
    rfl
  map_one := (isTrace (G := G)).2.1
  map_commutator A B := by
    rw [map_sub, sub_eq_zero]
    exact (isTrace (G := G)).2.2.1 _ A.2 _ B.2

/-- Value. For a finite group the canonical trace is the usual trace of operators on `ℓ²(G)`,
divided by the order of the group. -/
theorem card_mul_trace [Finite G] (x : (algebra G).toStarSubalgebra) :
    Nat.card G * groupTrace G x =
      LinearMap.trace ℂ (GroupL2 G) (x : GroupL2 G →L[ℂ] GroupL2 G) := by
  have := Fintype.ofFinite G
  have h : (Submodule.span ℂ (Set.range (delta : G → GroupL2 G)))ᗮ = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun f hf => lp.ext (funext fun g =>
      (_root_.GroupVonNeumann.inner_delta_left g f).symm.trans
        ((Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span ⟨g, rfl⟩)))
  rw [LinearMap.trace_eq_sum_inner _
    (OrthonormalBasis.mkOfOrthogonalEqBot _root_.GroupVonNeumann.orthonormal_delta h)]
  simp [inner_delta]

end Published2.GroupVonNeumann.TraceSanity
