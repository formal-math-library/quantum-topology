import Canon.Other.Proofs.Lemmas.Topology.PathClassModulo
import Canon.Other.Proofs.Skein.LoopClass
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Values of segments under a homomorphism to a commutative group

A homomorphism of the fundamental group to a commutative group gives a value to the image of the
segment between two points of a real topological vector space under a continuous map: the segment
is closed up by paths chosen from the base point. The values add along chords, only depend on the
ends of a lift, and for a map of period `v` the value of a period does not depend on where it
starts. So freely homotopic closed curves have equal values, which are the values of the classes
they represent.

## Main definitions

* `Canon.chordValue`: the value of the image of a segment.

## Main results

* `Canon.chordValue_comp`, `Canon.chordValue_period`, `Canon.LoopRepresents.map_eq_chordValue`
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {G : Type*} [CommGroup G]
  (h : FundamentalGroup X x₀ →* G) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

/-- The value of the image of the segment from `y` to `z`, closed up by the chosen paths from the
base point. -/
def chordValue (f : C(Y, X)) (y z : Y) : G :=
  h (basedClass (fun a => PathConnectedSpace.somePath x₀ a)
    ((Path.segment y z).map f.continuous)).unop

/-- Paths with the same points have equal values. -/
theorem chordValue_congr {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] {f : C(Y, X)} {f' : C(Z,
      X)} {y z : Y} {y' z' : Z}
    (e : ∀ t : I, f (Path.segment y z t) = f' (Path.segment y' z' t)) :
    chordValue h f y z = chordValue h f' y' z' := by
  unfold chordValue
  exact congrArg (fun c => h c.unop) (basedClass_eq_of_forall
    (α := (Path.segment y z).map f.continuous)
    (β := (Path.segment y' z').map f'.continuous) _ e)

/-- The value of a lift of a chord only depends on its ends. -/
theorem chordValue_comp {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] (f : C(Y, X)) (L : C(Z, Y)) (a b : Z) :
    chordValue h (f.comp L) a b = chordValue h f (L a) (L b) := by
  have : ContractibleSpace Y := RealTopologicalVectorSpace.contractibleSpace
  have key := ((SimplyConnectedSpace.paths_homotopic ((Path.segment a b).map L.continuous)
    (Path.segment (L a) (L b))).map f)
  unfold chordValue
  rw [← basedClass_congr _ key]
  exact congrArg (fun c => h c.unop) (basedClass_eq_of_forall _ fun t => rfl)

/-- The values of chords with a common end multiply. -/
theorem chordValue_mul (f : C(Y, X)) (x y z : Y) :
    chordValue h f x y * chordValue h f y z = chordValue h f x z := by
  have : ContractibleSpace Y := RealTopologicalVectorSpace.contractibleSpace
  have key := ((SimplyConnectedSpace.paths_homotopic ((Path.segment x y).trans (Path.segment y z))
    (Path.segment x z)).map f)
  unfold chordValue
  rw [← basedClass_congr _ key, Path.map_trans, basedClass_trans, MulOpposite.unop_mul, map_mul,
    mul_comm]

/-- A chord of length zero has value one. -/
@[simp]
theorem chordValue_self (f : C(Y, X)) (y : Y) : chordValue h f y y = 1 :=
  mul_eq_left.1 (chordValue_mul h f y y y)

/-- The chord backwards has the inverse value. -/
theorem chordValue_symm (f : C(Y, X)) (y z : Y) :
    chordValue h f z y = (chordValue h f y z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [chordValue_mul, chordValue_self])

/-- A chord moved by a period has the same value. -/
theorem chordValue_add {f : C(Y, X)} {v : Y} (hv : Function.Periodic f v) (y z : Y) :
    chordValue h f (y + v) (z + v) = chordValue h f y z :=
  chordValue_congr h fun t => by
    rw [show Path.segment (y + v) (z + v) t = Path.segment y z t + v by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
      module]
    exact hv _

/-- The value of a period does not depend on where it starts. -/
theorem chordValue_period {f : C(Y, X)} {v : Y} (hv : Function.Periodic f v) (y z : Y) :
    chordValue h f y (y + v) = chordValue h f z (z + v) := by
  have h₁ := chordValue_mul h f y (y + v) (z + v)
  have h₂ := chordValue_mul h f y z (z + v)
  rw [chordValue_add h hv, ← h₂, mul_comm] at h₁
  exact mul_left_cancel h₁

/-- The element represented by a closed curve has the value of a period of the curve. -/
theorem LoopRepresents.map_eq_chordValue {γ : C(ℝ, X)} {g : FundamentalGroup X x₀}
    (hg : LoopRepresents γ g) : h g = chordValue h γ 0 1 := by
  obtain ⟨ℓ, q, hℓ, rfl⟩ := hg
  set r : ∀ a, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  have e : basedClass r ((Path.segment (0 : ℝ) 1).map γ.continuous) = basedClass r ℓ :=
    basedClass_eq_of_forall r fun t => by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module, hℓ t]
  unfold chordValue
  rw [e]
  set c : FundamentalGroup X x₀ := FundamentalGroup.fromPath (mk (q.trans (r (γ 0)).symm))
  set d : FundamentalGroup X x₀ := FundamentalGroup.fromPath (mk ((r (γ 0)).trans q.symm))
  have hdc : d * c = 1 := by
    simp only [c, d, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (mk (r (γ 0)))),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_symm]
    rfl
  have key : FundamentalGroup.fromPath (mk ((q.trans ℓ).trans q.symm)) =
      d * (basedClass r ℓ).unop * c := by
    simp only [c, d, basedClass, MulOpposite.unop_op, FundamentalGroup.mul_def,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    simp only [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (mk (r (γ 0)))),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [key, map_mul, map_mul, mul_right_comm, ← map_mul, hdc, map_one, one_mul]

end Canon
