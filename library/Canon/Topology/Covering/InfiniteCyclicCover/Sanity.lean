/-
Tests of the infinite cyclic cover induced by a map to the circle.
-/
import Canon.Topology.Covering.InfiniteCyclicCover
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Linarith

/-!
# Tests for the infinite cyclic cover induced by a map to the circle

* The points of the cover are the pairs `(p, t)` with `φ p = t mod 1`, and the cover is the fibre
  product `Function.Pullback` of `φ` and the quotient map of the line, with the same topology.
* The down shift lowers the real coordinate by one and fixes the first coordinate; its inverse
  raises the real coordinate by one.
* The cover of the identity of the circle is the line, and the down shift is `t ↦ t - 1`.
* The cover of the constant map from a point is the discrete set of the integers.
-/

noncomputable section

namespace InfiniteCyclicCoverSanity

open ContinuousMap

section General

variable {X : Type*} [TopologicalSpace X] (φ : C(X, AddCircle (1 : ℝ)))
  (x : φ.infiniteCyclicCover)

/-- A pair `(p, t)` of `X × ℝ` is a point of the cover exactly when `φ p = t mod 1`. -/
theorem mem_iff (p : X) (t : ℝ) :
    (p, t) ∈ φ.infiniteCyclicCover ↔ φ p = (t : AddCircle (1 : ℝ)) :=
  Iff.rfl

/-- The cover is the fibre product of `φ` and the quotient map of the line: a homeomorphism onto
`Function.Pullback` keeps the two coordinates of every point. -/
theorem exists_homeomorph_pullback :
    ∃ e : φ.infiniteCyclicCover ≃ₜ Function.Pullback (⇑φ) ((↑) : ℝ → AddCircle (1 : ℝ)),
      ∀ y, Function.Pullback.fst (e y) = (y : X × ℝ).1 ∧
        Function.Pullback.snd (e y) = (y : X × ℝ).2 :=
  ⟨Homeomorph.refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- The down shift commutes with the projection to `X`. -/
theorem downShift_fst :
    (ContinuousMap.infiniteCyclicCover.downShift φ x : X × ℝ).1 = (x : X × ℝ).1 :=
  rfl

/-- The down shift lowers the real coordinate by one. -/
theorem downShift_snd :
    (ContinuousMap.infiniteCyclicCover.downShift φ x : X × ℝ).2 = (x : X × ℝ).2 - 1 :=
  rfl

/-- The up shift, the inverse of the down shift, sends `(p, t)` to `(p, t + 1)`. -/
theorem downShift_symm_fst_snd :
    ((ContinuousMap.infiniteCyclicCover.downShift φ).symm x : X × ℝ).1 = (x : X × ℝ).1 ∧
      ((ContinuousMap.infiniteCyclicCover.downShift φ).symm x : X × ℝ).2 =
        (x : X × ℝ).2 + 1 :=
  ⟨rfl, rfl⟩

/-- Up after down is the identity. -/
theorem downShift_symm_apply_downShift :
    (ContinuousMap.infiniteCyclicCover.downShift φ).symm
      (ContinuousMap.infiniteCyclicCover.downShift φ x) = x :=
  Homeomorph.symm_apply_apply _ _

end General

section Identity

/-- The point `(1/4 mod 1, 1/4)` of the cover of the identity of `ℝ/ℤ`. -/
def quarterPoint : (ContinuousMap.id (AddCircle (1 : ℝ))).infiniteCyclicCover :=
  ⟨(((1 / 4 : ℝ) : AddCircle (1 : ℝ)), 1 / 4), rfl⟩

/-- The down shift moves the point `(1/4 mod 1, 1/4)` to height `-3/4`. -/
theorem downShift_snd_quarterPoint :
    (ContinuousMap.infiniteCyclicCover.downShift (ContinuousMap.id (AddCircle (1 : ℝ)))
      quarterPoint : AddCircle (1 : ℝ) × ℝ).2 = -3 / 4 := by
  show (1 / 4 : ℝ) - 1 = -3 / 4
  norm_num

/-- The cover of the identity of `ℝ/ℤ` is homeomorphic to `ℝ` by the projection to `ℝ`, and the
down shift becomes `t ↦ t − 1`. -/
theorem idCover_homeomorph_real :
    ∃ e : (ContinuousMap.id (AddCircle (1 : ℝ))).infiniteCyclicCover ≃ₜ ℝ,
      (∀ x, e x = (x : AddCircle (1 : ℝ) × ℝ).2) ∧
        ∀ x, e (ContinuousMap.infiniteCyclicCover.downShift
          (ContinuousMap.id (AddCircle (1 : ℝ))) x) = e x - 1 :=
  ⟨{ toFun := fun x => (x : AddCircle (1 : ℝ) × ℝ).2
     invFun := fun t => ⟨((t : AddCircle (1 : ℝ)), t), rfl⟩
     left_inv := fun x => Subtype.ext <| Prod.ext (Subtype.property x).symm rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_subtype_val.snd
     continuous_invFun := Continuous.subtype_mk
       (f := fun t : ℝ => ((t : AddCircle (1 : ℝ)), t))
       ((AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_id) (fun _ => rfl) },
    fun _ => rfl, fun _ => rfl⟩

/-- The pair `(1/4 mod 1, 1/4)` lies on the cover of the identity of `ℝ/ℤ`. -/
theorem quarter_mem_idCover :
    ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (1 / 4 : ℝ)) : AddCircle (1 : ℝ) × ℝ) ∈
      (ContinuousMap.id (AddCircle (1 : ℝ))).infiniteCyclicCover :=
  quarterPoint.2

/-- The pair `(1/4 mod 1, −1/4)` does not lie on the cover of the identity of `ℝ/ℤ`, since
`1/4 − (−1/4) = 1/2` is not an integer. -/
theorem quarter_negQuarter_notMem_idCover :
    ((((1 / 4 : ℝ) : AddCircle (1 : ℝ)), (-1 / 4 : ℝ)) : AddCircle (1 : ℝ) × ℝ) ∉
      (ContinuousMap.id (AddCircle (1 : ℝ))).infiniteCyclicCover := by
  intro hx
  have hx' : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := hx
  have h0 : (((1 / 4 : ℝ) - (-1 / 4) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hx', sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  rw [zsmul_one] at hn
  have h2n : ((2 * n : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have h2n' : (2 * n : ℤ) = 1 := by exact_mod_cast h2n
  omega

end Identity

section Point

/-- The cover of the constant map from a point is the set of integers in `ℝ`, by the
projection to `ℝ`. -/
def pointCoverToRange :
    (0 : C(Unit, AddCircle (1 : ℝ))).infiniteCyclicCover ≃ₜ Set.range ((↑) : ℤ → ℝ) :=
  have hmem : ∀ x : (0 : C(Unit, AddCircle (1 : ℝ))).infiniteCyclicCover,
      (x : Unit × ℝ).2 ∈ Set.range ((↑) : ℤ → ℝ) := fun x => by
    have hx : (0 : C(Unit, AddCircle (1 : ℝ))) (x : Unit × ℝ).1 =
        (((x : Unit × ℝ).2 : ℝ) : AddCircle (1 : ℝ)) := x.2
    rw [ContinuousMap.zero_apply] at hx
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx.symm
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  have hback : ∀ t : Set.range ((↑) : ℤ → ℝ),
      (0 : C(Unit, AddCircle (1 : ℝ))) () = (((t : ℝ)) : AddCircle (1 : ℝ)) := fun t => by
    obtain ⟨n, hn⟩ := t.property
    rw [ContinuousMap.zero_apply, ← hn]
    exact ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, zsmul_one n⟩).symm
  { toFun := fun x => ⟨(x : Unit × ℝ).2, hmem x⟩
    invFun := fun t => ⟨((), (t : ℝ)), hback t⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := Continuous.subtype_mk
      (f := fun x : (0 : C(Unit, AddCircle (1 : ℝ))).infiniteCyclicCover => (x : Unit × ℝ).2)
      continuous_subtype_val.snd hmem
    continuous_invFun := Continuous.subtype_mk
      (f := fun t : Set.range ((↑) : ℤ → ℝ) => ((), (t : ℝ)))
      (continuous_const.prodMk continuous_subtype_val) hback }

/-- The degenerate case: the cover of the constant map from a point is homeomorphic to the
discrete `ℤ`, the integer `n` sitting at height `n`. -/
theorem pointCover_homeomorph_int :
    ∃ e : (0 : C(Unit, AddCircle (1 : ℝ))).infiniteCyclicCover ≃ₜ ℤ,
      ∀ n : ℤ, (e.symm n : Unit × ℝ).2 = n :=
  ⟨pointCoverToRange.trans Int.isClosedEmbedding_coe_real.toIsEmbedding.toHomeomorph.symm,
    fun n => by
      show ((Int.isClosedEmbedding_coe_real.toIsEmbedding.toHomeomorph n : ℝ)) = n
      exact Topology.IsEmbedding.toHomeomorph_apply_coe _ n⟩

end Point

end InfiniteCyclicCoverSanity
