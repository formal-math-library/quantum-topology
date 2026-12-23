import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxDisc
import Canon.Other.Proofs.TQFT.NonSemisimple.IrrationalClass

/-!
# The degrees on the curves of the model

An irrational class has irrational values on the curves of the model that are not null-homologous
in the surface and stay away from the crossings, and the colours with these degrees have no
rational parameters.

## Main results

* `Canon.JohnsonModel.exists_irrational_value`
* `Canon.JohnsonModel.exists_parameter`
* `Canon.JohnsonModel.incl_boxDisc_zero_lt`: the disc of a box lies before the curves.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface)
open RegularFunction (incl)
open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {g : ℕ}

/-- The disc of a box lies before the abscissa one. -/
theorem incl_boxDisc_zero_lt {mid w : ℝ} (h : OnTopSheet g mid w)
    (x : EuclideanSpace ℝ (Fin 2)) : incl (boxDisc h x) 0 < 1 := by
  have e := congrArg (fun q : StandardSurface.Space => q 1) (turn_incl_boxDisc h x)
  rw [show incl (boxDisc h x) 0 = turn (incl (boxDisc h x)) 1 by simp [turn_apply]]
  rw [show turn (incl (boxDisc h x)) 1 = boxMap mid w (SphereHandle.slice x) 1 from e]
  linarith [(boxMap_mem (mid := mid) h.width_pos (SphereHandle.slice x)).2.2]

/-- The crossings lie before the abscissa one. -/
theorem incl_crossPoint_zero_lt (l : Layout) (j : Fin l.points) : incl (crossPoint l j) 0 < 1 := by
  have h := congrArg (fun q : StandardSurface.Space => q 1) (turn_incl_crossPoint l j)
  have h' : incl (crossPoint l j) 0 = 3 / 10 := by simpa [turn_apply, crossPlace] using h
  rw [h']
  norm_num

/-- The class has an irrational value on a curve beyond the abscissa one that is not
null-homologous in the surface. -/
theorem exists_irrational_value (hω : S.IsIrrational)
    (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g)
    (hpts : ∀ i, incl (φ (S.point i).proj) 0 < 1) (γ : C(Circle, Surface g))
    (hfar : ∀ z, 1 ≤ incl (γ z) 0) (hne : loopHomologyClass γ ≠ 0) :
    ∃ γS : C(Circle, S.Punctured), (∀ z, φ (γS z) = γ z) ∧
      ∀ t : ℚ, RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γS) ≠
        QuotientAddGroup.mk (t : ℂ) := by
  let γS : C(Circle, S.Punctured) :=
    ⟨fun z => ⟨φ.symm (γ z), fun (h : φ.symm (γ z) ∈ S.points) => by
      obtain ⟨i, hi⟩ := h
      have h' : φ (S.point i).proj = γ z := (congrArg φ hi).trans (φ.apply_symm_apply (γ z))
      have h := hpts i
      rw [h'] at h
      linarith [hfar z]⟩,
      (φ.symm.continuous.comp γ.continuous).subtype_mk _⟩
  let f : C(S.Punctured, Surface g) := ⟨fun y => φ y, φ.continuous.comp continuous_subtype_val⟩
  have hne' : loopHomologyClass γS ≠ 0 := fun h0 => hne <| by
    rw [show γ = f.comp γS from ContinuousMap.ext fun z => (φ.apply_symm_apply (γ z)).symm,
      ← singularHomologyMap_loopHomologyClass, h0, map_zero]
  exact ⟨γS, fun z => φ.apply_symm_apply _, hω _ hne'⟩

/-- An irrational degree is that of a typical module with a parameter that is not rational. -/
theorem exists_parameter {x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hx : ∀ t : ℚ, x ≠ QuotientAddGroup.mk (t : ℂ)) :
    ∃ a : ℂ, (∀ t : ℚ, a ≠ t) ∧ weightDegree x (highestWeightModule r a) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨y - (r - 1), fun t h => hx (t + (r - 1)) ?_, weightDegree_highestWeightModule_iff.2 ?_⟩
  · refine congrArg _ ?_
    push_cast
    linear_combination h
  · congr 1
    ring

/-- A degree keeps its module when the parameter moves by an even integer. -/
theorem weightDegree_shift {x : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {a : ℂ}
    (h : weightDegree (r := r) x (highestWeightModule r a)) (s : ℤ) :
    weightDegree (r := r) (-x) (highestWeightModule r (-(a + 2 * s))) := by
  rw [weightDegree_highestWeightModule_iff] at h ⊢
  rw [h, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨(r : ℤ) - 1 - s, by rw [zsmul_eq_mul]; push_cast; ring⟩

end Canon.JohnsonModel

end
