import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ConnectedSpanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphereRelabelling

/-!
# Rows for the grading spheres and for surfaces of non-integral degree

At any increasing places the ends through the points of a grading sphere form a row whose sphere
is relabelled to it, and their colours determine the degrees of the row. A simply connected
surface with a point of no integral degree is relabelled to the sphere of a row that begins with
such an end.

## Main results

* `Canon.SphereRow.exists_gradingRow`
* `Canon.DecoratedSurface.IsNonIntegralConnected.exists_relabelling_rowSphere`
-/

noncomputable section

open Set Function

namespace Canon

open UnrolledWeightModule DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- A colour of a grading sphere has one degree only. -/
theorem DecoratedSurface.weightDegree_gradingColour_unique (k : ℤ) (i : Fin 3)
    {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : weightDegree g (gradingColour r k i))
    (h' : weightDegree g' (gradingColour r k i)) : g = g' := by
  have hline : ∀ n : ℤ, ∀ g, weightDegree (r := r) g (lineModule r n) →
      g = QuotientAddGroup.mk ((n : ℂ) * r) := fun n g hn => by
    refine (hn _ ((Submodule.ne_bot_iff _).2 ⟨(1 : ℂ), mem_weightSpace_lineModule n _, ?_⟩)).symm
    exact fun e => one_ne_zero (α := ℂ) e
  fin_cases i
  · exact (weightDegree_highestWeightModule_iff.1 h).trans
      (weightDegree_highestWeightModule_iff.1 h').symm
  · exact (hline _ _ h).trans (hline _ _ h').symm
  · exact (weightDegree_highestWeightModule_iff.1 h).trans
      (weightDegree_highestWeightModule_iff.1 h').symm

namespace SphereRow

/-- At any increasing places the ends through the points of a grading sphere form a row whose
sphere is relabelled to it and whose degrees are the only ones of its colours. -/
theorem exists_gradingRow (k : ℤ) {b : Fin (gradingEnds r k).length → ℝ} (hb : StrictMono b) :
    ∃ (R : SphereRow r) (h : R.ends = gradingEnds r k),
      (∀ j, R.place j = b (Fin.cast (congrArg List.length h) j)) ∧
        (∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j) ∧
          Nonempty (Relabelling R.sphere (gradingSphere r k)) := by
  have : SimplyConnectedSpace (gradingSphere r k).surface.carrier :=
    simplyConnectedSpace_sphere (by simp)
  have hlen : (gradingEnds r k).length = (gradingSphere r k).numPoints := List.length_map ..
  obtain ⟨R, h, L, hplace, hL⟩ := (gradingSphere r k).exists_relabelling_rowSphere
    (b ∘ Fin.cast hlen.symm) (hb.comp fun _ _ hij => hij) (Equiv.refl _)
  have hget : ∀ j, R.ends.get j = (gradingColour r k ((gradingSlots k).get (Fin.cast h j)),
      ![false, false, true] ((gradingSlots k).get (Fin.cast h j))) := fun j => by
    have hj : L.pointEquiv (Fin.cast h j) = j := hL j
    have hc := L.colour_eq (Fin.cast h j)
    have hs := L.sign_eq (Fin.cast h j)
    rw [hj] at hc hs
    refine Prod.ext hc ?_
    change (!(R.ends.get j).2) = ![true, true, false] ((gradingSlots k).get (Fin.cast h j)) at hs
    revert hs
    generalize (gradingSlots k).get (Fin.cast h j) = i
    cases (R.ends.get j).2 <;> fin_cases i <;> simp
  have hends : R.ends = gradingEnds r k := List.ext_get (h.trans hlen.symm) fun n h₁ h₂ => by
    refine (hget ⟨n, h₁⟩).trans ?_
    simp [gradingEnds]
    exact ⟨rfl, rfl⟩
  refine ⟨R, hends, fun j => hplace j, fun j g hg => ?_, ⟨L.symm⟩⟩
  have hw := R.weightDegree_degree j
  rw [hget j] at hg hw
  exact weightDegree_gradingColour_unique k _ hg hw

end SphereRow

/-- A simply connected surface with a point of no integral degree is relabelled to the sphere of a
row at given places whose first end has no integral degree. -/
theorem DecoratedSurface.IsNonIntegralConnected.exists_relabelling_rowSphere
    {T : DecoratedSurface r} (hT : T.IsNonIntegralConnected)
    [SimplyConnectedSpace T.surface.carrier] {x : Fin T.numPoints → ℝ} (hx : StrictMono x) :
    ∃ (R : SphereRow r) (h : R.ends.length = T.numPoints) (h₀ : 0 < R.ends.length),
      (∀ j, R.place j = x (Fin.cast h j)) ∧
        (∀ d, weightDegree d (R.ends.get ⟨0, h₀⟩).1 → ∀ n : ℤ,
          d ≠ QuotientAddGroup.mk (n : ℂ)) ∧
        (∀ n : ℤ, R.degree ⟨0, h₀⟩ ≠ QuotientAddGroup.mk (n : ℂ)) ∧
          Nonempty (Relabelling T R.sphere) := by
  obtain ⟨j₀, hj₀⟩ := hT.exists_point
  obtain ⟨R, h, L, hplace, hL⟩ := T.exists_relabelling_rowSphere x hx
    (Equiv.swap ⟨0, j₀.pos⟩ j₀)
  have h₀ : 0 < R.ends.length := h.symm ▸ j₀.pos
  have hfirst : (R.ends.get ⟨0, h₀⟩).1 = T.colour j₀ := by
    have hj : L.pointEquiv j₀ = ⟨0, h₀⟩ := by
      refine Eq.trans ?_ (hL ⟨0, h₀⟩)
      exact congrArg L.pointEquiv (Equiv.swap_apply_left _ _).symm
    exact (congrArg R.sphere.colour hj).symm.trans (L.colour_eq j₀)
  have hint : ∀ d, weightDegree d (R.ends.get ⟨0, h₀⟩).1 → ∀ n : ℤ,
      d ≠ QuotientAddGroup.mk (n : ℂ) := fun d hd => hj₀ d (hfirst ▸ hd)
  exact ⟨R, h, h₀, hplace, hint, hint _ (R.weightDegree_degree _), ⟨L⟩⟩

end Canon

end
