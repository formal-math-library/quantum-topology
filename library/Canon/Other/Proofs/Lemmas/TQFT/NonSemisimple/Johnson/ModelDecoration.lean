import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelColours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelDegrees
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelSite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Meridians
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopClasses

/-!
# The colours of a decorated surface in the place of the model

The legs through the points carry the ends of the points of the surface and of the grading sphere,
and an irrational class gives the edges of the pair, the loops and the circles parameters of
degrees without integers.

## Main definitions

* `Canon.JohnsonModel.ModelPlacement.ends`: the ends of the legs through the points.

## Main results

* `Canon.JohnsonModel.ModelPlacement.ofFn_ends`
* `Canon.JohnsonModel.ModelPlacement.exists_degreeParameters`
* `Canon.JohnsonModel.ModelPlacement.abs_pointTrack_sub_le`: the last tracks run through the box.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.JohnsonModel.ModelPlacement

open UnrolledWeightModule
open HandlebodyProfile (Surface)
open RegularFunction (incl)
open DecoratedSurface (gradingSlots gradingSphere)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {l : Layout} {k : ℤ}
  (M : ModelPlacement S l k)

/-- The ends of the legs through the points: those of the union with the sphere, read upwards. -/
def ends (i : Fin l.points) : TangleEnd (UnrolledWeightModule r) :=
  ((S.disjointUnion (gradingSphere r k)).colour (i.cast M.points_eq),
    !(S.disjointUnion (gradingSphere r k)).sign (i.cast M.points_eq))

lemma ofFn_ends : List.ofFn M.ends = S.pointEnds ++ gradingEnds r k := by
  rw [← DecoratedSurface.pointEnds_disjointUnion, DecoratedSurface.pointEnds]
  exact List.ofFn_congr M.points_eq _

lemma ends_index (i : Fin S.numPoints) : M.ends (M.index i) = (S.colour i, !S.sign i) := by
  show (Sum.elim S.colour _ (finSumFinEquiv.symm (Fin.castAdd _ i)),
    !Sum.elim S.sign _ (finSumFinEquiv.symm (Fin.castAdd _ i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma ends_slotIndex (i : Fin (gradingSlots k).length) :
    M.ends (M.slotIndex i) =
      ((gradingSphere r k).colour i, !(gradingSphere r k).sign i) := by
  show (Sum.elim _ (gradingSphere r k).colour
      (finSumFinEquiv.symm (Fin.natAdd S.numPoints i)),
    !Sum.elim _ (gradingSphere r k).sign (finSumFinEquiv.symm (Fin.natAdd S.numPoints i))) = _
  erw [finSumFinEquiv_symm_apply_natAdd]
  rfl

include M in
/-- The tracks of the points of the surface run before the box. -/
theorem pointTrack_le {j : ℕ} (hj : j < S.numPoints) :
    l.pointTrack j ≤ boxMid l k - 3 / 2 * boxStep l k := by
  have h : (j : ℝ) + 1 ≤ S.numPoints := by exact_mod_cast hj
  have hN : (l.points : ℝ) = S.numPoints + (gradingSlots k).length := by
    exact_mod_cast M.points_eq
  rw [boxMid, pointTrack_pred M.points_eq, boxStep, Layout.pointTrack]
  by_cases hk : k = 0 <;> simp only [gradingSlots, hk, if_true, if_false, List.length_cons,
    List.length_nil] at hN ⊢ <;> push_cast at hN <;>
    field_simp <;> linarith

include M in
/-- The tracks of the points of the sphere run through the middle of the box. -/
theorem abs_pointTrack_sub_le {j : ℕ} (h₀ : S.numPoints ≤ j) (h₁ : j < l.points) :
    |l.pointTrack j - boxMid l k| ≤ boxStep l k := by
  have h : (S.numPoints : ℝ) ≤ j := by exact_mod_cast h₀
  have h' : (j : ℝ) + 1 ≤ l.points := by exact_mod_cast h₁
  have hN : (l.points : ℝ) = S.numPoints + (gradingSlots k).length := by
    exact_mod_cast M.points_eq
  rw [boxMid, pointTrack_pred M.points_eq, boxStep, Layout.pointTrack, abs_le]
  by_cases hk : k = 0 <;> simp only [gradingSlots, hk, if_true, if_false, List.length_cons,
    List.length_nil] at hN ⊢ <;> push_cast at hN <;>
    constructor <;> field_simp <;> linarith

/-- A loop beyond the abscissa one that is not null-homologous in the surface has an irrational
value under every class that agrees there with that of an irrational surface. -/
theorem irrational_loop (hω : S.IsIrrational)
    {φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hφ : ∀ (γ : C(Circle, ↥(range (crossPoint l))ᶜ)) (γS : C(Circle, S.Punctured)),
      (∀ z, M.toModel (γS z) = γ z) → (∀ z, 1 ≤ incl (γ z).1 0) →
        φ (loopHomologyClass γ) =
          RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γS))
    {γ : C(Circle, ↥(range (crossPoint l))ᶜ)} (γ₀ : C(Circle, Surface l.genus))
    (hγ₀ : ∀ z, γ₀ z = (γ z : Surface l.genus)) (hfar : ∀ z, 1 ≤ incl (γ₀ z) 0)
    (hne : loopHomologyClass γ₀ ≠ 0) (t : ℚ) :
    φ (loopHomologyClass γ) ≠ QuotientAddGroup.mk (t : ℂ) := by
  obtain ⟨γS, h, ht⟩ := exists_irrational_value hω M.toModel
    (fun i => by rw [(M.apply_point i).1]; exact incl_crossPoint_zero_lt l _) γ₀ hfar hne
  rw [hφ γ γS (fun z => (h z).trans (hγ₀ z)) fun z => hγ₀ z ▸ hfar z]
  exact ht t

/-- **The parameters of the colours.** A class that agrees with an irrational one beyond the
abscissa one gives the pair an irrational parameter and the loops and circles parameters that are
no integers. -/
theorem exists_degreeParameters (hω : S.IsIrrational)
    {φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hφ : ∀ (γ : C(Circle, ↥(range (crossPoint l))ᶜ)) (γS : C(Circle, S.Punctured)),
      (∀ z, M.toModel (γS z) = γ z) → (∀ z, 1 ≤ incl (γ z).1 0) →
        φ (loopHomologyClass γ) =
          RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γS)) :
    ∃ (a : ℂ) (j β : Fin l.genus → ℂ), (∀ t : ℚ, a ≠ t) ∧ (∀ i, ∀ n : ℤ, j i ≠ n) ∧
      (∀ i, ∀ n : ℤ, β i ≠ n) ∧
      weightDegree (-φ (loopHomologyClass (legLoop l ⟨l.pair, l.pair_lt⟩)))
        (highestWeightModule r a) ∧
      (∀ i, weightDegree (-φ (loopHomologyClass (legLoop l i))) (highestWeightModule r (j i))) ∧
      ∀ i, φ (loopHomologyClass (holeLoop l i)) = QuotientAddGroup.mk (β i) := by
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z =>
    ⟨Complex.arg z / (2 * π), by
      rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_arg]⟩
  have hleg : ∀ i (t : ℚ), φ (loopHomologyClass (legLoop l i)) ≠ QuotientAddGroup.mk (t : ℂ) :=
    fun i t => M.irrational_loop hω hφ ⟨fun z => (legLoop l i z : Surface l.genus), by fun_prop⟩
      (fun _ => rfl) (fun z => by
        obtain ⟨u, rfl⟩ := hsurj z
        show 1 ≤ incl (legLoop l i (Circle.exp (2 * π * u)) : Surface l.genus) 0
        rw [legLoop_exp]
        linarith [two_le_arcCurve l i u])
      (StandardSurface.loopHomologyClass_arcBand_ne_zero i.2 false fun u => legLoop_exp l i u) t
  have hhole : ∀ i (t : ℚ), φ (loopHomologyClass (holeLoop l i)) ≠ QuotientAddGroup.mk (t : ℂ) :=
    fun i t => M.irrational_loop hω hφ ⟨fun z => (holeLoop l i z : Surface l.genus), by fun_prop⟩
      (fun _ => rfl) (fun z => by
        obtain ⟨u, rfl⟩ := hsurj z
        show 1 ≤ incl (holeLoop l i (Circle.exp (2 * π * u)) : Surface l.genus) 0
        rw [incl_holeLoop_exp]
        simp
        linarith [Real.neg_one_le_cos (2 * π * u), (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)])
      (StandardSurface.loopHomologyClass_holeCircle_ne_zero i.2 fun u => incl_holeLoop_exp l i u) t
  have hneg : ∀ i (t : ℚ), -φ (loopHomologyClass (legLoop l i)) ≠ QuotientAddGroup.mk (t : ℂ) :=
    fun i t e => hleg i (-t) (by rw [Rat.cast_neg, QuotientAddGroup.mk_neg, ← e, neg_neg])
  choose aa haa hdeg using fun i => exists_parameter (r := r) (hneg i)
  choose β hβ using fun i => QuotientAddGroup.mk_surjective (φ (loopHomologyClass (holeLoop l i)))
  refine ⟨aa ⟨l.pair, l.pair_lt⟩, aa, β, haa _, fun i n => ne_intCast_of_irrational (haa i) n,
    fun i n e => hhole i n ?_, hdeg _, hdeg, fun i => (hβ i).symm⟩
  rw [← hβ i, e]
  simp

end Canon.JohnsonModel.ModelPlacement

end
