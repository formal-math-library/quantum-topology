import Canon.Lemmas.TangleGeneral.AddLinePlane
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.GraphMember

/-!
# The twist of the labels by the loop of the last plane

The plane of the fixed axes and a line turning from the axis of space through the last axis back
to the axis of space is a loop at the base plane.  Following the paths of the labels by it is a map
of marked tangles which keeps the points and the values, so it maps every class to itself.

## Main definitions

* `TangleGeneral.Values.twistPlane j n`: the loop.
* `TangleGeneral.Values.twistMarked j n V`: the twist of marked tangles.
* `TangleGeneral.Values.twistSub`: the twist of a class.

## Main results

* `TangleGeneral.Values.mem_markedSub_twistMarked`: **classes are kept.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Continuous (markedTangles markedSub markProj MarkCondition simplexMembers)
open TangleGeneral.Labels (baseMap pathStart eq_basePoint)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

variable {j n : ℕ}

/-- The turning vectors of the loop. -/
def twistVector (j n : ℕ) (c : ℝ) : Fin (j + 1 + (n + 1)) → ℝ :=
  c • Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1 + (1 - |c|) • Pi.single (topAxis j (n + 1)) 1

/-- The two axes differ. -/
theorem castAdd_ne_topAxis :
    (Fin.castAdd (n + 1) (Fin.last j) : Fin (j + 1 + (n + 1))) ≠ topAxis j (n + 1) :=
  Fin.ne_of_val_ne (by simp [topAxis])

/-- Its vectors are nonzero in the plane of the turning axes. -/
theorem twistVector_mem (c : ℝ) :
    planeVector (twistVector j n c) ∈ (fixedPlane j (n + 1))ᗮ ∧
      planeVector (twistVector j n c) ≠ 0 := by
  refine ⟨mem_orthogonal_fixedPlane.2 fun a => ?_, fun h => ?_⟩
  · have h₁ : fixedAxis (n := n + 1) a ≠ Fin.castAdd (n + 1) (Fin.last j) :=
      Fin.ne_of_val_ne (by simp; omega)
    have h₂ : fixedAxis (n := n + 1) a ≠ topAxis j (n + 1) :=
      Fin.ne_of_val_ne (by simp [topAxis]; omega)
    simp [twistVector, planeVector, h₁, h₂]
  · have h₁ := congrArg (fun v => v (Sum.inr (Fin.castAdd (n + 1) (Fin.last j)))) h
    have h₂ := congrArg (fun v => v (Sum.inr (topAxis j (n + 1)))) h
    simp [twistVector, planeVector, castAdd_ne_topAxis, castAdd_ne_topAxis.symm] at h₁ h₂
    rw [h₁] at h₂
    simp at h₂

/-- **The loop of planes**, from the base plane through that of the last axis to the base plane. -/
def twistPlane (j n : ℕ) (c : ℝ) : TangleGeneral.Continuous.Plane (j + 1) (n + 1) :=
  addLinePlane Hypersurface.finrank_normal ⟨_, (twistVector_mem c).1, (twistVector_mem c).2⟩

/-- It is continuous. -/
theorem continuous_twistPlane : Continuous (twistPlane j n) := by
  refine (continuous_addLinePlane _).comp (Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => i.rec (fun a => a.elim0) fun i => ?_))
    _)
  simp only [twistVector, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-- It starts and ends at the base plane. -/
theorem twistPlane_of_abs_eq_one {c : ℝ} (h : |c| = 1) :
    twistPlane j n c = basePoint 0 (j + 1) (n + 1) := by
  refine eq_basePoint ((toSubmodule_addLinePlane _ _).trans ?_)
  show fixedPlane j (n + 1) ⊔ ℝ ∙ planeVector (twistVector j n c) = _
  rw [← fixedPlane_sup_axis]
  congr 1
  have e : planeVector (twistVector j n c) =
      c • planeVector (Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1) := by
    ext (a | i)
    · exact a.elim0
    · simp [twistVector, planeVector, h]
  rw [e]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c fun e => by simp [e] at h) _

variable (j n) (V : Type) [TopologicalSpace V]

/-- The paths of the labels and the times sent to the paths followed by the loop. -/
def twistFollow (p : Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V) × I) :
    TangleGeneral.Continuous.Plane (j + 1) (n + 1) :=
  if (p.2 : ℝ) ≤ 1 / 2 then p.1.1.2 (Set.projIcc 0 1 zero_le_one (2 * p.2))
  else twistPlane j n (3 - 4 * p.2)

/-- They are continuous. -/
theorem continuous_twistFollow : Continuous (twistFollow j n V) :=
  Continuous.if_le (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_projIcc (h := zero_le_one' ℝ)).comp (by fun_prop))))
    (continuous_twistPlane.comp (by fun_prop)) (by fun_prop) continuous_const fun p hp => by
    show p.1.1.2 (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))) = twistPlane j n (3 - 4 * p.2)
    rw [hp, show (3 : ℝ) - 4 * (1 / 2) = 1 by norm_num, twistPlane_of_abs_eq_one abs_one,
      show Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1 by norm_num, p.1.2]
    rfl

/-- The paths followed by the loop, as a map. -/
def twistFollowMap : C(Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V) × I,
    TangleGeneral.Continuous.Plane (j + 1) (n + 1)) :=
  ⟨twistFollow j n V, continuous_twistFollow j n V⟩

/-- They end at the base plane. -/
theorem twistFollow_one (z : Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V)) :
    twistFollowMap j n V (z, 1) = basePoint 0 (j + 1) (n + 1) := by
  refine (if_neg (show ¬((1 : I) : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
  exact twistPlane_of_abs_eq_one (show |(3 : ℝ) - 4 * ((1 : I) : ℝ)| = 1 by norm_num)

/-- The paths of the labels followed by the loop. -/
def twistPath :
    C(Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V),
      Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V)) :=
  ⟨fun z => ⟨(z.1.1, (twistFollowMap j n V).curry z), twistFollow_one j n V z⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (twistFollowMap j n V).curry.continuous).subtype_mk _⟩

/-- It keeps the starts. -/
theorem pathStart_twistPath (z : Labels.PathSpace (markProj (baseMap 0 (j + 1) (n + 1)) V)) :
    pathStart (markProj (baseMap 0 (j + 1) (n + 1)) V) (twistPath j n V z) =
      pathStart (markProj (baseMap 0 (j + 1) (n + 1)) V) z := by
  show twistFollow j n V (z, 0) = z.1.2 0
  refine (if_pos (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num)).trans ?_
  norm_num

/-- **The twist of the marked tangles.** -/
def twistMarked :
    markedTangles (baseMap 0 (j + 1) (n + 1)) V ⟶ markedTangles (baseMap 0 (j + 1) (n + 1)) V :=
  Labels.Labelled.map (twistPath j n V) (pathStart_twistPath j n V)

variable {j n V} (G : MarkCondition (j + 1) (n + 1) V)

/-- **Every class is kept.** -/
theorem mem_markedSub_twistMarked {d : (Fin (j + 1 + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    {ρ : ((markedTangles (baseMap 0 (j + 1) (n + 1)) V).obj d).obj L}
    (h : (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem ρ) :
    (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem (((twistMarked j n V).app d).app L ρ) := by
  intro s x z hz
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ((twistMarked j n V).app d).app L ρ := ⟨_, rfl⟩
  rw [← hμ] at hz ⊢
  by_cases hx : x ∈ (simplexMembers μ s).base.union
  swap
  · rw [Continuous.label_simplexMembers_of_notMem _ hx] at hz
    exact absurd hz (by simp)
  rw [Continuous.label_simplexMembers_of_mem _ hx, Option.some.injEq] at hz
  subst hμ
  rw [← hz]
  have hU : (simplexMembers (((twistMarked j n V).app d).app L ρ) s).base.union =
      (simplexMembers ρ s).base.union := rfl
  have h' := h s x _ (Continuous.label_simplexMembers_of_mem ρ (hU ▸ hx))
  obtain ⟨v, hv⟩ : ∃ v, v = (ρ.label ⟨(Continuous.toEuclid (j + 1 + (n + 1)) x, s),
      (Continuous.mem_union_stableTuple.1 (hU ▸ hx)).2⟩).1.1.2 := ⟨_, rfl⟩
  rw [← hv, ← hU] at h'
  subst hv
  exact h'

/-- The twist of a class. -/
def twistSub : (markedSub G (baseMap 0 (j + 1) (n + 1))).toDiagram ⟶
    (markedSub G (baseMap 0 (j + 1) (n + 1))).toDiagram :=
  Local.Sub.lift ((markedSub G _).ι ≫ twistMarked j n V) _ fun z =>
    mem_markedSub_twistMarked G z.2

end TangleGeneral.Values
