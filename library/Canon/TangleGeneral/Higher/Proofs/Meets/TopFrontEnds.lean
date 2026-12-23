import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducerEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegWallsFront
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetStarts

/-!
# The ends of the chosen frames over the walls at the top axis

The chosen frames have the inflections at the end at their centres along the axis.  The slopes of
their profiles at the centres are those of the values along the folds at the inflections, continuous
and natural, and along them the moved marks at the points of these frames over walls are read as by
the frames and the source planes are lifts of their planes.  So these are inputs of the move of
marks to the end.

## Main definitions

* `TangleGeneral.Higher.topChoiceSlope`: **the slopes of the profiles at the centres.**
* `TangleGeneral.Higher.topChoiceFactors`: **the factors of their weights.**

## Main results

* `TangleGeneral.Higher.centre_topChoice`: the centres are the inflections at the end.
* `TangleGeneral.Higher.isEndMark_topWallsChoice`: **the marks are read as by the frames.**
* `TangleGeneral.Higher.source_topWallsChoice`: **the source planes lift along the slopes.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The inflection at the end is that of the profile**, where the model is its cubic. -/
theorem StraightFrame.endInflection_eq {k n i l : ℕ} {F : StraightFrame k n i l}
    (hm : F.model = modelProfile F.profile)
    {u : Fin (l + 1) → ℝ} {x₀ : ℝ} (hx : IsInflectedProfile (fun X ↦ F.profile (X, u)) x₀) :
    F.endInflection u = x₀ := by
  have hx' : IsInflectedProfile (fun X ↦ F.model (X, u)) x₀ :=
    hm ▸ (isInflectedProfile_modelProfile hx).1
  exact hx'.spanInflection_eq rfl

variable {k m : ℕ} {p : Fin (m + 2)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hp : (p : ℕ) = m + 1) {a₀ : ι} (hg : g a₀ = 1)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))
  {L : SimplexCategoryᵒᵖ}

/-- **Their centres along the axis are the inflections at the end.** -/
theorem centre_topChoice
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) :
    let F := (topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z
    F.centre s.1 ax = F.endInflection s.1 := by
  intro F
  let S := topChoiceStarts h hπ hB hBP hall T hp hg hax
  obtain ⟨-, hd, hm, -⟩ := (isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z
    ).walled_in_fields (S.isStraightFrame z) hax (Nat.succ_pos m) (S.reads z) hp
  exact (StraightFrame.endInflection_eq hm (hd s).1.1).symm

/-- **The slopes of the profiles at the centres.** -/
def topChoiceSlope
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    C(ExtSimplex L.unop.len, ℝ) :=
  let S := topChoiceStarts h hπ hB hBP hall T hp hg hax
  ⟨fun s ↦ deriv (fun Y ↦ (S.frame z).profile (Y, s.1)) ((S.frame z).centre s.1 ax),
    by
      have e := (contDiff_iteratedDeriv_slice (S.isStraightFrame z).contDiff_profile 1).comp
        ((contDiff_pi.1 (S.isStraightFrame z).contDiff_centre ax).prodMk contDiff_id)
      simp only [iteratedDeriv_one, Function.comp_def, id_eq] at e
      exact e.continuous.comp continuous_subtype_val⟩

/-- They commute with maps of vertices. -/
theorem topChoiceSlope_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len) :
    topChoiceSlope h hπ hB hBP hall T hp hg hax
        ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      topChoiceSlope h hπ hB hBP hall T hp hg hax z (ExtSimplex.map f.unop.toOrderHom s) :=
  congrArg (fun G : StraightFrame k (m + 1) (m + 1) 0 ↦
      deriv (fun Y ↦ G.profile (Y, 0)) (G.centre 0 ax))
    (((topChoiceStarts h hπ hB hBP hall T hp hg hax).natural f z).2 s).1

/-- **They are the slopes of the values along the folds** at the inflections. -/
theorem topChoiceSlope_eq
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) :
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T
      (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax))).app L z)
    topChoiceSlope h hπ hB hBP hall T hp hg hax z s =
      deriv (fun Y ↦ foldValue σ (Y, s)) (foldInflection σ s) := by
  intro σ
  let S := topChoiceStarts h hπ hB hBP hall T hp hg hax
  have hS := isStraightStart_topChoice h hπ hB hBP hall T hp hg hax z
  obtain ⟨-, hc, -⟩ := hS.spec (S.isStraightFrame z) hax (Nat.succ_pos m) (S.reads z) hp
  show deriv (fun Y ↦ (S.frame z).profile (Y, s.1)) ((S.frame z).centre s.1 ax) = _
  rw [hc s, HasMemberCharts.foldInflection_eq (Nat.le_add_left 1 m)
    (isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax (topLegFlat h hπ hB hBP hall hp hg hax)
      (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z).hasMemberCharts
    (hS.inflection s)]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds (hS.centre_mem s).1 (hS.centre_mem s).2] with Y hY
  exact (birthLegProfile_eq_foldValue h (Nat.le_add_left 1 m) hπ hB hBP hall T
    (topLegFlat h hπ hB hBP hall hp hg hax)
    (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) z s Y hY).2

/-- **The factors of the halves of the weights of the data.** -/
def topChoiceFactors : CoordinateFactors k (m + 1) T :=
  CoordinateFactors.ofHalfWeights
    (fun E s ↦ (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E) s).mark.2.2)
    (fun E ↦ by
      choose G hG hGe using (isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E)).isSmoothFamily.weight
      exact ⟨fun u r ↦ G r u, contDiff_pi.2 hG, fun s ↦ funext fun r ↦ hGe r s⟩)
    (fun e ↦ by rw [e]) fun f E s ↦ by
      rw [T.toSimplex_comap, (birthLegData_map h (Nat.le_add_left 1 m) hπ hB hBP hall
        (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E) f s).1]

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤ u.value z s)

/-- **The marks at their points are read as by the frames** along the slopes. -/
theorem isEndMark_topWallsChoice (E : T.Data L) (s : ExtSimplex L.unop.len) :
    ∃ ε, ((topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).frame E).IsEndMark ax s.1
      (topBirthSlopeAt ax (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E)) g)
      g (topChoiceSlope h hπ hB hBP hall T hp hg hax (T.toSimplex E) s) ε
      ((topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice.sourceMark E s) := by
  have hd := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
    (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)
    (T.toSimplex E)
  refine ⟨(birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E) s).topFactor, ?_⟩
  rw [topChoiceSlope_eq, show (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu
    ).toGraphChoice.sourceMark E s = _ from value_moveSource_one _ _ _]
  exact hd.isEndMark s

/-- **The source planes are lifts of the planes along the slopes.** -/
theorem source_topWallsChoice (E : T.Data L) (s : ExtSimplex L.unop.len)
    (w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2)))) :
    let C := topWallsChoice h hπ hB hBP hall T hp hg hax u v hu
    (pathStart (markProj π (Mark k (m + 1)))
        ((C.source E).label ⟨(C.point E s, s), C.point_mem E s⟩)).1 w = 0 ↔
      ∃ x, (C.frame E).plane s.1 x = x ∧ euclidVectorL (k + (m + 2))
        (slopeLift ax (topChoiceSlope h hπ hB hBP hall T hp hg hax (T.toSimplex E) s) *ᵥ x) =
          w := by
  intro C
  rw [topChoiceSlope_eq]
  exact (isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
    (topLegFlat h hπ hB hBP hall hp hg hax) (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax)
    (T.toSimplex E)).toIsInflectionData.source_lift (Nat.le_add_left 1 m) hax
      (fun y ↦ topInflectionFrame_plane ax g _ _ _ _ s y) w

/-- **The factors are those of the weights of the marks** at the points. -/
theorem factor_topChoiceFactors (E : T.Data L) (s : ExtSimplex L.unop.len) :
    (topChoiceFactors h hπ hB hBP hall T hp hg hax).factor E s.1 = halfWeightFactor
      ((topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice.sourceMark E s).2.2 := by
  rw [show (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu
    ).toGraphChoice.sourceMark E s = _ from value_moveSource_one _ _ _]
  exact (congrArg (fun t ↦ halfWeightFactor (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall
    (T.toSimplex E) t).mark.2.2) (toSimplex_val s)).trans (congrArg halfWeightFactor
      ((isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax (topLegFlat h hπ hB hBP hall hp hg hax)
        (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E)).weight_eq s).symm)

end TangleGeneral.Higher

end
