import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsMem
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameMem
import Canon.TangleGeneral.Higher.Proofs.Birth.TopLegBound
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFrontWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegFront

/-!
# The second derivatives along the straight move of the middle leg at the top axis

With the margins of the leg at the top axis the magnification is allowed by those of the straight
move, and the levels of the squeezed windows are within those reached.  So along the axes in boxes
within these windows the second derivatives of the profiles on the way, over the magnification, are
allowed for the data, and the straight move over the walls stays in the part at the births and its
new middle where its start does.

## Main results

* `TangleGeneral.Higher.mem_boundSet_topBirthLeg`: **the second derivatives are allowed.**
* `TangleGeneral.Higher.frameGraph_topLegWalls_mem`: **the straight move over the walls stays.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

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

/-- **Second derivatives of the profiles on the way, over the magnification, are allowed** for the
data along the axes in boxes within the windows squeezed again, with the margins of the leg. -/
theorem mem_boundSet_topBirthLeg {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L.unop.len) {kk : Fin (k + (m + 2)) → ℕ}
    {J : ∀ a, IntSimplex (kk a) L.unop.len} {τ Y c : ℝ} :
    let hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
    let flat := topLegFlat h hπ hB hBP hall hp hg hax
    let hflat := isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax
    let I := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
    let D := birthLegData h hn hπ hB hBP hall z
    let μ := birthLegProfile h hn hπ hB hBP hall z
    let F := topInflectionFrame ax g σ D μ (birthLegScale h hn hπ hB hBP hall flat hflat z)
    (I (Fin.last (k + (m + 1)))).a 0 s ≤ (J (Fin.last (k + (m + 1)))).a 0 s →
    (J (Fin.last (k + (m + 1)))).b (Fin.last _) s ≤
      (I (Fin.last (k + (m + 1)))).b (Fin.last _) s →
    (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J →
    c ∈ uIcc 0 (deriv (deriv fun W ↦ F.profileAt τ W s.1) Y) →
      (s, c / birthLegScale h hn hπ hB hBP hall flat hflat z s) ∈
        (topBirthFrame ax D (topBirthSlopeAt ax D g) F.centre μ).boundSet ax g
          (fun t ↦ (D t).covectorRead ax le_rfl) fun t ↦ (D t).mark.2.2 := by
  intro hn flat hflat I σ D μ F hlo hhi hY hc
  let r := birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB
    (SimplexData.self (birthPart π p (IsPairClass g p) B IsStarMember d).toSSet)
  obtain ⟨τ', J₀, T₀, hν⟩ := exists_isShrunkAcross_birthLeg h hn hπ hB hBP hall T flat hflat z
  obtain ⟨h₁, h₂⟩ := (hν.bounds (nonempty_foldStar_squeezeAgainMap
    (isBirthSubpart_inf_newPart h hBP) T hn _
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z).some s).1
  obtain ⟨-, -, -, hΛ⟩ := legMagnification_spec r
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    flat hflat z s.1
  rw [simplexPoint_val] at hΛ
  exact mem_boundSet_topInflectionFrame_of_mem_boxFamily r
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (exists_memberChart_birthNewMap h hn hπ hB) hp hg hax z σ hΛ.2 rfl (h₁.trans hlo)
    (hhi.trans h₂) hY hc

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- **The straight move of the frames of the leg over the walls stays** in the part at the births
and its new middle, where its graph at the time zero does and the radius is above the bound of the
models. -/
theorem frameGraph_topLegWalls_mem :
    let flat := topLegFlat h hπ hB hBP hall hp hg hax
    let hflat := isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax
    let r := squeezeAgainMap T
      (birthLegAcrossStage h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat)
    let hdata := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d
        ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
      isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax flat hflat z
    let hnat := fun {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
        (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s ↦
      birthLegData_map h (Nat.le_add_left 1 m) hπ hB hBP hall flat hflat z f s
    let hprof := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d
        ⊓ newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s ↦
      birthLegProfile_eq_foldValue h (Nat.le_add_left 1 m) hπ hB hBP hall T flat hflat z s
    let S := topLegStarts h hπ hB hBP hall T hp hg hax hdata hnat
    let b := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
      birthLegMark h (Nat.le_add_left 1 m) hπ hB hBP hall flat hflat z
    ∀ (hu : ∀ {L} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
        (S.frame z).endReach (S.intervals z) s ≤ u.value z s),
    let hplaced := fun {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
        (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
          newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
      isPlanePlaced_topLegWalls h hπ hB hBP hall T hp hg hax hdata hnat hprof u v hu w z
    ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    frameGraph (hdata z).isStraightFrame (hplaced (fun _ ↦ 0) z) (markTwistAction k (m + 1))
        (markedFamily r b z)
        (inflectionSource (Nat.le_add_left 1 m) (hdata z).hasMemberCharts
          (hdata z).exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 m) (hdata z).hasMemberCharts
          (hdata z).exists_inflection)
        ((hdata z).isSource hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L →
    ∀ w : Fin (L.unop.len + 1) → ℝ,
    frameGraph (hdata z).isStraightFrame (hplaced w z) (markTwistAction k (m + 1))
        (markedFamily r b z)
        (inflectionSource (Nat.le_add_left 1 m) (hdata z).hasMemberCharts
          (hdata z).exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 m) (hdata z).hasMemberCharts
          (hdata z).exists_inflection)
        ((hdata z).isSource hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  intro flat hflat r hdata hnat hprof S b hu hplaced L z hzero w
  have hS := fun {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) ↦
    isStraightStart_topLeg h hπ hB hBP hall T hp hg hax hdata hprof z
  obtain ⟨t, t', g₁, g₂, hμ, hν, hgap, hwin, hv, hv'⟩ :=
    S.exists_isStraightFold_walls u v hax (Nat.le_add_left 1 m) (p := p) hp hS hu z
  refine (hdata z).frameGraph_mem_inf_newPart hax hg h hBP hB hall hπ hp (hplaced w z)
    (hplaced _ z) hzero hμ hν hgap hwin hv hv'
    (S.axisPoint_mem_walls u v hax (Nat.le_add_left 1 m) (p := p) hp hS hu z w)
    fun s Y hY c hc ↦ mem_boundSet_topBirthLeg h hπ hB hBP hall T hp hg hax z s ?_ ?_ hY hc
  all_goals simp [topLegWalls, StraightStarts.wallsAt, outIntervals, topLegStarts,
    StraightStarts.ofTopFrameData]

end TangleGeneral.Higher
