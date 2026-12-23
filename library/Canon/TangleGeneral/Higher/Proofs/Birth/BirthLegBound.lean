import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegFrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegWalls

/-!
# The second derivatives of the straight move over the walls of the new leg

On the way out to the walls the intervals of the last time of the new leg stay.  So where straight
lines from the profiles take values over the walls, or the axis of the frame at some time is in
their box, second derivatives over the magnification are allowed for the data of the leg.

## Main results

* `TangleGeneral.Higher.birthLegWalls_last`: the intervals of the last time stay.
* `TangleGeneral.Higher.mem_boundSet_birthLegWalls`: **they are allowed over the walls.**
* `TangleGeneral.Higher.mem_boundSet_axisPoint_birthLegWalls`: **along the axes of the frames.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)
  (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
  (s : ExtSimplex L.unop.len)

/-- **The intervals of the last time stay** on the way out to the walls. -/
theorem birthLegWalls_last (j : Fin ((d.unop (Fin.last (k + n))).len + 1)) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let W := birthLegWalls h hn hπ hB hBP hall T hg hax hi
      (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
      (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s) u v z
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    (W (Fin.last (k + n))).a j s = (J (Fin.last (k + n))).a j s ∧
      (W (Fin.last (k + n))).b j s = (J (Fin.last (k + n))).b j s := by
  intro flat hflat W J
  simp [W, J, StraightStarts.wallsAt, outIntervals, birthLegStarts, StraightStarts.ofFrameData]
  exact ⟨rfl, rfl⟩

/-- **Second derivatives over the magnification are allowed over the walls** where straight lines
from the profiles take values there. -/
theorem mem_boundSet_birthLegWalls {t Y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let W := birthLegWalls h hn hπ hB hBP hall T hg hax hi
      (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
      (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s) u v z
    let D := birthLegData h hn hπ hB hBP hall z
    let μ := birthLegProfile h hn hπ hB hBP hall z
    (1 - t) * μ (Y, s.1) + t * modelProfile μ (Y, s.1) ∈
        Ioo ((W (Fin.last (k + n))).a 0 s) ((W (Fin.last (k + n))).b (Fin.last _) s) →
      ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ (1 - t) * μ (x, s.1) + t * modelProfile μ (x, s.1)) Y),
        ∀ c₀, (s, c / birthLegScale h hn hπ hB hBP hall flat hflat z s) ∈
          (birthFrame ax hi D (birthSlopeAt ax hi D g) c₀ μ).boundSet ax g
            (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2 := by
  intro flat hflat W D μ hY c hc c₀
  refine mem_boundSet_birthLeg h hn hπ hB hBP hall T z hax hg hi s ht ?_ hc c₀ μ
  rw [← (birthLegWalls_last h hn hπ hB hBP hall T hg hax hi u v z s 0).1,
    ← (birthLegWalls_last h hn hπ hB hBP hall T hg hax hi u v z s (Fin.last _)).2]
  exact hY

/-- **Along the axes of the frames** at any time, where they are in the box of the walls. -/
theorem mem_boundSet_axisPoint_birthLegWalls {τ Y : ℝ} :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let W := birthLegWalls h hn hπ hB hBP hall T hg hax hi
      (fun z ↦ isFrameData_birthLeg h hn hπ hB hBP hall T flat hflat z hax hg hi)
      (fun f z s ↦ birthLegData_map h hn hπ hB hBP hall flat hflat z f s) u v z
    let D := birthLegData h hn hπ hB hBP hall z
    let μ := birthLegProfile h hn hπ hB hBP hall z
    let M := birthLegScale h hn hπ hB hBP hall flat hflat z
    let F := inflectionFrame ax hi g (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T
      (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)) D μ M
    (F.axisPoint ax τ Y s.1, s) ∈ boxFamily W →
      ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ F.profileAt τ x s.1) Y),
        (s, c / M s) ∈ (birthFrame ax hi D (birthSlopeAt ax hi D g) F.centre μ).boundSet ax g
          (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2 := by
  intro flat hflat W D μ M F hY c hc
  have hlast := hY (Fin.last (k + n))
  simp only [StraightFrame.axisPoint] at hlast
  erw [Fin.snoc_last] at hlast
  exact mem_boundSet_birthLegWalls h hn hπ hB hBP hall T hg hax hi u v z s (pieceClock_mem 2 τ)
    hlast c hc F.centre

end TangleGeneral.Higher

end
