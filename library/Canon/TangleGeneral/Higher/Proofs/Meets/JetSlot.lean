import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Higher.Proofs.Meets.JetMember
import Canon.TangleGeneral.Higher.Proofs.Meets.JetSpace
import Canon.TangleGeneral.Higher.Proofs.Meets.JetTurns
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotTurn

/-!
# The families of a slot of jets are read by their turns

Families of jets over paths of frames with smooth starting jets give families of each slot of the
first cells in a meet, naturally: the saddles of the jets with the paths whose factors are undone.
At the centres the weights of the marks put the factors back, so the slot reads these families by
the turns of their paths.

## Main definitions

* `TangleGeneral.Higher.jetFamilyOf`: the family of jets of a simplex.
* `TangleGeneral.Higher.jetToSlot`: **the families of a slot of jets.**

## Main results

* `TangleGeneral.Higher.jetToSlot_slotTurnReading`: **they are read by their turns.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (baseMap pathStart)
open TangleGeneral.Generation (OffBoundary smoothPart)
open TangleGeneral.Continuous

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ} (hp : (p : ℕ) ≤ m)

variable (p g s) in
/-- The families with smooth starting jets. -/
abbrev jetSet : SSet.{0} :=
  smoothPart (meetJetRead p (fun i : s ↦ g i) hp)

variable {hp} {L L' : SimplexCategoryᵒᵖ} (x : (jetSet p g s hp).obj L)

/-- The jets over paths of frames of a simplex. -/
abbrev jetsOf : C(ExtSimplex L.unop.len, MeetJets p (fun i : s ↦ g i) hp) :=
  x.1

/-- **The family of jets of a simplex.** -/
def jetFamilyOf : JetFamily (show (p : ℕ) + 1 ≤ m + 1 by omega) (fun i : s ↦ g i) L.unop.len where
  jet r := (startDir (jetsOf x r).1.1, (jetsOf x r).1.2)
  smooth := x.2
  isMeetJet r := (jetsOf x r).2
  injective r := injective_startDir (jetsOf x r).1.1

/-- Its paths of frames with the factors undone. -/
def jetUndone : C(ExtSimplex L.unop.len, CapFrames k (m + 1)) :=
  ⟨fun r ↦ undoneFrames ((jetsOf x r).1.1, (jetsOf x r).1.2.1),
    continuous_undoneFrames (continuous_subtype_val.comp (jetsOf x).continuous).fst
      (continuous_subtype_val.comp (jetsOf x).continuous).snd.fst fun r ↦ (jetsOf x r).2.pos⟩

/-- They start at the planes of the jets. -/
theorem jetUndone_zero (r : ExtSimplex L.unop.len) :
    (jetUndone x r).1 0 = (jetFamilyOf x).tangent r :=
  undoneFrames_zero _ (jetsOf x r).2.pos _

variable (hone : ∃ i : s, g i = 1) {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K)

variable (hp) in
/-- **The families of a slot of jets.** -/
def jetToSlot : jetSet p g s hp ⟶ meetSlot p g s t where
  app L := TypeCat.ofHom fun x ↦ (jetFamilyOf x).slotMember t hone (jetUndone x)
    (jetUndone_zero x) (isGoodOffHorizontal_classCondition _ _)
    (good_middleMeet_of_filtrationCondition (g := g) (a := s))
  naturality L L' f := by
    ext x
    exact ((jetFamilyOf x).slotMember_map t hone (jetUndone x) (jetUndone_zero x) f
      (h₀ := isGoodOffHorizontal_classCondition _ _)
      (hle := good_middleMeet_of_filtrationCondition (g := g) (a := s))
      (x' := jetUndone ((jetSet p g s hp).map f x)) (fun _ ↦ rfl)
      (jetUndone_zero ((jetSet p g s hp).map f x))).symm

variable (hp) in
/-- **They are read by their turns.** -/
theorem jetToSlot_slotTurnReading :
    jetToSlot hp hone t ≫ slotTurnReading hone t =
      (smoothPart (meetJetRead p (fun i : s ↦ g i) hp)).ι ≫
        extSing.map (meetJetTurn p (fun i : s ↦ g i) hp hone) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ContinuousMap.ext fun r ↦ Subtype.ext ?_
  let z := jetFamilyOf x
  refine (slotTurnReading_labelled hone t ((jetToSlot hp hone t).app L x) r (z.saddle hone)
    ((z.isThin_saddle_slot t hone).isPlacedIn (show (p : ℕ) + 1 ≤ m + 1 by omega)) (z.label hone (jetUndone x))
    (z.toSubmodule_label hone (jetUndone x) (jetUndone_zero x)) rfl
    ((z.isThin_saddle_slot t hone).isCentredFamily (show (p : ℕ) + 1 ≤ m + 1 by omega)) (f := jetUndone x r)
    (w := z.mark hone r) fun q hq he ↦ ?_).trans ?_
  · subst hq
    exact ⟨rfl, fun τ ↦ DFunLike.congr_fun (z.path_label_centre hone (jetUndone x) q he) τ⟩
  · exact normalTurn_plane_undoneFrames _ _

end TangleGeneral.Higher

end
