import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Cover.Steps
import Canon.TangleGeneral.Higher.Proofs.PairCover

/-!
# The steps of the filtration by the index from covers by classes with pairs

Let a step of the filtration of the marked tangles by the index be covered by countably many open
classes, and let each finite meet of these be the smaller step with families of cancelling pairs
attached, seen from a target.  Then maps over unit data extend along the step.  The maps over the
unit data of every class lie over the unit data of every family whose members agree, up to
homotopy, with members of the classes, so of every meet.

## Main results

* `TangleGeneral.Higher.classesOver_pointClasses_subset_of_members`: the unit data of meets.
* `TangleGeneral.Higher.extendsOver_of_coveredStep`: extensions along a covered step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (pairRegion)
open CobordismGeneral.Generation (cubeOld cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Diagram Sub classesOver pointClasses ExtendsOver)
open TangleGeneral.Values (shape shapeMap plane cubeReading cubeUnitClasses IsBirth
  IsMirroredBirth shiftedCorner regionCorner)
open TangleGeneral.Continuous (MarkCondition markedSub markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

section Members

variable {J : Type} [SmallCategory J] {O X Z : J ⥤ SSet.{0}} {T : Set (SSet.π₀ (mapSpace O Z))}

/-- Families whose members are joined to members of other families put the maps over the chosen
components as these do. -/
theorem classesOver_pointClasses_subset_of_members {ι : Type*} {B : ι → SSet.{0}}
    (w : ∀ i, O ⋙ tensorRight (B i) ⟶ X) {B' : SSet.{0}} (w' : O ⋙ tensorRight B' ⟶ X)
    (h : ∀ b : B' _⦋0⦌, ∃ i, ∃ a : (B i) _⦋0⦌,
      SSet.π₀.mk ((Local.member O X B').app (op ⦋0⦌) (b, mapSpace.ofHom w')) =
        SSet.π₀.mk ((Local.member O X (B i)).app (op ⦋0⦌) (a, mapSpace.ofHom (w i)))) :
    (⋂ i, classesOver Z (w i) (pointClasses Z T (B i))) ⊆
      classesOver Z w' (pointClasses Z T B') := by
  intro c hc
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨φ, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [Local.mk_mem_classesOver, Local.mk_mem_pointClasses]
  intro b
  obtain ⟨i, a, e⟩ := h b
  have hi := Set.mem_iInter.1 hc i
  rw [Local.mk_mem_classesOver, Local.mk_mem_pointClasses] at hi
  have hcomp : ∀ {L : SSet.{0}} (v : O ⋙ tensorRight L ⟶ X) (x : L _⦋0⦌),
      (Local.member O Z L).app (op ⦋0⦌)
          (x, (mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom φ)) =
        (mapSpace.postcomp O φ).app (op ⦋0⦌)
          ((Local.member O X L).app (op ⦋0⦌) (x, mapSpace.ofHom v)) := fun v x ↦ by
    rw [Canon.mapSpace.precomp_ofHom, ← Canon.mapSpace.postcomp_ofHom v φ]
    exact Values.member_app_postcomp _ φ x
  have e' := congrArg (SSet.mapπ₀ (mapSpace.postcomp O φ)) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hcomp, ← hcomp] at e'
  rw [e']
  exact hi a

end Members

variable {k m : ℕ} {C : Diagram (k + (m + 2))} (hC : IsTangleTarget k C)

/-- **Maps over the unit data extend along a step covered by classes with pairs.** -/
theorem extendsOver_of_coveredStep (l : ℕ) (Gs : ℕ → MarkCondition k (m + 2) (Mark k (m + 1)))
    (hs : ∀ i, (Gs i).scale = (filtrationCondition k (m + 1) l).scale)
    (hG : ∀ i, (Gs i).IsOpenCondition)
    (hle : ∀ i U e v, (Gs i).Good U e v → (filtrationCondition k (m + 1) (l + 1)).Good U e v)
    (hcov : (filtrationCondition k (m + 1) (l + 1)).IsCoveredBy Gs)
    {T : Set (SSet.π₀ (mapSpace (markedPart k (m + 1) l).toDiagram
      (Canon.InjectiveReplacement.obj C)))}
    (h : ∀ v : Finset ℕ, v.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
      (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l) (Gs := Gs)
        (baseMap 0 k (m + 2)) hs {v})) :
    ExtendsOver (Canon.InjectiveReplacement.obj C) T
      (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ)) :=
  Continuous.extendsOver_of_classes hs (isOpenCondition_filtrationCondition k (m + 1) l) hG
    (isOpenCondition_filtrationCondition k (m + 1) (l + 1))
    (fun _ _ _ ↦ filtrationCondition_mono) hle hcov
    (Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop) le_rfl
    fun v hv ↦ (h v hv).extendsOver

end TangleGeneral.Higher
