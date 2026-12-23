import Canon.TangleGeneral.Higher.Proofs.Morse.RowTurnValue
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Margins
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphExists

/-!
# The families of a slot of the step of Morse points have saddle graphs

Over the base plane the framings at the centres of the families of a slot of the step of Morse
points give turns of planes, whose first frames span the tangent planes, continuously and
naturally.  The patches of the step show that the rows take all values there.

## Main definitions

* `TangleGeneral.Higher.morseSlotSource`: the families of a slot with these frames.
* `TangleGeneral.Higher.saddleTarget`: the neighbourhoods in which they are saddle graphs.

## Main results

* `TangleGeneral.Higher.exists_row_of_patch`: at a patch the rows take all values.
* `TangleGeneral.Higher.hasPatches_morseSlotSource`: the patches at the centres.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Continuous

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- **At a point in the set of a patch the rows take all values** on the tangent space. -/
theorem exists_row_of_patch {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) {s : ExtSimplex l}
    {B : Set (Fin (k + (n + 1)) → ℝ)}
    (hpatch : HasMorsePatchOn (k := k) (n := n) j (timesSlice (k := k) (n := n) σ.M s) B)
    {y : Fin (k + (n + 1)) → ℝ} (hy : y ∈ timesSlice (k := k) (n := n) σ.M s ∩ B)
    (w : Fin (k + (n + 1)) → ℝ) :
    ∃ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), rowProj k n j v.2 = rowProj k n j w := by
  obtain ⟨W, dom, φ, F, -, hW, hc⟩ := hpatch
  obtain ⟨q, hq, rfl⟩ := (hc.mem_iff y () trivial).1 ⟨hy.1, hW hy⟩
  let a : Fin (n + 1) → ℝ := fun i ↦
    if h : (i : ℕ) < j ∧ j ≤ n then w ⟨k + n - j + i, by omega⟩ else 0
  obtain ⟨v, hv, hva⟩ : fibreDeriv φ (q, ()) a ∈
      verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (q, ()), s) :=
    hc.verticalCoords_eq_range σ (fun _ h ↦ h.1) hq ▸ LinearMap.mem_range_self _ a
  refine ⟨v, hv, funext fun i ↦ ?_⟩
  simp only [rowProj_apply]
  split_ifs with hi
  · obtain ⟨hj, hi₁, hi₂⟩ := hi
    have he : i = (⟨k + n - j + ((i : ℕ) - (k + n - j)), by omega⟩ : Fin (k + (n + 1))) :=
      Fin.ext (by simp only; omega)
    refine (congrFun hva i).trans ?_
    rw [he]
    refine (hc.fibreDeriv_row hq hj ⟨(i : ℕ) - (k + n - j), by omega⟩ a).trans ?_
    rw [show a ⟨(i : ℕ) - (k + n - j), _⟩ = w ⟨k + n - j + ((i : ℕ) - (k + n - j)), _⟩ from
      dif_pos ⟨by simp only; omega, hj⟩]
  · rfl

variable {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hj : j ≤ n + 1)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- The turns at the centres of a family of the slot. -/
def slotTurn {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L) :
    C(ExtSimplex L.unop.len, CapTurn k n) :=
  ((isCentredStep_morseChartSub h₀ hle j).reading (newTurnValue G₀) J).app L z.1

/-- The turns pull back. -/
theorem slotTurn_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (morseSlot h₀ hle j t).obj L) (s : ExtSimplex L'.unop.len) :
    slotTurn h₀ hle t ((morseSlot h₀ hle j t).map f z) s =
      slotTurn h₀ hle t z (ExtSimplex.map f.unop.toOrderHom s) := by
  have e := NatTrans.naturality_apply
    ((isCentredStep_morseChartSub h₀ hle j).reading (newTurnValue G₀) J) f z.1
  exact ContinuousMap.congr_fun e s

/-- The frames of a turn at its start span the tangent space of a family it frames. -/
theorem frames_zero_mem_verticalSpace {L : SimplexCategoryᵒᵖ}
    (z : (morseSlot h₀ hle j t).obj L) (s : ExtSimplex L.unop.len) (v : Fin (n + 1) → ℝ) :
    ((0 : Fin 0 → ℝ), (CapTurn.frames (slotTurn h₀ hle t z s)).1 0 v) ∈
      verticalSpace (morseStepFamily h₀ hle j z.1).toPBordSimplex.M
        ((0 : Fin 0 → ℝ), morseCentre h₀ hle j z.1 s, s) := by
  set γ := slotTurn h₀ hle t z s
  have hp := (isCentredStep_morseChartSub h₀ hle j).isPoint_centre z.1 s
  let ρ := framedOf k n z.1.1
  let P := horizontalPointOf ρ (morseCentre h₀ hle j z.1 s) s hp.1
  have h₀' : (γ.1 0).toSubmodule = (tangentSpace (fibre ρ.M s) P.1.1.1)ᗮ :=
    (ρ.framing s).map_zero_eq ⟨P.1.1.1, P.1.2⟩
  have hmem : γ.frameAt 0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v) ∈
      ((γ.1 0).toSubmodule)ᗮ := by
    rw [γ.toSubmodule_eq 0, Submodule.orthogonal_orthogonal]
    exact ⟨_, rfl⟩
  rw [h₀', Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨u, hu, hue⟩ := (ρ.tangentSpace_fibre_eq hp.1.1).le hmem
  have he : u = ((0 : Fin 0 → ℝ), (CapTurn.frames γ).1 0 v) := by
    refine Prod.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _) ?_
    show u.2 = boxCoords _ (γ.frameAt 0 ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm v))
    rw [← hue]
    rfl
  exact he ▸ hu

/-- **The families of a slot of the step of Morse points** with the frames of their turns. -/
def morseSlotSource : SaddleSource (morseSlot h₀ hle j t) k n j fun i ↦ (J.unop i).len where
  family _ z := (morseStepFamily h₀ hle j z.1).toPBordSimplex
  centre _ z := morseCentre h₀ hle j z.1
  isCentred _ z := isCentredFamily_morseCentre h₀ hle j z.1 hj
  exists_row _ z s w := exists_row_of_patch _ (hasMorseCharts_morseFamily h₀ hle j z.1 s)
    ⟨(isCentredFamily_morseCentre h₀ hle j z.1 hj).mem s,
      mem_centredBox_of_horizontal (d := k + n) (morseStepFamily h₀ hle j z.1).toPBordSimplex
        ((isCentredFamily_morseCentre h₀ hle j z.1 hj).mem s)
        ((isCentredFamily_morseCentre h₀ hle j z.1 hj).horizontal s)⟩ w
  frame _ z s := (CapTurn.frames (slotTurn h₀ hle t z s)).1 0
  continuous_frame _ z := (continuous_eval_const (0 : unitInterval)).comp
    (continuous_subtype_val.comp (CapTurn.frames.continuous.comp (slotTurn h₀ hle t z).continuous))
  injective_frame _ z s := (CapTurn.frames (slotTurn h₀ hle t z s)).2.1 0
  frame_mem _ z s v := frames_zero_mem_verticalSpace h₀ hle t z s v
  family_map _ _ _ _ := rfl
  centre_map _ _ f z := morseCentre_map h₀ hle j z.1 f
  frame_map _ _ f z := funext fun s ↦ congrArg (fun γ : CapTurn k n ↦ (CapTurn.frames γ).1 0)
    (slotTurn_map h₀ hle t f z s)

/-- **Their members have patches at the centres.** -/
theorem hasPatches_morseSlotSource : (morseSlotSource h₀ hle hj t).HasPatches := fun _ z s ↦
  ⟨_, mem_centredBox_of_horizontal (d := k + n) (morseStepFamily h₀ hle j z.1).toPBordSimplex
    ((isCentredFamily_morseCentre h₀ hle j z.1 hj).mem s)
    ((isCentredFamily_morseCentre h₀ hle j z.1 hj).horizontal s),
      hasMorseCharts_morseFamily h₀ hle j z.1 s⟩

/-- **The squeeze is to end where the families are saddle graphs.** -/
def saddleTarget : SqueezeTarget
    (SaddleSource.graphsProj (hasPatches_morseSlotSource @h₀ @hle hj t)) where
  near _ y := SaddleSource.saddleNear (hasPatches_morseSlotSource @h₀ @hle hj t) y
  isOpen_near _ y :=
    (SaddleSource.isLift_saddleGraph (hasPatches_morseSlotSource @h₀ @hle hj t) y).isOpen_near
  near_map _ _ f y := SaddleSource.saddleNear_map (hasPatches_morseSlotSource @h₀ @hle hj t) y f
  centre_mem _ y s :=
    (SaddleSource.isLift_saddleGraph (hasPatches_morseSlotSource @h₀ @hle hj t) y).centre_mem_near s

end TangleGeneral.Higher
