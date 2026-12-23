import Canon.TangleGeneral.Higher.Proofs.Birth.LegRestartKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualReach
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDescends
import Canon.TangleGeneral.Higher.Proofs.Birth.SlotEndSides
import Canon.TangleGeneral.Higher.Proofs.Meets.BaseReading
import Canon.TangleGeneral.Higher.Proofs.Meets.LegBase
import Canon.TangleGeneral.Higher.Proofs.Meets.LegCovectorFrames
import Canon.TangleGeneral.Higher.Proofs.Meets.LegCovectors
import Canon.TangleGeneral.Higher.Proofs.Meets.LegNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.LegPlaced
import Canon.TangleGeneral.Higher.Proofs.Meets.LegRowCovectors
import Canon.TangleGeneral.Higher.Proofs.Meets.LegZoomValues

/-!
# The middle of a meet from data at the inflections

Natural data at the inflections of the families at the births of a meet, with start intervals on the
sides of their slots and straight moves which are reached from the squeeze over any walls out, give
the parameters of the meet at the zoomed ends of these moves.  A weight above the margins of the
covectors, of the restart and of the move to the chosen maps gives numbers of walls out, and over
these walls the move of framings is reached and the deformations to the starts stay in the part.  So
the middle of the meet reads the turns at every slot by a weak equivalence.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_meetSlot_reading_of_frameData`: **the middle from data.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open HigherCat (cellIndex)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart partSlot)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Congr

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {D : DualEnds k n i l}

/-- The paths of equal rows are equal. -/
private theorem saddlePath_rows_congr {R R' : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (e : R = R') {a₀ : ι} (h : IsDualEnds R a₀ D) (h' : IsDualEnds R' a₀ D) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) (hR) (hR') :
    h.saddlePath hax hn hR = h'.saddlePath hax hn hR' := by
  subst e
  rfl

/-- Zoomed walls out of equal paths are equal. -/
private theorem InTargets.zoomedOut_congr {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {X : SSet.{0}} {S : SimplexData X} (G : InTargets S d) {a₀ : ι}
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n)) {p : Fin (n + 1)}
    {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
    {Q Q' : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T'}
    (e : ∀ {L} (D : S.Data L), Q D = Q' D) (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
    (hQc) (hQn) (hQ' : ∀ {L} (D : S.Data L), (Q' D).IsSaddle p sgn) (hQc') (hQn')
    (f : NaturalFunction X) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) :
    G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c =
      G.zoomedOut T g ax Q' hQ' hQc' hQn' f hn hp hax D c := by
  obtain rfl : @Q = @Q' := by funext L D; exact e D
  rfl

/-- Maps to a discrete set of slots have natural slots. -/
private theorem slot_comap {k m : ℕ} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
    (S : SimplexData X)
    (σ : X ⟶ Canon.discreteSSet (OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d))
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (E : S.Data L) :
    (σ.app L' (S.toSimplex (S.comap f E)) :
        OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1 =
      (σ.app L (S.toSimplex E) : OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1 := by
  rw [S.toSimplex_comap]
  exact congrArg Subtype.val (ConcreteCategory.congr_hom (σ.naturality f) (S.toSimplex E))

end Congr

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}

variable (p g s) in
/-- The families of a meet with birth forms near their births whose middles are new. -/
abbrev meetBirthPart (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) :
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex :=
  birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))) IsStarMember d ⊓
    newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
      (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).mem_of_simplicial d

variable {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  (S : SimplexData (meetBirthPart p g s d : SSet))
  (r : (meetBirthPart p g s d : SSet) ⟶ (Labelled (r := 0) (e := k) (n := m + 2)
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))))).obj d)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L)
    (x : ExtSimplex L'.unop.len),
    b ((meetBirthPart p g s d : SSet).map f z) x = b z (ExtSimplex.map f.unop.toOrderHom x))
  {hi : (p : ℕ) + 1 ≤ m + 1}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {γ : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i) p (r.app L z) (b z)
      (D z) (γ z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L)
    (x : ExtSimplex L'.unop.len),
    D ((meetBirthPart p g s d : SSet).map f z) x = D z (ExtSimplex.map f.unop.toOrderHom x) ∧
      (∀ Y, γ ((meetBirthPart p g s d : SSet).map f z) (Y, x.1) =
        γ z (Y, (ExtSimplex.map f.unop.toOrderHom x).1)) ∧
      μ ((meetBirthPart p g s d : SSet).map f z) x = μ z (ExtSimplex.map f.unop.toOrderHom x))
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L),
    J ((meetBirthPart p g s d : SSet).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  {a₀ : s} (ha₀ : g a₀ = 1)
  {ζ : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
    (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L),
    IsStraightStart p (Fin.last (k + m) : Fin (k + (m + 1)))
      (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z)
      ((legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).frame z))

/-- The walls out from the start intervals with given radius and number. -/
abbrev legReadingWalls (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
    {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L) :
    ∀ a, IntSimplex (d.unop a).len L.unop.len :=
  (legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).wallsAt u u'
    (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega) (Nat.succ_pos m) (p := p) rfl
    (fun _ ↦ 1) z

include hT in
/-- They commute with maps of vertices. -/
theorem legReadingWalls_map (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L) :
    legReadingWalls r b h hnat J hJ ha₀ u u' ((meetBirthPart p g s d : SSet).map f z) =
      fun a ↦ (legReadingWalls r b h hnat J hJ ha₀ u u' z a).spatial f.unop.toOrderHom :=
  (legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).wallsAt_map u u' _ _ rfl hT f (fun _ ↦ 1) z

include hT in
/-- The normalising zoom takes the centre over the inflection at the end to the origin. -/
private theorem zoomedCentre_legStart_eq_zero {L : SimplexCategoryᵒᵖ}
    (z : (meetBirthPart p g s d : SSet).obj L) (x : ExtSimplex L.unop.len) :
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (γ z) (μ z)
    zoomedCentre (F.normalisingShift (Fin.last (k + m) : Fin (k + (m + 1))))
      (F.weightedNormalSize (dataWeights (D z))) F.centre x.1 = 0 := by
  intro F
  let T₀ := legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ
  obtain ⟨hdown, -, -, -, -⟩ :=
    (hT z).spec (T₀.isStraightFrame z) (by simp; omega) (Nat.succ_pos m) (T₀.reads z) rfl
  have hm : F.endInflection x.1 = F.centre x.1 (Fin.last (k + m) : Fin (k + (m + 1))) :=
    (isInflectedProfile_modelProfile (hdown x).1).1.spanInflection_eq rfl
  funext c
  simp [zoomedCentre, StraightFrame.normalisingShift, normalShift, StraightFrame.endBase, hm]

set_option maxHeartbeats 1000000 in
-- The whole move is composed from parts with long lists of data.
include hb hT in
/-- **The middle of a meet from data at the inflections**: where the straight moves of the data are
placed, stay in the part, allow their second derivatives and are reached from the squeeze over the
walls out with any radius above their ends and any number, the middle reads the turns at every slot
by a weak equivalence. -/
theorem isWeakEquivalence_meetSlot_reading_of_frameData
    {v : Mark k (m + 1)} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
    (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)
    (hside : ∀ {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L) a,
      sideOf (((legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).frame z).startPoint
          (k := k) (n := m + 1) (Fin.last (k + m) : Fin (k + (m + 1))) a) (J z a) =
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals
          ((((isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).middleSlot
              (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
                (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
                IsStarMember d)).app L z :
              OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d)).1 a))
    (hplaced : ∀ u u' : NaturalFunction (meetBirthPart p g s d : SSet),
      (∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) x,
        ((legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).frame z).endReach (J z) x ≤
          u.value z x) →
      ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
        (z : (meetBirthPart p g s d : SSet).obj L),
        let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
          (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (γ z) (μ z)
        IsPlanePlaced F.centre F.plane (F.timedHeight (Fin.last (k + m) : Fin (k + (m + 1))) w)
          (legReadingWalls r b h hnat J hJ ha₀ u u' z))
    (hmem : ∀ (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
      (hu : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) x,
        ((legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).frame z).endReach (J z) x ≤
          u.value z x)
      {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : (meetBirthPart p g s d : SSet).obj L),
      frameGraph ((h z).isStraightFrame (Nat.le_add_left 1 m)) (hplaced u u' hu w z)
        (markTwistAction k (m + 1)) (markedFamily r b z)
        (inflectionSource (Nat.le_add_left 1 m) (h z).hasMemberCharts (h z).exists_inflection)
        (inflectionSource_mem (Nat.le_add_left 1 m) (h z).hasMemberCharts (h z).exists_inflection)
        ((h z).isSource (Nat.le_add_left 1 m) (by simp; omega)) ∈
          (meetBirthPart p g s d).obj L)
    (hbd : ∀ (u u' : NaturalFunction (meetBirthPart p g s d : SSet)) {L : SimplexCategoryᵒᵖ}
      (z : (meetBirthPart p g s d : SSet).obj L) (x : ExtSimplex L.unop.len),
      let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (γ z) (μ z)
      ∀ W, (F.axisPoint (k := k) (n := m + 1) (Fin.last (k + m) : Fin (k + (m + 1)))
          (StraightFrame.moveTime (fun _ ↦ 1) x.1) W x.1, x) ∈
            boxFamily (legReadingWalls r b h hnat J hJ ha₀ u u' z) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) x.1) W x.1) W),
          (x, c / μ z x) ∈ (birthFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi (D z)
            (birthSlopeAt (Fin.last (k + m) : Fin (k + (m + 1))) hi (D z) fun i : s ↦ g i)
            F.centre (γ z)).boundSet (k := k) (n := m + 1) (Fin.last (k + m)) (fun i : s ↦ g i)
              (fun t ↦ (D z t).covectorRead (Fin.last (k + m) : Fin (k + (m + 1))) hi)
              fun t ↦ (D z t).mark.2.2)
    (hreach : ∀ (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
      (hu : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) x,
        ((legStarts (A := fun i : s ↦ g i) ha₀ r h hnat J hJ).frame z).endReach (J z) x ≤
          u.value z x),
      SimplexData.Stage.IsReached
        (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _)
          (formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) fun _ ↦ toSubmodule_baseGrass)
          (Nat.le_add_left 1 m)
          (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h)
          (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) S)
        (FrameChoice.ofFrameData S r (Nat.le_add_left 1 m) b hb
          (legReadingWalls r b h hnat J hJ ha₀ u u')
          (legReadingWalls_map r b h hnat J hJ ha₀ hT u u') (markTwistAction k (m + 1)) h hnat
          (by simp; omega) (hplaced u u' hu) (hmem u u' hu)).straightStage)
    (t : OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d) :
    Canon.IsWeakEquivalence ((partSlot (SSet.Subcomplex.homOfLE
        (show meetBirthPart p g s d ≤
          newPart (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
            (slopeMeet k (m + 1) g ((p : ℕ) + 1) s)
              (baseMap 0 k (m + 2))))).mem_of_simplicial d
          from inf_le_right) ≫
        (isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
          (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).slotMap d) t).ι ≫
      meetMiddleReading ⟨a₀, ha₀⟩ d) := by
  have hp : (p : ℕ) ≤ m := Nat.le_of_succ_le_succ hi
  have hn : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1) := by simp; omega
  let h' := isCentredStep_birthMiddle (p := p) (isCentreCondition_mem (markedSub
    (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))
  have hB := formedSub_le_slopeMeet (π := baseMap 0 k (m + 2)) (g := g) (p := p) (s := s)
    fun _ ↦ toSubmodule_baseGrass
  have hall : markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)) ≤
      markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) (baseMap 0 k (m + 2)) :=
    markedSub_mono fun h ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet h a₀.2)
  have hA : (fun i : s ↦ g i) a₀ = 1 := ha₀
  let T₀ := legStarts (A := fun i : s ↦ g i) hA r h hnat J hJ
  have hzoom := fun (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
      (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L) (x : ExtSimplex
        L.unop.len),
      (T₀.frame z).endReach (J z) x ≤ u.value z x) ↦
    fun {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) ↦
      FrameChoice.labelled_inflectionZoom_mem h' (fun _ h ↦ h) hB hall
        (fun _ ↦ toSubmodule_baseGrass) S r hn b hb (legReadingWalls r b h hnat J hJ ha₀ u u')
        (legReadingWalls_map r b h hnat J hJ ha₀ hT u u') h hnat hax (hplaced u u' hu)
        (hmem u u' hu) hA rfl (fun E x ↦ hbd u u' (S.toSimplex E) x) w E
  let Φ := fun (u u' : NaturalFunction (meetBirthPart p g s d : SSet))
      (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (meetBirthPart p g s d : SSet).obj L) (x : ExtSimplex
        L.unop.len),
      (T₀.frame z).endReach (J z) x ≤ u.value z x) ↦ (FrameChoice.inflectionZoom S r hn b hb
    (legReadingWalls r b h hnat J hJ ha₀ u u') (legReadingWalls_map r b h hnat J hJ ha₀ hT u u')
    h hnat hax (hplaced u u' hu) (hmem u u' hu) hA).toGraphChoice (hzoom u u' hu)
  have hu₀ : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) x,
      (T₀.frame z).endReach (J z) x ≤ T₀.endBound.value z x :=
    fun z x ↦ (T₀.endBound_value z x).ge
  have hmeet : (Φ T₀.endBound T₀.endBound hu₀).EndsInMeet p (fun i : s ↦ g i) :=
    FrameChoice.endsInMeet_inflectionZoom S r hn b hb
      (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
      (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
      (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀)
  let φ := (Φ T₀.endBound T₀.endBound hu₀).endFrames hmeet
  have hrange : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) (x : ExtSimplex L.unop.len),
      let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (γ z) (μ z)
      LinearMap.range (startDir (smoothPoint (φ.app L z) x).1).toLinearMap = LinearMap.range
        (zoomedPlane (F.weightedNormalSize (dataWeights (D z))) F.plane x.1).toLinearMap := by
    intro L z x
    obtain ⟨E, rfl⟩ := S.exists_eq z
    exact (GraphChoice.range_startDir_endFrames _ hmeet E x).trans
      (congrArg (fun P ↦ LinearMap.range P.toLinearMap)
        (FrameChoice.plane_inflectionZoom_one S r hn b hb _ _ h hnat hax
          (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) E x))
  let slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))) := fun {L} E ↦
    ((h'.middleSlot (birthPart (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))
      IsStarMember d)).app L (S.toSimplex E) :
        OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1
  have hslot : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → slot E = slot E' :=
    fun {L} {_ _} e ↦ congrArg (fun z ↦ ((h'.middleSlot _).app L z :
      OffBoundary (cellIndex (k + (m + 2)) (k + (m + 2))) d).1) e
  have hslot' : ∀ {L L'} (f : L ⟶ L') (E : S.Data L), slot (S.comap f E) = slot E :=
    fun f E ↦ slot_comap S (h'.middleSlot _) f E
  let ℓ : ∀ {L}, S.Data L →
      C(ExtSimplex L.unop.len, Fin (m + 2) → Fin (k + (m + 2)) → ℝ) :=
    fun E ↦ (h (S.toSimplex E)).legCovectors hn hax hA
  have hℓ : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → ℓ E = ℓ E' :=
    fun e ↦ by simp only [ℓ, e]
  have hℓnat : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (x : ExtSimplex L'.unop.len),
      ℓ (S.comap f E) x = ℓ E (ExtSimplex.map f.unop.toOrderHom x) :=
    fun f E x ↦ FrameChoice.legCovectors_map S r hn b h hnat hax hA f E x
  let a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ := fun {L} E x ↦
    legEndSlope (fun i : s ↦ g i) hi (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
      (D (S.toSimplex E)) (γ (S.toSimplex E)) (μ (S.toSimplex E)) x.1
  let M₁ : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
      (Fin (L.unop.len + 1) → ℝ) → ℝ := fun _ _ ↦ 1
  have hM₁ : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L),
      ContDiff ℝ ∞ (M₁ z) ∧ ∀ w, 0 < M₁ z w := fun _ ↦ ⟨contDiff_const, fun _ ↦ one_pos⟩
  have hM₁map : ∀ {L L'} (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L)
      (x : ExtSimplex L'.unop.len), M₁ ((meetBirthPart p g s d : SSet).map f z) x.1 =
        M₁ z (ExtSimplex.map f.unop.toOrderHom x).1 := fun _ _ _ ↦ rfl
  let G₁ := FrameChoice.legMeetBase S r hn b hb
    (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
    (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
    (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) φ (fun E x ↦ hrange (S.toSimplex E) x)
    hM₁ hM₁map hℓ hℓnat v
  let E₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (meetBirthPart p g s d : SSet).obj L →
      DualEnds k (m + 1) (p : ℕ) L.unop.len := fun {L} z ↦
    legMeetEnds (fun i : s ↦ g i) hi ⟨a₀, hA⟩ (LabelledSimplex.toPBordSimplex (r.app L z)) (D z)
      (γ z) (μ z) (φ.app L z) (M₁ z)
  have hE₁ := FrameChoice.isDualEnds_legMeetEnds_simplex S r (b := b) h (hA := hA) (u := φ)
    (fun E x ↦ hrange (S.toSimplex E) x) hM₁
  have hmap₁ := FrameChoice.fixed_legMeetEnds_map (A := fun i : s ↦ g i) r hnat (hA := hA) (hi :=
    hi) φ hM₁map
  let zero : NaturalFunction (meetBirthPart p g s d : SSet) :=
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
  let W := legTargets (A := fun i : s ↦ g i) hA S r h hnat φ slot hslot hslot'
  let bd := W.endsBound (T₀.onData S) (W.tailRadius T₀ zero)
    (Fin.last (k + m) : Fin (k + (m + 1))) E₁ hE₁ hmap₁
  have hℓ₁ := FrameChoice.continuous_covectorsAt_legMeetBase S r hn b hb
    (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
    (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
    (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) φ (fun E x ↦ hrange (S.toSimplex E) x)
    hM₁ hM₁map hℓ hℓnat v
  have hcov₁ := FrameChoice.covectorsAt_legMeetBase_map S r hn b hb
    (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
    (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
    (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) φ (fun E x ↦ hrange (S.toSimplex E) x)
    hM₁ hM₁map hℓ hℓnat v
  have hzero₁ := FrameChoice.zero_mem_dualBoundSet_legMeetBase S r hn b hb
    (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
    (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
    (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) φ (fun E x ↦ hrange (S.toSimplex E) x)
    hM₁ hM₁map hℓ hℓnat v
  let f := legZoomedWeightFunction (A := fun i : s ↦ g i) hA r h hnat
  let M : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
      (Fin (L.unop.len + 1) → ℝ) → ℝ := fun {L} z ↦
    meetLegWeight (g := fun i : s ↦ g i) (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (S := S)
      ⟨a₀, hA⟩ (fun E ↦ φ.app _ (S.toSimplex E)) (fun e ↦ by simp only [e])
      (fun φ' E ↦ (congrArg (fun z ↦ φ.app _ z) (S.toSimplex_comap φ' E)).trans
        (ConcreteCategory.congr_hom (φ.naturality φ') _))
      bd f
      (fun ⦃_⦄ x ↦ legCovectorFrame (A := fun i : s ↦ g i) (hi := hi) (g := γ) (μ := μ) (D := D) hA
        r φ x)
      (fun ⦃_⦄ x ↦ legRestartFrame (A := fun i : s ↦ g i) (hi := hi) (g := γ) (μ := μ) (D := D) hA r
        φ x)
      (fun ⦃_⦄ x ↦ isStraightFrame_legCovectorFrame (A := fun i : s ↦ g i) hA r h φ hrange x)
      (fun ⦃_⦄ x ↦ isStraightFrame_legRestartFrame (A := fun i : s ↦ g i) hA r h φ hrange x)
      (fun ⦃_⦄ x ↦ legStartCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
        (LabelledSimplex.toPBordSimplex (r.app _ x)) (D x) (γ x) (μ x))
      (fun ⦃_⦄ x ↦ legNewCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
        (LabelledSimplex.toPBordSimplex (r.app _ x)) (D x) (γ x) (μ x))
      (fun _ _ _ ↦ 0)
      (fun ⦃_⦄ x ↦ (h x).continuous_legStartCovectors hn hax hA)
      (fun ⦃_⦄ x ↦ (h x).continuous_legNewCovectors hn hax hA)
      (fun _ _ ↦ continuous_const)
      (fun ⦃_ _⦄ φ' x t ↦ have e := legStartFrames_map (A := fun i : s ↦ g i) hA r hnat φ x φ' t
        ⟨e.1, e.2.2.1, e.2.2.2, rfl⟩)
      (fun ⦃_ _⦄ φ' x t ↦ have e := legStartFrames_map (A := fun i : s ↦ g i) hA r hnat φ x φ' t
        ⟨e.2.1, e.2.2.2, e.2.2.2, rfl⟩)
      (fun ⦃_⦄ x t τ ↦ (zero_mem_legStartFrames (A := fun i : s ↦ g i) hA r h φ hrange x t).1 τ)
      (fun ⦃_⦄ x t τ ↦ (zero_mem_legStartFrames (A := fun i : s ↦ g i) hA r h φ hrange x t).2 τ)
      E₁ hE₁ (G₁.covectorsAt a) hℓ₁
      (fun _ _ φ' x t ↦ ⟨hmap₁ φ' x t, hcov₁ φ' x t⟩) (fun _ x t τ _ ↦ hzero₁ x t τ) z
  have hM : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L),
      ContDiff ℝ ∞ (M z) ∧ ∀ w, 0 < M z w := fun z ↦ contDiff_meetLegWeight ..
  have hMmap : ∀ {L L'} (φ' : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L)
      (x : ExtSimplex L'.unop.len), M ((meetBirthPart p g s d : SSet).map φ' z) x.1 =
        M z (ExtSimplex.map φ'.unop.toOrderHom x).1 := fun φ' z x ↦ meetLegWeight_map .. 
  let u := legTailRadius (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero
  let u' := legTailNumber (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero M hM
    hMmap hrange zero
  have hu : ∀ {L} (z : (meetBirthPart p g s d : SSet).obj L) x,
      (T₀.frame z).endReach (J z) x ≤ u.value z x :=
    fun z x ↦ legTailRadius_spec (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero
      z x
  let I : ∀ {L : SimplexCategoryᵒᵖ}, (meetBirthPart p g s d : SSet).obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len := fun z ↦ legReadingWalls r b h hnat J hJ ha₀ u u'
        z
  have hI := fun {L L'} (f : L ⟶ L') z ↦
    legReadingWalls_map r b h hnat J hJ ha₀ hT u u' (L := L) (L' := L') f z
  let G := FrameChoice.legMeetBase S r hn b hb I hI h hnat hax (hplaced u u' hu) (hmem u u' hu) hA
    (hzoom u u' hu) φ (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v
  have hout : ∀ {L} (E : S.Data L), G.intervals E =
      legTailOut (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero M hM hMmap
        hrange zero E :=
    fun E ↦ FrameChoice.intervals_inflectionZoom_eq_legTailOut S r hn b hb I hI h hnat hax
      (hplaced u u' hu) (hmem u u' hu) hA φ hrange hM (hzoom u u' hu) J hJ slot hslot hslot' zero
      zero hMmap (fun _ ↦ rfl) E
  have hR : (fun i : s ↦ slopeMatrix p (g i)) =
      fun i : s ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * g i :=
    funext fun i ↦ (timedSelection_mul_eq_slopeMatrix hi _).symm
  have hreads := slopeMatrix_one_reads (g := fun i : s ↦ g i) hp ha₀
  let side : ∀ {L}, S.Data L → ∀ c, Fin ((d.unop c).len + 1) → Bool := fun {L} E c ↦
    sideOf ((T₀.frame (S.toSimplex E)).startPoint (k := k) (n := m + 1)
      (Fin.last (k + m) : Fin (k + (m + 1))) c) (J (S.toSimplex E) c)
  have hslotSide : ∀ {L} (E : S.Data L) c,
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot E) c) 0 = false ∧
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot E) c)
          (Fin.last _) = true := fun E c ↦ sideOf_startIntervals_ends _ c
  have hsideE : ∀ {L} (E : S.Data L) c, side E c =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot E) c) :=
    fun E c ↦ hside (S.toSimplex E) c
  have hspec := fun {L} (E : S.Data L) (x : ExtSimplex L.unop.len) ↦
    meetLegWeight_spec (g := fun i : s ↦ g i) (ax := (Fin.last (k + m) : Fin (k + (m + 1))))
      (S := S)
      ⟨a₀, hA⟩ (fun E ↦ φ.app _ (S.toSimplex E)) (fun e ↦ by simp only [e])
      (fun φ' E ↦ (congrArg (fun z ↦ φ.app _ z) (S.toSimplex_comap φ' E)).trans
        (ConcreteCategory.congr_hom (φ.naturality φ') _))
      bd f _ _
      (fun ⦃_⦄ z ↦ isStraightFrame_legCovectorFrame (A := fun i : s ↦ g i) hA r h φ hrange z)
      (fun ⦃_⦄ z ↦ isStraightFrame_legRestartFrame (A := fun i : s ↦ g i) hA r h φ hrange z)
      _ _ (fun _ _ _ ↦ 0)
      (fun ⦃_⦄ z ↦ (h z).continuous_legStartCovectors hn hax hA)
      (fun ⦃_⦄ z ↦ (h z).continuous_legNewCovectors hn hax hA)
      (fun _ _ ↦ continuous_const)
      (fun ⦃_ _⦄ φ' z t ↦ have e := legStartFrames_map (A := fun i : s ↦ g i) hA r hnat φ z φ' t
        ⟨e.1, e.2.2.1, e.2.2.2, rfl⟩)
      (fun ⦃_ _⦄ φ' z t ↦ have e := legStartFrames_map (A := fun i : s ↦ g i) hA r hnat φ z φ' t
        ⟨e.2.1, e.2.2.2, e.2.2.2, rfl⟩)
      (fun ⦃_⦄ z t τ ↦ (zero_mem_legStartFrames (A := fun i : s ↦ g i) hA r h φ hrange z t).1 τ)
      (fun ⦃_⦄ z t τ ↦ (zero_mem_legStartFrames (A := fun i : s ↦ g i) hA r h φ hrange z t).2 τ)
      E₁ hE₁ (G₁.covectorsAt a) hℓ₁
      (fun _ _ φ' z t ↦ ⟨hmap₁ φ' z t, hcov₁ φ' z t⟩) (fun _ z t τ _ ↦ hzero₁ z t τ) E x
  have he : ∀ {L} (E : S.Data L) x,
      IsMeetEndAt (⟨a₀, hA⟩ : ∃ i : s, g i = 1) (G.ends E) (φ.app L (S.toSimplex E)) x := by
    intro L E x
    exact isMeetEndAt_legMeetEnds _ _ _ x
      (zoomedCentre_legStart_eq_zero r b h hnat J hJ ha₀ hT (S.toSimplex E) x) (hspec E x).1.2
  have hsrc := fun {L} (E : S.Data L) (x : ExtSimplex L.unop.len) q ↦
    FrameChoice.pathStart_legMeetBase_eq_zero_iff S r hn b hb I hI h hnat hax (hplaced u u' hu)
      (hmem u u' hu) hA (hzoom u u' hu) φ (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v
      E x q
  have hwt₀ := fun {L} (E : S.Data L) (x : ExtSimplex L.unop.len) ↦
    FrameChoice.weights_legMeetBase S r hn b hb I hI h hnat hax (hplaced u u' hu) (hmem u u' hu)
      hA (hzoom u u' hu) φ (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v E x
  have hwt₁ : ∀ {L} (E : S.Data L) x, (G.endMark E x).2.2 = 0 := fun _ _ ↦ hv₃
  have hacongr : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → a E = a E' :=
    fun e ↦ by simp only [a, e]
  have hcovEq : G.covectorsAt a = G₁.covectorsAt a := by
    funext L z
    exact FrameChoice.covectorsAt_legMeetBase_congr S r hn b hb
      (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
      (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound) h hnat hax
      (hplaced _ _ hu₀) (hmem _ _ hu₀) hA (hzoom _ _ hu₀) φ (fun E x ↦ hrange (S.toSimplex E) x)
      hM₁ hM₁map hℓ hℓnat v I hI (hplaced u u' hu) (hmem u u' hu) (hzoom u u' hu) hM hMmap a z
  let E' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (meetBirthPart p g s d : SSet).obj L →
      DualEnds k (m + 1) (p : ℕ) L.unop.len := fun {L} z ↦
    legMeetEnds (fun i : s ↦ g i) hi ⟨a₀, hA⟩ (LabelledSimplex.toPBordSimplex (r.app L z)) (D z)
      (γ z) (μ z) (φ.app L z) (M z)
  have hE' := FrameChoice.isDualEnds_legMeetEnds_simplex S r (b := b) h (hA := hA) (u := φ)
    (fun E x ↦ hrange (S.toSimplex E) x) hM
  have hmap' := FrameChoice.fixed_legMeetEnds_map (A := fun i : s ↦ g i) r hnat (hA := hA) (hi :=
    hi) φ hMmap
  have hℓ' : ∀ ⦃L⦄ (z : (meetBirthPart p g s d : SSet).obj L),
      Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ G.covectorsAt a z q.1 q.2 :=
    fun {L} z ↦ by rw [hcovEq]; exact hℓ₁ z
  have hmapG : ∀ ⦃L L'⦄ (f : L ⟶ L') (z : (meetBirthPart p g s d : SSet).obj L)
      (x : ExtSimplex L'.unop.len),
      (E' ((meetBirthPart p g s d : SSet).map f z)).fixed x.1 =
          (E' z).fixed (ExtSimplex.map f.unop.toOrderHom x).1 ∧
        G.covectorsAt a ((meetBirthPart p g s d : SSet).map f z) x =
          G.covectorsAt a z (ExtSimplex.map f.unop.toOrderHom x) :=
    fun _ _ f z x ↦ ⟨hmap' f z x, by rw [hcovEq]; exact hcov₁ f z x⟩
  have hzero' : ∀ ⦃L⦄ (z : (meetBirthPart p g s d : SSet).obj L) t, ∀ τ ∈ Icc (0 : ℝ) 1,
      ((t, τ), (0 : ℝ)) ∈ dualBoundSet (fun i : s ↦ slopeMatrix p (g i)) a₀
        (Fin.last (k + m) : Fin (k + (m + 1))) (fun i : s ↦ g i) E' (G.covectorsAt a) z := by
    intro L z t τ _
    rw [hcovEq]
    exact hzero₁ z t τ
  have hΛ : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      let bd := W.endsBound (T₀.onData S) (W.tailRadius T₀ zero)
        (Fin.last (k + m) : Fin (k + (m + 1))) E' hE' fun _ _ f z t ↦ (hmapG f z t).1
      (dualMargins (R₀ := fun i : s ↦ slopeMatrix p (g i)) (a₀ := a₀) (g := fun i : s ↦ g i) (ax :=
        (Fin.last (k + m) : Fin (k + (m + 1)))) E'
          (G.covectorsAt a) hE' hℓ' hmapG hzero' bd).Allows
            (S.toSimplex E) x ((E' (S.toSimplex E)).startFactor x.1 - 1) ∧
        (dualEndMargins (R₀ := fun i : s ↦ slopeMatrix p (g i)) (a₀ := a₀) E' hE' (fun _ _ f z t ↦
          (hmapG f z t).1) bd).Allows (S.toSimplex E) x
          ((E' (S.toSimplex E)).startFactor x.1 - 1) := by
    intro L E x
    have key : ∀ (ℓ' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (meetBirthPart p g s d : SSet).obj L →
          ExtSimplex L.unop.len → ℝ → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ)
        (hc) (hm) (hz), ℓ' = G₁.covectorsAt a →
        (dualMargins (R₀ := fun i : s ↦ slopeMatrix p (g i)) (a₀ := a₀) (g := fun i : s ↦ g i) (ax
          := (Fin.last (k + m) : Fin (k + (m + 1)))) E'
          ℓ' hE' hc hm hz bd).Allows (S.toSimplex E) x (M (S.toSimplex E) x.1 - 1) ∧
        (dualEndMargins (R₀ := fun i : s ↦ slopeMatrix p (g i)) (a₀ := a₀) E' hE' (fun _ _ f z t ↦
          (hm f z t).1) bd).Allows (S.toSimplex E) x
          (M (S.toSimplex E) x.1 - 1) := by
      rintro _ hc hm hz rfl
      exact (hspec E x).2.2.1 E' hE' hm hz rfl
    exact key _ hℓ' hmapG _ hcovEq
  have hwin : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      (W.window (T₀.onData S) (W.tailRadius T₀ zero) (Fin.last (k + m) : Fin (k + (m + 1))) E).left
          x ≤ (G.intervals E (Fin.last (k + m) : Fin (k + (m + 1))).castSucc).a 0 x ∧
        (G.intervals E (Fin.last (k + m) : Fin (k + (m + 1))).castSucc).b (Fin.last _) x ≤
          (W.window (T₀.onData S) (W.tailRadius T₀ zero) (Fin.last (k + m) : Fin (k + (m + 1)))
            E).right x := by
    intro L E x
    rw [hout]
    exact W.zoomedOut_mem_window T₀ (W.tailRadius T₀ zero)
      (legBeforeBound (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero M hM hMmap
        hrange zero) hax (Nat.succ_pos m) rfl
      (fun E ↦ legMoveAt (A := fun i : s ↦ g i) hA r h φ M hM hrange (S.toSimplex E))
      (fun E ↦ isSaddle_legMoveAt (A := fun i : s ↦ g i) hA r h φ M hM hrange _)
      (fun e ↦ by rw [e])
      (fun f E ↦ by
        rw [S.toSimplex_comap]
        exact legMoveAt_map (A := fun i : s ↦ g i) hA r h hnat φ M hM hMmap hrange f _) E _ x
  have hdesc : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      ∃ X, deriv (fun X ↦ (G.ends E).startProfile (X, x.1)) X < 0 :=
    fun E x ↦ exists_deriv_startProfile_legDualEnds_neg (k := k) (n := m + 1) _ _ _ _ _ _ _ _ _ _ _
      _ _ _
  have hsaddle : ∀ {L} (E : S.Data L),
      legMoveAt (A := fun i : s ↦ g i) hA r h φ M hM hrange (S.toSimplex E) =
        (G.isDualEnds E).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos hreads :=
    fun E ↦ saddlePath_rows_congr hR.symm _ _ _ _ _ _
  have hplaced' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      IsPlanePlaced ((G.ends E).timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ w).centre
        ((G.ends E).timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ w).plane
        (((G.ends E).timedFrame (fun i : s ↦ slopeMatrix p (g i)) a₀ w).timedHeight
          (Fin.last (k + m) : Fin (k + (m + 1))) fun _ ↦ 0) (G.intervals E) := fun w E ↦ by
    rw [hout]
    exact isPlanePlaced_legTailOut_move (A := fun i : s ↦ g i) hA S r h hnat J hJ hT φ slot hslot
      hslot' zero M hM hMmap
      hrange zero hR E w
  have hmem' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      dualGraph (G.isDualEnds E) (markTwistAction k (m + 1)) (hplaced' w E) (G.source w E)
        (G.point E) (G.point_mem_source w E) (G.isSource_source w E) ∈
          (meetBirthPart p g s d).obj L := fun w E ↦
    G.dualGraph_mem_leg hp ha₀ h' (fun _ h ↦ h) hB hall (fun E ↦ φ.app _ (S.toSimplex E)) he _
      hsrc hwt₀ hwt₁ hacongr (E := E') (fun _ ↦ rfl) hE' hℓ' hmapG
      hzero' W (T₀.onData S) (W.tailRadius T₀ zero) hΛ
      (fun E x ↦ (hspec E x).2.2.2) hwin (side := side)
      (fun E c ↦ by rw [hsideE]; exact hslotSide E c)
      (fun E t τ ↦ by
        rw [← hsaddle, hout]
        exact walls_legTailOut (A := fun i : s ↦ g i) hA S r h hnat J hJ hT φ slot hslot hslot' zero
          M hM hMmap hrange
          zero E t τ)
      hdesc w E (hplaced' w E)
  let C := G.toDualChoice hplaced' hmem'
  let Z := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax (hplaced u u' hu) (hmem u u' hu)
    hA
  have hweight : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      Z.zoomedWeight E x.1 ≤ M (S.toSimplex E) x.1 := fun E x ↦
    (FrameChoice.zoomedWeight_inflectionZoom S r hn b hb I hI h hnat hax (hplaced u u' hu)
      (hmem u u' hu) hA E x).trans_le (hspec E x).1.1
  have hreachC : SimplexData.Stage.IsReached
      (birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) (isOpenCondition_isPairClass _ _) hB hn
        (isGoodOffHorizontal_classCondition _ _) (fun _ h ↦ h) h' S) C.dualStage := by
    refine (hreach u u' hu).inflectionStart_birth (ℓ₁ := fun {L} E ↦ legNewCovectors (k := k)
        (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
        (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
        (γ (S.toSimplex E)) (μ (S.toSimplex E)))
      h' (fun _ h ↦ h) hB hall (fun _ ↦ toSubmodule_baseGrass) S r hn b hb I hI h hnat hax
      (hplaced u u' hu) (hmem u u' hu) hA C
      (fun {L} E w ↦ rowWeightFactor hi (dataWeights (D (S.toSimplex E)) w))
      (fun {L} E w ↦ legStartProjection (k := k) (n := m + 1) (Fin.last (k + m)) hi
        (fun i : s ↦ g i) (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
        (D (S.toSimplex E)) (γ (S.toSimplex E)) (μ (S.toSimplex E)) w)
      (fun E ↦ (h (S.toSimplex E)).rowWeightFactor_spec) (fun e x ↦ by simp only [e]) ?hen
      (fun E w ↦ (h (S.toSimplex E)).legStartProjection_spec hn _ _ _ _ _ _ w) ?hsmall
      (fun E x ↦ FrameChoice.legDualEnds_start S r hn b hb I hI h hnat hax (hplaced u u' hu)
        (hmem u u' hu) hA E x _ _ _ _ _ _)
      (hzoom u u' hu) rfl hreads ?hkeep ℓ ?hnew ?hsame ?hplaced₁ hweight
      (fun E x ↦ hbd u u' (S.toSimplex E) x) hℓ hℓnat (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
      ?hsource ?hplaced₃ ?hbd₂
    case hen =>
      intro L L' f E x
      simp only [S.toSimplex_comap, dataWeights,
        TangleGeneral.Generation.OpenCurve.simplexPoint_val]
      rw [(hnat f (S.toSimplex E) x).1]
    case hsmall =>
      intro L E w
      have e := (h (S.toSimplex E)).scale_le_legStartScale hn (M (S.toSimplex E))
        (legEndProfile (fun i : s ↦ g i) ⟨a₀, hA⟩ (φ.app L (S.toSimplex E)))
        (legEndFraming (fun i : s ↦ g i) ⟨a₀, hA⟩ (φ.app L (S.toSimplex E)))
        (legEndProduct (fun i : s ↦ g i) ⟨a₀, hA⟩ (legEndSlope (fun i : s ↦ g i) hi
          (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
          (γ (S.toSimplex E)) (μ (S.toSimplex E))) (φ.app L (S.toSimplex E)))
        (fun _ ↦ (3 * ((m : ℝ) + 2))⁻¹) (M (S.toSimplex E)) w
      simp only [timedSelection_mul_eq_slopeMatrix hi] at e
      exact e
    case hkeep =>
      intro L E x
      simpa only [timedSelection_mul_eq_slopeMatrix hi] using
        (h (S.toSimplex E)).timedSelection_mul_legStartProjection hn hA x
    case hnew =>
      intro L E x j y hj _
      exact (FrameChoice.legCovectors_inflectionStart S r hn b hb I hI h hnat hax
        (hplaced u u' hu) (hmem u u' hu) hA E x j).1 y hj
    case hsame =>
      intro L E x j hj
      exact (FrameChoice.legCovectors_inflectionStart S r hn b hb I hI h hnat hax
        (hplaced u u' hu) (hmem u u' hu) hA E x j).2 hj
    case hplaced₁ =>
      intro L w E F G' B₁
      change IsPlanePlaced B₁.centre B₁.plane _ (G.intervals E)
      rw [hout]
      exact isPlanePlaced_legTailOut_raised (A := fun i : s ↦ g i) hA S r h hnat J hJ hT φ slot
        hslot hslot' zero M hM
        hMmap hrange zero hR E (Z.zoomedWeight_spec E).1 (Z.zoomedWeight_spec E).2
        (fun x ↦ FrameChoice.zoomedWeight_inflectionZoom S r hn b hb I hI h hnat hax
          (hplaced u u' hu) (hmem u u' hu) hA E x)
        (hweight E) w
    case hsource =>
      intro L E
      exact FrameChoice.exists_fixed_source_legMeetBase S r hn b hb I hI h hnat hax
        (hplaced u u' hu) (hmem u u' hu) hA (hzoom u u' hu) φ
        (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v E
        fun x c hc y _ ↦ legCovectorValues_dotProduct _ _ _ _ _ _ _ x hc _ y
    case hplaced₃ =>
      intro L w E
      rw [show C.intervals E = _ from hout E]
      exact isPlanePlaced_legTailOut_restart (A := fun i : s ↦ g i) hA S r h hnat J hJ hT φ slot
        hslot hslot' zero M hM
        hMmap hrange zero hR E w
    case hbd₂ =>
      intro L E x F' G' Y hY c hc
      have e : (F'.frame E).zoomedCovectors (G'.size (fun _ ↦ 1) E)
          (fun t ↦ (D (S.toSimplex E) t).covectorRead (k := k) (n := m + 1) (Fin.last (k + m)) hi) =
          legStartCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi (fun i : s ↦ g i)
            (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
            (γ (S.toSimplex E)) (μ (S.toSimplex E)) := funext fun y ↦ funext fun j ↦ by
        simp only [legStartCovectors, StraightFrame.zoomedCovectors, StraightFrame.startProduct,
          StraightFrame.scaledRead, G', FrameChoice.size_inflectionZoom_one]
        rfl
      obtain ⟨h₁, h₂⟩ := mem_boundSet_legStartFrames (A := fun i : s ↦ g i) hA r h φ hrange W
        (T₀.onData S) (W.tailRadius T₀ zero) M hM hE₁ hmap₁ E x
        (fun c hc ↦ (hspec E x).2.1 c hc) (J := G.intervals E) (hwin E x).1 (hwin E x).2 Y hY c hc
      refine ⟨fun τ hτ ↦ ?_, h₂⟩
      rw [e]
      exact h₁ τ hτ
  have hframes : C.toGraphChoice.endFrames (DualChoice.endsInMeet hp ⟨a₀, hA⟩ C) = φ :=
    (FrameChoice.endFrames_eq_inflectionZoom S r hn b hb I hI h hnat hax (hplaced u u' hu)
      (hmem u u' hu) hA (hzoom u u' hu) C.toGraphChoice _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl).trans
      (FrameChoice.endFrames_inflectionZoom_congr S r hn b hb I hI h hnat hax (hplaced u u' hu)
        (hmem u u' hu) hA (hzoom u u' hu)
        (legReadingWalls r b h hnat J hJ ha₀ T₀.endBound T₀.endBound)
        (legReadingWalls_map r b h hnat J hJ ha₀ hT T₀.endBound T₀.endBound)
        (hplaced _ _ hu₀) (hmem _ _ hu₀) (hzoom _ _ hu₀))
  have hwidth : ∀ {L} (E : S.Data L) (x : ExtSimplex L.unop.len),
      4 * axisEntry (meetMap p (⟨a₀, hA⟩ : ∃ i : s, g i = 1)
        (startDir (smoothPoint (φ.app L (S.toSimplex E)) x).1)) ≤
        W.width.value (S.toSimplex E) x := fun E x ↦
    (meetWidth_value _ (fun E ↦ φ.app _ (S.toSimplex E)) (fun e ↦ by rw [e])
      (fun f E ↦ (congrArg (fun z ↦ φ.app _ z) (S.toSimplex_comap f E)).trans
        (ConcreteCategory.congr_hom (φ.naturality f) _)) E x).ge
  have hin : ∀ {L} (E : S.Data L), IsWalledIn p
      ((G.isDualEnds E).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos hreads) 1 (side E)
      (G.intervals E)
      (meetEndIntervals (⟨a₀, hA⟩ : ∃ i : s, g i = 1) (φ.app L (S.toSimplex E)) (slot E)) := by
    intro L E
    refine DualChoice.isWalledIn_meet_starts (ax := (Fin.last (k + m) : Fin (k + (m + 1))))
      (⟨a₀, hA⟩ : ∃ i : s, g i = 1) C rfl m.succ_pos hreads (u := fun E ↦ φ.app _ (S.toSimplex E))
      W T₀ zero (legBeforeBound (A := fun i : s ↦ g i) hA S r h hnat J hJ φ slot hslot hslot' zero M
        hM hMmap hrange zero)
      slot hp (by rw [ha₀]) E (hT (S.toSimplex E)) (he E) rfl (hwidth E) ?_ ?_
      (fun c ↦ hside (S.toSimplex E) c)
    · exact (hout E).trans (W.zoomedOut_congr (T₀.onData S) (W.tailRadius T₀ zero)
        (Fin.last (k + m) : Fin (k + (m + 1))) hsaddle
        (fun E ↦ isSaddle_legMoveAt (A := fun i : s ↦ g i) hA r h φ M hM hrange _)
        (fun e ↦ by rw [e])
        (fun f E ↦ by
          rw [S.toSimplex_comap]
          exact legMoveAt_map (A := fun i : s ↦ g i) hA r h hnat φ M hM hMmap hrange f _)
        (C.isSaddle_saddle rfl m.succ_pos hreads) (C.saddle_congr rfl m.succ_pos hreads)
        (C.saddle_natural rfl m.succ_pos hreads) _ (Nat.succ_pos m) rfl hax E _)
    · exact fun x ↦ ⟨((h (S.toSimplex E)).endNumbers_spec hn x.1).1, by
        simp [W, T₀, legInTargets, meetInTargets, StraightFrame.normalisingShift, normalShift,
          StraightStarts.ofFrameData], by
        simp [W, T₀, legInTargets, meetInTargets, StraightFrame.weightedNormalSize, normalSize,
          StraightStarts.ofFrameData]⟩
  exact isWeakEquivalence_meetSlot_reading_of_dualBase hp ha₀ hv hv₂ hv₃ hlast d S G hplaced' hmem'
    hreachC φ hframes he a
    (fun E x ↦ FrameChoice.endProduct_legMeetBase S r hn b hb I hI h hnat hax (hplaced u u' hu)
      (hmem u u' hu) hA (hzoom u u' hu) φ (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v
      E x)
    hsrc hwt₀ hwt₁
    (fun E x ↦ FrameChoice.endMark_legMeetBase S r hn b hb I hI h hnat hax (hplaced u u' hu)
      (hmem u u' hu) hA (hzoom u u' hu) φ (fun E x ↦ hrange (S.toSimplex E) x) hM hMmap hℓ hℓnat v
      E x) slot (fun _ ↦ rfl) hslotSide hdesc
    (fun E x ↦ le_trans (show (1 : ℝ) ≤ 6 * ((m : ℝ) + 2) by
      nlinarith [(m : ℕ).cast_nonneg (α := ℝ)]) (hspec E x).1.2)
    side hin
    (fun w E ↦ G.dualGraph_mem_meetIn hp ha₀ h' (fun _ h ↦ h) hB hall
      (fun E ↦ φ.app _ (S.toSimplex E)) he _ hsrc hwt₀ hwt₁ hacongr (E := E') (fun _ ↦ rfl) hE'
      hℓ' hmapG hzero' W (T₀.onData S) (W.tailRadius T₀ zero) hΛ
      (fun E x ↦ (hspec E x).2.2.2) hwin slot side hwidth hin w E (hplaced' (fun _ ↦ 1) E)
      (hmem' (fun _ ↦ 1) E) _) t

end TangleGeneral.Higher
