import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.CubicFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualIn
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners

/-!
# Walls in at the starts of a meet after moves of framings

Natural zooms and frames of a meet give natural intervals to move in to, those of a start before
the factors of the squeeze of the chosen maps, with the width four times their entries on the axis.
Chosen moves of framings which end at the models of these maps over walls out so zoomed, with
numbers above what this asks, are at the time one between walls at the corners of walls in to these
intervals, and the intervals move in to them.

## Main definitions

* `TangleGeneral.Higher.meetInTargets`: **zooms with the intervals of a meet.**
* `TangleGeneral.Higher.DualChoice.meetInMove`: **walls in to the starts of a meet.**

## Main results

* `TangleGeneral.Higher.DualChoice.isWalledIn_meet`: **walls at the corners.**
* `TangleGeneral.Higher.DualChoice.isReached_meetInMove`: **one more deformation.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hone : ∃ a, g a = 1) {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}

section Targets

variable {X : SSet.{0}} {S : SimplexData X}
  (u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L)
  (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))

/-- Four times the entries of the chosen maps on the axis, natural. -/
def meetWidth : NaturalFunction X :=
  NaturalFunction.ofData S
    (fun D ↦ ⟨fun s ↦ 4 * axisEntry (meetValue hone (u D) s.1), by
      have h : Continuous fun s : ExtSimplex _ ↦ meetValue hone (u D) s.1 :=
        (contDiff_meetValue hone (u D)).continuous.comp continuous_subtype_val
      exact continuous_const.mul ((continuous_apply _).comp (h.clm_apply continuous_const))⟩)
    (fun h ↦ by rw [hu h]) fun f D ↦ ContinuousMap.ext fun s ↦ by
      show 4 * axisEntry _ = 4 * axisEntry _
      rw [hun f D, meetValue_map]
      rfl

/-- The width at data. -/
theorem meetWidth_value {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len) :
    (meetWidth hone u hu hun).value (S.toSimplex D) s =
      4 * axisEntry (meetMap p hone (startDir (smoothPoint (u D) s).1)) := by
  show 4 * axisEntry (meetValue hone (u (S.choose (S.toSimplex D))) s.1) = _
  rw [hu (S.toSimplex_choose (S.toSimplex D)), meetValue_eq]

/-- **Natural zooms with the intervals of a meet to move in to**, those of the start of the slot of
each datum. -/
def meetInTargets
    (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
    (hslot : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → slot D = slot D')
    (hslot' : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), slot (S.comap f D) = slot D)
    (shift size :
      ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 1 + 1)) → ℝ)
    (hshift : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (shift D))
    (hsize : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (size D))
    (hpos : ∀ {L} (D : S.Data L) w r, 0 < size D w r)
    (congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ s : ExtSimplex L.unop.len, shift D s.1 = shift D' s.1 ∧ size D s.1 = size D' s.1)
    (natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      shift (S.comap f D) s.1 = shift D (ExtSimplex.map f.unop.toOrderHom s).1 ∧
        size (S.comap f D) s.1 = size D (ExtSimplex.map f.unop.toOrderHom s).1) :
    InTargets (n := m + 1) S d where
  shift := shift
  size := size
  target D := meetEndIntervals hone (u D) (slot D)
  width := meetWidth hone u hu hun
  smooth_shift := hshift
  smooth_size := hsize
  pos := hpos
  congr h := ⟨by rw [hu h, hslot h], congr h⟩
  natural f D :=
    ⟨by rw [hun f D, hslot' f D]; exact meetEndIntervals_map hone (u D) (slot D) f, natural f D⟩

end Targets

namespace DualChoice

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {π : C(W, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π V))).obj
    d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + (m + 1))}
  {κ : Type} [Fintype κ] {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : κ}
  (C : DualChoice S ax R₀ a₀) (hax : (ax : ℕ) + 1 = k + (m + 1)) (hm : 0 < m + 1)
  (hR₀ : ∀ (a : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + a →
    (r : ℕ) = k + (m + 1) + a - ((p : ℕ) + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)

/-- The paths of the members of the moves. -/
def saddle {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    SaddlePath k (m + 1) (ExtSimplex L.unop.len) I :=
  (C.isDualEnds D).saddlePath hax hm hR₀

/-- They are saddles. -/
theorem isSaddle_saddle {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.saddle hax hm hR₀ D).IsSaddle p (straightRestSign (m + 1) p) :=
  (C.isDualEnds D).isSaddle_saddlePath hax hm hR₀ rfl

/-- They depend on the simplices alone. -/
theorem saddle_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') : C.saddle hax hm hR₀ D = C.saddle hax hm hR₀ D' :=
  (C.isDualEnds D').saddlePath_comap (C.isDualEnds D) hax hm hR₀ (ContinuousMap.id _)
    fun s ↦ ((C.congr h).2.2 s).2

/-- They commute with maps of vertices. -/
theorem saddle_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L) :
    C.saddle hax hm hR₀ (S.comap f D) =
      (C.saddle hax hm hR₀ D).comap (simplexParameter f) :=
  (C.isDualEnds D).saddlePath_comap (C.isDualEnds _) hax hm hR₀ (simplexParameter f)
    fun s ↦ ((C.natural f D).2.2 s).2

variable {u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L}
  (G : InTargets (n := m + 1) S d) {κ' : Type} [Fintype κ'] {a₁ : κ'}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → κ' →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (T : StraightStarts S d a₁ R) (g₀ f₀ : NaturalFunction (Z : SSet))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))

/-- **Walls at the corners of walls in to the starts of a meet**, when the moves end at the models
of the chosen maps, over the zoomed walls out with the radius above the bound of the cubic, and
the zoomed intervals of the last time leave a gap around its critical values. -/
theorem isWalledIn_meet (hp : (p : ℕ) ≤ m) (hR : R₀ a₀ = slopeMatrix p 1)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (he : ∀ s, IsMeetEndAt hone (C.ends D) (u D) s)
    (htarget : G.target D = meetEndIntervals hone (u D) (slot D))
    (hwidth : ∀ s, 4 * axisEntry (meetMap p hone (startDir (smoothPoint (u D) s).1)) ≤
      G.width.value (S.toSimplex D) s)
    {c : Fin (k + (m + 1 + 1)) → ExtSimplex L.unop.len → ℝ}
    (hint : C.intervals D = G.zoomedOut T g₀ ax (C.saddle hax hm hR₀)
      (C.isSaddle_saddle hax hm hR₀) (C.saddle_congr hax hm hR₀) (C.saddle_natural hax hm hR₀)
      f₀ hm rfl hax D c)
    (hg : ∀ s, (G.foldReach T).value (S.toSimplex D) s ≤ g₀.value (S.toSimplex D) s)
    (hside : ∀ r, sideOf (c r) (T.intervals D r) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) r))
    (hends : ∀ r, sideOf (c r) (T.intervals D r) 0 = false ∧
      sideOf (c r) (T.intervals D r) (Fin.last _) = true)
    (hgap : ∀ t, ∃ g₁ g₂ : ℝ,
      let J := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + (m + 1)))
      (g₁ < -1 ∧ 1 < g₂) ∧ (J.a 0 t ≤ g₁ ∧ g₂ ≤ J.b (Fin.last _) t) ∧
        ∀ j, (sideOf (c (Fin.last (k + (m + 1)))) (T.intervals D (Fin.last (k + (m + 1)))) j =
            true → g₂ ≤ J.a j t) ∧
          (sideOf (c (Fin.last (k + (m + 1)))) (T.intervals D (Fin.last (k + (m + 1)))) j =
            false → J.b j t ≤ g₁)) :
    IsWalledIn p ((C.isDualEnds D).saddlePath hax hm hR₀) 1
      (fun r ↦ sideOf (c r) (T.intervals D r)) (C.intervals D)
      (meetEndIntervals hone (u D) (slot D)) := by
  obtain rfl : ax = Fin.last (k + m) := Fin.ext (by simp; omega)
  rw [← htarget, hint]
  refine G.isWalledIn T g₀ _ (C.saddle hax hm hR₀) _ _ _ f₀ hm rfl hax D c 1 (fun t ↦ ?_)
    (fun t ↦ ?_) hends
  · have hscale : 0 < axisEntry (meetMap p hone (startDir (smoothPoint (u D) t).1)) :=
      (exists_isRowPositive_meetMap hone (smoothPoint (u D) t).2).choose_spec.axisEntry_pos
    have hprofile : ∀ Y, (C.saddle hax hm hR₀ D).profile (Y, (t, 1)) =
        (C.ends D).endProfile (Y, t.1) := fun Y ↦
      (((C.isDualEnds D).saddlePath_end hax hm hR₀ t (K := fun _ ↦ 0) (fun _ _ ↦ 0)
        fun _ _ ↦ 0).2.2.2.1 Y :)
    obtain ⟨x₀, -, hi⟩ := (C.isDualEnds D).inflected t.1
    obtain ⟨g₁, g₂, hg₁₂, hw, hl⟩ := hgap t
    refine G.isWalledFold_zoomedOut T g₀ _ (C.saddle hax hm hR₀) _ _ _ f₀ hm rfl hax D c 1
      (x₀ := x₀) hscale (hwidth t) (fun Y ↦ ?_) ?_ (hg t) hg₁₂ hw hl
    · rw [hprofile, (he t).profile]
      simp [pairAxisProfile, TangleGeneral.Generation.chirality]
    · simpa only [hprofile] using hi
  · obtain ⟨hw, hf⟩ :=
      (he t).isWalled_meetEndIntervals hp (c := slot D) (C.isDualEnds D) hax hm hR₀ hR
      (side := fun r ↦ sideOf (c r) (T.intervals D r)) hside
    rw [htarget]
    exact ⟨_, hw, hf, neg_le_neg (hwidth t), hwidth t⟩

variable (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))
  (hslot : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → slot D = slot D')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), slot (S.comap f D) = slot D)
  (side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool)
  (hin : ∀ {L} (D : S.Data L), IsWalledIn p ((C.isDualEnds D).saddlePath hax hm hR₀) 1 (side D)
    (C.intervals D) (meetEndIntervals hone (u D) (slot D)))

include hin in
/-- The graphs are placed on the way in. -/
theorem isPlanePlaced_meetIn {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    IsPlanePlaced ((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).centre
      ((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).plane
      (((C.ends D).timedFrame R₀ a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0)
      (inIntervals p (C.intervals D) (meetEndIntervals hone (u D) (slot D)) w) :=
  (C.isDualEnds D).isPlanePlaced_wallsIn hax hm hR₀ w fun t ↦ ⟨side D, (hin D).corners t⟩

variable (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
  dualGraph (C.isDualEnds D) C.action (C.isPlanePlaced_meetIn hone hax hm hR₀ slot side hin w D)
    (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈ Z.obj L)

/-- **Walls in to the starts of a meet.** -/
def meetInMove : IntervalMove C.toGraphChoice.heldEnd :=
  C.inMove p (fun D ↦ meetEndIntervals hone (u D) (slot D)) (fun h ↦ by rw [hu h, hslot h])
    (fun f D ↦ by rw [hun f D, hslot' f D]; exact meetEndIntervals_map hone (u D) (slot D) f)
    (fun w D ↦ C.isPlanePlaced_meetIn hone hax hm hR₀ slot side hin w D) hmem

include hu hun hslot hslot' in
/-- **Walls in to the starts of a meet keep reached deformations.** -/
theorem isReached_meetInMove {f₁ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₁ C.dualStage) :
    SimplexData.Stage.IsReached f₁
      (C.meetInMove hone hax hm hR₀ slot hu hun hslot hslot' side hin hmem).toGraphChoice.stage :=
  SimplexData.Stage.IsReached.wallsIn C p (fun D ↦ meetEndIntervals hone (u D) (slot D))
    (fun h ↦ by rw [hu h, hslot h])
    (fun f D ↦ by rw [hun f D, hslot' f D]; exact meetEndIntervals_map hone (u D) (slot D) f)
    _ _ hreach

end DualChoice

end TangleGeneral.Higher
