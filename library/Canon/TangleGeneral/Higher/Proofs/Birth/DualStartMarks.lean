import Canon.Lemmas.TangleGeneral.StepTime
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks

/-!
# Covectors moved before a move of framings

A move of framings starts at marks whose covectors up to the axis are the rows on the whole plane,
while the covectors of a straight end only project to them.  So at the end of chosen graphs these
covectors move straight to given ones, the graphs, the other covectors, the products and the
weights staying.

## Main definitions

* `TangleGeneral.Higher.Mark.moveCovectors`: the marks with moved covectors.
* `TangleGeneral.Higher.GraphChoice.covectorChoice`: **the graphs with moved covectors.**

## Main results

* `TangleGeneral.Higher.GraphChoice.covectorStage_zero`: where they start.
* `TangleGeneral.Higher.GraphChoice.dotProduct_covectorSource`: **their readings.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.moveCovectors`: they are reached.
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The mark with its covectors up to `i` moved straight to given ones.** -/
def Mark.moveCovectors (i : ℕ) (v : Mark k n) (ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) (c : ℝ) :
    Mark k n :=
  (fun a ↦ if (a : ℕ) ≤ i then (1 - c) • v.1 a + c • ℓ a else v.1 a, v.2)

/-- At zero it is the mark. -/
theorem Mark.moveCovectors_zero (i : ℕ) (v : Mark k n)
    (ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) : Mark.moveCovectors i v ℓ 0 = v :=
  Prod.ext (funext fun a ↦ by simp [moveCovectors]) rfl

/-- The readings of the covectors up to `i` move straight. -/
theorem Mark.dotProduct_moveCovectors {i : ℕ} (v : Mark k n)
    (ℓ : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) (c : ℝ) {a : Fin (n + 1)} (ha : (a : ℕ) ≤ i)
    (x : Fin (k + (n + 1)) → ℝ) :
    (Mark.moveCovectors i v ℓ c).1 a ⬝ᵥ x = (1 - c) * (v.1 a ⬝ᵥ x) + c * (ℓ a ⬝ᵥ x) := by
  simp [moveCovectors, ha, add_dotProduct, smul_dotProduct]

/-- It depends continuously on all three. -/
theorem Mark.continuous_moveCovectors {Y : Type*} [TopologicalSpace Y] (i : ℕ)
    {v : Y → Mark k n} {ℓ : Y → Fin (n + 1) → Fin (k + (n + 1)) → ℝ} {c : Y → ℝ}
    (hv : Continuous v) (hℓ : Continuous ℓ) (hc : Continuous c) :
    Continuous fun y ↦ Mark.moveCovectors i (v y) (ℓ y) (c y) := by
  refine Continuous.prodMk (continuous_pi fun a ↦ ?_) hv.snd
  split_ifs
  · exact ((continuous_const.sub hc).smul ((continuous_apply a).comp hv.fst)).add
      (hc.smul ((continuous_apply a).comp hℓ))
  · exact (continuous_apply a).comp hv.fst

/-- The maps of the values at times of the vertices. -/
def covectorMap {l : ℕ} (i : ℕ) (ℓ : C(ExtSimplex l, Fin (n + 1) → Fin (k + (n + 1)) → ℝ))
    (w : Fin (l + 1) → ℝ) : C(ExtSimplex l × Mark k n, Mark k n) :=
  ⟨fun q ↦ Mark.moveCovectors i q.2 (ℓ q.1) (ExtSimplex.stepTime w q.1),
    Mark.continuous_moveCovectors i continuous_snd (ℓ.continuous.comp continuous_fst)
      ((isSmooth_stepTime w).continuous.comp continuous_fst)⟩

namespace GraphChoice

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r) (i : ℕ)
  (ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ))
  {L : SimplexCategoryᵒᵖ}

/-- The source with moved covectors. -/
def covectorSource (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len :=
  changeValues (covectorMap i (ℓ D) w) (C.source (fun _ ↦ 1) D)

/-- Its point is that of the source. -/
theorem point_mem_covectorSource (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) : C.point D s ∈ fibre (C.covectorSource i ℓ w D).M s :=
  C.point_mem (fun _ ↦ 1) D s

/-- Its plane lies over the plane at the end. -/
theorem isSource_covectorSource (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    IsSourcePlane (C.plane (fun _ ↦ 1) D s.1) r
      (pathStart (markProj π (Mark k n))
        ((C.covectorSource i ℓ w D).label
          ⟨(C.point D s, s), C.point_mem_covectorSource i ℓ w D s⟩)) :=
  C.isSource (fun _ ↦ 1) D s

/-- The graph with moved covectors at given times. -/
def covectorGraph (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun a ↦ (d.unop a).len) L.unop.len :=
  planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre (fun _ ↦ 1) D)
    (C.contDiff_height (fun _ ↦ 1) D) (C.placed (fun _ ↦ 1) D) C.action (C.share (fun _ ↦ 1) D)
    (C.covectorSource i ℓ w D)
    (sectionPoints _ (C.point D) (C.point_mem_covectorSource i ℓ w D))
    (fun q ↦ C.isSource_covectorSource i ℓ w D q.1.2)

/-- **The graphs at the end with moved covectors**, when they stay in the part. -/
def covectorChoice
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D')
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s))
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      C.covectorGraph i ℓ w D ∈ Z.obj L) : GraphChoice S r where
  intervals _ D := C.intervals (fun _ ↦ 1) D
  centre _ D := C.centre (fun _ ↦ 1) D
  plane _ D := C.plane (fun _ ↦ 1) D
  height _ D := C.height (fun _ ↦ 1) D
  source := C.covectorSource i ℓ
  point := C.point
  point_mem := C.point_mem_covectorSource i ℓ
  isPlaneField _ D := C.isPlaneField _ D
  contDiff_centre _ D := C.contDiff_centre _ D
  contDiff_height _ D := C.contDiff_height _ D
  placed _ D := C.placed _ D
  action := C.action
  share _ D := C.share (fun _ ↦ 1) D
  isSource := C.isSource_covectorSource i ℓ
  mem := hmem
  congr := fun {L} w {D D'} h ↦ by
    obtain ⟨hI, hs, hp⟩ := C.congr (fun _ ↦ 1) h
    exact ⟨hI, by rw [covectorSource, covectorSource, hcongr h, hs], hp⟩
  natural := fun {L L'} f w D ↦ by
    obtain ⟨hI, hs, hp⟩ := C.natural f (fun _ ↦ 1) D
    refine ⟨hI, ?_, hp⟩
    show changeValues _ _ = (changeValues _ _).spatial _
    rw [show C.source (fun _ ↦ 1) (S.comap f D) =
      (C.source (fun _ ↦ 1) D).spatial f.unop.toOrderHom from hs]
    exact changeValues_spatial _ _ _ _ fun s v ↦ by
      show Mark.moveCovectors _ _ _ _ = Mark.moveCovectors _ _ _ _
      rw [hnat, ExtSimplex.stepTime_map]
  share_congr _ _ _ h := C.share_congr (fun _ ↦ 1) h
  share_natural f _ D s := C.share_natural f (fun _ ↦ 1) D s

/-- **The readings of the moved source**: the weights and products of the source, the covectors up
to `i` straight on the way. -/
theorem dotProduct_covectorSource (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) {a : Fin (n + 1)} (ha : (a : ℕ) ≤ i)
    (x : Fin (k + (n + 1)) → ℝ) :
    ((C.covectorSource i ℓ w D).label
        ⟨(C.point D s, s), C.point_mem_covectorSource i ℓ w D s⟩).1.1.2.1 a ⬝ᵥ x =
      (1 - ExtSimplex.stepTime w s) *
          (((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2.1 a ⬝ᵥ x) +
        ExtSimplex.stepTime w s * (ℓ D s a ⬝ᵥ x) :=
  Mark.dotProduct_moveCovectors _ _ _ ha x

variable {C i ℓ}
  {hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D'}
  {hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s)}
  {hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    C.covectorGraph i ℓ w D ∈ Z.obj L}

/-- **They start at the end of the graphs.** -/
theorem covectorStage_zero (D : S.Data L) :
    S.toSimplex ((C.covectorChoice i ℓ hcongr hnat hmem).stage.deform (fun _ ↦ 0) D) =
      C.graph (fun _ ↦ 1) D := by
  refine ((C.covectorChoice i ℓ hcongr hnat hmem).toSimplex_stage _ D).trans (Subtype.ext ?_)
  show C.covectorGraph i ℓ _ D = _
  refine planeGraphLabelled_congr (hU := fun q ↦ C.isSource_covectorSource i ℓ _ D q.1.2)
    (hU' := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) rfl ?_ rfl rfl
  exact changeValues_of_fixed (fun s v ↦ by
    show Mark.moveCovectors _ _ _ _ = v
    rw [ExtSimplex.stepTime_zero, Mark.moveCovectors_zero]) _

end GraphChoice

/-- **Moving the covectors keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.moveCovectors {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
    {S : SimplexData (Z : SSet)} {r : Fin (k + n)} {C : GraphChoice S r} {i : ℕ}
    {ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ)}
    {hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D'}
    {hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s)}
    {f₀ : S.Stage} (hreach : SimplexData.Stage.IsReached f₀ C.stage)
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      C.covectorGraph i ℓ w D ∈ Z.obj L) :
    SimplexData.Stage.IsReached f₀ (C.covectorChoice i ℓ hcongr hnat hmem).stage :=
  hreach.step fun _ D ↦
    (C.toSimplex_stage _ D).trans (GraphChoice.covectorStage_zero (hmem := hmem) D).symm

end TangleGeneral.Higher

end
