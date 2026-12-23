import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# Moving the values of graphs alone

At the end of a deformation through graphs over planes the graphs may stay and the values at their
source points move, by maps chosen at the times which fix these values at the time zero.  The
values of the graphs follow the shears from the moved ones.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.valuedChoice`: **the graphs with moving values.**

## Main results

* `TangleGeneral.Higher.planeGraphLabelled_changeValues_of_fixed`: fixed values keep the graph.
* `TangleGeneral.Higher.GraphChoice.valuedStage_zero`: it starts at the end of the graphs.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.valued`: **it is reached.**
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

section Fixed

variable {l : ℕ} {kk kk' : Fin (k + (n + 1)) → ℕ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  {hP : IsPlaneField P} {hc : ContDiff ℝ ∞ c} {hh : ContDiff ℝ ∞ h}
  {hJ : IsPlanePlaced c P h J} {r : Fin (k + n)} {α : TwistAction k (n + 1) V}
  {a : C(ExtSimplex l, unitInterval)}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l}
  {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho : ∀ s, o s ∈ fibre ρ.M s}

/-- **Maps of values which fix those at the source points keep the graph.** -/
theorem planeGraphLabelled_changeValues_of_fixed
    {hU : ∀ q : points (planeGraphBordism hP hc hh J hJ).M, IsSourcePlane (P q.1.2.1) r
      (pathStart (markProj π V) (ρ.label (sectionPoints _ o ho q)))}
    (f : C(ExtSimplex l × V, V))
    (hf : ∀ s, f (s, (ρ.label ⟨(o s, s), ho s⟩).1.1.2) = (ρ.label ⟨(o s, s), ho s⟩).1.1.2) :
    planeGraphLabelled hP hc hh hJ α a (changeValues f ρ)
        (sectionPoints _ o (M' := (changeValues f ρ).M) ho) hU =
      planeGraphLabelled hP hc hh hJ α a ρ (sectionPoints _ o ho) hU := by
  refine LabelledSimplex.ext_label rfl fun q hq _ ↦
    Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  exact congrArg (α.act _) (hf q.2)

end Fixed

namespace GraphChoice

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r)
  (f : ∀ {L : SimplexCategoryᵒᵖ}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    C(ExtSimplex L.unop.len × V, V))

/-- A graph at the end with moved values. -/
abbrev valuedGraph {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre _ D)
    (C.contDiff_height _ D) (C.placed _ D) C.action (C.share (fun _ ↦ 1) D)
    (changeValues (f w D) (C.source (fun _ ↦ 1) D))
    (sectionPoints _ (C.point D) (M' := (changeValues (f w D) (C.source (fun _ ↦ 1) D)).M)
      (C.point_mem (fun _ ↦ 1) D))
    fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2

/-- **The graphs at the end with moving values**, when they stay in the part. -/
def valuedChoice
    (hcongr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
      S.toSimplex D = S.toSimplex D' → f w D = f w D')
    (hnat : ∀ {L L'} (φ : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
      (s : ExtSimplex L'.unop.len) (v : V),
      f (w ∘ φ.unop.toOrderHom) (S.comap φ D) (s, v) =
        f w D (ExtSimplex.map φ.unop.toOrderHom s, v))
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      C.valuedGraph f w D ∈ Z.obj L) : GraphChoice S r where
  intervals _ D := C.intervals (fun _ ↦ 1) D
  centre _ D := C.centre (fun _ ↦ 1) D
  plane _ D := C.plane (fun _ ↦ 1) D
  height _ D := C.height (fun _ ↦ 1) D
  source w D := changeValues (f w D) (C.source (fun _ ↦ 1) D)
  point := C.point
  point_mem _ D := C.point_mem (fun _ ↦ 1) D
  isPlaneField _ D := C.isPlaneField _ D
  contDiff_centre _ D := C.contDiff_centre _ D
  contDiff_height _ D := C.contDiff_height _ D
  placed _ D := C.placed _ D
  action := C.action
  share _ D := C.share (fun _ ↦ 1) D
  isSource _ D := C.isSource _ D
  mem := hmem
  congr w D D' h := by
    obtain ⟨hI, hρ, hp⟩ := C.congr (fun _ ↦ 1) h
    exact ⟨hI, by rw [hcongr w h, hρ], hp⟩
  natural φ w D := by
    obtain ⟨hI, hρ, hp⟩ := C.natural φ (fun _ ↦ 1) D
    refine ⟨hI, ?_, hp⟩
    simp only [Function.comp_def] at hρ
    rw [hρ]
    exact changeValues_spatial _ _ _ _ (hnat φ w D)
  share_congr _ _ _ h := C.share_congr _ h
  share_natural φ _ D s := C.share_natural φ (fun _ ↦ 1) D s

variable
  (hcongr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → f w D = f w D')
  (hnat : ∀ {L L'} (φ : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L'.unop.len) (v : V),
    f (w ∘ φ.unop.toOrderHom) (S.comap φ D) (s, v) =
      f w D (ExtSimplex.map φ.unop.toOrderHom s, v))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), C.valuedGraph f w D ∈ Z.obj L)
  (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L) (s : ExtSimplex L.unop.len),
    f (fun _ ↦ 0) D
        (s, ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2) =
      ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2)
include h₀

/-- **It starts at the end of the graphs.** -/
theorem valuedStage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((C.valuedChoice f hcongr hnat hmem).stage.deform (fun _ ↦ 0) D) =
      C.graph (fun _ ↦ 1) D :=
  ((C.valuedChoice f hcongr hnat hmem).toSimplex_stage _ D).trans
    (Subtype.ext (planeGraphLabelled_changeValues_of_fixed
      (hU := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) _ (h₀ L D)))

/-- **It is reached** from a deformation ending on the graphs. -/
theorem _root_.TangleGeneral.Higher.SimplexData.Stage.IsReached.valued {g₀ last : S.Stage}
    (hreach : SimplexData.Stage.IsReached g₀ last)
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) = C.graph (fun _ ↦ 1) D) :
    SimplexData.Stage.IsReached g₀ (C.valuedChoice f hcongr hnat hmem).stage :=
  hreach.step fun L D ↦
    (hlast L D).trans (C.valuedStage_zero f hcongr hnat hmem h₀ D).symm

end GraphChoice

end TangleGeneral.Higher

end
