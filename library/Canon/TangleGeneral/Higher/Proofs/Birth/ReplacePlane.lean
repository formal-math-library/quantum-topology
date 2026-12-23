import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelReading

/-!
# Other projections onto the planes of graphs

Graphs over planes see the projections which give the planes through their images alone, and so do
their labels sheared from source planes.  So the projections of a deformation through graphs may be
replaced by any natural fields of projections onto the same planes: the deformation is the same,
and so are the turns of its sources.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.replacePlane`: **the graphs with other projections.**

## Main results

* `TangleGeneral.Higher.GraphChoice.stage_replacePlane`: **the deformation is the same.**
* `TangleGeneral.Higher.GraphChoice.sourceTurn_replacePlane`: so are the turns.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- Projections with the same fixed vectors give one graph. -/
theorem planeGraphSet_congr_fixed {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}
    {P P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (h : ∀ (s : ExtSimplex l) y, P' s.1 y = y ↔ P s.1 y = y)
    (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (f : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (kk i) l) :
    planeGraphSet c P' f J = planeGraphSet c P f J :=
  Set.ext fun x ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ h x.2.2 _

namespace GraphChoice

section

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r)
  (P : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  (hP : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), IsPlaneField (P w D))
  (hfix : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + n) → ℝ), P w D s.1 y = y ↔ C.plane w D s.1 y = y)
  (hcongr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → ∀ s : ExtSimplex L.unop.len, P w D s.1 = P w D' s.1)
  (hnat : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L'.unop.len), P (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
      P w D (ExtSimplex.map f.unop.toOrderHom s).1)

include hfix in
/-- The graphs are placed over the new projections. -/
theorem placed_replacePlane {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    IsPlanePlaced (C.centre w D) (P w D) (C.height w D) (C.intervals w D) := by
  intro x hx i j h₁ h₂ u
  rw [planeGraphSet_congr_fixed (hfix w D)] at hx
  obtain ⟨v, hv, hu⟩ := C.placed w D x hx i j h₁ h₂ u
  exact ⟨v, (hfix w D x.2.2 v).2 hv, hu⟩

include hfix in
/-- The source planes lie over them. -/
theorem isSource_replacePlane {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (s : ExtSimplex L.unop.len) :
    IsSourcePlane (P w D s.1) r (pathStart (markProj π V)
      ((C.source w D).label ⟨(C.point D s, s), C.point_mem w D s⟩)) where
  apply_vertical := (C.isSource w D s).apply_vertical
  axis_ne := (C.isSource w D s).axis_ne
  axis_mem := (C.isSource w D s).axis_mem.imp fun u hu ↦ ⟨(hfix w D s u).2 hu.1, hu.2⟩
  over t ht hr := (hfix w D s _).2 ((C.isSource w D s).over t ht hr)

/-- The labelled graphs are the same. -/
theorem planeGraphLabelled_replacePlane {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    planeGraphLabelled (hP w D) (C.contDiff_centre w D) (C.contDiff_height w D)
        (C.placed_replacePlane P hfix w D) C.action (C.share w D) (C.source w D)
        (sectionPoints _ (C.point D) (C.point_mem w D))
        (fun q ↦ C.isSource_replacePlane P hfix w D q.1.2) = (C.graph w D).1 :=
  planeGraphLabelled_congr (hU := fun q ↦ C.isSource_replacePlane P hfix w D q.1.2)
    (hU' := fun q ↦ C.isSource w D q.1.2)
    (PBordSimplex.ext rfl (planeGraphSet_congr_fixed (hfix w D) _ _ _)) rfl rfl rfl

/-- **The graphs with other projections onto the same planes.** -/
def replacePlane : GraphChoice S r :=
  { C with
    plane := P
    isPlaneField := hP
    placed := C.placed_replacePlane P hfix
    isSource := C.isSource_replacePlane P hfix
    mem := fun w D ↦ (C.planeGraphLabelled_replacePlane P hP hfix w D).symm ▸ (C.graph w D).2
    congr := fun w _ _ h ↦
      ⟨(C.congr w h).1, (C.congr w h).2.1, fun s ↦
        ⟨((C.congr w h).2.2 s).1, ((C.congr w h).2.2 s).2.1, hcongr w h s,
          ((C.congr w h).2.2 s).2.2.2⟩⟩
    natural := fun f w D ↦
      ⟨(C.natural f w D).1, (C.natural f w D).2.1, fun s ↦
        ⟨((C.natural f w D).2.2 s).1, ((C.natural f w D).2.2 s).2.1, hnat f w D s,
          ((C.natural f w D).2.2 s).2.2.2⟩⟩ }

/-- **The deformation is the same.** -/
theorem stage_replacePlane : (C.replacePlane P hP hfix hcongr hnat).stage = C.stage := by
  have e : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (C.replacePlane P hP hfix hcongr hnat).graph w D = C.graph w D := fun w D ↦
    Subtype.ext (C.planeGraphLabelled_replacePlane P hP hfix w D)
  simp only [stage, e]

end

section Turns

variable {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {r : Fin (k + n)} (C : GraphChoice S r)
  (P : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
  (hP : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), IsPlaneField (P w D))
  (hfix : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + n) → ℝ), P w D s.1 y = y ↔ C.plane w D s.1 y = y)
  (hcongr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → ∀ s : ExtSimplex L.unop.len, P w D s.1 = P w D' s.1)
  (hnat : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L'.unop.len), P (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
      P w D (ExtSimplex.map f.unop.toOrderHom s).1)

/-- **The turns of the sources are the same.** -/
theorem sourceTurn_replacePlane {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    (C.replacePlane P hP hfix hcongr hnat).sourceTurn D s = C.sourceTurn D s := by
  refine sourceTurn_congr rfl (Submodule.ext fun y ↦ ?_)
  have e : ∀ {A : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}, (∀ u, A (A u) = A u) →
      (y ∈ LinearMap.range A.toLinearMap ↔ A y = y) := fun hA ↦
    ⟨by rintro ⟨u, rfl⟩; exact hA u, fun h ↦ ⟨y, h⟩⟩
  exact (e ((hP _ D).idem s)).trans
    ((hfix _ D s y).trans (e ((C.isPlaneField _ D).idem s)).symm)

end Turns

end GraphChoice

end TangleGeneral.Higher

end
