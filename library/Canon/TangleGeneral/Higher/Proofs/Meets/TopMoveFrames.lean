import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetMove

/-!
# The frames at the end of a move over a zoomed front

The frames of the fields at the end of the move over parameters of a meet, and the slopes these
fields read, depend on the simplices alone and commute with maps of vertices, as the walls chosen
for them ask.

## Main results

* `TangleGeneral.Higher.FrameChoice.frame_endFields_topMeetMove_congr`: on the simplices alone.
* `TangleGeneral.Higher.FrameChoice.frame_endFields_topMeetMove_natural`: **naturality.**
-/

open CategoryTheory MonoidalCategory Opposite Matrix Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The slopes read at the end are one** where the frames, dual framings, factors, sides, axes
and products are. -/
theorem TopFields.readSlopes_withEndFraming_congr {k n l l' : ℕ} {ι : Type*} [Fintype ι]
    (R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ) {F : TopFields k (n + 1) n l}
    {F' : TopFields k (n + 1) n l'} {b b' : Bool}
    {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {D' : (Fin (l' + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (l + 1) → ℝ) → (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    {L' : (Fin (l' + 1) → ℝ) →
      (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    {δ : (Fin (l + 1) → ℝ) → ℝ} {δ' : (Fin (l' + 1) → ℝ) → ℝ} {u : Fin (l + 1) → ℝ}
    {u' : Fin (l' + 1) → ℝ} (hb : b' = b) (hD : D' u' = D u) (hL : L' u' = L u) (hδ : δ' u' = δ u)
    (hv : F'.axis u' = F.axis u) (hq : F'.product u' = F.product u) (a : ι) :
    (F'.withEndFraming b' D' L' δ').readSlopes R₀ u' a =
      (F.withEndFraming b D L δ).readSlopes R₀ u a := by
  simp only [TopFields.readSlopes, TopFields.rows, TopFields.withEndFraming, hb, hD, hL, hδ, hv, hq]

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ι : Type} [Fintype ι] {ax : Fin (k + (n + 1))}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (C₁ : FrameChoice S ax R) (K : CoordinateFactors k (n + 1) S)
  (hne : ∀ {L} (D : S.Data L) u,
    (C₁.frame D).lift u (dualRow ((C₁.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C₁.frame D).endSlope u < 0)
  (hone : ∃ a, g a = 1)
  (u : (Z : SSet) ⟶ withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}))
  (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
  {κ : Type} [Fintype κ] (R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ) (i₀ : κ)

/-- **The frames and slopes depend on the simplices alone.** -/
theorem FrameChoice.frame_endFields_topMeetMove_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (e : S.toSimplex D = S.toSimplex D') (s : ExtSimplex L.unop.len) :
    let T := C₁.topMeetMove K hne hneg hone u a
    ((T.endFields D).frame R₀).fixed s.1 = ((T.endFields D').frame R₀).fixed s.1 ∧
      (T.endFields D).readSlopes R₀ s.1 i₀ = (T.endFields D').readSlopes R₀ s.1 i₀ := by
  intro T
  have hF : (C₁.frame D').normalised.fixed s.1 = (C₁.frame D).normalised.fixed s.1 :=
    congrArg (fun G ↦ G.normalised.fixed 0) ((C₁.congr e).2.2 s).2.symm
  have hb : T.side D' = T.side D :=
    (congrArg (fun x ↦ (show Bool from (u.app L x).2)) e).symm
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hf⟩ := frame_fixed_meetEndFields_congr hone
    (u.app L (S.toSimplex D)).1 (F := (C₁.frame D).normalised)
    (c := fun v ↦ horizontalFactor (K.factor D v))
    (P := meetEndPlane hone (u.app L (S.toSimplex D)).1)
    (q := fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v)
    R₀ hb (show smoothPoint (u.app L (S.toSimplex D')).1 s =
      smoothPoint (u.app L (S.toSimplex D)).1 s by rw [e]) hF
    (c' := fun v ↦ horizontalFactor (K.factor D' v))
    (P' := meetEndPlane hone (u.app L (S.toSimplex D')).1)
    (q' := fun v ↦ (C₁.frame D').zoomedMetric (C₁.normalisedFactor K D') v)
    (by rw [K.congr e s]) (by rw [e])
    (by
      have hr : (C₁.frame D').read s.1 = (C₁.frame D).read s.1 :=
        congrArg (fun G ↦ G.read 0) hF
      simp only [StraightFrame.zoomedMetric, StraightFrame.zoomRead, hr,
        C₁.normalisedFactor_congr K D hne hneg e s])
  exact ⟨hf.symm, (TopFields.readSlopes_withEndFraming_congr R₀ hb h₁ h₂ h₃ h₄ h₅ i₀).symm⟩

/-- **They commute with maps of vertices.** -/
theorem FrameChoice.frame_endFields_topMeetMove_natural {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L')
    (D : S.Data L) (s : ExtSimplex L'.unop.len) :
    let T := C₁.topMeetMove K hne hneg hone u a
    let s' := ExtSimplex.map φ.unop.toOrderHom s
    ((T.endFields (S.comap φ D)).frame R₀).fixed s.1 = ((T.endFields D).frame R₀).fixed s'.1 ∧
      (T.endFields (S.comap φ D)).readSlopes R₀ s.1 i₀ = (T.endFields D).readSlopes R₀ s'.1 i₀ := by
  intro T s'
  have hu : u.app L' (S.toSimplex (S.comap φ D)) =
      (withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0})).map φ
        (u.app L (S.toSimplex D)) := by
    rw [S.toSimplex_comap]
    exact NatTrans.naturality_apply u φ (S.toSimplex D)
  have hu₁ : (u.app L' (S.toSimplex (S.comap φ D))).1 =
      (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}).map φ (u.app L (S.toSimplex D)).1 :=
    congrArg Prod.fst hu
  have hb : T.side (S.comap φ D) = T.side D := congrArg Prod.snd hu
  have hF : (C₁.frame (S.comap φ D)).normalised.fixed s.1 =
      (C₁.frame D).normalised.fixed s'.1 :=
    congrArg (fun G ↦ G.normalised.fixed 0) ((C₁.natural φ D).2.2 s).2
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, hf⟩ := frame_fixed_meetEndFields_congr hone
    (u.app L (S.toSimplex D)).1 (F := (C₁.frame D).normalised)
    (c := fun v ↦ horizontalFactor (K.factor D v))
    (P := meetEndPlane hone (u.app L (S.toSimplex D)).1)
    (q := fun v ↦ (C₁.frame D).zoomedMetric (C₁.normalisedFactor K D) v)
    R₀ hb (show smoothPoint (u.app L' (S.toSimplex (S.comap φ D))).1 s =
      smoothPoint (u.app L (S.toSimplex D)).1 s' by rw [hu₁, smoothPoint_map]) hF
    (c' := fun v ↦ horizontalFactor (K.factor (S.comap φ D) v))
    (P' := meetEndPlane hone (u.app L' (S.toSimplex (S.comap φ D))).1)
    (q' := fun v ↦ (C₁.frame (S.comap φ D)).zoomedMetric
      (C₁.normalisedFactor K (S.comap φ D)) v)
    (by rw [K.natural φ D s]) (by rw [hu₁, meetEndPlane_map])
    (by
      have hr : (C₁.frame (S.comap φ D)).read s.1 = (C₁.frame D).read s'.1 :=
        congrArg (fun G ↦ G.read 0) hF
      simp only [StraightFrame.zoomedMetric, StraightFrame.zoomRead, hr,
        C₁.normalisedFactor_natural K D hne hneg φ s, s'])
  exact ⟨hf, TopFields.readSlopes_withEndFraming_congr R₀ hb h₁ h₂ h₃ h₄ h₅ i₀⟩

end TangleGeneral.Higher

end
