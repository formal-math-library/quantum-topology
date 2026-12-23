import Canon.TangleGeneral.Higher.Proofs.Birth.DualProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionZoomReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualReach
import Canon.TangleGeneral.Higher.Proofs.Meets.LegEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.LegStartEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndValuesStage

/-!
# The data of the moves of framings of the chain at the meets

Over the zoom of the straight frames of data at the inflections, natural parameters of a meet whose
frames span the zoomed planes and natural weights give the ends at the meet; the zoomed sources
with moved covectors are families through the points at the inflections, their planes lifts along
the slopes which the products at the ends read, and the marks at the end are those carried by the
chosen maps.  So these are data of moves of framings from the end of the zoom to the chosen maps.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.dualBaseAtEnd`: data from the end of chosen graphs.
* `TangleGeneral.Higher.FrameChoice.legMeetBase`: **the data.**

## Main results

* `TangleGeneral.Higher.FrameChoice.pathStart_legMeetBase_eq_zero_iff`: **the planes are lifts.**
* `TangleGeneral.Higher.FrameChoice.weights_legMeetBase`: the families have no weights there.
* `TangleGeneral.Higher.FrameChoice.endProduct_legMeetBase`, `endMark_legMeetBase`: the products
  and marks at the end.
* `TangleGeneral.Higher.DualBase.exists_fixed_source_zero`,
  `FrameChoice.exists_fixed_source_legMeetBase`: **the marks at the time zero.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace GraphChoice

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} {ι : Type} [Fintype ι]
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- **Data of moves of framings from the end of chosen graphs**: their intervals and points, their
sources with moved covectors, ends over their planes and given marks. -/
def dualBaseAtEnd (C : GraphChoice S ax) (E : ∀ {L}, S.Data L → DualEnds k n i L.unop.len)
    (hE : ∀ {L} (D : S.Data L), IsDualEnds R₀ a₀ (E D))
    (hplane : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      (E D).plane s.1 = C.plane (fun _ ↦ 1) D s.1)
    {ℓ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Fin (n + 1) → Fin (k + (n + 1)) → ℝ)}
    (hℓ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ℓ D = ℓ D')
    (hℓnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ℓ (S.comap f D) s = ℓ D (ExtSimplex.map f.unop.toOrderHom s))
    (m₁ : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, Mark k n))
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ s : ExtSimplex L.unop.len, m₁ D s = m₁ D' s ∧ (E D).fixed s.1 = (E D').fixed s.1)
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      m₁ (S.comap f D) s = m₁ D (ExtSimplex.map f.unop.toOrderHom s) ∧
        (E (S.comap f D)).fixed s.1 = (E D).fixed (ExtSimplex.map f.unop.toOrderHom s).1) :
    DualBase S ax R₀ a₀ where
  ends := E
  isDualEnds := hE
  intervals := C.intervals fun _ ↦ 1
  family := C.covectorSource i ℓ fun _ ↦ 1
  point := C.point
  point_mem := C.point_mem_covectorSource i ℓ fun _ ↦ 1
  isSource D s := by
    rw [hplane]
    exact C.isSource_covectorSource i ℓ (fun _ ↦ 1) D s
  endMark := m₁
  congr {L D D'} h := by
    obtain ⟨hI, hs, hp⟩ := C.congr (fun _ ↦ 1) h
    exact ⟨hI, by rw [covectorSource, covectorSource, hℓ h, hs],
      fun s ↦ ⟨(hp s).1, hcongr h s⟩⟩
  natural {L L'} f D := by
    have h := C.natural f (fun _ ↦ 1) D
    have hs : C.source (fun _ ↦ 1) (S.comap f D) =
        (C.source (fun _ ↦ 1) D).spatial f.unop.toOrderHom := h.2.1
    refine ⟨h.1, ?_, fun s ↦ ⟨(h.2.2 s).1, hnat f D s⟩⟩
    rw [covectorSource, covectorSource, hs]
    refine changeValues_spatial _ _ _ _ fun s v ↦ ?_
    show Mark.moveCovectors i v (ℓ (S.comap f D) s) _ = Mark.moveCovectors i v _ _
    rw [hℓnat f D s]
    exact congrArg _ (ExtSimplex.stepTime_map f.unop.toOrderHom (fun _ ↦ 1) s).symm

end GraphChoice

/-- **At the time zero the values at the points are those of the family**, where these read the
rows and the product at the start on the lifts of the planes along slopes. -/
theorem DualBase.exists_fixed_source_zero {k n i : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
    {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} {ι : Type} [Fintype ι]
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} (G : DualBase S ax R₀ a₀)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (c : ExtSimplex L.unop.len → ℝ)
    (hsrc : ∀ s t, (pathStart (markProj π (Mark k n))
        ((G.family D).label ⟨(G.point D s, s), G.point_mem D s⟩)).1 t = 0 →
      ∃ y, (G.ends D).plane s.1 y = y ∧ euclidVectorL (k + (n + 1)) (slopeLift ax (c s) *ᵥ y) = t)
    (hrows : ∀ (s : ExtSimplex L.unop.len) (a : Fin (n + 1)) (ha : (a : ℕ) ≤ i) y,
      (G.ends D).plane s.1 y = y →
        ((G.family D).label ⟨(G.point D s, s), G.point_mem D s⟩).1.1.2.1 a ⬝ᵥ
            (slopeLift ax (c s) *ᵥ y) =
          ((G.ends D).startRows s.1 *ᵥ y) ⟨a, Nat.lt_succ_of_le ha⟩)
    (hprod : ∀ (s : ExtSimplex L.unop.len) y y', (G.ends D).plane s.1 y = y →
      (G.ends D).plane s.1 y' = y' →
        weightedDot ((G.family D).label ⟨(G.point D s, s), G.point_mem D s⟩).1.1.2.2.1
            (slopeLift ax (c s) *ᵥ y) (slopeLift ax (c s) *ᵥ y') =
          y ⬝ᵥ (G.ends D).startProduct s.1 *ᵥ y') :
    ∃ f : C(ExtSimplex L.unop.len × Mark k n, Mark k n),
      G.source (fun _ ↦ 0) D = changeValues f (G.family D) ∧
        ∀ s, let w := ((G.family D).label ⟨(G.point D s, s), G.point_mem D s⟩).1.1.2
          f (s, w) = w := by
  refine ⟨(G.ends D).valueMap (G.isDualEnds D) (G.point_mem D)
    (fun s ↦ (G.isSource D s).apply_vertical) (G.endMark D) fun _ ↦ 0, rfl, fun s ↦ ?_⟩
  have hτ : StraightFrame.moveTime (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) s.1 = 0 := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hc : DualEnds.rowClock (StraightFrame.moveTime fun _ ↦ (0 : ℝ)) s.1 = 0 := by
    rw [DualEnds.rowClock, hτ, pieceClock_zero]
  obtain ⟨hrow, hsplit⟩ := DualEnds.fieldsAt_zero_eq (G.isDualEnds D) s.1
  have e₀ : ∀ τ, ((G.ends D).fieldsAt τ R₀ a₀).rows s.1 =
      ((G.ends D).fieldsAt (fun _ ↦ τ s.1) R₀ a₀).rows s.1 ∧
      ((G.ends D).fieldsAt τ R₀ a₀).splitForm s.1 =
        ((G.ends D).fieldsAt (fun _ ↦ τ s.1) R₀ a₀).splitForm s.1 := fun _ ↦ ⟨rfl, rfl⟩
  have hlift : ∀ x, tangentMatrix (sourcePlanes (G.point_mem D) s) *ᵥ x = x →
      (G.ends D).plane s.1 (horizontal k n x) = horizontal k n x ∧
        slopeLift ax (c s) *ᵥ horizontal k n x = x := fun x hx ↦ by
    obtain ⟨y, hy, e⟩ := hsrc s _ (apply_eq_zero_of_tangentMatrix_mulVec hx)
    have e₀ : slopeLift ax (c s) *ᵥ y = x := euclidVectorL_injective _ e
    have e₁ : horizontal k n x = y := by rw [← e₀, horizontal_slopeLift_mulVec]
    exact ⟨by rw [e₁]; exact hy, by rw [e₁]; exact e₀⟩
  intro w
  show (G.ends D).valueAt R₀ a₀ (StraightFrame.moveTime fun _ ↦ (0 : ℝ))
    (sourcePlanes (G.point_mem D) s) s.1 w (G.endMark D s) = w
  refine IsDualEnds.valueAt_zero hc (fun a ha x hx ↦ ?_) fun x x' hx hx' ↦ ?_
  · obtain ⟨hP, e⟩ := hlift x hx
    have key := hrows s a ha _ hP
    rw [e, ← hrow] at key
    rw [(e₀ _).1, hτ]
    exact key
  · obtain ⟨hP, e⟩ := hlift x hx
    obtain ⟨hP', e'⟩ := hlift x' hx'
    have key := hprod s _ _ hP hP'
    rw [e, e', ← hsplit] at key
    rw [(e₀ _).2, hτ]
    exact key

namespace FrameChoice

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type} [Fintype ι] {hi : (p : ℕ) + 1 ≤ m + 1}
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet.{0}))
  (r : (Z : SSet.{0}) ⟶ (Labelled (r := 0) (e := k) (n := m + 2)
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))))).obj d)
  (hn : 1 ≤ m + 1)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet.{0}).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
    I ((Z : SSet.{0}).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p (r.app L z) (b z) (D z) (g z)
      (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet.{0}).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet.{0}).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet.{0}).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1))
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight (Fin.last (k + m)) w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k (m + 1))
      (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)
  (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈ Z.obj L)
  (u : (Z : SSet.{0}) ⟶ (meetFrameSet p A : SSet.{0}))
  (hrange : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
    let x := S.toSimplex E
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x)
    LinearMap.range (startDir (smoothPoint (u.app L x) s).1).toLinearMap = LinearMap.range
      (zoomedPlane (F.weightedNormalSize (dataWeights (D x))) F.plane s.1).toLinearMap)
  {M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hM : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L),
    ContDiff ℝ ∞ (M z) ∧ ∀ w, 0 < M z w)
  (hMnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    M ((Z : SSet.{0}).map f z) s.1 = M z (ExtSimplex.map f.unop.toOrderHom s).1)
  {ℓ : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, Fin (m + 2) → Fin (k + (m + 2)) → ℝ)}
  (hℓ : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → ℓ E = ℓ E')
  (hℓnat : ∀ {L L'} (f : L ⟶ L') (E : S.Data L) (s : ExtSimplex L'.unop.len),
    ℓ (S.comap f E) s = ℓ E (ExtSimplex.map f.unop.toOrderHom s))
  (v : Mark k (m + 1))

/-- **The data of the moves of framings to the chosen maps**: the ends at the meet, the intervals
and points of the zoom, its sources with moved covectors and the carried marks. -/
def legMeetBase :
    DualBase (k := k) (n := m + 1) (i := (p : ℕ)) S (Fin.last (k + m))
      (fun a ↦ slopeMatrix p (A a)) a₀ :=
  ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).dualBaseAtEnd
    (fun {L} E ↦ legMeetEnds A hi ⟨a₀, hA⟩
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E)) (u.app L (S.toSimplex E)) (M (S.toSimplex E)))
    (fun E ↦ by
      simpa only [timedSelection_mul_eq_slopeMatrix hi] using
        (h (S.toSimplex E)).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (hM _).1 (hM _).2 (hrange E))
    (fun E s ↦
      (plane_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA hzoom E s).symm)
    hℓ hℓnat
    (fun {L} E ↦ ⟨fun s ↦ carriedMark p (meetValue ⟨a₀, hA⟩ (u.app L (S.toSimplex E)) s.1) v,
      continuous_carriedMark_meetValue _ _ continuous_const⟩)
    (fun {L E E'} e s ↦
      ⟨congrArg (fun x ↦ carriedMark p (meetValue ⟨a₀, hA⟩ (u.app L x) s.1) v) e,
        congrArg (fun x ↦ (legMeetEnds A hi ⟨a₀, hA⟩
          (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) (u.app L x) (M x)).fixed
            s.1) e⟩)
    fun {L L'} f E s ↦ by
      constructor
      · show carriedMark p (meetValue _ (u.app L' (S.toSimplex (S.comap f E))) s.1) v = _
        rw [S.toSimplex_comap, NatTrans.naturality_apply, meetValue_map]
        rfl
      · rw [S.toSimplex_comap]
        have hσ : r.app L' ((Z : SSet.{0}).map f (S.toSimplex E)) =
            (r.app L (S.toSimplex E) : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
          ConcreteCategory.congr_hom (r.naturality f) _
        rw [hσ]
        exact legMeetEnds_fixed_map _ f (NatTrans.naturality_apply u f _) rfl (fun _ ↦ rfl)
          (hnat f _ s).1 (hnat f _ s).2.1 (hnat f _ s).2.2 (hMnat f _ s)

variable {L : SimplexCategoryᵒᵖ} (E : S.Data L) (s : ExtSimplex L.unop.len)

/-- **The planes at the points are lifts along the slopes of the products at the ends.** -/
theorem pathStart_legMeetBase_eq_zero_iff
    (t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2)))) :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let x := S.toSimplex E
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1)))
        ((G.family E).label ⟨(G.point E s, s), G.point_mem E s⟩)).1 t = 0 ↔
      ∃ y, (G.ends E).plane s.1 y = y ∧ euclidVectorL (k + (m + 2))
        (slopeLift (Fin.last (k + m)) (legEndSlope A hi
          (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) s.1) *ᵥ y) = t := by
  intro G x
  refine ((readings_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s).1 t).trans ?_
  simp only [zoomedPlane, size_inflectionZoom_one, legEndSlope, simplexPoint_val]
  rfl

/-- **The products at the ends are those of the carried marks along these slopes.** -/
theorem endProduct_legMeetBase :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let x := S.toSimplex E
    let F := startDir (smoothPoint (u.app L x) s).1
    (G.ends E).endProduct s.1 = meetValueProduct F (meetFraming (p := p) ⟨a₀, hA⟩ F)
      (meetMapFactor p ⟨a₀, hA⟩ F) (legEndSlope A hi (LabelledSimplex.toPBordSimplex (r.app L x))
        (D x) (g x) (μ x) s.1) := by
  intro G x F
  show legEndProduct A _ _ _ s.1 = _
  simp only [legEndProduct, startValue, toSimplex_val, id, F, x]

/-- **The marks at the end are the carried ones.** -/
theorem endMark_legMeetBase :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let B := meetValue ⟨a₀, hA⟩ (u.app L (S.toSimplex E)) s.1
    G.endMark E s = (markTwistAction k (m + 1)).act
      (timesEuclid (horizontalLift (B.comp (axisShift B)))) (shearRowMark p B v) :=
  rfl

/-- **The families have no weights at the points.** -/
theorem weights_legMeetBase :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    ((G.family E).label ⟨(G.point E s, s), G.point_mem E s⟩).1.1.2.2.2 = 0 :=
  weights_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s

/-- **The source at the time zero has the marks of the moved covectors at the points**, where the
new covectors read the rows at the start on the lifts. -/
theorem exists_fixed_source_legMeetBase
    (hrows : ∀ (s : ExtSimplex L.unop.len) (c : Fin (m + 2)) (hc : (c : ℕ) ≤ p)
      (y : Fin (k + (m + 1)) → ℝ),
      let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
        hℓnat v
      let x := S.toSimplex E
      (G.ends E).plane s.1 y = y →
        ℓ E s c ⬝ᵥ (slopeLift (Fin.last (k + m)) (legEndSlope A hi
          (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) s.1) *ᵥ y) =
        ((G.ends E).startRows s.1 *ᵥ y) ⟨c, Nat.lt_succ_of_le hc⟩) :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let Φ := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    ∃ f : C(ExtSimplex L.unop.len × Mark k (m + 1), Mark k (m + 1)),
      G.source (fun _ ↦ 0) E =
          changeValues f (changeValues (covectorMap (p : ℕ) (ℓ E) fun _ ↦ 1)
            (Φ.source (fun _ ↦ 1) E)) ∧
        ∀ s, let w := ((changeValues (covectorMap (p : ℕ) (ℓ E) fun _ ↦ 1)
            (Φ.source (fun _ ↦ 1) E)).label
              ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
                (h (S.toSimplex E)).exists_inflection s, s), Φ.point_mem _ E s⟩).1.1.2
          f (s, w) = w := by
  intro G Φ
  let x := S.toSimplex E
  refine G.exists_fixed_source_zero E (fun s ↦ legEndSlope A hi
      (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) s.1)
    (fun s t ht ↦ (pathStart_legMeetBase_eq_zero_iff S r hn b hb I hI h hnat hax hplaced hmem hA
      hzoom u hrange hM hMnat hℓ hℓnat v E s t).1 ht)
    (fun s a ha y hy ↦ ?_) fun s y y' hy hy' ↦ ?_
  · have hone : ∀ t c c' : ℝ, t = 1 → (1 - t) * c + t * c' = c' := fun t c c' e ↦ by
      rw [e]
      ring
    exact ((GraphChoice.dotProduct_covectorSource (Φ.toGraphChoice hzoom) (p : ℕ) ℓ (fun _ ↦ 1) E
      s ha _).trans (hone _ _ _ (ExtSimplex.stepTime_one s))).trans (hrows s a ha y hy)
  · have hq := (legDualEnds_start (k := k) (n := m + 1) (ax := Fin.last (k + m)) (hi := hi) S r hn
      b hb I hI h hnat hax hplaced hmem hA E s (M x)
      (legEndProfile A ⟨a₀, hA⟩ (u.app L x)) (legEndFraming A ⟨a₀, hA⟩ (u.app L x))
      (legEndProduct A ⟨a₀, hA⟩ (legEndSlope A hi (LabelledSimplex.toPBordSimplex (r.app L x))
        (D x) (g x) (μ x)) (u.app L x)) (fun _ ↦ (3 * ((m : ℝ) + 2))⁻¹) (M x))
    refine Eq.trans ?_ (orthoRead_dotProduct ((G.isDualEnds E).posDef_start s.1) y y')
    rw [show (G.ends E).startProduct s.1 = _ from hq.2.2.2.1]
    have hdot := (readings_inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA E s).2.1
    refine Eq.trans ?_ (hdot y y' (hq.2.1 ▸ hy) (hq.2.1 ▸ hy'))
    simp only [legEndSlope, simplexPoint_val, size_inflectionZoom_one, x]
    rfl

end FrameChoice

end TangleGeneral.Higher

end
