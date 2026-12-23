import Canon.TangleGeneral.Higher.Proofs.Birth.DualSimplices
import Canon.TangleGeneral.Higher.Proofs.Meets.EndFactorKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.LegBase

/-!
# The covectors of the moves to the chosen maps at a leg

The slopes of the zoomed sources depend on the simplices alone, so the covectors of the values of
the data at a meet along them are continuous and natural over the simplices, and over the ends
there second derivatives zero are allowed at all times.  They do not read the weight of the ends,
so the weight may be chosen from their margins.

## Main results

* `TangleGeneral.Higher.FrameChoice.fixed_legMeetEnds_map`: the ends of simplices are natural.
* `TangleGeneral.Higher.FrameChoice.covectorsAt_legMeetBase_map`: **the covectors are natural.**
* `TangleGeneral.Higher.FrameChoice.covectorsAt_legMeetBase_congr`: **they do not read the weight.**
* `TangleGeneral.Higher.FrameChoice.zero_mem_dualBoundSet_legMeetBase`: **zero is allowed.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000
-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.FrameChoice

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

include h hrange hM in
/-- The ends at the simplices are ends of moves. -/
theorem isDualEnds_legMeetEnds_simplex ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet.{0}).obj L) :
    IsDualEnds (fun c ↦ slopeMatrix p (A c)) a₀ (legMeetEnds A hi ⟨a₀, hA⟩
      (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) (u.app L x) (M x)) := by
  obtain ⟨E, rfl⟩ := S.exists_eq x
  simpa only [timedSelection_mul_eq_slopeMatrix hi] using
    (h (S.toSimplex E)).isDualEnds_legMeetEnds ⟨a₀, hA⟩ hA (hM _).1 (hM _).2 (hrange E)

include hnat hMnat in
/-- **The ends at the simplices are natural.** -/
theorem fixed_legMeetEnds_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) :
    (legMeetEnds A hi ⟨a₀, hA⟩ (LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet.{0}).map f x)))
        (D ((Z : SSet.{0}).map f x)) (g ((Z : SSet.{0}).map f x)) (μ ((Z : SSet.{0}).map f x))
        (u.app L' ((Z : SSet.{0}).map f x)) (M ((Z : SSet.{0}).map f x))).fixed s.1 =
      (legMeetEnds A hi ⟨a₀, hA⟩ (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x)
        (u.app L x) (M x)).fixed (ExtSimplex.map f.unop.toOrderHom s).1 := by
  have hσ : r.app L' ((Z : SSet.{0}).map f x) =
      (r.app L x : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) _
  rw [hσ]
  exact legMeetEnds_fixed_map _ f (NatTrans.naturality_apply u f _) rfl (fun _ ↦ rfl)
    (hnat f x s).1 (hnat f x s).2.1 (hnat f x s).2.2 (hMnat f x s)

/-- **The covectors are continuous.** -/
theorem continuous_covectorsAt_legMeetBase ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet.{0}).obj L) :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ G.covectorsAt
      (fun {L} (E : S.Data L) (s : ExtSimplex L.unop.len) ↦ legEndSlope A hi
        (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
        (g (S.toSimplex E)) (μ (S.toSimplex E)) s.1) x q.1 q.2 := by
  intro G
  exact G.continuous_covectorsAt _
    (fun E ↦ ((h (S.toSimplex E)).contDiff_legEndSlope hA).continuous.comp continuous_subtype_val) x

/-- **The covectors are natural.** -/
theorem covectorsAt_legMeetBase_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L')
    (x : (Z : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len) :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let a := fun {L} (E : S.Data L) (s : ExtSimplex L.unop.len) ↦ legEndSlope A hi
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E)) s.1
    G.covectorsAt a ((Z : SSet.{0}).map f x) s =
      G.covectorsAt a x (ExtSimplex.map f.unop.toOrderHom s) := by
  intro G a
  refine G.covectorsAt_map a (fun {L E E'} e ↦ funext fun t ↦ ?_) (fun {L L'} φ E t ↦ ?_) f x s
  · show legEndSlope A hi _ _ _ _ t.1 = legEndSlope A hi _ _ _ _ t.1
    rw [e]
  · show legEndSlope A hi (LabelledSimplex.toPBordSimplex (r.app L' (S.toSimplex (S.comap φ E))))
        (D _) (g _) (μ _) t.1 = _
    rw [S.toSimplex_comap]
    have hσ : r.app L' ((Z : SSet.{0}).map φ (S.toSimplex E)) =
        (r.app L (S.toSimplex E) : LabelledSimplex _ _ _).spatial φ.unop.toOrderHom :=
      ConcreteCategory.congr_hom (r.naturality φ) _
    rw [hσ]
    exact legEndSlope_map φ rfl (fun _ ↦ rfl) (hnat φ _ t).1 (hnat φ _ t).2.1 (hnat φ _ t).2.2

/-- **Zero is allowed at all times** over the ends at the simplices. -/
theorem zero_mem_dualBoundSet_legMeetBase ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) (τ : ℝ) :
    let G := legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
      hℓnat v
    let a := fun {L} (E : S.Data L) (s : ExtSimplex L.unop.len) ↦ legEndSlope A hi
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E)) s.1
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet (fun c ↦ slopeMatrix p (A c)) a₀ (Fin.last (k + m)) A
      (fun ⦃L⦄ (x : (Z : SSet.{0}).obj L) ↦ legMeetEnds A hi ⟨a₀, hA⟩
        (LabelledSimplex.toPBordSimplex (r.app L x)) (D x) (g x) (μ x) (u.app L x) (M x))
      (G.covectorsAt a) x := by
  intro G a
  exact G.zero_mem_dualBoundSet_covectorsAt a (fun {L E E'} e ↦ funext fun t ↦ by
      show legEndSlope A hi _ _ _ _ t.1 = legEndSlope A hi _ _ _ _ t.1
      rw [e])
    (isDualEnds_legMeetEnds_simplex S r (b := b) h (hA := hA) (u := u) hrange hM) (fun _ _ ↦ rfl)
    (show (p : ℕ) ≤ m + 1 by omega) m.succ_pos hax
    (slopeMatrix_one_reads (Nat.le_of_succ_le_succ hi) hA)
    (fun _ _ c y b _ ↦ slopeMatrix_mulVec_rowDir (Nat.le_of_succ_le_succ hi) (A c) b y)
    (fun E t q ↦ pathStart_legMeetBase_eq_zero_iff S r hn b hb I hI h hnat hax hplaced hmem hA
      hzoom u hrange hM hMnat hℓ hℓnat v E t q) x s τ

/-- **The covectors do not read the weight, the walls or where the graphs stay.** -/
theorem covectorsAt_legMeetBase_congr
    (I' : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
    (hI' : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
      I' ((Z : SSet.{0}).map f z) = fun a ↦ (I' z a).spatial f.unop.toOrderHom)
    (hplaced' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
      let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
      IsPlanePlaced F.centre F.plane (F.timedHeight (Fin.last (k + m)) w) (I' z))
    (hmem' : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
      frameGraph ((h z).isStraightFrame hn) (hplaced' w z) (markTwistAction k (m + 1))
        (markedFamily r b z)
        (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
        (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
        ((h z).isSource hn hax) ∈ Z.obj L)
    (hzoom' : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      (inflectionZoom S r hn b hb I' hI' h hnat hax hplaced' hmem' hA).labelled w E ∈ Z.obj L)
    {M' : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hM' : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L),
      ContDiff ℝ ∞ (M' z) ∧ ∀ w, 0 < M' z w)
    (hMnat' : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
      (s : ExtSimplex L'.unop.len),
      M' ((Z : SSet.{0}).map f z) s.1 = M' z (ExtSimplex.map f.unop.toOrderHom s).1)
    (a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ) ⦃L : SimplexCategoryᵒᵖ⦄
    (x : (Z : SSet.{0}).obj L) :
    (legMeetBase S r hn b hb I' hI' h hnat hax hplaced' hmem' hA hzoom' u hrange hM' hMnat' hℓ
        hℓnat v).covectorsAt a x =
      (legMeetBase S r hn b hb I hI h hnat hax hplaced hmem hA hzoom u hrange hM hMnat hℓ
        hℓnat v).covectorsAt a x :=
  DualBase.covectorsAt_congr _ a _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩) x

end TangleGeneral.Higher.FrameChoice

end
