import Canon.TangleGeneral.Higher.Proofs.Birth.LegRestartKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.LegStartCovectors
import Canon.TangleGeneral.Higher.Proofs.Meets.LegBase

/-!
# The covectors before the moves of framings of the chain at the meets

Before a move of framings from the normalised end of the straight move of data its covectors go,
up to the axis, to those which read the rows at the start.  In the coordinates of the product at the
start they go from the covectors of the data carried by the zoom to the rows there.  They are
natural, so they are the covectors of the chain at the meets.

## Main definitions

* `TangleGeneral.Higher.legStartRows`: the rows at the start.
* `TangleGeneral.Higher.legNewCovectors`: **the covectors moved to in the coordinates.**
* `TangleGeneral.Higher.IsFrameData.legCovectors`: **the covectors moved to.**

## Main results

* `TangleGeneral.Higher.legCovectorValues_dotProduct`: **they read the rows on lifts.**
* `TangleGeneral.Higher.legCovectors_fields_map`: **they are natural.**
* `TangleGeneral.Higher.FrameChoice.legCovectors_inflectionStart`: **the readings which the chain
  asks.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Fields

variable {k n i l l' : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {K : Fin (k + (n + 1)) → ℕ}
  (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (D : ExtSimplex l → BirthPoint k n)
  (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)

/-- **The rows at the start** of the move of framings of data. -/
def legStartRows (u : Fin (l + 1) → ℝ) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  let F := inflectionFrame ax hi A σ D g μ
  F.startRows (F.weightedNormalSize (dataWeights D)) (fun w ↦ rowWeightFactor hi (dataWeights D w))
    u

/-- **The covectors moved to in these coordinates**: up to `i` the rows. -/
def legNewCovectors (s : ExtSimplex l) (c : Fin (n + 1)) : Fin (k + n) → ℝ :=
  let F := inflectionFrame ax hi A σ D g μ
  if hc : (c : ℕ) ≤ i then
    (legStartRows ax hi A σ D g μ s.1 *
      orthoBasis (F.startProduct (F.weightedNormalSize (dataWeights D)) s.1))
        ⟨c, Nat.lt_succ_of_le hc⟩
  else legStartCovectors ax hi A σ D g μ s c

/-- The covectors moved to: up to `i` the rows on the horizontal coordinates. -/
def legCovectorValues (s : ExtSimplex l) (c : Fin (n + 1)) : Fin (k + (n + 1)) → ℝ :=
  if hc : (c : ℕ) ≤ i then
    legStartRows ax hi A σ D g μ s.1 ⟨c, Nat.lt_succ_of_le hc⟩ ᵥ*
      LinearMap.toMatrix' (horizontal k n).toLinearMap
  else 0

/-- **They read the rows on lifts along any slope.** -/
theorem legCovectorValues_dotProduct (s : ExtSimplex l) {c : Fin (n + 1)} (hc : (c : ℕ) ≤ i)
    (a : ℝ) (y : Fin (k + n) → ℝ) :
    legCovectorValues ax hi A σ D g μ s c ⬝ᵥ (slopeLift ax a *ᵥ y) =
      (legStartRows ax hi A σ D g μ s.1 *ᵥ y) ⟨c, Nat.lt_succ_of_le hc⟩ := by
  rw [legCovectorValues, dif_pos hc, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe, horizontal_slopeLift_mulVec]
  rfl

variable {σ D g μ} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K l'}
  {D' : ExtSimplex l' → BirthPoint k n} {g' : ℝ × (Fin (l' + 1) → ℝ) → ℝ}
  {μ' : ExtSimplex l' → ℝ}

/-- **They commute with maps of vertices** where the data do. -/
theorem legCovectors_fields_map {f : Fin (l' + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
      (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
    {s : ExtSimplex l'} (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ Y, g' (Y, s.1) = g (Y, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s)) :
    legNewCovectors ax hi A σ' D' g' μ' s =
        legNewCovectors ax hi A σ D g μ (ExtSimplex.map f s) ∧
      legCovectorValues ax hi A σ' D' g' μ' s =
        legCovectorValues ax hi A σ D g μ (ExtSimplex.map f s) := by
  have hF := inflectionFrame_fixed_map ax hi A hM hI hD hg hμ
  have ht : dataWeights D' s.1 = dataWeights D (ExtSimplex.map f s).1 := by
    simp only [dataWeights, simplexPoint_val, hD]
  have e : ∀ {o : ℕ} (F : StraightFrame k n i o) t u,
      F.startRows (F.weightedNormalSize t) (fun w ↦ rowWeightFactor hi (t w)) u =
        (F.fixed u).startRows ((F.fixed u).weightedNormalSize fun _ ↦ t u)
          (fun _ ↦ rowWeightFactor hi (t u)) 0 ∧
      F.startProduct (F.weightedNormalSize t) u =
        (F.fixed u).startProduct ((F.fixed u).weightedNormalSize fun _ ↦ t u) 0 ∧
      F.scaledRead (F.weightedNormalSize t) u =
        (F.fixed u).scaledRead ((F.fixed u).weightedNormalSize fun _ ↦ t u) 0 :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  have hrows : legStartRows ax hi A σ' D' g' μ' s.1 =
      legStartRows ax hi A σ D g μ (ExtSimplex.map f s).1 := by
    rw [legStartRows, legStartRows, (e _ _ _).1, (e _ _ (ExtSimplex.map f s).1).1, hF, ht]
  have hold := legStartCovectors_congr ax hi A hM hI hD hg hμ
  refine ⟨funext fun c ↦ ?_, funext fun c ↦ ?_⟩
  · simp only [legNewCovectors, hrows, hold]
    rw [(e _ _ _).2.1, (e _ _ (ExtSimplex.map f s).1).2.1, hF, ht]
  · simp only [legCovectorValues, hrows]

end Fields

namespace IsFrameData

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {p : Fin (n + 1)}
  {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι}
  (hA : A a₀ = 1)
include h hn hax hA

/-- The rows at the start are smooth. -/
theorem contDiff_legStartRows (c : Fin (i + 1)) (r : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ legStartRows ax hi A σ.toPBordSimplex D g μ u c r :=
  (h.isStraightFrame hn).contDiff_startRows
    ((h.isStraightFrame hn).contDiff_normalisingShift_size (h.endAxis_ne_zero hn hax hA)
      (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights).2
    (fun _ _ ↦ Real.exp_pos _)
    (fun _ ↦ ((contDiff_pi.1 h.contDiff_dataWeights _).div_const 2).exp) c r

/-- **The covectors moved to in the coordinates are continuous.** -/
theorem continuous_legNewCovectors :
    Continuous (legNewCovectors ax hi A σ.toPBordSimplex D g μ) := by
  have hF := h.isStraightFrame hn
  have ha := (hF.contDiff_normalisingShift_size (h.endAxis_ne_zero hn hax hA)
    (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights).2
  have hQ := contDiff_orthoBasis (hF.contDiff_startProduct ha)
    (hF.posDef_startProduct (h.legSize_pos hn))
  refine continuous_pi fun c ↦ ?_
  by_cases hc : (c : ℕ) ≤ i
  · simp only [legNewCovectors, dif_pos hc]
    exact continuous_pi fun r ↦ ((contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_mul_apply
      (fun a r ↦ (h.contDiff_legStartRows hn hax hA a r).contDiffAt (x := u))
      (fun r r' ↦ (hQ r r').contDiffAt) _ r).continuous).comp continuous_subtype_val
  · simp only [legNewCovectors, dif_neg hc]
    exact (continuous_apply c).comp (h.continuous_legStartCovectors hn hax hA)

/-- **The covectors moved to.** -/
def legCovectors : C(ExtSimplex l, Fin (n + 1) → Fin (k + (n + 1)) → ℝ) :=
  ⟨legCovectorValues ax hi A σ.toPBordSimplex D g μ, continuous_pi fun c ↦ by
    by_cases hc : (c : ℕ) ≤ i
    · simp only [legCovectorValues, dif_pos hc]
      exact Continuous.matrix_vecMul (continuous_pi fun r ↦
        (h.contDiff_legStartRows hn hax hA _ r).continuous.comp continuous_subtype_val)
        continuous_const
    · simp only [legCovectorValues, dif_neg hc]
      exact continuous_const⟩

omit hax hA in
/-- **The covectors moved to read the rows on the coordinates of the product at the start.** -/
theorem legNewCovectors_dotProduct (s : ExtSimplex l) {c : Fin (n + 1)} (hc : (c : ℕ) ≤ i)
    (y : Fin (k + n) → ℝ) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    legNewCovectors ax hi A σ.toPBordSimplex D g μ s c ⬝ᵥ
        orthoRead (F.startProduct (F.weightedNormalSize (dataWeights D)) s.1) y =
      (legStartRows ax hi A σ.toPBordSimplex D g μ s.1 *ᵥ y) ⟨c, Nat.lt_succ_of_le hc⟩ := by
  intro F
  have hp : (F.startProduct (F.weightedNormalSize (dataWeights D)) s.1).PosDef :=
    (h.isStraightFrame hn).posDef_startProduct (h.legSize_pos hn) _
  rw [legNewCovectors, dif_pos hc]
  exact (dotProduct_mulVec _ _ _).symm.trans
    (congrArg (fun v ↦ (legStartRows ax hi A σ.toPBordSimplex D g μ s.1 *ᵥ v)
      ⟨c, Nat.lt_succ_of_le hc⟩) (orthoLift_orthoRead hp y))

end IsFrameData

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

include hnat in
/-- **The covectors moved to are natural.** -/
theorem legCovectors_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (E : S.Data L)
    (s : ExtSimplex L'.unop.len) :
    (h (S.toSimplex (S.comap f E))).legCovectors hn hax hA s =
      (h (S.toSimplex E)).legCovectors hn hax hA (ExtSimplex.map f.unop.toOrderHom s) := by
  show legCovectorValues _ _ _ _ _ _ _ s = legCovectorValues _ _ _ _ _ _ _ _
  rw [S.toSimplex_comap]
  have hσ : r.app L' ((Z : SSet.{0}).map f (S.toSimplex E)) =
      (r.app L (S.toSimplex E) : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) _
  rw [hσ]
  exact (legCovectors_fields_map (k := k) (n := m + 1) (Fin.last (k + m)) hi A rfl (fun _ ↦ rfl)
    (hnat f _ s).1 (hnat f _ s).2.1 (hnat f _ s).2.2).2

/-- **The covectors read as the chain asks**: up to `p` the new ones on the lifts as those in the
coordinates, above it these are the old ones carried by the zoom. -/
theorem legCovectors_inflectionStart {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (s : ExtSimplex L.unop.len) (j : Fin (m + 2)) :
    let x := S.toSimplex E
    let σ := LabelledSimplex.toPBordSimplex (r.app L x)
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D x) (g x) (μ x)
    let ℓ₁ := legNewCovectors (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ (D x) (g x) (μ x)
    (∀ y, (j : ℕ) ≤ p →
        (h x).legCovectors hn hax hA s j ⬝ᵥ (slopeLift (Fin.last (k + m))
          (inflectionZoomSlope S r hn b hb I hI h hnat hax hplaced hmem hA E s) *ᵥ y) =
        ℓ₁ s j ⬝ᵥ orthoRead (F.startProduct (F.weightedNormalSize (dataWeights (D x))) s.1) y) ∧
      ((p : ℕ) < j → ℓ₁ s j = F.zoomedCovectors
        ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).size (fun _ ↦ 1) E)
        (fun t ↦ (D x t).covectorRead (Fin.last (k + m)) hi) s j) := by
  intro x σ F ℓ₁
  refine ⟨fun y hj ↦ ?_, fun hj ↦ ?_⟩
  · exact (legCovectorValues_dotProduct _ _ _ _ _ _ _ s hj _ y).trans
      ((h x).legNewCovectors_dotProduct hn s hj y).symm
  · simp only [ℓ₁, legNewCovectors, dif_neg (not_le.2 hj), legStartCovectors,
      StraightFrame.zoomedCovectors, StraightFrame.startProduct, StraightFrame.scaledRead,
      size_inflectionZoom_one, F, σ, x]

end FrameChoice

end TangleGeneral.Higher

end
