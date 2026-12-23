import Canon.TangleGeneral.Higher.Proofs.Birth.MarkCentre
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins

/-!
# The magnifications of moving the marks

For a natural open condition on parameters and second derivatives which allows zero, the
magnifications over which second derivatives up to a bound are allowed are margins closed upwards.
That of the segments from the marks at the centres to the smooth marks near them is one.

## Main definitions

* `TangleGeneral.Higher.segmentMargins`: **the magnifications of moving the marks.**

## Main results

* `TangleGeneral.Higher.isUpperSet_segmentMargins`: they are closed upwards.
* `TangleGeneral.Higher.mem_segmentValueSet_of_segmentMargins`: **the second derivatives up to the
  bound are allowed.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- Flat enough magnifications allow the second derivatives up to the bound, magnified. -/
theorem mem_of_isFlatEnough_const {T : Type*} {U : Set (T × ℝ)}
    {lo hi b : T → ℝ} {s : T} {Λ c : ℝ} (h₀ : (s, 0) ∈ U)
    (hΛ : IsFlatEnough ((fun q : (T × ℝ) × ℝ ↦ (q.1.1, q.2)) ⁻¹' U) lo hi b s Λ)
    (hc : |c| ≤ b s) : (s, c / (1 + Λ)) ∈ U := by
  rcases (abs_nonneg c).trans hc |>.eq_or_lt with e | e
  · simp [abs_nonpos_iff.1 (hc.trans e.ge), h₀]
  · have := hΛ.2 _ left_mem_uIcc (c / b s)
      ⟨by rw [le_div_iff₀ e]; linarith [neg_abs_le c], by rw [div_le_one e]; exact le_of_abs_le hc⟩
    simpa [div_mul_cancel₀ _ e.ne'] using this

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {S : SSet.{0}} {d : Fin (k + (n + 1)) → ℕ} (hn : 1 ≤ n)
  (fam : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n))) d L.unop.len)
  (hfam : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L),
    fam (S.map f x) = (fam x).spatial f.unop.toOrderHom)
  (hcharts : ∀ ⦃L⦄ (x : S.obj L), HasMemberCharts (fam x).toPBordSimplex p)
  (centre : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → C(ExtSimplex L.unop.len, ℝ))
  (hcentre : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L)
    (s : ExtSimplex L'.unop.len),
    centre (S.map f x) s = centre x (ExtSimplex.map f.unop.toOrderHom s))
  (hfold : ∀ ⦃L⦄ (x : S.obj L) s, centre x s ∈ foldSet (fam x).toPBordSimplex s)
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
  (hdata : ∀ ⦃L⦄ (x : S.obj L) s, (((s, centre x s), 0),
    foldCentreMark hn (hcharts x) (centre x).continuous (hfold x) s) ∈
      markValueSet p Q (fam x).toPBordSimplex)
  (b : NaturalFunction S)

/-- The second derivatives allowed on the way from the centre marks to the smooth ones. -/
def centreSegmentSet ⦃L : SimplexCategoryᵒᵖ⦄ (x : S.obj L) : Set (ExtSimplex L.unop.len × ℝ) :=
  segmentValueSet p Q (fam x).toPBordSimplex (centre x)
    (foldCentreMark hn (hcharts x) (centre x).continuous (hfold x))
    (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x)

/-- **The magnifications of moving the marks**: over them second derivatives up to the bound are
allowed on the way from the centre marks to the smooth ones. -/
def segmentMargins : SmoothMargins S ℝ :=
  flatEnoughMargins (fun L x ↦ (fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦ (q.1.1, q.2)) ⁻¹'
      centreSegmentSet hn fam hfam hcharts centre hcentre hfold hQ hdata x) b b b
    (fun _ x ↦ (isOpen_segmentValueSet hQ (centre x).continuous
      (foldCentreMark hn (hcharts x) (centre x).continuous (hfold x)).continuous
      (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x).continuous).preimage
        (continuous_fst.fst.prodMk continuous_snd))
    (fun _ _ f x s _ c ↦
      mem_segmentValueSet_centre_map hn fam hfam hcharts centre hcentre hfold hQ hdata f x s c)
    fun _ x s _ _ ↦ mem_segmentValueSet_centre hn fam hfam hcharts centre hcentre hfold hQ hdata x s

variable {L : SimplexCategoryᵒᵖ} {x : S.obj L} {s : ExtSimplex L.unop.len}

/-- They are closed upwards. -/
theorem isUpperSet_segmentMargins : IsUpperSet
    {Λ | (segmentMargins hn fam hfam hcharts centre hcentre hfold hQ hdata b).Allows x s Λ} :=
  isUpperSet_flatEnoughMargins _ _ _ _ _ _ _ x s

/-- **With them the second derivatives up to the bound are allowed on the way**, magnified. -/
theorem mem_segmentValueSet_of_segmentMargins {Λ c : ℝ}
    (hΛ : (segmentMargins hn fam hfam hcharts centre hcentre hfold hQ hdata b).Allows x s Λ)
    (hc : |c| ≤ b.value x s) :
    (s, c / (1 + Λ)) ∈ segmentValueSet p Q (fam x).toPBordSimplex (centre x)
      (foldCentreMark hn (hcharts x) (centre x).continuous (hfold x))
      (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x) :=
  mem_of_isFlatEnough_const
    (mem_segmentValueSet_centre hn fam hfam hcharts centre hcentre hfold hQ hdata x s) hΛ hc

end TangleGeneral.Higher

end
