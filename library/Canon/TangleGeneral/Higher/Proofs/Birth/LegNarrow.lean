import Canon.TangleGeneral.Higher.Proofs.Birth.HalveStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NarrowAgain
import Canon.TangleGeneral.Higher.Proofs.Birth.NarrowFar

/-!
# The narrowing of the rows of a new leg

After the shrink of a new leg a squeeze again keeps the axis over the fold, within the width of the
inflection, and halving leads into the core of the steep charts.  So at the end of the halved
squeeze again the centres and the rate of the leg are a choice to narrow the rows by.

## Main definitions

* `TangleGeneral.Higher.legNarrowChoice`: **the choice at the end of the halved squeeze again.**

## Main results

* `TangleGeneral.Higher.isNarrowing_legCentre_halved`: the centres allow narrowing there.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The centres of the leg allow narrowing** the shrunk families cut down to inner intervals,
squeezed and halved. -/
theorem isNarrowing_legCentre_halved {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hσ : σ = innerCut (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n)
      (fun _ ↦ 1) z) fun _ ↦ 1)
    (C : FoldStar σ.toPBordSimplex) :
    IsNarrowing p
      (halvedTangle (squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1)
        fun _ ↦ 1).toPBordSimplex
      (legCentre r hfold hn hcharts hdown z) ((rowGapValue r hfold hn hcharts).value z)
      ((legRate r hfold hn hcharts).value z) := by
  subst hσ
  let F := shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n) (fun _ ↦ 1) z
  let S := squeezeFold (innerCut F fun _ ↦ 1) C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1
  let τ := halvedTangle S fun _ ↦ 1
  have h₁ : boxFamily τ.I ⊆ boxFamily S.I := fun q hq i ↦
    ⟨(halvedTangle_I S (fun _ ↦ 1) i 0 q.2).1.trans_lt (hq i).1,
      (hq i).2.trans_le (halvedTangle_I S (fun _ ↦ 1) i (Fin.last _) q.2).2.1⟩
  have h₂ : boxFamily S.I ⊆ boxFamily (innerCut F fun _ ↦ 1).I :=
    boxFamily_foldIntervals_subset C.toProfile C.isSmooth _ hn
  have h₃ : boxFamily (innerCut F fun _ ↦ 1).I ⊆ boxFamily F.I := boxFamily_innerRamp_subset _ _
  have hI : ∀ i, i ≠ axisDir k n → i ≠ Fin.last (k + n) → S.I i = (reachedFamily r z).I i :=
    fun i h h' ↦ (foldIntervals_of_ne C.toProfile C.isSmooth _ h h').trans
      ((innerRamp_of_ne _ _ h').trans (foldIntervals_of_ne _ _ _ h h'))
  refine isNarrowing_legCentre r hfold hn hcharts hdown flat hflat z
    (τ := τ.toPBordSimplex) (fun x ↦ ⟨fun hx ↦ ⟨hx.2, hx.1.1.1⟩, fun hx ↦
      ⟨⟨⟨hx.2, h₂ (h₁ hx.1)⟩, h₁ hx.1⟩, hx.1⟩⟩)
    (fun q hq ↦ h₃ (h₂ (h₁ hq))) (fun i hi j s ↦ ?_) (fun q hq i hi hi' ↦ ?_) fun s Y hY ↦ ?_
  · obtain ⟨ha, hb, -⟩ := halvedTangle_I S (fun _ ↦ 1) i j s
    rw [hI i hi.ne.1 hi.ne.2] at ha hb
    exact ⟨ha, hb⟩
  · have h := boxFamily_halved_subset_legCore S hq i
    rwa [hI i hi hi'] at h
  · have hY' : Y ∈ Icc ((S.I (axisDir k n)).a 0 s) ((S.I (axisDir k n)).b (Fin.last _) s) :=
      ⟨(halvedTangle_I S (fun _ ↦ 1) (axisDir k n) 0 s).1.trans hY.1.le,
        hY.2.le.trans (halvedTangle_I S (fun _ ↦ 1) (axisDir k n) (Fin.last _) s).2.1⟩
    obtain ⟨y, ⟨hy, hb⟩, hf, hX⟩ := C.mem_foldSet_iff_profile.2
      (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn hY').1
    refine ⟨y, hy, ?_, hX⟩
    simp only [IsFoldTangent] at hf ⊢
    have e := verticalSpace_inter_box F.M (innerCut F fun _ ↦ 1).I hb
    exact e ▸ hf

variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} (S : SimplexData (Z : SSet))
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hZ : IsBirthSubpart π p Q B Z)
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n) w z ∈ Z.obj L)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers
      ((S.toSimplex ((shrinkStage r hfold hn hcharts hdown flat hflat (markTwistAction k n) S
        hmem).deform (fun _ ↦ 1) D)).1 : LabelledSimplex (r := 0)
          (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))

/-- **The choice of the leg at the end of the halved squeeze again** after the shrink: the centres,
the rate and the gap of the leg. -/
def legNarrowChoice :
    NarrowChoice (stageEnd S ((halveStage S hB hn hZ).after
      (squeezeAgainStage hB hZ S hn (shrinkStage r hfold hn hcharts hdown flat hflat
        (markTwistAction k n) S hmem) hform))) p where
  centre z := legCentre r hfold hn hcharts hdown z
  rate z := (legRate r hfold hn hcharts).value z
  gap z := (rowGapValue r hfold hn hcharts).value z
  isSmooth_centre z := isSmooth_legCentre r hfold hn hcharts hdown z
  isSmooth_rate z := isSmooth_legRate r hfold hn hcharts z
  natural f z s := ⟨legCentre_map r hfold hn hcharts hdown f z s,
    (legRate r hfold hn hcharts).value_map f z s⟩
  isNarrowing {L} z := by
    obtain ⟨D, rfl⟩ : ∃ D, S.toSimplex D = z := ⟨S.choose z, S.toSimplex_choose z⟩
    rw [reachedFamily, stageEnd_app]
    set sh := shrinkStage r hfold hn hcharts hdown flat hflat (markTwistAction k n) S hmem
    obtain ⟨C⟩ := nonempty_foldStar_squeezeAgainMap hZ S hn sh hform (S.toSimplex D)
    have h := isNarrowing_legCentre_halved r hfold hn hcharts hdown flat hflat
      (S.toSimplex D) (σ := (squeezeAgainMap S sh).app L (S.toSimplex D))
      ((trimmedInnerMap_app S sh D).trans (congrArg
        (fun σ : ((markedTangles π (Mark k n)).obj d).obj L ↦ innerCut
          (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len) fun _ ↦ 1)
        (toSimplex_shrinkStage r hfold hn hcharts hdown flat hflat (markTwistAction k n) S hmem
          _ D))) C
    rw [← toSimplex_squeezeAgainStage hB hZ S hn sh hform (fun _ ↦ 1) D C,
      ← toSimplex_halveStage S hB hn hZ] at h
    exact h

end TangleGeneral.Higher
