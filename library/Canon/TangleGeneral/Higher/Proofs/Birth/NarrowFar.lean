import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShrunk
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.LegCentres
import Canon.TangleGeneral.Higher.Proofs.Birth.RowFar
import Canon.TangleGeneral.Higher.Proofs.Birth.RowNarrow
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage

/-!
# The centres of a new leg allow narrowing after the shrink

Let a family be cut from a family flattened onto shifted profiles into boxes inside the core in
the directions before the last time.  When the magnification is large against the end intervals of
the last time, the points taken back are in the core, so the cuts in a row are submersive further
from the axis than the size of the rows.  After the shrink of a new leg the axis over such boxes
stays within the width of the inflection, so the rows can be narrowed about the centres of the leg.

## Main results

* `TangleGeneral.Higher.isSubmersiveOnAt_cutProj_flattenSqueezed`: the cuts far from the axis.
* `TangleGeneral.Higher.isNarrowing_legCentre`: **the centres allow narrowing.**
-/

open CategoryTheory Opposite Set Filter Function HigherBord HigherTangle
open TangleGeneral.Generation (vertexRamp)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- A point taken back is above the lower twelfth when the magnification is large. -/
private theorem le_takenBack {a b L Λ g e y : ℝ} (hΛ : 0 ≤ Λ) (hL : 12 * (b - a) ≤ (1 + Λ) * L)
    (hg : a + 1 / 6 * L ≤ g) (hv : g + Λ * e ≤ b) (hy : a ≤ y) :
    a + 1 / 12 * L ≤ (y + Λ * (g - e)) / (1 + Λ) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 1 + Λ)]

/-- A point taken back is below the upper twelfth when the magnification is large. -/
private theorem takenBack_le {a b L Λ g e y : ℝ} (hΛ : 0 ≤ Λ) (hL : 12 * (b - a) ≤ (1 + Λ) * L)
    (hg : g ≤ b - 1 / 6 * L) (hv : a ≤ g + Λ * e) (hy : y ≤ b) :
    (y + Λ * (g - e)) / (1 + Λ) ≤ b - 1 / 12 * L := by
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ 1 + Λ)]

section Family

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
  {C : FoldStar σ.toPBordSimplex}

variable {hn : 0 < n} {hc : HasMemberCharts σ.toPBordSimplex p}
  {Λ : (Fin (l + 1) → ℝ) → ℝ} {hΛ : ContDiff ℝ ∞ Λ} {h0 : ∀ w, 0 ≤ Λ w}
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} {hR : IsShiftRoom C e Λ} {α : TwistAction k (n + 1) V}
  {K' : Fin (k + (n + 1)) → ℕ} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}

/-- **A family cut from a flattened one is cut submersively in a row far from the axis** where
its boxes are in the core in the directions before the last time and the magnification is
large against the end intervals of the last time. -/
theorem isSubmersiveOnAt_cutProj_flattenSqueezed
    (hτ : ∀ x, x ∈ τ.M ↔
      x.2 ∈ boxFamily τ.I ∧ x ∈ (flattenSqueezed σ C hn hc hΛ h0 hR α).M)
    (hbox : boxFamily τ.I ⊆ boxFamily (squeezedEnd σ C))
    (hin : ∀ q ∈ boxFamily τ.I, ∀ i, i ≠ axisDir k n → i ≠ Fin.last (k + n) →
      q.1 i ∈ Icc ((σ.I i).a 0 q.2 + 1 / 12 * ((σ.I i).b 0 q.2 - (σ.I i).a 0 q.2))
        ((σ.I i).b (Fin.last _) q.2 -
          1 / 12 * ((σ.I i).b (Fin.last _) q.2 - (σ.I i).a (Fin.last _) q.2)))
    {s : ExtSimplex l}
    (hwin : ∀ Y ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      C.shiftedProfile e (Λ s.1) s Y ∈ Ioo ((squeezedEnd σ C (Fin.last (k + n))).a 0 s)
        ((squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s))
    (hlarge : 12 * ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
        (σ.I (Fin.last (k + n))).a 0 s) ≤
      (1 + Λ s.1) * min ((σ.I (Fin.last (k + n))).b 0 s - (σ.I (Fin.last (k + n))).a 0 s)
        ((σ.I (Fin.last (k + n))).b (Fin.last _) s - (σ.I (Fin.last (k + n))).a (Fin.last _) s))
    {d : ℝ} (hd : 0 < d)
    (hchart : HasCoreChart p σ.toPBordSimplex (legCore σ.I) s
      (IsRowSteep p ((squeezedEnd σ C (axisDir k n)).a 0 s)
        ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s)
        ((σ.I (Fin.last (k + n))).b (Fin.last _) s - (σ.I (Fin.last (k + n))).a 0 s) d (Λ s.1)))
    {y : Fin (k + (n + 1)) → ℝ} (hy : ((0 : Fin 0 → ℝ), y, s) ∈ τ.M)
    {r : Fin (k + (n + 1))} (hr : IsNarrowRow k n p r)
    (hfar : d ≤ |y r - foldPoint σ.toPBordSimplex (y (axisDir k n), s) r|) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' τ.M) (cutProj 0 (k + (n + 1)) l r)
      (Submodule.prod ⊤ (simplexDirection l)) (Total.toAmbient ((0 : Fin 0 → ℝ), y, s)) := by
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last hn
  set X₀ := y (axisDir k n)
  have hyb : (y, s) ∈ boxFamily τ.I := τ.subset_box _ hy
  have hspan : ∀ Y ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      Y ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
        ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s) := fun Y hY ↦ by
    have h := hbox (show (update y (axisDir k n) Y, s) ∈ boxFamily τ.I from fun i ↦ by
      rcases eq_or_ne i (axisDir k n) with rfl | hi
      · simpa using hY
      · simpa [hi] using hyb i) (axisDir k n)
    simpa using h
  have hX₀ : X₀ ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) :=
    hyb (axisDir k n)
  obtain ⟨hg₀, hg₁⟩ := C.profile_mem_levels hn (Ioo_subset_Icc_self (hspan _ hX₀))
  -- the axis over the span is in the core
  have haxis : ∀ Y ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      foldPoint σ.toPBordSimplex (Y, s) ∈ foldPoints σ.toPBordSimplex (Y, s) ∧
        (foldPoint σ.toPBordSimplex (Y, s), s) ∈ legCore σ.I ∧
        foldPoint σ.toPBordSimplex (Y, s) (Fin.last (k + n)) = C.toProfile.profile (Y, s) :=
    fun Y hY ↦ by
    have hY' := hspan Y hY
    have ha := foldPoint_mem (z := (Y, s)) (σ := σ.toPBordSimplex) (C.mem_foldSet_iff_profile.2
      (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hY')).1)
    refine ⟨ha, foldPoint_mem_legCore hn hc C (Ioo_subset_Icc_self hY') ha, ?_⟩
    exact (C.isFold _ ha.1 ha.2.1).2.trans
      (congrArg (fun X ↦ C.toProfile.profile (X, s)) ha.2.2)
  have hmove : ∀ z : Fin (k + (n + 1)) → ℝ, ((0 : Fin 0 → ℝ), z, s) ∈ τ.M ↔
      (z, s) ∈ boxFamily τ.I ∧ ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n))
        (C.shiftedLevel e) Λ (z, s.1), s) ∈ σ.M := fun z ↦ by
    rw [hτ]
    refine and_congr_right fun hz ↦ ?_
    show (squeezedMove σ C hn hΛ h0 hR).pullback _ ∈ σ.M ∧ _ ↔ _
    rw [pullback_flattenAmbient]
    exact and_iff_left (hbox hz)
  obtain ⟨hv₀, hv₁⟩ := mem_Ioo.1 (hwin _ hX₀)
  obtain ⟨hy₀, hy₁⟩ : (squeezedEnd σ C (Fin.last (k + n))).a 0 s < y (Fin.last (k + n)) ∧
      y (Fin.last (k + n)) < (squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s :=
    hbox hyb (Fin.last (k + n))
  have hlo : (squeezedEnd σ C (Fin.last (k + n))).a 0 s = (σ.I (Fin.last (k + n))).a 0 s +
      1 / 3 * ((σ.I (Fin.last (k + n))).b 0 s - (σ.I (Fin.last (k + n))).a 0 s) :=
    (foldIntervals_one C.toProfile C.isSmooth hn 1 0 s).1
  have hhi : (squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s =
      (σ.I (Fin.last (k + n))).b (Fin.last _) s - 1 / 3 *
        ((σ.I (Fin.last (k + n))).b (Fin.last _) s -
          (σ.I (Fin.last (k + n))).a (Fin.last _) s) :=
    (foldIntervals_one C.toProfile C.isSmooth hn 1 (Fin.last _) s).2
  have := (σ.I (Fin.last (k + n))).lt 0 s
  have := (σ.I (Fin.last (k + n))).lt (Fin.last _) s
  -- the point taken back is in the core
  have hcore : (unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ (y, s.1), s) ∈
      legCore σ.I := by
    intro i
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    swap
    · rcases eq_or_ne i (axisDir k n) with rfl | hi'
      · have h := (haxis _ hX₀).2.1 (axisDir k n)
        dsimp only at h
        rw [show foldPoint σ.toPBordSimplex (X₀, s) (axisDir k n) = X₀ from
          (haxis _ hX₀).1.2.2] at h
        simpa [unflattenMove, hi, X₀] using h
      · simpa [unflattenMove, hi] using hin _ hyb i hi' hi
    have hpos : 0 < 1 + Λ s.1 := by linarith [h0 s.1]
    have hL₀ := hlarge.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le)
    have hL₁ := hlarge.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le)
    simp only [FoldStar.shiftedProfile] at hv₀ hv₁
    simp only [unflattenMove, update_self, mem_Icc, FoldStar.shiftedLevel, profileFunction,
      simplexPoint_val]
    rw [hlo] at hy₀ hv₀
    rw [hhi] at hy₁ hv₁
    exact ⟨le_takenBack (h0 s.1) hL₀ hg₀ (by linarith) (by linarith),
      takenBack_le (h0 s.1) hL₁ hg₁ (by linarith) (by linarith)⟩
  have hg : ContDiff ℝ ∞ fun Y ↦ C.shiftedLevel e (Y, s.1) :=
    hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const)
  have hX : X₀ ∈ uIcc ((squeezedEnd σ C (axisDir k n)).a 0 s)
      ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s) :=
    Icc_subset_uIcc (Ioo_subset_Icc_self (hspan _ hX₀))
  refine HasCoreChart.isSubmersiveOnAt_cutProj_flattened (σ := σ.toPBordSimplex) (τ := τ)
    (Z := legCore σ.I) (g := C.shiftedLevel e) (Λ := Λ) (b := C.shiftedProfile e (Λ s.1) s)
    hn (h0 s.1) hg (hR.contDiff_shiftedProfile _ s) (hR.third s _ ⟨h0 _, le_rfl⟩) hmove
    (fun Y hY ↦ ?_) hchart hd hy hcore hX ?_ hr
    ⟨_, (haxis _ hX₀).1, (haxis _ hX₀).2.1, hfar⟩
  · obtain ⟨h₁, h₂, h₃⟩ := haxis Y hY
    refine ⟨_, h₁, h₂, ?_⟩
    simp only [h₃, FoldStar.shiftedLevel, FoldStar.shiftedProfile, profileFunction,
      simplexPoint_val]
    ring
  · linarith

end Family

section Leg

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)

variable (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})

/-- **Over the fold at the end the moved profile is in the window.** -/
theorem shiftedProfile_mem_of_mem_foldSet {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {s : ExtSimplex L.unop.len} {Y : ℝ}
    (hY : Y ∈ foldSet (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n)
      (fun _ ↦ 1) z).toPBordSimplex s) :
    (hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z)
        (vertexRamp (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) s.1 *
          legMagnification r hfold hn hcharts hdown flat hflat z s.1) s Y ∈
      Ioo ((reachedEnd r hfold z (Fin.last (k + n))).a 0 s)
        ((reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s) := by
  obtain ⟨a, ha⟩ := hY
  obtain ⟨a₀, -, rfl, hb⟩ := (mem_foldPoints_flattenSqueezed_iff _ _ hn _ _ _ _).1 ha
  have h := mem_Ioo.2 (hb (Fin.last (k + n)))
  simpa only [Function.update_self] using h

/-- **At the end the magnification is large against the end intervals** and steep on the rows. -/
theorem legMagnification_large {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    let I := (reachedFamily r z).I (Fin.last (k + n))
    let Λ := vertexRamp (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) s.1 *
      legMagnification r hfold hn hcharts hdown flat hflat z s.1
    12 * (I.b (Fin.last _) s - I.a 0 s) ≤
        (1 + Λ) * min (I.b 0 s - I.a 0 s) (I.b (Fin.last _) s - I.a (Fin.last _) s) ∧
      HasCoreChart p (reachedFamily r z).toPBordSimplex (legCore (reachedFamily r z).I) s
        (IsRowSteep p ((spanStart r hfold hn).value z s) ((spanEnd r hfold hn).value z s)
          (I.b (Fin.last _) s - I.a 0 s) ((legRowSize r hfold hn hcharts).value z s) Λ) := by
  intro I Λ
  have hM : Λ = legMagnification r hfold hn hcharts hdown flat hflat z s.1 :=
    by simp only [Λ, Generation.vertexRamp_one, one_mul]
  obtain ⟨h₀, h₁⟩ := legMagnification_twelfth r hfold hn hcharts hdown flat hflat z s
  have hpos : 0 ≤ 1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1 := by
    linarith [(legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 s.1]
  rw [hM, mul_min_of_nonneg _ _ hpos]
  exact ⟨le_min h₀ h₁, hasCoreChart_isRowSteep r hfold hn hcharts hdown flat hflat z s⟩

/-- **The centres of the leg allow narrowing** the rows of a family cut from the end of the shrink
into boxes in the core in the directions before the last time, inside the given ones and over the
fold. -/
theorem isNarrowing_legCentre {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
    (hτ : ∀ x, x ∈ τ.M ↔ x.2 ∈ boxFamily τ.I ∧
      x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n) (fun _ ↦ 1) z).M)
    (hbox : boxFamily τ.I ⊆ boxFamily (reachedEnd r hfold z))
    (hrows : ∀ i, IsNarrowRow k n p i → ∀ j s, ((reachedFamily r z).I i).a j s ≤ (τ.I i).a j s ∧
      (τ.I i).b j s ≤ ((reachedFamily r z).I i).b j s)
    (hin : ∀ q ∈ boxFamily τ.I, ∀ i, i ≠ axisDir k n → i ≠ Fin.last (k + n) →
      q.1 i ∈ Icc (((reachedFamily r z).I i).a 0 q.2 + 1 / 12 *
          (((reachedFamily r z).I i).b 0 q.2 - ((reachedFamily r z).I i).a 0 q.2))
        (((reachedFamily r z).I i).b (Fin.last _) q.2 - 1 / 12 *
          (((reachedFamily r z).I i).b (Fin.last _) q.2 -
            ((reachedFamily r z).I i).a (Fin.last _) q.2)))
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      foldSet (shrinkImage r hfold hn hcharts hdown flat hflat (markTwistAction k n)
        (fun _ ↦ 1) z).toPBordSimplex s) :
    IsNarrowing p τ (legCentre r hfold hn hcharts hdown z)
      ((rowGapValue r hfold hn hcharts).value z) ((legRate r hfold hn hcharts).value z) where
  rate_mem s := Ioo_subset_Ioc_self (legRate_spec r hfold hn hcharts z s).1
  gap_nonneg s := (rowGapValue_pos r hfold hn hcharts z s).le
  outer s i hi := by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := legCentre_gap r hfold hn hcharts hdown z s hi.ne.2
    exact ⟨(add_le_add_left (hrows i hi 0 s).2 _).trans h₁,
      h₂.trans (hrows i hi (Fin.last _) s).1⟩
  side s i hi j := (legCentre_gap r hfold hn hcharts hdown z s hi.ne.2).2 j |>.imp
    (fun h ↦ h.trans (hrows i hi j s).1) fun h ↦ (add_le_add_left (hrows i hi j s).2 _).trans h
  far := by
    rintro ⟨e, y, s⟩ hx i hi hfar
    obtain rfl : e = 0 := Subsingleton.elim _ _
    dsimp only at hfar ⊢
    have hwin := fun Y hY ↦
      shiftedProfile_mem_of_mem_foldSet r hfold hn hcharts hdown flat hflat z (hspan s (a := Y) hY)
    have hX := (τ.subset_box _ hx) (axisDir k n)
    have hW : |y (axisDir k n) - (legInflection r hfold hn hcharts hdown).value z s| <
        (legWidth r hfold hn hcharts hdown).value z s :=
      abs_sub_inflection_lt_shrinkStage hn r hfold hcharts hdown flat hflat z (hspan s hX)
    obtain ⟨-, hnear⟩ := abs_axis_sub_inflection_le r hfold hn hcharts hdown z s hW.le hi.ne.2
    obtain ⟨hlarge, hchart⟩ :=
      legMagnification_large r hfold hn hcharts hdown flat hflat z s
    refine isSubmersiveOnAt_cutProj_flattenSqueezed (σ := reachedFamily r z)
      (C := (hfold z).some)
      (Λ := fun y ↦ vertexRamp (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) y *
        legMagnification r hfold hn hcharts hdown flat hflat z y)
      (e := legShift r hfold hn hcharts hdown flat hflat z) hτ hbox hin hwin hlarge
      (legRate_spec r hfold hn hcharts z s).2.1 hchart hx hi ?_
    exact le_of_add_le_add_left
      ((hnear.trans (hfar.trans (abs_sub_le _ _ _))).trans_eq (add_comm _ _))

end Leg

end TangleGeneral.Higher
