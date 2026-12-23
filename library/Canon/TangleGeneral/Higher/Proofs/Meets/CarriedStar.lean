import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StarPart
import Canon.TangleGeneral.Higher.Proofs.Meets.Placed
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthStar

/-!
# The moved members over the long box are stars

At the points of the fold of a squeezed birth the coordinates off the axis of the flat planes
vanish and the height rises with the axis as the profile does.  Off the boundary of the long box
these points are in the box, so at each level inside an interval of the last time the standard
cubic gives exactly one of them, rising: the members are stars, whatever their marks.

## Main results

* `TangleGeneral.Higher.Member.verticalCoords_carrier`: the tangents of a member.
* `TangleGeneral.Higher.Member.IsSqueezedBirth.mem_memberwisePart_isStarMember`: **over a cell
  off the boundary of the long box squeezed births are stars.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open CobordismGeneral.Generation (cubeIndex)
open TangleGeneral.Generation (IsOnBoundary chirality)
open TangleGeneral.Labels (baseMap ofTang LabelledSimplex pathStart)
open TangleGeneral.Continuous
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

namespace Member

/-- **The tangents of a member at a point**: the horizontal vectors of its plane raised by the
slope. -/
theorem verticalCoords_carrier {k n l : ℕ} (M : Member k n l) {kk : Fin (k + (n + 1)) → ℕ}
    {I : ∀ i, IntSimplex (kk i) l} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) kk l}
    (hM : σ.M = M.sheet.carrier I) {τ : Fin (n + 1) → ℝ} {s : ExtSimplex l}
    (hbox : (M.sheet.path (τ, s.1), s) ∈ boxFamily I) {u : Fin (k + (n + 1)) → ℝ} :
    u ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) ↔
      ∃ w, u = horizontalIncl k n (M.dir s.1 w) + M.slope (τ, s.1) w • lastUnit k n := by
  let F := fderiv ℝ (fun x ↦ M.sheet.path (x, s.1)) τ
  have hd : DifferentiableAt ℝ (fun x ↦ M.sheet.path (x, s.1)) τ :=
    (M.sheet.smooth_path.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) τ
  have hF : ∀ w, F w = horizontalIncl k n (M.dir s.1 w) + M.slope (τ, s.1) w • lastUnit k n :=
    fun w ↦ by
      rw [← M.fderiv_sheet_path τ w s.1]
      exact DFunLike.congr_fun ((M.sheet.smooth_path.differentiable (by simp) _).hasFDerivAt.comp τ
        ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))).fderiv w
  have hx : ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) ∈ σ.M :=
    hM ▸ M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩
  have e : verticalCoords σ.M ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) =
      LinearMap.range F.toLinearMap := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨v, rfl⟩
      refine ⟨((0 : Fin 0 → ℝ), F v), ?_, rfl⟩
      show (((0 : Fin 0 → ℝ), F v, (0 : Fin (l + 1) → ℝ)) :
        HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
      have hline : HasDerivAt (fun t : ℝ ↦ τ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add τ
      refine mem_tangentSpace_of_hasDerivAt
        (γ := fun t : ℝ ↦ ((0 : Fin 0 → ℝ), M.sheet.path (τ + t • v, s.1), s.1))
        ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
          ((hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).prodMk
            (hasDerivAt_const (0 : ℝ) s.1))) (by simp [Total.toAmbient]) ?_
      have hopen := (M.isOpen_boxedCoords I s).mem_nhds hbox
      filter_upwards [hline.continuousAt.preimage_mem_nhds (by simpa using hopen)] with t ht
      exact ⟨((0 : Fin 0 → ℝ), M.sheet.path (τ + t • v, s.1), s),
        hM ▸ M.sheet.mem_carrier_iff.2 ⟨ht, _, rfl⟩, rfl⟩
    · rw [LinearMap.finrank_range_of_inj (M.injective_fderiv_sheet_path τ s),
        Module.finrank_fin_fun, finrank_verticalCoords σ hx]
  rw [e, LinearMap.mem_range]
  exact exists_congr fun w ↦ ⟨fun h ↦ h ▸ hF w, fun h ↦ h ▸ hF w⟩

namespace IsSqueezedBirth

variable {k m l : ℕ} {p : Fin (m + 2)} {M : Member k (m + 1) l}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {D : ExtSimplex l → (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
  (h : M.IsSqueezedBirth p μ D) (hμ : ContDiff ℝ ∞ μ)
include h hμ

/-- Over the axis the slope is that of the profile along it. -/
theorem slope_eq_of_axis {τ : Fin (m + 2) → ℝ} {s : ExtSimplex l}
    (hzero : ∀ r, r ≠ Fin.last (k + m) → D s τ r = 0) (w : Fin (m + 2) → ℝ) :
    M.slope (τ, s.1) w =
      deriv (fun X ↦ μ (X, s.1)) (D s τ (Fin.last (k + m))) * D s w (Fin.last (k + m)) := by
  rw [h.slope_eq hμ]
  refine add_eq_left.2 (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ ?_))
  by_cases hr : r = Fin.last (k + m)
  · simp [hr, flatWeight, if_pos (isRow_last (k := k) p)]
  · simp [hzero r hr]

/-- **The points of the fold**: those over the axis at the level. -/
theorem mem_memberFoldPoints_iff {kk : Fin (k + (m + 1 + 1)) → ℕ}
    {I : ∀ i, IntSimplex (kk i) l}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (m + 1 + 1))
      (Mark k (m + 1)))) kk l)
    (hM : σ.toPBordSimplex.M = M.sheet.carrier I) {s : ExtSimplex l} {v : ℝ}
    {y : Fin (k + (m + 1 + 1)) → ℝ} :
    y ∈ memberFoldPoints (simplexMembers σ s) v ↔
      ∃ τ, y = M.sheet.path (τ, s.1) ∧ (y, s) ∈ boxFamily I ∧
        (∀ r, r ≠ Fin.last (k + m) → D s τ r = 0) ∧
        μ (D s τ (Fin.last (k + m)), s.1) = v := by
  have hfib : euclid 0 (k + (m + 1 + 1)) (0, y) ∈ memberFibre (simplexMembers σ s) ↔
      ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M := by
    rw [memberFibre_simplexMembers]
    exact Iff.rfl
  have hax : axisDir k (m + 1) = (Fin.last (k + m)).castSucc := Fin.ext (by simp [axisDir])
  have hu : ∀ (τ w : Fin (m + 2) → ℝ),
      (horizontalIncl k (m + 1) (M.dir s.1 w) + M.slope (τ, s.1) w • lastUnit k (m + 1))
          (axisDir k (m + 1)) = D s w (Fin.last (k + m)) ∧
        (horizontalIncl k (m + 1) (M.dir s.1 w) + M.slope (τ, s.1) w • lastUnit k (m + 1))
          (Fin.last (k + (m + 1))) = M.slope (τ, s.1) w := fun τ w ↦ by
    rw [hax]
    have hne : ((Fin.last (k + m)).castSucc : Fin (k + (m + 1 + 1))) ≠ Fin.last (k + (m + 1)) :=
      fun e ↦ by simp [Fin.ext_iff] at e
    simp [horizontalIncl, lastUnit, h.axis, Pi.single_eq_of_ne hne]
  constructor
  · rintro ⟨hy, hv, hf⟩
    rw [hfib, hM, Sheet.mem_carrier_iff] at hy
    obtain ⟨hbox, τ, hτ⟩ := hy
    obtain rfl : y = M.sheet.path (τ, s.1) := hτ
    have hx : ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) ∈ σ.toPBordSimplex.M :=
      hM ▸ M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩
    rw [memberTangents_simplexMembers σ hx] at hf
    have ht : ∀ w, horizontalIncl k (m + 1) (M.dir s.1 w) +
        M.slope (τ, s.1) w • lastUnit k (m + 1) ∈ verticalCoords σ.toPBordSimplex.M
          ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) := fun w ↦
      (M.verticalCoords_carrier hM hbox).2 ⟨w, rfl⟩
    obtain ⟨e, he⟩ := h.hasRowAxes s _ (isRow_last p)
    have hzero := h.eq_zero_of_ne_last hμ (τ := τ) (s := s) fun w hw ↦ by
      have := hf _ (ht e) _ (ht w)
      simpa [(hu τ e).1, (hu τ e).2, (hu τ w).1, (hu τ w).2, he, hw] using this
    refine ⟨τ, rfl, hbox, hzero, ?_⟩
    rw [← h.height_of_axis hzero, ← hv]
    exact (M.sheet_path_last (τ, s.1)).symm
  · rintro ⟨τ, rfl, hbox, hzero, hv⟩
    have hx : ((0 : Fin 0 → ℝ), M.sheet.path (τ, s.1), s) ∈ σ.toPBordSimplex.M :=
      hM ▸ M.sheet.mem_carrier_iff.2 ⟨hbox, τ, rfl⟩
    refine ⟨hfib.2 hx, (M.sheet_path_last (τ, s.1)).trans ((h.height_of_axis hzero).trans hv), ?_⟩
    rw [memberTangents_simplexMembers σ hx]
    intro u hu' u' hu''
    obtain ⟨w, rfl⟩ := (M.verticalCoords_carrier hM hbox).1 hu'
    obtain ⟨w', rfl⟩ := (M.verticalCoords_carrier hM hbox).1 hu''
    rw [(hu τ w).1, (hu τ w).2, (hu τ w').1, (hu τ w').2,
      h.slope_eq_of_axis hμ hzero, h.slope_eq_of_axis hμ hzero]
    ring

end IsSqueezedBirth

/-- The box of the long box holds the coordinates within eight in the directions of the cube. -/
theorem mem_Ioo_longIntervals_of_abs_lt {j l : ℕ} {i : Fin (j + 2)} (hi : (i : ℕ) < j) {x : ℝ}
    (hx : |x| < 8) (s : ExtSimplex l) :
    x ∈ Ioo ((longIntervals j l i).a 0 s) ((longIntervals j l i).b (Fin.last _) s) := by
  obtain ⟨h₀, h₁⟩ := CobordismGeneral.Generation.zero_mem_prefixGrid_cubeBox
    (CobordismLow.Sites.pairGrid PUnit.{1}) CobordismLow.Local.longVertices j i hi PUnit.unit
  obtain ⟨x₀, x₁⟩ := abs_lt.1 hx
  have hout := fun y ↦ ((pairIntervals_walls (l := l) (cubeLongMap j) s).1 i hi y).1
  have e₀ := (longIntervals j l i).lt 0 s
  have e₁ := (longIntervals j l i).lt (Fin.last _) s
  change (longIntervals j l i).a 0 s < 0 at h₀
  change 0 < (longIntervals j l i).b (Fin.last _) s at h₁
  constructor
  · rcases hout 0 with e | e
    · linarith
    · linarith
  · rcases hout (Fin.last _) with e | e
    · linarith
    · linarith

namespace IsSqueezedBirth

variable {k m l : ℕ} {p : Fin (m + 2)}

section

variable {M : Member k (m + 1) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  {D : ExtSimplex l → (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
  (h : M.IsSqueezedBirth p (pairAxisProfile true T) D) (hD : ∀ s, Injective (D s))
  (hTs : ContDiff ℝ ∞ T) (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1)
include h hD hTs hT

omit hD hTs hT in
/-- **The point over the axis at a coordinate within four with height within three is in the long
box**, off its boundary. -/
theorem mem_boxFamily_of_axis {K : Fin (k + m + 2) → SimplexCategory}
    (g : K ⟶ cubeIndex (k + m + 2)) (hg : ∀ i, Surjective (g i).toOrderHom) (s : ExtSimplex l)
    {τ : Fin (m + 2) → ℝ} (hzero : ∀ r, r ≠ Fin.last (k + m) → D s τ r = 0)
    (hX : |D s τ (Fin.last (k + m))| < 4)
    (hv : pairAxisProfile true T (D s τ (Fin.last (k + m)), s.1) ∈ Ioo (-3 : ℝ) 3) :
    (M.sheet.path (τ, s.1), s) ∈
      boxFamily (fun i ↦ (longIntervals (k + m) l i).reindex (g i).toOrderHom) := by
  have hrows : ∀ r, IsRow p r → r ≠ Fin.last (k + m) → |M.dir s.1 τ r| < 8 :=
    h.small_rows s _ (fun r hr ↦ hzero r fun e' ↦ hr (e' ▸ isRow_last p)) hX.le
      fun r _ hr ↦ by rw [hzero r hr, abs_zero]; norm_num
  have hoff : ∀ r, ¬ IsRow p r → |M.dir s.1 τ r| < 8 :=
    h.small_off s _ hX.le (fun r hr ↦ by
      by_cases hl : r = Fin.last (k + m)
      · rw [hl, h.axis]; linarith
      · linarith [hrows r hr hl]) (by
      rw [Finset.sum_eq_zero fun r _ ↦ ?_]
      · exact add_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity)
      · split_ifs with hr
        · rfl
        · rw [hzero r fun e' ↦ hr (e' ▸ isRow_last p)]; ring)
  refine (mem_boxFamily_longIntervals_reindex_iff g hg).2 fun i ↦ ?_
  let Dg := CobordismLow.Sites.pairGrid PUnit.{1}
  induction i using Fin.lastCases with
  | last =>
    have h₀ := CobordismGeneral.Generation.prefixGrid_cubeBox_last Dg
      CobordismLow.Local.longVertices (k + m) (Fin.last (k + m + 1)) 1 rfl
    show _ < M.sheet.path (τ, s.1) (Fin.last (k + (m + 1))) ∧
      M.sheet.path (τ, s.1) (Fin.last (k + (m + 1))) < _
    rw [M.sheet_path_last, h.height_of_axis hzero]
    exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
        (show Dg.lo 1 (CobordismLow.Local.longVertices 1 0) PUnit.unit = -3 from rfl)).trans_lt
          hv.1,
      hv.2.trans_eq ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
        (show Dg.hi 1 (CobordismLow.Local.longVertices 1 1) PUnit.unit = 3 from rfl)).symm⟩
  | cast r =>
    show _ < M.sheet.path (τ, s.1) r.castSucc ∧ M.sheet.path (τ, s.1) r.castSucc < _
    rw [M.sheet_path_castSucc]
    rcases lt_or_eq_of_le (show (r : ℕ) ≤ k + m by omega) with hr | hr
    · have hne : r ≠ Fin.last (k + m) := fun e' ↦ by simp [e'] at hr
      refine mem_Ioo_longIntervals_of_abs_lt (i := r.castSucc) hr ?_ s
      by_cases hrow : IsRow p r
      · exact hrows r hrow hne
      · exact hoff r hrow
    · obtain rfl : r = Fin.last (k + m) := Fin.ext hr
      dsimp only
      rw [h.axis]
      have h₀ := CobordismGeneral.Generation.prefixGrid_cubeBox_last Dg
        CobordismLow.Local.longVertices (k + m) (Fin.last (k + m)).castSucc 0 rfl
      obtain ⟨hX₀, hX₁⟩ := abs_lt.1 hX
      exact ⟨((DFunLike.congr_fun (h₀ 0).1 PUnit.unit).trans
          (show Dg.lo 0 (CobordismLow.Local.longVertices 0 0) PUnit.unit = -4 from rfl)).trans_lt
            hX₀,
        hX₁.trans_eq ((DFunLike.congr_fun (h₀ 1).2 PUnit.unit).trans
          (show Dg.hi 0 (CobordismLow.Local.longVertices 0 1) PUnit.unit = 4 from rfl)).symm⟩

/-- **Squeezed births over a cell off the boundary of the long box are stars**: at each centre of
an interval of the last time one point of the fold, rising. -/
theorem isStarMember_of_surjective {K : Fin (k + m + 2) → SimplexCategory}
    (g : K ⟶ cubeIndex (k + m + 2)) (hg : ∀ i, Surjective (g i).toOrderHom)
    (σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (m + 1 + 1))
      (Mark k (m + 1)))) (fun i ↦ (K i).len) l)
    (hM : σ.toPBordSimplex.M = M.sheet.carrier
      (fun i ↦ (longIntervals (k + m) l i).reindex (g i).toOrderHom))
    (hI : σ.toPBordSimplex.I = fun i ↦ (longIntervals (k + m) l i).reindex (g i).toOrderHom)
    (s : ExtSimplex l) : IsStarMember (simplexMembers σ s) := by
  intro j
  have hμ := contDiff_pairAxisProfile true hTs
  set v := ((simplexMembers σ s).base.lo (Fin.last (k + (m + 1))) j +
    (simplexMembers σ s).base.hi (Fin.last (k + (m + 1))) j) / 2
  have hprof : ∀ x, pairAxisProfile true T (x, s.1) = pairProfile (T s.1) x := fun x ↦ by
    simp [pairAxisProfile, chirality]
  let J := (longIntervals (k + m) l (Fin.last _)).reindex (g (Fin.last _)).toOrderHom
  have hvJ : v ∈ Ioo (J.a j s) (J.b j s) := by
    have e : v = (J.a j s + J.b j s) / 2 := by
      show ((σ.toPBordSimplex.I _).a j s + (σ.toPBordSimplex.I _).b j s) / 2 = _
      rw [hI]
      rfl
    have := J.lt j s
    constructor <;> linarith
  have hw := (pairIntervals_walls (l := l) (g ≫ cubeLongMap (k + m)) s).2 0 j
  have ho := (longIntervals_outside (l := l) g 0 j s).2
  obtain ⟨X, hX, hXv, hpos, huniq⟩ := exists_pairProfile_eq (hT s.1)
    ⟨hw.2.1.trans_lt hvJ.1, hvJ.2.trans_le hw.2.2⟩
    (ho.imp hvJ.2.trans_le fun e ↦ e.trans_lt hvJ.1)
  -- the point over the axis
  obtain ⟨e, he⟩ := h.hasRowAxes s _ (isRow_last p)
  have hDX : D s (X • e) = Pi.single (Fin.last (k + m)) X := by
    rw [map_smul, he, ← Pi.single_smul']
    simp
  have hzero : ∀ r, r ≠ Fin.last (k + m) → D s (X • e) r = 0 := fun r hr ↦ by
    rw [hDX, Pi.single_eq_of_ne hr]
  have hlast : D s (X • e) (Fin.last (k + m)) = X := by rw [hDX, Pi.single_eq_same]
  have hbox := h.mem_boxFamily_of_axis g hg s hzero
    (by rw [hlast]; exact abs_lt.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩)
    (by rw [hlast, hprof, hXv]; exact ⟨hw.2.1.trans_lt hvJ.1, hvJ.2.trans_le hw.2.2⟩)
  have hpt : ∀ y ∈ memberFoldPoints (simplexMembers σ s) v, y = M.sheet.path (X • e, s.1) :=
    fun y hy ↦ by
      obtain ⟨τ, rfl, -, hz, hv⟩ := (h.mem_memberFoldPoints_iff hμ σ hM).1 hy
      rw [show τ = X • e from hD s (funext fun r ↦ ?_)]
      by_cases hr : r = Fin.last (k + m)
      · rw [hr, hlast]
        exact huniq _ ((hprof _).symm.trans hv)
      · rw [hz r hr, hzero r hr]
  refine ⟨⟨_, (h.mem_memberFoldPoints_iff hμ σ hM).2
    ⟨_, rfl, hbox, hzero, by rw [hlast, hprof, hXv]⟩, hpt⟩,
    fun y hy u hu hne ↦ ?_⟩
  obtain rfl := hpt y hy
  rw [memberTangents_simplexMembers σ (hM ▸ M.sheet.mem_carrier_iff.2 ⟨hbox, _, rfl⟩)] at hu
  obtain ⟨w, rfl⟩ := (M.verticalCoords_carrier hM hbox).1 hu
  have hax : axisDir k (m + 1) = (Fin.last (k + m)).castSucc := Fin.ext (by simp [axisDir])
  rw [hax] at hne ⊢
  simp only [horizontalIncl, lastUnit, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hne ⊢
  have hlast' : ((Fin.last (k + m)).castSucc : Fin (k + (m + 1 + 1))) ≠ Fin.last (k + (m + 1)) :=
    fun e' ↦ by simp [Fin.ext_iff] at e'
  simp [Pi.single_eq_of_ne hlast', h.axis] at hne ⊢
  rw [h.slope_eq_of_axis hμ hzero, hlast, show (fun x ↦ pairAxisProfile true T (x, s.1)) =
    pairProfile (T s.1) from funext hprof]
  nlinarith [mul_self_pos.2 hne]

end

/-- **Over a cell off the boundary of the long box squeezed births are stars**, with any marks. -/
theorem mem_memberwisePart_isStarMember {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {M : Member k (m + 1) L.unop.len}
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {D : ExtSimplex L.unop.len → (Fin (m + 2) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
    (h : M.IsSqueezedBirth p (pairAxisProfile true T) D) (hD : ∀ s, Injective (D s))
    (hTs : ContDiff ℝ ∞ T) (hT : ∀ σ, T σ ∈ Icc (0 : ℝ) 1)
    (g : K.unop ⟶ cubeIndex (k + m + 2))
    (hg : ¬ IsOnBoundary (cubeIndex (k + m + 2)) g)
    {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    (hI : I = fun i ↦ (longIntervals (k + m) L.unop.len i).reindex (g i).toOrderHom)
    (hplaced : M.sheet.IsPlaced I) (v : C(ExtSimplex L.unop.len, Mark k (m + 1))) :
    movingValue v (((ofTang 0 k (m + 2)).app K).app L (M.sheet.tangle hplaced)) ∈
      (memberwisePart (π := baseMap 0 k (m + 2)) (V := Mark k (m + 1)) IsStarMember K).obj L := by
  subst hI
  exact fun s ↦ h.isStarMember_of_surjective hD hTs hT g
    (fun i ↦ by_contra fun e ↦ hg ((HigherCat.mem_representableBoundaryPresheaf_iff _).2 ⟨i, e⟩))
    _ rfl rfl s

end IsSqueezedBirth

end Member

end TangleGeneral.Higher

end
