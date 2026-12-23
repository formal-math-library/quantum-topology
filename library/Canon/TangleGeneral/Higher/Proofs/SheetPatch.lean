import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.TangleGeneral.Generation.Proofs.CurveCoordinates
import Canon.TangleGeneral.Higher.Proofs.SheetChart

/-!
# Families of tangles covered by patches of sheets

Near a point of a set of positions and parameters a patch presents the set as a smooth family of
immersed sheets with coordinates which are continuous on it.  Then the set and its members have
local equations there, with the values of the differential as tangent vectors.  So a set in the
boxes which is proper over their compact parts, has patches and is submersive over the intervals
is a family of bordisms.

## Main definitions

* `TangleGeneral.Higher.IsSheetPatch S W dom φ coord`: a patch of sheets.
* `TangleGeneral.Higher.patchBordism`: the family of bordisms of a set with patches.

## Main results

* `TangleGeneral.Higher.IsSheetPatch.exists_isLocalEquation`: the equations of the family.
* `TangleGeneral.Higher.IsSheetPatch.fibre_isLocalEquation`: those of a member, with tangents.
* `TangleGeneral.Higher.IsSheetPatch.restrict`: patches of a set cut down to an open set.
-/

open Set Function Filter HigherBord HigherTangle Module
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val continuous_simplexPoint)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The parameters of a chart of a family of sheets. -/
def patchPoint (a : Fin (n + l) → ℝ) : (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
  (0, Pi.single 0 1) + Sheet.sheetChartL n l a

/-- **A patch of sheets** of a set over an open set `W`: a smooth family of immersed sheets with
the points of the set there, and coordinates continuous on these. -/
structure IsSheetPatch (S : Set (Total 0 (k + n) l)) (W : Set (Ambient 0 (k + n) l))
    (dom : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ)))
    (φ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (coord : (Fin (k + n) → ℝ) × ExtSimplex l → Fin n → ℝ) : Prop where
  /-- The set of the patch is open. -/
  isOpen : IsOpen W
  /-- The parameters form an open set. -/
  isOpen_dom : IsOpen dom
  /-- The sheets are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ dom
  /-- They are immersed. -/
  injective_velocity : ∀ τ (s : ExtSimplex l), (τ, s.1) ∈ dom →
    ((0 : Fin 0 → ℝ), φ (τ, s.1), s.1) ∈ W → Injective fun v ↦ fderiv ℝ φ (τ, s.1) (v, 0)
  /-- Their values are the points of the set. -/
  mem_iff : ∀ x : Total 0 (k + n) l, x.toAmbient ∈ W →
    (x ∈ S ↔ ∃ τ, (τ, x.2.2.1) ∈ dom ∧ x.2.1 = φ (τ, x.2.2.1))
  /-- The coordinates are left inverse to the sheets. -/
  coord_path : ∀ τ (s : ExtSimplex l), (τ, s.1) ∈ dom →
    ((0 : Fin 0 → ℝ), φ (τ, s.1), s.1) ∈ W → coord (φ (τ, s.1), s) = τ
  /-- They are continuous on the points. -/
  continuousOn_coord : ContinuousOn coord {q | ((0 : Fin 0 → ℝ), q.1, q.2.1) ∈ W ∧
    ∃ τ, (τ, q.2.1) ∈ dom ∧ q.1 = φ (τ, q.2.1)}

namespace IsSheetPatch

variable {S : Set (Total 0 (k + n) l)} {W : Set (Ambient 0 (k + n) l)}
  {dom : Set ((Fin n → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {coord : (Fin (k + n) → ℝ) × ExtSimplex l → Fin n → ℝ} (h : IsSheetPatch S W dom φ coord)
include h

/-- A point of the set in the patch has its coordinates. -/
theorem coord_spec {x : Total 0 (k + n) l} (hx : x ∈ S) (hW : x.toAmbient ∈ W) :
    (coord x.2, x.2.2.1) ∈ dom ∧ x.2.1 = φ (coord x.2, x.2.2.1) := by
  obtain ⟨τ, hτ, e⟩ := (h.mem_iff x hW).1 hx
  have hτW : ((0 : Fin 0 → ℝ), φ (τ, x.2.2.1), x.2.2.1) ∈ W := by
    convert hW using 1
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext e.symm rfl)
  have hc : coord x.2 = τ := by
    rw [show x.2 = (φ (τ, x.2.2.1), x.2.2) from Prod.ext e rfl, h.coord_path τ x.2.2 hτ hτW]
  rw [hc]
  exact ⟨hτ, e⟩

/-- A patch gives patches of the part of the set in an open set. -/
theorem restrict {V : Set (Ambient 0 (k + n) l)} (hV : IsOpen V) :
    IsSheetPatch (S ∩ Total.toAmbient ⁻¹' V) (W ∩ V) dom φ coord where
  isOpen := h.isOpen.inter hV
  isOpen_dom := h.isOpen_dom
  contDiffOn := h.contDiffOn
  injective_velocity τ s hτ hW := h.injective_velocity τ s hτ hW.1
  mem_iff x hx := by
    rw [← h.mem_iff x hx.1]
    exact ⟨And.left, fun hS ↦ ⟨hS, hx.2⟩⟩
  coord_path τ s hτ hW := h.coord_path τ s hτ hW.1
  continuousOn_coord := h.continuousOn_coord.mono fun _ hq ↦ ⟨hq.1.1, hq.2⟩

/-- **Near a point in a patch the family has local equations**, with the values of the
differential as tangent vectors. -/
theorem exists_isLocalEquation {x : Total 0 (k + n) l} (hx : x ∈ S) (hxW : x.toAmbient ∈ W) :
    ∃ (c : ℕ) (F : Ambient 0 (k + n) l → Fin c → ℝ),
      c + (n + l) = finrank ℝ (Ambient 0 (k + n) l) ∧
      IsLocalEquation (Total.toAmbient '' S) x.toAmbient F ∧
      ∀ e, fderiv ℝ F x.toAmbient e = 0 ↔ ∃ δ,
        (0, fderiv ℝ φ (coord x.2, x.2.2.1) (Sheet.sheetChartL n l δ),
          (Sheet.sheetChartL n l δ).2) = e := by
  obtain ⟨hτ, hxe⟩ := h.coord_spec hx hxW
  set τ := coord x.2
  let param : (Fin (n + l) → ℝ) → Ambient 0 (k + n) l :=
    fun a ↦ (0, φ (patchPoint a), (patchPoint a).2)
  let a : Fin (n + l) → ℝ := Fin.append τ fun i ↦ x.2.2.1 i.succ
  have hp : patchPoint a = (τ, x.2.2.1) := Sheet.chart_append τ x.2.2
  have ha : param a = x.toAmbient := by
    simp only [param, hp]
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hxe.symm rfl)
  have hA : Continuous (patchPoint (n := n) (l := l)) :=
    continuous_const.add (Sheet.sheetChartL n l).continuous
  have hsmooth : ContDiffOn ℝ ∞ param (patchPoint ⁻¹' dom) :=
    contDiffOn_const.prodMk ((h.contDiffOn.comp
      (contDiff_const.add (Sheet.sheetChartL n l).contDiff).contDiffOn fun _ h ↦ h).prodMk
        (contDiff_snd.comp (contDiff_const.add (Sheet.sheetChartL n l).contDiff)).contDiffOn)
  have hU : IsOpen (patchPoint ⁻¹' dom ∩ param ⁻¹' W) :=
    hsmooth.continuousOn.isOpen_inter_preimage (h.isOpen_dom.preimage hA) h.isOpen
  have hau : a ∈ patchPoint ⁻¹' dom ∩ param ⁻¹' W :=
    ⟨show patchPoint a ∈ dom by rw [hp]; exact hτ, show param a ∈ W by rw [ha]; exact hxW⟩
  have hDf : HasFDerivAt param
      ((0 : (Fin (n + l) → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod
        (((fderiv ℝ φ (patchPoint a)).comp (Sheet.sheetChartL n l)).prod
          ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)).comp
            (Sheet.sheetChartL n l)))) a := by
    have hA' : HasFDerivAt (patchPoint (n := n) (l := l)) (Sheet.sheetChartL n l) a :=
      (Sheet.sheetChartL n l).hasFDerivAt.const_add _
    exact (hasFDerivAt_const (0 : Fin 0 → ℝ) a).prodMk
      ((((h.contDiffOn.contDiffAt (h.isOpen_dom.mem_nhds hau.1)).differentiableAt
        (by simp)).hasFDerivAt.comp a hA').prodMk
          ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)).hasFDerivAt.comp a hA'))
  have hinj : Injective (fderiv ℝ param a) := by
    rw [hDf.fderiv, injective_iff_map_eq_zero]
    intro δ hδ
    have h₁ : fderiv ℝ φ (patchPoint a) (Sheet.sheetChartL n l δ) = 0 :=
      congrArg (fun e ↦ e.2.1) hδ
    have h₂ : (Sheet.sheetChartL n l δ).2 = 0 := congrArg (fun e ↦ e.2.2) hδ
    have h₀ : (fun i ↦ δ (Fin.castAdd l i)) = 0 :=
      h.injective_velocity τ x.2.2 hτ (by
        convert hxW using 1
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hxe.symm rfl))
        (show fderiv ℝ φ (τ, x.2.2.1) (fun i ↦ δ (Fin.castAdd l i), 0) =
            fderiv ℝ φ (τ, x.2.2.1) (0, 0) by
          rw [show ((0, 0) : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) = 0 from rfl, map_zero, ← h₁, hp]
          exact congrArg _ (Prod.ext rfl h₂.symm))
    funext i
    induction i using Fin.addCases with
    | left i => exact congrFun h₀ i
    | right i => simpa [Sheet.sheetChartL] using congrFun h₂ i.succ
  have himage : param '' (patchPoint ⁻¹' dom ∩ param ⁻¹' W) = Total.toAmbient '' S ∩ W := by
    ext e
    constructor
    · rintro ⟨b, ⟨hb, hbW⟩, rfl⟩
      exact ⟨⟨(0, φ (patchPoint b), ⟨_, Sheet.sum_chart b⟩),
        (h.mem_iff (0, φ (patchPoint b), ⟨_, Sheet.sum_chart b⟩) hbW).2
          ⟨(patchPoint b).1, hb, rfl⟩, rfl⟩, hbW⟩
    · rintro ⟨⟨y, hy, rfl⟩, hW'⟩
      let b : Fin (n + l) → ℝ := Fin.append (coord y.2) fun i ↦ y.2.2.1 i.succ
      obtain ⟨hyτ, hye⟩ := h.coord_spec hy hW'
      have hb : patchPoint b = (coord y.2, y.2.2.1) := Sheet.chart_append _ y.2.2
      have e : param b = y.toAmbient := by
        simp only [param, hb]
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hye.symm rfl)
      exact ⟨b, ⟨show patchPoint b ∈ dom from hb.symm ▸ hyτ,
        show param b ∈ W from e.symm ▸ hW'⟩, e⟩
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_parametrization hU hau
    (hsmooth.mono inter_subset_left) hinj h.isOpen himage
    (g := fun e ↦ Fin.append (coord (e.2.1, simplexPoint e.2.2)) fun i ↦ e.2.2 i.succ)
    (continuousOn_pi.2 fun i ↦ by
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        refine (continuous_apply i).comp_continuousOn (h.continuousOn_coord.comp
          (((continuous_fst.comp continuous_snd).prodMk
            (continuous_simplexPoint.comp (continuous_snd.comp continuous_snd))).continuousOn)
          fun e he ↦ ?_)
        rw [himage] at he
        obtain ⟨⟨y, hy, rfl⟩, hyW⟩ := he
        rw [show ((y.toAmbient.2.1, simplexPoint y.toAmbient.2.2) : _ × _) = y.2 from
          Prod.ext rfl (simplexPoint_val y.2.2)]
        refine ⟨?_, (h.mem_iff y hyW).1 hy⟩
        convert hyW using 1
        exact Prod.ext (Subsingleton.elim _ _) rfl
      | right i =>
        simp only [Fin.append_right]
        exact ((continuous_apply i.succ).comp (continuous_snd.comp continuous_snd)).continuousOn)
    fun b hb ↦ by
      have hs : simplexPoint (patchPoint b).2 = ⟨_, Sheet.sum_chart b⟩ :=
        simplexPoint_val ⟨_, Sheet.sum_chart b⟩
      have hcp := h.coord_path (patchPoint b).1 ⟨_, Sheet.sum_chart b⟩ hb.1 hb.2
      funext i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        show coord (φ (patchPoint b), simplexPoint (patchPoint b).2) i = _
        rw [hs]
        refine (congrFun hcp i).trans ?_
        simp [patchPoint, Sheet.sheetChartL]
      | right i => simp [param, patchPoint, Sheet.sheetChartL]
  rw [ha] at hF hker
  refine ⟨c, F, hc, hF, fun e ↦ ?_⟩
  have hk := SetLike.ext_iff.1 hker e
  rw [LinearMap.mem_ker, LinearMap.mem_range] at hk
  refine hk.trans (exists_congr fun δ ↦ ?_)
  rw [ContinuousLinearMap.coe_coe, hDf.fderiv, hp]
  rfl

/-- **Near a point in a patch a member is a sheet**, whose tangent space is the image of the
differential. -/
theorem fibre_isLocalEquation {s : ExtSimplex l} {x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hx : x ∈ HigherTangle.fibre S s)
    (hxW : ((0 : Fin 0 → ℝ), fun i ↦ x (Sum.inr i), s.1) ∈ W) :
    (∃ F, IsLocalEquation (HigherTangle.fibre S s) x
      (F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ)) ∧
    tangentSpace (HigherTangle.fibre S s) x = LinearMap.range
      ((euclidVectorL (k + n)).comp
        ((fderiv ℝ φ (coord (fun i ↦ x (Sum.inr i), s), s.1)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)))).toLinearMap := by
  have hpos : ∀ w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)),
      (Total.toAmbient (fun i ↦ w (Sum.inl i), fun i ↦ w (Sum.inr i), s) :
        Ambient 0 (k + n) l) = ((0 : Fin 0 → ℝ), fun i ↦ w (Sum.inr i), s.1) :=
    fun w ↦ Prod.ext (Subsingleton.elim _ _) rfl
  obtain ⟨hτ, hxe⟩ : (coord (fun i ↦ x (Sum.inr i), s), s.1) ∈ dom ∧
      (fun i ↦ x (Sum.inr i)) = φ (coord (fun i ↦ x (Sum.inr i), s), s.1) :=
    h.coord_spec (x := (fun i ↦ x (Sum.inl i), fun i ↦ x (Sum.inr i), s)) hx
      (by rw [hpos]; exact hxW)
  set τ := coord (fun i ↦ x (Sum.inr i), s)
  let f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) := fun a ↦
    euclidVectorL (k + n) (φ (a, s.1))
  let U₀ : Set (Fin n → ℝ) := {a | (a, s.1) ∈ dom}
  have hU₀ : IsOpen U₀ := h.isOpen_dom.preimage (continuous_id.prodMk continuous_const)
  have hf : ContDiffOn ℝ ∞ f U₀ := (euclidVectorL (k + n)).contDiff.comp_contDiffOn
    (h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ ha ↦ ha)
  have hd : fderiv ℝ f τ = (euclidVectorL (k + n)).comp ((fderiv ℝ φ (τ, s.1)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ))) :=
    ((euclidVectorL (k + n)).hasFDerivAt.comp τ
      (((h.contDiffOn.contDiffAt (h.isOpen_dom.mem_nhds hτ)).differentiableAt
        (by simp)).hasFDerivAt.comp τ (hasFDerivAt_prodMk_left τ s.1))).fderiv
  have hinj : Injective (fderiv ℝ f τ) := by
    rw [hd]
    exact (euclidVectorL_injective _).comp (h.injective_velocity τ s hτ (by rw [← hxe]; exact hxW))
  have hfx : f τ = x := by
    show euclidVectorL (k + n) (φ (τ, s.1)) = x
    rw [← hxe, euclidVectorL_eq]
  let V : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
    {w | ((0 : Fin 0 → ℝ), fun i ↦ w (Sum.inr i), s.1) ∈ W}
  have hV : IsOpen V := h.isOpen.preimage (continuous_const.prodMk
    ((continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _).prodMk continuous_const))
  have himage : f '' (U₀ ∩ f ⁻¹' V) = HigherTangle.fibre S s ∩ V := by
    ext w
    constructor
    · rintro ⟨a, ⟨ha, haV⟩, rfl⟩
      exact ⟨(h.mem_iff (_, _, s) (by rw [hpos]; exact haV)).2 ⟨a, ha, rfl⟩, haV⟩
    · rintro ⟨hw, hw'⟩
      obtain ⟨hwτ, hwe⟩ := h.coord_spec
        (x := (fun i ↦ w (Sum.inl i), fun i ↦ w (Sum.inr i), s)) hw (by rw [hpos]; exact hw')
      have e : f (coord (fun i ↦ w (Sum.inr i), s)) = w := by
        show euclidVectorL (k + n) (φ (_, s.1)) = w
        exact (congrArg (euclidVectorL (k + n)) hwe.symm).trans (euclidVectorL_eq w)
      refine ⟨coord (fun i ↦ w (Sum.inr i), s), ⟨hwτ, ?_⟩, e⟩
      rw [mem_preimage, e]
      exact hw'
  have hg : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) ↦
      coord (fun i ↦ w (Sum.inr i), s)) (f '' (U₀ ∩ f ⁻¹' V)) :=
    h.continuousOn_coord.comp
      ((continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _).prodMk continuous_const).continuousOn
      fun w hw ↦ by
        rw [himage] at hw
        exact ⟨hw.2, (h.mem_iff (_, _, s) (by rw [hpos]; exact hw.2)).1 hw.1⟩
  have hgf : ∀ a ∈ U₀ ∩ f ⁻¹' V, coord (fun i ↦ f a (Sum.inr i), s) = a :=
    fun a ha ↦ h.coord_path a s ha.1 ha.2
  have hU : IsOpen (U₀ ∩ f ⁻¹' V) := hf.continuousOn.isOpen_inter_preimage hU₀ hV
  have hmem : τ ∈ U₀ ∩ f ⁻¹' V := ⟨hτ, show f τ ∈ V from hfx.symm ▸ hxW⟩
  constructor
  · obtain ⟨c, F, hc, hF, -⟩ := exists_isLocalEquation_of_parametrization hU hmem
      (hf.mono inter_subset_left) hinj hV himage hg hgf
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at hc
    obtain rfl : c = 0 + k := by omega
    exact ⟨F, hfx ▸ hF⟩
  · rw [← hfx, tangentSpace_eq_range_fderiv_of_parametrization hU hmem
      (hf.mono inter_subset_left) hinj hV himage hg hgf, hd]

/-- Near a point in a patch the family submerses onto the simplex. -/
theorem isSubmersiveOnAt {x : Total 0 (k + n) l} (hx : x ∈ S) (hxW : x.toAmbient ∈ W) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' S) (simplexProj 0 (k + n) l)
      (simplexDirection l) x.toAmbient := by
  obtain ⟨c, F, hc, hF, hker⟩ := h.exists_isLocalEquation hx hxW
  refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨δ, rfl⟩ := (hker e).1 he
    exact Sheet.snd_sheetChartL_mem δ
  · refine ⟨_, (hker _).2 ⟨Fin.append 0 fun i ↦ w i.succ, rfl⟩, ?_⟩
    show (Sheet.sheetChartL n l _).2 = w
    rw [Sheet.sheetChartL_append hw]

/-- Where the sheets submerse onto the coordinates from a direction on, so does the family. -/
theorem isSubmersiveOnAt_cut {x : Total 0 (k + n) l} (hx : x ∈ S) (hxW : x.toAmbient ∈ W)
    {i : Fin (k + n)} (hsurj : Surjective fun v (r : {r : Fin (k + n) // i ≤ r}) ↦
      fderiv ℝ φ (coord x.2, x.2.2.1) (v, 0) r.1) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' S) (cutProj 0 (k + n) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨c, F, hc, hF, hker⟩ := h.exists_isLocalEquation hx hxW
  refine ⟨⟨x, hx, rfl⟩, c, F, hc, hF, fun e he ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨δ, rfl⟩ := (hker e).1 he
    exact ⟨trivial, Sheet.snd_sheetChartL_mem δ⟩
  · set D := fderiv ℝ φ (coord x.2, x.2.2.1) with hD
    obtain ⟨v, hv⟩ := hsurj fun r ↦ w.1 r - D (0, w.2) r.1
    refine ⟨_, (hker _).2 ⟨Fin.append v fun i ↦ w.2 i.succ, rfl⟩, ?_⟩
    rw [Sheet.sheetChartL_append hw.2]
    refine Prod.ext (funext fun r ↦ ?_) rfl
    show D (v, w.2) r.1 = w.1 r
    have hr : D (v, 0) r.1 = w.1 r - D (0, w.2) r.1 := congrFun hv r
    rw [show ((v, w.2) : (Fin n → ℝ) × (Fin (l + 1) → ℝ)) = (v, 0) + (0, w.2) by simp, map_add,
      Pi.add_apply, hr, sub_add_cancel]

end IsSheetPatch

variable {kk : Fin (k + n) → ℕ} {S : Set (Total 0 (k + n) l)}

/-- **The family of bordisms of a set covered by patches**, proper over the compact parts of the
boxes and submersive over the intervals. -/
def patchBordism (I : ∀ i, IntSimplex (kk i) l) (hbox : ∀ x ∈ S, x.2 ∈ boxFamily I)
    (hproper : ∀ Q ⊆ boxFamily I, IsCompact Q → IsCompact (S ∩ Prod.snd ⁻¹' Q))
    (hpatch : ∀ x ∈ S, ∃ W dom φ coord,
      IsSheetPatch S W dom φ coord ∧ x.toAmbient ∈ W)
    (hcut : ∀ i j, ∀ x ∈ S, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∃ W dom φ coord, IsSheetPatch S W dom φ coord ∧ x.toAmbient ∈ W ∧
        Surjective fun v (r : {r : Fin (k + n) // i ≤ r}) ↦
          fderiv ℝ φ (coord x.2, x.2.2.1) (v, 0) r.1) :
    PBordSimplex 0 n (k + n) kk l where
  I := I
  M := S
  subset_box := hbox
  isBounded := (Set.toFinite (Prod.fst '' S)).isBounded
  isClosed _ hx hxI :=
    have := ExtSimplex.isLocallyCompactSpace l
    mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes I) hproper hx hxI
  proper := hproper
  submersion x hx := by
    obtain ⟨_, _, _, _, h, hW⟩ := hpatch x hx
    exact h.isSubmersiveOnAt hx hW
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨_, _, _, _, h, hW, hs⟩ := hcut i j x hx h₁ h₂
    exact h.isSubmersiveOnAt_cut hx hW hs

end TangleGeneral.Higher
