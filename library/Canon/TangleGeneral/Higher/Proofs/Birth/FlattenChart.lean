import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossRows
import Canon.TangleGeneral.Higher.Proofs.Birth.ChartFold
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenStage
import Canon.TangleGeneral.Higher.Proofs.Birth.ShiftedHeight

/-!
# Charts around cores of flattened families

A flattening magnifies the last time less a given function of the axis.  When over the span of
the new boxes it takes the values at points of the fold in a core to a function with positive
third derivative, a chart of an open part of a member around the core gives one of the flattened
member around the moved core, with the same horizontal coordinates and the height with this
profile whose part across the axis is magnified.  So steep rows become steep rows up to this factor.

## Main results

* `TangleGeneral.Higher.axisZoom_shiftedHeight`: the zoom of the new height.
* `TangleGeneral.Higher.IsBirthChart.exists_flattened`: the chart.
* `TangleGeneral.Higher.HasCoreChart.flattened`: steep rows after the flattening.
-/

open Set Filter Function HigherBord
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (axisZoom)
open Canon.Bordism (IsSmoothAlongFibres)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)}

/-- **Magnifying with a new profile magnifies the zoom.** -/
theorem axisZoom_shiftedHeight {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hA : ∀ w, CobordismGeneral.IsAxisFunction (fun x ↦ F (x, w)) p) {a : ℝ} (ha : 0 ≤ a)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (h₃ : ∀ X, 0 < iteratedDeriv 3 b X)
    (u : Fin (n + 1) → ℝ) (t : ℝ) :
    axisZoom p (fun q ↦ shiftedHeight (fun x ↦ F (x, q.2)) p a b q.1) (u, pointParam, t) =
      (1 + a) * axisZoom p F (u, pointParam, t) := by
  have hsl : ∀ w, ContDiff ℝ ∞ fun x ↦ F (x, w) := fun w ↦
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hF' := contDiff_shiftedHeight (p := p) (a := a) hF hb
  have h := axisZoom_flattened (p := p)
    (f := shiftedHeight (fun x ↦ F (x, pointParam)) p a b) (f₀ := fun x ↦ F (x, pointParam))
    (hF'.comp (contDiff_id.prodMk contDiff_const))
    (isAxisFunction_shiftedHeight ((hsl _).of_le (WithTop.coe_le_coe.2 le_top))
      (hb.of_le (WithTop.coe_le_coe.2 le_top)) (hA _) ha h₃) (hsl _)
    (hA _) (b := b) (c := 1 + a)
    (fun v ↦ by simp only [shiftedHeight, TangleGeneral.Higher.flatten, axisRestriction]; ring) u t
  rw [axisZoom_slice (isSmoothAlongFibres_height hF') (fun w ↦
      hF'.comp (contDiff_id.prodMk contDiff_const)) u pointParam t,
    axisZoom_slice (isSmoothAlongFibres_height hF) hsl u pointParam t] at h
  exact h

variable {l : ℕ} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {s : ExtSimplex l} {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ} {b : ℝ → ℝ} (hn : 1 ≤ n)
  (hΛ : 0 ≤ Λ s.1) (hg : ContDiff ℝ ∞ fun X ↦ g (X, s.1)) (hb : ContDiff ℝ ∞ b)
  (h₃ : ∀ X, 0 < iteratedDeriv 3 b X)
  (hτ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
    ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ σ.M)
  (haxis : ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
    ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ Z ∧
      b X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - g (X, s.1)))
include hn hΛ hg hb h₃ hτ haxis

/-- **The chart of the flattened member around the moved core.** -/
theorem IsBirthChart.exists_flattened {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hc : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh)
    (hZ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ Z → y ∈ W₀) :
    ∃ W₁ dom' φ', IsOpen W₁ ∧
      IsBirthChart p (memberOverPoint τ.M s ∩ {y | y.2.1 ∈ W₁}) dom' φ'
        (fun q ↦ shiftedHeight (fun x ↦ F (x, pointParam)) p (Λ s.1) b q.1)
        (fun z ↦ sh (z.1, pointParam)) ∧
      (∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M →
        (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ Z → y ∈ W₁) ∧
      ∀ q, horizontal k n (φ' q) = horizontal k n (φ (q.1, pointParam)) := by
  replace hc := hc.constantParameter (ExtSimplex.vertex 0)
  have hne : axisDir k n ≠ Fin.last (k + n) := axisDir_ne_last (k := k) hn
  set G : ℝ × (Fin 1 → ℝ) → ℝ := fun z ↦ g (z.1, s.1)
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_fst
  set Θ := flattenMove (axisDir k n) (Fin.last (k + n)) G (fun _ : Fin 1 → ℝ ↦ Λ s.1)
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_flattenMove hG contDiff_const
  have hΘax : ∀ z, Θ z (axisDir k n) = z.1 (axisDir k n) := fun z ↦ by
    simp [Θ, flattenMove, hne]
  have hbox : IsOpen {y : Fin (k + (n + 1)) → ℝ | (y, s) ∈ boxFamily τ.I} :=
    (isOpen_boxes τ.I).preimage (continuous_id.prodMk continuous_const)
  have hV := hbox.preimage hΘ.continuous
  -- over the span the moved height is the new one
  set φ₀ := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ φ (q.1, pointParam)
  set F₀ := fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ F (q.1, pointParam)
  set dom₀ := (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦ (q.1, pointParam)) ⁻¹' dom
  have hlast : ∀ q ∈ dom₀ ∩ (fun q ↦ (φ₀ q, q.2)) ⁻¹' (Θ ⁻¹' {y | (y, s) ∈ boxFamily τ.I}),
      Θ (φ₀ q, q.2) (Fin.last (k + n)) = shiftedHeight (fun x ↦ F₀ (x, q.2)) p (Λ s.1) b q.1 := by
    rintro q ⟨hq, hqb⟩
    have hqX := mem_Ioo.2 (hqb (axisDir k n))
    simp only [hΘax, hc.part_axisDir hn hq] at hqX
    obtain ⟨a, ha, haZ, hba⟩ := haxis (q.1 p) hqX
    obtain ⟨hXd, e⟩ := hc.exists_eq_single_of_mem_foldPoints hn hW₀ ha (hZ _ ha.1 haZ)
    rw [← e, hc.last_eq _ hXd] at hba
    simp only [Θ, G, flattenMove, update_self, hc.part_axisDir hn hq, hc.last_eq q hq,
      shiftedHeight, TangleGeneral.Higher.flatten, axisRestriction, hba, F₀]
    ring
  have hm := (hc.inter_open hV).moved hΘ
    (fun _ _ _ e ↦ (unflattenMove_flattenMove hne (a := fun _ : Fin 1 → ℝ ↦ Λ s.1) hΛ).symm.trans
      ((congrArg (fun y ↦ unflattenMove (axisDir k n) (Fin.last (k + n)) G
        (fun _ : Fin 1 → ℝ ↦ Λ s.1) (y, _)) e).trans
          (unflattenMove_flattenMove hne (a := fun _ : Fin 1 → ℝ ↦ Λ s.1) hΛ)))
    (fun y _ ↦ injective_fderiv_flattenMove hG contDiff_const hne y hΛ)
    (contDiff_shiftedHeight (p := p) (a := Λ s.1) hc.contDiff_height hb)
    (fun w ↦ isAxisFunction_shiftedHeight
      ((hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top))
      (hb.of_le (WithTop.coe_le_coe.2 le_top)) (hc.isAxisFunction w) hΛ h₃)
    hc.contDiff_shift hc.shift_axis hlast fun q hq i hi hi' ↦ by
      simp only [Θ, flattenMove]
      rw [update_of_ne fun e ↦ ?_]
      · exact hc.row_eq q hq.1 i hi hi'
      have := congrArg Fin.val e
      simp only [Fin.val_last] at this
      omega
  let back : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ := fun y ↦
    unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1)
  have hback : Continuous back := continuous_pi fun i ↦ by
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hi
    · simp only [back, unflattenMove, update_self]
      exact ((continuous_apply (Fin.last (k + n))).add (continuous_const.mul
        (hg.continuous.comp (continuous_apply (axisDir k n))))).div_const _
    · simpa [back, unflattenMove, hi] using continuous_apply i
  refine ⟨{y | (y, s) ∈ boxFamily τ.I} ∩ back ⁻¹' W₀, _, _, hbox.inter (hW₀.preimage hback),
    { hm with mem_iff := fun y t ↦ Iff.trans ?_ (hm.mem_iff y t) }, fun y hy hyZ ↦ ?_,
    fun q ↦ ?_⟩
  · obtain rfl : t = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    rw [mem_moveSet_iff]
    show ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ∧ y ∈ {y | (y, s) ∈ boxFamily τ.I} ∩ back ⁻¹' W₀ ↔ _
    rw [hτ]
    constructor
    · rintro ⟨⟨hb, hσ⟩, -, hW⟩
      refine ⟨back y, ⟨⟨hσ, hW⟩, ?_⟩, flattenMove_unflattenMove hne hΛ⟩
      show (Θ (back y, (ExtSimplex.vertex 0 : ExtSimplex 0).1), s) ∈ boxFamily τ.I
      rwa [show Θ (back y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) = y from
        flattenMove_unflattenMove hne hΛ]
    · rintro ⟨y₀, ⟨⟨hσ, hW⟩, hb⟩, rfl⟩
      have e : back (Θ (y₀, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) = y₀ :=
        unflattenMove_flattenMove hne (g := g) (a := Λ) hΛ
      exact ⟨⟨hb, show ((0 : Fin 0 → ℝ), back _, s) ∈ σ.M by rw [e]; exact hσ⟩, hb,
        show back _ ∈ W₀ by rw [e]; exact hW⟩
  · obtain ⟨hyb, hσ⟩ := (hτ y).1 hy
    exact ⟨hyb, hZ _ hσ hyZ⟩
  · funext i
    simp [horizontal, Θ, φ₀, flattenMove]

/-- **Steep rows are steep up to the factor after the flattening.** -/
theorem HasCoreChart.flattened {lo hi W δ : ℝ}
    (h : HasCoreChart p σ Z s (IsRowSteep p lo hi W δ (Λ s.1))) :
    HasCoreChart p τ
      {q | (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (q.1, q.2.1), q.2) ∈ Z} s
      (IsZoomSteep p lo hi W δ) := by
  obtain ⟨W₀, dom, φ, F, sh, hW₀, hc, hZ, hrows⟩ := h
  obtain ⟨W₁, dom', φ', hW₁, hc', hZ', -⟩ :=
    hc.exists_flattened hn hΛ hg hb h₃ hτ haxis hW₀ hZ
  have hf : ContDiff ℝ ∞ fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1) :=
    hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨W₁, dom', φ', _, _, hW₁, hc', fun y hy hq ↦ hZ' y hy hq,
    fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1), Λ s.1, hf, hc.isAxisFunction _,
    fun u t ↦ ?_, hrows⟩
  have hc₀ := hc.constantParameter (ExtSimplex.vertex 0)
  have e := axisZoom_shiftedHeight hc₀.contDiff_height hc₀.isAxisFunction hΛ hb h₃ u t
  rw [← axisZoom_slice (isSmoothAlongFibres_height hc'.contDiff_height) (fun w ↦
      hc'.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) u pointParam t,
    ← axisZoom_slice (isSmoothAlongFibres_height hc₀.contDiff_height) (fun w ↦
      hc₀.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) u pointParam t] at e
  exact e

end TangleGeneral.Higher
