import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenChart
import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Regular

/-!
# Flattened families are cut submersively far from the axis

A chart with steep rows around a core gives one of the flattened member around the moved core,
whose height is the magnified one with the new profile.  So where the height is at most the width
below the new profile and a row is at least the size of the rows away from the point of the fold
over it, the flattened family is cut submersively in the direction of this row.

## Main results

* `TangleGeneral.Higher.HasCoreChart.isSubmersiveOnAt_cutProj_flattened`: the cuts.
-/

open Set Filter Function HigherBord
open CobordismGeneral.Generation (axisCross axisZoom_one single_add_axisCross)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {s : ExtSimplex l} {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ} {b : ℝ → ℝ}

/-- **A flattened family is cut submersively in a row far from the fold** over the span of the
axis, not more than the width below the new profile, when a chart around the core has steep
rows. -/
theorem HasCoreChart.isSubmersiveOnAt_cutProj_flattened (hn : 1 ≤ n) (hΛ : 0 ≤ Λ s.1)
    (hg : ContDiff ℝ ∞ fun X ↦ g (X, s.1)) (hb : ContDiff ℝ ∞ b)
    (h₃ : ∀ X, 0 < iteratedDeriv 3 b X)
    (hτ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ σ.M)
    (haxis : ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ Z ∧
        b X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - g (X, s.1)))
    {lo hi W d : ℝ} (hchart : HasCoreChart p σ Z s (IsRowSteep p lo hi W d (Λ s.1))) (hd : 0 < d)
    {y : Fin (k + (n + 1)) → ℝ} (hy : ((0 : Fin 0 → ℝ), y, s) ∈ τ.M)
    (hcore : (unflattenMove (axisDir k n) (Fin.last (k + n)) g Λ (y, s.1), s) ∈ Z)
    (hspan : y (axisDir k n) ∈ uIcc lo hi)
    (hlev : b (y (axisDir k n)) - W ≤ y (Fin.last (k + n)))
    {r : Fin (k + (n + 1))} (hr : IsNarrowRow k n p r)
    (hfar : ∃ a ∈ foldPoints σ (y (axisDir k n), s), (a, s) ∈ Z ∧ d ≤ |y r - a r|) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' τ.M) (cutProj 0 (k + (n + 1)) l r)
      (Submodule.prod ⊤ (simplexDirection l)) (Total.toAmbient ((0 : Fin 0 → ℝ), y, s)) := by
  obtain ⟨W₀, dom, φ, F, sh, hW₀, hc, hZ, hrows⟩ := hchart
  obtain ⟨W₁, dom', φ', -, hc', hZ', hh⟩ :=
    hc.exists_flattened hn hΛ hg hb h₃ hτ haxis hW₀ hZ
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  have hf : ContDiff ℝ ∞ fun u ↦ F (u, o.1) :=
    hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨i, hi, hi', hri⟩ := hr.exists_coord
  -- the point of the chart under the given one
  obtain ⟨x, hx, hφx⟩ := (hc'.mem_iff y o).1 ⟨hy, hZ' y hy hcore⟩
  have hxp : x p = y (axisDir k n) := (hc'.part_axisDir hn hx).symm.trans (congrFun hφx _)
  have hd' : DifferentiableAt ℝ (fun x' ↦ φ' (x', o.1)) x :=
    (hc'.contDiffAt_slice hx).differentiableAt (by simp)
  have he : ∀ v, fderiv ℝ (fun x' ↦ φ' (x', o.1)) x v = fderiv ℝ φ' (x, o.1) (v, 0) := fun v ↦
    DFunLike.congr_fun ((((hc'.contDiffOn.differentiableOn (by simp) _ hx).differentiableAt
      (hc'.isOpen.mem_nhds hx)).hasFDerivAt (𝕜 := ℝ)).comp (f := fun x' ↦ (x', o.1)) x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const o.1 x))).fderiv v
  -- has every value from the row on
  have hsur := hc'.surjective_of_isSteepRows (P := Unit) (X := x p) (t := 1)
    (c := b (x p)) (F := fun q ↦ F (q.1, o.1)) (isSmoothAlongFibres_const_slice hf)
    (fun _ ↦ hc.isAxisFunction o.1) hrows hd hx (by rwa [hxp]) (by norm_num) (fun u hu ↦ ?_)
    ?_ hi ?_ (r := r) hr.1 hr.2.2
  · have h := (surjectsFrom_of_eventually_mem hd' (M := τ.M)
      (((hc'.eventually_mem hx)).mono fun x' hx' ↦ ((hc'.mem_iff _ o).2 ⟨x', hx', rfl⟩).1)
      (r := r) fun f ↦ (hsur f).imp fun v hv ↦ by simpa only [he] using hv).isSubmersiveOnAt
        (σ := τ) (by rwa [hφx])
    rwa [hφx] at h
  · simp only at hu ⊢
    rw [← hu, single_add_axisCross, axisZoom_one p (isSmoothAlongFibres_const_slice hf)
      (fun _ ↦ hc.isAxisFunction o.1)]
    simp only [shiftedHeight, TangleGeneral.Higher.flatten, CobordismGeneral.axisRestriction]
    ring
  · show _ ≤ φ' (x, o.1) (Fin.last (k + n))
    rw [hφx, hxp]
    exact hlev
  · show d ≤ |x i|
    obtain ⟨a, ha, haZ, hda⟩ := hfar
    obtain ⟨haX, hae⟩ := hc.exists_eq_single_of_mem_foldPoints hn hW₀ ha (hZ _ ha.1 haZ)
    have hrow : r = (⟨k + n + i - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) := Fin.ext hri
    have hyr : y r = x i + sh (x p, pointParam) i := by
      rw [← hφx, hrow]
      exact hc'.row_eq _ hx i hi.le hi'
    refine hda.trans (le_of_eq ?_)
    rw [hyr, ← hae, hrow, hc.row_eq _ haX i hi.le hi']
    simp [hi.ne, hxp, pointParam]

end TangleGeneral.Higher
