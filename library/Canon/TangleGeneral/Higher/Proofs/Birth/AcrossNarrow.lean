import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.RowGap

/-!
# The contracted points near the axis in the rows and the last time

A chart of a member around the point of the fold over the axis value of a contracted point and
around its source reads it at the scale.  So where this chart keeps the horizontal
coordinates over the scale within a bound near the axis in the rows and the height across it, a
contracted point whose rows and last time are this near the fold has all its horizontal
coordinates within the bound of the fold.

## Main results

* `TangleGeneral.Higher.exists_acrossPath_core`: the point in a chart of a part of the member.
* `TangleGeneral.Higher.abs_sub_lt_of_chart`: **the horizontal coordinates are near.**
-/

open Set HigherBord
open CobordismGeneral.Generation (axisBlow blowDom axisZoom axisCross axisCross_self axisScale
  axisCross_apply single_add_axisCross)

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ} {z : Total 0 (k + (n + 1)) l} {a : Fin (k + (n + 1)) → ℝ}
  (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n) (hz : z ∈ acrossSet p σ.M T J)
  (ha : a ∈ foldPoints σ (z.2.1 (axisDir k n), z.2.2))
include hroom hn hz ha

/-- **A chart around the point of the fold and the source reads a contracted point** at the
scale, with that point of the fold on its axis. -/
theorem exists_acrossPath_core {W₀ : Set (Fin (k + (n + 1)) → ℝ)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hW₀ : IsOpen W₀)
    (g : IsBirthChart p (memberOverPoint σ.M z.2.2 ∩ {y | y.2.1 ∈ W₀}) D ψ G sg) (haW : a ∈ W₀)
    (hsW : acrossSource p σ.M T z ∈ W₀) :
    ∃ u, (u, pointParam, T z.2.2.1) ∈ blowDom p D ∧
      acrossPath p ψ G (T z.2.2.1) (u, pointParam) = z.2.1 ∧
      u p = z.2.1 (axisDir k n) ∧ ψ (Pi.single p (u p), pointParam) = a := by
  obtain ⟨M, dom, φ, F, sh, hM, hc, x, hx, he⟩ := exists_isBirthChart_acrossPath hn hz
  set s := z.2.2
  have hxp : x p = z.2.1 (axisDir k n) := by
    rw [← he, ← axisDir_eq_row p (by omega)]
    exact (hc.acrossPath_axis hn (q := (x, s.1)) hx).symm
  have hax : φ (Pi.single p (x p), s.1) ∈ foldPoints σ (z.2.1 (axisDir k n), s) :=
    ⟨hM ((hc.mem_iff _ s).2 ⟨_, hx.1, rfl⟩), hc.isFoldTangent_single hn hM hx.1,
      (hc.part_axisDir hn hx.1).trans (by simp [hxp])⟩
  have hcharts : HasMemberCharts σ p := fun s ↦
    let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s
    ⟨D, ψ, G, sg, g⟩
  obtain rfl := hcharts.foldPoints_eq hn ha hax
  rw [acrossSource_eq hn hz hc hM hx he] at hsW
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    {φ (Pi.single p (x p), s.1), φ (axisScale p (T s.1) x, s.1)}
  have hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ (rfl | rfl)
    · exact hax.1
    · exact hM ((hc.mem_iff _ s).2 ⟨_, hx.2, rfl⟩)
  have hCW : C ⊆ W₀ := by
    rintro _ (rfl | rfl)
    exacts [haW, hsW]
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ hW₀ g (((finite_singleton _).insert _).isCompact : IsCompact C)
      hCW hCM
  obtain ⟨u, hu, hue, -⟩ := hc.exists_acrossPath_eq hn hM h₁ inter_subset_left hx
    ⟨hCM _ (mem_insert _ _), hCV _ (mem_insert _ _)⟩
    ⟨hCM _ (mem_insert_of_mem _ rfl), hCV _ (mem_insert_of_mem _ rfl)⟩
  obtain ⟨hu₁, he₁⟩ := hφ₁ _ hu.1 rfl
  obtain ⟨hu₂, he₂⟩ := hφ₁ _ hu.2 rfl
  have hgu : z.2.1 = acrossPath p ψ G (T s.1) (u, pointParam) :=
    (hue.trans he).symm.trans
      (h₁.acrossPath_congr g ((h₁.eventually_mem hu.1).mono fun y hy ↦ (hφ₁ _ hy rfl).2) he₂ hF₁)
  have hup : u p = z.2.1 (axisDir k n) := by
    rw [hgu, ← axisDir_eq_row p (by omega)]
    exact (g.acrossPath_axis hn (q := (u, pointParam)) ⟨hu₁, hu₂⟩).symm
  refine ⟨u, ⟨hu₁, hu₂⟩, hgu.symm, hup, ?_⟩
  have hfold : φ₁ (Pi.single p (u p), s.1) ∈ foldPoints σ (z.2.1 (axisDir k n), s) :=
    ⟨inter_subset_left ((h₁.mem_iff _ s).2 ⟨_, hu.1, rfl⟩),
      h₁.isFoldTangent_single hn inter_subset_left hu.1,
      (h₁.part_axisDir hn hu.1).trans (by simp [hup])⟩
  exact he₁.symm.trans (hcharts.foldPoints_eq hn hfold ha)

/-- **The horizontal coordinates are within the bound of the fold** where a chart around the
point of the fold and the source keeps those over the scale within it, near the axis in the rows
and the height across it. -/
theorem abs_sub_lt_of_chart {W₀ : Set (Fin (k + (n + 1)) → ℝ)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (hW₀ : IsOpen W₀)
    (g : IsBirthChart p (memberOverPoint σ.M z.2.2 ∩ {y | y.2.1 ∈ W₀}) D ψ G sg) (haW : a ∈ W₀)
    (hsW : acrossSource p σ.M T z ∈ W₀) {eps r r' : ℝ}
    (hsmall : ∀ v : Fin (n + 1) → ℝ, v p = 0 →
      (∀ i < p, (p : ℕ) + 1 ≤ n + i → |v i| ≤ r) →
      2 * |axisZoom p G (Pi.single p (z.2.1 (axisDir k n)) + v, pointParam, T z.2.2.1)| ≤ r' →
      ‖axisBlow p (fun q ↦ horizontal k n (ψ q))
        (Pi.single p (z.2.1 (axisDir k n)) + v, pointParam, T z.2.2.1)‖ < eps)
    (hrow : ∀ i, IsNarrowRow k n p i → |z.2.1 i - a i| ≤ r)
    (hlast : 2 * |z.2.1 (Fin.last (k + n)) - a (Fin.last (k + n))| ≤ r')
    {i : Fin (k + (n + 1))} (hi' : i ≠ Fin.last (k + n)) : |z.2.1 i - a i| < eps := by
  obtain ⟨u, hu, hgu, hup, hau⟩ := exists_acrossPath_core hroom hn hz ha hW₀ g haW hsW
  have hsplit : Pi.single p (u p) + axisCross p u = u := single_add_axisCross p u
  have hr : ∀ i < p, (p : ℕ) + 1 ≤ n + (i : ℕ) → |axisCross p u i| ≤ r := fun i hi₁ hi₂ ↦ by
    have hlt := Fin.lt_def.1 hi₁
    have := hrow ⟨k + n + i - ((p : ℕ) + 1), by omega⟩
      ⟨show k ≤ _ by simp only; omega, show _ < k + n by simp only; omega,
        show k + n ≤ _ by simp only; omega⟩
    rw [← hgu, ← hau, g.acrossPath_row (q := (u, pointParam)) hu i hi₁.le hi₂,
      g.row_eq _ hu.1 i hi₁.le hi₂] at this
    simpa [axisCross_apply, hi₁.ne] using this
  have hl : 2 * |axisZoom p G (u, pointParam, T z.2.2.1)| ≤ r' := by
    rw [← hgu, ← hau, g.last_eq _ hu.1] at hlast
    simpa [acrossPath, acrossHeight] using hlast
  rw [← hup] at hsmall
  have hnear := hsmall (axisCross p u) (axisCross_self p u) hr (by rwa [hsplit])
  rw [hsplit] at hnear
  induction i using Fin.lastCases with
  | last => exact absurd rfl hi'
  | cast i =>
    refine lt_of_eq_of_lt (congrArg abs ?_) ((norm_le_pi_norm _ i).trans_lt hnear)
    rw [← hgu, ← hau]
    simp [acrossPath, horizontal]

end TangleGeneral.Higher
