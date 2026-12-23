import Canon.TangleGeneral.Higher.Proofs.Birth.Chart

/-!
# Aligned birth charts moved along fibre preserving maps of the positions

A smooth family of injective immersions of the positions, one at each parameter, carries a family
with an aligned birth chart to a family with the composed chart, as soon as the last time and the
last horizontal coordinates with a time of the moved points are again read by a function with a
fold along the axis and by shifted coordinates.

## Main definitions

* `TangleGeneral.Higher.moveSet Θ M`: the points of a family moved at their parameters.

## Main results

* `TangleGeneral.Higher.IsBirthChart.moved`: the composed chart.
-/

open Set Filter HigherBord
open CobordismGeneral (IsAxisFunction)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {d k n l m : ℕ}

/-- The points of a family moved at their parameters. -/
def moveSet (Θ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (M : Set (Total 0 d l)) :
    Set (Total 0 d l) :=
  (fun x ↦ (x.1, Θ (x.2.1, x.2.2.1), x.2.2)) '' M

/-- The moved points at a parameter. -/
theorem mem_moveSet_iff {Θ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ}
    {M : Set (Total 0 d l)} {y : Fin d → ℝ} {s : ExtSimplex l} :
    ((0 : Fin 0 → ℝ), y, s) ∈ moveSet Θ M ↔
      ∃ y₀, ((0 : Fin 0 → ℝ), y₀, s) ∈ M ∧ Θ (y₀, s.1) = y := by
  refine ⟨?_, fun ⟨y₀, hy, he⟩ ↦ ⟨_, hy, by rw [← he]⟩⟩
  rintro ⟨⟨a, y₀, t⟩, hx, he⟩
  obtain ⟨-, hyt⟩ := Prod.mk.inj he
  obtain ⟨hy, rfl⟩ := Prod.mk.inj hyt
  exact ⟨y₀, Subsingleton.elim a 0 ▸ hx, hy⟩

namespace IsBirthChart

variable {p : Fin (n + 1)} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}
  {Θ : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh' : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- **The moved family has the composed chart.** -/
theorem moved (h : IsBirthChart p M dom φ F sh) (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : ∀ w, Function.Injective fun y ↦ Θ (y, w))
    (hd : ∀ y w, Function.Injective (fderiv ℝ (fun z ↦ Θ (z, w)) y))
    (hF' : ContDiff ℝ ∞ F') (haxis : ∀ w, IsAxisFunction (fun x ↦ F' (x, w)) p)
    (hsh : ContDiff ℝ ∞ sh') (hsh₀ : ∀ z, sh' z p = 0)
    (hlast : ∀ q ∈ dom, Θ (φ q, q.2) (Fin.last (k + n)) = F' q)
    (hrow : ∀ q ∈ dom, ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
      Θ (φ q, q.2) ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = q.1 i + sh' (q.1 p, q.2) i) :
    IsBirthChart p (moveSet Θ M) dom (fun q ↦ Θ (φ q, q.2)) F' sh' where
  isOpen := h.isOpen
  contDiffOn := hΘ.comp_contDiffOn (h.contDiffOn.prodMk contDiff_snd.contDiffOn)
  injective_fderiv := fun q hq ↦ by
    have hφ : DifferentiableAt ℝ (fun x ↦ φ (x, q.2)) q.1 :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).comp q.1
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hθ : DifferentiableAt ℝ (fun z ↦ Θ (z, q.2)) (φ (q.1, q.2)) :=
      ((hΘ.differentiable (by simp)) _).comp _
        (differentiableAt_id.prodMk (differentiableAt_const _))
    rw [show fderiv ℝ (fun x ↦ Θ (φ (x, q.2), q.2)) q.1 =
      (fderiv ℝ (fun z ↦ Θ (z, q.2)) (φ (q.1, q.2))).comp (fderiv ℝ (fun x ↦ φ (x, q.2)) q.1)
      from fderiv_comp (g := fun z ↦ Θ (z, q.2)) q.1 hθ hφ]
    exact (hd _ _).comp (h.injective_fderiv q hq)
  injOn := fun q hq q' hq' he ↦ by
    obtain ⟨hφ, hs⟩ := Prod.mk.inj he
    simp only [hs] at hφ
    exact h.injOn hq hq' (Prod.ext (hinj _ hφ) hs)
  mem_iff := fun y s ↦ mem_moveSet_iff.trans
    ⟨fun ⟨y₀, hy, he⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := (h.mem_iff y₀ s).1 hy
      exact ⟨x, hx, he⟩,
    fun ⟨x, hx, he⟩ ↦ ⟨_, (h.mem_iff _ s).2 ⟨x, hx, rfl⟩, he⟩⟩
  contDiff_height := hF'
  isAxisFunction := haxis
  contDiff_shift := hsh
  shift_axis := hsh₀
  last_eq := hlast
  row_eq := hrow

end IsBirthChart

end TangleGeneral.Higher
