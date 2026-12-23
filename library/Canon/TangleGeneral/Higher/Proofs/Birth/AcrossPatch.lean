import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossNear
import Canon.TangleGeneral.Higher.Proofs.Birth.ChartTangle

/-!
# Patches of the contracted points

Near each of its points the set contracted across the axis is a patch of sheets, the points at
the scales of one chart of the family, with continuous coordinates also where the scale is `0`.

## Main results

* `TangleGeneral.Higher.IsAcrossRoom.exists_isSheetPatch`: the patches.
-/

open Set Filter HigherBord Function
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

namespace IsAcrossRoom

variable {J : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
  (hroom : IsAcrossRoom p σ J) (hn : 1 ≤ n)
include hroom hn

variable (hT : ContDiff ℝ ∞ T) (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
include hT hT01

/-- **The patches**: near each of its points the contracted set is the points at the scales of
one chart of a part of the family, with continuous coordinates. -/
theorem exists_isSheetPatch {z : Total 0 (k + (n + 1)) l} (hz : z ∈ acrossSet p σ.M T J) :
    ∃ (W : Set (Ambient 0 (k + (n + 1)) l)) (M : Set (Total 0 (k + (n + 1)) l))
      (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ)
      (coord : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → Fin (n + 1) → ℝ),
      z.toAmbient ∈ W ∧ M ⊆ σ.M ∧ IsBirthChart p M dom φ F sh ∧
        IsSheetPatch (acrossSet p σ.M T J) W (acrossDom p dom T)
          (fun q ↦ acrossPath p φ F (T q.2) q) coord := by
  obtain ⟨Q, hQ, hQJ, hQc⟩ := exists_compact_nhds_subset
    ((isOpen_boxes J).mem_nhds (acrossSet_subset_box hz))
  obtain ⟨N, hN, M, dom, φ, F, sh, hM, h, hD, hiff⟩ :=
    hroom.exists_chart_near hn hT.continuous hT01 z.2.2 hQc hQJ
  set D := {q : (Fin (n + 1) → ℝ) × ExtSimplex l | q.2 ∈ N ∧
    (q.1, q.2.1) ∈ acrossDom p dom T ∧ (acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2) ∈ Q}
  let π : (Fin (n + 1) → ℝ) × ExtSimplex l → (Fin (k + (n + 1)) → ℝ) × ExtSimplex l :=
    fun q ↦ (acrossPath p φ F (T q.2.1) (q.1, q.2.1), q.2)
  have hinj : InjOn π D := fun q hq q' hq' he ↦ by
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    obtain ⟨x', s'⟩ := q'
    obtain rfl : q.2 = s' := he₂
    exact Prod.ext (h.eq_of_acrossPath_eq hn hq.2.1 hq'.2.1 he₁) rfl
  have hπ : ContinuousOn π D :=
    (h.contDiffOn_acrossPath.continuousOn.comp
      ((continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk
        (hT.continuous.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn)
      fun q hq ↦ hq.2.1).prodMk continuousOn_snd
  have : Nonempty ((Fin (n + 1) → ℝ) × ExtSimplex l) := ⟨(0, z.2.2)⟩
  have hleft : LeftInvOn (invFunOn π D) π D := hinj.leftInvOn_invFunOn
  have hinv : ContinuousOn (invFunOn π D) (π '' D) := continuousOn_iff_isClosed.2 fun t ht ↦ by
    refine ⟨π '' (D ∩ t),
      ((hD.inter_right ht).image_of_continuousOn (hπ.mono inter_subset_left)).isClosed, ?_⟩
    ext e
    constructor
    · rintro ⟨het, q, hq, rfl⟩
      refine ⟨⟨q, ⟨hq, ?_⟩, rfl⟩, q, hq, rfl⟩
      have : invFunOn π D (π q) ∈ t := het
      rwa [hleft hq] at this
    · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, he⟩
      exact ⟨show invFunOn π D (π q) ∈ t from (hleft hq).symm ▸ hqt, he⟩
  let W : Set (Ambient 0 (k + (n + 1)) l) :=
    (fun e ↦ ((e.2.1, toSimplex e.2.2) : _ × ExtSimplex l)) ⁻¹' (interior Q ∩ univ ×ˢ interior N)
  have hW : IsOpen W := (isOpen_interior.inter (isOpen_univ.prod isOpen_interior)).preimage
    (continuous_snd.fst.prodMk (continuous_toSimplex.comp continuous_snd.snd))
  have hWQ : ∀ (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l),
      ((0 : Fin 0 → ℝ), y, s.1) ∈ W → (y, s) ∈ Q ∧ s ∈ N := fun y s hy ↦ by
    simp only [W, mem_preimage, toSimplex_val] at hy
    exact ⟨interior_subset hy.1, interior_subset hy.2.2⟩
  let M₁ : Set (Total 0 (k + (n + 1)) l) := {y | ∃ x, (x, y.2.2.1) ∈ acrossDom p dom T ∧
    acrossPath p φ F (T y.2.2.1) (x, y.2.2.1) = y.2.1}
  have hM₁ := h.across hn (M' := M₁) hT fun y s ↦ Iff.rfl
  refine ⟨W, M, dom, φ, F, sh, fun q ↦ (invFunOn π D q).1, ?_, hM, h,
    hM₁.isSheetPatch hW (fun y hy ↦ ?_) (fun τ s hτ hy ↦ ?_) ?_⟩
  · show (z.2.1, toSimplex z.2.2.1) ∈ interior Q ∩ univ ×ˢ interior N
    rw [toSimplex_val]
    exact ⟨mem_interior_iff_mem_nhds.2 hQ, trivial, mem_interior_iff_mem_nhds.2 hN⟩
  · obtain ⟨e, y, s⟩ := y
    obtain rfl : e = 0 := Subsingleton.elim _ _
    obtain ⟨hyQ, hsN⟩ := hWQ y s hy
    exact hiff ((0 : Fin 0 → ℝ), y, s) hsN hyQ
  · obtain ⟨hyQ, hsN⟩ := hWQ _ s hy
    exact congrArg Prod.fst (hleft (x := (τ, s)) ⟨hsN, hτ, hyQ⟩)
  · refine continuous_fst.comp_continuousOn (hinv.mono fun q hq ↦ ?_)
    obtain ⟨hy, τ, hτ, hqe⟩ := hq
    obtain ⟨hyQ, hsN⟩ := hWQ _ _ hy
    exact ⟨(τ, q.2), ⟨hsN, hτ, show (acrossPath p φ F _ _, q.2) ∈ Q from hqe ▸ hyQ⟩,
      Prod.ext hqe.symm rfl⟩

end IsAcrossRoom

end TangleGeneral.Higher
