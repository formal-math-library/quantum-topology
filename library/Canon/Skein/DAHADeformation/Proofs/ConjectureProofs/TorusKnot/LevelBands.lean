/-
Bands over simple closed curves of a surface between levels of arbitrary profile.
-/
import Canon.Lemmas.Skein.ThreadFamily
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Bands between levels

`ConjectureProofs.DAHA.levelBand γ a` is the band `(s, t) ↦ (γ s, a t)` over a curve `γ` of a
surface. Systems of such bands in which every band is above the next ones have threadings that do
not depend on the profiles `a`.

## Main definitions

* `ConjectureProofs.DAHA.levelBand`, `ConjectureProofs.DAHA.IsLevelSystem`.

## Main results

* `ConjectureProofs.DAHA.isBandFamily_levelBand`, `ConjectureProofs.DAHA.thread_levelBand_eq`.
-/

open Set Skein Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {n : ℕ}

/-- The band `(s, t) ↦ (γ s, a t)`. -/
def levelBand (γ : ℝ → F) (a : ℝ → ℝ) (p : ℝ × ℝ) : F × ℝ := (γ p.1, a p.2)

/-- Smooth increasing profiles of heights, each above the following ones on the strip. -/
structure IsLevelSystem (a : Fin n → ℝ → ℝ) : Prop where
  /-- The profiles are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (a i)
  /-- The profiles increase. -/
  deriv_pos : ∀ i t, 0 < deriv (a i) t
  /-- Each band is above the following ones. -/
  lt : ∀ i j, i < j → ∀ t t', |t| ≤ 1 → |t'| ≤ 1 → a j t' < a i t

/-- A system of simple closed curves of a surface, with period `1`. -/
structure IsCurveSystem (I : ModelWithCorners ℝ E H) (γ : Fin n → ℝ → F) : Prop where
  /-- The curves are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)
  /-- The curves have period `1`. -/
  periodic : ∀ i, Function.Periodic (γ i) 1
  /-- The curves are immersed. -/
  mfderiv_ne_zero : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0
  /-- Each curve is simple. -/
  injective : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k
  /-- The curves lie in the interior. -/
  isInteriorPoint : ∀ i t, I.IsInteriorPoint (γ i t)

variable {γ : Fin n → ℝ → F} {a b : Fin n → ℝ → ℝ}

/-- A level system is swept out by bands, threaded as vertical bands of constant heights in the
same order. -/
theorem exists_vertical_levelBand (hγ : IsCurveSystem I γ) (ha : IsLevelSystem a) :
    ∃ m r : Fin n → ℝ, (∀ i, 0 < r i) ∧ (∀ i j, i < j → m j + r j < m i - r i) ∧
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => levelBand (γ i) (a i)) ∧
      ∀ {R : Type} [CommRing R] [T2Space F] (o : Manifold.Orientation I F) (A : Rˣ)
        (P : Fin n → R[X]),
        threadFamily (thickenedOrientation o) A P (fun i => levelBand (γ i) (a i)) =
          threadFamily (thickenedOrientation o) A P
            (fun i => verticalBand (γ i) (fun _ => m i) (r i)) := by
  have hmono : ∀ i, StrictMono (a i) := fun i => strictMono_of_deriv_pos (ha.deriv_pos i)
  set m : Fin n → ℝ := fun i => (a i 1 + a i (-1)) / 2 with hm
  set r : Fin n → ℝ := fun i => (a i 1 - a i (-1)) / 2 with hr
  have hr0 : ∀ i, 0 < r i := fun i => by
    simp only [hr]
    linarith [hmono i (show (-1 : ℝ) < 1 by norm_num)]
  have hord : ∀ i j, i < j → m j + r j < m i - r i := fun i j hij => by
    have := ha.lt i j hij (-1) 1 (by norm_num) (by norm_num)
    simp only [hm, hr]
    linarith
  have hv : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => m i) (r i) :=
    isBandFamily_verticalBand_const hr0 hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero hγ.injective
      (fun i j hij _ => by
        rcases lt_or_gt_of_ne hij with h | h
        · rw [lt_abs]; left; linarith [hord i j h]
        · rw [lt_abs]; right; linarith [hord j i h]) hγ.isInteriorPoint
  let ψ : Fin n → ℝ × ℝ → ℝ := fun i p => (a i p.2 - m i) / r i
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    (((ha.contDiff i).comp contDiff_snd).sub contDiff_const).div_const _
  have hmem : ∀ i s t, |t| ≤ 1 → |ψ i (s, t)| ≤ 1 := fun i s t ht => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    have e₁ := (hmono i).monotone h₁
    have e₂ := (hmono i).monotone h₂
    rw [abs_div, abs_of_pos (hr0 i), div_le_one (hr0 i), abs_le]
    simp only [hm, hr]
    constructor <;> linarith
  have hder : ∀ i s t, |t| ≤ 1 → 0 < fderiv ℝ (ψ i) (s, t) (0, 1) := fun i s t _ => by
    have h := (((ha.contDiff i).differentiable (by simp) t).hasDerivAt.comp_hasFDerivAt (s, t)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub_const (m i)
    have h' := h.mul_const (r i)⁻¹
    have hf : ψ i = fun p => ((a i ∘ Prod.snd) p - m i) * (r i)⁻¹ :=
      funext fun p => div_eq_mul_inv _ _
    rw [hf, h'.fderiv]
    simpa using mul_pos (inv_pos.2 (hr0 i)) (ha.deriv_pos i t)
  have e : (fun i => levelBand (γ i) (a i)) = fun i p =>
      verticalBand (γ i) (fun _ => m i) (r i) (p.1, ψ i p) := by
    funext i p
    simp [levelBand, verticalBand, ψ, mul_div_cancel₀ _ (hr0 i).ne']
  refine ⟨m, r, hr0, hord, ?_, fun o A P => ?_⟩
  · rw [e]
    exact hv.comp_fibre hψ (fun _ _ _ => rfl) hmem hder
  · rw [e]
    exact thread_comp_fibre _ A hv hψ (fun _ _ _ => rfl) hmem hder P

/-- A level system over simple closed curves is a family of bands. -/
theorem isBandFamily_levelBand (hγ : IsCurveSystem I γ) (ha : IsLevelSystem a) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => levelBand (γ i) (a i) := by
  obtain ⟨m, r, -, -, h, -⟩ := exists_vertical_levelBand hγ ha
  exact h

/-- The threading along a level system does not depend on the profiles. -/
theorem thread_levelBand_eq {R : Type} [CommRing R] [T2Space F] (o : Manifold.Orientation I F)
    (A : Rˣ) (hγ : IsCurveSystem I γ) (ha : IsLevelSystem a) (hb : IsLevelSystem b)
    (P : Fin n → R[X]) :
    threadFamily (thickenedOrientation o) A P (fun i => levelBand (γ i) (a i)) =
      threadFamily (thickenedOrientation o) A P (fun i => levelBand (γ i) (b i)) := by
  obtain ⟨m₀, r₀, hr₀, ho₀, -, e₀⟩ := exists_vertical_levelBand hγ ha
  obtain ⟨m₁, r₁, hr₁, ho₁, -, e₁⟩ := exists_vertical_levelBand hγ hb
  rw [e₀ o A P, e₁ o A P]
  have e := thread_eq_of_family (thickenedOrientation o) A
    (B := fun u i => verticalBand (γ i) (fun _ => (1 - u) * m₀ i + u * m₁ i)
      ((1 - u) * r₀ i + u * r₁ i))
    (fun i => contMDiff_verticalBand_lerp (hγ.contMDiff i) (m₀ i) (m₁ i) (r₀ i) (r₁ i))
    (fun u hu => isBandFamily_verticalBand_lerp hr₀ hr₁ hγ.contMDiff hγ.periodic
      hγ.mfderiv_ne_zero hγ.injective
      (fun i j hij _ => (lt_or_gt_of_ne hij).elim (fun h => Or.inr ⟨ho₀ i j h, ho₁ i j h⟩)
        fun h => Or.inl ⟨ho₀ j i h, ho₁ j i h⟩) hγ.isInteriorPoint hu) P
  simpa using e

end ConjectureProofs.DAHA

end
