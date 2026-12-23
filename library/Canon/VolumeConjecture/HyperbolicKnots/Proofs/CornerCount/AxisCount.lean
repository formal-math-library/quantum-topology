import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.Count
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.EdgePoints
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.Bound

/-!
# The volume of octahedra cut along an axis

Let ideal tetrahedra be glued by the group of an oriented hyperbolic manifold of finite volume such
that each has two vertices in one cusp and two outside, and the triangles at the edge between the
latter are glued by the identity.  If the sum over the corners at the cusp is a unit, then the
tetrahedra have the volume of the manifold up to sign, and every representation of the group gives
them at most this volume.

## Main definitions and results

* `KashaevVolumeConjecture.CornerCount.HasMaximalVolume`
* `KashaevVolumeConjecture.CornerCount.hasMaximalVolume_of_axis`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.CompleteStructure MeasureTheory FurtherNotions.IdealDegree
  FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.CornerCount

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {ι : Type} [Fintype ι]

/-- Signed ideal tetrahedra that have the volume of the manifold up to sign, and at most this volume
after every map of the points at infinity that carries the group to fractional linear maps. -/
structure HasMaximalVolume (hΓ : S.IsOriented) (ε : ι → ℤ) (x : ι → Fin 4 → OnePoint ℂ) : Prop where
  /-- The volume of the tetrahedra. -/
  abs_eq : |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))| = S.volume.toReal
  /-- The volume of their images. -/
  abs_le (φ : OnePoint ℂ → OnePoint ℂ) :
    letI := infinityAction hΓ
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
      |blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t))| ≤ S.volume.toReal

/-- **Octahedra cut along axes with a unit as sum over the corners at one cusp** have the volume of
the manifold up to sign. -/
theorem hasMaximalVolume_of_axis (hΓ : S.IsOriented) (hvol : S.volume ≠ ⊤)
    (h : S.IsCuspCoordinates m l g a b) {F : OnePoint ℂ} (hF : IsParabolicFixedPoint S.Γ F)
    {β κ : S.Γ} {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} :
    letI := infinityAction hΓ
    MulAction.stabilizer S.Γ F = Subgroup.closure {β, κ} →
    (∀ t, ∀ δ : S.Γ, δ • F ≠ x t 0 ∧ δ • F ≠ x t 1) →
    (∀ t, ∃ γ δ : S.Γ, γ • F = x t 2 ∧ δ • F = x t 3 ∧ γ • F ≠ δ • F) →
    (∀ q : OnePoint ℂ → ℤ × ℤ, IsTranslated S.Γ F q →
      (∀ y, y ≠ F → q (β • y) = q y + (1, 0) ∧ q (κ • y) = q y + (0, 1)) →
      IsUnit (∑ t, ε t * cornerSum S.Γ F q (x t))) →
    (∀ f, ∃ γ : S.Γ, (2 ≤ f.2 → γ = 1) ∧
      ∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) →
    HasMaximalVolume hΓ ε x := by
  let _ := infinityAction hΓ
  intro hst h01 h23 hunit hglue
  have hpar : ∀ γ : S.Γ, IsParabolicFixedPoint S.Γ (γ • F) := fun γ =>
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) hF
  obtain ⟨y, hy⟩ := exists_edgePoints_of_axis hΓ h (x := x) (fun t i j hij hj => by
    obtain ⟨γ, δ, hγ, hδ, hne⟩ := h23 t
    have h0 := h01 t
    fin_cases j
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · refine ⟨hγ ▸ hpar γ, ?_⟩
      fin_cases i
      · exact hγ ▸ ((h0 γ).1).symm
      · exact hγ ▸ ((h0 γ).2).symm
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
    · refine ⟨hδ ▸ hpar δ, ?_⟩
      fin_cases i
      · exact hδ ▸ ((h0 δ).1).symm
      · exact hδ ▸ ((h0 δ).2).symm
      · exact fun e => hne (hγ.trans (e.trans hδ.symm))
      · exact absurd hij (by decide)) hglue
  obtain ⟨c, hc, hcount, hD⟩ := exists_isUnit_ae_sum_signedCount_eq hΓ h hF hpair hsign hst hunit hy
  have hc1 : |(c : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 hc, Int.cast_one]
  refine ⟨by rw [hD, abs_mul, hc1, one_mul, abs_of_nonneg ENNReal.toReal_nonneg], fun φ hφ => ?_⟩
  simpa only [hc1, one_mul] using
    RepresentationVolume.abs_blochWignerHom_sum_le hΓ h hvol hpair hsign hcount hφ hy

end KashaevVolumeConjecture.CornerCount

end
