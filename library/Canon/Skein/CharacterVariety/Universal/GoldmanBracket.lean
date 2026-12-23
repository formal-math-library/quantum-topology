import Canon.Skein.CharacterVariety.Universal

noncomputable section

open Classical Set unitInterval
open scoped MatrixGroups Manifold TensorProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

namespace Skein

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

local notation "𝚺" g:max => Canon.Skein.FiniteTypeSurface.Carrier ⟨g, ∅⟩

/-- The Goldman Poisson bracket on `ℂ[X(π₁ Σ_g)]`, `Σ_g` the closed oriented surface of genus `g`
(polygon model), read on `ℂ[X(SurfaceGroup g)]` through `φ : π₁(Σ_g, x₀) ≃ SurfaceGroup g`: a
Poisson bracket with Goldman's formula
`{t_α, t_β} = Σ_{α(s) = β(t)} ε(s, t) (t_{α_s β_t} - ½ t_α t_β)` on every transverse pair of
closed curves. The `t_α` generate the ring, so for each `φ` there is
at most one such bracket (existence is Goldman's theorem).
See more: przytycki-sikora, p.33, prose.
Catalogue: qt-def-goldman-poisson-bracket. -/
structure GoldmanBracket (g : ℕ) {x₀ : 𝚺 g} (φ : FundamentalGroup (𝚺 g) x₀ ≃* SurfaceGroup g) where
  /-- The bracket `{x, y}`, `ℂ`-bilinear. -/
  bracket : ReducedCharacterRing ℂ 2 (SurfaceGroup g) →ₗ[ℂ]
    ReducedCharacterRing ℂ 2 (SurfaceGroup g) →ₗ[ℂ] ReducedCharacterRing ℂ 2 (SurfaceGroup g)
  /-- Antisymmetry: `{x, y} = -{y, x}`. -/
  antisymm : ∀ x y, bracket x y = -bracket y x
  /-- Leibniz rule: `{x, ·}` is a derivation. -/
  leibniz : ∀ x y z, bracket x (y * z) = bracket x y * z + y * bracket x z
  /-- Jacobi identity, in derivation form. -/
  jacobi : ∀ x y z, bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)
  /-- Goldman's formula for a transverse pair `α, β` of closed curves, `ε` the crossing sign. -/
  goldman : ∀ (α β : C(Circle, 𝚺 g)) (h : Canon.Skein.IsTransversePair α β),
    bracket (goldmanTrace φ (Canon.Skein.loopPath α)) (goldmanTrace φ (Canon.Skein.loopPath β)) =
      ∑ p ∈ h.1.toFinset, ((Canon.Skein.crossingSign α β p.1 p.2 : SignType) : ℤ) •
        (goldmanCrossingTrace φ α β p.1 p.2 - (2⁻¹ : ℂ) •
          (goldmanTrace φ (Canon.Skein.loopPath α) * goldmanTrace φ (Canon.Skein.loopPath β)))

end Skein
