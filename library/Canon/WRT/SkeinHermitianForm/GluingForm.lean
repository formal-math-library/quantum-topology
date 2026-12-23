/-
The Hermitian form of the SO(3) theory by gluing a handlebody to its mirror image.
-/
import Canon.WRT.SkeinHermitianForm.Double
import Canon.WRT.SkeinHermitianForm.SurgeryValue

/-!
# The Hermitian form by gluing

In the `SO(3)` theory the space of a closed surface carries the Hermitian form that pairs two
3-manifolds `N₁`, `N₂` with this boundary to the invariant of the closed manifold `N₁ ∪ -N₂`.  For
the surface `Σ` of a Heegaard splitting `S³ = H ∪_Σ H'` the space is spanned by the vectors `[L]` of
the handlebody `H` with a framed link `L` in it, and so the form is

`⟨[L₁], [L₂]⟩ = τ(H ∪_Σ -H, L₁ ∪ L̄₂)`,

where `L̄₂` is the link `L₂` in the reversed copy `-H` of the handlebody.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.IsGluingForm s p A D B`: the form `B` on `WRT.BHMVSpace s ℂ A`
  is this form, for the invariant `τ` with the global dimension `D`.
-/

open scoped Manifold ContDiff
open BordismB Metric Skein WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The form `B` on the space of the genus `g` Heegaard splitting `S³ = H ∪_Σ H'`, the skein module
of `H` modulo the kernel of its pairing with the skein module of `H'`, is the **Hermitian form by
gluing** of the `SO(3)` theory of odd index `p ≥ 3` at the primitive `2p`-th root of unity `A`: it
is linear in the first variable, conjugate-linear in the second, and

`⟨[L₁], [L₂]⟩ = τ(H ∪_Σ -H, L₁ ∪ L̄₂)`

for all framed links `L₁` and `L₂` in `H`, where `L̄₂` is the link `L₂` in the reversed copy `-H` of
the handlebody.  The invariant `τ` is the one with the global dimension `D`, so that `τ(S³) = 1 / D`
(`ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue`).

See more: gmw-integral-bases-tqft p.10
See more: gmw-integral-bases-tqft p.8
See more: larsen-wang-density-so-3 p.16
Convention: `⟨ , ⟩` of the first source, not its multiple `( , )`, given on the handlebodies with links, which span; there `D = 1 / η`, in the third `D > 0`; `B` equals each value of the relation `τ`; no form for `p`, `A`, `D` outside the theory; no weights or Lagrangians, as the double of `H` has weight `0`. -/
def IsGluingForm (s : HeegaardSplitting oF g) (p : ℕ) (A : ℂˣ) (D : ℂ)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  IsGlobalDimension p A D ∧ ∀ (N : ClosedOrientedManifold 3)
    (i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier), IsHandlebodyDouble s N i₁ i₂ →
      ∀ (L₁ L₂ : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡 3) N.carrier) (z : ℂ),
        (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
            i₂ '' (Subtype.val '' (L₂ : Set s.lower)) →
          IsSurgeryValue p A D N.carrier N.orientation K z →
            B (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂) = z

end ComparisonTheorems.SkeinHermitianForm
