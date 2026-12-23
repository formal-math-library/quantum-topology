/-
Homomorphisms of surface groups which respect a cut into planar models.
-/
import Canon.Surface.CutPlanarModel
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Homomorphisms of surface groups which respect planar models

## Main statements

* `Port.PlanarModel.exists_matched`: a homomorphism of fundamental groups which respects the
  complements of the cores and the sides of the annuli is induced, in suitable planar models, by a
  move of the punctured plane.
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

namespace Port.PlanarModel

/-- **Realisation by a plane move**: a homomorphism `θ` of surface groups which sends loops off the
cores to loops off the cores and each tied boundary loop of a side to the power `η = ±1` of the
corresponding one is, for some planar model `M'` with the given ends and some paths off the cores
to the base points, the action of a plane move fixing every puncture.  The senses of the sides in
`M'` are those in `M` times `η`.

Catalogue: qt-thm-w-port-exists-matched -/
theorem exists_matched {S S' : Type*}
    [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace S'] [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    [IsManifold (𝓡 2) ∞ S']
    {g n : ℕ} {e : Fin g → Circle × ℝ → S} {e' : Fin g → Circle × ℝ → S'}
    (he : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (Surface.coreComplement e))
    (he' : ∀ i, Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i)))
    (hc' : IsConnected (Surface.coreComplement e'))
    (M : Surface.PlanarModel (𝓡 2) e n) (M₀ : Surface.PlanarModel (𝓡 2) e' n)
    (hends : M₀.endEquiv = M.endEquiv)
    {x : S} {x' : S'} (hx : x ∈ Surface.coreComplement e)
    (hx' : x' ∈ Surface.coreComplement e')
    (θ : FundamentalGroup S x →* FundamentalGroup S' x')
    (hloops : ∀ p : Path x x, (∀ t, p t ∈ Surface.coreComplement e) →
      ∃ p' : Path x' x', (∀ t, p' t ∈ Surface.coreComplement e') ∧
        θ (fromPath (Path.Homotopic.Quotient.mk p)) = fromPath (Path.Homotopic.Quotient.mk p'))
    {η : Fin g × Bool → ℤˣ}
    (hsides : ∀ k : Fin g × Bool,
      ∃ (r : Path x (e k.1 (1, bif k.2 then 1 else -1)))
        (r' : Path x' (e' k.1 (1, bif k.2 then 1 else -1))),
        (∀ t, r t ∈ Surface.coreComplement e) ∧ (∀ t, r' t ∈ Surface.coreComplement e') ∧
        θ (fundamentalGroupMulEquivOfPath r.symm (fromPath (Path.Homotopic.Quotient.mk
            (Surface.sideLoop (he k.1).contMDiff.continuous k.2)))) =
          fundamentalGroupMulEquivOfPath r'.symm (fromPath (Path.Homotopic.Quotient.mk
            (Surface.sideLoop (he' k.1).contMDiff.continuous k.2))) ^ (η k : ℤ)) :
    ∃ (M' : Surface.PlanarModel (𝓡 2) e' n) (h : Surface.PlaneMove n)
      (u : Path (M.chart (-Complex.I)) x) (u' : Path (M'.chart (-Complex.I)) x'),
      M'.endEquiv = M.endEquiv ∧ (∀ k, M'.sign k = η k * M.sign k) ∧
      (∀ j, h.perm j = j ∧ h.rotation j = 1) ∧
      (∀ t, u t ∈ Surface.coreComplement e) ∧ (∀ t, u' t ∈ Surface.coreComplement e') ∧
      ∀ c, θ (fundamentalGroupMulEquivOfPath u (M.comparisonHom c)) =
        fundamentalGroupMulEquivOfPath u' (M'.comparisonHom (h.hom c)) := by
  sorry

end Port.PlanarModel
