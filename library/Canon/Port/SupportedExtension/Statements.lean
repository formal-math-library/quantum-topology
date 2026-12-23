import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Compactly supported families of diffeomorphisms extend from an open piece
-/

open Function
open scoped Manifold ContDiff

universe u

namespace Port

/-- Let `ψ` be a smooth open embedding, with bijective differential, of a nonempty manifold `M`
into a Hausdorff manifold `F`, both possibly with corners, and let `g` be a smooth family, over a
real normed space, of self-maps of `M` that are bijective with bijective differential and are the
identity outside one compact set `C`.  Then a smooth family `Φ` of diffeomorphisms of `F` agrees
with `g` through `ψ`, is the identity when `g` is, and is the identity outside the image of `C`.

The two manifolds are taken in one universe.

Catalogue: qt-thm-w-port-exists-diffeomorph-extend -/
theorem exists_diffeomorph_family_extension
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [Nonempty M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ψ : M → F} (hψo : Topology.IsOpenEmbedding ψ) (hψs : ContMDiff J I ∞ ψ)
    (hψd : ∀ p, Bijective (mfderiv J I ψ p)) {g : P → M → M}
    (hbij : ∀ s, Bijective (g s)) (hd : ∀ s p, Bijective (mfderiv J J (g s) p))
    (hg : ContMDiff (𝓘(ℝ, P).prod J) J ∞ fun q : P × M => g q.1 q.2)
    {C : Set M} (hC : IsCompact C) (hgC : ∀ s, ∀ p ∉ C, g s p = p) :
    ∃ Φ : P → F ≃ₘ^∞⟮I, I⟯ F,
      ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun q : P × F => Φ q.1 q.2) ∧
      (∀ s p, Φ s (ψ p) = ψ (g s p)) ∧
      (∀ s, g s = id → ∀ x, Φ s x = x) ∧
      ∀ s, ∀ x ∉ ψ '' C, Φ s x = x :=
  sorry

end Port
