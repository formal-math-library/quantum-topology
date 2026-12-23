import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Port.SupportedExtension.Statements

/-!
# Compactly supported families of diffeomorphisms extend from an open piece: proof
-/

open Function
open scoped Manifold ContDiff

universe u

namespace Port

/-- A compactly supported smooth family of diffeomorphisms of an open piece extends by the
identity.

Route: `Manifold.exists_diffeomorph_family_extend`; finite dimension enters only as completeness
of the models. -/
theorem exists_diffeomorph_family_extension_proved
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
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  Manifold.exists_diffeomorph_family_extend hψo hψs hψd hg hbij hd hC hgC

end Port
