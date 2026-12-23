import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UpsideDown
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnitaryColours

/-!
# The invariant of a manifold with the opposite orientation

For a unitary modular category with positive dimensions the Reshetikhin–Turaev values of the
manifold with the opposite orientation are the conjugates of those of the manifold.
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped Manifold ContDiff

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C]

/-- The conjugate of a value at a manifold is a value at the manifold with the opposite
orientation: a diagram of a presentation, upside down, presents it. -/
theorem IsReshetikhinTuraevValue.conj_neg [IsModularCategory ℂ C]
    [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Finite (SimpleClass C)]
    (hpos : HasPositiveDimensions C) (hU : IsUnitary C) {D : ℂ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {x : ℂ} (h : IsReshetikhinTuraevValue ℂ C D o x) :
    IsReshetikhinTuraevValue ℂ C D (-o) (conj x) := by
  obtain ⟨hD, L, m, d, hd, hL, hdL, rfl⟩ := h
  obtain ⟨hd', L', hL', hdL', hp, hn⟩ := hd.exists_presentation_upsideDown hL hdL
  exact ⟨hD, L', m, d.upsideDown, hd', hL', hdL',
    (hpos.reshetikhinTuraevFormula_upsideDown hU hD hp hn d hd hd').symm⟩

end Canon
