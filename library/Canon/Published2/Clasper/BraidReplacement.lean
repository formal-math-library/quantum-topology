/-
The replacement of parallel strands of a link by a pure braid.
-/
import Canon.Clasper.PureBraid

/-!
# The replacement of parallel strands by a pure braid

Stanford compares two links that differ in a cylinder only: one of them runs through the cylinder
in parallel strands, the other one in a pure braid.  This file holds the relation between the links
as they stand; `Clasper.Link.IsRelatedByBraid` is the same relation up to ambient isotopy.

## Main definitions

* `Published2.Clasper.ReplacesStrands o γ γ' b`: the link `γ'` is the link `γ` with parallel
  strands replaced by the pure braid `b`.
-/

namespace Published2.Clasper

open _root_.Clasper
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

/-- In the manifold `M` with the orientation `o`, the links `γ` and `γ'` are related by the pure
braid `b` on `n` strands as they stand: a cylinder, embedded with its orientation, meets `γ` in `n`
parallel strands and `γ'` in a braid of the class `b`, and outside the cylinder the two links are
equal.

See more: habiro-claspers p.43
Convention: the source leaves implicit that the links are equal outside the cylinder; here they are so component by component, with their orientations, up to changes of parameter. -/
def ReplacesStrands (o : Manifold.Orientation I M) (γ γ' : Link I M P c) {n : ℕ}
    (b : Braid.PureBraidGroup n) : Prop :=
  ∃ i : EuclideanSpace ℝ (Fin 3) → M,
    ContMDiff (𝓡 3) I ∞ i ∧ (Manifold.Orientation.euclidean 3).Preserves o i ∧
    Set.InjOn i (Braid.braidBox n) ∧
    Braid.braidBox n ∩ i ⁻¹' γ.carrier = Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) ∧
    Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) (Braid.braidBox n ∩ i ⁻¹' γ'.carrier) ∧
    (∀ j, ∃ φ : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval, φ 0 = 0 ∧
      ∀ t, γ'.arc j t = γ.arc j (φ t) ∨
        γ'.arc j t ∈ i '' Braid.braidBox n ∧ γ.arc j (φ t) ∈ i '' Braid.braidBox n) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      ∀ s, γ'.toFun j s = γ.toFun j (φ s) ∨
        γ'.toFun j s ∈ i '' Braid.braidBox n ∧ γ.toFun j (φ s) ∈ i '' Braid.braidBox n

end Published2.Clasper
