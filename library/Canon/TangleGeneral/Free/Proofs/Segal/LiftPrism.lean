import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.TangleGeneral.Free.Proofs.Segal.Extension

/-!
# Lifting paths of families along the last interval

Over the simplex which contains a prism, a family of members with one interval in a direction is
followed by a family whose restriction to its last interval it is, from a start with normal
intervals over an end of the prism: the start is made constant along the prism and then moved
along the given family near the last interval.

## Main results

* `TangleGeneral.Segal.exists_lift_prism`: **the lift at normal intervals.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K₀ : Fin (k + n) → ℕ}

/-- **A path in the level with one interval in a direction lifts from a prescribed start.** -/
theorem exists_lift_prism (i : Fin (k + n))
    (g : ∀ j, Fin (K₀ j + 1) →o Fin (K j + 1))
    (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x)
    (hi : K₀ i = 0) (hlast : ∀ x, g i x = Fin.last (K i)) {l : ℕ}
    {M : Canon.TopologicalSimplex l → TangMember π K}
    {Q : Canon.TopologicalSimplex (2 * l + 1) → TangMember π K₀}
    (hM : IsTangFamily M) (hQ : IsTangFamily Q)
    (hMn : ∀ s, IsNormalAt i (Fin.last (K i)) (M s).base) (hQn : ∀ s, IsNormalAt i 0 (Q s).base)
    (hMQ : ∀ s, (labelModel π).select g (M s) = Q (Canon.TopologicalSimplex.map
      (Canon.prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) s)) :
    ∃ M' : Canon.TopologicalSimplex (2 * l + 1) → TangMember π K, IsTangFamily M' ∧
      (∀ s, M' (Canon.TopologicalSimplex.map
        (Canon.prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0)) s) = narrow 1 (M s)) ∧
      ∀ {a : SimplexCategory} (θ : a ⟶ ⦋l⦌) (e : a ⟶ ⦋1⦌) (r : Canon.TopologicalSimplex a.len),
        (labelModel π).select g (M' (Canon.TopologicalSimplex.map (Canon.prismJoin θ e) r)) =
          narrow 1 (Q (Canon.TopologicalSimplex.map (Canon.prismJoin θ e) r)) := by
  -- the start is extended constantly along the prism
  let fst := Canon.TopologicalSimplex.prismFst l
  let start := Canon.TopologicalSimplex.map
    (Canon.prismJoin (𝟙 ⦋l⦌) (SimplexCategory.const ⦋l⦌ ⦋1⦌ 0))
  obtain ⟨M', hM', hrestr, hkeep⟩ := exists_extension i g hg hi hlast hQ (hM.comp fst) hQn
    (fun s ↦ hMn (fst s)) (start.comp fst) (ContinuousMap.id _) fun s ↦ hMQ (fst s)
  refine ⟨M', hM', fun s ↦ ?_, fun θ e r ↦ hrestr _⟩
  have hs : fst (start s) = s := by
    rw [show start s = Canon.TopologicalSimplex.prismMap l (s, 0) from
      (Canon.TopologicalSimplex.prismMap_end s 0 0 (by simp)).symm]
    exact Canon.TopologicalSimplex.prismFst_prismMap (s, 0)
  exact (hkeep (start s) (congrArg start hs)).trans (congrArg (fun x ↦ narrow 1 (M x)) hs)

end TangleGeneral.Segal

end
