/-
Homotopy of curve diagrams on a marked surface.
-/
import Canon.Skein.Diagram.Curve

/-!
# Homotopy of diagrams

A curve diagram on a marked surface `(S, M)` is an immersion of a compact 1-manifold `C`, given
by its components: arcs parametrised by `[0, 1]` and loops parametrised by maps of period `1`.
Two diagrams are homotopic when one can be joined to the other by a path in the space of the
continuous maps of pairs `(C, ∂C) → (S, M)` whose interior points avoid the marked points.

* `CurveDiagram.IsMapOfPairs M f` : the family `f` of maps, one for each arc and each loop, is
  a continuous map of pairs `(C, ∂C) → (S, M)` that carries no interior point to a marked point.
* `CurveDiagram.HomotopicDiagrams D₁ D₂` : the diagrams `D₁` and `D₂` are homotopic, `D₁ ∼ D₂`.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- The family `f` of maps into the surface `S`, one for each of `nA` arcs, parametrised by
`[0, 1]`, and each of `nL` loops, parametrised by the real line with period `1`, is a continuous
map of pairs from the 1-manifold `C` made of these arcs and loops, with its boundary `∂C`, to
`S` with its set `P` of marked points, which carries the interior of `C` into the complement of
`P`: every map is continuous on its domain, the maps of the loops have period `1`, the two ends
of every arc go to marked points, and no interior point goes to a marked point. -/
def IsMapOfPairs (P : Finset S) {nA nL : ℕ} (f : Fin nA ⊕ Fin nL → ℝ → S) : Prop :=
  (∀ c, ContinuousOn (f c) (dom c)) ∧ (∀ j, Function.Periodic (f (.inr j)) 1) ∧
    (∀ i, f (.inl i) 0 ∈ P ∧ f (.inl i) 1 ∈ P) ∧ ∀ c, ∀ s ∈ openDom c, f c s ∉ P

/-- Homotopy of diagrams on a marked surface: the diagrams `D₁` and `D₂` are homotopic,
`D₁ ∼ D₂`, when `D₁` can be joined to `D₂` by a path in the space of the continuous maps of
pairs from the 1-manifold of `D₁`, with its boundary, to the surface, with its marked points,
whose interior points never meet a marked point. The path is a family `F t`, `t ∈ [0, 1]`, of
such maps, continuous in `t` and the parameter of each component together, which starts at `D₁`
and ends at `D₂` read on the components of `D₁`: at a reparametrisation of `D₂`, in the sense of
`CurveDiagram.IsReparam`. Along the path the maps need not be immersions and may cross
themselves in any way.

See more: thurston-positive-basis-skein p.2 -/
def HomotopicDiagrams (D₁ D₂ : CurveDiagram I S P) : Prop :=
  ∃ F : ℝ → Fin D₁.nA ⊕ Fin D₁.nL → ℝ → S,
    (∀ c, ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 c q.2) (Icc 0 1 ×ˢ dom c)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsMapOfPairs P (F t)) ∧
        (∀ c, ∀ s ∈ dom c, F 0 c s = D₁.path c s) ∧ D₁.IsReparam (F 1) D₂

end CurveDiagram
