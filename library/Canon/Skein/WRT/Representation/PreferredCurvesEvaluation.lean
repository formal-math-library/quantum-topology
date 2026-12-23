import Canon.Skein.WRT.Representation

noncomputable section

open Set

namespace Kauffman

open scoped Manifold ContDiff

variable {E₃ H₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [TopologicalSpace H₃] {𝓜 : ModelWithCorners ℝ E₃ H₃}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₃ Y] [IsManifold 𝓜 ∞ Y]
  [SecondCountableTopology Y] [Fact (Module.finrank ℝ E₃ = 3)] {o' : ManifoldOrientation 𝓜 Y}
  {o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {A : ℂˣ} {φ₁ φ₂ : C(Y, ℝ × ℝ × ℝ)}

open scoped Classical in
/-- The evaluation map `ev : K(M) → C^U_{a.e.}` (`K(M)` over `ℚ(A)`), `ℚ(A)`-linear, sending `[L']`
to `γ ↦ ⟨M, L'⟩_γ` (`bhmvInvariant`, square roots `D`): for `M ≅ S³_S` by an orientation-preserving
`h` and `L'` the image of the other components of `L`. Wider than the source: `M` need not be
closed or connected (then no `h` exists and the law is vacuous).
`M` is taken under the standing assumptions of the skein module (smooth, second countable, on a
model of dimension `3`), with `o` a `ManifoldOrientation`, the source working with oriented
three-manifolds (gilmer-masbaum-skein-surface-times-circle, §2, p. 2; Theorem 2, p. 3;
Definition 8).
Orientation-preserving, in `eval_surgery`: `h` is a homeomorphism from the surgered space, which
carries no smooth structure, and is not asked to be smooth. The hypothesis on `h` reads: for every
smooth oriented cube chart `β` of `o₃` lying in the exterior of the surgery link, the continuous
ball `β' = h ∘ β` in `M` is isotopic (`isotopicBalls`) to a smooth oriented cube chart of `o`
(the reading used for embeddings of three-manifolds elsewhere; a convention of this library; no
sentence of the sources quoted settles it). This hypothesis is weaker than asking that `β'`
itself be a chart of the orientation.
See more: gilmer-masbaum-skein-surface-times-circle, §2, unnumbered.
Catalogue: qt-con-evaluation-map-skein-module-to-wrt-invariants. -/
structure EvaluationMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation IM M)
    (D : (p : ℕ) → (u : ℂˣ) → {d : ℂ // d ^ 2 = bhmvDSq p u}) where
  /-- The map `K(M) → C^U_{a.e.}`, additive. -/
  toFun : skeinModule M o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) →+
    SO3Evaluation.AEFunctions
  map_smul : ∀ (R : RatFunc ℚ) x, toFun (R • x) = SO3Evaluation.ratFunc R * toFun x
  eval_surgery : ∀ (L : FramedLink (ℝ × ℝ × ℝ))
    (o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (S : Set L.ι)
    (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ ∧ Λ.intSignature = 0})
    (h : (L.sublink S).surgery ≃ₜ M) (L' : FramedLink M),
    (∀ β ∈ SkeinCube.orientedCharts o₃, ∀ β' : C(SkeinCube, M),
      (∀ x, ∃ y : (L.sublink S).exterior,
        β x = y ∧ β' x = h ↑(Quot.mk (L.sublink S).SurgeryGlue (Sum.inl y))) →
      ∃ β'' ∈ SkeinCube.orientedCharts o, β' ∈ isotopicBalls M β'') →
    L'.ribbon = h '' {z | ∃ y : (L.sublink S).exterior, (y : ℝ × ℝ × ℝ) ∈ (L.sublink Sᶜ).ribbon ∧
      z = ↑(Quot.mk (L.sublink S).SurgeryGlue (Sum.inl y))} →
    ∃ f : SO3Evaluation.points → ℂ, toFun (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L') 1))
      = ↑f ∧ ∀ γ (u : ℂˣ) (hp : Odd (SO3Evaluation.order γ) ∧ 3 ≤ SO3Evaluation.order γ)
        (hA : IsPrimitiveRoot (u : ℂ) (2 * SO3Evaluation.order γ)), (u : ℂ) = γ →
        f γ = L.bhmvInvariant o₃ S Λ (SO3Evaluation.order γ) hp u hA (D _ u)

end Kauffman

namespace FiniteTypeSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓝 : ModelWithCorners ℝ E H) (g : ℕ) (v : ClosedSurface g)
  [ChartedSpace H (FiniteTypeSurface g {v})]

/-- The preferred pants decompositions `P = {a_i, c_i, h_i}`, `Q = {b_i, s_i, e_i}` of `Σ_{g,1}`,
labelled (index `i` is curve `i + 1`), in minimal position; `a_i` meets `b_j` once if `i = j`
and not otherwise; `c_k` (`k ≤ g - 1`) and `h_k` (`k ≤ g - 2`) each bound with `a_1, …, a_{k+1}`
a disc with `k + 1` holes (`diskWithHoles`), increasing in `k`; `h_{g-1}`, `s_{g-1}` are
`c_{g-1}`, `b_g` slid across the puncture (isotopic in `F̄`). The source nests the `c_k` on the
front and the `h_k` on the back; that placement is not enforced. Wider than the source: every
genus is admitted (`g ≤ 1` included), and `e_k`, `s_k` (`k < g - 1`), the front/back placement
and the `P`–`Q` intersection pattern beyond the `a`–`b` duality are unconstrained (Figures 1–2
are drawn).
See more: frohman-kb-structure, proof of Theorem 4.5, §4 (Figures 1–2 and surrounding text).
Catalogue: qt-con-preferred-pants-decompositions-p-and-q-for-a-genus-g-one-pun. -/
structure PreferredPantsPair where
  /-- The pants decomposition `P = {a_i, c_i, h_i}`. -/
  P : PantsDecomposition 𝓝 (FiniteTypeSurface g {v})
  /-- The pants decomposition `Q = {b_i, s_i, e_i}`. -/
  Q : PantsDecomposition 𝓝 (FiniteTypeSurface g {v})
  /-- `a_{i+1}`, `c_{i+1}`, `h_{i+1}` are `inl i`, `inr (inl i)`, `inr (inr i)`. -/
  labelP : P.ι ≃ Fin g ⊕ Fin (g - 1) ⊕ Fin (g - 1)
  /-- `b_{i+1}`, `s_{i+1}`, `e_{i+1}` are `inl i`, `inr (inl i)`, `inr (inr i)`. -/
  labelQ : Q.ι ≃ Fin g ⊕ Fin (g - 1) ⊕ Fin (g - 1)
  minimal : ∀ k l (γ δ : C(Circle, FiniteTypeSurface g {v})),
    SimpleCurveSystem.IsotopicRel ∅ (range (P.toFun k)) (range γ) →
    SimpleCurveSystem.IsotopicRel ∅ (range (Q.toFun l)) (range δ) →
    (range (P.toFun k) ∩ range (Q.toFun l)).encard ≤ (range γ ∩ range δ).encard
  dual : ∀ i j, (range (P.toFun (labelP.symm (.inl i))) ∩
    range (Q.toFun (labelQ.symm (.inl j)))).encard = if i = j then 1 else 0
  /-- `c_{i+1}` and `a_1, …, a_{i+2}` bound a disc with `i + 2` holes, increasing in `i`. -/
  nested_c : ∃ R : Fin (g - 1) → Set (FiniteTypeSurface g {v}), Monotone R ∧ ∀ i,
    Nonempty (R i ≃ₜ diskWithHoles ((i : ℕ) + 2)) ∧
      frontier (R i) = range (P.toFun (labelP.symm (.inr (.inl i)))) ∪
        ⋃ (j : Fin g) (_ : (j : ℕ) < i + 2), range (P.toFun (labelP.symm (.inl j)))
  /-- `h_{i+1}` (`i < g - 2`) and `a_1, …, a_{i+2}` bound a disc with `i + 2` holes, increasing
  in `i`. -/
  nested_h : ∃ R : Fin (g - 1) → Set (FiniteTypeSurface g {v}),
    (∀ i j : Fin (g - 1), i ≤ j → (j : ℕ) < g - 2 → R i ⊆ R j) ∧
    ∀ i : Fin (g - 1), (i : ℕ) < g - 2 → Nonempty (R i ≃ₜ diskWithHoles ((i : ℕ) + 2)) ∧
      frontier (R i) = range (P.toFun (labelP.symm (.inr (.inr i)))) ∪
        ⋃ (j : Fin g) (_ : (j : ℕ) < i + 2), range (P.toFun (labelP.symm (.inl j)))
  slide_h : ∀ k : Fin (g - 1), (k : ℕ) = g - 2 → SimpleCurveSystem.IsotopicRel ∅
    (Subtype.val '' range (P.toFun (labelP.symm (.inr (.inr k)))))
    (Subtype.val '' range (P.toFun (labelP.symm (.inr (.inl k)))))
  slide_s : ∀ k : Fin (g - 1), (k : ℕ) = g - 2 → SimpleCurveSystem.IsotopicRel ∅
    (Subtype.val '' range (Q.toFun (labelQ.symm (.inr (.inl k)))))
    (Subtype.val '' range (Q.toFun (labelQ.symm (.inl ⟨k + 1, by omega⟩))))

/-- The preferred ideal triangulation of `Σ_{g,1}` (`g ≥ 2`): `6g - 3` disjoint embedded open arcs,
both ends at the puncture, whose complement is a union of open discs, each an ideal triangle. The
source numbers the edges handle by handle (top `5`, middle `6` each, bottom `4`); that numbering is
the intended reading of the index, not a law of the type. Wider than the source: any ideal
triangulation of `Σ_{g,1}` with any edge numbering; the drawn triangulation of Figures 3–5 is not
imposed.
See more: frohman-kb-structure, proof of Theorem 4.5, §4 (Figures 3–5 and surrounding text,
equations 4.13–4.14).
Catalogue: qt-con-preferred-ideal-triangulation-of-a-genus-g-one-puncture-surf. -/
structure PreferredIdealTriangulation where
  two_le : 2 ≤ g
  /-- The edges, indexed by `Fin (6g - 3)` (the source's handle order is intended, not imposed). -/
  edge : Fin (6 * g - 3) → C(Ioo (0 : ℝ) 1, FiniteTypeSurface g {v})
  isEmbedding : ∀ k, Topology.IsEmbedding (edge k)
  disjoint : Pairwise fun k l => Disjoint (range (edge k)) (range (edge l))
  tendsto : ∀ k, Filter.Tendsto (fun t => (edge k t : ClosedSurface g))
    (Filter.comap Subtype.val (nhds 0 ⊔ nhds 1)) (nhds v)
  complement : ∀ x ∉ ⋃ k, range (edge k),
    Nonempty (connectedComponentIn (⋃ k, range (edge k))ᶜ x ≃ₜ Metric.ball (0 : ℂ) 1)
  /-- Each complementary component is the injective image of the open 2-simplex under a map on
  the closed simplex minus its vertices sending each open side onto the range of an edge. -/
  triangle : ∀ x ∉ ⋃ k, range (edge k), ∃ (τ : C({y : Fin 3 → ℝ // y ∈ stdSimplex ℝ (Fin 3) ∧
      ∀ j, y j ≠ 1}, FiniteTypeSurface g {v})) (side : Fin 3 → Fin (6 * g - 3)),
    InjOn τ {y | ∀ j, 0 < y.1 j} ∧
      τ '' {y | ∀ j, 0 < y.1 j} = connectedComponentIn (⋃ k, range (edge k))ᶜ x ∧
      ∀ j, τ '' {y | y.1 j = 0} = range (edge (side j))

variable {𝓝 g v} in
/-- The curve named by a label, `∂₁` being the given loop `δ` around the puncture.
See more: frohman-kb-structure, §4, unnumbered (p. 22, prose).
Catalogue: qt-con-block-ordering-of-the-curve-family-p-q-by-handle. -/
def PreferredPantsPair.curve (X : PreferredPantsPair 𝓝 g v)
    (δ : C(Circle, FiniteTypeSurface g {v})) : PQCurve g → C(Circle, FiniteTypeSurface g {v})
  | .a i => X.P.toFun (X.labelP.symm (.inl i))
  | .c i => X.P.toFun (X.labelP.symm (.inr (.inl i)))
  | .h i => X.P.toFun (X.labelP.symm (.inr (.inr i)))
  | .b i => X.Q.toFun (X.labelQ.symm (.inl i))
  | .s i => X.Q.toFun (X.labelQ.symm (.inr (.inl i)))
  | .e i => X.Q.toFun (X.labelQ.symm (.inr (.inr i)))
  | .boundary => δ

variable {𝓝 g v} in
/-- The change-of-basis matrix (4.15): row `r` is the curve `blockOrder` names at `r`, column `k`
the edge `k`, the entry the intersection number (`⊤ ↦ 0`); `δ` is `∂₁`, bounding a punctured disc.
Wider than the source: `X` and `T` are independent, not drawn together as in (4.13).
See more: frohman-kb-structure, Equation (4.15).
Catalogue: qt-con-change-of-basis-matrix-for-the-curve-family-p-q-1. -/
def PreferredPantsPair.changeOfBasisMatrix (X : PreferredPantsPair 𝓝 g v)
    (T : PreferredIdealTriangulation g v) (δ : C(Circle, FiniteTypeSurface g {v}))
    (_hδ : ∃ A : C(Circle × Ico (0 : ℝ) 1, FiniteTypeSurface g {v}),
      Topology.IsClosedEmbedding A ∧ ∀ θ, A (θ, 0) = δ θ) :
    Matrix (Fin (blockOrder g T.two_le).length) (Fin (6 * g - 3)) ℤ :=
  fun r k => (curveArcIntersection (X.curve δ ((blockOrder g T.two_le).get r)) (T.edge k)).toNat

end FiniteTypeSurface
