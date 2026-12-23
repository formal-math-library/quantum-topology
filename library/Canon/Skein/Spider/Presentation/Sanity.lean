import Canon.Skein.Spider.Presentation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open Set Metric LabeledManifoldGraph LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff Real

namespace Kuperberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Duality: `V₋ ≅ V₊*`, the A2 label involution `τ = Neg.neg` carries `V₊` to `V₋`.
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem vMinus_eq_neg_vPlus : vMinus = -vPlus := by
  rfl

/-- `V₂` is the double-edge label: the double end of a B2 vertex carries `vTwo`.
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem exists_label_vTwo_of_isB2Vertex {D : WithCrossings I M (id : ℕ → ℕ)} {v : M}
    (h : D.IsB2Vertex v) : ∃ p, D.endPt p = v ∧ D.label (.inl p.1) p.2 = vTwo := by
  have : 0 < Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} := by
    rw [h.2]; exact one_pos
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨p, hp⟩

section B2

variable [Fact (Module.finrank ℝ E = 2)] {B : Set M} {β : M → ℕ}

/-- At `q = 1` a circle labeled `V₁` is `-4` in the B2 web space (`dim V₁ = 4`, with the
symplectic sign).
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem b2_mk_circle_vOne {φ : ℂ → M} {D D' : Subtype (IsB2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 vOne)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : B2WebSpace I ℤ 1 B β) =
      (-4 : ℤ) • Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  refine Submodule.subset_span
    (Or.inr (Or.inl (Or.inl (Or.inl ⟨φ, D, D', vOne, hφ, h, hD, hl, hD', ?_⟩))))
  norm_num [vOne]

/-- At `q = 1` a circle labeled `V₂` is `5` in the B2 web space (`dim V₂ = 5 > 4`).
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem b2_mk_circle_vTwo {φ : ℂ → M} {D D' : Subtype (IsB2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 vTwo)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : B2WebSpace I ℤ 1 B β) =
      (5 : ℤ) • Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  refine Submodule.subset_span
    (Or.inr (Or.inl (Or.inl (Or.inl ⟨φ, D, D', vTwo, hφ, h, hD, hl, hD', ?_⟩))))
  norm_num [vTwo]

variable {R : Type*} [Ring R] {q : Rˣ}

/-- The tetravalent vertex is the difference `X = W - A` of the double-edge web and the arcs
pairing the legs as it does.
Catalogue: qt-con-tetravalent-vertex-of-the-b2-spider. -/
theorem mk_tetravalent {φ : ℂ → M} {W X A : Subtype (IsB2ExtWeb (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (hX : AgreeOffDisc φ W.1 X.1)
    (hA : AgreeOffDisc φ W.1 A.1) (hW : IsBlob φ W.1 2 0 4)
    (hWl : LabelOn (φ '' sphere 0 1) W.1 1)
    (hWv : ∀ v ∈ W.1.V ∩ φ '' closedBall 0 1, IsB2Vertex W.1 v) (hXb : IsBlob φ X.1 1 0 4)
    (hXl : LabelOn (φ '' closedBall 0 1) X.1 1) (hAa : IsArcs φ A.1)
    (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (A.1.RimJoined φ y z ↔ W.1.VertexPaired φ y z)) :
    (Submodule.Quotient.mk (.single X 1) : B2TetravalentWebSpace I R q B β) =
      Submodule.Quotient.mk (.single W 1) - Submodule.Quotient.mk (.single A 1) := by
  have hx : .single X 1 - .single W 1 + .single A 1 ∈ b2TetravalentRelations I R B β :=
    ⟨φ, W, X, A, hφ, hX, hA, hW, hWl, hWv, hXb, hXl, hAa, hp, rfl⟩
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq, sub_sub_eq_add_sub, add_sub_right_comm]
  exact Submodule.subset_span (Or.inr (Or.inr hx))

/-- Characterisation: the square relation T6 `W₀ - W₁ = A₀ - A₁` holds in the tetravalent web
space, since one tetravalent vertex `X` is both `W₀ - A₀` and `W₁ - A₁`.
Catalogue: qt-con-tetravalent-vertex-of-the-b2-spider. -/
theorem mk_square_of_tetravalent {φ : ℂ → M} {X W₀ W₁ A₀ A₁ : Subtype (IsB2ExtWeb (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (hXb : IsBlob φ X.1 1 0 4)
    (hXl : LabelOn (φ '' closedBall 0 1) X.1 1)
    (hX₀ : AgreeOffDisc φ W₀.1 X.1) (hA₀ : AgreeOffDisc φ W₀.1 A₀.1) (hW₀ : IsBlob φ W₀.1 2 0 4)
    (hWl₀ : LabelOn (φ '' sphere 0 1) W₀.1 1)
    (hWv₀ : ∀ v ∈ W₀.1.V ∩ φ '' closedBall 0 1, IsB2Vertex W₀.1 v) (hAa₀ : IsArcs φ A₀.1)
    (hp₀ : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (A₀.1.RimJoined φ y z ↔ W₀.1.VertexPaired φ y z))
    (hX₁ : AgreeOffDisc φ W₁.1 X.1) (hA₁ : AgreeOffDisc φ W₁.1 A₁.1) (hW₁ : IsBlob φ W₁.1 2 0 4)
    (hWl₁ : LabelOn (φ '' sphere 0 1) W₁.1 1)
    (hWv₁ : ∀ v ∈ W₁.1.V ∩ φ '' closedBall 0 1, IsB2Vertex W₁.1 v) (hAa₁ : IsArcs φ A₁.1)
    (hp₁ : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (A₁.1.RimJoined φ y z ↔ W₁.1.VertexPaired φ y z)) :
    (Submodule.Quotient.mk (.single W₀ 1) : B2TetravalentWebSpace I R q B β) -
      Submodule.Quotient.mk (.single W₁ 1) =
      Submodule.Quotient.mk (.single A₀ 1) - Submodule.Quotient.mk (.single A₁ 1) := by
  have e₀ := mk_tetravalent (q := q) hφ hX₀ hA₀ hW₀ hWl₀ hWv₀ hXb hXl hAa₀ hp₀
  have e₁ := mk_tetravalent (q := q) hφ hX₁ hA₁ hW₁ hWl₁ hWv₁ hXb hXl hAa₁ hp₁
  rw [e₀] at e₁
  exact sub_eq_sub_iff_sub_eq_sub.mp e₁

/-- A curl at a tetravalent vertex: if the web `X` has a tetravalent vertex in a disc, where `W` has
the double edge and `A` the arcs, if `W` has a monogon in the disc `ψ`, and if `S` is `A` without
the single circle in the disc `χ`, then `X` is `q² + q + q⁻¹ + q⁻²` times `S`. This is rule S7 of
Sikora and Westbury. -/
theorem mk_curl_of_tetravalent {ψ χ : ℂ → M} {X W A S : Subtype (IsB2ExtWeb (I := I) B β)}
    (hX : .single X 1 - .single W 1 + .single A 1 ∈ b2TetravalentRelations I R B β)
    (hψ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ ψ) (hT : W.1.RimTransverse ψ)
    (hV : Disjoint W.1.V (ψ '' sphere 0 1))
    (h3 : ∀ v ∈ W.1.V ∩ ψ '' closedBall 0 1, W.1.valence v = 3) (hW : IsBlob ψ W.1 1 0 1)
    (hχ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ χ) (hA : AgreeOffDisc χ A.1 S.1)
    (hA' : IsBlob χ A.1 0 0 0) (hl : LabelOn (χ '' closedBall 0 1) A.1 1)
    (hS : S.1.support ∩ χ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single X 1) : B2TetravalentWebSpace I R q B β) =
      ((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) • Submodule.Quotient.mk (.single S 1) := by
  have key : ∀ x : Subtype (IsB2ExtWeb (I := I) B β) →₀ R,
      x ∈ b2Relations I R q (IsB2ExtWeb (I := I) B β) ∪ b2TetravalentRelations I R B β →
      (Submodule.Quotient.mk x : B2TetravalentWebSpace I R q B β) = 0 :=
    fun x hx => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr hx))
  have h1 := key _ (Or.inr hX)
  have h2 := key (.single W 1) (Or.inl (Or.inl (Or.inr ⟨ψ, W, hψ, hT, hV, h3, Or.inl hW, rfl⟩)))
  have h3 := key _ (Or.inl (Or.inl (Or.inl ⟨χ, A, S, 1, hχ, hA, hA', hl, hS, rfl⟩)))
  rw [if_pos rfl, Submodule.Quotient.mk_sub, sub_eq_zero] at h3
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub, h2, sub_zero, h3,
    Finsupp.single_neg, Submodule.Quotient.mk_neg, ← sub_eq_add_neg, sub_eq_zero] at h1
  rw [h1, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

omit [Fact (Module.finrank ℝ E = 2)] in
/-- Degenerate: no tetravalent relation is `0`, since `X`, `W` and `A` have `1`, `2` and `0`
vertices in the disc and so are three distinct webs.
Catalogue: qt-con-tetravalent-vertex-of-the-b2-spider. -/
theorem ne_zero_of_mem_b2TetravalentRelations [Nontrivial R]
    {x : Subtype (IsB2ExtWeb (I := I) B β) →₀ R} (hx : x ∈ b2TetravalentRelations I R B β) :
    x ≠ 0 := by
  obtain ⟨φ, W, X, A, -, -, -, hW, -, -, hXb, -, hAa, -, rfl⟩ := hx
  have hXW : X ≠ W := by
    rintro rfl
    have := hW.1.symm.trans hXb.1
    omega
  have hXA : X ≠ A := by
    rintro rfl
    have h0 := hXb.1
    rw [hAa.1, Set.ncard_empty] at h0
    omega
  intro h0
  have := congrArg (fun f ↦ f X) h0
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hXW, Finsupp.single_eq_of_ne hXA, Finsupp.coe_zero, Pi.zero_apply,
    sub_zero, add_zero] at this
  exact one_ne_zero this

/-- Equation (7) in the B2 spider agrees with the tetravalent vertex: contracting the double edge
of `W` to `X` gives `X = W - A`.
Catalogue: qt-not-double-edge-contraction-identity-equation-7. -/
theorem mk_of_isDoubleEdgeContraction {φ : ℂ → M} {W X A : Subtype (IsB2ExtWeb (I := I) B β)}
    (h : IsDoubleEdgeContraction true φ W.1 X.1) (hA : AgreeOffDisc φ W.1 A.1)
    (hAa : IsArcs φ A.1) (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (A.1.RimJoined φ y z ↔ W.1.VertexPaired φ y z)) :
    (Submodule.Quotient.mk (.single X 1) : B2TetravalentWebSpace I R q B β) =
      Submodule.Quotient.mk (.single W 1) - Submodule.Quotient.mk (.single A 1) :=
  mk_tetravalent h.1 h.2.1 hA h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (by simpa using h.2.2.2.2.2.2)
    h.2.2.2.2.2.1 hAa hp

end B2

/-- Non-instance: a B2 contraction changes the picture (two vertices become one), so no diagram
is a contraction of itself.
Catalogue: qt-not-double-edge-contraction-identity-equation-7. -/
theorem not_isDoubleEdgeContraction_self {φ : ℂ → M} (D : WithCrossings I M (id : ℕ → ℕ)) :
    ¬ IsDoubleEdgeContraction true φ D D := by
  rintro ⟨-, -, h₂, -, -, -, h₁⟩
  have e₁ : IsBlob φ D 1 0 4 := by simpa using h₁
  have := h₂.1
  have := e₁.1
  omega

/-- Non-instance: a G2 contraction keeps two vertices in the disc (the perpendicular single edge),
so it is never a B2 contraction (one tetravalent vertex) of the same pair.
Catalogue: qt-not-double-edge-contraction-identity-equation-7. -/
theorem not_isDoubleEdgeContraction_true_of_false {φ : ℂ → M}
    {D D' : WithCrossings I M (id : ℕ → ℕ)} (h : IsDoubleEdgeContraction false φ D D') :
    ¬ IsDoubleEdgeContraction true φ D D' := by
  rintro ⟨-, -, -, -, -, -, h₁⟩
  have e₁ : IsBlob φ D' 1 0 4 := by simpa using h₁
  have e₂ : IsBlob φ D' 2 0 4 := by simpa using h.2.2.2.2.2.2.1
  have := e₁.1
  have := e₂.1
  omega

/-- Non-instance: a vertex with two double ends is not a G2 vertex (no `(1,2,2)` vertex).
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem not_isG2Vertex_of_card_eq_two {D : WithCrossings I M (id : ℕ → ℕ)} {v : M}
    (h : Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = 2) : ¬ IsG2Vertex D v :=
  fun hv ↦ by have := hv.2; omega

section G2

variable [Fact (Module.finrank ℝ E = 2)] {B : Set M} {β : M → ℕ}

/-- At `q = 1` a circle labeled `V₁` is `dim V₁ = 7` times the picture without it.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem circle_vOne_mem_g2Relations {φ : ℂ → M} {D D' : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 vOne)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅)
    (h₁ : IsUnit (((1 : ℚˣ) : ℚ) ^ 2 - 1 + ↑(1 : ℚˣ)⁻¹ ^ 2))
    (h₂ : IsUnit (((1 : ℚˣ) : ℚ) + 1 + ↑(1 : ℚˣ)⁻¹)) :
    Finsupp.single D 1 - Finsupp.single D' 7 ∈ g2Relations I ℚ 1 B β h₁ h₂ :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨φ, D, D', vOne, hφ, h, hD, hl, hD', by norm_num [vOne]⟩))))

/-- At `q = 1` a circle labeled `V₂` is `dim V₂ = 14` (the adjoint) times the picture
without it.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem circle_vTwo_mem_g2Relations {φ : ℂ → M} {D D' : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 vTwo)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅)
    (h₁ : IsUnit (((1 : ℚˣ) : ℚ) ^ 2 - 1 + ↑(1 : ℚˣ)⁻¹ ^ 2))
    (h₂ : IsUnit (((1 : ℚˣ) : ℚ) + 1 + ↑(1 : ℚˣ)⁻¹)) :
    Finsupp.single D 1 - Finsupp.single D' 14 ∈ g2Relations I ℚ 1 B β h₁ h₂ :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨φ, D, D', vTwo, hφ, h, hD, hl, hD', by norm_num [vTwo]⟩))))

variable {R : Type*} [Ring R] {q : Rˣ} {h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2)}
  {h₂ : IsUnit ((q : R) + 1 + ↑q⁻¹)}

/-- A face with two single sides on a double strand is `-(q + 2 + q⁻¹)` times the strand.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem doubleBigon_mem_g2Relations {φ : ℂ → M} {D D' : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 2 0 2) (hl : LabelOn (φ '' sphere 0 1) D.1 vTwo)
    (hC : ∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 2) (hD' : IsArcs φ D'.1) :
    Finsupp.single D 1 - -((q : R) + 2 + ↑q⁻¹) • Finsupp.single D' 1 ∈
      g2Relations I R q B β h₁ h₂ :=
  Or.inl (Or.inl (Or.inr ⟨φ, D, D', hφ, h, hD, hl, hC, hD', by
    rw [neg_smul, sub_neg_eq_add, Finsupp.smul_single_one]⟩))

/-- The square relation: a square of single edges is `-(q + q⁻¹)` times its two trees and
`q + 1 + q⁻¹` times its two arc pairings.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem square_mem_g2Relations {φ : ℂ → M} {D T₀ T₁ A₀ A₁ : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ)
    (hG : ∀ G ∈ [T₀, T₁, A₀, A₁], AgreeOffDisc φ D.1 G.1 ∧ LabelOn (φ '' closedBall 0 1) G.1 1)
    (hD : IsBlob φ D.1 4 0 4) (hl : LabelOn (φ '' closedBall 0 1) D.1 1)
    (hC : ∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 4) (hT₀ : IsBlob φ T₀.1 2 0 4)
    (hT₁ : IsBlob φ T₁.1 2 0 4) (hA₀ : IsArcs φ A₀.1) (hA₁ : IsArcs φ A₁.1)
    (hT : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      T₀.1.VertexPaired φ y z ∧ ¬ T₁.1.VertexPaired φ y z)
    (hA : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      A₀.1.RimJoined φ y z ∧ ¬ A₁.1.RimJoined φ y z) :
    Finsupp.single D 1 - (-((q : R) + ↑q⁻¹) • (Finsupp.single T₀ 1 + Finsupp.single T₁ 1) +
      ((q : R) + 1 + ↑q⁻¹) • (Finsupp.single A₀ 1 + Finsupp.single A₁ 1)) ∈
      g2Relations I R q B β h₁ h₂ := by
  have hx : Finsupp.single D 1 + Finsupp.single T₀ ((q : R) + ↑q⁻¹) +
      Finsupp.single T₁ ((q : R) + ↑q⁻¹) - Finsupp.single A₀ ((q : R) + 1 + ↑q⁻¹) -
      Finsupp.single A₁ ((q : R) + 1 + ↑q⁻¹) ∈ g2Relations I R q B β h₁ h₂ :=
    Or.inr (Or.inl (Or.inl
      ⟨φ, D, T₀, T₁, A₀, A₁, hφ, hG, hD, hl, hC, hT₀, hT₁, hA₀, hA₁, hT, hA, rfl⟩))
  convert hx using 1
  simp only [smul_add, neg_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  abel

omit [Fact (Module.finrank ℝ E = 2)] in
/-- Degenerate: the eleven webs of a pentagon relation are different.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem card_support_pentagon [Nontrivial R] {φ : ℂ → M} {P : Subtype (IsG2Web (I := I) B β)}
    {T Y : Fin 5 → Subtype (IsG2Web (I := I) B β)} (hP : IsBlob φ P.1 5 0 5)
    (hTY : ∀ k, IsBlob φ (T k).1 3 0 5 ∧ ((Y k).1.V ∩ φ '' closedBall 0 1).ncard = 1)
    (hne : ∀ k k', k ≠ k' → (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      (T k).1.VertexPaired φ y z ∧ ¬ (T k').1.VertexPaired φ y z) ∧
      ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
        (Y k).1.RimJoined φ y z ∧ ¬ (Y k').1.RimJoined φ y z) :
    (Finsupp.single P (1 : R) - ∑ k, Finsupp.single (T k) 1 +
      ∑ k, Finsupp.single (Y k) 1).support.card = 11 := by
  classical
  have hT : Function.Injective T := fun k k' h => by
    by_contra hk
    obtain ⟨⟨y, -, z, -, h1, h2⟩, -⟩ := hne k k' hk
    exact h2 (h ▸ h1)
  have hY : Function.Injective Y := fun k k' h => by
    by_contra hk
    obtain ⟨-, y, -, z, -, h1, h2⟩ := hne k k' hk
    exact h2 (h ▸ h1)
  have hPT k : P ≠ T k := fun h => by have := hP.1.symm.trans (h ▸ (hTY k).1.1); omega
  have hPY k : P ≠ Y k := fun h => by have := hP.1.symm.trans (h ▸ (hTY k).2); omega
  have hTY' k j : T k ≠ Y j := fun h => by
    have := (hTY k).1.1.symm.trans (h ▸ (hTY j).2); omega
  have hs : (Finsupp.single P (1 : R) - ∑ k, Finsupp.single (T k) 1 +
      ∑ k, Finsupp.single (Y k) 1).support =
      insert P (Finset.univ.image T ∪ Finset.univ.image Y) := by
    ext G
    rw [Finsupp.mem_support_iff]
    by_cases h0 : G = P
    · subst h0
      simp [fun k => (hPT k).symm, fun k => (hPY k).symm]
    by_cases h1 : ∃ k, T k = G
    · obtain ⟨k, rfl⟩ := h1
      simp [Finsupp.single_apply, hPT k, fun j => (hTY' k j).symm, hT.eq_iff]
    by_cases h2 : ∃ k, Y k = G
    · obtain ⟨k, rfl⟩ := h2
      simp [Finsupp.single_apply, hPY k, fun j => hTY' j k, hY.eq_iff]
    · push Not at h1 h2
      simp [h0, h1, h2]
  rw [hs, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ hT, Finset.card_image_of_injective _ hY]
  · simp
  · simpa [Finset.disjoint_left] using fun k j => (hTY' k j).symm
  · simpa using ⟨fun k => (hPT k).symm, fun k => (hPY k).symm⟩

end G2

/-- The pentagon relation agrees with the smaller ones: joining two neighbouring legs turns the
pentagon into a bigon in a triangle, its trees into two monogons, two bigons and a triangle, and the
five strands beside vertices into a circle, two vertices and two monogons. This fixes the signs of
the trees and of the strands.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem g2_pentagon_joined {R : Type*} [CommRing R] {q : Rˣ} :
    -((q : R) ^ 3 + q ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2 + ↑q⁻¹ ^ 3) * ((q : R) ^ 2 + 1 + ↑q⁻¹ ^ 2) =
      (2 * -((q : R) ^ 3 + q ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2 + ↑q⁻¹ ^ 3) +
        ((q : R) ^ 2 + 1 + ↑q⁻¹ ^ 2)) -
      ((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5 + 2) := by
  linear_combination (-((q : R) + ↑q⁻¹ + 2 * ((q : R) * ↑q⁻¹ + 1) +
    ↑q⁻¹ * ((q : R) * ↑q⁻¹ + 1) + (q : R) * ((q : R) * ↑q⁻¹ + 1))) * q.mul_inv

/-- The value of a face with two sides on a double strand agrees with the relation for a double
edge. Joining each leg at one end of the double edge to a leg at the other end gives such a face on a
double circle. Of the other four webs, the arcs give two circles and one circle, and the single edges
give two monogons, which vanish, and a face with two sides on a single circle.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem g2_doubleEdge_closed {R : Type*} [CommRing R] {q : Rˣ} {a b : R}
    (ha : a * ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2) = 1) (hb : b * ((q : R) + 1 + ↑q⁻¹) = 1) :
    -((q : R) + 2 + ↑q⁻¹) * ((q : R) ^ 9 + q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q + 2 + ↑q⁻¹ + ↑q⁻¹ ^ 3 +
        ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5 + ↑q⁻¹ ^ 6 + ↑q⁻¹ ^ 9) =
      -((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5) ^ 2 +
        a * ((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5) +
        b * (-((q : R) ^ 3 + q ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2 + ↑q⁻¹ ^ 3) *
          ((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5)) := by
  have hq := q.mul_inv
  generalize (↑q⁻¹ : R) = i at *
  generalize (q : R) = q at *
  have h1 : a * (q ^ 5 + q ^ 4 + q + 1 + i + i ^ 4 + i ^ 5) =
      q ^ 3 + q ^ 2 + q + 1 + i + i ^ 2 + i ^ 3 := by
    linear_combination (q ^ 3 + q ^ 2 + q + 1 + i + i ^ 2 + i ^ 3) * ha -
      a * (q ^ 2 * i + q * i ^ 2 + 2 * q * i + 2 * q + 2 * i + 2) * hq
  have h2 : b * (q ^ 3 + q ^ 2 + q + i + i ^ 2 + i ^ 3) = q ^ 2 + i ^ 2 := by
    linear_combination (q ^ 2 + i ^ 2) * hb - b * (q + i) * hq
  have h3 : (q + 2 + i) * (q ^ 9 + q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q + 2 + i + i ^ 3 + i ^ 4 +
        i ^ 5 + i ^ 6 + i ^ 9) =
      (q ^ 5 + q ^ 4 + q + 1 + i + i ^ 4 + i ^ 5) ^ 2 -
        (q ^ 3 + q ^ 2 + q + 1 + i + i ^ 2 + i ^ 3) +
        (q ^ 2 + i ^ 2) * (q ^ 5 + q ^ 4 + q + 1 + i + i ^ 4 + i ^ 5) := by
    linear_combination (q ^ 8 + q ^ 5 - 2 * q ^ 4 * i ^ 4 - 2 * q ^ 4 * i ^ 3 - q ^ 4 * i - q ^ 4 -
      2 * q ^ 3 * i ^ 4 - 4 * q ^ 3 * i ^ 3 - 2 * q ^ 3 * i ^ 2 - q ^ 3 * i - 2 * q ^ 3 -
      2 * q ^ 2 * i ^ 3 - 4 * q ^ 2 * i ^ 2 - 2 * q ^ 2 * i - q * i ^ 4 - q * i ^ 3 -
      2 * q * i ^ 2 - 4 * q * i - 3 * q + i ^ 8 + i ^ 5 - i ^ 4 - 2 * i ^ 3 - 3 * i - 4) * hq
  linear_combination -h3 - h1 + (q ^ 5 + q ^ 4 + q + 1 + i + i ^ 4 + i ^ 5) * h2

/-- A pentagon of single edges at `(1,1,1)` vertices is elliptic in the G2 spider (total
exterior angle `5 · 60° = 300°`).
Catalogue: qt-def-formal-angles-and-the-angle-based-notion-of-elliptic-face-b2. -/
theorem isEllipticFace_g2_pentagon {D : WithCrossings I M (id : ℕ → ℕ)} {C : Set M}
    {w : Fin 5 → Fin D.nE} (hC : D.IsNGonAlong C w) (hl : ∀ k, D.label (.inl (w k)) true = 1)
    (hd : ∀ k b, Nat.card {p // D.endPt p = D.endPt (w k, b) ∧ D.label (.inl p.1) p.2 = 2} = 0) :
    IsEllipticFace g2FormalAngle D C := by
  obtain ⟨hF, φ, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ := hC
  choose r hr using h₆
  exact ⟨300, by norm_num, Or.inr ⟨5, w, φ, r, hF, h₁, h₂, h₃, h₄, h₅, hr,
    by simp [hl, hd, g2FormalAngle]⟩⟩

/-- A pentagon of single edges with one corner at a `(1,1,2)` vertex (`60°`) is flat in
the G2 spider (total exterior angle `120° + 4 · 60° = 360°`); the corner is the end of the
traversal of `w 0`.
Catalogue: qt-def-formal-angles-and-the-angle-based-notion-of-elliptic-face-b2. -/
theorem isFlatFace_g2_pentagon {D : WithCrossings I M (id : ℕ → ℕ)} {C : Set M}
    {w : Fin 5 → Fin D.nE} {φ : ℂ → M} {r : Fin 5 → Bool} (hF : D.IsInternalFace C)
    (h₁ : ContinuousOn φ (closedBall 0 1)) (h₂ : InjOn φ (ball 0 1)) (h₃ : φ '' ball 0 1 = C)
    (h₄ : ∀ U ⊆ ball 0 1, IsOpen U → IsOpen (φ '' U))
    (h₅ : φ '' sphere 0 1 ⊆ ⋃ k, D.edge (w k) '' Icc 0 1)
    (hr : ∀ k : Fin 5, ∀ s ∈ Icc (0 : ℝ) 1,
      φ (Circle.exp (2 * π * (((k : ℕ) + s) / (5 : ℕ))) : ℂ) =
        D.edge (w k) (if r k then 1 - s else s))
    (hl : ∀ k, D.label (.inl (w k)) true = 1)
    (hd : ∀ k, Nat.card {p // D.endPt p = D.endPt (w k, !r k) ∧ D.label (.inl p.1) p.2 = 2} =
      if k = 0 then 1 else 0) :
    IsFlatFace g2FormalAngle D C :=
  Or.inr ⟨5, w, φ, r, hF, h₁, h₂, h₃, h₄, h₅, hr,
    by simp [Fin.sum_univ_five, hl, hd, g2FormalAngle]⟩

/-- A square of single edges is flat in the B2 spider (total exterior angle `4 · 90°`).
Catalogue: qt-def-formal-angles-and-the-angle-based-notion-of-elliptic-face-b2. -/
theorem isFlatFace_b2_square {D : WithCrossings I M (id : ℕ → ℕ)} {C : Set M}
    {w : Fin 4 → Fin D.nE} (hC : D.IsNGonAlong C w) (hl : ∀ k, D.label (.inl (w k)) true = 1) :
    IsFlatFace b2FormalAngle D C := by
  obtain ⟨hF, φ, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ := hC
  choose r hr using h₆
  exact Or.inr ⟨4, w, φ, r, hF, h₁, h₂, h₃, h₄, h₅, hr, by simp [hl, b2FormalAngle]⟩

/-- Degenerate: a face bounded by a circle (total exterior angle `0`) is elliptic for any formal
angles.
Catalogue: qt-def-formal-angles-and-the-angle-based-notion-of-elliptic-face-b2. -/
theorem isEllipticFace_of_isZeroGon (α : ℕ → ℕ → ℕ → ℤ) {D : WithCrossings I M (id : ℕ → ℕ)}
    {C : Set M} {j : Fin D.nC} (h : D.IsZeroGon j C) : IsEllipticFace α D C :=
  ⟨0, by norm_num, Or.inl ⟨rfl, j, h⟩⟩

/-- The adjoint conjugates coefficients: for a web equal to its own mirror, `(i D)* = -i D`.
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem isHermitianAdjoint_single_I {Λ : Type*} {τ : Λ → Λ} {r : M → M} {κ : Λ → Λ}
    {D : WithCrossings I M τ} (hD : IsMirror r κ D D) :
    IsHermitianAdjoint r κ (Finsupp.single D Complex.I) (Finsupp.single D (-Complex.I)) := by
  refine ⟨fun _ ↦ D, fun D' hD' ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hD')]
    exact hD
  · rw [Finsupp.sum_single_index (by simp)]
    exact congrArg _ Complex.conj_I.symm

/-- Non-instance: in the A2 spider a single oriented edge is not its own mirror under the
identity, since the mirror reverses its orientation.
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem not_isMirror_id_of_nE_eq_one {D : WithCrossings I M (Neg.neg : SignType → SignType)}
    (hE : D.nE = 1) (hl : ∀ i, D.label (.inl i) true = 1) : ¬ IsMirror id Neg.neg D D := by
  rintro ⟨e, f, -, he, -⟩
  have : Subsingleton (Fin D.nE) := by rw [hE]; infer_instance
  have h := he (.inl ⟨0, by omega⟩) true
  simp only [Sum.map_inl, Subsingleton.elim (e ⟨0, _⟩) ⟨0, by omega⟩, hl] at h
  exact absurd h (by decide)

/-- Degenerate: the adjoint of `0` is exactly `0`.
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem isHermitianAdjoint_zero_iff {Λ : Type*} {τ : Λ → Λ} {R : Type*} [AddCommMonoid R] [Star R]
    {r : M → M} {κ : Λ → Λ} {y : WithCrossings I M τ →₀ R} :
    IsHermitianAdjoint r κ 0 y ↔ y = 0 := by
  constructor
  · rintro ⟨m, -, rfl⟩
    exact Finsupp.sum_zero_index
  · rintro rfl
    exact ⟨id, by simp, Finsupp.sum_zero_index.symm⟩

/-- Characterisation: for an involutive reflection `r` and label change `κ`, the mirror relation
is symmetric (`D` is the mirror of its mirror).
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem IsMirror.symm {Λ : Type*} {τ : Λ → Λ} {r : M → M} {κ : Λ → Λ}
    {D D' : WithCrossings I M τ} (hr : Function.Involutive r) (hκ : Function.Involutive κ)
    (h : IsMirror r κ D D') : IsMirror r κ D' D := by
  obtain ⟨e, f, hp, hl, hV, hX, ho⟩ := h
  refine ⟨e.symm, f.symm, fun c t ht ↦ ?_, fun c b ↦ ?_, ?_, ?_, fun i b ↦ ?_⟩
  · have hc : Sum.map e f (Sum.map e.symm f.symm c) = c := by cases c <;> simp
    have ht' : t ∈ D.dom (Sum.map e.symm f.symm c) := by cases c <;> exact ht
    have := hp _ t ht'
    rw [hc] at this
    rw [this, hr]
  · have hc : Sum.map e f (Sum.map e.symm f.symm c) = c := by cases c <;> simp
    have := hl (Sum.map e.symm f.symm c) b
    rw [hc] at this
    rw [this, hκ]
  · simp only [hV, Set.image_image, hr _, Set.image_id']
  · simp only [hX, Set.image_image, hr _, Set.image_id']
  · simpa using (ho (e.symm i) b).symm

/-- Non-instance: a web with one edge is not its own mirror under a map `r` moving every point,
since the mirror of the edge is its image under `r`.
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem not_isMirror_self_of_nE_eq_one {Λ : Type*} {τ : Λ → Λ} {r : M → M} {κ : Λ → Λ}
    {D : WithCrossings I M τ} (hE : D.nE = 1) (hr : ∀ x, r x ≠ x) : ¬ IsMirror r κ D D := by
  rintro ⟨e, f, hp, -⟩
  have : Subsingleton (Fin D.nE) := by rw [hE]; infer_instance
  have h := hp (.inl ⟨0, by omega⟩) 0 (by simp [ManifoldGraph.dom])
  simp only [Sum.map_inl, Subsingleton.elim (e ⟨0, _⟩) ⟨0, by omega⟩] at h
  exact hr _ h.symm

/-- `V₊` is the label `1` (along the orientation), not the `SignType` default `0`.
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem vPlus_test : vPlus = 1 := rfl

/-- `V₋` is the label `-1` (against the orientation), not the `SignType` default `0`.
Catalogue: qt-not-notation-for-the-fundamental-representations-of-a2-b2-g2. -/
theorem vMinus_test : vMinus = -1 := rfl

namespace G2Tripod

/-- The plane has empty boundary. -/
theorem boundary_plane : 𝓘(ℝ, ℂ).boundary ℂ = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- A nonzero derivative gives a nonzero manifold derivative within `[0, 1]`. -/
theorem mfderivWithin_Icc_ne_zero {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivAt γ γ' t) (h' : γ' ≠ 0) : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t ≠ 0 := by
  rw [mfderivWithin_eq_fderivWithin,
    h.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  intro h0
  apply h'
  have key : ∀ L : ℝ →L[ℝ] ℂ, L = 0 → L 1 = 0 := fun L hL => by simp [hL]
  simpa using key _ h0

/-- The directions `1`, `i`, `-1` of the three legs of the tripod. -/
def dir : Fin 3 → ℂ := ![1, Complex.I, -1]

/-- The leg `s ↦ s c` has derivative `c`. -/
theorem hasDerivAt_leg (c : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
  simpa using HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id t)) c

/-- A predicate listed by a duplicate-free list holds for as many elements as it has. -/
theorem natCard_eq_length {α : Type*} [Fintype α] [DecidableEq α] {P : α → Prop} {l : List α}
    (hl : l.Nodup) (h : ∀ p, p ∈ l ↔ P p) : Nat.card {p // P p} = l.length := by
  rw [← Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
  congr 1
  ext
  simp

open Classical in
/-- The end listings of the tripod. -/
noncomputable def ends (v : ℂ) : List (Fin 3 × Bool) :=
  if v = 0 then [(0, false), (1, false), (2, false)] else if v = 1 then [(0, true)]
  else if v = Complex.I then [(1, true)] else if v = -1 then [(2, true)] else []

/-- The end listings of the tripod have no repetition. -/
theorem ends_nodup (v : ℂ) : (ends v).Nodup := by
  unfold ends; split_ifs <;> simp

/-- The end listings of the tripod list exactly the ends at each point. -/
theorem mem_ends (v : ℂ) (p : Fin 3 × Bool) :
    p ∈ ends v ↔ ((if p.2 then 1 else 0 : ℝ) : ℂ) * dir p.1 = v := by
  obtain ⟨k, b⟩ := p
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have h2 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h3 : (-1 : ℂ) ≠ 0 := by norm_num
  have h4 : (Complex.I : ℂ) ≠ 1 := by simp [Complex.ext_iff]
  have h5 : (-1 : ℂ) ≠ 1 := by norm_num
  have h6 : (-1 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
  unfold ends
  fin_cases k <;> cases b <;> simp [dir] <;> split_ifs <;> simp_all [eq_comm]

/-- The directions are nonzero. -/
theorem dir_ne_zero (k : Fin 3) : dir k ≠ 0 := by
  fin_cases k <;> simp [dir, Complex.ext_iff]

end G2Tripod

open G2Tripod in
/-- The tripod in `ℂ`: three legs of label `V₁ = 1` from `0` to `1`, `i`, `-1`, no crossings. Its
centre is a `(1,1,1)` vertex; its three leaves are `1`-valent internal vertices. It is symmetric
under the reflection `z ↦ -z̄` in the vertical axis (legs to `±1` swapped, the leg to `i` kept).
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
noncomputable def g2TripodWeb : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : ℕ → ℕ) where
  V := {0, 1, Complex.I, -1}
  finite_V := toFinite _
  nE := 3
  nC := 0
  edge k s := (s : ℂ) * dir k
  loop := Fin.elim0
  contMDiffOn_edge _ := (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff.contMDiffOn
  mfderivWithin_edge_ne_zero k t ht :=
    mfderivWithin_Icc_ne_zero ht (hasDerivAt_leg (dir k) t) (dir_ne_zero k)
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by fin_cases k <;> cases b <;> simp [dir]
  cell_notMem := by
    rintro (k | j) s hs
    · obtain ⟨h0, h1⟩ := hs
      rw [boundary_plane, union_empty]
      intro hmem
      simp only [mem_insert_iff, mem_singleton_iff, Sum.elim_inl] at hmem
      fin_cases k <;> rcases hmem with h | h | h | h <;> have hr := congrArg Complex.re h <;>
        have hi := congrArg Complex.im h <;> simp [dir] at hr hi <;> linarith
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · obtain ⟨h0, h1⟩ := hs
      obtain ⟨h0', h1'⟩ := hs'
      simp only [Sum.elim_inl] at h
      fin_cases k <;> fin_cases k' <;> simp [dir, Complex.ext_iff] at h ⊢ <;> linarith
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v _ := by
    rw [natCard_eq_length (ends_nodup v) (mem_ends v)]
    unfold ends
    split_ifs <;> simp
  valence_ext v _ hv := by simp [boundary_plane] at hv
  label _ _ := 1
  involutive _ := rfl
  label_not _ _ := rfl
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := hx.elim
  opposite _ _ _ hp := hp.elim
  transverse _ _ hp := hp.elim

/-- The empty web of the plane, with labels in `ℕ` (`V₁ = 1`, `V₂ = 2`).
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
noncomputable def g2EmptyWeb : WithCrossings 𝓘(ℝ, ℂ) ℂ (id : ℕ → ℕ) where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem := by rintro (i | i) <;> exact i.elim0
  cell_inj := by rintro (i | i) <;> exact i.elim0
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c _ := Sum.elim (fun i => i.elim0) (fun i => i.elim0) c
  involutive _ := rfl
  label_not := by rintro (i | i) <;> exact i.elim0
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite p := p.1.elim0
  transverse p := p.1.elim0

/-- The valence of a point of the plane in the tripod is the length of its end listing.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem valence_g2TripodWeb (v : ℂ) : g2TripodWeb.valence v = (G2Tripod.ends v).length :=
  G2Tripod.natCard_eq_length (G2Tripod.ends_nodup v) (G2Tripod.mem_ends v)

/-- The tripod has no double (label `2`) end anywhere: all its legs carry `V₁ = 1`.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem card_double_g2TripodWeb (v : ℂ) :
    Nat.card {p // g2TripodWeb.endPt p = v ∧ g2TripodWeb.label (.inl p.1) p.2 = 2} = 0 := by
  rw [Nat.card_eq_zero]
  left
  exact ⟨fun p => by
    have h : (1 : ℕ) = 2 := p.2.2
    omega⟩

/-- The centre `0` of the tripod is a G2 vertex (`3`-valent, type `(1,1,1)`), and its leaf
`1` (`1`-valent) is not: rules out both ⸤always False⸥ and ⸤always True⸥.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem isG2Vertex_g2TripodWeb_test :
    IsG2Vertex g2TripodWeb 0 ∧ ¬ IsG2Vertex g2TripodWeb 1 := by
  refine ⟨⟨?_, (card_double_g2TripodWeb 0).trans_le zero_le_one⟩, fun h => ?_⟩
  · rw [valence_g2TripodWeb]
    simp [G2Tripod.ends]
  · have h1 := h.1
    rw [valence_g2TripodWeb] at h1
    simp [G2Tripod.ends] at h1

/-- The empty web is a G2-web of the plane with no boundary points, and the tripod is not
one (its leaf `1` is an internal vertex that is not a G2 vertex): rules out ⸤always False⸥ and
⸤always True⸥.
Catalogue: qt-con-g2-spider-by-generators-and-relations. -/
theorem isG2Web_test :
    IsG2Web ∅ (fun _ => 1) g2EmptyWeb ∧ ¬ IsG2Web ∅ (fun _ => 1) g2TripodWeb := by
  refine ⟨⟨rfl, empty_inter _, ?_, ?_, fun _ hv => hv.1.elim⟩, fun h => ?_⟩
  · rintro (i | i) <;> exact i.elim0
  · intro p
    exact p.1.elim0
  · refine isG2Vertex_g2TripodWeb_test.2 (h.2.2.2.2 1 ⟨?_, ?_⟩)
    · simp [g2TripodWeb]
    · simp [G2Tripod.boundary_plane]

/-- Test (one direction): neither a B2 nor a G2 contraction (equation (7)) starts from the empty
web, which has no double edge in the unit disc: rules out ⸤always True⸥.
Catalogue: qt-not-double-edge-contraction-identity-equation-7. -/
theorem isDoubleEdgeContraction_test :
    ¬ IsDoubleEdgeContraction true id g2EmptyWeb g2TripodWeb ∧
      ¬ IsDoubleEdgeContraction false id g2EmptyWeb g2TripodWeb := by
  constructor <;>
  · rintro ⟨-, -, hB, -⟩
    have h := hB.1
    simp [g2EmptyWeb] at h

/-- The tripod is its own mirror under the reflection `z ↦ -z̄` in the vertical axis (legs
to `1`, `-1` swapped, the leg to `i` kept), but not under the reflection `z ↦ z̄` in the horizontal
axis (the leaf `i` goes to `-i`, not a vertex): rules out ⸤always False⸥ and ⸤always True⸥.
Catalogue: qt-con-combinatorial-hermitian-adjoint-of-a-web. -/
theorem isMirror_g2TripodWeb_test :
    IsMirror (fun z => -(starRingEnd ℂ) z) id g2TripodWeb g2TripodWeb ∧
      ¬ IsMirror (starRingEnd ℂ) id g2TripodWeb g2TripodWeb := by
  constructor
  · refine ⟨(Equiv.swap (0 : Fin 3) 2 : Fin 3 ≃ Fin 3), (Equiv.refl (Fin 0) : Fin 0 ≃ Fin 0),
      ?_, fun _ _ => rfl, ?_, (Set.image_empty _).symm, fun _ _ => rfl⟩
    · rintro (k | j) t -
      · fin_cases k
        · show (t : ℂ) * G2Tripod.dir 2 = -(starRingEnd ℂ) ((t : ℂ) * G2Tripod.dir 0)
          simp [G2Tripod.dir]
        · show (t : ℂ) * G2Tripod.dir 1 = -(starRingEnd ℂ) ((t : ℂ) * G2Tripod.dir 1)
          simp [G2Tripod.dir]
        · show (t : ℂ) * G2Tripod.dir 0 = -(starRingEnd ℂ) ((t : ℂ) * G2Tripod.dir 2)
          simp [G2Tripod.dir]
      · exact j.elim0
    · show ({0, 1, Complex.I, -1} : Set ℂ) =
        (fun z => -(starRingEnd ℂ) z) '' {0, 1, Complex.I, -1}
      simp only [Set.image_insert_eq, Set.image_singleton]
      ext z
      simp
      tauto
  · rintro ⟨e, f, -, -, hV, -⟩
    have h : Complex.I ∈ g2TripodWeb.V := by simp [g2TripodWeb]
    rw [hV] at h
    simp [g2TripodWeb, Set.image_insert_eq, Complex.ext_iff] at h
    norm_num at h

end Kuperberg
