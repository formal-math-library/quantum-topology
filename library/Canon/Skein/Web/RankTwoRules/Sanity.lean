import Canon.Skein.Web.RankTwoRules
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric LabeledManifoldGraph LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff Real

namespace LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : Set M} {β : M → ℕ} {D : WithCrossings I M (id : ℕ → ℕ)}

/-- Every B2-web is a G2-web: the B2 vertex `1 1 2` is one of the two G2 vertex types.
Catalogue: qt-def-g2-webs. -/
theorem IsB2Web.isG2Web (h : IsB2Web B β D) : IsG2Web B β D := by
  obtain ⟨hX, hB, hl, hβ, hv⟩ := h
  exact ⟨hX, hB, hl, hβ, fun v hv' => ⟨(hv v hv').1, (hv v hv').2.le⟩⟩

/-- The internal vertices of a G2-web are `3`-valent: a G2-web has no crossings.
Catalogue: qt-def-g2-webs. -/
theorem IsG2Web.valence_eq_three (h : IsG2Web B β D) {v : M} (hv : v ∈ D.V \ I.boundary M) :
    D.valence v = 3 :=
  (h.2.2.2.2 v hv).1

/-- No internal vertex of a G2-web has all its ends double: `2 2 2` is not a G2 vertex.
Catalogue: qt-def-g2-webs. -/
theorem IsG2Web.not_forall_label_two (h : IsG2Web B β D) {v : M} (hv : v ∈ D.V \ I.boundary M) :
    ¬ ∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = 2 := by
  intro h2
  obtain ⟨h3, h1⟩ := h.2.2.2.2 v hv
  have hc : Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = D.valence v :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => ⟨fun hp => hp.1, fun hp => ⟨hp, h2 p hp⟩⟩)
  omega

/-- Every B2-web is a B2-web with crossings.
Catalogue: qt-def-b2-webs-with-crossings. -/
theorem IsB2Web.isB2CrossingWeb (h : IsB2Web B β D) : IsB2CrossingWeb B β D :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun v hv => Or.inr (h.2.2.2.2 v hv)⟩

/-- A B2-web with crossings and no crossing is a B2-web: no other vertex type is admitted.
Catalogue: qt-def-b2-webs-with-crossings. -/
theorem IsB2CrossingWeb.isB2Web (h : IsB2CrossingWeb B β D) (hX : D.X = ∅) : IsB2Web B β D :=
  ⟨hX, h.1, h.2.1, h.2.2.1, fun v hv => (h.2.2.2 v hv).resolve_left
    (by simp only [hX, Set.mem_empty_iff_false, not_false_eq_true])⟩

/-- A labeled diagram all of whose internal vertices are crossings (a link diagram with components
labeled `1`, `2`) is a B2-web with crossings.
Catalogue: qt-def-b2-webs-with-crossings. -/
theorem isB2CrossingWeb_of_subset_X (hB : D.V ∩ I.boundary M = B)
    (hl : ∀ c b, D.label c b = 1 ∨ D.label c b = 2)
    (hβ : ∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p))
    (hX : D.V \ I.boundary M ⊆ D.X) : IsB2CrossingWeb B β D :=
  ⟨hB, hl, hβ, fun _ hv => Or.inl (hX hv)⟩

/-- An extended B2-web whose edges are all single is a single-edge B2-web, whatever the labels of
its circles.
Catalogue: qt-def-single-edge-b2-webs-wb2-f-b. -/
theorem IsB2ExtWeb.isB2SingleEdgeWeb (h : IsB2ExtWeb B β D)
    (h1 : ∀ p : Fin D.nE × Bool, D.label (.inl p.1) p.2 = 1) : IsB2SingleEdgeWeb B β D :=
  ⟨h, fun i b => h1 (i, b)⟩

/-- The base points of a single-edge B2-web are all marked `1` (the source's standing hypothesis
on `B` is forced).
Catalogue: qt-def-single-edge-b2-webs-wb2-f-b. -/
theorem IsB2SingleEdgeWeb.eq_one_of_mem (h : IsB2SingleEdgeWeb B β D) {b : M} (hb : b ∈ B) :
    β b = 1 := by
  obtain ⟨⟨-, hB, -, hβ, -⟩, h1⟩ := h
  have hbV : b ∈ D.V ∩ I.boundary M := by rw [hB]; exact hb
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 ((D.valence_ext b hbV.1 hbV.2) ▸ one_pos)).1
  have hpb : D.endPt p = b := hp
  have := hβ p (by rw [hpb]; exact hb)
  rw [hpb, h1] at this
  exact this.symm

/-- The internal vertices of a single-edge B2-web are `4`-valent: a B2 vertex has a double end.
Catalogue: qt-def-single-edge-b2-webs-wb2-f-b. -/
theorem IsB2SingleEdgeWeb.valence_eq_four (h : IsB2SingleEdgeWeb B β D) {v : M}
    (hv : v ∈ D.V \ I.boundary M) : D.valence v = 4 := by
  obtain ⟨⟨-, -, -, -, hv'⟩, h1⟩ := h
  rcases hv' v hv with ⟨-, h2⟩ | ⟨h4, -⟩
  · have : IsEmpty {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} :=
      ⟨fun p => absurd p.2.2 (by rw [h1]; decide)⟩
    rw [Nat.card_of_isEmpty] at h2
    exact absurd h2 zero_ne_one
  · exact h4

/-- Agreement with Sikora–Westbury, Definition 7.1: on a diagram labeled by `1`, `2`, a G2 vertex
is exactly a trivalent vertex of one of the two local types, `1 1 1` (every end single) or
`1 1 2` (exactly one double end).
Catalogue: qt-def-g2-webs. -/
theorem isG2Vertex_iff_trivalent_types (hl : ∀ c b, D.label c b = 1 ∨ D.label c b = 2)
    {v : M} : IsG2Vertex D v ↔ D.valence v = 3 ∧
      ((∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = 1) ∨
        Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = 1) := by
  have h0 : Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = 0 ↔
      ∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = 1 := by
    rw [Finite.card_eq_zero_iff, isEmpty_subtype]
    refine forall_congr' fun p => ⟨fun h hp => (hl _ _).resolve_right fun h2 => h ⟨hp, h2⟩,
      fun h hp => absurd ((h hp.1).symm.trans hp.2) (by norm_num)⟩
  unfold IsG2Vertex
  rw [← h0]
  constructor <;> rintro ⟨h3, h⟩ <;> exact ⟨h3, by omega⟩

/-- Agreement with Sikora–Westbury, Definition 7.1: a G2-web in `(M, B)` is a crossing-free
labeled graph with edges labeled `1` or `2`, the edges at `B` labeled by the marking `β`, and
every internal vertex trivalent of type `1 1 1` or `1 1 2`.
Catalogue: qt-def-g2-webs. -/
theorem isG2Web_iff_trivalent_types : IsG2Web B β D ↔ D.X = ∅ ∧ D.V ∩ I.boundary M = B ∧
    (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧
    ∀ v ∈ D.V \ I.boundary M, D.valence v = 3 ∧
      ((∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = 1) ∨
        Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = 1) := by
  unfold IsG2Web
  constructor
  · rintro ⟨hX, hB, hl, hβ, hv⟩
    exact ⟨hX, hB, hl, hβ, fun v hv' => (isG2Vertex_iff_trivalent_types hl).1 (hv v hv')⟩
  · rintro ⟨hX, hB, hl, hβ, hv⟩
    exact ⟨hX, hB, hl, hβ, fun v hv' => (isG2Vertex_iff_trivalent_types hl).2 (hv v hv')⟩

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

section G2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Fact (Module.finrank ℝ E = 2)] {R : Type*} [Ring R] {q : Rˣ} {B : Set M} {β : M → ℕ}
  {h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2)} {h₂ : IsUnit ((q : R) + 1 + ↑q⁻¹)}

omit [Fact (Module.finrank ℝ E = 2)] in
/-- A relator vanishes in the G2-web space.
Catalogue: qt-def-g2-web-space. -/
private theorem mk_eq_zero_of_mem [Fact (Module.finrank ℝ E = 2)] {x}
    (hx : x ∈ g2FaceRelations I R q B β ∪ g2WebRelations I R q B β h₁ h₂) :
    (Submodule.Quotient.mk x : G2WebSpace I R q B β h₁ h₂) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr hx))

/-- A G2-web has one class: as there are no crossings, webs that are isotopic as labelled graphs are
equal in the G2-web space over every ring, whatever over and under marks their edges carry. -/
theorem g2WebSpace_mk_eq_of_isotopic {D D' : Subtype (IsG2Web (I := I) B β)}
    (h : LabeledManifoldGraph.Isotopic D.1.1 D'.1.1) :
    (Submodule.Quotient.mk (.single D 1) : G2WebSpace I R q B β h₁ h₂) =
      Submodule.Quotient.mk (.single D' 1) := by
  obtain ⟨h, hl⟩ := h
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl
    ⟨D, D', ⟨h, hl, by rw [D.2.1, D'.2.1, image_empty], fun i j b _ hi => ?_⟩, rfl⟩))
  rw [D.2.1] at hi
  exact hi.elim

/-- S1: a trivial circle of label `1` is `q⁵ + q⁴ + q + 1 + q⁻¹ + q⁻⁴ + q⁻⁵` (at `q = 1`: `7`,
the dimension of `V(λ₁)`), not the label-`2` value.
Catalogue: qt-def-g2-web-space. -/
theorem g2WebSpace_circle_one {φ : ℂ → M} {D D' : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (hA : AgreeOffDisc φ D.1 D'.1)
    (hD : IsBlob φ D.1 0 0 0) (hl : LabelOn (φ '' closedBall 0 1) D.1 1)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : G2WebSpace I R q B β h₁ h₂) =
      ((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5) •
        Submodule.Quotient.mk (.single D' 1) := by
  rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single_one, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub]
  exact mk_eq_zero_of_mem (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨φ, D, D', 1, hφ, hA, hD, hl, hD', by rw [if_pos rfl]⟩)))))

/-- S7: a single pentagon is the sum of its five trees minus the sum of its five vertex-and-arc
pictures (the signs that make closing two adjacent legs agree with S4 and S5).
Catalogue: qt-def-g2-web-space. -/
theorem g2WebSpace_pentagon {φ : ℂ → M} {P : Subtype (IsG2Web (I := I) B β)}
    {T Y : Fin 5 → Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (hP : IsBlob φ P.1 5 0 5)
    (hC : ∃ C ⊆ φ '' ball 0 1, P.1.IsTrueNGon C 5)
    (hG : ∀ G ∈ P :: List.ofFn T ++ List.ofFn Y,
      AgreeOffDisc φ P.1 G.1 ∧ LabelOn (φ '' closedBall 0 1) G.1 1)
    (hTY : ∀ k, IsBlob φ (T k).1 3 0 5 ∧ ((Y k).1.V ∩ φ '' closedBall 0 1).ncard = 1 ∧
      ((Y k).1.support ∩ φ '' sphere 0 1).encard = 5 ∧
      LocalMove.RimReached (Y k).1 (φ '' closedBall 0 1) (φ '' sphere 0 1) ∧
      ∀ i, (Y k).1.edge i 0 ∈ φ '' closedBall 0 1 → (Y k).1.edge i 0 ≠ (Y k).1.edge i 1)
    (hne : ∀ k k', k ≠ k' → (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      (T k).1.VertexPaired φ y z ∧ ¬ (T k').1.VertexPaired φ y z) ∧
      ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
        (Y k).1.RimJoined φ y z ∧ ¬ (Y k').1.RimJoined φ y z) :
    (Submodule.Quotient.mk (.single P 1) : G2WebSpace I R q B β h₁ h₂) =
      Submodule.Quotient.mk (∑ k, .single (T k) 1) -
        Submodule.Quotient.mk (∑ k, .single (Y k) 1) := by
  have h := mk_eq_zero_of_mem (h₁ := h₁) (h₂ := h₂)
    (Or.inr (Or.inl (Or.inr ⟨φ, P, T, Y, hφ, hP, hC, hG, hTY, hne, rfl⟩)))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub] at h
  exact sub_eq_zero.1 (by rw [← h]; abel)

/-- S8: the H-web with a double middle edge is `H⊥ - A⊥ + (q² - 1 + q⁻²)⁻¹ A∥ + (q + 1 + q⁻¹)⁻¹ H∥`,
the combination proportional to the projection onto `V(λ₂)` (both inverse coefficients enter with
the sign of `H⊥`).
Catalogue: qt-def-g2-web-space. -/
theorem g2WebSpace_doubleEdge {φ : ℂ → M} {W Hp Ap Aq Hq : Subtype (IsG2Web (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ)
    (hG : ∀ G ∈ [Hp, Ap, Aq, Hq], AgreeOffDisc φ W.1 G.1 ∧ LabelOn (φ '' closedBall 0 1) G.1 1)
    (hW : IsBlob φ W.1 2 0 4) (hWr : LabelOn (φ '' sphere 0 1) W.1 1)
    (hWd : ¬ LabelOn (φ '' closedBall 0 1) W.1 1) (hHp : IsBlob φ Hp.1 2 0 4)
    (hHq : IsBlob φ Hq.1 2 0 4) (hAp : IsArcs φ Ap.1) (hAq : IsArcs φ Aq.1)
    (hpar : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, (W.1.VertexPaired φ y z ↔
      Hq.1.VertexPaired φ y z) ∧ (W.1.VertexPaired φ y z ↔ Aq.1.RimJoined φ y z))
    (hHp' : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1, W.1.VertexPaired φ y z ∧
      ¬ Hp.1.VertexPaired φ y z)
    (hAp' : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1, W.1.VertexPaired φ y z ∧
      ¬ Ap.1.RimJoined φ y z) :
    (Submodule.Quotient.mk (.single W 1) : G2WebSpace I R q B β h₁ h₂) =
      Submodule.Quotient.mk (.single Hp 1) - Submodule.Quotient.mk (.single Ap 1) +
        (↑h₁.unit⁻¹ : R) • Submodule.Quotient.mk (.single Aq 1) +
        (↑h₂.unit⁻¹ : R) • Submodule.Quotient.mk (.single Hq 1) := by
  have h := mk_eq_zero_of_mem (h₁ := h₁) (h₂ := h₂) (Or.inr (Or.inr
    ⟨φ, W, Hp, Ap, Aq, Hq, hφ, hG, hW, hWr, hWd, hHp, hHq, hAp, hAq, hpar, hHp', hAp', rfl⟩))
  rw [← Finsupp.smul_single_one Aq, ← Finsupp.smul_single_one Hq] at h
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_smul] at h
  exact sub_eq_zero.1 (by rw [← h]; abel)

omit [Fact (Module.finrank ℝ E = 2)] in
/-- A circle picture of S1/S2 is never its own removal: `D` meets the disc, `D'` does not, so in
every S1/S2 relator `D ≠ D'`.
Catalogue: qt-def-g2-web-space. -/
theorem g2WebSpace_circle_ne {φ : ℂ → M} {D D' : Subtype (IsG2Web (I := I) B β)}
    (hD : IsBlob φ D.1 0 0 0) (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) : D ≠ D' := by
  rintro rfl
  exact hD.2.2.2.nonempty.ne_empty hD'

/-- Degenerate case: a base point marked neither `1` nor `2` carries no G2-web, so the G2-web space
is zero.
Catalogue: qt-def-g2-web-space. -/
theorem subsingleton_g2WebSpace {b : M} (hb : b ∈ B) (hβ1 : β b ≠ 1) (hβ2 : β b ≠ 2) :
    Subsingleton (G2WebSpace I R q B β h₁ h₂) := by
  have : IsEmpty (Subtype (IsG2Web (I := I) B β)) := by
    refine ⟨fun D => ?_⟩
    obtain ⟨D, -, hB, hl, hβ, -⟩ := D
    have hbV : b ∈ D.V ∩ I.boundary M := by rw [hB]; exact hb
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 ((D.valence_ext b hbV.1 hbV.2) ▸ one_pos)).1
    have hpb : D.endPt p = b := hp
    have h := hβ p (by rw [hpb]; exact hb)
    rw [hpb] at h
    rcases hl (.inl p.1) p.2 with h' | h' <;> rw [h'] at h
    exacts [hβ1 h.symm, hβ2 h.symm]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Subsingleton.elim x y]

end G2

/-- S8 against S1, S3 and S4: closing the double-edge H-web `W` of S8 along one side gives a
monogon (S3: `0`) on the left; on the right `H⊥` closes to a bigon, `A⊥` to an arc, `A∥` to a
label-`1` circle and `H∥` to a monogon, so `-(q³ + q² + q + q⁻¹ + q⁻² + q⁻³) - 1 +
(q² - 1 + q⁻²)⁻¹ (q⁵ + q⁴ + q + 1 + q⁻¹ + q⁻⁴ + q⁻⁵) = 0`. This pins the sign and value of the
`(q² - 1 + q⁻²)⁻¹` coefficient.
Catalogue: qt-def-g2-web-space. -/
theorem g2_inv_mul_circle_one {R : Type*} [CommRing R] {q : Rˣ}
    (h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2)) :
    (↑h₁.unit⁻¹ : R) * ((q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5) =
      (q : R) ^ 3 + q ^ 2 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 2 + ↑q⁻¹ ^ 3 := by
  rw [Units.inv_mul_eq_iff_eq_mul, IsUnit.unit_spec]
  linear_combination (-((q : R) + 2 * ((q : R) * ↑q⁻¹ + 1) + ↑q⁻¹ * ((q : R) * ↑q⁻¹ + 1) +
    (q : R) * ((q : R) * ↑q⁻¹ + 1) + ↑q⁻¹)) * q.mul_inv

section A2Annulus

/-- The basis `(1, i)` of `ℂ` over `ℝ`, indexed by `Fin (finrank ℝ ℂ)`. -/
noncomputable def basisOneIFinrank : Module.Basis (Fin (Module.finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The constant orientation of `ℂ` given by the basis `(1, i)`. -/
noncomputable def complexOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ where
  toFun _ := basisOneIFinrank.orientation
  eventually_det_pos _ := Filter.Eventually.of_forall fun _ b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- The chart condition of S7 is satisfiable: `exp : ℂ → ℂ` is an annulus chart positive for the
orientation of `ℂ` given by `(1, i)` (`dexp_z 1 = e^z`, `dexp_z i = i e^z`).
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
theorem isPositiveAnnulus_exp : IsPositiveAnnulus complexOrientation Complex.exp := by
  refine ⟨contMDiff_iff_contDiff.2 Complex.contDiff_exp, ?_, ?_, fun z => ?_⟩
  · rw [show (⟨0, 2 * π⟩ : ℂ) = 2 * π * Complex.I by apply Complex.ext <;> simp]
    exact Complex.exp_periodic
  · intro z hz w hw h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him : z.im = w.im + n * (2 * π) := by rw [hn]; simp
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hz.2.2, hw.2.1]
    have hn2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hz.2.1, hw.2.2]
    have : n = 0 := by
      have : n < 1 := by exact_mod_cast hn1
      have : -1 < n := by exact_mod_cast hn2
      omega
    simpa [this] using hn
  have hc : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  let f : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ _ hc).restrictScalars ℝ
  have hd : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.exp z v = Complex.exp z * v := by
    intro v
    rw [mfderiv_eq_fderiv, ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).fderiv]
    show ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z) v = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  refine ⟨(Complex.basisOneI.map f).reindex (finCongr Complex.finrank_real_complex.symm), ?_,
    fun i => ?_⟩
  · show _ = basisOneIFinrank.orientation
    rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, basisOneIFinrank,
      Module.Basis.det_reindex]
    have : ((Complex.basisOneI.map f).reindex (finCongr Complex.finrank_real_complex.symm) ∘
        finCongr Complex.finrank_real_complex.symm) =
          ![Complex.exp z, Complex.exp z * Complex.I] := by
      ext j; fin_cases j <;> simp [f]
    rw [this, Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
    simp
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.2 hc
  · have hi : (i : ℕ) < 2 := Complex.finrank_real_complex ▸ i.2
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    simp only [hd]
    split_ifs with h
    · rw [show (finCongr Complex.finrank_real_complex.symm).symm i = 0 from
        Fin.ext (by simpa using h)]
      simp [f, h]
    · rw [show (finCongr Complex.finrank_real_complex.symm).symm i = 1 from
        Fin.ext (by simp; omega)]
      simp [f, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {o : ManifoldOrientation I M}
  {D D' : WithCrossings I M (Neg.neg : SignType → SignType)}

omit [FiniteDimensional ℝ E] in
/-- Two circle cells with the same parametrisation are the same cell.
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
private theorem loop_injective {G : WithCrossings I M (Neg.neg : SignType → SignType)}
    {j j' : Fin G.nC} (h : G.loop j = G.loop j') : j = j' :=
  Sum.inr.inj (G.cell_inj (.inr j) (.inr j') 0 0 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩
    (congrFun h 0)).1

/-- S7 never applies to a web to give the same web: it changes the orientation of its circles.
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
theorem A2AnnulusRule.irrefl : ¬ A2AnnulusRule o D D := by
  rintro ⟨ψ, -, -, -, -, -, ⟨-, j₁, j₂, h₁, -, hs₁, -⟩, ⟨-, j₁', j₂', h₁', -, hs₁', -⟩⟩
  obtain rfl := loop_injective (h₁.trans h₁'.symm)
  rw [hs₁] at hs₁'
  exact absurd hs₁' (by decide)

/-- S7 reverses the inner core circle of its annulus.
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
theorem A2AnnulusRule.inner_reversed (h : A2AnnulusRule o D D') :
    ∃ (j : Fin D.nC) (j' : Fin D'.nC), D.loop j = D'.loop j' ∧
      D.label (.inr j) true = -D'.label (.inr j') true := by
  obtain ⟨ψ, -, -, -, -, -, ⟨-, j₁, -, h₁, -, hs₁, -⟩, ⟨-, j₁', -, h₁', -, hs₁', -⟩⟩ := h
  exact ⟨j₁, j₁', h₁.trans h₁'.symm, by rw [hs₁, hs₁']; decide⟩

/-- S7 reverses the outer core circle of its annulus.
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
theorem A2AnnulusRule.outer_reversed (h : A2AnnulusRule o D D') :
    ∃ (j : Fin D.nC) (j' : Fin D'.nC), D.loop j = D'.loop j' ∧
      D.label (.inr j) true = -D'.label (.inr j') true := by
  obtain ⟨ψ, -, -, -, -, -, ⟨-, -, j₂, -, h₂, -, hs₂⟩, ⟨-, -, j₂', -, h₂', -, hs₂'⟩⟩ := h
  exact ⟨j₂, j₂', h₂.trans h₂'.symm, by rw [hs₂, hs₂']; decide⟩

/-- The left side of S7 has its inner core circle counterclockwise for the orientation (the
direction convention of the rule).
Catalogue: qt-con-additional-annulus-reduction-rule-s7-for-a2-webs. -/
theorem A2AnnulusRule.exists_inner_pos (h : A2AnnulusRule o D D') :
    ∃ ψ : ℂ → M, IsPositiveAnnulus o ψ ∧
      ∃ j, D.loop j = (fun t : ℝ => ψ ⟨-1 / 2, 2 * π * t⟩) ∧ D.label (.inr j) true = 1 := by
  obtain ⟨ψ, hψ, -, -, -, -, ⟨-, j₁, -, h₁, -, hs₁, -⟩, -⟩ := h
  exact ⟨ψ, hψ, j₁, h₁, hs₁⟩

end A2Annulus

end Kuperberg
