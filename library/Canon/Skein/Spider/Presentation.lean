import Canon.Skein.Web.Kuperberg


open Set Metric
open scoped Manifold ContDiff Real

namespace LabeledManifoldGraph.WithCrossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def IsG2Vertex (D : WithCrossings I M (id : ℕ → ℕ)) (v : M) : Prop :=
  D.valence v = 3 ∧ Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} ≤ 1

def IsG2Web (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  D.X = ∅ ∧ D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧
    ∀ v ∈ D.V \ I.boundary M, IsG2Vertex D v

def IsDoubleEdgeContraction (b2 : Bool) (φ : ℂ → M) (D D' : WithCrossings I M (id : ℕ → ℕ)) :
    Prop :=
  Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ D D' ∧ IsBlob φ D 2 0 4 ∧
    LabelOn (φ '' sphere 0 1) D 1 ∧ (∀ v ∈ D.V ∩ φ '' closedBall 0 1, IsB2Vertex D v) ∧
    LabelOn (φ '' closedBall 0 1) D' 1 ∧ if b2 then IsBlob φ D' 1 0 4 else IsBlob φ D' 2 0 4 ∧
      ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z → D.VertexPaired φ y z →
        ¬ D'.VertexPaired φ y z

def HasExteriorAngle (α : ℕ → ℕ → ℕ → ℤ) (D : WithCrossings I M (id : ℕ → ℕ)) (C : Set M)
    (θ : ℤ) : Prop :=
  θ = 0 ∧ (∃ j, D.IsZeroGon j C) ∨ ∃ (n : ℕ) (w : Fin n → Fin D.nE) (φ : ℂ → M) (r : Fin n → Bool),
    D.IsInternalFace C ∧ ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
    φ '' ball 0 1 = C ∧ (∀ U ⊆ ball 0 1, IsOpen U → IsOpen (φ '' U)) ∧
    φ '' sphere 0 1 ⊆ ⋃ k, D.edge (w k) '' Icc 0 1 ∧ (∀ k : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
      φ (Circle.exp (2 * π * (((k : ℕ) + s) / n)) : ℂ) = D.edge (w k) (if r k then 1 - s else s)) ∧
    θ = ∑ k, (180 - α (Nat.card {p // D.endPt p = D.endPt (w k, !r k) ∧ D.label (.inl p.1) p.2 = 2})
      (D.label (.inl (w k)) true) (D.label (.inl (w (finRotate n k))) true))

def IsEllipticFace (α : ℕ → ℕ → ℕ → ℤ) (D : WithCrossings I M (id : ℕ → ℕ)) (C : Set M) : Prop :=
  ∃ θ < 360, HasExteriorAngle α D C θ

def IsFlatFace (α : ℕ → ℕ → ℕ → ℤ) (D : WithCrossings I M (id : ℕ → ℕ)) (C : Set M) : Prop :=
  HasExteriorAngle α D C 360

def IsMirror {Λ : Type*} {τ : Λ → Λ} (r : M → M) (κ : Λ → Λ) (D D' : WithCrossings I M τ) :
    Prop :=
  ∃ (e : Fin D.nE ≃ Fin D'.nE) (f : Fin D.nC ≃ Fin D'.nC),
    (∀ c, ∀ t ∈ D.dom c, D'.path (Sum.map e f c) t = r (D.path c t)) ∧
    (∀ c b, D'.label (Sum.map e f c) b = κ (D.label c b)) ∧ D'.V = r '' D.V ∧ D'.X = r '' D.X ∧
    ∀ i b, D'.over (e i, b) = D.over (i, b)

def IsHermitianAdjoint {Λ : Type*} {τ : Λ → Λ} {R : Type*} [AddCommMonoid R] [Star R]
    (r : M → M) (κ : Λ → Λ) (x y : WithCrossings I M τ →₀ R) : Prop :=
  ∃ m : WithCrossings I M τ → WithCrossings I M τ, (∀ D ∈ x.support, IsMirror r κ D (m D)) ∧
    y = x.sum fun D c ↦ .single (m D) (star c)

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

def vPlus : SignType := 1

def vMinus : SignType := -1

def vOne : ℕ := 1

def vTwo : ℕ := 2

def b2FormalAngle (_d l l' : ℕ) : ℤ := if l = 1 ∧ l' = 1 then 90 else 135

def g2FormalAngle (d l l' : ℕ) : ℤ := if l = 1 ∧ l' = 1 then (if d = 0 then 120 else 60) else 150

section B2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*) [Ring R] (q : Rˣ) (B : Set M) (β : M → ℕ)

def b2TetravalentRelations : Set (Subtype (IsB2ExtWeb (I := I) B β) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (W X A : Subtype (IsB2ExtWeb (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ W.1 X.1 ∧ AgreeOffDisc φ W.1 A.1 ∧
    IsBlob φ W.1 2 0 4 ∧ LabelOn (φ '' sphere 0 1) W.1 1 ∧
    (∀ v ∈ W.1.V ∩ φ '' closedBall 0 1, IsB2Vertex W.1 v) ∧ IsBlob φ X.1 1 0 4 ∧
    LabelOn (φ '' closedBall 0 1) X.1 1 ∧ IsArcs φ A.1 ∧ (∀ y ∈ φ '' sphere 0 1,
      ∀ z ∈ φ '' sphere 0 1, y ≠ z → (A.1.RimJoined φ y z ↔ W.1.VertexPaired φ y z)) ∧
    x = .single X 1 - .single W 1 + .single A 1}

abbrev B2TetravalentWebSpace : Type _ :=
  WebQuotient R (IsB2ExtWeb (I := I) B β)
    (b2Relations I R q (IsB2ExtWeb (I := I) B β) ∪ b2TetravalentRelations I R B β)

end B2

section G2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*) [Ring R] (q : Rˣ) (B : Set M) (β : M → ℕ)

/-- The relations of the G2 spider that make a web a multiple of another one: a circle of either
kind is a number, a face with one side is zero, a face with two single sides on a single or on a
double strand is a multiple of that strand, and a face with three single sides and single legs is a
multiple of a vertex.

The source's list (4) has no relation for the face with two sides on a double strand. That face has
a value too, since the webs without small faces are a basis, and the value here is the one that
agrees with the double circle and with the relation for a double edge. -/
def g2FaceRelations [Fact (Module.finrank ℝ E = 2)] : Set (Subtype (IsG2Web (I := I) B β) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsG2Web (I := I) B β)) (l : ℕ),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 0 0 0 ∧
    LabelOn (φ '' closedBall 0 1) D.1 l ∧ D'.1.support ∩ φ '' closedBall 0 1 = ∅ ∧
    x = .single D 1 - .single D' (if l = 1 then (q : R) ^ 5 + q ^ 4 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 4 +
      ↑q⁻¹ ^ 5 else (q : R) ^ 9 + q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q + 2 + ↑q⁻¹ + ↑q⁻¹ ^ 3 +
        ↑q⁻¹ ^ 4 + ↑q⁻¹ ^ 5 + ↑q⁻¹ ^ 6 + ↑q⁻¹ ^ 9)} ∪
  {x | ∃ (φ : ℂ → M) (D : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ D.1.RimTransverse φ ∧
    Disjoint D.1.V (φ '' sphere 0 1) ∧ IsBlob φ D.1 1 0 1 ∧ x = .single D 1} ∪
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 2 0 2 ∧
    LabelOn (φ '' closedBall 0 1) D.1 1 ∧ (∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 2) ∧
    IsArcs φ D'.1 ∧ x = .single D 1 + .single D' ((q : R) ^ 3 + q ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2 +
      ↑q⁻¹ ^ 3)} ∪
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 2 0 2 ∧
    LabelOn (φ '' sphere 0 1) D.1 2 ∧ (∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 2) ∧
    IsArcs φ D'.1 ∧ x = .single D 1 + .single D' ((q : R) + 2 + ↑q⁻¹)} ∪
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 3 0 3 ∧
    LabelOn (φ '' closedBall 0 1) D.1 1 ∧ (∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 3) ∧
    IsBlob φ D'.1 1 0 3 ∧ LabelOn (φ '' closedBall 0 1) D'.1 1 ∧
    x = .single D 1 - .single D' ((q : R) ^ 2 + 1 + ↑q⁻¹ ^ 2)}

/-- The relations of the G2 spider that make a web a combination of several: a face with four single
sides, one with five, and a double edge between two vertices whose other edges are single. The
signs are the ones that agree with the other relations: a pentagon is the sum of the five trees on its
legs less the sum of the five pictures of a strand beside a vertex, and the combination for a double
edge vanishes when two neighbouring legs on one side of it are joined. -/
def g2WebRelations [Fact (Module.finrank ℝ E = 2)] (h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2))
    (h₂ : IsUnit ((q : R) + 1 + ↑q⁻¹)) : Set (Subtype (IsG2Web (I := I) B β) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D H₀ H₁ A₀ A₁ : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ (∀ G ∈ [H₀, H₁, A₀, A₁], AgreeOffDisc φ D.1 G.1 ∧
      LabelOn (φ '' closedBall 0 1) G.1 1) ∧ IsBlob φ D.1 4 0 4 ∧
    LabelOn (φ '' closedBall 0 1) D.1 1 ∧ (∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 4) ∧
    IsBlob φ H₀.1 2 0 4 ∧ IsBlob φ H₁.1 2 0 4 ∧ IsArcs φ A₀.1 ∧ IsArcs φ A₁.1 ∧
    (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1, H₀.1.VertexPaired φ y z ∧
      ¬ H₁.1.VertexPaired φ y z) ∧ (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      A₀.1.RimJoined φ y z ∧ ¬ A₁.1.RimJoined φ y z) ∧ x = .single D 1 +
      .single H₀ ((q : R) + ↑q⁻¹) + .single H₁ ((q : R) + ↑q⁻¹) -
      .single A₀ ((q : R) + 1 + ↑q⁻¹) - .single A₁ ((q : R) + 1 + ↑q⁻¹)} ∪
  {x | ∃ (φ : ℂ → M) (P : Subtype (IsG2Web (I := I) B β))
      (T Y : Fin 5 → Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ IsBlob φ P.1 5 0 5 ∧
    (∃ C ⊆ φ '' ball 0 1, P.1.IsTrueNGon C 5) ∧ (∀ G ∈ P :: List.ofFn T ++ List.ofFn Y,
      AgreeOffDisc φ P.1 G.1 ∧ LabelOn (φ '' closedBall 0 1) G.1 1) ∧
    (∀ k, IsBlob φ (T k).1 3 0 5 ∧ ((Y k).1.V ∩ φ '' closedBall 0 1).ncard = 1 ∧
      ((Y k).1.support ∩ φ '' sphere 0 1).encard = 5 ∧
      LocalMove.RimReached (Y k).1 (φ '' closedBall 0 1) (φ '' sphere 0 1) ∧
      ∀ i, (Y k).1.edge i 0 ∈ φ '' closedBall 0 1 → (Y k).1.edge i 0 ≠ (Y k).1.edge i 1) ∧
    (∀ k k', k ≠ k' → (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      (T k).1.VertexPaired φ y z ∧ ¬ (T k').1.VertexPaired φ y z) ∧
      ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
        (Y k).1.RimJoined φ y z ∧ ¬ (Y k').1.RimJoined φ y z) ∧
    x = .single P 1 - ∑ k, .single (T k) 1 + ∑ k, .single (Y k) 1} ∪
  {x | ∃ (φ : ℂ → M) (W Hp Ap Aq Hq : Subtype (IsG2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧ (∀ G ∈ [Hp, Ap, Aq, Hq], AgreeOffDisc φ W.1 G.1 ∧
      LabelOn (φ '' closedBall 0 1) G.1 1) ∧ IsBlob φ W.1 2 0 4 ∧
    LabelOn (φ '' sphere 0 1) W.1 1 ∧ ¬ LabelOn (φ '' closedBall 0 1) W.1 1 ∧
    IsBlob φ Hp.1 2 0 4 ∧ IsBlob φ Hq.1 2 0 4 ∧ IsArcs φ Ap.1 ∧ IsArcs φ Aq.1 ∧
    (∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, (W.1.VertexPaired φ y z ↔
      Hq.1.VertexPaired φ y z) ∧ (W.1.VertexPaired φ y z ↔ Aq.1.RimJoined φ y z)) ∧
    (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1, W.1.VertexPaired φ y z ∧
      ¬ Hp.1.VertexPaired φ y z) ∧ (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      W.1.VertexPaired φ y z ∧ ¬ Ap.1.RimJoined φ y z) ∧
    x = .single W 1 - .single Hp 1 + .single Ap 1 - .single Aq (↑h₁.unit⁻¹ : R) -
      .single Hq (↑h₂.unit⁻¹ : R)}

/-- The relations of the G2 spider, for webs drawn in a surface with ends `B` on its boundary: the
values of the two circles, of the faces with at most five single sides and single legs, of the face
with two sides on a double strand and of a double edge inside the web. The last has the inverses of
`q² - 1 + q⁻²` and `q + 1 + q⁻¹` as coefficients. The value of the face on a double strand is not in
the source's list (4). -/
def g2Relations [Fact (Module.finrank ℝ E = 2)] (h₁ : IsUnit ((q : R) ^ 2 - 1 + ↑q⁻¹ ^ 2))
    (h₂ : IsUnit ((q : R) + 1 + ↑q⁻¹)) : Set (Subtype (IsG2Web (I := I) B β) →₀ R) :=
  g2FaceRelations I R q B β ∪ g2WebRelations I R q B β h₁ h₂

end G2

end Kuperberg
