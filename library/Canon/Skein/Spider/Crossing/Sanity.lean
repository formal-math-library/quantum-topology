import Canon.Skein.Spider.Crossing

open Set Metric LabeledManifoldGraph LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff TensorProduct

namespace Kuperberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section A2

/-- Agreement: every A2 crossing relation is Sikora–Westbury's crossing relation T6, so the A2
spider with crossings is `A2WebSpace`.
Catalogue: qt-con-crossings-in-the-a2-spider. -/
theorem a2CrossingRelations_subset [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {R : Type*} [Ring R] (t : Rˣ) (o : ManifoldOrientation I M) (B : Set M) (ε : M → SignType) :
    a2CrossingRelations I R t o B ε ⊆ a2Relations I R t o B ε := by
  rintro x ⟨φ, D, D₁, D₂, s, hφ, h₁, h₂, hD, hs, hA, hH, rfl⟩
  exact Or.inr ⟨φ, D, D₁, D₂, s, hφ, h₁, h₂, hD, hs, hA, hH, rfl⟩

/-- Test (braiding): the right-handed A2 crossing `a S + b H`, with `H² = -[2] H`, acts on the
`Λ²V₊ ≅ V₋` summand by `a - [2] b = -q^{2/3}` (`t = q^{1/6}`, `[2] = t³ + t⁻³`), the eigenvalue
of `Ř⁻¹` of `U_q(sl₃)`; on `S²V₊` it acts by `a = q^{-1/3}`.
Catalogue: qt-con-crossings-in-the-a2-spider. -/
theorem a2CrossingCoeff_eigen {R : Type*} [CommRing R] (t : Rˣ) :
    (a2CrossingCoeff R t 1).1 - ((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) * (a2CrossingCoeff R t 1).2 =
      -(t : R) ^ 4 := by
  have h1 : ((t ^ (-2 * ((1 : SignType) : ℤ)) : Rˣ) : R) = (↑t⁻¹ : R) ^ 2 := by
    rw [SignType.coe_one, mul_one, zpow_neg, zpow_two, mul_inv_rev, Units.val_mul, sq]
  have h2 : ((t ^ ((1 : SignType) : ℤ) : Rˣ) : R) = t := by
    rw [SignType.coe_one, zpow_one]
  have ht : (t : R) * ↑t⁻¹ = 1 := t.mul_inv
  simp only [a2CrossingCoeff, h1, h2]
  linear_combination (-(↑t⁻¹ : R) ^ 2) * ht

/-- Characterisation (Reidemeister II): the crossings `c₊ = (a, b)`, `c₋ = (a', b')` of opposite
signs compose to the identity, `(a S + b H)(a' S + b' H) = S`: `a a' = 1` and
`a b' + a' b - [2] b b' = 0`.
Catalogue: qt-con-crossings-in-the-a2-spider. -/
theorem a2CrossingCoeff_reidemeisterTwo {R : Type*} [CommRing R] (t : Rˣ) :
    (a2CrossingCoeff R t 1).1 * (a2CrossingCoeff R t (-1)).1 = 1 ∧
      (a2CrossingCoeff R t 1).1 * (a2CrossingCoeff R t (-1)).2 +
        (a2CrossingCoeff R t (-1)).1 * (a2CrossingCoeff R t 1).2 -
        ((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) *
          ((a2CrossingCoeff R t 1).2 * (a2CrossingCoeff R t (-1)).2) = 0 := by
  have h1 : ((t ^ (-2 * ((1 : SignType) : ℤ)) : Rˣ) : R) = (↑t⁻¹ : R) ^ 2 := by
    rw [SignType.coe_one, mul_one, zpow_neg, zpow_two, mul_inv_rev, Units.val_mul, sq]
  have h2 : ((t ^ ((1 : SignType) : ℤ) : Rˣ) : R) = t := by
    rw [SignType.coe_one, zpow_one]
  have h3 : ((t ^ (-2 * ((-1 : SignType) : ℤ)) : Rˣ) : R) = (t : R) ^ 2 := by
    rw [SignType.coe_neg_one, show (-2 : ℤ) * -1 = 2 by norm_num, zpow_two, Units.val_mul, sq]
  have h4 : ((t ^ ((-1 : SignType) : ℤ) : Rˣ) : R) = ↑t⁻¹ := by
    rw [SignType.coe_neg_one, zpow_neg_one]
  have ht : (t : R) * ↑t⁻¹ = 1 := t.mul_inv
  simp only [a2CrossingCoeff, h1, h2, h3, h4]
  constructor
  · linear_combination ((t : R) * ↑t⁻¹ + 1) * ht
  · linear_combination (-((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3)) * ht

/-- Characterisation: no A2 crossing relation is `0`, since the crossing web is neither its
smoothing (vertex-free in the disc) nor its H-web (crossing-free in the disc).
Catalogue: qt-con-crossings-in-the-a2-spider. -/
theorem a2CrossingRelations_ne_zero [FiniteDimensional ℝ E] {R : Type*} [Ring R] [Nontrivial R]
    (t : Rˣ) (o : ManifoldOrientation I M) (B : Set M) (ε : M → SignType)
    {x : Subtype (IsA2Web (I := I) B ε) →₀ R} (hx : x ∈ a2CrossingRelations I R t o B ε) :
    x ≠ 0 := by
  obtain ⟨φ, D, D₁, D₂, s, -, -, -, hD, -, hA, hH, rfl⟩ := hx
  have h₁ : D₁ ≠ D := by
    rintro rfl
    have h1 := hD.1
    rw [hA.1, Set.ncard_empty] at h1
    exact zero_ne_one h1
  have h₂ : D₂ ≠ D := by
    rintro rfl
    have h1 := hD.2.1
    rw [hH.2.1] at h1
    exact zero_ne_one h1
  intro h0
  have h1 := congrArg (fun f ↦ f D) h0
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, ne_eq, h₁, not_false_eq_true,
    Finsupp.single_eq_of_ne', sub_zero, h₂, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at h1

end A2

section B2

variable {R : Type*} [CommRing R] (t : Rˣ) (h : IsUnit ((t : R) + ↑t⁻¹))

/-- Test (braiding): on the `V₂` summand of `V₁ ⊗ V₁`, where `W² = -[2]² W` and the smoothings
act by `1`, `0`, the `(1,1)` crossing acts by `c₁ - c₃ [2]² = q^{-1/2}` (`t = q^{1/2}`).
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossingCoeff_eigen_five :
    (b2CrossingCoeff R t h).1 - (b2CrossingCoeff R t h).2.2 * ((t : R) + ↑t⁻¹) ^ 2 = ↑t⁻¹ := by
  have hu : (↑h.unit⁻¹ : R) * ((t : R) + ↑t⁻¹) = 1 := h.val_inv_mul
  simp only [b2CrossingCoeff]
  linear_combination ((t : R) + ↑t⁻¹) * hu

/-- Test (braiding): on the trivial summand of `V₁ ⊗ V₁`, where the cup-cap `S_B` acts by the
circle value `δ₁ = -(q² + q + q⁻¹ + q⁻²)`, the `(1,1)` crossing acts by `c₁ + c₂ δ₁ = q^{-5/2}`;
with `c₁ = -q^{1/2}` on `S²V₁` and `q^{-1/2}` on `V₂` this is the spectrum of `-Ř` of `U_q(sp₄)`.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossingCoeff_eigen_one :
    (b2CrossingCoeff R t h).1 - (b2CrossingCoeff R t h).2.1 *
      ((t : R) ^ 4 + (t : R) ^ 2 + (↑t⁻¹ : R) ^ 2 + (↑t⁻¹ : R) ^ 4) = (↑t⁻¹ : R) ^ 5 := by
  have hu : (↑h.unit⁻¹ : R) * ((t : R) + ↑t⁻¹) = 1 := h.val_inv_mul
  have ht : (t : R) * ↑t⁻¹ = 1 := t.mul_inv
  simp only [b2CrossingCoeff]
  linear_combination (↑t⁻¹ : R) ^ 2 * ((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) * hu +
    ((t : R) * ((t : R) * ↑t⁻¹ + 1) -
      (↑t⁻¹ : R) ^ 2 * (↑h.unit⁻¹ : R) * ((t : R) ^ 2 + (↑t⁻¹ : R) ^ 2)) * ht

/-- Characterisation: in a web space imposing the B2 crossings, a `(1,1)` crossing equals
`c₁ S_A + c₂ S_B + c₃ W`, `S_A` its `-1`-smoothing (the one Kauffman's `A` multiplies).
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2_mk_crossing [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
    {P : WithCrossings I M (id : ℕ → ℕ) → Prop} {φ : ℂ → M} {D S₀ S₁ W : Subtype P}
    (hφ : IsOrientedEmbeddedDisc o φ) (h₀ : AgreeOffDisc φ D.1 S₀.1) (h₁ : AgreeOffDisc φ D.1 S₁.1)
    (hW : AgreeOffDisc φ D.1 W.1) (hD : IsBlob φ D.1 1 1 4)
    (hl : LabelOn (φ '' closedBall 0 1) D.1 1) (hA : IsSmoothing φ D.1 S₀.1 (-1))
    (hB : IsSmoothing φ D.1 S₁.1 1) (hWb : IsBlob φ W.1 2 0 4)
    (hWl : LabelOn (φ '' sphere 0 1) W.1 1) (hWv : ∀ v ∈ W.1.V ∩ φ '' closedBall 0 1,
      IsB2Vertex W.1 v)
    (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (W.1.VertexPaired φ y z ↔ S₁.1.RimJoined φ y z)) :
    (Submodule.Quotient.mk (.single D 1) : WebQuotient R P (b2CrossingRelations I R t h o P)) =
      Submodule.Quotient.mk (.single S₀ (b2CrossingCoeff R t h).1 +
        .single S₁ (b2CrossingCoeff R t h).2.1 + .single W (b2CrossingCoeff R t h).2.2) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span
    (Or.inr ⟨φ, D, S₀, S₁, W, hφ, h₀, h₁, hW, hD, hl, hA, hB, hWb, hWl, hWv, hp, ?_⟩)
  abel

/-- Agreement: a crossing-free B2-web is a B2-web with crossings.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem isB2CrossWeb_of_isB2Web {B : Set M} {β : M → ℕ} {D : WithCrossings I M (id : ℕ → ℕ)}
    (hD : IsB2Web B β D) : IsB2CrossWeb B β D :=
  ⟨hD.2.1, hD.2.2.1, hD.2.2.2.1, fun _ hp ↦ absurd (hD.1 ▸ hp) (Set.notMem_empty _),
    fun v hv ↦ Or.inr (hD.2.2.2.2 v hv)⟩

/-- Non-instance: a diagram with a cell labeled `3` is not a B2-web with crossings.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem not_isB2CrossWeb_of_label_eq_three {B : Set M} {β : M → ℕ}
    {D : WithCrossings I M (id : ℕ → ℕ)} {c : Fin D.nE ⊕ Fin D.nC} {b : Bool}
    (hc : D.label c b = 3) : ¬ IsB2CrossWeb B β D := by
  rintro ⟨-, hl, -⟩
  rcases hl c b with h | h <;> rw [hc] at h <;> exact absurd h (by norm_num)

/-- Non-instance: a diagram with a crossing end labeled `2` (a crossing involving a double strand)
is not a B2-web with crossings, so `B2CrossWebSpace` has no unexpanded double-strand crossings.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem not_isB2CrossWeb_of_crossing_label_eq_two {B : Set M} {β : M → ℕ}
    {D : WithCrossings I M (id : ℕ → ℕ)} {p : Fin D.nE × Bool} (hp : D.endPt p ∈ D.X)
    (h2 : D.label (.inl p.1) p.2 = 2) : ¬ IsB2CrossWeb B β D := by
  rintro ⟨-, -, -, hX, -⟩
  rw [hX p hp] at h2
  exact absurd h2 (by norm_num)

/-- Degenerate: among crossing-free B2-webs there is no B2 crossing relation.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossingRelations_isB2Web_eq_empty [FiniteDimensional ℝ E]
    (o : ManifoldOrientation I M) (B : Set M) (β : M → ℕ) :
    b2CrossingRelations I R t h o (IsB2Web (I := I) B β) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨φ, D, -, -, -, -, -, -, -, hD, -⟩
  have h1 := hD.2.1
  rw [D.2.1, Set.empty_inter, Set.ncard_empty] at h1
  exact zero_ne_one h1

/-- Characterisation: no B2 crossing relation is `0`, since the crossing web is neither of its
smoothings (vertex-free in the disc) nor its double-edge web (crossing-free in the disc).
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossingRelations_ne_zero [FiniteDimensional ℝ E] [Nontrivial R]
    {o : ManifoldOrientation I M} {P : WithCrossings I M (id : ℕ → ℕ) → Prop}
    {x : Subtype P →₀ R} (hx : x ∈ b2CrossingRelations I R t h o P) : x ≠ 0 := by
  obtain ⟨φ, D, S₀, S₁, W, -, -, -, -, hD, -, hA, hB, hW, -, -, -, rfl⟩ := hx
  have h₀ : S₀ ≠ D := by
    rintro rfl
    have h1 := hD.1
    rw [hA.1.1, Set.ncard_empty] at h1
    exact zero_ne_one h1
  have h₁ : S₁ ≠ D := by
    rintro rfl
    have h1 := hD.1
    rw [hB.1.1, Set.ncard_empty] at h1
    exact zero_ne_one h1
  have h₂ : W ≠ D := by
    rintro rfl
    have h1 := hD.2.1
    rw [hW.2.1] at h1
    exact zero_ne_one h1
  intro h0
  have h1 := congrArg (fun f ↦ f D) h0
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, ne_eq, h₀, not_false_eq_true,
    Finsupp.single_eq_of_ne', sub_zero, h₁, h₂, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at h1

/-- Characterisation (Reidemeister II): in `span(Id, E, W_v)` (`E` the cup-cap, `W_v` the
double-edge web) with `E² = δ₁ E`, `W_v² = -[2]² W_v`, `E W_v = W_v E = 0`, the mirror crossing
`c₁ E + c₂ Id + c₃ W_h`, rewritten by T6 as `W_h = W_v - E + Id`, inverts the `(1,1)` crossing
`c₁ Id + c₂ E + c₃ W_v`: the eigenvalues on `S²V₁`, `V₂` and the trivial summand multiply to `1`.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossingCoeff_reidemeisterTwo :
    let c := b2CrossingCoeff R t h
    let δ : R := -((t : R) ^ 4 + (t : R) ^ 2 + (↑t⁻¹ : R) ^ 2 + (↑t⁻¹ : R) ^ 4)
    let b2 : R := ((t : R) + ↑t⁻¹) ^ 2
    let e₁ := c.1; let e₂ := c.1 - c.2.2 * b2; let e₃ := c.1 + c.2.1 * δ
    let f₁ := c.2.1 + c.2.2; let f₂ := c.2.1 + c.2.2 - c.2.2 * b2
    let f₃ := c.2.1 + c.2.2 + (c.1 - c.2.2) * δ
    e₁ * f₁ = 1 ∧ e₂ * f₂ = 1 ∧ e₃ * f₃ = 1 := by
  intro c δ b2 e₁ e₂ e₃ f₁ f₂ f₃
  set w : R := ↑t⁻¹ with hw
  set u : R := ↑h.unit⁻¹ with hu'
  have ht : (t : R) * w = 1 := t.mul_inv
  have hu : u * ((t : R) + w) = 1 := h.val_inv_mul
  have hc : c = (-(t : R), -(w ^ 2 * u), -u) := by simp only [c, b2CrossingCoeff, hw, hu']
  have he₂ : e₂ = w := by
    simp only [e₂, b2, hc]; linear_combination ((t : R) + w) * hu
  have hf₁ : f₁ = -w := by
    simp only [f₁, hc]; linear_combination (-w) * hu + u * ht
  have hf₂ : f₂ = t := by
    simp only [f₂, b2, hc]; linear_combination (t : R) * hu + u * ht
  have he₃ : e₃ = w ^ 5 := by
    simp only [e₃, δ, hc]
    linear_combination w ^ 2 * ((t : R) ^ 3 + w ^ 3) * hu +
      ((t : R) * ((t : R) * w + 1) - w ^ 2 * u * ((t : R) ^ 2 + w ^ 2)) * ht
  have hf₃ : f₃ = (t : R) ^ 5 := by
    simp only [f₃, δ, hc]
    linear_combination (-(w + (t : R) ^ 3 + w ^ 3)) * hu +
      (u + w + w ^ 3 + u * ((t : R) ^ 2 + w ^ 2)) * ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [e₁, hc, hf₁]; linear_combination ht
  · rw [he₂, hf₂]; linear_combination ht
  · rw [he₃, hf₃]
    linear_combination ((t : R) ^ 4 * w ^ 4 + (t : R) ^ 3 * w ^ 3 + (t : R) ^ 2 * w ^ 2 +
      (t : R) * w + 1) * ht

/-- Agreement: T6 over the crossing-free B2-webs is Sikora–Westbury's `b2SquareRelations`.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2SquareRelationsOn_isB2Web [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {R : Type*} [Ring R] (B : Set M) (β : M → ℕ) :
    b2SquareRelationsOn I R (IsB2Web (I := I) B β) = b2SquareRelations I R B β :=
  rfl

/-- Characterisation: in the B2 spider with crossings a `(1,1)` crossing equals
`c₁ S_A + c₂ S_B + c₃ W`.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossWebSpace_mk_crossing [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation I M} {B : Set M} {β : M → ℕ} {φ : ℂ → M}
    {D S₀ S₁ W : Subtype (IsB2CrossWeb (I := I) B β)}
    (hφ : IsOrientedEmbeddedDisc o φ) (h₀ : AgreeOffDisc φ D.1 S₀.1) (h₁ : AgreeOffDisc φ D.1 S₁.1)
    (hW : AgreeOffDisc φ D.1 W.1) (hD : IsBlob φ D.1 1 1 4)
    (hl : LabelOn (φ '' closedBall 0 1) D.1 1) (hA : IsSmoothing φ D.1 S₀.1 (-1))
    (hB : IsSmoothing φ D.1 S₁.1 1) (hWb : IsBlob φ W.1 2 0 4)
    (hWl : LabelOn (φ '' sphere 0 1) W.1 1) (hWv : ∀ v ∈ W.1.V ∩ φ '' closedBall 0 1,
      IsB2Vertex W.1 v)
    (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z →
      (W.1.VertexPaired φ y z ↔ S₁.1.RimJoined φ y z)) :
    (Submodule.Quotient.mk (.single D 1) : B2CrossWebSpace I R t h o B β) =
      Submodule.Quotient.mk (.single S₀ (b2CrossingCoeff R t h).1 +
        .single S₁ (b2CrossingCoeff R t h).2.1 + .single W (b2CrossingCoeff R t h).2.2) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inr (Or.inr
    ⟨φ, D, S₀, S₁, W, hφ, h₀, h₁, hW, hD, hl, hA, hB, hWb, hWl, hWv, hp, ?_⟩))
  abel

/-- Test (normalisation `q = t²`): in the B2 spider with crossings a single-strand circle in a
smooth disc is `δ₁ = -(t⁴ + t² + t⁻² + t⁻⁴) = -(q² + q + q⁻¹ + q⁻²)` times the web without it,
the circle value that the eigenvalue `q^{-5/2}` of the `(1,1)` crossing uses.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossWebSpace_mk_circle [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation I M) {B : Set M} {β : M → ℕ} {φ : ℂ → M}
    {D D' : Subtype (IsB2CrossWeb (I := I) B β)} (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ)
    (hA : AgreeOffDisc φ D.1 D'.1) (hD : IsBlob φ D.1 0 0 0)
    (hl : LabelOn (φ '' closedBall 0 1) D.1 1) (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    (Submodule.Quotient.mk (.single D 1) : B2CrossWebSpace I R t h o B β) =
      Submodule.Quotient.mk (.single D'
        (-((t : R) ^ 4 + (t : R) ^ 2 + (↑t⁻¹ : R) ^ 2 + (↑t⁻¹ : R) ^ 4))) := by
  rw [Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl
    ⟨φ, D, D', 1, hφ, hA, hD, hl, hD', ?_⟩)))))
  simp only [↓reduceIte, ← inv_pow, Units.val_pow_eq_pow_val]
  congr 2
  ring

/-- Characterisation (T6): in the B2 spider with crossings, for double-edge webs `W₀`, `W₁`
pairing the four single rim points in the two ways and the arcs `A₀`, `A₁` with the same
pairings, `W₀ - W₁ = A₀ - A₁`; so `X = W - A` is well defined there.
Catalogue: qt-con-crossings-in-the-b2-spider. -/
theorem b2CrossWebSpace_mk_square [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation I M) {B : Set M} {β : M → ℕ} {φ : ℂ → M}
    {W₀ W₁ A₀ A₁ : Subtype (IsB2CrossWeb (I := I) B β)}
    (hφ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ) (h₁ : AgreeOffDisc φ W₀.1 W₁.1)
    (h₂ : AgreeOffDisc φ W₀.1 A₀.1) (h₃ : AgreeOffDisc φ W₀.1 A₁.1) (hW₀ : IsBlob φ W₀.1 2 0 4)
    (hW₁ : IsBlob φ W₁.1 2 0 4) (hl : LabelOn (φ '' sphere 0 1) W₀.1 1) (hA₀ : IsArcs φ A₀.1)
    (hA₁ : IsArcs φ A₁.1) (hp : ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1,
      (W₀.1.VertexPaired φ y z ↔ A₀.1.RimJoined φ y z) ∧
        (W₁.1.VertexPaired φ y z ↔ A₁.1.RimJoined φ y z))
    (hd : ∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      W₀.1.VertexPaired φ y z ∧ ¬ W₁.1.VertexPaired φ y z) :
    (Submodule.Quotient.mk (.single W₀ 1) - Submodule.Quotient.mk (.single W₁ 1) :
      B2CrossWebSpace I R t h o B β) =
      Submodule.Quotient.mk (.single A₀ 1) - Submodule.Quotient.mk (.single A₁ 1) := by
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  refine Submodule.subset_span (Or.inr (Or.inl (Or.inr
    ⟨φ, W₀, W₁, A₀, A₁, hφ, h₁, h₂, h₃, hW₀, hW₁, hl, hA₀, hA₁, hp, hd, ?_⟩)))
  abel

end B2

end Kuperberg
