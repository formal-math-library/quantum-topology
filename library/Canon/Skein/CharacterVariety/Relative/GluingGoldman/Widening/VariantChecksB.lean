import Canon.Skein.CharacterVariety.Relative

noncomputable section

open Set unitInterval CategoryTheory MvPolynomial Matrix.SpecialLinearGroup LieAlgebra.SpecialLinear
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  (k : Type*) [Field k]

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

open Classical in
/-- `{·,·}_o`: a bilinear antisymmetric bracket on `O_A`, Leibniz in its
second argument, given on the `X_{α,i,j}` by the generalized Goldman formula for arcs in
transverse position (meeting `A` only at their ends, no common end, transverse crossings in `Σ̊`):
`r_{±}` the r-matrices, `2(X, Y) = ⟨X ⊗ Y, r₊ + r₋⟩`, `ε(v) = crossingSign`,
`ε(v₁, v₂) = boundaryPairSign`. The Jacobi identity is not imposed (it holds for the bracket the
formula determines). The field `k` is algebraically closed of characteristic `0` (the source's
`ℂ`; `⅟2` of `r_±` from `invertibleTwo`): over `𝔽_q`, `g^q = g` on the `k`-points and Leibniz
force `{f, g} = 0`, against the formula. -/
structure RelativeGoldmanBracketOld [IsAlgClosed k] [CharZero k]
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1))
    (ε : S.Edge → ℤˣ) where
  /-- The bracket `{f, g}_o` of two functions of `O_A`. -/
  bracket : S.arcCoefficientRing k →ₗ[k] S.arcCoefficientRing k →ₗ[k] S.arcCoefficientRing k
  antisymm : ∀ f g, bracket f g = -bracket g f
  leibniz : ∀ f g h, bracket f (g * h) = bracket f g * h + g * bracket f h
  formula : ∀ {x₁ y₁ x₂ y₂ : F} (c₁ : Path x₁ y₁) (c₂ : Path x₂ y₂) (i j i' j' : Fin 2)
    (h₁ : x₁ ∈ ⋃ a, range (S.edge a)) (h₁' : y₁ ∈ ⋃ a, range (S.edge a))
    (h₂ : x₂ ∈ ⋃ a, range (S.edge a)) (h₂' : y₂ ∈ ⋃ a, range (S.edge a)),
    (∀ t : I, 0 < t → t < 1 → c₁ t ∉ ⋃ a, range (S.edge a)) →
    (∀ t : I, 0 < t → t < 1 → c₂ t ∉ ⋃ a, range (S.edge a)) →
    (∀ e₁ e₂ : Bool, c₁ (cond e₁ 1 0) ≠ c₂ (cond e₂ 1 0)) →
    (∀ s t, c₁ s = c₂ t → c₁ s ∉ ⋃ a, range (S.edge a) → S.crossingSign o c₁ c₂ s t ≠ 0) →
    {p : I × I | c₁ p.1 = c₂ p.2}.Finite → ∀ ρ : S.relativeRepresentationVariety k,
    (bracket ⟨_, Algebra.subset_adjoin ⟨⟨x₁⟩, ⟨y₁⟩, FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk c₁), i, j, h₁, h₁', rfl⟩⟩
      ⟨_, Algebra.subset_adjoin ⟨⟨x₂⟩, ⟨y₂⟩, FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk c₂), i', j', h₂, h₂', rfl⟩⟩ :
        S.relativeRepresentationVariety k → k) ρ =
      (∑ a, ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ᶠ (z : I × I) (_ : S.edge a z.1 = c₁ (cond e₁ 1 0) ∧
        S.edge a z.2 = c₂ (cond e₂ 1 0)),
        ((boundaryPairSign e₁ e₂ z.1 z.2 * (S.boundaryArcSign o 1 a : ℤ) : ℤ) : k) *
        LinearMap.mul' k k (TensorProduct.map (arcVariation ρ c₁ (cond e₁ 1 0) i j)
          (arcVariation ρ c₂ (cond e₂ 1 0) i' j')
          (if (z.1 < z.2 ↔ ε a = 1) then classicalRPlus k else classicalRMinus k))) +
      ∑ᶠ (z : I × I) (_ : c₁ z.1 = c₂ z.2 ∧ c₁ z.1 ∉ ⋃ a, range (S.edge a)),
        (S.crossingSign o c₁ c₂ z.1 z.2 : k) * LinearMap.mul' k k (TensorProduct.map
          (arcVariation ρ c₁ z.1 i j) (arcVariation ρ c₂ z.2 i' j')
          (classicalRPlus k + classicalRMinus k))

variable {k}

/-- As it stood:
`{f, f}_o = 0` (the bracket is alternating). -/
theorem RelativeGoldmanBracketOld.bracket_self_old [IsAlgClosed k] [CharZero k]
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)}
    {ε : S.Edge → ℤˣ}
    (B : RelativeGoldmanBracketOld k S o ε) (f : S.arcCoefficientRing k) :
    B.bracket f f = 0 := by
  have h := B.antisymm f f
  have h1 : (2 : k) • B.bracket f f = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  calc B.bracket f f = (⅟2 * 2 : k) • B.bracket f f := by rw [invOf_mul_self, one_smul]
    _ = 0 := by rw [mul_smul, h1, smul_zero]

/-- As it stood:
`{f, 1}_o = 0`: constants are Casimirs. -/
theorem RelativeGoldmanBracketOld.bracket_one_old [IsAlgClosed k] [CharZero k]
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)}
    {ε : S.Edge → ℤˣ}
    (B : RelativeGoldmanBracketOld k S o ε) (f : S.arcCoefficientRing k) :
    B.bracket f 1 = 0 := by
  have h := B.leibniz f 1 1
  simp only [mul_one, one_mul] at h
  simpa using h

/-- As it stood:
Arcs with disjoint images, meeting `A` only at their ends and having no ends on a common edge,
Poisson commute: `{X_{c₁,i,j}, X_{c₂,i',j'}}_o = 0` (both sums of the formula are empty). -/
theorem RelativeGoldmanBracketOld.bracket_eq_zero_of_disjoint_old [IsAlgClosed k] [CharZero k]
    [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)}
    {ε : S.Edge → ℤˣ}
    (B : RelativeGoldmanBracketOld k S o ε) {x₁ y₁ x₂ y₂ : F} (c₁ : Path x₁ y₁) (c₂ : Path x₂ y₂)
    (i j i' j' : Fin 2) (h₁ : x₁ ∈ ⋃ a, range (S.edge a)) (h₁' : y₁ ∈ ⋃ a, range (S.edge a))
    (h₂ : x₂ ∈ ⋃ a, range (S.edge a)) (h₂' : y₂ ∈ ⋃ a, range (S.edge a))
    (hc₁ : ∀ t : I, 0 < t → t < 1 → c₁ t ∉ ⋃ a, range (S.edge a))
    (hc₂ : ∀ t : I, 0 < t → t < 1 → c₂ t ∉ ⋃ a, range (S.edge a))
    (hdisj : ∀ s t, c₁ s ≠ c₂ t)
    (hedge : ∀ a (e₁ e₂ : Bool), c₁ (cond e₁ 1 0) ∈ range (S.edge a) →
      c₂ (cond e₂ 1 0) ∉ range (S.edge a))
    (ρ : S.relativeRepresentationVariety k) :
    (B.bracket ⟨_, Algebra.subset_adjoin ⟨⟨x₁⟩, ⟨y₁⟩, FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk c₁), i, j, h₁, h₁', rfl⟩⟩
      ⟨_, Algebra.subset_adjoin ⟨⟨x₂⟩, ⟨y₂⟩, FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk c₂), i', j', h₂, h₂', rfl⟩⟩ :
        S.relativeRepresentationVariety k → k) ρ = 0 := by
  have hfin : {p : I × I | c₁ p.1 = c₂ p.2}.Finite :=
    finite_empty.subset fun p hp => hdisj p.1 p.2 hp
  rw [B.formula c₁ c₂ i j i' j' h₁ h₁' h₂ h₂' hc₁ hc₂ (fun _ _ => hdisj _ _)
    (fun s t h => absurd h (hdisj s t)) hfin ρ]
  have hb : ∀ a (e₁ e₂ : Bool) (z : I × I),
      ¬(S.edge a z.1 = c₁ (cond e₁ 1 0) ∧ S.edge a z.2 = c₂ (cond e₂ 1 0)) :=
    fun a e₁ e₂ z h => hedge a e₁ e₂ ⟨z.1, h.1⟩ ⟨z.2, h.2⟩
  have hi : ∀ z : I × I, ¬(c₁ z.1 = c₂ z.2 ∧ c₁ z.1 ∉ ⋃ a, range (S.edge a)) :=
    fun z h => hdisj _ _ h.1
  simp only [hb, hi, finsum_false, finsum_zero, Finset.sum_const_zero, add_zero]

end ArcMarkedSurface
