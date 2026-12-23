import Canon.Skein.CharacterVariety.Relative.GluingGoldman

/-!
# The bracket of a loop with an arc at the trivial representation

The bracket of the trace of a closed loop with a matrix coefficient of an arc weighs each crossing
with the first variation of the trace.  At the representation that is trivial on all paths this
variation vanishes, and the bracket is `0` however often the two curves cross.
-/

namespace GluingGoldmanSanity

open ArcMarkedSurface CategoryTheory LieAlgebra.SpecialLinear Matrix.SpecialLinearGroup Set
  unitInterval
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {k : Type*} [Field k] {S : ArcMarkedSurface 𝓝 F}

/-- The variation of the trace of a loop vanishes at a representation that is trivial on all paths,
since the trace of a traceless matrix is `0`. -/
theorem loopVariation_eq_zero_of_trivial (ρ : S.relativeRepresentationVariety k)
    (hρ : ∀ {x y : F} (p : Path x y), (show SL(2, k) from ρ.1.map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) = 1)
    {v : F} (γ : Path v v) (s : I) : loopVariation ρ γ s = 0 := by
  refine LinearMap.ext fun Y => ?_
  have hY : (Y : Matrix (Fin 2) (Fin 2) k) 0 0 + (Y : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 :=
    (Matrix.trace_fin_two (Y : Matrix (Fin 2) (Fin 2) k)).symm.trans (LinearMap.mem_ker.1 Y.2)
  simp only [loopVariation, arcVariation, hρ, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.entryLinearMap_apply,
    Matrix.SpecialLinearGroup.coe_one, one_mul, mul_one, LinearMap.zero_apply]
  exact hY

/-- The bracket of the trace of a loop with a matrix coefficient of an arc is no count of crossings:
at the trivial representation it is `0`, however the curves cross. -/
theorem bracket_loop_arc_eq_zero_of_trivial [IsAlgClosed k] [CharZero k] [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)]
    {o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1)) (F × Icc (-1 : ℝ) 1)}
    {ε : S.Edge → ℤˣ} (B : RelativeGoldmanBracket k S o ε) {v₁ x₂ y₂ : F} (c₁ : Path v₁ v₁)
    (c₂ : Path x₂ y₂) (i' j' : Fin 2) (h₂ : x₂ ∈ ⋃ a, range (S.edge a))
    (h₂' : y₂ ∈ ⋃ a, range (S.edge a)) (hc₁ : ∀ t, c₁ t ∉ ⋃ a, range (S.edge a))
    (hc₂ : ∀ t : I, 0 < t → t < 1 → c₂ t ∉ ⋃ a, range (S.edge a)) (hv : ∀ t, c₂ t ≠ v₁)
    (ht : ∀ s t, c₁ s = c₂ t → S.crossingSign o c₁ c₂ s t ≠ 0)
    (hfin : {p : I × I | c₁ p.1 = c₂ p.2}.Finite) (ρ : S.relativeRepresentationVariety k)
    (hρ : ∀ {x y : F} (p : Path x y), (show SL(2, k) from ρ.1.map
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))) = 1) :
    (B.bracket ⟨_, Algebra.subset_adjoin (Or.inr ⟨v₁, c₁, rfl⟩)⟩
      ⟨_, Algebra.subset_adjoin (Or.inl ⟨⟨x₂⟩, ⟨y₂⟩, FundamentalGroupoid.fromPath
        (Path.Homotopic.Quotient.mk c₂), i', j', h₂, h₂', rfl⟩)⟩ :
        S.relativeRepresentationVariety k → k) ρ = 0 := by
  rw [B.formula_loop_arc c₁ c₂ i' j' h₂ h₂' hc₁ hc₂ hv ht hfin ρ]
  simp only [loopVariation_eq_zero_of_trivial ρ hρ, TensorProduct.map_zero_left,
    LinearMap.zero_apply, map_zero, mul_zero, finsum_zero]

end GluingGoldmanSanity
