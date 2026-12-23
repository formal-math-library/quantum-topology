import Canon.Skein.Stated.Splitting

noncomputable section

open Set unitInterval
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F}

def IsCornerCurve [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Set.Icc (-1 : ℝ) 1)) (b a : S.Edge) (c : C(I, F)) : Prop :=
  c 0 ∈ range (S.edge a) ∧ c 1 ∈ range (S.edge b) ∧ Function.Injective c ∧
    (∀ t : I, 0 < t → t < 1 → c t ∈ 𝓝.interior F) ∧
    ∃ δ : Path (c 0) (c 1), (⟨c, rfl, rfl⟩ : Path (c 0) (c 1)).Homotopic δ ∧
      Function.Injective δ ∧ (∀ t, δ t ∈ 𝓝.boundary F) ∧ ∃ t₁ t₂ : I, t₁ < t₂ ∧
      (∀ t, t₁ < t → t < t₂ → δ t ∉ ⋃ d, range (S.edge d)) ∧
      (δ t₁ = S.edge a 0 ∨ δ t₁ = S.edge a 1) ∧ (δ t₂ = S.edge b 0 ∨ δ t₂ = S.edge b 1) ∧
      ∃ T₁ T₂, S.IsEdgeChart o a T₁ ∧ S.IsEdgeChart o b T₂ ∧
        (T₁ (SkeinCube.bottomEdge 0)).1 = δ t₁ ∧ (T₂ (SkeinCube.bottomEdge 1)).1 = δ t₂ ∧
        ∀ δ' : Path (c 0) (c 1), (⟨c, rfl, rfl⟩ : Path (c 0) (c 1)).Homotopic δ' →
          ¬∀ t, δ' t ∈ ⋃ d, range (S.edge d)

def Tangle.IsCornerArc (α : S.Tangle) [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Set.Icc (-1 : ℝ) 1)) (b a : S.Edge) :
    Prop :=
  α.IsArc a b ∧ ∀ k, IsCornerCurve o b a ⟨fun t => (α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩ ∧
    (∀ s t, (α.arc k (FramedLink.band s, t,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 = (α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1) ∧
    ((α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) < (α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 1, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2

end ArcMarkedSurface
