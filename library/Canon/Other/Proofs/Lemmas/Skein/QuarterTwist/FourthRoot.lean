import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Exists

/-!
# Twists from the parameter `-1` to the fourth roots of unity

A linear map from the skein algebra at `-1` to that at a fourth root of unity respects one and the
products of crossingless diagrams of winding class zero, each of which it sends to a unit times
itself: the identity at `-1`, a quarter twist at `±i` and a composite of two at `1`.
-/

noncomputable section

open Canon.ChordCalculus Module
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F}

/-- **The twist to a fourth root of unity.** At every fourth root of unity `ε` a linear map from
the skein algebra at `-1` respects one and the products of crossingless diagrams of winding class
zero and sends each of them to a unit times itself. -/
theorem IsBandGraph.exists_fourthRootTwist (hG : IsBandGraph o G) {k : Type*} [Field k]
    (hbasis : ∀ A : kˣ, ∃ b : Basis (Multicurve 𝓘(ℝ, E) F) k (SkeinAlgebra o k A),
      ∀ P, b (Multicurve.mk P) = SkeinAlgebra.mk o k A P.flatLift)
    (hone : ∀ r : ℤ[T;T⁻¹],
      r • (1 : SkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 0 → r = 0)
    (hv : ∀ A : kˣ, IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o k A G))
    {W : (Fin G.numEdges → ZMod 2) →+ (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    {i : kˣ} (hi : (i : k) * i = -1) {ε : kˣ} (hε : ε = 1 ∨ ε = -1 ∨ (ε : k) * ε = -1) :
    ∃ T : SkeinAlgebra o k (-1) →ₗ[k] SkeinAlgebra o k ε, T 1 = 1 ∧
      (∀ x ∈ Submodule.span k (diagramSkein o k (-1) G '' nullDiagrams G W),
        ∀ y ∈ Submodule.span k (diagramSkein o k (-1) G '' nullDiagrams G W),
          T (x * y) = T x * T y) ∧
      ∀ l ∈ nullDiagrams G W, ∃ u : k, u ≠ 0 ∧
        T (diagramSkein o k (-1) G l) = u • diagramSkein o k ε G l := by
  -- one twist, with the constant that takes one parameter to the other
  have htwist : ∀ (A B : kˣ) (c : k), c * c = -1 → (B : k) = c * A →
      ∃ Θ : SkeinAlgebra o k A →ₗ[k] SkeinAlgebra o k B, Θ 1 = 1 ∧
        (∀ x ∈ Submodule.span k (diagramSkein o k A G '' nullDiagrams G W),
          ∀ y ∈ Submodule.span k (diagramSkein o k A G '' nullDiagrams G W),
            Θ (x * y) = Θ x * Θ y) ∧
        ∀ l ∈ nullDiagrams G W, ∃ u : k, u ≠ 0 ∧
          Θ (diagramSkein o k A G l) = u • diagramSkein o k B G l := by
    intro A B c hc hB
    obtain ⟨b, hb⟩ := hbasis A
    obtain ⟨Θ, h1, hmul, hl⟩ := hG.exists_quarterTwist hc hB b hb hone (hv A) (hv B) hW
    exact ⟨Θ, h1, hmul, fun l hl' => let ⟨u, hu⟩ := hl l hl'; ⟨u, u.ne_zero, hu⟩⟩
  rcases hε with rfl | rfl | hε
  · obtain ⟨Θ₁, h₁, hmul₁, hl₁⟩ := htwist (-1) i (-(i : k)) (by rw [neg_mul_neg, hi]) (by simp)
    obtain ⟨Θ₂, h₂, hmul₂, hl₂⟩ := htwist i 1 (-(i : k)) (by rw [neg_mul_neg, hi])
      (by simp [hi])
    have hmap : ∀ x ∈ Submodule.span k (diagramSkein o k (-1) G '' nullDiagrams G W),
        Θ₁ x ∈ Submodule.span k (diagramSkein o k i G '' nullDiagrams G W) := fun x hx =>
      (Submodule.map_span_le Θ₁ _ _).2 (by
        rintro _ ⟨l, hl, rfl⟩
        obtain ⟨u, -, hu⟩ := hl₁ l hl
        rw [hu]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩))
        (Submodule.mem_map_of_mem hx)
    refine ⟨Θ₂.comp Θ₁, by simp [h₁, h₂], fun x hx y hy => ?_, fun l hl => ?_⟩
    · simp only [LinearMap.comp_apply]
      rw [hmul₁ x hx y hy, hmul₂ _ (hmap x hx) _ (hmap y hy)]
    · obtain ⟨u, hu, hul⟩ := hl₁ l hl
      obtain ⟨v, hv', hvl⟩ := hl₂ l hl
      exact ⟨u * v, mul_ne_zero hu hv', by rw [LinearMap.comp_apply, hul, map_smul, hvl, smul_smul]⟩
  · exact ⟨LinearMap.id, rfl, fun _ _ _ _ => rfl, fun l _ => ⟨1, one_ne_zero, (one_smul k _).symm⟩⟩
  · exact htwist (-1) ε (-(ε : k)) (by rw [neg_mul_neg, hε]) (by simp)

end Canon.Skein.BandModel

end
