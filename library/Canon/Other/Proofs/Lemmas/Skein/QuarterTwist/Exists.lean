import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Multiplicative
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.TrivialCurve

/-!
# The quarter twist of a band graph

When the multicurves form a basis at `A` and the diagrams of a band graph obey the exact crossing
relation, a linear map to the skein algebra at `B = i A` respects one and the products of
crossingless diagrams of winding class zero, and sends each of them to a unit times itself.
-/

noncomputable section

open Canon.ChordCalculus Module
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F} {R : Type*} [CommRing R] {A B : Rˣ} {i : R}

/-- **The quarter twist.** There is a linear map from the skein algebra at `A` to that at
`B = i A` that keeps one, sends crossingless diagrams of winding class zero to units times
themselves and respects their products. -/
theorem IsBandGraph.exists_quarterTwist (hG : IsBandGraph o G) (hi : i * i = -1)
    (hB : (B : R) = i * A) (b : Basis (Multicurve 𝓘(ℝ, E) F) R (SkeinAlgebra o R A))
    (hb : ∀ P, b (Multicurve.mk P) = SkeinAlgebra.mk o R A P.flatLift)
    (hone : ∀ r : ℤ[T;T⁻¹],
      r • (1 : SkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 0 → r = 0)
    (hvA : IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o R A G))
    (hvB : IsKauffmanValue G.sidePos G.sideDisc B⁻¹ (diagramSkein o R B G))
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val) :
    ∃ Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B, Θ 1 = 1 ∧
      (∀ x ∈ Submodule.span R (diagramSkein o R A G '' nullDiagrams G W),
        ∀ y ∈ Submodule.span R (diagramSkein o R A G '' nullDiagrams G W),
          Θ (x * y) = Θ x * Θ y) ∧
      ∀ l ∈ nullDiagrams G W, ∃ u : Rˣ,
        Θ (diagramSkein o R A G l) = (u : R) • diagramSkein o R B G l := by
  obtain ⟨Θ, hΘ⟩ := exists_signMap (B := B) o b hb
  have hE : finrank ℝ E = 2 := Fact.out
  have hdA := mk_flatLift_of_boundsDisc hE o hone R A
  have hdB := mk_flatLift_of_boundsDisc hE o hone R B
  have hnil : ∀ (C : Rˣ), SkeinAlgebra.mk o R C (SimpleDiagram.empty 𝓘(ℝ, E) F).flatLift = 1 :=
    fun C => (SimpleDiagram.empty 𝓘(ℝ, E) F).mk_flatLift_eq_prod o R C
  refine ⟨Θ, ?_, fun x hx y hy => hG.signMap_mul hi hB hΘ hdA hdB hvA hvB hW hx hy,
    fun l ⟨hl, hlc, hlW⟩ => ?_⟩
  · conv_lhs => rw [← hnil A]
    rw [hΘ, hnil B]
    exact (congrArg (· • (1 : SkeinAlgebra o R B)) (pow_zero _)).trans (one_smul _ _)
  · obtain ⟨c, hc⟩ := hG.exists_isOffset_of_windingCharacter_eq_zero hW hl hlW
    have hu : IsUnit ((-1 : R) ^ l.length * (-i) ^ (offsetDegree G.sidePos G.sideDisc c l).val) :=
      (isUnit_one.neg.pow _).mul ((IsUnit.of_mul_eq_one i (by rw [neg_mul, hi, neg_neg])).pow _)
    exact ⟨hu.unit, signMap_diagramSkein_eq hi hB hG hΘ hdA hdB hvA hvB hl hc⟩

end Canon.Skein.BandModel

end
