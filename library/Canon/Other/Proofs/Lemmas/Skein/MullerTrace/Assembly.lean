import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Quad
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryStrip
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ClusterBounds
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipRelation
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Torus

/-!
# The cluster algebra of a surface and its localised skein algebra

From traces of the Muller algebra to the balanced algebras of all triangulations: the skew field
with the seed of a triangulation, and in it the quantum cluster algebra, the image of the localised skein algebra and the quantum upper
cluster algebra one inside the other, equal when each component has two marked points.

## Main results

* `Canon.MarkedSurface.hasExchangeFlips`;
* `Canon.MarkedSurface.exists_seed_and_bounds_of_traces`.
-/

noncomputable section

open scoped LaurentPolynomial
open MulOpposite

namespace Canon.MarkedSurface

open IdealTriangulation BasedQuantumTorus

/-- Every triangulation has an injective trace of the Muller algebra with values in the balanced
algebra, sending each edge to a unit multiple of its monomial. -/
def HasBalancedTraces (S : MarkedSurface) (k : Type*) [CommRing k] (v : kˣ) : Prop :=
  ∀ T : IdealTriangulation S,
    ∃ μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
      Function.Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
      ∀ i, ∃ c : kˣ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
        op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))

variable {S : MarkedSurface}

/-- A surface with all marked points on the boundary has exchange flips. -/
theorem hasExchangeFlips (hb : S.BoundaryMarked) : HasExchangeFlips S := by
  intro T f₁ k₁ f₂ k₂ hne h
  obtain ⟨Φ, hQ⟩ := T.exists_isSmoothQuad hne h
  obtain ⟨T', hn, hflip, hdiag, hedge⟩ := hQ.exists_isFlip hne h
  obtain ⟨X, Y, A, B, C, D, τ, σ₁, σ₂, hE, hY⟩ := hQ.exists_exchange_links hne h hb
  exact ⟨T', hn, X, Y, A, B, C, D, τ, σ₁, σ₂, hflip, hedge, hY T' _ hdiag, hE⟩

/-- The skew field of fractions, the seed and the inclusions, with equalities when each component
has two marked points. -/
theorem exists_seed_and_bounds_of_traces (hb : S.BoundaryMarked)
    (hμ₀ : HasBalancedTraces S ℤ[T;T⁻¹] halfVariable) {k : Type} [CommRing k] [IsDomain k]
    (v : kˣ) (hμ : HasBalancedTraces S k v) (T : IdealTriangulation S) :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra k D) (ι : MullerAlgebra S k v →ₐ[k] D)
      (Q₀ : QuantumSeed v D T.gluing.interiorEdges),
      IsFractionDivisionRing ι ∧ T.IsTriangulationSeed ι Q₀) ∧
    ∀ {D : Type} [DivisionRing D] [Algebra k D] (ι : MullerAlgebra S k v →ₐ[k] D),
      IsFractionDivisionRing ι →
      ∀ Q₀ : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q₀ →
      ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
        e.comp (MullerAlgebra.toLocalized k v) = ι ∧
        (Q₀.quantumClusterAlgebra ≤ e.range ∧ e.range ≤ Q₀.quantumUpperClusterAlgebra) ∧
        ((∀ x : S.carrier, ∃ p ∈ S.marked, ∃ p' ∈ S.marked,
            p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x) →
          (arcAlgebra S k v).map e = e.range ∧ Q₀.quantumClusterAlgebra = e.range ∧
            e.range = Q₀.quantumUpperClusterAlgebra) := by
  have key : ∀ U : IdealTriangulation S, _ := fun U =>
    U.exists_seed_and_localized_of_balancedTrace (k := k) (v := v) hb
      (fun i => U.exists_isEdgeLink hb i) _ (hμ U).choose_spec.1 (hμ U).choose_spec.2.1
      (hμ U).choose_spec.2.2
  have key₀ : ∀ U : IdealTriangulation S, _ := fun U =>
    U.exists_seed_and_localized_of_balancedTrace (k := ℤ[T;T⁻¹]) (v := halfVariable) hb
      (fun i => U.exists_isEdgeLink hb i) _ (hμ₀ U).choose_spec.1 (hμ₀ U).choose_spec.2.1
      (hμ₀ U).choose_spec.2.2
  obtain ⟨ι₀, -, hι₀, -⟩ := (key₀ T).1
  refine ⟨?_, fun {D} _ _ ι hι Q₀ hQ₀ => ?_⟩
  · obtain ⟨ι, Q, hι, hQ⟩ := (key T).1
    exact ⟨_, inferInstance, inferInstance, ι, Q, hι, hQ⟩
  obtain ⟨e, he, hcomp, -⟩ := ((key T).2 ι).2 Q₀ hQ₀
  obtain ⟨harc, hupper⟩ := clusterAlgebra_le_arcs_and_range_le_upper hb (hasExchangeFlips hb)
    (fun U => ((key U).2 ι).1 hι) (fun U => ((key₀ U).2 ι₀).1 hι₀)
    (fun U i hi => U.exists_isEdgeLink_isBoundaryCurve hb hi) hcomp
    (fun U Q hQ => by
      obtain ⟨e', -, he'⟩ := ((key U).2 ι).2 Q hQ
      exact ⟨e', he'⟩) hQ₀
  have hmap : (arcAlgebra S k v).map e ≤ e.range := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨y, rfl⟩
  refine ⟨e, he, hcomp, ⟨harc.trans hmap, hupper⟩, fun h2 => ?_⟩
  have hc := T.not_transGen_nextCorner hb
  have heq := T.gluing.quantumClusterAlgebra_eq_upper_of_gluing hc (T.gluing_hasTwoWalls hb h2 hc)
    Q₀ ⟨Q₀, Equiv.refl _, .refl _, fun a b => by rw [hQ₀.2.1]; rfl⟩
  exact ⟨le_antisymm hmap (hupper.trans (heq.ge.trans harc)),
    le_antisymm (harc.trans hmap) (hupper.trans heq.ge),
    le_antisymm hupper (heq.ge.trans (harc.trans hmap))⟩

/-- A 2P-marked surface has two marked points in every component. -/
lemma Is2PMarked.exists_two_marked (h : S.Is2PMarked) (x : S.carrier) :
    ∃ p ∈ S.marked, ∃ p' ∈ S.marked,
      p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x := by
  obtain ⟨hc, -, -, h2⟩ := h
  obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.1 h2
  exact ⟨p, hp, p', hp', hne, by simp [PreconnectedSpace.connectedComponent_eq_univ],
    by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩

end Canon.MarkedSurface

end
