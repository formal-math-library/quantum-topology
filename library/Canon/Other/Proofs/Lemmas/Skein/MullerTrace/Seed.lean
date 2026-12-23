import Canon.Other.Proofs.Lemmas.Algebra.FractionDivisionRing
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Construction
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Embedding
import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# The seed of a triangulation from an embedding of the Muller algebra

Let `φ` be an embedding of the Muller algebra of a triangulated surface in the quantum torus of
the orientation matrix which sends the class of the `i`-th edge to the `i`-th generator. The skew
field of fractions of the torus is then one of the Muller algebra and carries the seed of the
triangulation, and every homomorphism to a division ring that has a seed of the triangulation
factors through the torus of that seed.

## Main results

* `Canon.IdealTriangulation.exists_isTriangulationSeed`;
* `Canon.IdealTriangulation.exists_isTriangulationSeed_of_isFractionDivisionRing`;
* `Canon.IdealTriangulation.IsTriangulationSeed.exists_comp_eq`;
* `Canon.IdealTriangulation.IsTriangulationSeed.injective`.
-/

noncomputable section

namespace Canon

/-- The orientation matrix of a gluing is skew. -/
lemma TriangleGluing.orientationMatrix_skew {E F : Type*} (G : TriangleGluing E F) (i j : E) :
    G.orientationMatrix i j = -G.orientationMatrix j i := by
  simp [TriangleGluing.orientationMatrix]

namespace IdealTriangulation

open MarkedSurface BasedQuantumTorus Matrix

variable {S : MarkedSurface} (T : IdealTriangulation S) {k : Type*} [CommRing k] {v : kˣ}
  {φ : MullerAlgebra S k v →ₐ[k] BasedQuantumTorus v T.gluing.orientationMatrix}

/-- An embedding in the quantum torus of the triangulation which sends edges to generators gives
a skew field of fractions of the Muller algebra with the seed of the triangulation in it. -/
theorem exists_isTriangulationSeed [IsDomain k] (hb : S.BoundaryMarked)
    (hφ : Function.Injective φ) (hlink : ∀ i, ∃ L, T.IsEdgeLink i L)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i) :
    ∃ Q : QuantumSeed v (FractionRing v T.gluing.orientationMatrix) T.gluing.interiorEdges,
      IsFractionDivisionRing ((toFractionRing v T.gluing.orientationMatrix).comp φ) ∧
      T.IsTriangulationSeed ((toFractionRing v T.gluing.orientationMatrix).comp φ) Q := by
  classical
  let Q := QuantumSeed.ofCompatible v T.gluing.clusterExchangeMatrix T.gluing.orientationMatrix
    (fun i j => by simp [TriangleGluing.clusterExchangeMatrix, TriangleGluing.skewAdjacency])
    T.gluing.orientationMatrix_skew ⟨fun _ => 4, fun _ => by norm_num, fun i j =>
      T.gluing.orientationMatrix_mul_clusterExchangeMatrix (T.not_transGen_nextCorner hb) i j⟩
  refine ⟨Q, ⟨(toFractionRing_injective v _).comp hφ, fun x => ?_⟩, hb, rfl, rfl,
    fun i => ⟨hlink i, fun L hL => ?_⟩⟩
  · obtain ⟨r, s, hs, rfl⟩ := exists_inv_mul_eq v T.gluing.orientationMatrix x
    choose L hL using hlink
    have hgen : ∀ i, φ (MullerAlgebra.mk k v (L i)) = gen v T.gluing.orientationMatrix i :=
      fun i => hval i _ (hL i)
    obtain ⟨a, -, z, -, -, -, hz⟩ := exists_apply_eq_monomial_mul hgen s
    obtain ⟨b, n, w, -, -, hn, hw⟩ := exists_apply_eq_monomial_mul hgen (monomial v _ a * r)
    have hne : toFractionRing v T.gluing.orientationMatrix (monomial v _ b * monomial v _ a) ≠ 0 :=
      toFractionRing_ne_zero v _ ((isUnit_monomial v _ b).mul (isUnit_monomial v _ a)).ne_zero
    refine ⟨w, n * z, ?_, ?_⟩ <;>
      simp only [AlgHom.comp_apply, map_mul φ, hn, hz, hw, ← mul_assoc, map_mul _ (_ * _)]
    · exact mul_ne_zero hne (toFractionRing_ne_zero v _ hs)
    · rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ hne]
  · simp [Q, QuantumSeed.ofCompatible, ToricFrame.ofMatrix, hval i L hL, gen]

variable {T} {D : Type*} [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}
  {Q : QuantumSeed v D T.gluing.interiorEdges}

variable (T) in
/-- Every division ring of fractions of the Muller algebra has a seed of the triangulation. -/
theorem exists_isTriangulationSeed_of_isFractionDivisionRing [IsDomain k] (hb : S.BoundaryMarked)
    (hφ : Function.Injective φ) (hlink : ∀ i, ∃ L, T.IsEdgeLink i L)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i)
    (hι : IsFractionDivisionRing ι) :
    ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q := by
  classical
  obtain ⟨Q₀, hι₀, hQ₀⟩ := T.exists_isTriangulationSeed hb hφ hlink hval
  obtain ⟨e, he⟩ := hι₀.exists_algEquiv hι
  refine ⟨{ B := Q₀.B
            Λ := Q₀.Λ
            M := fun a => e (Q₀.M a)
            B_skew := Q₀.B_skew
            Λ_skew := Q₀.Λ_skew
            compatible := Q₀.compatible
            M_mul := fun a b => by rw [← map_mul, Q₀.M_mul, map_smul]
            linearIndependent_M :=
              Q₀.linearIndependent_M.map' e.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
            exists_fraction := fun x => ?_ }, hb, hQ₀.2.1, hQ₀.2.2.1, fun i => ?_⟩
  · obtain ⟨a, ha, b, hb', hb0, hx⟩ := Q₀.exists_fraction (e.symm x)
    have hmem : ∀ y ∈ Submodule.span k (Set.range Q₀.M),
        e y ∈ Submodule.span k (Set.range fun a => e (Q₀.M a)) := fun y hy => by
      have := Submodule.mem_map_of_mem (f := e.toLinearEquiv.toLinearMap) hy
      rwa [Submodule.map_span, ← Set.range_comp] at this
    refine ⟨e a, hmem a ha, e b, hmem b hb', (map_ne_zero e).2 hb0, ?_⟩
    rw [← map_inv₀, ← map_mul, ← hx, e.apply_symm_apply]
  · refine ⟨hlink i, fun L hL => ?_⟩
    change e (Q₀.M _) = _
    rw [(hQ₀.2.2.2 i).2 L hL, ← he]
    rfl

/-- A homomorphism to a division ring with a seed of the triangulation factors through the torus
of the seed. -/
theorem IsTriangulationSeed.exists_comp_eq (hQ : T.IsTriangulationSeed ι Q)
    (hφ : Function.Injective φ) (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i) :
    ∃ g : BasedQuantumTorus v T.gluing.orientationMatrix →ₐ[k] D,
      Function.Injective g ∧ (∀ a, g (monomial v _ a) = Q.M a) ∧ ι = g.comp φ := by
  classical
  let g : BasedQuantumTorus v T.gluing.orientationMatrix →ₐ[k] D :=
    lift Q.M Q.M_zero fun a b => by rw [← hQ.2.2.1]; exact Q.M_mul a b
  have hg : ∀ a, g (monomial v _ a) = Q.M a := lift_monomial _ _ _
  refine ⟨g, ?_, hg, ?_⟩
  · have hind : LinearIndependent k (g.toLinearMap ∘ basis v T.gluing.orientationMatrix) := by
      rw [show g.toLinearMap ∘ basis v T.gluing.orientationMatrix = Q.M from
        funext fun a => (congrArg g (basis_apply v _ a)).trans (hg a)]
      exact Q.linearIndependent_M
    have := Submodule.range_ker_disjoint hind
    rw [(basis v T.gluing.orientationMatrix).span_eq, disjoint_iff, top_inf_eq] at this
    exact LinearMap.ker_eq_bot.1 this
  · choose L hL using fun i => (hQ.2.2.2 i).1
    exact eq_comp_of_apply_gen (x := fun i => MullerAlgebra.mk k v (L i)) hφ
      (fun i => hval i _ (hL i)) ι g fun i => by
        rw [gen, hg]; exact ((hQ.2.2.2 i).2 _ (hL i)).symm

/-- A homomorphism with a seed of the triangulation is injective. -/
theorem IsTriangulationSeed.injective (hQ : T.IsTriangulationSeed ι Q)
    (hφ : Function.Injective φ) (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i) :
    Function.Injective ι := by
  obtain ⟨g, hg, -, rfl⟩ := hQ.exists_comp_eq hφ hval
  exact hg.comp hφ

end IdealTriangulation

end Canon
