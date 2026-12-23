import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Walls
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent
import Canon.Other.Proofs.Lemmas.Skein.LocalizedSkein
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipSeed
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.SurfaceClass

/-!
# The cluster algebra of a surface between its arcs and its upper cluster algebra

When every interior edge has a flip with the exchange relation of its quadrilateral and every
triangulation has seeds, every seed mutation equivalent to that of a triangulation models a
triangulation. So the quantum cluster algebra lies in the image of the arc algebra, and the image
of the localised skein algebra in the quantum upper cluster algebra.

## Main results

* `Canon.MarkedSurface.exists_isSeedModel`;
* `Canon.MarkedSurface.clusterAlgebra_le_arcs_and_range_le_upper`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

open MarkedSurface

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- Without a cycle of corners an interior edge lies between two different faces. -/
lemma exists_side_eq_side (hb : S.BoundaryMarked) {i : Fin T.numEdges}
    (hi : i ∈ T.gluing.interiorEdges) :
    ∃ f₁ k₁ f₂ k₂, f₁ ≠ f₂ ∧ T.side f₁ k₁ = i ∧ T.side f₂ k₂ = i := by
  have hi' : T.gluing.IsInteriorEdge i := by simpa [TriangleGluing.interiorEdges] using hi
  obtain ⟨j, k, l, m, f₁, f₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ :=
    TriangleGluing.exists_isSquare (T.not_transGen_nextCorner hb) hi'
  exact ⟨f₁, 2 - d₁, f₂, 2 - d₂, hne, (h₁ (2 - d₁)).trans (by simp),
    (h₂ (2 - d₂)).trans (by simp)⟩

/-- An edge which is not interior is on the boundary. -/
lemma isBoundary_of_notMem_interiorEdges {i : Fin T.numEdges}
    (hi : i ∉ T.gluing.interiorEdges) : (T.edge i).IsBoundary := by
  refine (T.edge i).isInterior_or_isBoundary.resolve_left fun h => hi ?_
  simpa [TriangleGluing.interiorEdges, TriangleGluing.IsInteriorEdge, TriangleGluing.incidences,
    gluing] using T.ncard_interior i h

/-- Every interior edge of every triangulation has a flip with the links of its exchange
relation. -/
def HasExchangeFlips (S : MarkedSurface) : Prop :=
  ∀ (T : IdealTriangulation S) (f₁ : Fin T.numFaces) (k₁ : Fin 3) (f₂ : Fin T.numFaces)
    (k₂ : Fin 3), f₁ ≠ f₂ → T.side f₁ k₁ = T.side f₂ k₂ →
    ∃ (T' : IdealTriangulation S) (hn : T.numEdges = T'.numEdges) (X Y A B C D : Link S)
      (τ σ₁ σ₂ : ℤ), T.IsFlip T' (T.side f₁ k₁) ∧
      (∀ j, j ≠ T.side f₁ k₁ → T'.edge (Fin.cast hn j) = T.edge j) ∧
      T'.IsEdgeLink (Fin.cast hn (T.side f₁ k₁)) Y ∧
      T.ExchangeLinks f₁ k₁ f₂ k₂ X Y A B C D τ σ₁ σ₂

end IdealTriangulation

namespace MarkedSurface

open IdealTriangulation

variable {S : MarkedSurface} {k : Type} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D]
  [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D} {D₀ : Type*} [DivisionRing D₀]
  [Algebra ℤ[T;T⁻¹] D₀] {ι₀ : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D₀}

/-- Mutation equivalent seeds model triangulations. -/
theorem exists_isSeedModel (hb : S.BoundaryMarked) (hflips : HasExchangeFlips S)
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    (hseed₀ : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed halfVariable D₀ T.gluing.interiorEdges, T.IsTriangulationSeed ι₀ Q)
    {T : IdealTriangulation S} {Q Q' : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) (h : QuantumSeed.MutationEquivalent Q Q') :
    ∃ (T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
      T'.IsSeedModel ι σ Q' := by
  rw [QuantumSeed.mutationEquivalent_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨T, Equiv.refl _, hQ.isSeedModel⟩
  | @tail P P' _ hstep ih =>
    obtain ⟨U, σ, hm⟩ := ih
    rcases hstep with ⟨⟨i, hi⟩, hmut⟩ | ⟨π, hπ⟩
    swap
    · exact ⟨U, _, hm.reindex hπ⟩
    obtain rfl := hmut.eq_mutate
    obtain ⟨i, rfl⟩ := σ.surjective i
    have hi' : i ∈ U.gluing.interiorEdges := (hm.mem_iff i).1 hi
    obtain ⟨f₁, k₁, f₂, k₂, hne, rfl, h₂⟩ := U.exists_side_eq_side hb hi'
    obtain ⟨U', hn, X, Y, A, B, C, D', τ, σ₁, σ₂, hflip, hedge, hY, hE⟩ :=
      hflips U f₁ k₁ f₂ k₂ hne h₂.symm
    obtain ⟨Q₁, h₁⟩ := hseed U
    obtain ⟨Q₁', h₁'⟩ := hseed U'
    obtain ⟨Q₀, h₀⟩ := hseed₀ U
    obtain ⟨Q₀', h₀'⟩ := hseed₀ U'
    exact ⟨U', _, hm.mutate hflip hn hedge h₁ h₁' h₀ h₀' hY hi'
      (hE.map_eq_exchangeSum hne h₂.symm h₀ h₁ ⟨_, hi'⟩ rfl)
      (hE.map_eq_exchangeSum hne h₂.symm h₀ h₀ ⟨_, hi'⟩ rfl)⟩

/-- The quantum cluster algebra lies in the image of the arc algebra, and the image of the
localised skein algebra in the quantum upper cluster algebra. -/
theorem clusterAlgebra_le_arcs_and_range_le_upper (hb : S.BoundaryMarked)
    (hflips : HasExchangeFlips S)
    (hseed : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q)
    (hseed₀ : ∀ T : IdealTriangulation S,
      ∃ Q : QuantumSeed halfVariable D₀ T.gluing.interiorEdges, T.IsTriangulationSeed ι₀ Q)
    (hwalls : ∀ (T : IdealTriangulation S) (i : Fin T.numEdges), (T.edge i).IsBoundary →
      ∃ L, T.IsEdgeLink i L ∧ L.IsBoundaryCurve)
    {e : LocalizedSkeinAlgebra S k v →ₐ[k] D}
    (he : e.comp (MullerAlgebra.toLocalized k v) = ι)
    (htorus : ∀ (T : IdealTriangulation S) (Q : QuantumSeed v D T.gluing.interiorEdges),
      T.IsTriangulationSeed ι Q → ∃ e' : LocalizedSkeinAlgebra S k v →ₐ[k] D,
        e'.comp (MullerAlgebra.toLocalized k v) = ι ∧ e'.range ≤ Q.laurentTorus)
    {T : IdealTriangulation S} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) :
    Q.quantumClusterAlgebra ≤ (arcAlgebra S k v).map e ∧
      e.range ≤ Q.quantumUpperClusterAlgebra := by
  refine ⟨Algebra.adjoin_le ?_, le_iInf₂ fun Q' h => ?_⟩
  · rintro _ ⟨Q', α, h, hα, rfl⟩
    obtain ⟨T', σ, hm⟩ := exists_isSeedModel hb hflips hseed hseed₀ hQ h
    obtain ⟨Q₁, h₁⟩ := hseed T'
    refine QuantumSeed.M_mem_of_single Q' _ (fun j => ?_) (fun j hj => ?_) hα <;>
      obtain ⟨j, rfl⟩ := σ.surjective j
    · obtain ⟨L, hL⟩ := (h₁.2.2.2 j).1
      rw [hm.variable_eq j L hL, ← he]
      exact Subalgebra.mem_map.2
        ⟨_, Algebra.subset_adjoin (.inl ⟨L, hL.1, rfl⟩), rfl⟩
    · obtain ⟨L, hL, hLb⟩ := hwalls T' j
        (T'.isBoundary_of_notMem_interiorEdges fun h' => hj ((hm.mem_iff j).2 h'))
      obtain ⟨u, hu⟩ := isUnit_toLocalized_boundaryCurve (R := k) (v := v) L hLb
      rw [hm.variable_eq j L hL, ← he]
      refine Subalgebra.mem_map.2 ⟨↑u⁻¹, Algebra.subset_adjoin
        (.inr ⟨L, hL.1, hLb, hu ▸ u.mul_inv, hu ▸ u.inv_mul⟩), ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      rw [AlgHom.comp_apply, ← hu, ← map_mul, u.inv_mul, map_one]
  · obtain ⟨T', σ, hm⟩ := exists_isSeedModel hb hflips hseed hseed₀ hQ h
    obtain ⟨Q₁, h₁⟩ := hseed T'
    obtain ⟨e', he', hle⟩ := htorus T' Q₁ h₁
    obtain rfl : e' = e := localized_algHom_ext fun x =>
      (AlgHom.congr_fun he' x).trans (AlgHom.congr_fun he x).symm
    exact hle.trans (hm.laurentTorus_le h₁)

end MarkedSurface

end Canon

end
