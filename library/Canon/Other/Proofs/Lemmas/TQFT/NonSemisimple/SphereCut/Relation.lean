import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapColumn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StrandOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.TypicalStrand
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.BesideVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Glued

/-!
# Relations at a cut sphere

Cobordisms that vary one in a thin column across the sphere of a cut, below the middle of the
first ball, differ only in the component of the cut. So their values have the linear relations
that the invariants of sums and self-sums varied in such a column have.

The components of the cut manifold and the relations of sums and self-sums are hypotheses here.

## Main results

* `Canon.DecoratedCobordism.IsCubeFamily.sum_mul_eq_zero_of_cut`
* `Canon.IsStatePairing.sum_smul_vector_eq_zero_of_cut`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding closedBox columnBox)
open UnrolledWeightModule (weightDegree)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph that shows a diagram in a cube has a strand of the colour of each of its lower ends. -/
lemma Skein.ShowsInCube.exists_strand_colour {M : Type} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {φ : E3 → M}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) M} {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (h : ShowsInCube φ G d δ x x' P) (hδ : 0 ≤ δ) {q : TangleEnd (UnrolledWeightModule r)}
    (hq : q ∈ s) : ∃ e, G.strandColour e = q.1 := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hq
  have hy : (-1 : ℝ) ∈ Icc (-(1 + δ)) (-1) := right_mem_Icc.2 (by linarith)
  obtain ⟨p, hp, he⟩ := h.below.covered j (-1) hy
  have hcol : p.colour = (s.get j).1 := (h.below.isEnd hy hp he).1
  obtain ⟨⟨e, u, -, a, -, hq⟩, -⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset
    (mem_image_of_mem _ hp)
  exact ⟨e, (congrArg Skein.RibbonPoint.colour hq).symm.trans hcol⟩

namespace DecoratedCobordism

open ColouredTriple

variable {t : List (TangleEnd (UnrolledWeightModule r))} {x x' : Fin t.length → ℝ} {n : ℕ}
  {P₁ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t}
  {δ c : ℝ}
  {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- **Relations of values at a cut sphere.** Closed decorated manifolds that vary one in a column
across the sphere of a cut, given by the components of the cut manifold, have values with the
linear relations of the invariants of sums and of self-sums that vary in such a column. -/
theorem IsCubeFamily.sum_mul_eq_zero_of_cut (hr : ¬ 4 ∣ r)
    {C N : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {φ₁ : E3 → N.Carrier} {e : N.Carrier → C.Carrier}
    (hcomp : ∀ {n' : ℕ} (Y : Fin n' → ColouredTriple r)
      (ι : ∀ i, (Y i).manifold.carrier → N.Carrier), N.IsComponentDecomposition Y ι →
        ∃ (m : ℕ) (Z : Fin m → ColouredTriple r) (κ : ∀ i, (Z i).manifold.carrier → C.Carrier)
          (l₀ : Fin m), C.IsComponentDecomposition Z κ ∧
        ((∃ (l₁ l₂ : Fin n') (ψ₁ : E3 → (Y l₁).manifold.carrier)
            (ψ₂ : E3 → (Y l₂).manifold.carrier)
            (e₁ : (Y l₁).manifold.carrier → (Z l₀).manifold.carrier)
            (e₂ : (Y l₂).manifold.carrier → (Z l₀).manifold.carrier),
          (Z l₀).IsSphereSum (Y l₁) (Y l₂) ψ₁ ψ₂ e₁ e₂ t x ∧ (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧
          ∀ y ∉ ψ₁ '' closedBall 0 1, κ l₀ (e₁ y) = e (ι l₁ y)) ∨
        ∃ (l₁ : Fin n') (ψ₁ ψ₂ : E3 → (Y l₁).manifold.carrier)
            (e' : (Y l₁).manifold.carrier → (Z l₀).manifold.carrier),
          (Z l₀).IsSelfSum (Y l₁) ψ₁ ψ₂ e' t x ∧ (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧
          (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
          ∀ y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1, κ l₀ (e' y) = e (ι l₁ y)))
    {C' : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {Ψ : ∀ i, (C' i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier} {χ : E3 → C.Carrier}
    (hC : IsCubeFamily C C' Ψ χ d δ x' x' P) (hc : c ∈ Ioc (0 : ℝ) (1 / 20))
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 10))
    (hχ : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e (φ₁ (capColumn c z)))
    (ht : ∃ q ∈ t, ∀ g, weightDegree g q.1 → ∀ m : ℤ, g ≠ QuotientAddGroup.mk (m : ℂ))
    (hc₁ : ∀ b ∈ P₁.coupons, ∀ p, ‖b.1 p‖ < 4)
    (hexit : ∃ p ∈ P₁.ribbons, (∀ g, weightDegree g p.colour → g ∉ integralDegrees) ∧
      p.direction.proj = p.framed.proj ∧ ‖p.framed.proj‖ = 4 ∧
      ⟪p.framed.proj, (p.direction.2 : E3)⟫ ≠ 0)
    (a z : Fin n → ℂ) (hz : ∀ i, (C' i).IsZValue (z i))
    (hsum : ∀ {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier}, X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x →
      ConnectedSpace Y₁.manifold.carrier → ConnectedSpace Y₂.manifold.carrier →
      Y₁.IsCompatible → Y₂.IsCompatible →
      (∃ γ : C(Circle, ↥Y₁.graph.imageᶜ),
        ∀ m : ℤ, Y₁.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) →
      (∃ γ : C(Circle, ↥Y₂.graph.imageᶜ),
        ∀ m : ℤ, Y₂.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) →
      ∀ {χ₀ : E3 → X.manifold.carrier}, IsPositiveEmbedding X.manifold.orientation χ₀ →
      (∀ w ∈ columnBox (-(1 + δ)) (1 + δ), χ₀ w = e₁ (ψ₁ (capColumn c w))) →
      ∀ (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
        (hG : ∀ i, (G i).numEnds = 0)
        (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (∀ i, ShowsInCube χ₀ (G i) (d i) δ x' x' (P i)) →
      (∀ i, (RibbonPicture.ofGraph (G i)).restrict (χ₀ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph X.graph).restrict (χ₀ '' closedBox)ᶜ) →
      (∀ i, X.AgreesOutside (G i) (η i) (χ₀ '' closedBox)) →
      ∀ v : Fin n → ℂ, (∀ i, IsCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i)) →
        ∑ i, a i * v i = 0)
    (hself : ∀ {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
      {e' : Y.manifold.carrier → X.manifold.carrier}, X.IsSelfSum Y ψ₁ ψ₂ e' t x →
      ConnectedSpace Y.manifold.carrier → Y.IsCompatible →
      (∃ e₀, ∃ s ∈ interior (Y.graph.domain e₀),
        Y.graph.curve e₀ s ∉ ψ₁ '' closedBall 0 4 ∪ ψ₂ '' closedBall 0 4 ∧
        ∀ g, weightDegree g (Y.graph.strandColour e₀) → g ∉ integralDegrees) →
      ∀ {χ₀ : E3 → X.manifold.carrier}, IsPositiveEmbedding X.manifold.orientation χ₀ →
      (∀ w ∈ columnBox (-(1 + δ)) (1 + δ), χ₀ w = e' (ψ₁ (capColumn c w))) →
      ∀ (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
        (hG : ∀ i, (G i).numEnds = 0)
        (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (∀ i, ShowsInCube χ₀ (G i) (d i) δ x' x' (P i)) →
      (∀ i, (RibbonPicture.ofGraph (G i)).restrict (χ₀ '' closedBox)ᶜ =
        (RibbonPicture.ofGraph X.graph).restrict (χ₀ '' closedBox)ᶜ) →
      (∀ i, X.AgreesOutside (G i) (η i) (χ₀ '' closedBox)) →
      ∀ v : Fin n → ℂ, (∀ i, IsCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i)) →
        ∑ i, a i * v i = 0) :
    ∑ i, a i * z i = 0 := by
  obtain ⟨n', Y, ι, hD', hY⟩ := N.exists_isComponentDecomposition
  obtain ⟨m, Z, κ, l₀, hD, hcase⟩ := hcomp Y ι hD'
  obtain ⟨q, hq, hdeg⟩ := ht
  have hcol : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ), 1 < ‖capColumn c w‖ ∧ ‖capColumn c w‖ < 4 :=
    fun w hw ↦ by
      have := norm_capColumn_mem (Ioc_subset_Icc_self hc)
        (Skein.columnBox_subset (by linarith [hδ.2]) (by linarith [hδ.2]) hw)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h0 : (0 : E3) ∈ columnBox (-(1 + δ)) (1 + δ) :=
    Skein.closedBox_subset_columnBox hδ.1.le fun i ↦ by simp
  -- the invariants of the members are computable
  have hinv : ∀ {X : ColouredTriple r} {χ₀ : E3 → X.manifold.carrier}
      (G : Fin n → EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier)
      (hG : ∀ i, (G i).numEnds = 0)
      (η : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (∀ i, ShowsInCube χ₀ (G i) (d i) δ x' x' (P i)) → ∀ v : Fin n → ℂ,
      (∀ i, IsExtendedCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i)) →
      ∀ i, IsCGPInvariant ⟨X.manifold, G i, hG i, η i⟩ (v i) := fun G hG η hs v hv i ↦ by
    obtain ⟨e', he'⟩ := (hs i).exists_strand_colour hδ.1.le hq
    exact (hv i).isCGPInvariant ((hv i).2.1.1.exists_omega_ne_int_of_degree (e := e')
      fun g hg ↦ hdeg g (he' ▸ hg))
  have hω : ∀ l, (∃ e', (Y l).graph.strandColour e' = q.1) →
      ∃ γ : C(Circle, ↥(Y l).graph.imageᶜ),
        ∀ m : ℤ, (Y l).omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ) :=
    fun l ⟨e', he'⟩ ↦ (hY l).1.exists_omega_ne_int_of_degree (e := e')
      fun g hg ↦ hdeg g (he' ▸ hg)
  rcases hcase with ⟨l₁, l₂, ψ₁, ψ₂, e₁, e₂, hs, hψ, hκ⟩ | ⟨l₁, ψ₁, ψ₂, e', hs, hψ, hψP, hκ⟩
  · have hχ₀ : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ),
        κ l₀ (e₁ (ψ₁ (capColumn c w))) = χ w := fun w hw ↦ by
      rw [hκ _ fun ⟨v, hv, hvw⟩ ↦ absurd
        ((hs.chart₁.injective hvw) ▸ mem_closedBall_zero_iff.1 hv) (hcol w hw).1.not_ge, hψ,
        hχ w hw]
    refine hC.sum_mul_eq_zero_of_component (existsUnique_isExtendedCGPInvariant hr)
      (IsExtendedCGPInvariant.of_isDiffeomorphic hr) hD l₀ ⟨_, hχ₀ 0 h0⟩ a z hz
      fun {χ₀} G hG η hpos hκχ hshow hpic hag v hv ↦ ?_
    exact hsum hs (hD'.connectedSpace l₁) (hD'.connectedSpace l₂) (hY l₁).1 (hY l₂).1
      (hω l₁ (hs.exists_strand hq).2.1) (hω l₂ (hs.exists_strand hq).2.2) hpos
      (fun w hw ↦ hD.injective l₀ ((hκχ w).trans (hχ₀ w hw).symm)) G hG η hshow hpic hag v
      (hinv G hG η hshow v hv)
  · have hχ₀ : ∀ w ∈ columnBox (-(1 + δ)) (1 + δ),
        κ l₀ (e' (ψ₁ (capColumn c w))) = χ w := fun w hw ↦ by
      rw [hκ _ ?_, hψ, hχ w hw]
      rintro (⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩)
      · exact absurd ((hs.chart₁.injective hvw) ▸ mem_closedBall_zero_iff.1 hv)
          (hcol w hw).1.not_ge
      · exact disjoint_left.1 hs.disjoint
          ⟨_, mem_closedBall_zero_iff.2 (hcol w hw).2.le, rfl⟩
          ⟨v, closedBall_subset_closedBall (by norm_num) hv, hvw⟩
    obtain ⟨p, hp, hpdeg, hdir, hn, hcross⟩ := hexit
    obtain ⟨e₀, he₀, s, hs₀, hs₂, hs₁⟩ := hs.chart₁.exists_strand_off_mem hψP hc₁ hp hdir hn hcross
      (hs.chart₂.isClosed_image 4).isOpen_compl
      (disjoint_left.1 hs.disjoint ⟨_, mem_closedBall_zero_iff.2 hn.le, rfl⟩)
    refine hC.sum_mul_eq_zero_of_component (existsUnique_isExtendedCGPInvariant hr)
      (IsExtendedCGPInvariant.of_isDiffeomorphic hr) hD l₀ ⟨_, hχ₀ 0 h0⟩ a z hz
      fun {χ₀} G hG η hpos hκχ hshow hpic hag v hv ↦ ?_
    exact hself hs (hD'.connectedSpace l₁) (hY l₁).1
      ⟨e₀, s, hs₀, fun h ↦ h.elim hs₁ hs₂, he₀ ▸ hpdeg⟩ hpos
      (fun w hw ↦ hD.injective l₀ ((hκχ w).trans (hχ₀ w hw).symm)) G hG η hshow hpic hag v
      (hinv G hG η hshow v hv)

end DecoratedCobordism

open DecoratedCobordism

variable {t : List (TangleEnd (UnrolledWeightModule r))} {x x' : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {n : ℕ}
  {d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t}
  {δ c : ℝ}
  {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- **Relations of states at a cut sphere.** Cobordisms that vary one in a column across the sphere
of a cut give, beside every identity and after every state, states with the linear relations of
the values of closed manifolds that vary in such a column. -/
theorem IsStatePairing.sum_smul_vector_eq_zero_of_cut (hr : ¬ 4 ∣ r) {Q : StatePairing r}
    (hQ : IsStatePairing Q) (a : Fin n → ℂ)
    (hclosed : ∀ {C N : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
      {φ₁ φ₂ : E3 → N.Carrier} {e : N.Carrier → C.Carrier},
      C.IsSphereCut N φ₁ φ₂ e t x P₁ P₂ →
      ∀ {C' : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
        {Ψ : ∀ i, (C' i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C.Carrier}
        {χ : E3 → C.Carrier}, IsCubeFamily C C' Ψ χ d δ x' x' P →
      (∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e (φ₁ (capColumn c z))) →
      ∀ z : Fin n → ℂ, (∀ i, (C' i).IsZValue (z i)) → ∑ i, a i * z i = 0)
    {S T B : DecoratedSurface r} {M₀ N : DecoratedCobordism S T} {φ₁ φ₂ : E3 → N.Carrier}
    {e : N.Carrier → M₀.Carrier} (h : M₀.IsSphereCut N φ₁ φ₂ e t x P₁ P₂)
    (h₀ : M₀.HasAdaptedCollar) (h₀i : M₀.HasAdaptedInCollar) (hN : N.HasAdaptedCollar)
    (hNi : N.HasAdaptedInCollar) {M : Fin n → DecoratedCobordism S T}
    {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier} {χ : E3 → M₀.Carrier}
    (hM : IsCubeFamily M₀ M ψ χ d δ x' x' P) (hMo : ∀ i, (M i).HasAdaptedCollar)
    (hMi : ∀ i, (M i).HasAdaptedInCollar)
    (hχ : ∀ z ∈ columnBox (-(1 + δ)) (1 + δ), χ z = e (φ₁ (capColumn c z)))
    {W : DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion S)}
    {X : Fin n → DecoratedCobordism (DecoratedSurface.empty r) (B.disjointUnion T)}
    (hX : ∀ i, IsComposite W (B.identityCylinder.disjointSum (M i)) (X i)) :
    ∑ i, a i • universalSpace.vector (Q (B.disjointUnion T)) (X i) = 0 := by
  refine universalSpace.ext_evaluate fun K ↦ ?_
  simp only [map_sum, map_smul, map_zero, universalSpace.evaluate_vector, smul_eq_mul]
  obtain ⟨K₀, hK, -, hK₀⟩ := K.exists_adaptedCollars
  obtain ⟨W₀, hW, hW₀, -⟩ := W.exists_adaptedCollars
  obtain ⟨C₀, α₀, g₀⟩ := exists_isCollarGluing _ K₀
    (B.hasAdaptedCollar_identityCylinder.disjointSum h₀) hK₀
  obtain ⟨C₀', α', g'⟩ := exists_isCollarGluing _ K₀
    (B.hasAdaptedCollar_identityCylinder.disjointSum hN) hK₀
  choose L α g using fun i ↦ exists_isCollarGluing _ K₀
    (B.hasAdaptedCollar_identityCylinder.disjointSum (hMo i)) hK₀
  obtain ⟨E, hE, hE₁, -⟩ := (h.disjointSum_left B.identityCylinder).glued_left g₀ g'
  obtain ⟨Ψ, hΨ⟩ := (hM.disjointSum_left B.identityCylinder).glued_left g₀ g
  obtain ⟨D₀, β₀, k₀⟩ := exists_isCollarGluing W₀ C₀ hW₀
    (g₀.hasAdaptedInCollar (B.hasAdaptedInCollar_identityCylinder.disjointSum h₀i))
  obtain ⟨D₀', β', k'⟩ := exists_isCollarGluing W₀ C₀' hW₀
    (g'.hasAdaptedInCollar (B.hasAdaptedInCollar_identityCylinder.disjointSum hNi))
  choose D β k using fun i ↦ exists_isCollarGluing W₀ (L i) hW₀
    ((g i).hasAdaptedInCollar (B.hasAdaptedInCollar_identityCylinder.disjointSum (hMi i)))
  obtain ⟨F, hF, -, hF₂⟩ := hE.glued_right k₀ k'
  obtain ⟨Φ, hΦ⟩ := hΨ.glued_right k₀ k
  refine hclosed hF hΦ (fun z hz ↦ ?_) _ fun i ↦ ?_
  · refine Eq.trans ?_ (hF₂ _).symm
    refine congrArg (β₀ ∘ (W₀.bordism.gluing C₀.bordism).inr) (Eq.trans ?_ (hE₁ _).symm)
    exact congrArg (fun p ↦ (α₀ ∘ ((B.identityCylinder.disjointSum M₀).bordism.gluing
      K₀.bordism).inl) (Sum.inr p)) (hχ z hz)
  · have hL₀ : IsComposite (B.identityCylinder.disjointSum (M i)) K₀ (L i) :=
      ⟨_, _, _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
        (g i).isGluing⟩
    have hD : IsComposite W₀ (L i) (D i) :=
      ⟨_, _, _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
        (k i).isGluing⟩
    rw [IsStatePairing.apply_composite hQ
      (existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
        (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr))
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦ IsComposite.isDiffeomorphic_assoc
        (fun h h' ↦ IsComposite.isDiffeomorphic h h') h₁ h₂ h₃ h₄) (hX i)
      (hL₀.of_isDiffeomorphic (isDiffeomorphic_refl _) hK.symm (isDiffeomorphic_refl _))]
    exact (hQ _ (L i) W).2 (D i)
      (hD.of_isDiffeomorphic hW.symm (isDiffeomorphic_refl _) (isDiffeomorphic_refl _))

end Canon

end
