/-
Proof of the existence of conformal blocks bases.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.CurveOperator
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.DualData
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.NearlyDualBasis
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingOddOrder
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.WRT.ConformalBlocks.Statements

/-!
# Conformal blocks bases

The proof of `WRT.exists_conformalBlocksBasis`.

## Main results

* `WRT.exists_conformalBlocksBasis_proved`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace WRT

-- The imports offer further instances for the charts and the smooth structure of `ℝ` and for the
-- order of sets.
attribute [local instance 2000] chartedSpaceSelf ContMDiffAdd.toIsManifold in
attribute [local instance 2000] ChainCompletePartialOrder.toPartialOrder in
attribute [local instance 2000] HeytingAlgebra.toOrderBot in
/-- **Conformal blocks bases.**

Route: the source quotes the basis from Turaev's construction from a modular category and lists
the properties of that category that it uses: distinct eigenvalues of the meridians
(`Canon.loopEigen_injOn`) and the compatible triples
(`Canon.SimpleDiagram.IsPantsDecomposition.mem_crossingSpan_of_not_isAdmissibleTriple`).  Here
the vectors are not coloured graphs but come from a triangular elimination of the crossing
numbers with the curves, with a count of the colourings of a spine
(`Canon.exists_colouring_basis_of_isNearlyDual`).  The first handlebody of the splitting is
identified with the standard handlebody and, as the cited theory is at roots of even order, its
skeins at `A` with those at `-A` by flip signs
(`WRT.HeegaardSplitting.exists_stateSpace_equiv_of_odd`).  The topological discs are replaced by
nearby smooth meridian discs, to which the spine stays nearly dual
(`WRT.HeegaardSplitting.exists_dualData`).  The number of curves is counted on the spine
(`Canon.EmbeddedTrivalentGraph.numEdges_add_one`). -/
theorem exists_conformalBlocksBasis_proved
    {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (g : ℕ) (hg : 1 ≤ g) (S : Surface.ClosedOriented F g)
    (s : HeegaardSplitting S.orientation g)
    (A : ℂˣ) (N : ℕ) (hA : IsPrimitiveRoot (A : ℂ) N) (hN : Odd N) (hN₃ : 3 ≤ N)
    {E V : Type*} (γ : E → Set F) (hγ : Function.Injective γ)
    (hP : Surface.IsPantsDecomposition (Set.range γ))
    (hγL : ∀ e, ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = γ e ×ˢ Set.Icc (-1) 1)
    (D : E → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDγ : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ = (fun p => s.bicollar (p, 0)) '' γ e)
    (ends : V → Fin 3 → E) (vert : V → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (edge : E → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hΓ : Manifold3.IsTrivalentGraph ends vert edge)
    (hΓH : ∀ e, edge e ⊆ (s.upper : Set _)ᶜ)
    (hret : Topology.IsDeformationRetract
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' ⋃ e, edge e))
    (hmeet : ∀ e e', e ≠ e' → Disjoint (edge e) (D e'))
    (hone : ∀ e, ∃! x, x ∈ edge e ∩ D e) :
    (∃ b : Module.Basis (colourings N ends Empty.elim Empty.elim) ℂ (BHMVSpace s ℂ A),
      (∀ σ : colourings N ends Empty.elim Empty.elim, (∀ e, σ.1 e = 0) →
        b σ = BHMVSpace.ofLink s ℂ A ∅) ∧
      ∀ (e : E) (σ : colourings N ends Empty.elim Empty.elim),
        skeinOperator s ℂ A (Skein.curveClass S.orientation ℂ A (γ e)) (b σ) =
          (-(A : ℂ) ^ (2 * σ.1 e + 2) - ((A : ℂ) ^ (2 * σ.1 e + 2))⁻¹) • b σ) ∧
    Nat.card E = (if g = 1 then 1 else 3 * g - 3) ∧
    ∀ m n : ℕ, Even m → Even n → m + 3 ≤ N → n + 3 ≤ N →
      -(A : ℂ) ^ (2 * m + 2) - ((A : ℂ) ^ (2 * m + 2))⁻¹ =
        -(A : ℂ) ^ (2 * n + 2) - ((A : ℂ) ^ (2 * n + 2))⁻¹ → m = n := by
  classical
  have := s.compactSpace
  have : ConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    (Canon.StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨x, hx⟩ := Canon.StandardSurface.exists_meridianVertex g
  obtain ⟨φ, -⟩ := s.exists_surfaceDiffeomorph x hx
  have : Nonempty F := Nonempty.map φ inferInstance
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have hbij : ∀ p, Bijective (Canon.differential (𝓡 2) (𝓡 2) φ p) := fun p =>
    (φ.mfderivToContinuousLinearEquiv (by simp) p).bijective
  set o := S.orientation.toOther.comap φ (φ.contMDiff.of_le (by simp)) hbij
  have ho : Canon.IsOrientationPreserving o S.orientation.toOther φ :=
    S.orientation.toOther.isOrientationPreserving_comap _ _ _
  obtain ⟨e, he⟩ := s.exists_sideDiffeomorph
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  have hec' : ∀ p (t : Canon.openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : Canon.SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))) := fun p t ht => by
    obtain ⟨u, hu⟩ : ∃ u : Canon.openUnitInterval, (u : ℝ) = 2 * t - 1 :=
      ⟨⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩, rfl⟩
    have hr : Canon.Skein.raise (p, u) = (p, t) :=
      Prod.ext rfl (Subtype.ext (show (1 + (u : ℝ)) / 2 = t by rw [hu]; ring))
    rw [← hr, hec, s.coe_collar]
    simp only [Skein.OtherBridge.fromThickening, lowerCollar,
      Skein.OtherBridge.lineHeight]
    refine congrArg (fun r => s.bicollar (p, r)) ?_
    have h1 : (0 : ℝ) < u := u.2.1
    have h2 : (0 : ℝ) < 1 - u := sub_pos.2 u.2.2
    rw [Real.exp_log (div_pos h1 h2)]
    rw [hu] at h2 ⊢
    field_simp
    ring
  obtain ⟨P, d, Γ, ι, ε, hPd, hd, hret', hdual, hγP, hcard, hcol⟩ :=
    s.exists_dualData hg e hec' hc φ o ho hγ hP hγL D hD hDH hDγ hΓ hΓH hret hmeet hone
  obtain ⟨u, hu0, hu⟩ := Canon.exists_colouring_basis_of_isNearlyDual hN hN₃ hA hg o
    (hc.comp_diffeomorph φ ho) hPd hd Γ hret' ι hdual
  -- the comparison of skein modules
  obtain ⟨ΦL, -, hΦL⟩ := Skein.OtherBridge.exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LA)
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := Skein.OtherBridge.exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LA)
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := Skein.OtherBridge.exists_algHom_surjective_of_triple S.orientation ℂ A
    fun L LA LB hL h => Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LA)
      (Skein.OtherBridge.isInterior_of_boundarylessManifold LB) h
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : ConnectedSpace F := φ.surjective.connectedSpace φ.continuous
  have := Canon.BHMVPlanar.pathConnectedSpace_of_collar hc
  obtain ⟨x₀⟩ : Nonempty (Canon.standardHandlebodyUnion [g]) := inferInstance
  obtain ⟨Θ, hΘ0, hΘ⟩ := s.exists_stateSpace_equiv_of_odd ΦL hΦL ΦS hΦS π hπ hA hN hN₃ he hc hec x₀
  let q : {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring N σ} ≃
      colourings N ends Empty.elim Empty.elim :=
    { toFun := fun σ => ⟨σ.1 ∘ ε.symm, (hcol N hN₃ hN _).1 (by simpa using σ.2)⟩
      invFun := fun σ => ⟨fun i => σ.1 (ε i), (hcol N hN₃ hN _).2 σ.2⟩
      left_inv := fun σ => Subtype.ext (funext fun i => by simp)
      right_inv := fun σ => Subtype.ext (funext fun i => by simp) }
  refine ⟨⟨(u.map Θ).reindex q, fun σ hσ => ?_, fun i σ => ?_⟩, hcard,
      fun m n hm hn hm3 hn3 h => ?_⟩
  · rw [Basis.reindex_apply, Basis.map_apply,
      hu0 _ (funext fun i => hσ (ε i)), hΘ0]
  · obtain ⟨k, rfl⟩ : ∃ k, ε (ι k) = i := ⟨ι.symm (ε.symm i), by simp⟩
    obtain ⟨T, hT, hTu⟩ := hu k
    let ψ := P.component k
    have hTL := hT.of_comp_diffeomorph hc φ ho (φ.injective.prodMap injective_id)
      (φ.contMDiff.prodMap contMDiff_id) fun z => (Canon.Skein.isOrientationPreserving_thicken
        φ.contMDiff ho).injective_mfderiv z
    have hdeg := (hd k).modTwoDegree_eq_one x₀ (Canon.Skein.raise
      (ψ 0, Canon.middleHeight)).2
    have hπγ : π (Canon.SkeinAlgebra.mk S.orientation.toOther ℂ A
        (ψ.flatLift.map (φ.contMDiff.prodMap contMDiff_id) (φ.injective.prodMap injective_id)
          fun z => (Canon.Skein.isOrientationPreserving_thicken
            φ.contMDiff ho).injective_mfderiv z)) =
        Skein.curveClass S.orientation ℂ A (γ (ε (ι k))) := by
      rw [Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A (ψ.flatLift_map_isIsotopic φ _ _ _),
        hπ _ _ (Skein.OtherBridge.thickeningClass_flatLift _), Skein.curveClass_of_boundaryless,
        Canon.SimpleClosedCurve.range_mapDiffeomorph, hγP]
    rw [← hπγ, Basis.reindex_apply, Basis.map_apply, hΘ _ T hTL (hdeg _ fun i => rfl), hTu,
      map_smul]
    refine congrArg (fun r : ℂ => r • _) ?_
    show -(A : ℂ) ^ (2 * σ.1 (ε (ι k)) + 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * σ.1 (ε (ι k)) + 2) = _
    rw [Units.val_inv_eq_inv_val, inv_pow]
  · refine Canon.loopEigen_injOn hN hA ⟨hm, by omega⟩ ⟨hn, by omega⟩ ?_
    simpa only [Canon.Skein.Encircling.loopEigen, Units.val_inv_eq_inv_val, inv_pow] using h

end WRT

end
