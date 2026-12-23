import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.UnionAlong
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryPieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryTrade.Reading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ComponentsOn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.NormalisingConstants
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Basic
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# Values of closed manifolds related by surgery on a coloured core

A closed decorated manifold that is the surgery along one tube of another manifold, and the
latter with the core of the tube coloured by the modules of a Kirby colour: away from the
component of the tube the pieces agree, and at that component the invariants differ by the
normalisations of two presenting links. So the value of the first is a multiple of the sum of the
values of the others, by `λ` and a power of `δ` that is fixed by the weights and by a signature.

## Main results

* `Canon.DecoratedCobordism.exists_zValue_of_surgeryTrade`
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The factor of the components at the tube: Betti numbers from the two presenting links turn
their normalisations into `λ` and a power of `δ`. -/
private theorem lambda_pow_mul_eq (hr : ¬ 4 ∣ r) {bC bB a b c d k : ℕ} {y S : ℂ}
    (hC : bC + (a + b) = k + 1) (hB : bB + (c + d) = k)
    (h : y * (deltaPlus r ^ a * deltaMinus r ^ b) = deltaPlus r ^ c * deltaMinus r ^ d * S) :
    cgpLambda r ^ bC * y = cgpLambda r * cgpLambda r ^ bB *
      cgpDelta r ^ (((c : ℤ) - d) - ((a : ℤ) - b)) * S := by
  have hp := cgpLambda_mul_deltaPlus (r := r) hr
  have hm := cgpDelta_mul_cgpLambda_mul_deltaMinus (r := r) hr
  have hd : cgpDelta r ≠ 0 := fun h0 => by simp [h0] at hm
  have key : ∀ m n : ℕ, cgpLambda r ^ (m + n) * (deltaPlus r ^ m * deltaMinus r ^ n) =
      cgpDelta r ^ ((m : ℤ) - n) := fun m n => by
    rw [pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow, hp, eq_inv_of_mul_eq_one_right hm,
      inv_pow, zpow_sub₀ hd, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  refine mul_right_cancel₀ (zpow_ne_zero ((a : ℤ) - b) hd) ?_
  calc cgpLambda r ^ bC * y * cgpDelta r ^ ((a : ℤ) - b)
      = cgpLambda r ^ (bC + (a + b)) * (y * (deltaPlus r ^ a * deltaMinus r ^ b)) := by
        rw [← key a b, pow_add]; ring
    _ = cgpLambda r * cgpLambda r ^ bB * cgpDelta r ^ ((c : ℤ) - d) * S := by
        rw [h, hC, ← hB, ← key c d, pow_succ, pow_add]; ring
    _ = _ := by
        rw [show cgpDelta r ^ ((c : ℤ) - d) = cgpDelta r ^ (((c : ℤ) - d) - ((a : ℤ) - b)) *
          cgpDelta r ^ ((a : ℤ) - b) by rw [← zpow_add₀ hd, sub_add_cancel]]
        ring

namespace DecoratedCobordism

/-- A closed decorated manifold has a decomposition on the components of a diffeomorphic one. -/
private theorem exists_decomposition_symm
    (D : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
    (φ : D.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier)
    (hφ : IsOrientationPreserving D.bordism.orientation B.orientation φ) {n : ℕ}
    {A : Fin n → ClosedOrientedManifold 3} {e : ∀ i, (A i).carrier → B.carrier}
    (hA : ∀ i, ConnectedSpace (A i).carrier)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e i))
    (ho : ∀ i, IsOrientationPreserving (A i).orientation B.orientation (e i))
    (hb : Bijective fun p : Σ i, (A i).carrier => e p.1 p.2) :
    ∃ (G : ∀ i, EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) (A i).carrier)
      (hG : ∀ i, (G i).numEnds = 0)
      (om : ∀ i, singularHomology 1 ↥(G i).imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      D.IsComponentDecomposition (fun i => ⟨A i, G i, hG i, om i⟩) fun i => φ.symm ∘ e i := by
  have hs : IsOrientationPreserving B.orientation D.bordism.orientation φ.symm := fun q => by
    refine PreservesOrientationAt.of_comp_left (g := φ) (hφ (φ.symm q)) ?_
      (φ.mdifferentiable (by simp) _) (φ.symm.mdifferentiable (by simp) _)
    exact (preservesOrientationAt_id q).congr
      (Filter.Eventually.of_forall fun x => φ.apply_symm_apply x)
  exact D.exists_isComponentDecomposition_of_pieces (e := fun i => φ.symm ∘ e i) hA
    (fun i a => (hd i a).comp (K := collarModel 2) (P := D.Carrier) (φ.symm.isLocalDiffeomorph _))
    (fun i a => PreservesOrientationAt.comp (hs (e i a)) (ho i a)
      (φ.symm.mdifferentiable (by simp) _) ((hd i).mdifferentiable (by simp) a))
    (φ.symm.bijective.comp hb)

variable
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)
  (hreading : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (hread : ∀ (X : ColouredTriple r) (L : SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : SphereThree → X.manifold.carrier)
    (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (T : SpaceRibbonGraph r)
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ),
    L.toLink.HasTubeFramings τ L.framingNumber →
    L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ → X.IsReadBy L ψ T g →
    X.IsCompatible → (L.numComponents ≠ 0 ∨ X.HasProjectiveEdge) →
    (∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) → (∀ i, IsKirbyColour r (g i) (Ω i)) →
    X.IsCGPInvariant (L.normalizedValue r (T.valueWithLoops L.toFramedLink Ω)))

include hE hI hreading hread in
/-- The value of a closed decorated manifold that is the surgery along a tube, whose meridian
takes the degree of a Kirby colour, is `λ` times a power of `δ` times the sum of the values with
the core coloured by the modules of that colour, in any matrix that allows the values on the tube
in its component. -/
theorem exists_zValue_of_surgeryTrade (hr : ¬ 4 ∣ r)
    {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {B : Bordism (DecoratedSurface.empty r).surface (DecoratedSurface.empty r).surface}
    {θ : Fin 1 → Circle × ℂ → B.carrier} {ρ : Fin 1 → Circle × ℂ → C.Carrier}
    {Ψ : B.carrier → C.Carrier}
    (hgl : IsFramedSurgeryGluing B.orientation C.bordism.orientation θ ρ Ψ)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) B.carrier}
    (hn : G.numEnds = 0) (hG : Disjoint G.image (range (θ 0)))
    (hGC : EmbeddedRibbonGraph.IsCarriedBy Ψ G C.graph)
    {K : FramedLink (collarModel 2) B.carrier} (hK : K.numComponents = 1)
    (hKb : ∀ i t, K.band i t = B.straightCore (θ 0) t)
    {z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : UnrolledWeightModule r →₀ ℂ}
    (hΩ : IsKirbyColour r z Ω)
    {CU : UnrolledWeightModule r →
      DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    {w : ℤ}
    (hCU : ∀ U ∈ Ω.support, (CU U).weight = w ∧
      ∃ φ : (CU U).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier,
        IsOrientationPreserving (CU U).bordism.orientation B.orientation φ ∧
        (∃ h, EmbeddedRibbonGraph.IsCarriedBy φ (CU U).graph
          ((K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
            fun _ => U).1.union G h)) ∧
        ∃ J : C((CU U).Complement, C.Complement), (∀ p, (J p : C.Carrier) = Ψ (φ p.1)) ∧
          ∀ c, RelativeCohomologyOne.toHomologyHom C.omega (singularHomologyMap 1 J c) =
            RelativeCohomologyOne.toHomologyHom (CU U).omega c)
    (hz : ∀ b : C(Circle, C.Complement),
      (∀ w : Circle, (b w : C.Carrier) = Ψ (θ 0 (1, (w : ℂ)))) →
        RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass b) = z) :
    ∃ (Z : ClosedOrientedManifold 3) (f : Z.carrier → B.carrier)
      (θ₀ : Fin 1 → Circle × ℂ → Z.carrier) (hθ : IsEmbeddedTubeFamily θ₀) (k : ℕ)
      (A : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℤ),
      Continuous f ∧ Injective f ∧ (∀ j p, f (θ₀ j p) = θ j p) ∧ A.IsSymm ∧
      (∀ u, hθ.values u ∈ linkingRelation A) ∧
      ∀ (zC : ℂ) (zU : UnrolledWeightModule r → ℂ), C.IsZValue zC →
        (∀ U ∈ Ω.support, (CU U).IsZValue (zU U)) →
          zC = cgpLambda r * cgpDelta r ^ (C.weight - w -
              (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁)) *
            ∑ U ∈ Ω.support, Ω U * zU U := by
  classical
  have : IsEmpty (DecoratedSurface.empty r).toExtendedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  obtain ⟨U₀, hU₀⟩ := hΩ.exists_mem_support
  -- a choice of a coloured core for every module
  obtain ⟨v, hv, hvU⟩ : ∃ v : UnrolledWeightModule r → UnrolledWeightModule r,
      (∀ U, v U ∈ Ω.support) ∧ ∀ U ∈ Ω.support, v U = U := by
    refine ⟨fun U => if U ∈ Ω.support then U else U₀, fun U => ?_, fun U h => if_pos h⟩
    dsimp only
    split_ifs with h
    exacts [h, hU₀]
  choose φ hφo hcarU J hJ hJω using fun U => (hCU (v U) (hv U)).2
  -- the components
  obtain ⟨n, Y₀, ι₀, h₀, -⟩ := (CU (v U₀)).exists_isComponentDecomposition
  let A : Fin n → ClosedOrientedManifold 3 := fun i => (Y₀ i).manifold
  let e : ∀ i, (A i).carrier → B.carrier := fun i => φ U₀ ∘ ι₀ i
  have hA : ∀ i, ConnectedSpace (A i).carrier := h₀.connectedSpace
  have hd : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e i) := fun i a =>
    (h₀.isLocalDiffeomorph i a).comp (K := collarModel 2) (P := B.carrier)
      ((φ U₀).isLocalDiffeomorph _)
  have ho : ∀ i, IsOrientationPreserving (A i).orientation B.orientation (e i) := fun i a =>
    PreservesOrientationAt.comp (hφo U₀ (ι₀ i a)) (h₀.isOrientationPreserving i a)
      ((φ U₀).mdifferentiable (by simp) _) ((h₀.isLocalDiffeomorph i).mdifferentiable (by simp) a)
  have hb : Bijective fun p : Σ i, (A i).carrier => e p.1 p.2 :=
    (φ U₀).bijective.comp h₀.2.2.2.1
  have hi : ∀ i, Injective (e i) := fun i => (φ U₀).injective.comp (h₀.injective i)
  have hsame : ∀ {i k} {a : (A i).carrier} {b : (A k).carrier}, e i a = e k b → i = k :=
    fun {i k a b} he => congrArg Sigma.fst (hb.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨k, b⟩) he)
  have hcl : ∀ i, IsClopen (range (e i)) := fun i =>
    ⟨(isCompact_range (hd i).contMDiff.continuous).isClosed, (hd i).isOpen_range⟩
  obtain ⟨n', Y', χ, hY', hadm'⟩ := C.exists_isComponentDecomposition
  obtain ⟨i₀, σ, g, θ₀, ρ₀, hglue, heθ, hgχ, honly, hg⟩ := hgl.exists_pieces hA hd ho hb
    (A' := fun k => (Y' k).manifold) hY'.connectedSpace hY'.isLocalDiffeomorph
    hY'.isOrientationPreserving hY'.2.2.2.1
  -- the gluing map off the core
  let O : Set B.carrier := (coreCircle (θ 0))ᶜ
  have hθe : IsOpenEmbedding (θ 0) := (hgl.link.tube 0).isOpenEmbedding
  have hO : IsOpen O := (isCompact_range (hθe.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hcore : (⋃ j, coreCircle (θ j)) = coreCircle (θ 0) :=
    Set.ext fun _ => by simp [Fin.exists_fin_one]
  have hinj : InjOn Ψ O := by
    show InjOn Ψ (coreCircle (θ 0))ᶜ
    rw [← hcore]
    exact hgl.injOn
  have hΨs : ContMDiffOn (collarModel 2) (collarModel 2) ∞ Ψ O := by
    show ContMDiffOn _ _ ∞ Ψ (coreCircle (θ 0))ᶜ
    rw [← hcore]
    exact hgl.contMDiffOn
  have hΨd : ∀ p ∈ O, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ Ψ p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      (B.isInteriorPoint_of_isEmpty p) (C.bordism.isInteriorPoint_of_isEmpty _)
      (hO.mem_nhds hp) hΨs (PreservesOrientation.bijective
        (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (F := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (hgl.orientation p fun j hj => hp (Subsingleton.elim j 0 ▸ hj)))
  have hGO : G.image ⊆ O := fun p hp hm => by
    obtain ⟨c, hc⟩ := hm
    exact disjoint_left.1 hG hp ⟨_, hc⟩
  have hoff : ∀ {i}, i ≠ i₀ → ∀ a, e i a ∈ O := by
    intro i hne a hm
    obtain ⟨c, hc⟩ := hm
    exact hne (honly i _ ⟨a, hc.symm⟩)
  let V : ∀ i, Set (A i).carrier := fun i => e i ⁻¹' O
  have hV : ∀ i, IsOpen (V i) := fun i => hO.preimage (hd i).contMDiff.continuous
  have hgi : ∀ i, InjOn (g i) (V i) := fun i a ha b hb' hab =>
    hi i (hinj ha hb' ((hgχ i a ha).symm.trans ((congrArg _ hab).trans (hgχ i b hb'))))
  have hgev : ∀ i, ∀ a ∈ V i, χ (σ i) ∘ g i =ᶠ[𝓝 a] Ψ ∘ e i := fun i a ha =>
    Filter.eventually_of_mem ((hV i).mem_nhds ha) (hgχ i)
  have hgd : ∀ i, ∀ a ∈ V i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g i) a := fun i a ha => by
    have hl : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (χ (σ i) ∘ g i) a :=
      ((hd i a).comp (K := collarModel 2) (P := C.Carrier)
        (hΨd _ ha)).congr_of_eventuallyEq (hgev i a ha)
    exact (hY'.isLocalDiffeomorph (σ i) (g i a)).of_comp
      ((hY'.isOpenEmbedding (σ i)).isInducing.continuousAt_iff.2 hl.contMDiffAt.continuousAt) hl
  -- the parts of the graph off the core, and their copies in the components
  choose P hPim hPs hPc using fun i =>
    ClosedEmbeddedRibbonGraph.exists_strandsAlong_eq ⟨G, hn⟩ (hcl i)
  have hsub : ∀ i, (Y' (σ i)).graph.image ⊆ g i '' V i := fun i y hy => by
    obtain ⟨p, hp, hpy⟩ := hGC.image_eq.symm.subset ((hY'.apply_mem_image_iff (σ i) y).2 hy)
    obtain ⟨⟨k, a⟩, rfl⟩ := hb.2 p
    have hχ : χ (σ k) (g k a) = χ (σ i) y := (hgχ k a (hGO hp)).trans hpy
    obtain rfl : k = i := σ.injective (hY'.eq_of_apply_eq hχ)
    exact ⟨a, hGO hp, hY'.injective _ hχ⟩
  choose H hHn hHV hHg hHs hHc using fun i =>
    EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn (hV i) (hgi i) (hgd i)
      (Y' (σ i)).graph (hsub i)
  have : Nonempty B.carrier := ⟨θ 0 (1, 0)⟩
  have hHe : ∀ i, EmbeddedRibbonGraph.IsCarriedBy (e i) (H i) (P i).1 := fun i => by
    obtain ⟨P', hs', hc', hP'⟩ := hY'.exists_part (σ i)
    have hPP : EmbeddedRibbonGraph.IsCarriedBy Ψ (P i).1 P'.1 := by
      refine hGC.restrict_clopen_of_contMDiffOn hn C.numEnds_eq_zero hO hGO hΨs
        (fun x hx => (bijective_differential (hΨd x (hGO hx)) (by simp)).injective) (hcl i)
        (hY'.isClopen_range (σ i)) (fun x hx => ?_) (hPs i) (hPc i) hs' hc'
      obtain ⟨⟨k, a⟩, rfl⟩ := hb.2 x
      rw [← hgχ k a (hGO hx)]
      refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨b, hb'⟩ => ?_⟩
      · obtain rfl : i = k := σ.injective (hY'.eq_of_apply_eq hy)
        exact mem_range_self a
      · obtain rfl : i = k := hsame hb'
        exact mem_range_self _
    have hHP : EmbeddedRibbonGraph.IsCarriedBy (χ (σ i) ∘ g i) (H i) P'.1 :=
      (hHg i).trans_of_contMDiffOn (fun a ha => (hgd i a (hHV i ha)).mdifferentiableAt (by simp))
        isOpen_univ (subset_univ _) (hY'.isLocalDiffeomorph (σ i)).contMDiff.contMDiffOn
        (fun y _ => (bijective_differential (hY'.isLocalDiffeomorph (σ i) y) (by simp)).injective)
        hP'
    exact EmbeddedRibbonGraph.IsCarriedBy.of_comp hO hinj hΨd
      ((hPim i).subset.trans (inter_subset_left.trans hGO))
      (fun a ha => ⟨(hd i).mdifferentiable (by simp) a,
        Filter.eventually_of_mem ((hV i).mem_nhds (hHV i ha)) fun b hb' =>
          ⟨hb', (hgχ i b hb').symm⟩⟩) hHP hPP
  -- the core
  obtain ⟨K₀, eK, hK₀b, hK₀im⟩ := hglue.link.exists_straightCores
  have hK₀n : K₀.numComponents = 1 := by simpa using (Fintype.card_congr eK).symm
  have hK₀b' : ∀ i t, K₀.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ₀ 0 ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := fun i t => by
    obtain ⟨j, rfl⟩ := eK.surjective i
    rw [hK₀b, Subsingleton.elim j 0]
  have hKp : ∀ i t, (K.band i t).proj = e i₀ (θ₀ 0 (Link.tubeCover (t, 0))) := fun i t =>
    (congrArg Bundle.TotalSpace.proj (hKb i t)).trans (heθ 0 _).symm
  have hKim : K.image = e i₀ '' K₀.image := Set.ext fun p => by
    rw [FramedLink.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨θ₀ 0 (Link.tubeCover (t, 0)), FramedLink.mem_image.2 ⟨eK 0, t,
        congrArg Bundle.TotalSpace.proj (hK₀b 0 t)⟩, (hKp i t).symm⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 ha
      exact ⟨⟨0, by omega⟩, t, (hKp _ t).trans (congrArg (e i₀)
        (congrArg Bundle.TotalSpace.proj (hK₀b' i t)).symm)⟩
  have hKr : K.image ⊆ range (e i₀) := hKim ▸ image_subset_range _ _
  have hK₀G : ∀ U, Disjoint (K₀.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      fun _ => U).1.image (H i₀).image := fun U => by
    rw [FramedLink.image_toRibbonGraph, hK₀im]
    refine disjoint_left.2 fun a ha hH => hHV i₀ hH ?_
    obtain ⟨j, c, rfl⟩ := mem_iUnion.1 ha
    exact ⟨c, (congrArg (fun j => θ j (c, 0)) (Subsingleton.elim j 0)).symm.trans
      (heθ j (c, 0)).symm⟩
  have hKc : ∀ U, EmbeddedRibbonGraph.IsCarriedBy (e i₀)
      (K₀.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1
      (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1 :=
    fun U => by
    refine .of_tangentMap_eq (finCongr (hK₀n.trans hK.symm)) (Equiv.refl _) (Equiv.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i t => ?_) (fun i => i.elim0)
      fun c => c.elim0
    show tangentMap (𝓡 3) (collarModel 2) (e i₀) (K₀.band i t) = K.band _ t
    refine (congrArg _ (hK₀b' i t)).trans ((tangentMap_comp_at _
      ((hd i₀).mdifferentiable (by simp) _) ?_).symm.trans (Eq.trans ?_ (hKb _ t).symm))
    · exact ((CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
        ((hglue.link.tube 0).isLocalDiffeomorph _)).mdifferentiableAt (by simp)
    · exact congrArg (fun F : ℝ × ℂ → B.carrier => tangentMap 𝓘(ℝ, ℝ × ℂ) (collarModel 2) F
        ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) (funext fun p => heθ 0 _)
  -- the triples on the components
  have hdecU := fun U => exists_decomposition_symm (CU (v U)) (φ U) (hφo U) hA hd ho hb
  choose GU hGUn om hdec using hdecU
  -- each carried onto its part
  have hparts : ∀ U i, ∃ Q : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (collarModel 2) B.carrier,
      EmbeddedRibbonGraph.IsCarriedBy (e i) (GU U i) Q ∧ (i ≠ i₀ → Q = (P i).1) ∧
        (i = i₀ → ∃ h, Q = (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
          fun _ => v U).1.union (P i).1 h) := fun U i => by
    obtain ⟨hd', hc⟩ := hcarU U
    obtain ⟨PU, hsU, hcU, hPU⟩ := (hdec U).exists_part i
    set L := (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => v U).1
      with hL
    have hLim : L.image = K.image := by rw [hL, FramedLink.image_toRibbonGraph]
    have hLs : ∀ S, K.image ⊆ S → L.strandsAlong (collarModel 2) id univ =
        L.strandsAlong (collarModel 2) id S := fun S hS => Subset.antisymm
      (fun q ⟨a, t, ht, _, he⟩ => ⟨a, t, ht,
        hS (hLim.subset (.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩))), he⟩)
      fun q ⟨a, t, ht, _, he⟩ => ⟨a, t, ht, trivial, he⟩
    have hLc : L.couponsAlong id = ∅ := range_eq_empty_iff.2 ⟨fun c => Fin.elim0 c⟩
    have hLn : L.numEnds = 0 := (K.toRibbonGraph fun _ => v U).2
    have hφU : ∀ p, φ U p ∈ range (e i) ↔ p ∈ range ((φ U).symm ∘ e i) := fun p =>
      ⟨fun ⟨a, ha⟩ => ⟨a, by simp [ha]⟩, fun ⟨a, ha⟩ => ⟨a, by simp [← ha]⟩⟩
    have hres : ∀ Q : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (collarModel 2) B.carrier,
        Q.strandsAlong (collarModel 2) id univ =
          (L.union G hd').strandsAlong (collarModel 2) id (range (e i)) →
        Q.couponsAlong id = (L.union G hd').couponsAlong id ∩ {q | ∀ p, q.2 p ∈ range (e i)} →
        EmbeddedRibbonGraph.IsCarriedBy (e i) (GU U i) Q := fun Q hQs hQc => by
      have h₁ := hc.restrict_clopen (CU (v U)).numEnds_eq_zero
        (show L.numEnds + G.numEnds = 0 by rw [hLn, hn])
        (φ U).contMDiff (fun p => ((φ U).mfderivToContinuousLinearEquiv (by simp) p).injective)
        ((hdec U).isClopen_range i) (hcl i) hφU hsU hcU hQs hQc
      refine (hPU.trans ((hdec U).isLocalDiffeomorph i).contMDiff (φ U).contMDiff
        (fun p => ((φ U).mfderivToContinuousLinearEquiv (by simp) p).injective) h₁).congr
        fun a _ => Filter.Eventually.of_forall fun b => ?_
      simp
    rcases eq_or_ne i i₀ with rfl | hne
    · have hdi : Disjoint L.image (P i).1.image :=
        hd'.mono_right ((hPim i).subset.trans inter_subset_left)
      refine ⟨L.union (P i).1 hdi, hres _ ?_ ?_, fun h => absurd rfl h, fun _ => ⟨hdi, rfl⟩⟩
      · rw [EmbeddedRibbonGraph.strandsAlong_id_graphUnion,
        EmbeddedRibbonGraph.strandsAlong_id_graphUnion,
          hPs, ← hLs _ hKr]
      · rw [EmbeddedRibbonGraph.couponsAlong_id_graphUnion,
        EmbeddedRibbonGraph.couponsAlong_id_graphUnion,
          hPc, hLc, empty_union, empty_union]
    · refine ⟨(P i).1, hres _ ?_ ?_, fun _ => rfl, fun h => absurd h hne⟩
      · rw [EmbeddedRibbonGraph.strandsAlong_id_graphUnion, hPs]
        have hempty : L.strandsAlong (collarModel 2) id (range (e i)) = ∅ :=
          eq_empty_of_forall_notMem fun q ⟨a, t, ht, ⟨b, hb'⟩, _⟩ => by
            obtain ⟨c, hc'⟩ := hKr (hLim.subset (.inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)))
            exact hne (hsame (hb'.trans hc'.symm))
        rw [hempty, empty_union]
      · rw [EmbeddedRibbonGraph.couponsAlong_id_graphUnion, hPc, hLc, empty_union]
  have : ∀ i, Nonempty (A i).carrier := fun i => (hA i).toNonempty
  -- the classes
  obtain ⟨-, -, -, -, -, -, -, hcls'⟩ := id hY'
  choose j' hj' hj'ω using hcls'
  have hloop : ∀ U i (a : C(Circle, ↥(GU U i).imageᶜ)) (b : C(Circle, ↥(Y' (σ i)).graph.imageᶜ)),
      (∀ w, e i (a w).1 ∈ O) → (∀ w, (b w).1 = g i (a w).1) →
      om U i (loopHomologyClass a) = (Y' (σ i)).omega (loopHomologyClass b) :=
    fun U i a b ha hab => by
    obtain ⟨-, -, -, -, -, -, -, hcls⟩ := id (hdec U)
    obtain ⟨j, hj, hjω⟩ := hcls i
    refine (hjω _).trans ((hJω U _).symm.trans (Eq.trans ?_ (hj'ω (σ i) _).symm))
    rw [singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass,
      singularHomologyMap_loopHomologyClass]
    refine congrArg (fun l => RelativeCohomologyOne.toHomologyHom C.omega (loopHomologyClass l))
      (ContinuousMap.ext fun w => Subtype.ext ?_)
    simp only [ContinuousMap.comp_apply, hJ, hj', hab]
    rw [hj, hgχ i _ (ha w)]
    simp
  -- off the component of the tube
  have hdiff : ∀ U i, i ≠ i₀ →
      (⟨A i, GU U i, hGUn U i, om U i⟩ : ColouredTriple r).IsDiffeomorphic (Y' (σ i)) :=
      fun U i hne => by
    obtain ⟨Q, hQ, hQP, -⟩ := hparts U i
    rw [hQP hne] at hQ
    obtain ⟨D, hD, hDo⟩ := hg i hne
    have hid := EmbeddedRibbonGraph.isCarriedBy_id_of_injOn isOpen_univ (hi i).injOn
      (fun a _ => hd i a) (subset_univ _) (subset_univ _) hQ (hHe i)
    have hcar : EmbeddedRibbonGraph.IsCarriedBy (g i) (GU U i) (Y' (σ i)).graph :=
      hid.trans_of_contMDiffOn (fun _ _ => mdifferentiableAt_id) (hV i) (hHV i)
        (fun a ha => (hgd i a ha).contMDiffAt.contMDiffWithinAt)
        (fun a ha => (bijective_differential (hgd i a (hHV i ha)) (by simp)).injective) (hHg i)
    let fc : C(↥(GU U i).imageᶜ, ↥(Y' (σ i)).graph.imageᶜ) := ⟨fun p => ⟨g i p.1, fun hp => by
        obtain ⟨q, hq, hqp⟩ := hcar.image_eq.symm.subset hp
        exact p.2 (hgi i (hoff hne q) (hoff hne p.1) hqp ▸ hq)⟩,
      ((hD ▸ D.continuous : Continuous (g i)).comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨-, -, -, -, -, -, -, hcls⟩ := id (hdec U)
    obtain ⟨j, hj, hjω⟩ := hcls i
    refine ⟨D, hDo, hD ▸ hcar, fc, fun p => congrFun hD.symm p.1, fun c => ?_⟩
    rw [hj'ω, hjω, ← hJω, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
    refine congrArg (fun l => RelativeCohomologyOne.toHomologyHom C.omega
      (singularHomologyMap 1 l c)) (ContinuousMap.ext fun p => Subtype.ext ?_)
    simp only [ContinuousMap.comp_apply, hJ, hj', hj]
    simp [fc, hgχ i _ (hoff hne p.1)]
  -- at the component of the tube
  have hK₀H : ∀ U V', V' = v U → EmbeddedRibbonGraph.IsCarriedBy id
      ((K₀.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        fun _ => V').1.union (H i₀) (hK₀G _)) (GU U i₀) := fun U V' hV' => by
    subst hV'
    obtain ⟨Q, hQ, -, hQK⟩ := hparts U i₀
    obtain ⟨hdi, rfl⟩ := hQK rfl
    exact EmbeddedRibbonGraph.isCarriedBy_id_of_injOn isOpen_univ (hi i₀).injOn
      (fun a _ => hd i₀ a) (subset_univ _) (subset_univ _)
      ((hKc _).union (hHe i₀) (hK₀G _) hdi) hQ
  have hcompY : ∀ U i, (⟨A i, GU U i, hGUn U i, om U i⟩ : ColouredTriple r).IsAdmissible :=
    fun U i => (hdec U).isAdmissible i
  have hmiss : ∀ U (a : C(Circle, ↥(GU U i₀).imageᶜ)) (w : Circle), e i₀ (a w).1 ∈ O := by
    intro U a w hm
    obtain ⟨c, hc⟩ := hm
    obtain ⟨Q, hQ, -, hQK⟩ := hparts U i₀
    obtain ⟨hdi, rfl⟩ := hQK rfl
    obtain ⟨q, hq, hqe⟩ := hQ.image_eq.symm.subset (show e i₀ (a w).1 ∈ _ by
      rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph]
      obtain ⟨⟨t, u⟩, htu⟩ := Link.surjective_tubeCover (c, (0 : ℂ))
      obtain rfl : u = 0 := congrArg Prod.snd htu
      refine .inl (FramedLink.mem_image.2 ⟨⟨0, by omega⟩, t, ?_⟩)
      rw [hKp, htu, heθ]
      exact hc)
    exact (a w).2 (hi i₀ hqe ▸ hq)
  have hzloop : ∀ b : C(Circle, ↥(Y' (σ i₀)).graph.imageᶜ),
      (∀ w : Circle, (b w).1 = g i₀ (θ₀ 0 (1, (w : ℂ)))) →
        (Y' (σ i₀)).omega (loopHomologyClass b) = z := fun b hb' => by
    rw [hj'ω, singularHomologyMap_loopHomologyClass]
    refine hz _ fun w => ?_
    rw [ContinuousMap.comp_apply, hj', hb']
    refine (hgχ i₀ _ ?_).trans (congrArg Ψ (heθ 0 _))
    rw [heθ]
    exact fun ⟨c, hc⟩ => Circle.coe_ne_zero w (congrArg Prod.snd (hθe.injective hc)).symm
  have hH0 : Disjoint (H i₀).image (range (θ₀ 0)) := disjoint_left.2 fun a ha ⟨p, hp⟩ => by
    refine disjoint_left.1 hG
      ((hPim i₀).subset ((hHe i₀).image_eq.subset (mem_image_of_mem _ ha))).1 ⟨p, ?_⟩
    rw [← heθ 0 p, hp]
  have := hA i₀
  obtain ⟨F, T, eT, x, y, hF, hT, hblock, hvals, hx, hy, hxy⟩ :=
    ColouredTriple.exists_values_of_surgeryTrade hreading hread hr hglue (G := H i₀)
      ((hHn i₀).trans (Y' (σ i₀)).isClosed) hH0
      hK₀n hK₀b' hΩ (GU := fun U => GU U i₀) (fun U => hGUn U i₀) (fun U => om U i₀)
      (fun U hU => ⟨hK₀G _, hK₀H U U (hvU U hU).symm⟩) (fun U _ => (hcompY U i₀).1)
      (G' := (Y' (σ i₀)).graph) (Y' (σ i₀)).isClosed (Y' (σ i₀)).omega (hHg i₀)
      (hadm' (σ i₀)).1 (fun U _ a b hab => hloop U i₀ a b (hmiss U a) hab) hzloop
  -- the values
  let M : Matrix (Fin F.numComponents ⊕ Fin 1) (Fin F.numComponents ⊕ Fin 1) ℤ :=
    T.linkingMatrix.submatrix eT eT
  refine ⟨A i₀, e i₀, θ₀, hglue.link.isEmbeddedTubeFamily, F.numComponents, M,
    (hd i₀).contMDiff.continuous, hi i₀, heθ, T.isSymm_linkingMatrix.submatrix eT, hvals,
    fun zC zU hzC hzU => ?_⟩
  have hM₁ : IntegralForm.signature M.toBlocks₁₁ = (F.sigmaPos : ℤ) - F.sigmaNeg := by
    rw [show M.toBlocks₁₁ = F.linkingMatrix from Matrix.ext fun a b => hblock a b]
    rfl
  have hM : IntegralForm.signature M = (T.sigmaPos : ℤ) - T.sigmaNeg :=
    (IntegralForm.signature_submatrix_equiv eT _).trans rfl
  have hbC := SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma
    (L := T) ⟨T, SpatialFramedLink.isIsotopicUnoriented_refl T, hT⟩
  have hbB := SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma
    (L := F) ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, hF⟩
  have hTn : T.numComponents = F.numComponents + 1 := by
    simpa using (Fintype.card_congr eT).symm
  rw [hTn] at hbC
  choose xC hxC using fun k => (hE (Y' k) (hY'.connectedSpace k) (hadm' k)).exists
  let X : UnrolledWeightModule r → Fin n → ColouredTriple r := fun U i =>
    ⟨A i, GU U i, hGUn U i, om U i⟩
  choose xU hxU using fun U i => (hE (X U i) (hA i) (hcompY U i)).exists
  have hCy : xC (σ i₀) = y := (hE _ (hY'.connectedSpace _) (hadm' _)).unique (hxC _)
    ⟨hY'.connectedSpace _, hadm' _, .inl hy⟩
  have hUx : ∀ U ∈ Ω.support, xU U i₀ = x U := fun U hU =>
    (hE (X U i₀) (hA i₀) (hcompY U i₀)).unique (hxU U i₀) ⟨hA i₀, hcompY U i₀, .inl (hx U hU)⟩
  have hCU' : ∀ U i, i ≠ i₀ → xC (σ i) = xU U i := fun U i hne =>
    (hE _ (hY'.connectedSpace _) (hadm' _)).unique (hxC _)
      (hI (X U i) _ _ (hdiff U i hne) (hxU U i))
  let bC : Fin n' → ℕ := fun k => (bettiNumber ℚ 1 (Y' k).manifold.carrier).toNat
  let bB : Fin n → ℕ := fun i => (bettiNumber ℚ 1 (A i).carrier).toNat
  have hbet : ∀ i ∈ Finset.univ.erase i₀, bC (σ i) = bB i := fun i hie =>
    congrArg ENat.toNat ((hdiff U₀ i (Finset.ne_of_mem_erase hie)).bettiNumber_eq 1).symm
  have hzC' := (C.existsUnique_isZValue hE hI).unique hzC ⟨n', Y', χ, xC, hY', hxC, rfl⟩
  have hzU' : ∀ U ∈ Ω.support, zU U = cgpDelta r ^ w * cgpEta r ^ n *
      cgpLambda r ^ (∑ i, bB i) * ∏ i, xU U i := fun U hU => by
    rw [← (hCU U hU).1]
    refine ((CU U).existsUnique_isZValue hE hI).unique (hzU U hU) ?_
    have := (⟨n, _, _, xU U, hdec U, hxU U, rfl⟩ : (CU (v U)).IsZValue _)
    rwa [hvU U hU] at this
  have key := lambda_pow_mul_eq hr hbC hbB hxy
  have hn' : n' = n := by simpa using (Fintype.card_congr σ).symm
  rw [hzC', congrArg (cgpEta r ^ ·) hn', ← σ.prod_comp xC,
    show (∑ k, (bettiNumber ℚ 1 (Y' k).manifold.carrier).toNat) = ∑ i, bC (σ i) from
      (σ.sum_comp bC).symm,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_congr rfl hbet,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hCy, pow_add, hM, hM₁, Finset.mul_sum]
  have hsplit : ∀ U ∈ Ω.support, Ω U * zU U = (cgpDelta r ^ w * cgpEta r ^ n *
      cgpLambda r ^ (∑ i ∈ Finset.univ.erase i₀, bB i) *
        ∏ i ∈ Finset.univ.erase i₀, xC (σ i)) * (cgpLambda r ^ bB i₀ * (Ω U * x U)) :=
    fun U hU => by
    rw [hzU' U hU, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hUx U hU,
      Finset.prod_congr rfl fun i hie => hCU' U i (Finset.ne_of_mem_erase hie), pow_add]
    ring
  rw [Finset.sum_congr rfl fun U hU => congrArg (_ * ·) (hsplit U hU)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hd0 : cgpDelta r ≠ 0 := fun h0 => by
    simpa [h0] using cgpDelta_mul_cgpLambda_mul_deltaMinus (r := r) hr
  rw [show C.weight - w - (((T.sigmaPos : ℤ) - T.sigmaNeg) - ((F.sigmaPos : ℤ) - F.sigmaNeg)) =
    (C.weight - w) + (((F.sigmaPos : ℤ) - F.sigmaNeg) - ((T.sigmaPos : ℤ) - T.sigmaNeg)) by ring,
    zpow_add₀ hd0, zpow_sub₀ hd0 C.weight w]
  field_simp
  linear_combination (cgpEta r ^ n * cgpLambda r ^ (∑ i ∈ Finset.univ.erase i₀, bB i) *
    ∏ i ∈ Finset.univ.erase i₀, xC (σ i)) * key

end DecoratedCobordism

end Canon

end
