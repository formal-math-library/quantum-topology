import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CoreFilling
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CutCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Split
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereCircle

/-!
# One step of compression spans

Under the surgery trade, beside every surface a state is a combination of its composites with the
surgered cylinders of a band, the core having the colours of a Kirby colour. These cylinders
factor through the surface cut along the band, so the upper halves span.

The surgery trade, existence and associativity of composites and existence and uniqueness of the
values are hypotheses here.

## Main results

* `Canon.DecoratedSurface.BandSurgery.exists_isSpanningFamily`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hT : ∀ {T : DecoratedSurface r} (W : DecoratedCobordism (DecoratedSurface.empty r) T)
    (x : Bordism (DecoratedSurface.empty r).surface T.surface)
    (σ : Fin 1 → Circle × ℂ → x.carrier) (τ : Fin 1 → Circle × ℂ → W.Carrier)
    (ψ : x.carrier → W.Carrier)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) x.carrier)
    (K : FramedLink (collarModel 2) x.carrier) (δ : C(Circle, W.Complement)) (α : ℂ) (n : ℤ)
    (V : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) T),
    x.IsSurgeryAlong W.bordism σ τ ψ → Disjoint (range (σ 0)) G.image →
    EmbeddedRibbonGraph.IsCarriedBy ψ G W.graph →
    K.numComponents = 1 → (∀ i, K.band i = x.straightCore (σ 0)) →
    (∀ w : Circle, (δ w : W.Carrier) = ψ (σ 0 (1, (w : ℂ)))) → (∀ m : ℤ, α ≠ m) →
    RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass δ) = QuotientAddGroup.mk α →
    (∀ U ∈ (UnrolledWeightModule.kirbyColour r α).support, (V U).weight = n ∧
      ∃ φ, IsCoreFilling W ψ G K (fun _ => U) (V U) φ) →
    ∃ a : ℂ, a ≠ 0 ∧ universalSpace.vector (P T) W =
      a • (UnrolledWeightModule.kirbyColour r α).sum fun U c =>
        c • universalSpace.vector (P T) (V U))

include hP hZ hT in
/-- A state is a combination of its composites with the surgered cylinders of a band, the new
core in the colours of a Kirby colour. -/
theorem vector_mem_span_isComposite_cylinder {T : DecoratedSurface r} (B : T.BandSurgery) {α : ℂ}
    (hα : ∀ m : ℤ, α ≠ m)
    (hdeg : (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      -RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass B.coreLoop))
    (hcol : ∀ U ∈ (UnrolledWeightModule.kirbyColour r α).support,
      UnrolledWeightModule.weightDegree
        (-RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass B.coreLoop)) U)
    (W : DecoratedCobordism (DecoratedSurface.empty r) T) :
    universalSpace.vector (P T) W ∈ Submodule.span ℂ (universalSpace.vector (P T) ''
      {V | ∃ U, ∃ hU : U ∈ (UnrolledWeightModule.kirbyColour r α).support,
        IsComposite W (B.cylinder U (hcol U hU)) V}) := by
  classical
  obtain ⟨W₀, x, σ, σ', ψ, G, K, n, hW, hsur, hG, hdisj, hK, hband, homega, hV⟩ :=
    B.exists_coreFillings W
  choose V hVc hVn φ hVφ using fun U : {U // U ∈ (UnrolledWeightModule.kirbyColour r α).support} =>
    hV U.1 (hcol U.1 U.2)
  let V' : UnrolledWeightModule r → DecoratedCobordism (DecoratedSurface.empty r) T := fun U =>
    if hU : U ∈ (UnrolledWeightModule.kirbyColour r α).support then V ⟨U, hU⟩ else W₀
  -- the circle round the new core, off the graph
  have hσ : ∀ w : Circle, σ 0 (1, (w : ℂ)) ∈ (⋃ i, coreCircle (σ i))ᶜ := fun w hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hsur.gluing.link.tube 0).notMem (Circle.coe_ne_zero w) hi
  have hoff : ∀ w : Circle, ψ (σ 0 (1, (w : ℂ))) ∈ W₀.graph.imageᶜ := fun w hm => by
    obtain ⟨q, hq, hqe⟩ := hG.image_eq.ge hm
    have hq' : q ∈ (⋃ i, coreCircle (σ i))ᶜ := fun h => by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact disjoint_left.1 hdisj hq ⟨(z, 0), hz⟩
    exact disjoint_left.1 hdisj hq ⟨(1, (w : ℂ)), (hsur.gluing.injOn hq' (hσ w) hqe).symm⟩
  let δ : C(Circle, W₀.Complement) := ⟨fun w => ⟨ψ (σ 0 (1, (w : ℂ))), hoff w⟩,
    (continuous_iff_continuousAt.2 fun w => ContinuousAt.comp (g := ψ)
      (f := fun w : Circle => σ 0 (1, (w : ℂ)))
      (hsur.isLocalDiffeomorphAt (hσ w)).contMDiffAt.continuousAt
      ((hsur.gluing.link.tube 0).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).continuousAt).subtype_mk _⟩
  obtain ⟨a, -, hvec⟩ := hT W₀ x σ (fun i => σ' i) ψ G K δ α n V' hsur hdisj.symm hG hK hband
    (fun _ => rfl) hα ((homega δ fun _ => rfl).trans hdeg.symm) fun U hU => by
      rw [show V' U = V ⟨U, hU⟩ from dif_pos hU]
      exact ⟨hVn ⟨U, hU⟩, φ ⟨U, hU⟩, hVφ ⟨U, hU⟩⟩
  rw [hP.vector_eq_of_isDiffeomorphic hZ hW, hvec]
  refine Submodule.smul_mem _ a (Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨V' U, ⟨U, hU, ?_⟩, rfl⟩))
  rw [show V' U = V ⟨U, hU⟩ from dif_pos hU]
  exact hVc ⟨U, hU⟩

variable {S : DecoratedSurface r} (B : S.BandSurgery)
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier} {c : γ.CutAndCap}

include hP hZ hC hA hT in
/-- Cutting along a band spans: finitely many cobordisms out of cut surfaces, over the colours of
a Kirby colour, span the states beside every surface. -/
theorem exists_isSpanningFamily (hc : c.band = B.band)
    (hn : ∀ n : ℤ, RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop) ≠
      QuotientAddGroup.mk (n : ℂ))
    (hcut : ∀ U, UnrolledWeightModule.weightDegree
        (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U →
          S.IsBandCut c U)
    (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
    (hL : IsLagrangian c.surface.cupForm L) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → UnrolledWeightModule r)
      (hU : ∀ j, UnrolledWeightModule.weightDegree
        (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) (U j))
      (G : ∀ j, DecoratedCobordism ((hcut (U j) (hU j)).cutSurface L hL) S),
      IsSpanningStateFamily P G := by
  classical
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective
    (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop))
  have hne : ∀ m : ℤ, α ≠ m := fun m e => hn (-m) (by
    rw [← neg_neg (RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)),
      ← hα, e, Int.cast_neg, QuotientAddGroup.mk_neg])
  have hcol : ∀ U ∈ (UnrolledWeightModule.kirbyColour r α).support,
      UnrolledWeightModule.weightDegree
        (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U :=
    fun U hU => hα ▸ UnrolledWeightModule.weightDegree_of_mem_support_kirbyColour hU
  set s := (UnrolledWeightModule.kirbyColour r α).support
  have hsplit : ∀ j : Fin s.card, ∃ (N : DecoratedCobordism S
      ((hcut _ (hcol _ (s.equivFin.symm j).2)).cutSurface L hL))
      (D : DecoratedCobordism ((hcut _ (hcol _ (s.equivFin.symm j).2)).cutSurface L hL) S),
      IsComposite N D (B.cylinder _ (hcol _ (s.equivFin.symm j).2)) := fun j => by
    obtain ⟨N, D, -, hg⟩ :=
      (B.isSplit_cylinder hc (hcut _ (hcol _ (s.equivFin.symm j).2)) L hL _).exists_isGluing
    exact ⟨N, D, _, _, _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
      hg⟩
  choose N D hND using hsplit
  refine ⟨Fin s.card, inferInstance, fun j => (s.equivFin.symm j).1,
    fun j => hcol _ (s.equivFin.symm j).2, D, fun S' => ?_⟩
  rw [eq_top_iff, ← universalSpace.span_vector, Submodule.span_le]
  rintro _ ⟨W, rfl⟩
  refine Submodule.span_mono ?_ (vector_mem_span_isComposite_cylinder hP hZ hT (B.sum S') hne
    (hα.trans (congrArg Neg.neg (B.toHomologyHom_coreLoop_sum S').symm))
    (fun U hU => B.weightDegree_sum S' U (hcol U hU)) W)
  rintro _ ⟨V, ⟨U, hU, hV⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, s.equivFin.symm j = ⟨U, hU⟩ := ⟨_, s.equivFin.symm_apply_apply _⟩
  obtain rfl : (s.equivFin.symm j).1 = U := congrArg Subtype.val hj
  have hsum : IsComposite W ((B.cylinder _ (hcol _ hU)).disjointSum S'.identityCylinder) V :=
    hV.of_isDiffeomorphic (isDiffeomorphic_refl _)
      (B.isDisjointUnion_cylinder_sum S' _ _).isDiffeomorphic_disjointSum (isDiffeomorphic_refl _)
  have hfac : IsComposite ((N j).disjointSum S'.identityCylinder)
      ((D j).disjointSum S'.identityCylinder)
      ((B.cylinder _ (hcol _ hU)).disjointSum S'.identityCylinder) :=
    (hND j).disjointUnion (isComposite_identityCylinder S'.identityCylinder)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)
  obtain ⟨Y, hY⟩ := hC W ((N j).disjointSum S'.identityCylinder)
  obtain ⟨Z, hYZ⟩ := hC Y ((D j).disjointSum S'.identityCylinder)
  exact ⟨j, Y, Z, hYZ,
    hP.vector_eq_of_isDiffeomorphic hZ (hA _ _ _ _ _ _ _ hY hYZ hfac hsum)⟩

end Canon.DecoratedSurface.BandSurgery

end
