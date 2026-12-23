import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Reframe
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Transfer
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DoubleModification
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationPush
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Unique

/-!
# Modifications of a reframed triple

Let the framings of a triple be deformed, resting near the box of a modification, and the coupons
be given other parameters. The same deformation of the modification ends in a modification of the
new triple, diffeomorphic to the given one.

## Main results

* `Canon.ColouredTriple.IsModificationWith.exists_reframed`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- The parameters of the coupons of a triple, on the coupons of a modification. -/
private lemma exists_couponParameters
    {R : Fin X.graph.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (X.graph.label c).portPoint) (R c))
    (c : Fin G.numCoupons) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, IsSquareDiffeo (range (G.label c).portPoint) ρ ∧
      (∀ c', (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (G.coupon c p)) =
          (X.graph.label c', fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (X.graph.coupon c' p)) →
        (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ G.coupon c (ρ p)) =
          (X.graph.label c', fun p : Icc (0 : ℝ × ℝ) 1 ↦ X.graph.coupon c' (R c' p))) ∧
      ((¬∃ c', (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (G.coupon c p)) =
          (X.graph.label c', fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (X.graph.coupon c' p))) →
        ρ = id) := by
  by_cases hex : ∃ c', (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (G.coupon c p)) =
      (X.graph.label c', fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (X.graph.coupon c' p))
  · obtain ⟨c₀, h₀⟩ := hex
    obtain ⟨hl, hp⟩ := Prod.mk.injEq .. ▸ h₀
    refine ⟨R c₀, hl ▸ hR c₀, fun c' hc' => ?_, fun h => absurd ⟨c₀, h₀⟩ h⟩
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain rfl : c₀ = c' := congrArg Prod.fst (X.graph.injOn_coupon
      (x₁ := (c₀, (0 : ℝ × ℝ))) (x₂ := (c', (0 : ℝ × ℝ))) h0 h0
      ((congrFun hp ⟨0, h0⟩).symm.trans (congrFun (congrArg Prod.snd hc') ⟨0, h0⟩)))
    exact Prod.ext hl (funext fun p => congrFun hp ⟨_, (hR c₀).bijOn.mapsTo p.2⟩)
  · refine ⟨id, ?_, fun c' hc' => absurd ⟨c', hc'⟩ hex, fun _ => rfl⟩
    exact
      { smooth := contDiff_id
        bijOn := bijOn_id _
        injective_fderiv := fun p _ => by rw [fderiv_id]; exact fun v w e => e
        fixed := fun _ _ => rfl
        mem_side := (G.label c).mem_side_portPoint
        axis := fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩ }

/-- A deformation of the framings of a triple that rests near the box of a modification, with new
parameters on the coupons, takes the modification to one of the new triple. -/
theorem IsModificationWith.exists_reframed (m : X.IsModificationWith φ f g G ω')
    (hG : G.numEnds = 0) (Ψ : X.graph.Strand → ℝ × ℝ → TangentBundle (𝓡 3) X.manifold.carrier)
    (hs : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Ψ e) (Icc 0 1 ×ˢ X.graph.domain e))
    (hi : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ X.graph.domain e,
      (Ψ e (u, t)).proj = X.graph.curve e t ∧
        LinearIndependent ℝ ![(X.graph.velocity e t : E3), ((Ψ e (u, t)).2 : E3)])
    (h0 : ∀ e, ∀ t ∈ X.graph.domain e, Ψ e (0, t) = X.graph.band e t)
    (hper : ∀ i u t, Ψ (Sum.inl i) (u, t + 1) = Ψ (Sum.inl i) (u, t))
    (hend : ∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      ((Ψ (Sum.inr i) (u, ((b : ℕ) : ℝ))).2 : E3) =
        a • ((X.graph.edge i ((b : ℕ) : ℝ)).2 : E3))
    {V : Set X.manifold.carrier} (hV : IsOpen V) (hBV : φ '' modificationBox ⊆ V)
    (hrest : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ X.graph.domain e, X.graph.curve e t ∈ V →
      Ψ e (u, t) = X.graph.band e t)
    {R : Fin X.graph.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (X.graph.label c).portPoint) (R c))
    {S : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) X.manifold.carrier} (hS : S.numEnds = 0)
    {ωS : singularHomology 1 ↥S.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hstr : ∀ U, S.strandsAlong (𝓡 3) id U = {q | ∃ e, ∃ t ∈ X.graph.domain e,
      X.graph.curve e t ∈ U ∧ q = (X.graph.strandColour e, Ψ e (1, t),
        (fun a : ℝ ↦ a • (X.graph.velocity e t : E3)) '' Ioi 0)})
    (hcp : S.couponsAlong id = range fun c ↦
      (X.graph.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ X.graph.coupon c (R c p)))
    (himage : S.image = X.graph.image)
    (hω : ∀ k : C(↥S.imageᶜ, ↥X.graph.imageᶜ), (∀ p, (k p : X.manifold.carrier) = p) →
      ∀ z, ωS z = X.omega (singularHomologyMap 1 k z)) :
    ∃ G' hG' ω'', IsModificationWith ⟨X.manifold, S, hS, ωS⟩ φ f g G' ω'' ∧
      IsDiffeomorphic ⟨X.manifold, G, hG, ω'⟩ ⟨X.manifold, G', hG', ω''⟩ := by
  set B := φ '' modificationBox
  have hB : IsClosed B := m.isModificationBox.isClosed_image
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcpG : ∀ c, G.coupon c '' Icc 0 1 ⊆ B ∨
      ∃ c', ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = X.graph.coupon c' p := fun c => by
    rcases m.couponsAlong_eq.subset ⟨c, rfl⟩ with ⟨c', hc'⟩ | ⟨q, hq, hc'⟩
    · exact .inr ⟨c', fun p hp => (congrFun (congrArg Prod.snd hc') ⟨p, hp⟩).symm⟩
    · exact .inl (image_subset_iff.2 fun p hp => ⟨_,
        drawnCoupons_mem_modificationBox f g hq ⟨p, hp⟩, congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩)
  obtain ⟨Φ, hΦs, hΦi, hΦ0, hΦp, hΦe, hΦin, hΦout⟩ :=
    exists_deformation_of_strandsAlong_eq (X := X.graph) hG hB hV hBV m.strandsAlong_compl hcpG
      Ψ hs hi h0 hper hend hrest
  choose ρ hρ hold hnew using exists_couponParameters (G := G) hR
  obtain ⟨G', hG', hcar, hstr', hcp'⟩ :=
    G.exists_reframe hG Φ hΦs hΦi hΦ0 hΦp hΦe hρ
  obtain ⟨ω'', hd, hω''⟩ := exists_isDiffeomorphic_of_isCarriedBy (X := ⟨X.manifold, G, hG, ω'⟩)
    (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) (isOrientationPreserving_id _) (S := G') hG'
    (IsCarriedBy.symm (φ := Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) hcar)
  have hcurve : ∀ {T T' : EmbeddedRibbonGraph (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) (𝓡 3) X.manifold.carrier} {e : T.Strand} {t : ℝ}
      {e' : T'.Strand} {t' : ℝ}, T'.band e' t' = T.band e t → T'.curve e' t' = T.curve e t :=
    fun h => congrArg (fun q => q.proj) h
  obtain ⟨j, j', hj, hj', hag⟩ := m.agreesOutside
  obtain ⟨_, hcomp⟩ := id m.isCompatible
  refine ⟨G', hG', ω'', ⟨⟨m.isModificationBox.projective,
    m.isModificationBox.isLocalDiffeomorphAt, m.isModificationBox.injective,
    m.isModificationBox.isOrientationPreserving, fun c => ?_, ?_⟩, m.ne_int, m.comp_eq_id,
    ?_, ?_, ?_, ⟨hG', hcomp.of_isDiffeomorphic hd⟩, ?_⟩, hd⟩
  · obtain ⟨c', hc'⟩ := hcp.subset ⟨c, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← show X.graph.coupon c' (R c' p) = S.coupon c p from
      congrFun (congrArg Prod.snd hc') ⟨p, hp⟩]
    exact disjoint_left.1 (m.isModificationBox.disjoint_coupon c')
      ⟨_, (hR c').bijOn.mapsTo hp, rfl⟩
  · show S.strandsAlong (𝓡 3) id B = _
    rw [hstr, ← m.isModificationBox.strandsAlong_eq]
    ext q
    rw [mem_strandsAlong_id, mem_ofPred_eq]
    refine exists_congr fun e => exists_congr fun t => and_congr_right fun ht =>
      and_congr_right fun hU => ?_
    rw [hrest e 1 h1 t ht (hBV hU)]
  · rw [hstr', ← m.strandsAlong_box]
    ext q
    rw [mem_strandsAlong_id, mem_ofPred_eq]
    refine exists_congr fun e => exists_congr fun t => and_congr_right fun ht =>
      and_congr_right fun hU => ?_
    rw [hΦin e 1 h1 t ht hU]
  · show _ = S.strandsAlong (𝓡 3) id Bᶜ
    rw [hstr', hstr]
    ext q
    constructor
    · rintro ⟨e, t, ht, hU, rfl⟩
      obtain ⟨e', t', ht', hU', hq⟩ := (mem_strandsAlong_id _).1 (m.strandsAlong_compl.subset
        ((mem_strandsAlong_id _).2 ⟨e, t, ht, hU, rfl⟩))
      obtain ⟨hcol, hq⟩ := Prod.mk.injEq .. ▸ hq
      obtain ⟨hband, hray⟩ := Prod.mk.injEq .. ▸ hq
      exact ⟨e', t', ht', hU', Prod.ext hcol (Prod.ext
        (hΦout e 1 h1 t ht hU e' t' ht' (hcurve hband.symm)) hray)⟩
    · rintro ⟨e', t', ht', hU', rfl⟩
      obtain ⟨e, t, ht, hU, hq⟩ := (mem_strandsAlong_id _).1 (m.strandsAlong_compl.superset
        ((mem_strandsAlong_id _).2 ⟨e', t', ht', hU', rfl⟩))
      obtain ⟨hcol, hq⟩ := Prod.mk.injEq .. ▸ hq
      obtain ⟨hband, hray⟩ := Prod.mk.injEq .. ▸ hq
      exact ⟨e, t, ht, hU, Prod.ext hcol (Prod.ext
        (hΦout e 1 h1 t ht hU e' t' ht' (hcurve hband)).symm hray)⟩
  · show G'.couponsAlong id = S.couponsAlong id ∪ _
    have hid : ∀ c, ∀ d ∈ (modificationDiagram f g).drawnCoupons,
        (G.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ id (G.coupon c p)) = (d.1, φ ∘ d.2) →
          ρ c = id := fun c d hd' hc => hnew c (by
      rintro ⟨c', hc'⟩
      have h00 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
      exact disjoint_left.1 (m.isModificationBox.disjoint_coupon c') ⟨0, h00, rfl⟩
        ⟨_, drawnCoupons_mem_modificationBox f g hd' ⟨0, h00⟩,
          congrFun (congrArg Prod.snd (hc.symm.trans hc')) ⟨0, h00⟩⟩)
    rw [hcp', hcp]
    ext q
    constructor
    · rintro ⟨c, rfl⟩
      rcases m.couponsAlong_eq.subset ⟨c, rfl⟩ with ⟨c', hc'⟩ | ⟨d, hd', hc'⟩
      · exact .inl ⟨c', (hold c c' hc'.symm).symm⟩
      · refine .inr ⟨d, hd', hc'.trans ?_⟩
        simp only [hid c d hd' hc'.symm, id_eq]
    · rintro (⟨c', rfl⟩ | ⟨d, hd', rfl⟩)
      · obtain ⟨c, hc⟩ := m.couponsAlong_eq.superset (.inl ⟨c', rfl⟩)
        exact ⟨c, hold c c' hc⟩
      · obtain ⟨c, hc⟩ := m.couponsAlong_eq.superset (.inr ⟨d, hd', rfl⟩)
        refine ⟨c, Eq.trans ?_ hc⟩
        simp only [hid c d hd' hc, id_eq]
  · let k : C(↥(S.image ∪ B)ᶜ, ↥(X.graph.image ∪ B)ᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (hp.imp_left fun h => himage.symm.subset h)⟩,
        continuous_subtype_val.subtype_mk _⟩
    let iS : C(↥S.imageᶜ, ↥X.graph.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (himage.symm.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
    let j₁ : C(↥(S.image ∪ B)ᶜ, ↥S.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
    have himgG : G'.image = G.image := (image_id _).symm.trans hcar.image_eq
    let fG : C(↥G.imageᶜ, ↥G'.imageᶜ) :=
      ⟨fun p => ⟨p, fun hp => p.2 (himgG.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨j₁, fG.comp (j'.comp k), fun _ => rfl, fun p => hj' (k p), fun z => ?_⟩
    show ω'' (singularHomologyMap 1 (fG.comp (j'.comp k)) z) = ωS (singularHomologyMap 1 j₁ z)
    rw [hω iS fun _ => rfl, ← singularHomologyMap_comp,
      show iS.comp j₁ = j.comp k from ContinuousMap.ext fun p => Subtype.ext (hj (k p)).symm,
      singularHomologyMap_comp fG]
    refine (hω'' fG (fun _ => rfl) _).trans ?_
    rw [singularHomologyMap_comp, singularHomologyMap_comp]
    exact hag _

end Canon.ColouredTriple

end
