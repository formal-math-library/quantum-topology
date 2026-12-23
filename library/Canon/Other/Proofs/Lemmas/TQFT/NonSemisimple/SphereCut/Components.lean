import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Diffeomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ExteriorMapDiffeomorphic
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ComponentsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CollarPicture
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The components of a sphere cut

A closed decorated manifold cut along a sphere has the components of the cut one, except that the
components of the two capped balls are replaced by their sum along the sphere, or by a self-sum
when both balls lie in one component.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.exists_components`
* `Canon.DecoratedCobordism.IsSphereCut.exists_componentSums`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture IsPositiveEmbedding)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

universe u v

private lemma restrict_restrict_of_subset {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (P : RibbonPicture κ Coupon I X) {U V : Set X} (h : U ⊆ V) :
    (P.restrict V).restrict U = P.restrict U :=
  Prod.ext (Set.ext fun _ => ⟨fun hd => ⟨hd.1.1, hd.2⟩, fun hd => ⟨⟨hd.1, h hd.2⟩, hd.2⟩⟩)
    (Set.ext fun _ => ⟨fun hc => ⟨hc.1.1, hc.2⟩,
      fun hc => ⟨⟨hc.1, hc.2.imp fun _ hp => h hp⟩, hc.2⟩⟩)

private lemma isPreconnected_collarShell : IsPreconnected collarShell := by
  have hsphere : IsPreconnected (sphere (0 : E3) 1) := isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _
  have h : collarShell = (fun p : ℝ × E3 => p.1 • p.2) '' (Ioo 1 4 ×ˢ sphere (0 : E3) 1) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have hx : ‖x‖ ≠ 0 := (zero_lt_one.trans h1).ne'
      exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, mem_sphere_zero_iff_norm.2
        (norm_smul_inv_norm (norm_ne_zero_iff.1 hx))⟩, by simp [smul_smul, hx]⟩
    · rintro ⟨⟨s, u⟩, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
      have : ‖s • u‖ = s := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans h1)]
      show 1 < ‖s • u‖ ∧ ‖s • u‖ < 4
      exact this.symm ▸ ⟨h1, h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod hsphere).image _ (by fun_prop)

/-- A closed piece in an open part does not separate a connected open set when the part without the
piece is connected. -/
private lemma isPreconnected_diff {X : Type*} [TopologicalSpace X] {U V B : Set X}
    (hU : IsPreconnected U) (hUo : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (hB : IsClosed B)
    (hBV : B ⊆ V) (hVB : IsPreconnected (V \ B)) : IsPreconnected (U \ B) := by
  rintro u v hu hv hcov ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hne
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → (∀ x ∈ U \ B, x ∈ u ∨ x ∈ v) →
      (∀ x ∈ U \ B, x ∈ u → x ∉ v) → V \ B ⊆ u →
        ∀ a ∈ U \ B, a ∈ u → ∀ b ∈ U \ B, b ∉ v := by
    intro u v hu hv hcov hdisj hVu a ha hau b hb hbv
    obtain ⟨z, hzU, hz, hz'⟩ := hU (V ∪ u ∩ (U \ B)) (v ∩ (U \ B))
      (hV.union (hu.inter (hUo.sdiff hB))) (hv.inter (hUo.sdiff hB))
      (fun z hz => by
        by_cases hzB : z ∈ B
        · exact .inl (.inl (hBV hzB))
        · exact (hcov z ⟨hz, hzB⟩).imp (fun h => .inr ⟨h, hz, hzB⟩) fun h => ⟨h, hz, hzB⟩)
      ⟨a, ha.1, .inr ⟨hau, ha⟩⟩ ⟨b, hb.1, hbv, hb⟩
    exact hdisj z hz'.2 (hz.elim (fun hzV => hVu ⟨hzV, hz'.2.2⟩) And.left) hz'.1
  have hmem : V \ B ⊆ u ∨ V \ B ⊆ v := by
    by_contra hc
    obtain ⟨⟨p, hp, hpu⟩, q, hq, hqv⟩ := (not_or.1 hc).imp not_subset.1 not_subset.1
    obtain ⟨z, hz, hzuv⟩ := hVB u v hu hv (fun z hz => hcov ⟨hVU hz.1, hz.2⟩)
      ⟨q, hq, (hcov ⟨hVU hq.1, hq.2⟩).resolve_right hqv⟩
      ⟨p, hp, (hcov ⟨hVU hp.1, hp.2⟩).resolve_left hpu⟩
    exact hne z ⟨⟨hVU hz.1, hz.2⟩, hzuv⟩
  rcases hmem with h | h
  · exact key u v hu hv (fun x hx => hcov hx) (fun x hx hxu hxv => hne x ⟨hx, hxu, hxv⟩) h
      a ha hau b hb hbv
  · exact key v u hv hu (fun x hx => (hcov hx).symm) (fun x hx hxv hxu => hne x ⟨hx, hxu, hxv⟩) h
      b hb hbv a ha hau

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]
  {M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
  {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {n n' : ℕ} {Z : Fin n → ColouredTriple r} {κ : ∀ i, (Z i).manifold.carrier → M.Carrier}
  {Y : Fin n' → ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → M'.Carrier}

/-- A positive chart lifts to a positive chart of the piece of its component. -/
private theorem exists_lift (D' : M'.IsComponentDecomposition Y ι) {φ : E3 → M'.Carrier}
    (hφ : IsPositiveEmbedding M'.bordism.orientation φ) :
    ∃ (l : Fin n') (ψ : E3 → (Y l).manifold.carrier), (∀ v, ι l (ψ v) = φ v) ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧
      IsOrientationPreserving (standardOrientation 3) (Y l).manifold.orientation ψ := by
  obtain ⟨l, y, hy⟩ := D'.exists_apply_eq (φ 0)
  have hsub : range φ ⊆ range (ι l) := (isPreconnected_range hφ.1.continuous).subset_isClopen
    (D'.isClopen_range l) ⟨φ 0, mem_range_self 0, y, hy⟩
  choose ψ hψ using fun v => hsub (mem_range_self v)
  have hcont : Continuous ψ := (D'.isOpenEmbedding l).isEmbedding.continuous_iff.2
    (hφ.1.continuous.congr fun v => (hψ v).symm)
  have hφl : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ φ v := fun v => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint ?_ Filter.univ_mem hφ.2.1.contMDiffOn
      (hφ.bijective_mfderiv v)
    by_contra hb
    rw [← hψ v, ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ← (D'.isLocalDiffeomorph l (ψ v)).isBoundaryPoint_iff (by simp),
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hb
    exact hb BoundarylessManifold.isInteriorPoint
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun v => by
    refine (D'.isLocalDiffeomorph l (ψ v)).of_comp hcont.continuousAt ?_
    rw [show ι l ∘ ψ = φ from funext hψ]
    exact hφl v
  refine ⟨l, ψ, hψ, hl, fun a b hab => hφ.1.injective ((hψ a).symm.trans
    ((congrArg (ι l) hab).trans (hψ b))), fun v => ?_⟩
  refine PreservesOrientationAt.of_comp_left (g := ι l) (D'.isOrientationPreserving l (ψ v)) ?_
    ((D'.isLocalDiffeomorph l).mdifferentiable (by simp) _) (hl.mdifferentiable (by simp) v)
  rw [show ι l ∘ ψ = φ from funext hψ]
  exact hφ.isOrientationPreserving v

/-- What a chart shows in a set is what its lift shows in the piece. -/
private theorem picture_lift (D' : M'.IsComponentDecomposition Y ι) {φ : E3 → M'.Carrier}
    {l : Fin n'} {ψ : E3 → (Y l).manifold.carrier} (hψ : ∀ v, ι l (ψ v) = φ v)
    (hψl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hφi : Injective φ) {s : Set E3}
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph M'.graph).restrict (φ '' s) =
      (P.map φ : RibbonPicture _ _ (collarModel 2) M'.Carrier)) :
    (RibbonPicture.ofGraph (Y l).graph).restrict (ψ '' s) = P.map ψ := by
  have hPv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj := fun d hd => hφi
    (RibbonPicture.proj_direction_ofGraph M'.graph _
      ((congrArg RibbonPicture.ribbons hP).symm.subset ⟨d, hd, rfl⟩).1)
  refine RibbonPicture.eq_of_map_eq (f := ι l) (I := 𝓡 3) (J := collarModel 2)
    (D'.injective l).injOn (fun y _ => D'.injective_mfderiv l y) (subset_univ _) (subset_univ _)
    (fun d hd => RibbonPicture.proj_direction_ofGraph _ d hd.1) ?_ ?_
  · rintro _ ⟨d, hd, rfl⟩
    exact congrArg ψ (hPv d hd)
  · rw [RibbonPicture.map_map_of_eventuallyEq hPv (k := φ)
      (fun z _ => Filter.Eventually.of_forall hψ) (fun z _ => hψl.mdifferentiable (by simp) z)
      (fun z _ => (D'.isLocalDiffeomorph l).mdifferentiable (by simp) _), ← hP,
      show ψ '' s = ι l ⁻¹' (φ '' s) by
        rw [show φ = ι l ∘ ψ from (funext hψ).symm, image_comp,
          preimage_image_eq _ (D'.injective l)],
      ← RibbonPicture.restrict_map, D'.map_ofGraph_eq l, restrict_restrict_of_subset]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨ψ v, hψ v⟩

/-- The lift of a chart with a star-shaped picture is a ball chart. -/
private theorem isBallChart_lift (D' : M'.IsComponentDecomposition Y ι) {φ : E3 → M'.Carrier}
    {l : Fin n'} {ψ : E3 → (Y l).manifold.carrier} (hψ : ∀ v, ι l (ψ v) = φ v)
    (hψl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hψi : Injective ψ)
    (hψo : IsOrientationPreserving (standardOrientation 3) (Y l).manifold.orientation ψ)
    (hφi : Injective φ)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph M'.graph).restrict (φ '' closedBall 0 4) =
      (P.map φ : RibbonPicture _ _ (collarModel 2) M'.Carrier))
    (h0 : (0 : E3) ∈ P.points)
    (hstar : ∀ v ∈ closedBall (0 : E3) 4, v ∈ P.points → ∀ s ∈ Icc (0 : ℝ) 1, s • v ∈ P.points) :
    (Y l).IsBallChart ψ := by
  have hpic := picture_lift D' hψ hψl hφi hP
  have hpts : ∀ v ∈ P.points, ψ v ∈ (Y l).graph.image := fun v hv => by
    rw [← RibbonPicture.points_ofGraph]
    refine RibbonPicture.points_restrict_subset _ (ψ '' closedBall 0 4) ?_
    rw [hpic, RibbonPicture.points_map]
    exact ⟨v, hv, rfl⟩
  refine ⟨hψl, hψi, hψo, hpts 0 h0, fun v hv hm s hs => hpts _ (hstar v hv ?_ s hs)⟩
  have hmr : ψ v ∈ ((RibbonPicture.ofGraph (Y l).graph).restrict (ψ '' closedBall 0 4)).points := by
    rcases RibbonPicture.points_ofGraph (Y l).graph ▸ hm with ⟨d, hd, hdv⟩ | hu
    · exact .inl ⟨d, ⟨hd, v, hv, hdv.symm⟩, hdv⟩
    · obtain ⟨c, hc, q, hq⟩ := mem_iUnion₂.1 hu
      exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, q, v, hv, hq.symm⟩, q, hq⟩)
  rw [hpic, RibbonPicture.points_map] at hmr
  obtain ⟨w, hw, hwv⟩ := hmr
  exact hψi hwv ▸ hw

namespace IsSphereCut

variable (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)

include h

/-- The part of a component outside the balls is connected and not empty. -/
private theorem isConnected_exterior (D' : M'.IsComponentDecomposition Y ι) (k : Fin n') :
    IsConnected (range (ι k) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) := by
  have := D'.connectedSpace k
  have hU := isPreconnected_range (D'.isLocalDiffeomorph k).contMDiff.continuous
  have hcl := D'.isClopen_range k
  have hball : ∀ {φ : E3 → M'.Carrier}, IsPositiveEmbedding M'.bordism.orientation φ →
      ∀ {U : Set M'.Carrier}, IsOpen U → IsPreconnected U →
        (φ '' ball 0 4 ⊆ U ∨ Disjoint (φ '' closedBall 0 1) U) →
          IsPreconnected (U \ φ '' closedBall 0 1) := by
    intro φ hφ U hUo hUc hor
    rcases hor with hsub | hd
    · refine isPreconnected_diff hUc hUo (hφ.1.isOpenMap _ isOpen_ball) hsub
        ((isCompact_closedBall _ _).image hφ.1.continuous).isClosed
        (image_mono (closedBall_subset_ball (by norm_num))) ?_
      rw [← image_sdiff hφ.1.injective]
      refine (?_ : IsPreconnected (ball (0 : E3) 4 \ closedBall 0 1)).image _
        hφ.1.continuous.continuousOn
      convert isPreconnected_collarShell using 1
      ext v
      simp [collarShell, and_comm]
    · rwa [hd.symm.sdiff_eq_left]
  have hdich : ∀ {φ : E3 → M'.Carrier}, IsPositiveEmbedding M'.bordism.orientation φ →
      φ '' ball 0 4 ⊆ range (ι k) ∨ Disjoint (φ '' closedBall 0 1) (range (ι k)) := by
    intro φ hφ
    by_cases hm : (φ '' ball 0 4 ∩ range (ι k)).Nonempty
    · exact .inl (((convex_ball _ _).isPreconnected.image _
        hφ.1.continuous.continuousOn).subset_isClopen hcl hm)
    · exact .inr (disjoint_left.2 fun p hp hp' =>
        hm ⟨p, image_mono (closedBall_subset_ball (by norm_num)) hp, hp'⟩)
  refine ⟨?_, ?_⟩
  · have hv : EuclideanSpace.single (0 : Fin 3) (2 : ℝ) ∈ collarShell :=
      ⟨by simp, by simp; norm_num⟩
    rcases hdich h.chart₁ with h₁ | h₁
    · exact ⟨_, h₁ ⟨_, mem_ball_zero_iff.2 hv.2, rfl⟩,
        h.collar_subset_compl (.inl ⟨_, hv, rfl⟩)⟩
    rcases hdich h.chart₂ with h₂ | h₂
    · exact ⟨_, h₂ ⟨_, mem_ball_zero_iff.2 hv.2, rfl⟩,
        h.collar_subset_compl (.inr ⟨_, hv, rfl⟩)⟩
    obtain ⟨y⟩ := (this).toNonempty
    exact ⟨ι k y, ⟨y, rfl⟩, fun hy => hy.elim (disjoint_right.1 h₁ ⟨y, rfl⟩)
      (disjoint_right.1 h₂ ⟨y, rfl⟩)⟩
  · rw [← sdiff_sdiff]
    refine hball h.chart₂ (hcl.isOpen.sdiff
      ((isCompact_closedBall _ _).image h.chart₁.1.continuous).isClosed)
      (hball h.chart₁ hcl.isOpen hU (hdich h.chart₁)) ?_
    refine (hdich h.chart₂).imp (fun hs p hp => ⟨hs hp, fun hp' => ?_⟩)
      fun hd => hd.mono_right sdiff_subset
    exact disjoint_left.1 h.disjoint (image_mono (closedBall_subset_closedBall (by norm_num)) hp')
      (image_mono ball_subset_closedBall hp)

/-- Where the image of a component outside the balls lies in a component, the cut map is an
exterior map between the pieces. -/
private theorem exists_exteriorMap (D : M.IsComponentDecomposition Z κ)
    (D' : M'.IsComponentDecomposition Y ι) {k : Fin n'} {j : Fin n}
    (hsub : e '' (range (ι k) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) ⊆ range (κ j)) :
    ∃ g : (Y k).manifold.carrier → (Z j).manifold.carrier,
      (∀ p, ι k p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 → κ j (g p) = e (ι k p)) ∧
      ColouredTriple.IsExteriorMap (Z j) (Y k)
        (ι k ⁻¹' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) g := by
  have := D.connectedSpace j
  set Bs := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set V := (ι k ⁻¹' Bs)ᶜ
  set g := invFun (κ j) ∘ e ∘ ι k
  have hg : ∀ p ∈ V, κ j (g p) = e (ι k p) := fun p hp =>
    invFun_eq (hsub ⟨ι k p, ⟨mem_range_self p, hp⟩, rfl⟩)
  have hVo : IsOpen V :=
    (h.exterior.isClosed.preimage (D'.isLocalDiffeomorph k).contMDiff.continuous).isOpen_compl
  have hev : ∀ p ∈ V, κ j ∘ g =ᶠ[𝓝 p] e ∘ ι k := fun p hp =>
    Filter.eventually_of_mem (hVo.mem_nhds hp) hg
  have heι : ∀ p ∈ V, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (e ∘ ι k) p := fun p hp =>
    (D'.isLocalDiffeomorph k p).comp (K := collarModel 2) (P := M.Carrier)
      (h.exterior.isLocalDiffeomorphAt _ hp)
  have hgl : ∀ p ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p := fun p hp => by
    refine (D.isLocalDiffeomorph j (g p)).of_comp ?_ ((heι p hp).congr_of_eventuallyEq (hev p hp))
    exact (D.isOpenEmbedding j).isInducing.continuousAt_iff.2
      ((heι p hp).contMDiffAt.continuousAt.congr (hev p hp).symm)
  have hgd : ∀ p ∈ V, MDifferentiableAt (𝓡 3) (𝓡 3) g p := fun p hp =>
    (hgl p hp).mdifferentiableAt (by simp)
  have hιd : ∀ p, MDifferentiableAt (𝓡 3) (collarModel 2) (ι k) p :=
    (D'.isLocalDiffeomorph k).mdifferentiable (by simp)
  have hκd : ∀ q, MDifferentiableAt (𝓡 3) (collarModel 2) (κ j) q :=
    (D.isLocalDiffeomorph j).mdifferentiable (by simp)
  have hed : ∀ p ∈ V, MDifferentiableAt (collarModel 2) (collarModel 2) e (ι k p) := fun p hp =>
    (h.exterior.isLocalDiffeomorphAt _ hp).mdifferentiableAt (by simp)
  refine ⟨g, hg, ⟨fun p hp => hgl p hp, fun p hp => ?_, ?_, ?_⟩⟩
  · refine PreservesOrientationAt.of_comp_left (g := κ j) (D.isOrientationPreserving j (g p)) ?_
      (hκd _) (hgd p hp)
    refine PreservesOrientationAt.congr ?_ (hev p hp)
    exact PreservesOrientationAt.comp (h.exterior.positive _ hp) (D'.isOrientationPreserving k p)
      (hed p hp) (hιd p)
  · -- pictures
    have hcV : ∀ c ∈ (RibbonPicture.ofGraph (Y k).graph).coupons,
        (∃ p, c.1 p ∈ V) → ∀ p, c.1 p ∈ V := by
      intro c hc hp
      have hc' : (ι k ∘ c.1, c.2) ∈ (RibbonPicture.ofGraph M'.graph).coupons :=
        ((congrArg RibbonPicture.coupons (D'.map_ofGraph_eq k)).subset ⟨c, hc, rfl⟩).1
      exact h.coupon_notMem_ball hc' hp
    have hVpts : ((RibbonPicture.ofGraph (Y k).graph).restrict V).points ⊆ V := by
      rintro z (⟨d, hd, rfl⟩ | hz)
      · exact hd.2
      · obtain ⟨c, ⟨hc, hp⟩, q, rfl⟩ := mem_iUnion₂.1 hz
        exact hcV c hc hp q
    have hv : ∀ d ∈ ((RibbonPicture.ofGraph (Y k).graph).restrict V).ribbons,
        d.direction.proj = d.framed.proj :=
      fun d hd => RibbonPicture.proj_direction_ofGraph _ d hd.1
    refine RibbonPicture.eq_of_map_eq (f := κ j) (I := 𝓡 3) (J := collarModel 2)
      (D.injective j).injOn (fun y _ => D.injective_mfderiv j y) (subset_univ _) (subset_univ _)
      ?_ (fun d hd => RibbonPicture.proj_direction_ofGraph _ d hd.1) ?_
    · rintro _ ⟨d, hd, rfl⟩
      exact congrArg g (hv d hd)
    have himage : g '' V = κ j ⁻¹' (e '' (range (ι k) \ Bs)) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨ι k p, ⟨mem_range_self p, hp⟩, (hg p hp).symm⟩
      · rintro ⟨_, ⟨⟨p, rfl⟩, hp⟩, he⟩
        exact ⟨p, hp, D.injective j ((hg p hp).trans he)⟩
    rw [RibbonPicture.map_map_of_eventuallyEq hv (k := e ∘ ι k)
        (fun z hz => hev z (hVpts hz)) (fun z hz => hgd z (hVpts hz)) (fun z _ => hκd _),
      ← RibbonPicture.map_map_of_eventuallyEq (g := ι k) (f := e) hv
        (fun z _ => Filter.EventuallyEq.rfl) (fun z _ => hιd z) (fun z hz => hed z (hVpts hz)),
      himage, ← RibbonPicture.restrict_map, D.map_ofGraph_eq j,
      restrict_restrict_of_subset _ hsub,
      ← h.picture_image (U := range (ι k) \ Bs) fun _ hp => hp.2]
    congr 1
    show (RibbonPicture.map (ι k) ((RibbonPicture.ofGraph (Y k).graph).restrict
      (ι k ⁻¹' Bsᶜ)) : RibbonPicture _ _ (collarModel 2) M'.Carrier) = _
    rw [← RibbonPicture.restrict_map, D'.map_ofGraph_eq k]
    refine Prod.ext (Set.ext fun d => and_assoc) (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨⟨hc, p, hp⟩, q, hq⟩
      exact ⟨hc, p, hp, h.coupon_notMem_ball hc ⟨q, hq⟩ p⟩
    · rintro ⟨hc, p, hp, hpB⟩
      exact ⟨⟨hc, p, hp⟩, p, hpB⟩
  · -- classes
    obtain ⟨f₀, hf₀, j₀, hj₀, hfe, hje, hω⟩ := h.exterior.exists_class
    obtain ⟨-, -, -, -, -, -, -, hclass'⟩ := id D'
    obtain ⟨-, -, -, -, -, -, -, hclass⟩ := id D
    obtain ⟨jι, hjι, hjιω⟩ := hclass' k
    obtain ⟨jκ, hjκ, hjκω⟩ := hclass j
    let i : C(↥((Y k).graph.image ∪ ι k ⁻¹' Bs)ᶜ, ↥(M'.graph.image ∪ Bs)ᶜ) :=
      ⟨fun p => ⟨ι k p.1, fun hp => p.2 (hp.imp_left (D'.apply_mem_image_iff k _).1)⟩,
        ((D'.isLocalDiffeomorph k).contMDiff.continuous.comp
          continuous_subtype_val).subtype_mk _⟩
    have hgm : ∀ p ∈ V, p ∉ (Y k).graph.image → g p ∉ (Z j).graph.image := fun p hp hn hm => by
      refine hn ((D'.apply_mem_image_iff k p).1 ((h.apply_mem_image_iff hp).1 ?_))
      rw [← hg p hp]
      exact (D.apply_mem_image_iff j _).2 hm
    let f : C(↥((Y k).graph.image ∪ ι k ⁻¹' Bs)ᶜ, ↥(Z j).graph.imageᶜ) :=
      ⟨fun p => ⟨g p.1, hgm p.1 (fun hb => p.2 (.inr hb)) fun hb => p.2 (.inl hb)⟩,
        (continuous_iff_continuousAt.2 fun p : ↥((Y k).graph.image ∪ ι k ⁻¹' Bs)ᶜ =>
          ContinuousAt.comp (g := g) (hgl p.1 fun hb => p.2 (.inr hb)).contMDiffAt.continuousAt
          continuous_subtype_val.continuousAt).subtype_mk _⟩
    let j₁ : C(↥((Y k).graph.image ∪ ι k ⁻¹' Bs)ᶜ, ↥(Y k).graph.imageᶜ) :=
      ⟨fun p => ⟨p.1, fun hb => p.2 (.inl hb)⟩, continuous_subtype_val.subtype_mk _⟩
    refine ⟨f, j₁, fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    rw [hjκω, hjιω, ← singularHomologyMap_comp, ← singularHomologyMap_comp,
      show jκ.comp f = f₀.comp i from ContinuousMap.ext fun p => Subtype.ext
        ((hjκ _).trans ((hg p.1 fun hb => p.2 (.inr hb)).trans (hfe (i p)).symm)),
      show jι.comp j₁ = j₀.comp i from ContinuousMap.ext fun p => Subtype.ext
        ((hjι _).trans (hje (i p)).symm),
      singularHomologyMap_comp, singularHomologyMap_comp,
      ← RelativeCohomologyOne.toHomologyHom_map f₀ hf₀, hω, RelativeCohomologyOne.toHomologyHom_map]

/-- Cut along a sphere, the components are those of the cut manifold, except that the components
of the two balls give one, their sum along the sphere or the self-sum of the one; the sums are
those that the cut map gives. -/
theorem exists_components (D' : M'.IsComponentDecomposition Y ι) :
    ∃ (n : ℕ) (Z : Fin n → ColouredTriple r) (κ : ∀ i, (Z i).manifold.carrier → M.Carrier)
      (l₀ : Fin n), M.IsComponentDecomposition Z κ ∧
    (∀ l, l ≠ l₀ → Disjoint (range (κ l)) (e '' (φ₁ '' collarShell))) ∧
    ((∃ (l₁ l₂ : Fin n') (ψ₁ : E3 → (Y l₁).manifold.carrier)
        (ψ₂ : E3 → (Y l₂).manifold.carrier),
      l₁ ≠ l₂ ∧ (∃ σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁ ∧ l ≠ l₂},
        ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1)) ∧
      (∃ e₁ e₂, (Z l₀).IsSphereSum (Y l₁) (Y l₂) ψ₁ ψ₂ e₁ e₂ t x ∧
        (∀ y ∉ ψ₁ '' closedBall 0 1, κ l₀ (e₁ y) = e (ι l₁ y)) ∧
        ∀ y ∉ ψ₂ '' closedBall 0 1, κ l₀ (e₂ y) = e (ι l₂ y)) ∧
      (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧ (∀ v, ι l₂ (ψ₂ v) = φ₂ v) ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
      (RibbonPicture.ofGraph (Y l₂).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂) ∨
    ∃ (l₁ : Fin n') (ψ₁ ψ₂ : E3 → (Y l₁).manifold.carrier),
      (∃ σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁}, ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1)) ∧
      (∃ g, (Z l₀).IsSelfSum (Y l₁) ψ₁ ψ₂ g t x ∧
        ∀ y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1, κ l₀ (g y) = e (ι l₁ y)) ∧
      (∀ v, ι l₁ (ψ₁ v) = φ₁ v) ∧ (∀ v, ι l₁ (ψ₂ v) = φ₂ v) ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂) := by
  obtain ⟨n, Z, κ, D, -⟩ := M.exists_isComponentDecomposition
  obtain ⟨l₁, ψ₁, hψ₁, hl₁, hi₁, ho₁⟩ := exists_lift D' h.chart₁
  obtain ⟨l₂, ψ₂, hψ₂, hl₂, hi₂, ho₂⟩ := exists_lift D' h.chart₂
  let U : Fin n' → Set M'.Carrier := fun k =>
    range (ι k) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)
  have hUB : ∀ k, ∀ p ∈ U k, p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun k p hp => hp.2
  have hUc : ∀ k, IsConnected (e '' U k) := fun k =>
    (h.isConnected_exterior D' k).image _
      (h.exterior.continuousOn.mono (hUB k))
  have hUo : ∀ k, IsOpen (e '' U k) := fun k => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := h.exterior.isLocalDiffeomorphAt p (hUB k p hp)
    have ho : IsOpen (U k ∩ Φ.source) :=
      ((D'.isClopen_range k).isOpen.sdiff h.exterior.isClosed).inter Φ.open_source
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source ho
      inter_subset_right).mem_nhds ⟨p, ⟨hp, hpΦ⟩, (hΦ hpΦ).symm⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.1, hΦ hq.2⟩
  have hFex : ∀ k, ∃ j, e '' U k ⊆ range (κ j) := fun k => by
    obtain ⟨z, hz⟩ := (hUc k).nonempty
    obtain ⟨j, y, hy⟩ := D.exists_apply_eq z
    exact ⟨j, (hUc k).isPreconnected.subset_isClopen (D.isClopen_range j) ⟨z, hz, y, hy⟩⟩
  choose F hF using hFex
  have hmem₁ : ∀ {v}, v ∈ collarShell → φ₁ v ∈ U l₁ := fun {v} hv =>
    ⟨⟨ψ₁ v, hψ₁ v⟩, h.collar_subset_compl (.inl ⟨v, hv, rfl⟩)⟩
  have hmem₂ : ∀ {v}, v ∈ collarShell → φ₂ v ∈ U l₂ := fun {v} hv =>
    ⟨⟨ψ₂ v, hψ₂ v⟩, h.collar_subset_compl (.inr ⟨v, hv, rfl⟩)⟩
  have hcov : ∀ z, ∃ k, z ∈ e '' U k := fun z => by
    obtain ⟨p, hp, rfl⟩ := h.exterior.image_compl.symm.subset (mem_univ z)
    obtain ⟨k, y, rfl⟩ := D'.exists_apply_eq p
    exact ⟨k, _, ⟨⟨y, rfl⟩, hp⟩, rfl⟩
  have hl₀ : F l₁ = F l₂ := by
    have hv : EuclideanSpace.single (0 : Fin 3) (2 : ℝ) ∈ collarShell :=
      ⟨by simp, by simp; norm_num⟩
    obtain ⟨a, ha⟩ := hF l₁ ⟨_, hmem₁ hv, rfl⟩
    obtain ⟨b, hb⟩ := hF l₂ ⟨_, hmem₂ (sphereTurn_mem_collarShell hv), (h.turn _ hv).symm⟩
    exact D.eq_of_apply_eq (ha.trans hb.symm)
  -- only the images of the two components of the balls meet
  have hmeet : ∀ k k', k ≠ k' → (e '' U k ∩ e '' U k').Nonempty → k = l₁ ∨ k = l₂ := by
    rintro k k' hne ⟨z, ⟨p, hp, rfl⟩, q, hq, hqe⟩
    obtain ⟨y, rfl⟩ := hp.1
    obtain ⟨y', rfl⟩ := hq.1
    rcases h.eq_iff _ (hUB k _ hp) _ (hUB k' _ hq) hqe.symm with
      he | ⟨v, -, ⟨he, -⟩ | ⟨-, he⟩⟩
    · exact absurd (D'.eq_of_apply_eq he) hne
    · exact .inl (D'.eq_of_apply_eq (he.trans (hψ₁ v).symm))
    · exact .inr (D'.eq_of_apply_eq (he.trans (hψ₂ _).symm))
  have hrange : ∀ k, k ≠ l₁ → k ≠ l₂ → range (κ (F k)) = e '' U k := fun k hk₁ hk₂ => by
    have := D.connectedSpace (F k)
    refine Subset.antisymm ?_ (hF k)
    refine (isPreconnected_range
      (D.isLocalDiffeomorph (F k)).contMDiff.continuous).subset_left_of_subset_union (hUo k)
        (isOpen_biUnion (s := {k' | k' ≠ k}) fun k' _ => hUo k') ?_ ?_ ?_
    · simp only [disjoint_iUnion_right]
      exact fun k' hk' => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hn =>
        (hmeet k k' (Ne.symm hk') hn).elim hk₁ hk₂)
    · intro z _
      obtain ⟨k', hk'⟩ := hcov z
      by_cases hkk : k' = k
      · exact .inl (hkk ▸ hk')
      · exact .inr (mem_iUnion₂.2 ⟨k', hkk, hk'⟩)
    · obtain ⟨z, hz⟩ := (hUc k).nonempty
      exact ⟨z, hF k hz, hz⟩
  have hFinj : ∀ k k', k ≠ l₁ → k ≠ l₂ → F k' = F k → k' = k := fun k k' hk₁ hk₂ he => by
    obtain ⟨z, hz⟩ := (hUc k').nonempty
    by_contra hne
    exact (hmeet k k' (Ne.symm hne) ⟨z, hrange k hk₁ hk₂ ▸ he ▸ hF k' hz, hz⟩).elim hk₁ hk₂
  have hrest : ∀ j, j ≠ F l₁ → ∃ k, k ≠ l₁ ∧ k ≠ l₂ ∧ F k = j := fun j hj => by
    obtain ⟨y⟩ := (D.connectedSpace j).toNonempty
    obtain ⟨k, hk⟩ := hcov (κ j y)
    obtain ⟨y', hy'⟩ := hF k hk
    have hkj : F k = j := D.eq_of_apply_eq hy'
    exact ⟨k, fun hk => hj (hk ▸ hkj.symm), fun hk => hj (hl₀.trans (hk ▸ hkj) ▸ rfl), hkj⟩
  -- the other components are the same
  have hsame : ∀ k, k ≠ l₁ → k ≠ l₂ → (Z (F k)).IsDiffeomorphic (Y k) := fun k hk₁ hk₂ => by
    have hempty : ι k ⁻¹' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
      rcases hy with ⟨v, -, hv⟩ | ⟨v, -, hv⟩
      · exact hk₁ (D'.eq_of_apply_eq (hv.symm.trans (hψ₁ v).symm))
      · exact hk₂ (D'.eq_of_apply_eq (hv.symm.trans (hψ₂ v).symm))
    obtain ⟨g, hg, hgX⟩ := h.exists_exteriorMap D D' (hF k :
      e '' (range (ι k) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) ⊆ range (κ (F k)))
    rw [hempty] at hgX
    have hoff : ∀ y, ι k y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 :=
      eq_empty_iff_forall_notMem.1 hempty
    refine (hgX.isDiffeomorphic ⟨fun a b hab => ?_, fun z => ?_⟩).symm
    · have he : e (ι k a) = e (ι k b) := by rw [← hg a (hoff a), ← hg b (hoff b), hab]
      rcases h.eq_iff _ (hoff a) _ (hoff b) he with he | ⟨v, -, ⟨he, -⟩ | ⟨he, -⟩⟩
      · exact D'.injective k he
      all_goals exact absurd (D'.eq_of_apply_eq (he.trans (hψ₁ v).symm)) hk₁
    · obtain ⟨_, ⟨⟨y, rfl⟩, -⟩, hy⟩ := (hrange k hk₁ hk₂).subset ⟨z, rfl⟩
      exact ⟨y, D.injective _ ((hg y (hoff y)).trans hy)⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : {l // l ≠ F l₁} ≃ {l // l ≠ l₁ ∧ l ≠ l₂},
      ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1) := by
    let f : {l // l ≠ l₁ ∧ l ≠ l₂} → {l // l ≠ F l₁} := fun k =>
      ⟨F k.1, fun he => k.2.1 (hFinj k.1 l₁ k.2.1 k.2.2 he.symm).symm⟩
    have hf : Bijective f :=
      ⟨fun a b hab => Subtype.ext (hFinj b.1 a.1 b.2.1 b.2.2 (congrArg Subtype.val hab)),
        fun ⟨j, hj⟩ => (hrest j hj).elim fun k hk => ⟨⟨k, hk.1, hk.2.1⟩, Subtype.ext hk.2.2⟩⟩
    refine ⟨(Equiv.ofBijective f hf).symm, fun i => ?_⟩
    have hi : F ((Equiv.ofBijective f hf).symm i).1 = i.1 :=
      congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply i)
    exact hi ▸ hsame _ ((Equiv.ofBijective f hf).symm i).2.1
      ((Equiv.ofBijective f hf).symm i).2.2
  have hrange₀ : ∀ z, κ (F l₁) z ∈ e '' U l₁ ∪ e '' U l₂ := fun z => by
    obtain ⟨k, hk⟩ := hcov (κ (F l₁) z)
    obtain ⟨y, hy⟩ := hF k hk
    by_cases hk₁ : k = l₁
    · exact .inl (hk₁ ▸ hk)
    by_cases hk₂ : k = l₂
    · exact .inr (hk₂ ▸ hk)
    exact absurd (hFinj k l₁ hk₁ hk₂ (D.eq_of_apply_eq hy).symm).symm hk₁
  have hdisj : ∀ l, l ≠ F l₁ → Disjoint (range (κ l)) (e '' (φ₁ '' collarShell)) := fun l hl => by
    refine disjoint_right.2 ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨y, hy⟩
    obtain ⟨y', hy'⟩ := hF l₁ ⟨_, hmem₁ hv, rfl⟩
    exact hl (D.eq_of_apply_eq (hy.trans hy'.symm))
  have hrow : ∀ {Q : ColouredTriple r} {ψ : E3 → Q.manifold.carrier}, Injective ψ →
      (RibbonPicture.ofGraph Q.graph).restrict (ψ '' closedBall 0 4) = P₁.map ψ →
        Q.ShowsRowInCollar ψ t x := fun {Q} {ψ} hi hp => ⟨_, h.cap.row, by
    rw [← restrict_restrict_of_subset (V := ψ '' closedBall 0 4) _ (image_mono fun v hv =>
      mem_closedBall_zero_iff.2 (le_of_lt hv.2)), hp, RibbonPicture.restrict_map,
      preimage_image_eq _ hi]⟩
  have hp₁ := picture_lift D' hψ₁ hl₁ h.chart₁.1.injective h.ball₁
  have hp₂ := picture_lift D' hψ₂ hl₂ h.chart₂.1.injective h.ball₂
  have hb₁ := isBallChart_lift D' hψ₁ hl₁ hi₁ ho₁ h.chart₁.1.injective h.ball₁
    h.cap.center_mem h.cap.star
  have hb₂ := isBallChart_lift D' hψ₂ hl₂ hi₂ ho₂ h.chart₂.1.injective h.ball₂
    h.center_mem h.star
  refine ⟨n, Z, κ, F l₁, D, hdisj, ?_⟩
  by_cases hl : l₁ = l₂
  · subst hl
    have hpre : ι l₁ ⁻¹' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) =
        ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1 := by
      have hi : ∀ {ψ : E3 → (Y l₁).manifold.carrier} {φ}, (∀ v, ι l₁ (ψ v) = φ v) →
          φ '' closedBall 0 1 = ι l₁ '' (ψ '' closedBall 0 1) := fun {ψ} {φ} hψ => by
        rw [image_image]; exact image_congr fun v _ => (hψ v).symm
      rw [hi hψ₁, hi hψ₂, ← image_union, preimage_image_eq _ (D'.injective l₁)]
    obtain ⟨g, hg, hgX⟩ := h.exists_exteriorMap D D' (hF l₁ :
      e '' (range (ι l₁) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) ⊆ range (κ (F l₁)))
    rw [hpre] at hgX
    have hoff : ∀ y, y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1 →
        ι l₁ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 :=
      fun y hy hm => hy (hpre.subset hm)
    have hgv : ∀ {ψ φ : E3 → _}, (∀ v, ι l₁ (ψ v) = φ v) → ∀ v,
        φ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 → κ (F l₁) (g (ψ v)) = e (φ v) :=
      fun hψ v hv => by rw [hg _ (by rwa [hψ v]), hψ v]
    refine .inr ⟨l₁, ψ₁, ψ₂, ⟨σ.trans (Equiv.subtypeEquivRight fun _ => and_self_iff), hσ⟩,
      ⟨g, ⟨hb₁, hb₂, ?_, hrow hi₁ hp₁, hgX, ?_, ?_, ?_⟩, fun y hy => hg y (hoff y hy)⟩,
      hψ₁, hψ₂, hp₁, hp₂⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
      refine disjoint_left.1 h.disjoint ⟨v, hv, rfl⟩ ⟨w, hw, ?_⟩
      rw [← hψ₁, ← hψ₂, hwv]
    · intro v hv
      refine D.injective _ ?_
      rw [hgv hψ₁ v (h.collar_subset_compl (.inl ⟨v, hv, rfl⟩)), hgv hψ₂ (sphereTurn v)
        (h.collar_subset_compl (.inr ⟨_, sphereTurn_mem_collarShell hv, rfl⟩))]
      exact h.turn v hv
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, hye⟩ := (hrange₀ z).elim id id
      refine ⟨y, fun hm => hy (hpre.symm.subset hm), D.injective _ ?_⟩
      rw [hg y hy, hye]
    · intro p hp q hq hpq
      have he : e (ι l₁ p) = e (ι l₁ q) := by rw [← hg p (hoff p hp), ← hg q (hoff q hq), hpq]
      rcases h.eq_iff _ (hoff p hp) _ (hoff q hq) he with he | ⟨v, hv, hv'⟩
      · exact .inl (D'.injective _ he)
      · refine .inr ⟨v, hv, ?_⟩
        simp only [← hψ₁, ← hψ₂, (D'.injective l₁).eq_iff] at hv'
        exact hv'
  · have hpre : ∀ {l l' : Fin n'} {ψ : E3 → (Y l).manifold.carrier}
        {ψ' : E3 → (Y l').manifold.carrier} {φ φ' : E3 → M'.Carrier},
        l ≠ l' → (∀ v, ι l (ψ v) = φ v) → (∀ v, ι l' (ψ' v) = φ' v) →
          ι l ⁻¹' (φ '' closedBall 0 1 ∪ φ' '' closedBall 0 1) = ψ '' closedBall 0 1 := by
      intro l l' ψ ψ' φ φ' hne hψ hψ'
      ext y
      constructor
      · rintro (⟨v, hv, hvy⟩ | ⟨v, -, hvy⟩)
        · exact ⟨v, hv, D'.injective l ((hψ v).trans hvy)⟩
        · exact absurd (D'.eq_of_apply_eq (hvy.symm.trans (hψ' v).symm)) hne
      · rintro ⟨v, hv, rfl⟩
        exact .inl ⟨v, hv, (hψ v).symm⟩
    have hpre₁ := hpre hl hψ₁ hψ₂
    have hpre₂ := hpre (Ne.symm hl) hψ₂ hψ₁
    rw [union_comm] at hpre₂
    obtain ⟨g₁, hg₁, hgX₁⟩ := h.exists_exteriorMap D D' (hF l₁ :
      e '' (range (ι l₁) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) ⊆ range (κ (F l₁)))
    obtain ⟨g₂, hg₂, hgX₂⟩ := h.exists_exteriorMap D D' (j := F l₁) (hl₀ ▸ hF l₂ :
      e '' (range (ι l₂) \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) ⊆ range (κ (F l₁)))
    rw [hpre₁] at hgX₁
    rw [hpre₂] at hgX₂
    have hoff₁ : ∀ y, y ∉ ψ₁ '' closedBall 0 1 →
        ι l₁ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 :=
      fun y hy hm => hy (hpre₁.subset hm)
    have hoff₂ : ∀ y, y ∉ ψ₂ '' closedBall 0 1 →
        ι l₂ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 :=
      fun y hy hm => hy (hpre₂.subset hm)
    refine .inl ⟨l₁, l₂, ψ₁, ψ₂, hl, ⟨σ, hσ⟩,
      ⟨g₁, g₂, ⟨hb₁, hb₂, hrow hi₁ hp₁, hgX₁, hgX₂, ?_, ?_, ?_, ?_, ?_⟩,
        fun y hy => hg₁ y (hoff₁ y hy), fun y hy => hg₂ y (hoff₂ y hy)⟩,
      hψ₁, hψ₂, hp₁, hp₂⟩
    · intro p hp q hq hpq
      have he : e (ι l₁ p) = e (ι l₁ q) := by
        rw [← hg₁ p (hoff₁ p hp), ← hg₁ q (hoff₁ q hq), hpq]
      rcases h.eq_iff _ (hoff₁ p hp) _ (hoff₁ q hq) he with he | ⟨v, -, ⟨-, he⟩ | ⟨-, he⟩⟩
      · exact D'.injective _ he
      all_goals exact absurd (D'.eq_of_apply_eq (he.trans (hψ₂ _).symm)) hl
    · intro p hp q hq hpq
      have he : e (ι l₂ p) = e (ι l₂ q) := by
        rw [← hg₂ p (hoff₂ p hp), ← hg₂ q (hoff₂ q hq), hpq]
      rcases h.eq_iff _ (hoff₂ p hp) _ (hoff₂ q hq) he with he | ⟨v, -, ⟨he, -⟩ | ⟨he, -⟩⟩
      · exact D'.injective _ he
      all_goals exact absurd (D'.eq_of_apply_eq (he.trans (hψ₁ v).symm)) (Ne.symm hl)
    · intro v hv
      refine D.injective _ ?_
      have h₁ : ι l₁ (ψ₁ v) ∉ _ :=
        (hψ₁ v).symm ▸ h.collar_subset_compl (.inl ⟨v, hv, rfl⟩)
      have h₂ : ι l₂ (ψ₂ (sphereTurn v)) ∉ _ :=
        (hψ₂ _).symm ▸ h.collar_subset_compl (.inr ⟨_, sphereTurn_mem_collarShell hv, rfl⟩)
      rw [hg₁ _ h₁, hg₂ _ h₂, hψ₁, hψ₂]
      exact h.turn v hv
    · refine eq_univ_of_forall fun z => ?_
      rcases hrange₀ z with ⟨_, ⟨⟨y, rfl⟩, hy⟩, hye⟩ | ⟨_, ⟨⟨y, rfl⟩, hy⟩, hye⟩
      · exact .inl ⟨y, fun hm => hy (hpre₁.symm.subset hm),
          D.injective _ ((hg₁ y hy).trans hye)⟩
      · exact .inr ⟨y, fun hm => hy (hpre₂.symm.subset hm),
          D.injective _ ((hg₂ y hy).trans hye)⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩
      have he : e (ι l₁ p) = e (ι l₂ q) := by
        rw [← hg₁ p (hoff₁ p hp), ← hg₂ q (hoff₂ q hq), hqp]
      rcases h.eq_iff _ (hoff₁ p hp) _ (hoff₂ q hq) he with he | ⟨v, hv, ⟨he, -⟩ | ⟨he, -⟩⟩
      · exact absurd (D'.eq_of_apply_eq he) hl
      · exact ⟨p, ⟨v, hv, D'.injective _ ((hψ₁ v).trans he.symm)⟩, rfl⟩
      · exact absurd (D'.eq_of_apply_eq (he.trans (hψ₁ v).symm)) (Ne.symm hl)

/-- Cut along a sphere, a decomposition of the cut manifold gives one of the manifold with a sum
or a self-sum for the components of the two balls, which show the two capped pictures. -/
theorem exists_componentSums {n' : ℕ} (Y : Fin n' → ColouredTriple r)
    (ι : ∀ i, (Y i).manifold.carrier → M'.Carrier) (D' : M'.IsComponentDecomposition Y ι) :
    ∃ (n : ℕ) (Z : Fin n → ColouredTriple r) (κ : ∀ i, (Z i).manifold.carrier → M.Carrier)
      (l₀ : Fin n), M.IsComponentDecomposition Z κ ∧
    ((∃ (l₁ l₂ : Fin n') (ψ₁ : E3 → (Y l₁).manifold.carrier)
        (ψ₂ : E3 → (Y l₂).manifold.carrier),
      l₁ ≠ l₂ ∧ (∃ σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁ ∧ l ≠ l₂},
        ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1)) ∧
      (∃ e₁ e₂, (Z l₀).IsSphereSum (Y l₁) (Y l₂) ψ₁ ψ₂ e₁ e₂ t x) ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
      (RibbonPicture.ofGraph (Y l₂).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂) ∨
    ∃ (l₁ : Fin n') (ψ₁ ψ₂ : E3 → (Y l₁).manifold.carrier),
      (∃ σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁}, ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1)) ∧
      (∃ e, (Z l₀).IsSelfSum (Y l₁) ψ₁ ψ₂ e t x) ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ ∧
      (RibbonPicture.ofGraph (Y l₁).graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂) := by
  obtain ⟨n, Z, κ, l₀, D, -, hsum⟩ := h.exists_components D'
  refine ⟨n, Z, κ, l₀, D, hsum.imp ?_ ?_⟩
  · rintro ⟨l₁, l₂, ψ₁, ψ₂, hl, hσ, ⟨e₁, e₂, hs, -⟩, -, -, hp⟩
    exact ⟨l₁, l₂, ψ₁, ψ₂, hl, hσ, ⟨e₁, e₂, hs⟩, hp⟩
  · rintro ⟨l₁, ψ₁, ψ₂, hσ, ⟨g, hs, -⟩, -, -, hp⟩
    exact ⟨l₁, ψ₁, ψ₂, hσ, ⟨g, hs⟩, hp⟩

end IsSphereCut

end DecoratedCobordism

end Canon

end
