import Canon.Other.Proofs.Lemmas.Skein.Threading.UnionMapThreading
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorMap
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Vectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector

/-!
# The colour `r - 1` in the skein modules of fillings

If the invariants of connected closed manifolds vanish on links with a given colour on a
component, so does the vector of a filling: a skein moved into its interior that threads the colour
along a component of a link has vector zero, as on each closed test it changes only the factor of
the component of the manifold that holds this circle.

## Main results

* `Canon.WeightedBordism.skeinVector_map_threadEach_eq_zero`
-/

noncomputable section

open Set Function Polynomial TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.WeightedBordism

open SkeinModule (threadEach)

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {S : ExtendedSurface} (x : WeightedBordism ExtendedSurface.empty S) {T : ℂ[X]}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {f : M → x.bordism.carrier}
  (hf : ContMDiff (𝓡 3) (collarModel 2) ∞ f) (hfi : Injective f)
  (hfo : IsOrientationPreserving o x.bordism.orientation f)

omit [T2Space M] in
include hf hfo in
/-- An embedded three-manifold lies in the interior. -/
theorem isInteriorPoint_of_embedding (z : M) : (collarModel 2).IsInteriorPoint (f z) :=
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    (mfderiv (𝓡 3) (collarModel 2) f z).toLinearMap
  have hD : Injective D := hfo.injective_mfderiv z
  (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hD)
    BoundarylessManifold.isInteriorPoint

omit [T2Space M] in
/-- The vector of a moved link. -/
theorem skeinVector_map_mk
    (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
    (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
      bhmvSpace.vector θ (x.withLink L hL)) (L : FramedLink (𝓡 3) M) :
    q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.mk o ℂ a L)) =
      bhmvSpace.vector θ (x.withLink (L.map hf hfi hfo.injective_mfderiv)
        fun _ _ => x.isInteriorPoint_of_embedding hf hfo _) := by
  rw [SkeinModule.map_mk]
  exact hq _ _

variable (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
  (hvanish : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
    ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, (∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) ∧
      ∀ (L : FramedLink (𝓡 3) A.carrier) (P : Fin L.numComponents → ℂ[X]) i, P i = T →
        Φ (threadEach A.orientation a L P) = 0)
  (q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S)
  (hq : ∀ L hL, q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
    bhmvSpace.vector θ (x.withLink L hL))

include hθ hvanish hq in
/-- A skein of a connected open set with the colour on a component, beside a fixed link, has
vector zero. -/
theorem skeinVector_map_unionMap_eq_zero (U : Opens M) [ConnectedSpace U]
    (R : FramedLink (𝓡 3) M) (hR : Disjoint R.image (range (Subtype.val : U → M)))
    (L : FramedLink (𝓡 3) U) (P : Fin L.numComponents → ℂ[X]) (i : Fin L.numComponents)
    (hP : P i = T) :
    q (SkeinModule.map ℂ a hf hfi hfo (SkeinModule.unionMap ℂ a contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict U) R hR
      (threadEach (o.restrict U) a L P))) = 0 := by
  classical
  refine bhmvSpace.ext_evaluate fun y => ?_
  rw [map_zero]
  set W₀ := (x.withLink (R.map hf hfi hfo.injective_mfderiv)
    fun _ _ => x.isInteriorPoint_of_embedding hf hfo _).comp y
  obtain ⟨n, A, φ, -, -, hA, hAd, hAu, -, -, -⟩ := hθ W₀
  obtain ⟨K₀, v₀, hK₀, -, -⟩ := (hθ W₀).exists_links hA hAd hAu
  choose Φ hΦ hΦ0 using fun l => hvanish (A l) (hA l).1
  let G := x.bordism.gluing y.bordism
  have haway : ∀ z, f z ∈ G.away₁ := fun z => (LinkedBordism.notMem_zeroSections x.bordism
    (x.isInteriorPoint_of_embedding hf hfo z)).2
  let left : x.bordism.carrier → W₀.bordism.carrier := G.inl
  let right : y.bordism.carrier → W₀.bordism.carrier := G.inr
  let g : U → W₀.bordism.carrier := fun u => left (f u)
  have hgd : ∀ u : U, MDifferentiableAt (collarModel 2) (collarModel 2) left (f u) := fun u =>
    (G.isLocalDiffeomorphAt_inl (haway u)).mdifferentiableAt (by simp)
  have hval : IsOrientationPreserving (o.restrict U) x.bordism.orientation (f ∘ Subtype.val) :=
    hfo.comp (o.isOrientationPreserving_restrict U) (hf.mdifferentiable (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
  have hfv : ContMDiff (𝓡 3) (collarModel 2) ∞ (fun u : U => f u) := hf.comp contMDiff_subtype_val
  have hg : ContMDiff (𝓡 3) (collarModel 2) ∞ g := fun u =>
    ContMDiffAt.comp (g := left) (f := fun u : U => f u) u
      (G.isLocalDiffeomorphAt_inl (haway u)).contMDiffAt (hfv u)
  have hgi : Injective g := G.inl_injective.comp (hfi.comp Subtype.val_injective)
  -- the component of the connected open set
  obtain ⟨u₀⟩ : Nonempty U := inferInstance
  obtain ⟨l₀, hl₀⟩ := mem_iUnion.1 (hAu.ge (mem_univ (g u₀)))
  have hgr : range g ⊆ range (φ l₀) := (isPreconnected_range hg.continuous).subset_isClopen
    ⟨(isCompact_range (hA l₀).2.2.1.contMDiff.continuous).isClosed, (hA l₀).2.2.1.isOpen_range⟩
    ⟨g u₀, mem_range_self u₀, hl₀⟩
  obtain ⟨hc, hφi, hφd, hφo⟩ := hA l₀
  let Ψ := hφd.toPartialDiffeomorphOfInjective hφi
  let h : U → (A l₀).carrier := fun u => Ψ.invFun (g u)
  have hφh : φ l₀ ∘ h = g := funext fun u => invFun_eq (hgr (mem_range_self u))
  have hh : ContMDiff (𝓡 3) (𝓡 3) ∞ h :=
    Ψ.contMDiffOn_invFun.comp_contMDiff hg fun u => hgr (mem_range_self u)
  have hhi : Injective h := fun u u' e => hgi (by rw [← hφh]; exact congrArg (φ l₀) e)
  have hhd : MDifferentiable (𝓡 3) (𝓡 3) h := hh.mdifferentiable (by simp)
  have hφm : MDifferentiable (𝓡 3) (collarModel 2) (φ l₀) := hφd.mdifferentiable (by simp)
  have hgo : IsOrientationPreserving (o.restrict U) W₀.bordism.orientation g := fun u =>
    PreservesOrientationAt.comp (g := left) (f := fun v : U => f v)
      (G.preservesOrientationAt_inl (hc₁ := x.bordism.isOrientationPreserving_gluing₁ y.bordism)
      (hc₂ := x.bordism.isOrientationReversing_gluing₂ y.bordism) (haway u)) (hval u)
      (hgd u) (hfv.mdifferentiableAt (by simp))
  have hho : IsOrientationPreserving (o.restrict U) (A l₀).orientation h := fun u =>
    PreservesOrientationAt.of_comp_left (hφo (h u)) (hφh.symm ▸ hgo u) (hφm _) (hhd u)
  have hW₀ : W₀.link.support = tangentMap (collarModel 2) (collarModel 2) left ''
      (tangentMap (𝓡 3) (collarModel 2) f '' R.support) ∪
      tangentMap (collarModel 2) (collarModel 2) right '' y.link.support := by
    refine (LinkedBordism.support_comp _ y).trans ?_
    exact congrArg (tangentMap (collarModel 2) (collarModel 2) left '' · ∪ _)
      (FramedLink.support_map R hf hfi hfo.injective_mfderiv)
  have hdis : Disjoint (K₀ l₀).image (range h) := by
    rw [disjoint_left]
    rintro z hz ⟨u, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hz
    rw [hK₀ l₀, mem_preimage, hW₀] at hw
    have hgu : (tangentMap (𝓡 3) (collarModel 2) (φ l₀) w).proj = G.inl (f u) := by
      show φ l₀ w.proj = _
      rw [hwz]
      exact congrFun hφh u
    rcases hw with ⟨_, ⟨r, hr, rfl⟩, e⟩ | ⟨r, hr, e⟩
    · have he : G.inl (f r.proj) = G.inl (f u) :=
        (congrArg Bundle.TotalSpace.proj e).trans hgu
      exact disjoint_left.1 hR ⟨r, hr, rfl⟩ ⟨u, (hfi (G.inl_injective he)).symm⟩
    · exact G.inl_ne_inr (haway u) ((congrArg Bundle.TotalSpace.proj e).trans hgu).symm
  suffices key : (bhmvSpace.evaluate θ y).comp (q.comp ((SkeinModule.map ℂ a hf hfi hfo).comp
      (SkeinModule.unionMap ℂ a contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U) R hR))) =
      (LinkDiagram.bhmvKappa p a ^ W₀.weight *
        ∏ l ∈ Finset.univ.erase l₀, Φ l (SkeinModule.mk (A l).orientation ℂ a (K₀ l))) •
        (Φ l₀).comp (SkeinModule.unionMap ℂ a hh hhi hho (K₀ l₀) hdis) by
    refine (LinearMap.congr_fun key (threadEach (o.restrict U) a L P)).trans ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, SkeinModule.unionMap_threadEach hh hhi hho]
    exact (congrArg (_ • ·) (hΦ0 l₀ _ _ (Fin.castAdd _ i)
      ((Fin.append_left P (fun _ => X) i).trans hP))).trans (smul_zero _)
  refine SkeinModule.hom_ext fun Z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.unionMap_mk,
    x.skeinVector_map_mk hf hfi hfo q hq, bhmvSpace.evaluate_vector]
  set Z' := (Z.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv).union R
    (Z.disjoint_image_map _ _ _ hR)
  set W := (x.withLink (Z'.map hf hfi hfo.injective_mfderiv)
    fun _ _ => x.isInteriorPoint_of_embedding hf hfo _).comp y
  have hgt : ∀ r : TangentBundle (𝓡 3) U, tangentMap (𝓡 3) (collarModel 2) g r =
      tangentMap (collarModel 2) (collarModel 2) left
        (tangentMap (𝓡 3) (collarModel 2) f (tangentMap (𝓡 3) (𝓡 3) Subtype.val r)) := fun r =>
    (tangentMap_comp_at r (hgd r.proj) (hfv.mdifferentiableAt (by simp))).trans
      (congrArg _ (tangentMap_comp_at r (hf.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))))
  have hW : W.link.support =
      tangentMap (𝓡 3) (collarModel 2) g '' Z.support ∪ W₀.link.support := by
    rw [hW₀, ← union_assoc]
    refine (LinkedBordism.support_comp _ y).trans (congrArg (· ∪ _) ?_)
    refine (congrArg (tangentMap (collarModel 2) (collarModel 2) left '' ·)
      ((FramedLink.support_map Z' hf hfi hfo.injective_mfderiv).trans
        ((congrArg _ ((FramedLink.support_union _ _ _).trans
          (congrArg (· ∪ _) (FramedLink.support_map _ _ _ _)))).trans
            (image_union _ _ _)))).trans ((image_union _ _ _).trans (congrArg (· ∪ _) ?_))
    refine ((image_image _ _ _).trans (image_image _ _ _)).trans ?_
    exact image_congr fun r _ => (hgt r).symm
  obtain ⟨K, v, hK, hv, hval'⟩ :=
    LinkedBordism.IsThetaValue.exists_links (W := W) (M := A) (f := φ) hA hAd hAu (hθ W)
  have hsupp : ∀ l, (K l).support = tangentMap (𝓡 3) (collarModel 2) (φ l) ⁻¹'
      (tangentMap (𝓡 3) (collarModel 2) g '' Z.support) ∪ (K₀ l).support := fun l => by
    exact (hK l).trans ((congrArg _ hW).trans (preimage_union.trans
      (congrArg (_ ∪ ·) (hK₀ l).symm)))
  have hv' : ∀ l, l ≠ l₀ → v l = Φ l (SkeinModule.mk (A l).orientation ℂ a (K₀ l)) := by
    intro l hl
    refine (hΦ l (K l) _ (hv l)).trans (congrArg (Φ l) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_)))
    rw [hsupp l, union_eq_right]
    rintro r ⟨s, -, e⟩
    have he : g s.proj = φ l r.proj := congrArg Bundle.TotalSpace.proj e
    exact (disjoint_left.1 (hAd hl) ⟨r.proj, rfl⟩
      (show φ l r.proj ∈ range (φ l₀) from he ▸ hgr ⟨s.proj, rfl⟩)).elim
  have hv₀ : v l₀ = Φ l₀ (SkeinModule.unionMap ℂ a hh hhi hho (K₀ l₀) hdis
      (SkeinModule.mk _ ℂ a Z)) := by
    rw [SkeinModule.unionMap_mk]
    refine (hΦ l₀ (K l₀) _ (hv l₀)).trans (congrArg (Φ l₀) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_)))
    have hinj : Injective (tangentMap (𝓡 3) (collarModel 2) (φ l₀)) :=
      injective_tangentMap hφi fun z => (bijective_differential (hφd z) (by simp)).injective
    rw [hsupp l₀, FramedLink.support_union, FramedLink.support_map,
      show tangentMap (𝓡 3) (collarModel 2) g '' Z.support =
        tangentMap (𝓡 3) (collarModel 2) (φ l₀) '' (tangentMap (𝓡 3) (𝓡 3) h '' Z.support) from ?_,
      preimage_image_eq _ hinj]
    rw [image_image]
    refine image_congr fun r _ => ?_
    rw [← tangentMap_comp_at r (hφm _) (hhd _), hφh]
  rw [hval', ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀), LinearMap.smul_apply,
    LinearMap.comp_apply, hv₀, Finset.prod_congr rfl fun l hl => hv' l (Finset.ne_of_mem_erase hl),
    smul_eq_mul, show W.weight = W₀.weight from rfl]
  ring

include hθ hvanish hq in
/-- A skein moved into the interior of a filling that threads the vanishing colour along a
component has vector zero. -/
theorem skeinVector_map_threadEach_eq_zero (G : FramedLink (𝓡 3) M)
    (P : Fin G.numComponents → ℂ[X]) (i : Fin G.numComponents) (hP : P i = T) :
    q (SkeinModule.map ℂ a hf hfi hfo (threadEach o a G P)) = 0 := by
  classical
  obtain ⟨K, U, hU, m, κ, band, hband, hK1, hspec⟩ :=
    Skein.exists_spectatorMap_eq_update (o := o) (R := ℂ) (A := a) G i
  rw [← update_eq_self i P, hP, ← hspec P T, threadEach, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, map_smul, map_smul, Skein.spectatorMap_mk, Skein.spectatorSkein]
  refine smul_eq_zero_of_right _ ?_
  set L₀ := (FramedLink.parallel (⟨m, band, hband⟩ : FramedLink (𝓡 3) U) k).map
    (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv
  have hd : Disjoint L₀.image K.image := Skein.disjoint_image_val hU _
  obtain ⟨V, hVc, hKV, hdV⟩ : ∃ V : Opens M, ConnectedSpace V ∧ K.image ⊆ V ∧
      Disjoint L₀.image (range (Subtype.val : V → M)) := by
    let j : Fin K.numComponents := ⟨0, by omega⟩
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have hmem : ∀ t, (K.band j t).proj ∈ L₀.imageᶜ := fun t h =>
      hd.notMem_of_mem_left h (K.proj_band_mem_image j t)
    refine ⟨⟨connectedComponentIn L₀.imageᶜ (K.band j 0).proj,
      L₀.isCompact_image.isClosed.isOpen_compl.connectedComponentIn⟩,
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 (hmem 0)),
      fun z hz => ?_, ?_⟩
    · obtain ⟨c, t, rfl⟩ := FramedLink.mem_image.1 hz
      rw [show c = j from Fin.ext (by have := c.2; show c.1 = 0; omega)]
      exact (isPreconnected_range (K.isFramedLinkBand.contMDiff_proj j).continuous
        ).subset_connectedComponentIn (mem_range_self 0) (range_subset_iff.2 hmem)
        (mem_range_self t)
    · rw [Subtype.range_coe]
      exact disjoint_compl_right.mono_right (connectedComponentIn_subset _ _)
  obtain ⟨K₁, hK₁⟩ := K.exists_map_subtypeVal_eq V hKV
  have hVo := o.isOrientationPreserving_restrict V
  obtain rfl := (hK₁ Subtype.val_injective hVo.injective_mfderiv).symm
  let j : Fin K₁.numComponents := ⟨0, by simpa [FramedLink.map] using hK1 ▸ Nat.one_pos⟩
  have h := x.skeinVector_map_unionMap_eq_zero hf hfi hfo hθ hvanish q hq V L₀ hdV K₁
    (fun _ => T) j rfl
  rw [SkeinModule.unionMap_threadEach] at h
  rw [SkeinModule.threadEach_union_comm]
  exact h

end Canon.WeightedBordism

end
