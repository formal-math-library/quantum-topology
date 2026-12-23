import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.TubeComplement
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.Splice

/-!
# Values of two exteriors of tubes glued along their tori

A link in each of two exteriors of tubes whose glueing is a connected manifold: the invariant of
the composite linked bordism is the pair value of the union of their stretched images, times a
power of `κ` that the links do not affect.

## Main results

* `Canon.TubeExterior.connectedSpace_tubeBlowup`
* `Canon.TubeExterior.stretchedMap_notMem_unitTube`
* `Canon.TubeExterior.exists_isThetaValue_splice`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {W : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {τ : Fin 1 → Circle × ℂ → W.carrier} (h : IsFramedLinkTubes W.orientation τ)

/-- The blown up tube of a connected manifold is connected. -/
theorem connectedSpace_tubeBlowup [ConnectedSpace W.carrier] :
    ConnectedSpace (tubeBlowup h).carrier := by
  set Φ := gluingMap W (Equiv.refl (Fin 1)) h
  have hext : IsConnected (exterior W h : Set W.carrier) := by
    show IsConnected (coresExterior τ)
    rw [show coresExterior τ = (range fun z => τ 0 (z, 0))ᶜ from ?_]
    · exact isConnected_compl_tube_core (h.isEmbeddedTubeFamily.isOpenEmbedding 0)
    · refine congrArg compl (iUnion_eq_const fun i => ?_)
      rw [Subsingleton.elim i 0]
      rfl
  have hd : range (OpenGluing.right Φ) ⊆ closure (range (OpenGluing.left Φ)) := by
    rintro _ ⟨b, rfl⟩
    have hcont : Continuous fun s : ℝ => OpenGluing.right Φ (b.1, Manifold.halfLineMk s) :=
      OpenGluing.isOpenEmbedding_right.continuous.comp
        (continuous_const.prodMk Manifold.continuous_halfLineMk)
    have hb : b = (b.1, Manifold.halfLineMk (Manifold.halfLineCoord b.2)) :=
      Prod.ext rfl (Manifold.halfLineCoord_injective
        (by simp))
    rw [hb]
    refine mem_closure_of_tendsto
        (f := fun s : ℝ => OpenGluing.right Φ (b.1, Manifold.halfLineMk s))
      (b := 𝓝[>] Manifold.halfLineCoord b.2) ((hcont.tendsto _).mono_left inf_le_left) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := (Manifold.halfLineCoord_nonneg b.2).trans_lt hs
    rw [OpenGluing.right_of_mem (show (b.1, Manifold.halfLineMk s) ∈ Φ.source from
      show 0 < Manifold.halfLineCoord _ by simp [hs0])]
    exact mem_range_self _
  have : ConnectedSpace (exterior W h) := Subtype.connectedSpace hext
  have hl : IsConnected (range (OpenGluing.left Φ)) :=
    isConnected_range OpenGluing.isOpenEmbedding_left.continuous
  refine connectedSpace_iff_univ.2 ((eq_univ_of_forall fun x => ?_ :
    closure (range (OpenGluing.left Φ)) = univ) ▸ hl.closure)
  obtain ⟨a, rfl⟩ | ⟨b, -, rfl⟩ := OpenGluing.exists_left_or_right x
  · exact subset_closure (mem_range_self a)
  · exact hd (mem_range_self b)

variable {N : Type*}

/-- A map read through the stretching is the map after the stretching. -/
theorem stretchedMap_apply (f : W.carrier → N) (x : (tubeBlowup h).carrier) :
    stretchedMap h f x = f (stretchedMap h id x) := by
  cases x <;> rfl

/-- The stretching sends interior points off the closed unit tube. -/
theorem stretchedMap_notMem_unitTube {x : (tubeBlowup h).carrier}
    (hx : x ∈ (collarModel 2).interior (tubeBlowup h).carrier) :
    stretchedMap h id x ∉ τ 0 '' {p | ‖p.2‖ ≤ 1} := by
  have hinj := (h.isEmbeddedTubeFamily.isOpenEmbedding 0).injective
  obtain ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ := exists_outside_or_right h x
  · rw [stretchedMap_left, pushStretch_of_notMem_range ha]
    exact fun ⟨p, _, hp⟩ => ha ⟨p, hp⟩
  · rw [stretchedMap_right]
    rintro ⟨p, hp, he⟩
    obtain rfl := hinj he
    have hb : 0 < Manifold.halfLineCoord b.2 := by
      refine (Manifold.halfLineCoord_nonneg b.2).lt_of_ne fun hb => ?_
      refine (LinkedBordism.notMem_zeroSections _ hx).1 ⟨b.1, ?_⟩
      show OpenGluing.right _ (b.1, Manifold.shrinkCoord 1 0) = _
      rw [Manifold.shrinkCoord_zero one_pos]
      exact congrArg _ (Prod.ext rfl (Manifold.halfLineCoord_injective (by simp [← hb])))
    have := Manifold.strictMono_stretchedRadius hb
    rw [Manifold.stretchedRadius_zero] at this
    rw [mem_ofPred_eq, norm_stretchPolar_snd] at hp
    exact (not_le.2 this) hp

/-- The closed manifold made of two exteriors of tubes with links: the values of the composite
are the pair values of the union of the stretched links, times a power of `κ` free of the links. -/
theorem exists_isThetaValue_splice {p : ℕ} {a : ℂˣ}
    {W₁ W₂ : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {θ₁ : Fin 1 → Circle × ℂ → W₁.carrier} (h₁ : IsFramedLinkTubes W₁.orientation θ₁)
    {θ₂ : Fin 1 → Circle × ℂ → W₂.carrier} (h₂ : IsFramedLinkTubes W₂.orientation θ₂)
    {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    {f₁ : W₁.carrier → X.carrier} {f₂ : W₂.carrier → X.carrier}
    (hf₁ : ∀ w ∈ coresExterior θ₁, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₁ w)
    (hf₂ : ∀ w ∈ coresExterior θ₂, IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ f₂ w)
    (ho₁ : ∀ w ∈ coresExterior θ₁, PreservesOrientationAt W₁.orientation (-X.orientation) f₁ w)
    (ho₂ : ∀ w ∈ coresExterior θ₂, PreservesOrientationAt W₂.orientation X.orientation f₂ w)
    (hi₁ : InjOn f₁ (coresExterior θ₁)) (hi₂ : InjOn f₂ (coresExterior θ₂))
    (hseam : ∀ p : Circle × ℂ, p.2 ≠ 0 → f₁ (θ₁ 0 p) = f₂ (θ₂ 0 (p.1, (‖p.2‖ ^ 2)⁻¹ • p.2)))
    (hmeet : ∀ a ∈ coresExterior θ₁, ∀ b ∈ coresExterior θ₂, f₁ a = f₂ b → a ∈ range (θ₁ 0))
    (hcover : f₁ '' coresExterior θ₁ ∪ f₂ '' coresExterior θ₂ = univ)
    (l : Submodule ℝ (RealFirstCohomology (tori 1).carrier))
    (hl : IsLagrangian (tori 1).cupForm l) :
    let T : ExtendedSurface := ⟨tori 1, l, hl⟩
    let x : WeightedBordism ExtendedSurface.empty T := ⟨(tubeBlowup h₁).reverse, 0⟩
    let y : WeightedBordism T ExtendedSurface.empty := ⟨tubeBlowup h₂, 0⟩
    ∃ w : ℤ, ∀ L hL L₂ hL₂, ∃ K : FramedLink (𝓡 3) X.carrier,
      K.support = tangentMap (collarModel 2) (𝓡 3) (stretchedMap h₁ f₁) '' L.support ∪
          tangentMap (collarModel 2) (𝓡 3) (stretchedMap h₂ f₂) '' L₂.support ∧
      ∀ v, ((x.withLink L hL).comp (y.withLink L₂ hL₂)).IsThetaValue p a v →
        ∃ u, X.IsPairValue p a K u ∧ v = LinkDiagram.bhmvKappa p a ^ w * u := by
  intro T x y
  obtain ⟨Ψ, hΨo, hΨ₁, hΨ₂⟩ :=
    exists_diffeomorph_blowup_splice h₁ h₂ hf₁ hf₂ ho₁ ho₂ hi₁ hi₂ hseam hmeet hcover
  refine ⟨(x.comp y).weight, fun L hL L₂ hL₂ => ?_⟩
  set Z := (x.withLink L hL).comp (y.withLink L₂ hL₂) with hZ
  let K : FramedLink (𝓡 3) X.carrier := Z.link.mapAt Ψ.injective fun _ _ => Ψ.isLocalDiffeomorph _
  have hKZ : K.support = tangentMap (collarModel 2) (𝓡 3) Ψ '' Z.link.support :=
    FramedLink.support_mapAt ..
  refine ⟨K, ?_, fun v hv => ?_⟩
  · set G := (tubeBlowup h₁).reverse.gluing (tubeBlowup h₂)
    let il : (tubeBlowup h₁).reverse.carrier →
        ((tubeBlowup h₁).reverse.comp (tubeBlowup h₂)).carrier := G.inl
    let ir : (tubeBlowup h₂).carrier →
        ((tubeBlowup h₁).reverse.comp (tubeBlowup h₂)).carrier := G.inr
    refine hKZ.trans ((congrArg (image _) (FramedLink.support_union
      ((x.withLink L hL).linkLeft (y.withLink L₂ hL₂))
      ((x.withLink L hL).linkRight (y.withLink L₂ hL₂))
      ((x.withLink L hL).disjoint_linkLeft_linkRight _))).trans ?_)
    refine (image_union ..).trans (congrArg₂ (· ∪ ·) ?_ ?_)
    · refine ((congrArg (image _) (FramedLink.support_mapAt L G.inl_injective fun i t =>
        G.isLocalDiffeomorphAt_inl (LinkedBordism.notMem_zeroSections _ (hL i t)).2)).trans
          (image_image ..)).trans
        (image_congr fun v hv => ?_)
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (tangentMap_comp_at (L.band i t) (f := il) (g := Ψ) (Ψ.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inl (LinkedBordism.notMem_zeroSections _ (hL i t)).2
          ).mdifferentiableAt (by simp))).symm.trans
        (congrArg (fun φ => tangentMap (collarModel 2) (𝓡 3) φ (L.band i t)) (funext hΨ₁))
    · refine ((congrArg (image _) (FramedLink.support_mapAt L₂ G.inr_injective fun i t =>
        G.isLocalDiffeomorphAt_inr (LinkedBordism.notMem_zeroSections _ (hL₂ i t)).1)).trans
          (image_image ..)).trans
        (image_congr fun v hv => ?_)
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
      exact (tangentMap_comp_at (L₂.band i t) (f := ir) (g := Ψ) (Ψ.mdifferentiable (by simp) _)
        ((G.isLocalDiffeomorphAt_inr (LinkedBordism.notMem_zeroSections _ (hL₂ i t)).1
          ).mdifferentiableAt (by simp))).symm.trans
        (congrArg (fun φ => tangentMap (collarModel 2) (𝓡 3) φ (L₂.band i t)) (funext hΨ₂))
  · refine (LinkedBordism.isThetaValue_iff_of_diffeomorph (φ := Ψ.symm)
      hΨo.symm_diffeomorph (L := K) ?_).1 hv
    refine Eq.symm ((congrArg (image _) hKZ).trans ((image_image ..).trans ?_))
    refine (image_congr fun v _ => ?_).trans (image_id _)
    exact (tangentMap_comp_at v (f := Ψ) (g := Ψ.symm) (Ψ.symm.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)).symm.trans
      ((congrArg (fun φ => tangentMap (collarModel 2) (collarModel 2) φ v)
        (funext Ψ.symm_apply_apply)).trans (congrFun tangentMap_id v))

end Canon.TubeExterior

end
