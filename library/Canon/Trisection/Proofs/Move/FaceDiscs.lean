/-
Curves of the surface of a trisection bounding discs in a face.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.NeutralNullhomotopic

/-!
# Discs in a face of a trisection

A curve of the surface with a singular disc in a face bounds an embedded one there.  Cut systems
whose curves bound discs in one face are joined by neutral steps, and neutral steps keep this
property, as a face is a handlebody below a middle surface of the sphere.

## Main definitions and results

* `HandleCalculus.HasFaceDisc`.
* `HandleCalculus.HasFaceDisc.boundsFaceDisc`.
* `HandleCalculus.isNeutralChain_of_hasFaceDisc`, `HandleCalculus.hasFaceDisc_of_isNeutralStep`.
-/

open Set Function Metric Topology Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- The curve `γ` of the surface is the rim of a singular disc in the face `c`. -/
def HasFaceDisc (T : Fin 3 → Set M) (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (c : Fin 3)
    (γ : SimpleClosedCurve (𝓡 2) S) : Prop :=
  ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ T (c + 2) ∩ T c) ∧
    ∀ t : ℝ, D (Complex.exp (2 * π * Complex.I * t)) = Φ (γ t, 0)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [IsManifold (𝓡 2) ∞ S] in
/-- The rim of an embedded disc has a singular disc. -/
theorem BoundsFaceDisc.hasFaceDisc {c : Fin 3} {a : Circle → S} (h : BoundsFaceDisc T Φ c a)
    {γ : SimpleClosedCurve (𝓡 2) S} (hγ : ∀ t, γ t = a (Circle.exp (2 * π * t))) :
    HasFaceDisc T Φ c γ := by
  classical
  obtain ⟨F, hF, hFr, -, hFa⟩ := h
  refine ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨z, hz⟩ else Φ (γ 0, 0), ?_,
    fun z hz => ?_, fun t => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (hF.continuous.congr fun z => by
      simp [domRestrict, z.2])
  · simp only [dif_pos hz]
    exact hFr (mem_range_self _)
  · have he : Complex.exp (2 * π * Complex.I * t) = (Circle.exp (2 * π * t) : ℂ) := by
      rw [Circle.coe_exp]
      push_cast
      ring_nf
    have hm : Complex.exp (2 * π * Complex.I * t) ∈ closedBall (0 : ℂ) 1 := by
      rw [he, mem_closedBall_zero_iff, Circle.norm_coe]
    simp only [dif_pos hm]
    rw [hFa _ _ he, hγ]

variable [T2Space M] [T2Space S] [CompactSpace S]

omit [T2Space S] [CompactSpace S] in
/-- A face is read in the side below a middle surface of the sphere. -/
theorem IsTrisection.exists_faceReading (hT : IsTrisection g k T) (h : IsSectorTube T Φ)
    (c : Fin 3) :
    ∃ (H : HeegaardFlow orientedSphereThree) (m : H.MiddleSurface)
      (α : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (θ : orientedSphereThree.carrier → M)
      (G : M → orientedSphereThree.carrier),
      Nonempty (Fin g ≃ H.zeros 1) ∧
      ContinuousOn θ (closure m.lowSide) ∧ InjOn θ (closure m.lowSide) ∧
      MapsTo θ (closure m.lowSide) (T (c + 2) ∩ T c) ∧
      (∀ p, θ (m.collar (p, 0)) = Φ (α p, 0)) ∧
      (∀ y ∈ closure m.lowSide, θ y ∈ T (c + 1) → y ∈ range fun p => m.collar (p, 0)) ∧
      ContinuousOn G (T (c + 2) ∩ T c) ∧ MapsTo G (T (c + 2) ∩ T c) (closure m.lowSide) ∧
      ∀ p, G (Φ (α p, 0)) = m.collar (p, 0) := by
  obtain ⟨u, U, hU, hHU, hu, himm, hui, himg, hufr⟩ := hT.inter c
  obtain ⟨H, m, ⟨f, hf, hinj, hV⟩, e⟩ := Standard.exists_sphereSide g
  obtain ⟨α, θ, hθc, hθi, hθimg, hθC, hθS⟩ :=
    h.exists_faceTransfer hU hHU hu himm hui himg hufr hf hinj m.isSideCollar hV.symm
  have hK : IsCompact (closure m.lowSide) := isClosed_closure.isCompact
  have hm : ∀ p, m.collar (p, 0) ∈ closure m.lowSide := fun p =>
    frontier_subset_closure (m.isSideCollar.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have : Nonempty orientedSphereThree.carrier := ⟨f 0⟩
  refine ⟨H, m, α, θ, invFunOn θ (closure m.lowSide), e, hθc, hθi,
    fun y hy => hθimg ▸ mem_image_of_mem θ hy, hθC, fun y hy h1 => ?_, ?_,
    fun y hy => invFunOn_mem (show y ∈ θ '' closure m.lowSide from hθimg.symm ▸ hy), fun p => ?_⟩
  · have h2 : θ y ∈ T (c + 2) ∩ T c := hθimg ▸ mem_image_of_mem θ hy
    exact (hθS y hy).1 ((mem_iInter_fin_three c).2 ⟨h2.2, h1, h2.1⟩)
  · rw [← hθimg, continuousOn_iff_isClosed]
    intro s hs
    refine ⟨θ '' (s ∩ closure m.lowSide), ((hK.inter_left hs).image_of_continuousOn
      (hθc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, q, hq, rfl⟩
      rw [mem_preimage, hθi.leftInvOn_invFunOn hq] at hy
      exact ⟨⟨q, ⟨hy, hq⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hqs, hq⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hθi.leftInvOn_invFunOn hq], q, hq, rfl⟩
  · rw [← hθC, hθi.leftInvOn_invFunOn (hm p)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space S]
  [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- A singular disc in the face gives a smooth disc in the side that reads it. -/
theorem HasFaceDisc.boundsSmoothDiscIn {c : Fin 3} {γ : SimpleClosedCurve (𝓡 2) S}
    {H : HeegaardFlow orientedSphereThree} (m : H.MiddleSurface)
    {α : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {G : M → orientedSphereThree.carrier}
    (hG : ContinuousOn G (T (c + 2) ∩ T c))
    (hGm : MapsTo G (T (c + 2) ∩ T c) (closure m.lowSide))
    (hGe : ∀ p, G (Φ (α p, 0)) = m.collar (p, 0)) (hγ : HasFaceDisc T Φ c γ) :
    BoundsSmoothDiscIn m.lowSide
      ((fun p => m.collar (p, 0)) '' (γ.mapDiffeomorph α.symm).range) := by
  obtain ⟨D, hD, hDm, hDt⟩ := hγ
  refine m.isSideCollar.boundsSmoothDiscIn_of_singularDisc m.surface.orientation
    (γ.mapDiffeomorph α.symm) (D := G ∘ D) (hG.comp hD hDm) (fun z hz => hGm (hDm z hz))
    fun t => ?_
  show G (D _) = m.collar (α.symm (γ t), 0)
  rw [hDt, ← hGe, α.apply_symm_apply]

omit [T2Space S] [CompactSpace S] in
/-- A curve with a singular disc in a face bounds an embedded one. -/
theorem HasFaceDisc.boundsFaceDisc (hT : IsTrisection g k T) (h : IsSectorTube T Φ) {c : Fin 3}
    {γ : SimpleClosedCurve (𝓡 2) S} (hγ : HasFaceDisc T Φ c γ) {a : Circle → S}
    (hac : Continuous a) (hai : Injective a) (har : range a = γ.range) :
    BoundsFaceDisc T Φ c a := by
  obtain ⟨H, m, α, θ, G, -, hθc, hθi, hθm, hθC, hθS, hG, hGm, hGe⟩ := hT.exists_faceReading h c
  have hC := m.isSideCollar
  obtain ⟨d, hd, -, hdi, hrim, hin⟩ := hγ.boundsSmoothDiscIn m hG hGm hGe
  have hmem : MapsTo d (closedBall 0 1) (closure m.lowSide) := fun w hw => by
    rcases (mem_closedBall.1 hw).lt_or_eq with h1 | h1
    · exact subset_closure (hin (mem_image_of_mem d (mem_ball.2 h1)))
    · obtain ⟨p, -, hp⟩ := hrim.subset (mem_image_of_mem d (mem_sphere.2 h1))
      exact hp ▸ frontier_subset_closure (hC.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have hb : range (fun t => Φ (a t, 0)) = (θ ∘ d) '' sphere 0 1 := by
    rw [image_comp, hrim, SimpleClosedCurve.range_mapDiffeomorph, image_image, image_image, ← har,
      ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show Φ (a t, 0) = θ (m.collar (α.symm (a t), 0))
    rw [hθC, α.apply_symm_apply]
  obtain ⟨F, hF, hFr, hFb, hFa⟩ := exists_embedding_eqOn_circle
    (hθc.comp hd.continuous.continuousOn hmem)
    (fun p hp q hq e' => hdi hp hq (hθi (hmem hp) (hmem hq) e'))
    (h.isOpenEmbedding.continuous.comp (hac.prodMk continuous_const))
    (fun p q e' => hai (congrArg Prod.fst (h.isOpenEmbedding.injective e'))) hb
  have hsub : range F ⊆ T (c + 2) ∩ T c := by
    rw [hFr, image_comp]
    exact (image_mono hmem.image_subset).trans hθm.image_subset
  refine ⟨F, hF, hsub, fun w => ⟨fun h1 => ?_, fun hw => ?_⟩, hFa⟩
  · obtain ⟨y, hy, hyw⟩ := hFr.le (mem_range_self w)
    rw [← hFb w, ← hyw]
    show _ ∈ range fun t => Φ (a t, 0)
    rw [hb]
    refine mem_image_of_mem _ ?_
    rcases (mem_closedBall.1 hy).lt_or_eq with h2 | h2
    · obtain ⟨p, hp⟩ := hθS _ (hmem hy) (by
        show θ (d y) ∈ _
        rw [show θ (d y) = F w from hyw]
        exact h1)
      exact absurd ((hC.mem_iff p 0).1 (show m.collar (p, 0) ∈ m.lowSide from
        (show m.collar (p, 0) = d y from hp) ▸ hin (mem_image_of_mem d (mem_ball.2 h2))))
        (lt_irrefl _)
    · exact mem_sphere.2 h2
  · obtain ⟨t, ht⟩ := (hFb w).2 hw
    rw [← ht]
    exact mem_iInter.1 (h.iInter_eq.ge ⟨(a t, 0), ⟨mem_univ _, rfl⟩, rfl⟩) (c + 1)

omit [T2Space S] [CompactSpace S] in
/-- Systems whose curves bound discs in one face are joined by neutral steps. -/
theorem isNeutralChain_of_hasFaceDisc (hT : IsTrisection g k T) (h : IsSectorTube T Φ) {c : Fin 3}
    (x y : CutVertex g S) (hx : ∀ i, HasFaceDisc T Φ c (x.curve i))
    (hy : ∀ i, HasFaceDisc T Φ c (y.curve i)) : x.IsNeutralChain y := by
  obtain ⟨H, m, α, θ, G, ⟨e⟩, -, -, -, -, -, hG, hGm, hGe⟩ := hT.exists_faceReading h c
  have hchain := (m.isNeutralChain_of_boundsSmoothDiscIn e (x.map α.symm) (y.map α.symm)
    (fun i => (hx i).boundsSmoothDiscIn m hG hGm hGe)
    (fun i => (hy i).boundsSmoothDiscIn m hG hGm hGe)).map α
  have hback : ∀ v : CutVertex g S, ((v.map α.symm).map α).IsNeutralChain v := fun v =>
    .of_range_eq fun i => by
      simp only [CutVertex.range_map_curve, image_image, Diffeomorph.apply_symm_apply, image_id']
  exact ((hback x).symm.trans hchain).trans (hback y)

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Neutral steps keep the discs in a face. -/
theorem hasFaceDisc_of_isNeutralStep [ConnectedSpace S] (o : ManifoldOrientation (𝓡 2) S)
    (h : IsSectorTube T Φ) {c : Fin 3} {x y : CutVertex g S} (hxy : x.IsNeutralStep y)
    (hx : ∀ i, HasFaceDisc T Φ c (x.curve i)) (j : Fin g) : HasFaceDisc T Φ c (y.curve j) := by
  let Sc : ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  have : ConnectedSpace Sc.carrier := ‹ConnectedSpace S›
  refine CutVertex.IsNeutralStep.exists_disc (S := Sc) (f := fun p : S => Φ (p, 0)) hxy
    (h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)) (fun p => ?_) hx j
  have hp := fun d => mem_iInter.1 (h.iInter_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩) d
  exact ⟨hp (c + 2), hp c⟩

end HandleCalculus

end
