import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.BallPush
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Span
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Values
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values

/-!
# One connected filling of two surfaces spans

The vectors of a connected surface are spanned by balls followed by connected bordisms from the
sphere. Two such fillings side by side are a multiple of the neck followed by the two bordisms,
which is connected, so the links in any one connected filling of two connected surfaces span the
space of their disjoint union.

## Main results

* `Canon.Neck.span_vector_ball_comp_eq_top`
* `Canon.Neck.linkSpan_disjointUnion_eq_top`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- The ball followed by a connected bordism from the sphere is connected. -/
theorem connectedSpace_ball_comp {P : ClosedOrientedManifold 2} (X : Bordism sphere₂ P)
    [ConnectedSpace X.carrier] : ConnectedSpace (BallArc.bordism.comp X).carrier := by
  have := connectedSpace_ball
  set G := BallArc.bordism.gluing X
  let y : UnitSphere 2 := RadialCollar.direction 0
  show ConnectedSpace G.Space
  rw [connectedSpace_iff_univ, show (univ : Set G.Space) = range G.inl ∪ range G.inr from
    (eq_univ_of_forall fun q => by
      rcases G.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
      exacts [.inl ⟨b, rfl⟩, .inr ⟨b, rfl⟩]).symm]
  exact (isConnected_range G.continuous_inl).union
    ⟨_, ⟨G.collar₁ (y, 0), rfl⟩, G.collar₂ (y, 0), (G.inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩).symm⟩
    (isConnected_range G.continuous_inr)

/-- The space of a connected surface is spanned by the balls followed by connected linked
bordisms from the sphere. -/
theorem span_vector_ball_comp_eq_top (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (P : ExtendedSurface)
    [ConnectedSpace P.surface.carrier] :
    Submodule.span ℂ {u | ∃ M : LinkedBordism sphere P, ConnectedSpace M.bordism.carrier ∧
      u = bhmvSpace.vector θ (ballFilling.comp M)} = ⊤ := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  obtain ⟨X, hX⟩ := exists_bordism_sphere_of_connected P.surface
  let H : WeightedBordism ExtendedSurface.empty P :=
    ballFilling.toWeightedBordism.comp (⟨X, 0⟩ : WeightedBordism sphere P)
  have : ConnectedSpace H.bordism.carrier := connectedSpace_ball_comp X
  refine top_le_iff.1 ((bhmvSpace.span_vector_avoiding_eq_top hp ha hθ H
    (ballCentre X)).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨L, hL, hL0, rfl⟩
  refine Submodule.subset_span ?_
  let z₀ : H.bordism.carrier := ballCentre X
  have hnot : z₀ ∉ L.image := fun h => by
    obtain ⟨i, t, e⟩ := FramedLink.mem_image.1 h
    exact hL0 i t e
  have hcpt : IsCompact L.image := L.isCompact_image
  obtain ⟨Φ, hΦo, hΦb, hΦL⟩ := exists_diffeomorph_off_ball X hcpt hnot
  set L₁ : FramedLink (collarModel 2) H.bordism.carrier :=
    L.mapAt Φ.injective fun _ _ => Φ.isLocalDiffeomorph _
  have hL₁ : ∀ i t, (L₁.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier := fun i t =>
    ((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hL i t)
  have e₁ : (H.withLink L hL).IsEquivalent (H.withLink L₁ hL₁) := by
    refine ⟨rfl, Φ, hΦo, fun x => isEmptyElim x, fun y => ?_,
      FramedLink.isIsotopic_of_support_eq rfl⟩
    exact (hΦb _ (H.bordism.boundary_eq.ge (Or.inr ⟨(y, 0), rfl, rfl⟩))).comp_tendsto
      H.bordism.isOpenEmbedding_outCollar.continuous.continuousAt
  set G := BallArc.bordism.gluing X
  let f : X.carrier → H.bordism.carrier := G.inr
  obtain ⟨K, hKi, hK⟩ := L₁.exists_lift_of_injective (f := f) G.inr_injective
    ((collarModel 2).isOpen_interior (n := ∞) (by simp))
    (fun w hw => LinkedBordism.isLocalDiffeomorphAt_inr BallArc.bordism X hw)
    (by
      intro z hz
      have hzi := LinkedBordism.image_subset_interior (M := H) hL₁ hz
      obtain ⟨w, hw, rfl⟩ := hΦL ((FramedLink.image_mapAt (N := H.bordism.carrier) L _ _).subset hz)
      exact ⟨w, ((G.isLocalDiffeomorphAt_inr hw).isInteriorPoint_iff (by simp)).2 hzi, rfl⟩)
  have hK' : ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior X.carrier := fun i t =>
    hKi (K.proj_band_mem_image i t)
  refine ⟨(⟨X, 0⟩ : WeightedBordism sphere P).withLink K hK', hX,
    bhmvSpace.vector_congr hinv (e₁.trans (LinkedBordism.IsEquivalent.symm ?_))⟩
  refine LinkedBordism.isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _)
    (isOrientationPreserving_id _) (fun _ => .rfl) (fun _ => .rfl) ?_
  refine ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _)).trans ?_
  refine (LinkedBordism.support_comp ballFilling
    ((⟨X, 0⟩ : WeightedBordism sphere P).withLink K hK')).trans ?_
  rw [show ballFilling.link.support = ∅ from support_link_ballFilling, image_empty, empty_union]
  exact hK

/-- The links in one connected filling of two connected surfaces span the space of their
disjoint union. -/
theorem linkSpan_disjointUnion_eq_top (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {P Q : ExtendedSurface}
    [ConnectedSpace P.surface.carrier] [ConnectedSpace Q.surface.carrier]
    (H : WeightedBordism ExtendedSurface.empty (P.disjointUnion Q))
    [ConnectedSpace H.bordism.carrier] : bhmvSpace.linkSpan θ H = ⊤ := by
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K) :=
    fun A _ => (A.exists_pairFunctional hp ha).imp fun _ h => h.1
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (x y : ℂ),
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ⟩ := hlin A hA
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  have hinv : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W' := fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V := fun W V => huniq _ _ _ (hθ _) ((hθ W).comp hκ (hθ V))
  have hweight : ∀ k : ℤ, ∃ c : ℂ,
      ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        θ { W with weight := W.weight + k } = c * θ W := fun k =>
    ⟨_, fun W => huniq _ _ _ (hθ _) ((hθ W).add_weight hκ k)⟩
  have hconn : ∀ (S : ExtendedSurface) (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → Nonempty S.surface.carrier →
      bhmvSpace.vector θ x ∈ bhmvSpace.linkSpan θ H := fun S H x hH hx hS =>
    bhmvSpace.vector_mem_linkSpan_of_reflTransGen (fun H H' n τ σ ψ h _ L hL =>
      WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL) H x
      (Bordism.reflTransGen_isSurgeryAlong _ _) hinv hweight
  obtain ⟨c, hc⟩ := exists_vector_shellFilling hp ha hθ hlin hconn
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have h := thetaValue_shell_double hp ha hθ huniq
    rw [← bhmvSpace.evaluate_vector (θ := θ) shellFilling.reverse shellFilling, hc, map_zero] at h
    exact zero_ne_one h
  have hne : Nonempty (P.disjointUnion Q).surface.carrier :=
    (inferInstance : Nonempty P.surface.carrier).map Sum.inl
  have hjoin : ∀ (v : bhmvSpace θ P) (w : bhmvSpace θ Q),
      bhmvSpace.joinMap hinv P Q v w ∈ bhmvSpace.linkSpan θ H := by
    intro v w
    induction (span_vector_ball_comp_eq_top hp ha hθ P).ge (Submodule.mem_top (x := v))
      using Submodule.span_induction with
    | zero => simp
    | add v v' _ _ h h' => rw [map_add, LinearMap.add_apply]; exact add_mem h h'
    | smul r v _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h
    | mem v hv =>
      obtain ⟨M, hM, rfl⟩ := hv
      induction (span_vector_ball_comp_eq_top hp ha hθ Q).ge (Submodule.mem_top (x := w))
        using Submodule.span_induction with
      | zero => simp
      | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
      | smul r w _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
      | mem w hw =>
        obtain ⟨N, hN, rfl⟩ := hw
        have := connectedSpace_shell
        have : Nonempty sphere₂.carrier := ⟨RadialCollar.direction 0⟩
        rw [bhmvSpace.joinMap_vector,
          bhmvSpace.vector_congr hinv (LinkedBordism.join_comp_sum _ _ M N).symm,
          ← bhmvSpace.map_vector hinv,
          ← (inv_smul_eq_iff₀ hc0).2 hc, map_smul, bhmvSpace.map_vector]
        exact Submodule.smul_mem _ _ (hconn _ H _ inferInstance
          (connectedSpace_comp_sum shell M.bordism N.bordism) hne)
  refine top_le_iff.1 ((bhmvSpace.linkSpan_sup_joinSpan_eq_top hinv hweight hmul H
    fun x hx => hconn _ H x inferInstance hx hne).ge.trans (sup_le le_rfl (Submodule.span_le.2 ?_)))
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have h := hjoin (bhmvSpace.vector θ x) (bhmvSpace.vector θ y)
  rwa [bhmvSpace.joinMap_vector] at h

end Canon.Neck

end
