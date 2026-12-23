import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Tensor
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVector
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Parts
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Reduction of vectors to one connected filling

For an invariant of closed linked bordisms that depends only on classes and multiplies, closed
components of a linked filling are scalars. If the links of one connected filling reach every
connected filling, as surgery along tubes and the surgery axiom give, the vectors of these links
span the space of a connected surface, and the skein module of a handlebody maps onto it.

## Main definitions

* `Canon.bhmvSpace.linkSpan θ H`: the span of the vectors of the links in a filling `H`.

## Main results

* `Canon.bhmvSpace.linkSpan_eq_top`
* `Canon.bhmvSpace.exists_surjective_skeinVector`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace LinkedBordism

/-- Two empty surfaces are diffeomorphic, with their orientations. -/
theorem exists_diffeomorph_of_isEmpty (S T : ExtendedSurface) [IsEmpty S.surface.carrier]
    [IsEmpty T.surface.carrier] :
    ∃ φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier,
      IsOrientationPreserving S.surface.orientation T.surface.orientation φ :=
  ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
     contMDiff_toFun := fun z => isEmptyElim z
     contMDiff_invFun := fun z => isEmptyElim z }, fun z => isEmptyElim z⟩

/-- A filling side by side with the cylinder of an empty surface, glued to a cylinder, is
equivalent to a filling with the same underlying space as the first. -/
theorem exists_isEquivalent_join_cylinder {S P Q : ExtendedSurface}
    (x : LinkedBordism ExtendedSurface.empty P)
    (j : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q.surface.carrier)
    (hj : IsOrientationPreserving ExtendedSurface.empty.surface.orientation
      Q.surface.orientation j)
    (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
      S.surface.orientation e) :
    ∃ x' : LinkedBordism ExtendedSurface.empty S,
      Nonempty (x'.bordism.carrier ≃ₜ x.bordism.carrier) ∧
      ((x.join (cylinder j hj)).comp (cylinder e he)).IsEquivalent x' := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hD : (x.join (cylinder j hj)).IsEquivalent
      (precomp (S' := ExtendedSurface.empty) emptyDouble (fun z => isEmptyElim z)
        (x.sum (cylinder j hj))) :=
    cylinder_comp _ _ (preservesLagrangian_of_isEmpty inferInstance _) _
  refine ⟨_, ⟨?_⟩, (hD.comp (IsEquivalent.refl _)).trans
    (isEquivalent_comp_cylinder (T := P.disjointUnion Q) (T' := S) _ e he)⟩
  exact Homeomorph.sumEmpty x.bordism.carrier
    (ExtendedSurface.empty.surface.carrier × Icc (0 : ℝ) 1)

end LinkedBordism

namespace bhmvSpace

variable (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ) {S : ExtendedSurface}

/-- The span of the vectors of the links in the interior of a weighted filling. -/
def linkSpan (H : WeightedBordism ExtendedSurface.empty S) : Submodule ℂ (bhmvSpace θ S) :=
  Submodule.span ℂ (range fun L : {L : FramedLink (collarModel 2) H.bordism.carrier //
      ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier} =>
    vector θ (H.withLink L.1 L.2))

variable {θ}

/-- Fillings with one underlying linked manifold have proportional vectors, if a change of weight
scales the invariant: the weights may differ. -/
theorem exists_vector_eq_smul_of_diffeomorph
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hweight : ∀ n : ℤ, ∃ c : ℂ, ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ { W with weight := W.weight + n } = c * θ W)
    {x x' : LinkedBordism ExtendedSurface.empty S}
    (φ : x.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ x'.bordism.carrier)
    (hφ : IsOrientationPreserving x.bordism.orientation x'.bordism.orientation φ)
    (hout : ∀ q, φ (x.bordism.outCollar q) = x'.bordism.outCollar q)
    (hs : tangentMap (collarModel 2) (collarModel 2) φ '' x.link.support = x'.link.support) :
    ∃ c : ℂ, vector θ x' = c • vector θ x := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨c, hc⟩ := hweight (x'.weight - x.weight)
  have he : ({ x with weight := x'.weight } : LinkedBordism ExtendedSurface.empty S).IsEquivalent
      x' :=
    LinkedBordism.isEquivalent_of_support_eq rfl φ hφ (fun z => isEmptyElim z)
      (fun _ => Filter.Eventually.of_forall hout) hs
  refine ⟨c, ext_evaluate fun y => ?_⟩
  rw [← vector_congr hθ he, map_smul, evaluate_vector, evaluate_vector, smul_eq_mul, ← hc]
  refine hθ (LinkedBordism.isEquivalent_of_support_eq ?_ (Diffeomorph.refl _ _ _)
    (isOrientationPreserving_id _) (fun _ => .rfl) (fun _ => .rfl) ?_)
  · have key : ∀ k : ℤ, x'.weight + y.weight - k =
        x.weight + y.weight - k + (x'.weight - x.weight) := fun k => by ring
    exact key _
  · exact (image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _)

/-- If a chain of surgeries along tubes leads from one filling to the underlying bordism of a
linked one and the links in a filling reach the fillings surgered from it, then the links in the
first filling reach the linked one. -/
theorem vector_mem_linkSpan_of_reflTransGen
    (haxiom : ∀ (H H' : WeightedBordism ExtendedSurface.empty S) (n : ℕ)
      (τ : Fin n → Circle × ℂ → H.bordism.carrier) (σ : Fin n → Circle × ℂ → H'.bordism.carrier)
      (ψ : H.bordism.carrier → H'.bordism.carrier), H.bordism.IsSurgeryAlong H'.bordism τ σ ψ →
      ConnectedSpace H.bordism.carrier →
      ∀ L hL, vector θ (H'.withLink L hL) ∈ linkSpan θ H)
    (H : WeightedBordism ExtendedSurface.empty S) [ConnectedSpace H.bordism.carrier]
    (x : LinkedBordism ExtendedSurface.empty S)
    (h : Relation.ReflTransGen (fun W W' : Bordism ExtendedSurface.empty.surface S.surface =>
      ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → W.carrier) (σ : Fin n → Circle × ℂ → W'.carrier)
        (ψ : W.carrier → W'.carrier), W.IsSurgeryAlong W' τ σ ψ) H.bordism x.bordism)
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hweight : ∀ n : ℤ, ∃ c : ℂ, ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ { W with weight := W.weight + n } = c * θ W) :
    vector θ x ∈ linkSpan θ H := by
  obtain ⟨⟨W, w⟩, L, hL⟩ := x
  dsimp only at h
  induction h generalizing w with
  | refl =>
    have hL' : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier :=
      fun i t => hL (L.proj_band_mem_image i t)
    obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_diffeomorph hθ hweight (x := H.withLink L hL')
      (x' := ⟨⟨H.bordism, w⟩, L, hL⟩) (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
      (fun _ => rfl) ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _))
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨L, hL'⟩, rfl⟩)
  | @tail B W hHB hBW ih =>
    have hB : ConnectedSpace B.carrier := by
      clear hBW ih
      induction hHB with
      | refl => infer_instance
      | tail _ hBC ih =>
        have := ih
        obtain ⟨_, _, _, _, hs⟩ := hBC
        exact hs.gluing.connectedSpace
    obtain ⟨n, τ, σ, ψ, hs⟩ := hBW
    refine (Submodule.span_le.2 ?_ : linkSpan θ ⟨B, 0⟩ ≤ linkSpan θ H)
      (haxiom ⟨B, 0⟩ ⟨W, w⟩ n τ σ ψ hs hB L fun i t => hL (L.proj_band_mem_image i t))
    rintro _ ⟨⟨L', hL'⟩, rfl⟩
    exact ih 0 L' (LinkedBordism.image_subset_interior (M := ⟨B, 0⟩) hL')

variable (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')
  (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
    θ (W.comp V) = θ W * θ V)

include hθ hmul in
/-- A closed part in front of a filling is a scalar. -/
theorem vector_comp (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (M : LinkedBordism ExtendedSurface.empty S) :
    vector θ (W.comp M) = θ W • vector θ M :=
  ext_evaluate fun y => by
    rw [map_smul, evaluate_vector, evaluate_vector, smul_eq_mul, hθ (W.comp_assoc M y), hmul]

include hθ hmul in
/-- The vector of a filling of an empty surface is a multiple of that of its cylinder. -/
theorem exists_vector_eq_smul_of_isEmpty {Q : ExtendedSurface}
    (j : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q.surface.carrier)
    (hj : IsOrientationPreserving ExtendedSurface.empty.surface.orientation
      Q.surface.orientation j) (x : LinkedBordism ExtendedSurface.empty Q) :
    ∃ c : ℂ, vector θ x = c • vector θ (LinkedBordism.cylinder j hj) := by
  have : IsEmpty Q.surface.carrier :=
    (j.toEquiv.symm.isEmpty_congr).2
      (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier))
  refine ⟨θ (x.comp (LinkedBordism.cylinder j.symm hj.symm_diffeomorph)), ?_⟩
  rw [← vector_comp hθ hmul]
  exact vector_congr hθ (((x.comp_assoc _ _).trans ((LinkedBordism.IsEquivalent.refl x).comp
    ((LinkedBordism.cylinder_comp_cylinder _ _ _ _
        (LinkedBordism.preservesLagrangian_of_isEmpty
          (inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)) _)).trans
      (LinkedBordism.isEquivalent_cylinder_of_isEmpty inferInstance
        (φ' := Diffeomorph.refl (𝓡 2) Q.surface.carrier ∞)
        (hφ' := isOrientationPreserving_id _))))).trans x.comp_cylinder_refl).symm

include hθ hmul in
/-- A filling whose whole boundary lies in one component is a multiple of a connected filling:
the other components are closed. -/
theorem exists_vector_eq_smul_connected (x : LinkedBordism ExtendedSurface.empty S)
    (z₀ : x.bordism.carrier)
    (h : ∀ y, x.bordism.outCollar (y, 0) ∈ connectedComponent z₀) :
    ∃ (c : ℂ) (x₀ : LinkedBordism ExtendedSurface.empty S),
      ConnectedSpace x₀.bordism.carrier ∧ vector θ x = c • vector θ x₀ := by
  have := locallyPathConnectedSpace_of_modelWithCorners (collarModel 2) (N := x.bordism.carrier)
  let U : Opens x.bordism.carrier := ⟨connectedComponent z₀, isOpen_connectedComponent⟩
  let V : Opens x.bordism.carrier :=
    ⟨(connectedComponent z₀)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  obtain ⟨P, Q, x₁, x₂, e, he, ⟨h₁⟩, -, -, hQ, hx⟩ := x.exists_isEquivalent_parts (U := U) (V := V)
    isClosed_connectedComponent isOpen_connectedComponent.isClosed_compl isCompl_compl
  have : IsEmpty Q.surface.carrier := ⟨fun q => hQ q (h _)⟩
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨j, hj⟩ := LinkedBordism.exists_diffeomorph_of_isEmpty ExtendedSurface.empty Q
  obtain ⟨c, hc⟩ := exists_vector_eq_smul_of_isEmpty hθ hmul j hj x₂
  obtain ⟨x₀, ⟨h₀⟩, hx₀⟩ := LinkedBordism.exists_isEquivalent_join_cylinder x₁ j hj e he
  have hU : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  refine ⟨c, x₀, (h₀.trans h₁).symm.surjective.connectedSpace (h₀.trans h₁).symm.continuous, ?_⟩
  rw [vector_congr hθ hx, ← map_vector hθ, ← joinMap_vector hθ, hc, map_smul, map_smul,
    joinMap_vector, map_vector, vector_congr hθ hx₀]

include hθ hmul in
/-- Every vector of a connected surface is a combination of those of the links in one connected
filling, as soon as the vectors of connected linked fillings are. -/
theorem linkSpan_eq_top [ConnectedSpace S.surface.carrier]
    (H : WeightedBordism ExtendedSurface.empty S)
    (hH : ∀ x : LinkedBordism ExtendedSurface.empty S, ConnectedSpace x.bordism.carrier →
      vector θ x ∈ linkSpan θ H) :
    linkSpan θ H = ⊤ := by
  refine eq_top_iff.2 fun v _ => induction_vector v (fun x => ?_) (zero_mem _)
    (fun _ _ => add_mem) fun c _ => Submodule.smul_mem _ c
  obtain ⟨y₀⟩ : Nonempty S.surface.carrier := inferInstance
  obtain ⟨c, x₀, hx₀, hx⟩ := exists_vector_eq_smul_connected hθ hmul x _ fun y =>
    (isPreconnected_range (x.bordism.isOpenEmbedding_outCollar.continuous.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponent ⟨y₀, rfl⟩ ⟨y, rfl⟩
  rw [hx]
  exact Submodule.smul_mem _ c (hH x₀ hx₀)

/-- The skein module of a handlebody maps onto the space of its boundary, given the skein vectors,
surgery along tubes between connected fillings and the surgery axiom. -/
theorem exists_surjective_skeinVector {p : ℕ} {a : ℂˣ}
    (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V)
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (hconn : ∀ (H : WeightedBordism ExtendedSurface.empty S)
      (x : LinkedBordism ExtendedSurface.empty S), ConnectedSpace H.bordism.carrier →
      ConnectedSpace x.bordism.carrier → ConnectedSpace S.surface.carrier →
      vector θ x ∈ linkSpan θ H)
    {g : ℕ} (H : WeightedBordism ExtendedSurface.empty S)
    (hg : IsHandlebody g H.bordism.carrier) :
    ∃ q : SkeinModule (I := collarModel 2) H.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S,
      Surjective q ∧
      ∀ (L : FramedLink (collarModel 2) H.bordism.carrier)
        (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier),
        q (SkeinModule.mk (I := collarModel 2) H.bordism.orientation ℂ a L) =
          vector θ (H.withLink L hL) := by
  obtain ⟨q, hq⟩ := H.exists_skeinVector hval hinv hlin
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hS : ConnectedSpace S.surface.carrier := H.bordism.connectedSpace_of_isHandlebody hg
  refine ⟨q, LinearMap.range_eq_top.1 (eq_top_iff.2 ?_), hq⟩
  rw [← linkSpan_eq_top (fun {W W'} => hinv W W') hmul H
    fun x hx => hconn H x hg.connectedSpace hx hS]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  exact ⟨_, hq L hL⟩

end bhmvSpace

end Canon

end
