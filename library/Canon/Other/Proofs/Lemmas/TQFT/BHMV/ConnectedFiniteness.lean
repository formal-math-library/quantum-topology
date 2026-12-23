import Canon.Other.Proofs.Lemmas.Manifold.Glue.Connected
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Form
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPairFinite

/-!
# Finiteness of the space of a connected surface

The two sides of a standard pair of a connected surface are connected, as the sphere is. So if
the links of any connected filling span the space of the surface, those of the complement do and,
through the sesquilinear form, those of the handlebodies separate the vectors: the space is
finite-dimensional.

## Main results

* `Canon.StandardPair.connectedSpace_complement`, `connectedSpace_handlebodies`;
* `Canon.bhmvSpace.finite_of_connected`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace StandardPair

variable {S : ClosedOrientedManifold 2} {genera : List ℕ} {p₀ : standardHandlebodyUnion genera}
  {c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
    (standardHandlebodyOrientation genera) c) (hp₀ : p₀ ∉ range c)

/-- The composite of a standard pair is connected. -/
theorem connectedSpace_comp :
    ConnectedSpace ((complement hc hp₀).comp (handlebodies (p₀ := p₀) hc)).carrier := by
  obtain ⟨Ψ, -, -⟩ := exists_diffeomorph_sphere hc hp₀
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one)
  exact Ψ.symm.surjective.connectedSpace Ψ.symm.continuous

/-- The complement in a standard pair of a connected surface is connected. -/
theorem connectedSpace_complement [ConnectedSpace S.carrier] :
    ConnectedSpace (complement hc hp₀).carrier :=
  have : ConnectedSpace ((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).Space :=
    connectedSpace_comp hc hp₀
  ((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).connectedSpace_left

include hp₀ in
/-- The handlebodies in a standard pair of a connected surface are connected. -/
theorem connectedSpace_handlebodies [ConnectedSpace S.carrier] :
    ConnectedSpace (handlebodies (p₀ := p₀) hc).carrier :=
  have : ConnectedSpace ((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).Space :=
    connectedSpace_comp hc hp₀
  ((complement hc hp₀).gluing (handlebodies (p₀ := p₀) hc)).connectedSpace_right

end StandardPair

/-- If the vectors of the links of any connected filling of a connected surface span its space,
then at a primitive root of order `2p` the space of every connected surface is
finite-dimensional. -/
theorem bhmvSpace.finite_of_connected {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K))
    (hconj : ∀ W, θ W.reverse = conj (θ W))
    (hred : ∀ S : ExtendedSurface, ConnectedSpace S.surface.carrier →
      ∀ H : WeightedBordism ExtendedSurface.empty S, ConnectedSpace H.bordism.carrier →
        bhmvSpace.linkSpan θ H = ⊤)
    (S : ExtendedSurface) [ConnectedSpace S.surface.carrier] :
    Module.Finite ℂ (bhmvSpace θ S) := by
  obtain ⟨genera, c, p₀, hc, hp₀⟩ := StandardPair.exists_collar S.surface
  have ha' : IsPrimitiveRoot a (2 * p) := IsPrimitiveRoot.coe_units_iff.1 ha
  have := BHMVPlanar.finite_bhmvStateSpace (K := ℂ)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, ha'.pow_eq_one⟩)
    (ha'.pow_ne_one_of_pos_of_lt (by omega) (by omega)) genera
  refine StandardPair.finite_bhmvSpace hc hp₀ hθ hlin 0 0 ?_ fun v hv => ?_
  · refine top_le_iff.1 ((hred S ‹_› (StandardPair.fillingPair hc hp₀ 0)
      (StandardPair.connectedSpace_complement hc hp₀)).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨⟨L, hL⟩, rfl⟩
    let z₀ : (StandardPair.fillingPair hc hp₀ 0).bordism.carrier :=
      (⟨0, Or.inl rfl⟩ : ((StandardPair.reverseDomain (p₀ := p₀) hc).outside
        (StandardPair.zero_mem_carrier hc hp₀) (StandardPair.zero_notMem_range hc hp₀)).carrier)
    obtain ⟨L', hiso, hL', hd⟩ := Skein.exists_isotopic_disjoint (I := collarModel 2)
      (M := (StandardPair.fillingPair hc hp₀ 0).bordism.carrier)
      (by simp) L (k := fun (_ : Unit) (_ : ℝ) => z₀) (fun _ => contMDiff_const) (fun _ _ => rfl)
      ((collarModel 2).isOpen_interior (n := ∞)
        (M := (StandardPair.fillingPair hc hp₀ 0).bordism.carrier) (by simp))
      ((StandardPair.fillingPair hc hp₀ 0).withLink L hL).link_subset_interior
    refine Submodule.subset_span ⟨L', fun i t => hL' (L'.proj_band_mem_image i t), fun i t h => ?_,
      bhmvSpace.vector_congr (fun h => hinv _ _ h)
        (WeightedBordism.isEquivalent_withLink _ hiso _ _)⟩
    refine disjoint_left.1 (hd ()) (L'.proj_band_mem_image i t) ⟨0, ?_⟩
    exact Subtype.ext h.symm
  · obtain ⟨B, hB⟩ := bhmvSpace.exists_form (S := S) (fun h => hinv _ _ h) hconj
    have hcongr : ∀ {y y' : LinkedBordism S ExtendedSurface.empty}, y.IsEquivalent y' →
        ∀ u, bhmvSpace.evaluate θ y u = bhmvSpace.evaluate θ y' u := fun {y y'} h u => by
      induction u using bhmvSpace.induction_vector with
      | h x => simpa using hinv _ _ (.comp (.refl x) h)
      | zero => simp
      | add u u' h h' => simp only [map_add, h, h']
      | smul r u h => simp only [map_smul, h]
    refine bhmvSpace.ext_evaluate fun y => ?_
    have he : ∀ z : LinkedBordism ExtendedSurface.empty S, ∀ u,
        B u (bhmvSpace.vector θ z) = bhmvSpace.evaluate θ z.reverse u := fun z u => by
      induction u using bhmvSpace.induction_vector with
      | h x => rw [hB, bhmvSpace.evaluate_vector]
      | zero => simp
      | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | smul r u h => simp only [map_smul, LinearMap.smul_apply, h]
    have hy : B v (bhmvSpace.vector θ y.reverse) = 0 := by
      refine LinearMap.congr_fun (f := B v) (g := 0) (LinearMap.ext_on (hred S ‹_›
        (StandardPair.testPair (p₀ := p₀) hc 0).reverse
        (StandardPair.connectedSpace_handlebodies hc hp₀)) ?_) _
      rintro _ ⟨⟨K, hK⟩, rfl⟩
      rw [LinearMap.zero_apply, he]
      exact (hcongr (LinkedBordism.reverse_reverse
        ((StandardPair.testPair (p₀ := p₀) hc 0).withLink K hK)) v).trans (hv K hK)
    rwa [map_zero, hcongr (LinkedBordism.reverse_reverse y).symm, ← he]

end Canon

end
