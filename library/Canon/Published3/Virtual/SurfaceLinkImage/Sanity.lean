/-
Tests of images and isomorphisms of links in thickened surfaces.
-/
import Canon.Published3.Virtual.SurfaceLinkImage
import Canon.Virtual.StableEquivalence.Sanity
import Canon.Lemmas.Links3.Virtual.CrossingSign
import Canon.Lemmas.Links3.Virtual.ReparametrizationOfCarrier
import Canon.Lemmas.Links3.Virtual.SurfaceImages

/-!
# Tests for images of links in thickened surfaces

* An image is given by a renumbering and changes of parameter, and images compose.
* Isomorphism is an equivalence relation, for oriented and for unoriented links.
* For unoriented links it means that `f × id` carries the one subset onto the other.
* Isomorphic oriented links give one oriented virtual link.
* The directions of the components, the levels of the link and the orientation of the surface
  count.
-/

noncomputable section

namespace Published3.SurfaceLink

open scoped Manifold ContDiff
open Virtual.Witnesses
open Virtual.SurfaceLink (IsProductIsomorphic OrientedStablyEquivalent)

variable {P Q R : Virtual.SurfaceLink}

/-- The link of `Q` is the image of the link of `P` exactly when each of its components is a
component of the link of `P`, with a change of parameter in the same direction, followed by
`f × id`. -/
theorem isImageUnder_iff {f : P.S → Q.S} : IsImageUnder P Q f ↔
    ∃ (σ : Fin Q.n ≃ Fin P.n) (θ : Fin Q.n → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (θ i) ∧
      (∀ t, 0 < deriv (θ i) t) ∧ (∀ t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
      ∀ t, Q.link i t = (f (P.link (σ i) (θ i t)).1, (P.link (σ i) (θ i t)).2) := by
  constructor
  · rintro ⟨L, e, hL, σ, θ, hθ⟩
    exact ⟨σ.trans e, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => by
      rw [(hθ i).2.2.2, hL]; rfl⟩⟩
  · rintro ⟨σ, θ, hθ⟩
    choose ψ hψ using fun i => Knot.exists_inverse_reparam (hθ i).1 (hθ i).2.1 (hθ i).2.2.1
    refine ⟨Q.link.reparam ψ (fun i => (hψ i).1) (fun i => (hψ i).2.1) (fun i => (hψ i).2.2.1), σ,
      fun i t => ?_, 1, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩
    · rw [Knot.Link.reparam_apply, (hθ i).2.2.2, (hψ i).2.2.2.1]
    · rw [Knot.Link.reparam_apply]
      exact congrArg (Q.link i) ((hψ i).2.2.2.2 t).symm

/-- The map `f × id` carries a link onto its image. -/
theorem IsImageUnder.image_carrier {f : P.S → Q.S} (h : IsImageUnder P Q f) :
    (fun p : P.S × unitInterval => (f p.1, p.2)) '' P.link.carrier = Q.link.carrier := by
  obtain ⟨L, e, hL, hr⟩ := h
  rw [hr.carrier_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hy
    exact Knot.Link.mem_carrier.2 ⟨e.symm i, t, by rw [hL, e.apply_symm_apply]⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    exact ⟨_, Knot.Link.apply_mem_carrier P.link (e i) t, (hL i t).symm⟩

/-- A link and its image have the same number of components. -/
theorem IsImageUnder.n_eq {f : P.S → Q.S} (h : IsImageUnder P Q f) : P.n = Q.n := by
  obtain ⟨-, e, -⟩ := h
  simpa using (Fintype.card_congr e).symm

/-- A link is its own image under the identity. -/
theorem isImageUnder_id (P : Virtual.SurfaceLink) : IsImageUnder P P id :=
  ⟨P.link, Equiv.refl _, fun _ _ => rfl, .refl _⟩

/-- Images compose. -/
theorem IsImageUnder.comp {f : P.S → Q.S} {g : Q.S → R.S} (hg : IsImageUnder Q R g)
    (hf : IsImageUnder P Q f) : IsImageUnder P R (g ∘ f) := by
  obtain ⟨σ, θ, hθ⟩ := isImageUnder_iff.1 hf
  obtain ⟨τ, η, hη⟩ := isImageUnder_iff.1 hg
  refine isImageUnder_iff.2 ⟨τ.trans σ, fun i => θ (τ i) ∘ η i, fun i =>
    ⟨(hθ _).1.comp (hη i).1, fun t => ?_, fun t => ?_, fun t => ?_⟩⟩
  · rw [deriv_comp t ((hθ _).1.differentiable (by simp) _) ((hη i).1.differentiable (by simp) _)]
    exact mul_pos ((hθ _).2.1 _) ((hη i).2.1 t)
  · simp only [Function.comp_apply, (hη i).2.2.1, (hθ _).2.2.1]
  · rw [(hη i).2.2.2, (hθ _).2.2.2]
    rfl

/-- The image under a bijection gives the link back under the inverse. -/
theorem IsImageUnder.symm (f : P.S ≃ Q.S) (h : IsImageUnder P Q f) : IsImageUnder Q P f.symm := by
  obtain ⟨σ, θ, hθ⟩ := isImageUnder_iff.1 h
  choose ψ hψ using fun i => Knot.exists_inverse_reparam (hθ i).1 (hθ i).2.1 (hθ i).2.2.1
  refine isImageUnder_iff.2 ⟨σ.symm, fun i => ψ (σ.symm i), fun i =>
    ⟨(hψ _).1, (hψ _).2.1, (hψ _).2.2.1, fun t => ?_⟩⟩
  rw [(hθ _).2.2.2, (hψ _).2.2.2.1, f.symm_apply_apply, σ.apply_symm_apply]

/-! ### Isomorphism of oriented links -/

/-- A diffeomorphism of product form that matches the parametrized links is an isomorphism. -/
theorem isIsomorphic_of_isProductIsomorphic (h : IsProductIsomorphic P Q) : IsIsomorphic P Q := by
  obtain ⟨f, hn, hf, hl⟩ := h
  exact ⟨f, hf, Q.link, finCongr hn.symm, fun i t => hl (Fin.cast hn.symm i) t, .refl _⟩

/-- Every oriented link is isomorphic to itself. -/
theorem IsIsomorphic.refl (P : Virtual.SurfaceLink) : IsIsomorphic P P :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, isImageUnder_id P⟩

/-- Isomorphism of oriented links is symmetric. -/
theorem IsIsomorphic.symm (h : IsIsomorphic P Q) : IsIsomorphic Q P := by
  obtain ⟨f, hf, hl⟩ := h
  exact ⟨f.symm, hf.diffeomorph_symm, hl.symm f.toEquiv⟩

/-- Isomorphism of oriented links is transitive. -/
theorem IsIsomorphic.trans (h : IsIsomorphic P Q) (h' : IsIsomorphic Q R) : IsIsomorphic P R := by
  obtain ⟨f, hf, hl⟩ := h
  obtain ⟨g, hg, hl'⟩ := h'
  exact ⟨f.trans g, hf.diffeomorph_trans hg, hl'.comp hl⟩

/-- Isomorphic oriented links in thickened surfaces give one oriented virtual link: they are
stably equivalent. -/
theorem IsIsomorphic.orientedStablyEquivalent (h : IsIsomorphic P Q) :
    OrientedStablyEquivalent P Q := by
  obtain ⟨f, hf, L, e, hL, hr⟩ := h
  exact orientedStablyEquivalent_of_map f hf e hL hr

/-! ### Isomorphism of unoriented links -/

/-- As unoriented links, two links are isomorphic exactly when `f × id` carries the one subset of
the thickened surfaces onto the other, for an orientation-preserving diffeomorphism `f`. -/
theorem isIsomorphicUnoriented_iff : IsIsomorphicUnoriented P Q ↔
    ∃ f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S, P.orientation.Preserves Q.orientation f ∧
      (fun p : P.S × unitInterval => (f p.1, p.2)) '' P.link.carrier = Q.link.carrier := by
  constructor
  · rintro ⟨ε, f, hf, hl⟩
    exact ⟨f, hf, (congrArg _ (Knot.Link.carrier_reorient P.link ε).symm).trans hl.image_carrier⟩
  · rintro ⟨f, hf, hl⟩
    let F := f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
    have hc : (P.link.mapDiffeo F).carrier = Q.link.carrier := by
      rw [← hl]
      exact Knot.Link.carrier_map _ _ _ _ _
    have hn : P.n = Q.n := Knot.Link.eq_of_carrier_eq _ _ hc
    let L := (P.link.mapDiffeo F).sublink (finCongr hn.symm).toEmbedding
    have hLc : L.carrier = Q.link.carrier := by
      rw [← hc]
      ext x
      simp only [Knot.Link.mem_carrier]
      constructor
      · rintro ⟨i, t, h⟩
        exact ⟨Fin.cast hn.symm i, t, h⟩
      · rintro ⟨i, t, h⟩
        exact ⟨Fin.cast hn i, t, h⟩
    obtain ⟨ε, hε⟩ := exists_reorient_isReparametrization_of_carrier_eq L Q.link hLc
    exact ⟨fun i => ε (Fin.cast hn i), f, hf, L.reorient ε, finCongr hn.symm, fun _ _ => rfl, hε⟩

/-- Isomorphic oriented links are isomorphic as unoriented links. -/
theorem IsIsomorphic.isIsomorphicUnoriented (h : IsIsomorphic P Q) :
    IsIsomorphicUnoriented P Q := by
  obtain ⟨f, hf, hl⟩ := h
  exact isIsomorphicUnoriented_iff.2 ⟨f, hf, hl.image_carrier⟩

/-- Isomorphism of unoriented links is symmetric. -/
theorem IsIsomorphicUnoriented.symm (h : IsIsomorphicUnoriented P Q) :
    IsIsomorphicUnoriented Q P := by
  obtain ⟨f, hf, hl⟩ := isIsomorphicUnoriented_iff.1 h
  refine isIsomorphicUnoriented_iff.2 ⟨f.symm, hf.diffeomorph_symm, ?_⟩
  rw [← hl, Set.image_image]
  simp

/-- Isomorphism of unoriented links is transitive. -/
theorem IsIsomorphicUnoriented.trans (h : IsIsomorphicUnoriented P Q)
    (h' : IsIsomorphicUnoriented Q R) : IsIsomorphicUnoriented P R := by
  obtain ⟨f, hf, hl⟩ := isIsomorphicUnoriented_iff.1 h
  obtain ⟨g, hg, hl'⟩ := isIsomorphicUnoriented_iff.1 h'
  refine isIsomorphicUnoriented_iff.2 ⟨f.trans g, hf.diffeomorph_trans hg, ?_⟩
  rw [← hl', ← hl, Set.image_image]
  rfl

/-- Links which are isomorphic as unoriented links are isomorphic pairs in the wider sense, where
the diffeomorphism of the thickened surfaces need not be a product. -/
theorem IsIsomorphicUnoriented.isIsomorphic (h : IsIsomorphicUnoriented P Q) :
    Virtual.SurfaceLink.IsIsomorphic P Q := by
  obtain ⟨f, hf, hl⟩ := isIsomorphicUnoriented_iff.1 h
  exact ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞),
    hf.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) (f.mdifferentiable (by simp))
      mdifferentiable_id, fun _ => Iff.rfl, hl⟩

/-! ### Examples -/

/-- The directions of the components count: two parallel circles over the longitude of the torus
are the same unoriented link with one of them run backwards, but another oriented link. -/
theorem isIsomorphicUnoriented_twoMeridiansPair_reversed :
    IsIsomorphicUnoriented twoMeridiansPair twoMeridiansPairReversed ∧
      ¬ IsIsomorphic twoMeridiansPair twoMeridiansPairReversed :=
  ⟨isIsomorphicUnoriented_iff.2 ⟨Diffeomorph.refl _ _ _,
    Manifold.Orientation.preserves_diffeomorph_refl _,
    (Set.image_id _).trans carrier_twoMeridiansPairReversed.symm⟩,
    fun h => not_orientedStablyEquivalent_twoMeridiansPair_reversed h.orientedStablyEquivalent⟩

/-- The levels of the link count: two circles of the sphere at the level one half and the same
circles at the level one third are isotopic links, but they are not isomorphic. -/
theorem not_isIsomorphicUnoriented_levels :
    Virtual.SurfaceLink.IsIsotopic (circlesPair half half_interior)
        (circlesPair third third_interior) ∧
      ¬ IsIsomorphicUnoriented (circlesPair half half_interior)
        (circlesPair third third_interior) := by
  refine ⟨Virtual.SurfaceLink.isIsotopic_sphereCircles_levels, ?_⟩
  rintro ⟨ε, f, -, h⟩
  obtain ⟨σ, θ, hθ⟩ := isImageUnder_iff.1 h
  exact third_ne_half (congrArg Prod.snd ((hθ (0 : Fin 2)).2.2.2 0))

/-- The orientation of the surface counts: the meridian of the torus over the longitude is not
isomorphic, as an oriented link, to the same link in the torus with the other orientation, where
its crossing has the other sign. -/
theorem not_isIsomorphic_hopfPair_reverseSurface :
    ¬ IsIsomorphic hopfPair hopfPair.reverseSurface := by
  rintro ⟨f, hf, h⟩
  obtain ⟨σ, θ, hθ⟩ := isImageUnder_iff.1 h
  have h0 : σ (0 : Fin 2) = (0 : Fin 2) := by
    have h1 := congrArg Prod.snd ((hθ (0 : Fin 2)).2.2.2 0)
    revert h1
    generalize σ (0 : Fin 2) = j
    intro h1
    revert j
    intro (j : Fin 2) h1
    fin_cases j
    · rfl
    · exact absurd h1 third_ne_twoThirds.symm
  have h1 : σ (1 : Fin 2) = (1 : Fin 2) := by
    have h2 : σ (1 : Fin 2) ≠ σ (0 : Fin 2) := fun e =>
      absurd (σ.injective e) (by decide : (1 : Fin 2) ≠ 0)
    rw [h0] at h2
    revert h2
    generalize σ (1 : Fin 2) = j
    revert j
    intro (j : Fin 2) h2
    fin_cases j
    · exact absurd rfl h2
    · rfl
  have hi := fun t => congrArg Prod.fst ((hθ (0 : Fin 2)).2.2.2 t)
  have hj := fun t => congrArg Prod.fst ((hθ (1 : Fin 2)).2.2.2 t)
  rw [h0] at hi
  rw [h1] at hj
  have hx : hopfPair.proj (0 : Fin 2) 0 = hopfPair.proj (1 : Fin 2) 0 :=
    torusMeridian_eq_torusLongitude_iff.2 ⟨Circle.exp_zero, Circle.exp_zero⟩
  have hst : hopfPair.proj (0 : Fin 2) (θ (0 : Fin 2) 0) =
      hopfPair.proj (1 : Fin 2) (θ (1 : Fin 2) 0) :=
    f.injective ((hi 0).symm.trans (hx.trans (hj 0)))
  have key := isPositivePair_iff_of_preservesAt (Q := hopfPair.reverseSurface)
    (hθ (0 : Fin 2)).1 (hθ (1 : Fin 2)).1 (hθ (0 : Fin 2)).2.1 (hθ (1 : Fin 2)).2.1 hi hj hst
    (hf _)
  have hpos := key.2 (hopfPairAt_pos_at _ _ _ _ _ _ _ (torusMeridian_eq_torusLongitude_iff.1 hst).2)
  exact (Virtual.SurfaceLink.isPositivePair_neg_iff (hopfPairAt_isRegular _ _ _ _ _) hx
    third_lt_twoThirds.ne').1 hpos (hopfPairAt_pos _ _ _ _ _)

end Published3.SurfaceLink

end
