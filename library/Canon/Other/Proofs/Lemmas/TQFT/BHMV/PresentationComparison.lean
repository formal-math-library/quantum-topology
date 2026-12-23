import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanSkein.Value
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpherePresentations
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueThreading
import Canon.Other.Proofs.Lemmas.Skein.SphereFunctional
import Canon.Other.Proofs.Lemmas.Skein.Threading.FramingHomotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeToCore
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationFunctional
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TubePairs

/-!
# Two surgery presentations of one manifold give one bracket

Let two framed links in space present a manifold, and let a link in the manifold, off the cores of
both surgeries, be read in space through either. The duals of the first presentation make with
the second a presentation of the sphere; Kirby's theorem evaluates it, small meridians of the
duals are erased, and so the brackets of the two readings beside the Kirby coloured links agree
after normalisation.

## Main results

* `Canon.SpatialFramedLink.sphereFunctional_empty`
* `Canon.SpatialFramedLink.threadedValue_eq_of_presentations`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein (levelKirbyColour)
open Skein.SpaceBracket (spaceBracket)

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Equal images of two vectors stay equal when both are stretched alike. -/
private lemma tangentMap_stretch {f : M → N} {g : P → N} {x : M} {v : E} {y : P} {w : E''}
    (h : tangentMap I J f ⟨x, v⟩ = tangentMap K J g ⟨y, w⟩) (c : ℝ) :
    tangentMap I J f ⟨x, (c • v : E)⟩ = tangentMap K J g ⟨y, (c • w : E'')⟩ := by
  obtain ⟨h₁, h₂⟩ := Bundle.TotalSpace.mk.inj h
  refine Bundle.TotalSpace.ext h₁ (heq_of_eq ?_)
  exact ((mfderiv I J f x).map_smul c v).trans
    ((congrArg (fun u : E' => c • u) (eq_of_heq h₂)).trans ((mfderiv K J g y).map_smul c w).symm)

/-- Maps that agree near a point carry its tangent vectors alike. -/
private lemma tangentMap_congr_nhds {f g : M → N} {u : TangentBundle I M}
    (h : f =ᶠ[𝓝 u.proj] g) : tangentMap I J f u = tangentMap I J g u :=
  Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq u.2))

/-- A map with injective differential at a point separates the vectors there. -/
private lemma tangentMap_injective_at {f : M → N} {u u' : TangentBundle I M}
    (hp : u.proj = u'.proj) (hf : Injective (mfderiv I J f u.proj))
    (h : tangentMap I J f u = tangentMap I J f u') : u = u' := by
  obtain ⟨x, v⟩ := u
  obtain ⟨x', v'⟩ := u'
  obtain rfl : x = x' := hp
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hf (eq_of_heq (Bundle.TotalSpace.mk.inj h).2)))

end Tangent

/-- The core of a tube in space with the constant field is the core with the tube's vector. -/
theorem Link.IsOpenTubeFamily.tangentMap_core {K : Link}
    {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : K.IsOpenTubeFamily τ)
    (i : Fin K.numComponents) (t : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
      (⟨K.curve i t, Link.tubeVector τ i t⟩ : TangentBundle (𝓡 3) _) :=
  Bundle.TotalSpace.ext (h.core i t) (heq_of_eq (by
    show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (τ i) (t, 0) _ = _
    rw [mfderiv_eq_fderiv]
    rfl))

/-- The complement of a link in space as an open set. -/
private def Link.complementOpens (K : Link) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨K.imageᶜ, (show IsClosed K.image from isClosed_iUnion_of_finite fun i =>
    ((K.periodic i).compact_of_continuous one_ne_zero
      (K.smooth i).continuous).isClosed).isOpen_compl⟩

namespace SpatialFramedLink

/-- The image of a framed link is that of the link. -/
theorem image_toFramedLink (F : SpatialFramedLink) : F.toFramedLink.image = F.toLink.image := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact mem_iUnion.2 ⟨i, t, rfl⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact FramedLink.mem_image.2 ⟨i, t, rfl⟩

/-- Tubes with the framings of `F` give a framing with those numbers. -/
theorem framingNumber_tubeVector (F : SpatialFramedLink)
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : F.toLink.HasTubeFramings τ F.framingNumber) (i : Fin F.numComponents) :
    (⟨F.toLink, Link.tubeVector τ, h.1.isFraming_tubeVector⟩ : SpatialFramedLink).framingNumber i =
      F.framingNumber i :=
  framingNumber_eq_of_hasPushOffLinking _ _ (h.hasPushOffLinking i)

variable {p : ℕ} {a : ℂˣ}

/-- The functional of a presentation of the sphere is `η` on the empty link: by Kirby's theorem
the presentation may be replaced by the empty one. -/
theorem sphereFunctional_empty (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {T : SpatialFramedLink} (hT : T.IsSurgeryPresentation (ManifoldOrientation.sphere 3))
    (hdet : IsUnit T.linkingMatrix.det) {χ : SphereThree → SphereThree}
    (Φ : SkeinModule (ManifoldOrientation.sphere 3) ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (L₀ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hd : Disjoint L₀.image T.toFramedLink.image) (L' : FramedLink (𝓡 3) SphereThree)
      (e : Fin L₀.numComponents ≃ Fin L'.numComponents),
      (∀ i t, L'.band (e i) t = tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) (L₀.band i t)) →
      ∀ P, Φ (SkeinModule.threadEach _ a L' (P ∘ e.symm)) =
        LinkDiagram.so3Eta p a ^ (1 + T.numComponents) *
          LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature T.linkingMatrix)) *
            spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a
              (L₀.union T.toFramedLink hd) (Fin.append P fun _ => levelKirbyColour a p))) :
    Φ (SkeinModule.mk (ManifoldOrientation.sphere 3) ℂ a (FramedLink.emptyLink (𝓡 3) SphereThree)) =
      LinkDiagram.so3Eta p a := by
  obtain ⟨D, hD⟩ := T.exists_representsFramed
  have hd : Disjoint (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).image
      T.toFramedLink.image := disjoint_left.2 fun x hx => by
    obtain ⟨i, -⟩ := FramedLink.mem_image.1 hx
    exact i.elim0
  have h := hΦ (FramedLink.emptyLink _ _) hd (FramedLink.emptyLink (𝓡 3) SphereThree) (Equiv.refl _)
    (fun i => i.elim0) fun _ => Polynomial.X
  simp only [Function.comp_def, SkeinModule.threadEach_X] at h
  refine h.trans (Eq.trans ?_ ((hD.pairValue_univ_eq_threadEach p a).symm.trans
    (SpatialFramedLink.pairValue_univ_eq_so3Eta hp ha hT.isKirbyEquivalent_flatUnlink_zero
      ⟨_, KnotExample.circles_isProjectionOf_unlink 0, SpatialFramedLink.isIsotopic_refl _⟩ hD
      hdet)))
  congr 2
  refine SkeinModule.threadEach_eq_of_support_eq (R := ℂ) ?_ _ _ fun i j t _ => ?_
  · rw [FramedLink.support_union, show (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ
      (Fin 3))).support =
      ∅ from iUnion_eq_empty.2 fun i => i.elim0, empty_union]
  · induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => rw [Fin.append_right]

section Comparison

variable {M : ClosedOrientedManifold 3} {F F₂ : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {τ₂ : Fin F₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ₂ : SphereThree → M.carrier}
  {σ₂ : Fin F₂.numComponents → ℝ × ℂ → M.carrier}

/-- A vector that two gluings read at one place is carried by the comparison of their exteriors. -/
private theorem tangentMap_reading (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) {T : Link}
    {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {χ : SphereThree → SphereThree}
    {σT : Fin T.numComponents → ℝ × ℂ → SphereThree}
    (gT : T.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT)
    (hχ : ∀ q ∉ T.sphereImage, χ q ∉ F.toLink.sphereImage ∧ ψ (χ q) = ψ₂ q)
    {u u₀ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hu : u.proj ∉ T.image)
    (hu₀ : u₀.proj ∉ F.toLink.image)
    (h : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) u₀ =
      tangentMap (𝓡 3) (𝓡 3) (ψ₂ ∘ toSphereThree) u) :
    tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) u = tangentMap (𝓡 3) (𝓡 3) toSphereThree u₀ := by
  have hs : toSphereThree u.proj ∉ T.sphereImage := fun hm =>
    hu (toSphereThree_injective.mem_set_image.1 hm)
  have hs₀ : toSphereThree u₀.proj ∉ F.toLink.sphereImage := fun hm =>
    hu₀ (toSphereThree_injective.mem_set_image.1 hm)
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have hψd := (g.exterior_localDiffeomorph _ hs₀).mdifferentiableAt (by simp)
  have hχd := (gT.exterior_localDiffeomorph _ hs).mdifferentiableAt (by simp)
  have he : χ (toSphereThree u.proj) = toSphereThree u₀.proj :=
    g.exterior_injective (hχ _ hs).1 hs₀
      ((hχ _ hs).2.trans (congrArg Bundle.TotalSpace.proj h).symm)
  refine tangentMap_injective_at (I := 𝓡 3) (J := 𝓡 3) (f := ψ) he ?_ ?_
  · show Injective (mfderiv (𝓡 3) (𝓡 3) ψ (χ (toSphereThree u.proj)))
    rw [he]
    exact (bijective_differential (g.exterior_localDiffeomorph _ hs₀) (by simp)).1
  · rw [← tangentMap_comp_at (f := χ ∘ toSphereThree) (g := ψ) u
        (by show MDifferentiableAt _ _ ψ (χ (toSphereThree u.proj)); rw [he]; exact hψd)
        (hχd.comp _ (hd₀ _)),
      ← tangentMap_comp_at (f := toSphereThree) (g := ψ) u₀ hψd (hd₀ _), h]
    refine tangentMap_congr_nhds ?_
    filter_upwards [T.complementOpens.isOpen.mem_nhds hu] with y hy
    exact (hχ _ fun hm => hy (toSphereThree_injective.mem_set_image.1 hm)).2

/-- The exchange carries a small meridian, framed along the core, to a straight curve with a
horizontal field. -/
private theorem tangentMap_meridian {n : ℕ} {τ' : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ' : Fin n → ℝ × ℂ → SphereThree} {χ : SphereThree → SphereThree}
    {o o' : ManifoldOrientation (𝓡 3) SphereThree}
    (G : IsSurgeryExchange o o' (fun i q => toSphereThree (τ' i q)) σ' χ) (c : Fin n)
    {θ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hσ : σ' c = toSphereThree ∘ θ)
    (hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ' c))
    (hθ : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) θ) (t s : ℝ)
    (hχ : MDifferentiableAt (𝓡 3) (𝓡 3) χ (toSphereThree (τ' c (0, unitPoint t)))) :
    tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ' c)
        ⟨(0, unitPoint t), (s / (2 * π), (0 : ℂ))⟩) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) θ
        ⟨(t, 1), ((0 : ℝ), (s : ℂ) * Complex.I)⟩) := by
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have h := G.tangentMap_exchange c one_pos t 0
  have h1 : ((1 : ℝ) : ℂ) * unitPoint t = unitPoint t := by simp
  have h2 : ((1 : ℝ) : ℂ) * unitPoint 0 = 1 := by simp [unitPoint]
  rw [h1, h2, hσ] at h
  have h := (tangentMap_comp_at (f := toSphereThree ∘ τ' c) (g := χ)
    (⟨(0, unitPoint t), ((1 : ℝ), (0 : ℂ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) hχ
    ((hd₀ _).comp _ (hd _))).trans h
  have e₁ : ((s / (2 * π)) • ((1 : ℝ), (0 : ℂ)) : ℝ × ℂ) = (s / (2 * π), 0) := by simp
  have e₂ : ((s / (2 * π)) • ((0 : ℝ), 2 * π * Complex.I * 1) : ℝ × ℂ) =
      (0, (s : ℂ) * Complex.I) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.smul_snd, Complex.real_smul]
    push_cast
    field_simp
  have h3 := tangentMap_stretch h (s / (2 * π))
  rw [e₁, e₂] at h3
  rw [← tangentMap_comp_at (f := τ' c) (g := χ ∘ toSphereThree) _ (hχ.comp _ (hd₀ _)) (hd _),
    ← tangentMap_comp_at (f := θ) (g := toSphereThree) _ (hd₀ _) (hθ _)]
  exact h3

/-- A point that the comparison of exteriors carries into a tube off its core lies in the dual
tube. -/
private theorem exists_mem_tube_of_exchange {T : Link}
    {τT τ' : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σT σ' : Fin T.numComponents → ℝ × ℂ → SphereThree} {χ : SphereThree → SphereThree}
    {o o' : ManifoldOrientation (𝓡 3) SphereThree}
    (gT : T.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT) (h : T.IsOpenTubeFamily τ')
    (G : IsSurgeryExchange o o' (fun i q => toSphereThree (τ' i q)) σ' χ) {c : Fin T.numComponents}
    {θ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hσ : σ' c = toSphereThree ∘ θ) {q : ℝ × ℂ}
    (hq : q.2 ≠ 0) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ T.image)
    (hχ : χ (toSphereThree x) = toSphereThree (θ q)) : ∃ z, τ' c z = x := by
  obtain ⟨r, u, hr, hru⟩ := exists_eq_mul_unitPoint hq
  have he := G.exchange c q.1 u r hr
  rw [← hru, congrFun hσ q, comp_apply, ← hχ] at he
  have hT' : τ' c (u, r * unitPoint q.1) ∉ T.image := fun hm => by
    obtain ⟨d, v, hv⟩ := mem_iUnion.1 hm
    rw [← h.core] at hv
    have h0 := (h.eq_imp _ _ _ _ hv).2.1
    simp [hr.ne', unitPoint] at h0
  exact ⟨_, (toSphereThree_injective (gT.exterior_injective
    (fun hm => hx (toSphereThree_injective.mem_set_image.1 hm))
    (fun hm => hT' (toSphereThree_injective.mem_set_image.1 hm)) he)).symm⟩

/-- Meridians of some tubes, threaded by the Kirby colour, are erased with the cores of those
tubes from beside a link off them. -/
private theorem exists_dualMeridians (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {T : Link} {τ' : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : T.IsOpenTubeFamily τ') {G : SpatialFramedLink} {n : ℕ}
    (e : Fin G.numComponents ⊕ Fin n ≃ Fin T.numComponents)
    (hGT : ∀ k t, (⟨T, Link.tubeVector τ', h.isFraming_tubeVector⟩ :
      SpatialFramedLink).toFramedLink.band (e (.inl k)) t = G.toFramedLink.band k t)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : ∀ j q, τ' (e (.inr j)) q ∉ L.image)
    (hLT : ∀ i t, (L.band i t).proj ∉ T.image) (hd : Disjoint L.image G.toFramedLink.image)
    (P : Fin L.numComponents → Polynomial ℂ) :
    ∃ (X : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (f : Fin n ⊕ Fin L.numComponents ≃ Fin X.numComponents) (s : Fin n → ℝ),
      (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j t, X.band (f (.inl j)) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ' (e (.inr j)))
        ⟨(0, unitPoint t), (s j / (2 * π), (0 : ℂ))⟩) ∧
      (∀ k t, X.band (f (.inr k)) t = L.band k t) ∧
      (∀ i t, (X.band i t).proj ∉ T.image) ∧
      ∀ hX : Disjoint X.image
          (⟨T, Link.tubeVector τ', h.isFraming_tubeVector⟩ : SpatialFramedLink).toFramedLink.image,
        SkeinModule.threadEach (standardOrientation 3) a
            (X.union (⟨T, Link.tubeVector τ', h.isFraming_tubeVector⟩ :
              SpatialFramedLink).toFramedLink hX)
            (Fin.append (Sum.elim (fun _ => levelKirbyColour a p) P ∘ f.symm)
              fun _ => levelKirbyColour a p) =
          ((LinkDiagram.so3Eta p a ^ 2)⁻¹) ^ n • SkeinModule.threadEach (standardOrientation 3) a
            (L.union G.toFramedLink hd) (Fin.append P fun _ => levelKirbyColour a p) := by
  set Tv : SpatialFramedLink := ⟨T, Link.tubeVector τ', h.isFraming_tubeVector⟩ with hTvdef
  obtain ⟨m, em, s, hs, hm, herase⟩ := h.exists_meridianPairs (fun j => e (.inr j))
    (fun j j' hj => Sum.inr_injective (e.injective hj)) hp ha
  have hmT : ∀ k t, (m.band k t).proj ∉ T.image := fun k t hk => by
    obtain ⟨j, rfl⟩ := em.surjective k
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hk
    rw [hm, ← h.core] at hu
    have h0 := (h.eq_imp _ _ _ _ hu).2.1
    exact Complex.exp_ne_zero _ h0.symm
  have hmr : ∀ k t, ∃ j q, (m.band k t).proj = τ' (e (.inr j)) q := fun k t => by
    obtain ⟨j, rfl⟩ := em.surjective k
    exact ⟨j, _, congrArg Bundle.TotalSpace.proj (hm j t)⟩
  have hmL : Disjoint m.image L.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, q, hq⟩ := hmr k t
    exact hL j q (by rwa [hq] at hx')
  let f : Fin n ⊕ Fin L.numComponents ≃ Fin (m.union L hmL).numComponents :=
    (em.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  have hfl : ∀ j t, (m.union L hmL).band (f (.inl j)) t = m.band (em j) t := fun j t =>
    congrFun (Fin.append_left m.band L.band (em j)) t
  have hfr : ∀ k t, (m.union L hmL).band (f (.inr k)) t = L.band k t := fun k t =>
    congrFun (Fin.append_right m.band L.band k) t
  refine ⟨m.union L hmL, f, s, hs, fun j t => (hfl j t).trans (hm j t), hfr, fun i t => ?_,
    fun hX => ?_⟩
  · induction i using Fin.addCases with
    | left k => simpa [FramedLink.union] using hmT k t
    | right k => simpa [FramedLink.union] using hLT k t
  have hS : ∀ j q, τ' (e (.inr j)) q ∉ (L.union G.toFramedLink hd).image := fun j q hq => by
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hq
    induction i using Fin.addCases with
    | left i =>
      simp only [FramedLink.union, Fin.append_left] at hi
      exact hL j q (by rw [← hi]; exact L.proj_band_mem_image i t)
    | right i =>
      simp only [FramedLink.union, Fin.append_right] at hi
      exact Sum.inl_ne_inr (e.injective (h.eq_imp (e (.inl i)) (e (.inr j)) (t, 0) q
        ((h.core _ t).trans ((congrArg Bundle.TotalSpace.proj (hGT i t)).trans hi))).1)
  have hTsupp : Tv.toFramedLink.support = G.toFramedLink.support ∪
      ⋃ j, range fun t : ℝ => (⟨T.curve (e (.inr j)) t,
        Link.tubeVector τ' (e (.inr j)) t⟩ : TangentBundle (𝓡 3) _) := by
    refine (e.surjective.iUnion_comp fun c => range (Tv.toFramedLink.band c)).symm.trans ?_
    rw [iUnion_sum]
    exact congrArg₂ _ (iUnion_congr fun k => congrArg range (funext fun t => hGT k t)) rfl
  refine herase (L.union G.toFramedLink hd) (Fin.append P fun _ => levelKirbyColour a p) hS _ _
    ?_ ?_ ?_
  · rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_union, hTsupp,
      union_comm m.support, union_assoc, union_assoc, union_left_comm m.support, union_assoc]
  · intro i k t hik
    induction k using Fin.addCases with
    | left k =>
      have hk : ((L.union G.toFramedLink hd).band (Fin.castAdd _ k) t).proj = (L.band k t).proj :=
        congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left L.band _ k) t)
      refine Eq.trans ?_ (Fin.append_left P _ k).symm
      induction i using Fin.addCases with
      | left i =>
        have hi : ((m.union L hmL).band i 0).proj = (L.band k t).proj :=
          (congrArg Bundle.TotalSpace.proj
            (congrFun (Fin.append_left (m.union L hmL).band _ i) 0)).symm.trans (hik.trans hk)
        refine (Fin.append_left _ _ i).trans ?_
        obtain ⟨x | x, rfl⟩ := f.surjective i
        · rw [hfl] at hi
          exact absurd (by rw [hi]; exact L.proj_band_mem_image k t)
            (hmL.notMem_of_mem_left (m.proj_band_mem_image (em x) 0))
        · rw [hfr] at hi
          obtain rfl := (L.isFramedLinkBand.injective _ _ _ _ hi).1
          rw [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      | right i =>
        have hi : T.curve i 0 = (L.band k t).proj :=
          (congrArg Bundle.TotalSpace.proj
            (congrFun (Fin.append_right (m.union L hmL).band _ i) 0)).symm.trans (hik.trans hk)
        exact absurd (show (L.band k t).proj ∈ T.image from mem_iUnion.2 ⟨i, 0, hi⟩) (hLT k t)
    | right k =>
      have hk : ((L.union G.toFramedLink hd).band (Fin.natAdd _ k) t).proj =
          (G.toFramedLink.band k t).proj :=
        congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right L.band _ k) t)
      refine Eq.trans ?_ (Fin.append_right P _ k).symm
      induction i using Fin.addCases with
      | left i =>
        have hi : ((m.union L hmL).band i 0).proj = (G.toFramedLink.band k t).proj :=
          (congrArg Bundle.TotalSpace.proj
            (congrFun (Fin.append_left (m.union L hmL).band _ i) 0)).symm.trans (hik.trans hk)
        refine (Fin.append_left _ _ i).trans ?_
        obtain ⟨x | x, rfl⟩ := f.surjective i
        · rw [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        · rw [hfr] at hi
          exact absurd (by rw [← hi]; exact L.proj_band_mem_image x 0)
            (hd.notMem_of_mem_right (G.toFramedLink.proj_band_mem_image k t))
      | right i => exact Fin.append_right _ _ i
  · intro i hi
    induction i using Fin.addCases with
    | left i =>
      refine (Fin.append_left _ _ i).trans ?_
      obtain ⟨x | x, rfl⟩ := f.surjective i
      · rw [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      · refine absurd (FramedLink.mem_image.2 ⟨Fin.castAdd _ x, 0, ?_⟩) hi
        refine ((congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left L.band _ x) 0)).trans
          ?_).trans (congrArg Bundle.TotalSpace.proj
            (congrFun (Fin.append_left (m.union L hmL).band _ _) 0)).symm
        rw [hfr]
    | right i => exact Fin.append_right _ _ i

/-- A functional of the sphere on straight curves in tubes beside a link in space: they are the
cores with the framings of the tubes. -/
private theorem sphereForm_straight
    {θ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hθ : F.toLink.IsOpenTubeFamily θ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hθL : ∀ j, Disjoint L.image (range (θ j)))
    (hd : Disjoint L.image
      (⟨F.toLink, Link.tubeVector θ, hθ.isFraming_tubeVector⟩ :
        SpatialFramedLink).toFramedLink.image)
    (L' : FramedLink (𝓡 3) SphereThree)
    (f : Fin F.numComponents ⊕ Fin L.numComponents ≃ Fin L'.numComponents)
    {w : Fin F.numComponents → ℂ} (hw : ∀ j, w j ≠ 0)
    (hl : ∀ j t, L'.band (f (.inl j)) t = tangentMap (𝓡 3) (𝓡 3) toSphereThree
      (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, 1), ((0 : ℝ), w j)⟩))
    (hr : ∀ k t, L'.band (f (.inr k)) t = tangentMap (𝓡 3) (𝓡 3) toSphereThree (L.band k t))
    (C : Fin F.numComponents → Polynomial ℂ) (P : Fin L.numComponents → Polynomial ℂ)
    (Φ : SkeinModule (ManifoldOrientation.sphere 3) ℂ a →ₗ[ℂ] ℂ) :
    Φ (SkeinModule.threadEach _ a L' (Sum.elim C P ∘ f.symm)) =
      Φ (SkeinModule.mk _ ℂ a (FramedLink.emptyLink (𝓡 3) SphereThree)) *
        spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a
          (L.union (⟨F.toLink, Link.tubeVector θ, hθ.isFraming_tubeVector⟩ :
            SpatialFramedLink).toFramedLink hd) (Fin.append P C)) := by
  set Fv : SpatialFramedLink := ⟨F.toLink, Link.tubeVector θ, hθ.isFraming_tubeVector⟩
  have hL'N : L'.image ⊆ range toSphereThree := fun x hx => by
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j | k, rfl⟩ := f.surjective k
    · rw [hl]; exact mem_range_self _
    · rw [hr]; exact mem_range_self _
  obtain ⟨X₀, e₀, hX₀⟩ := L'.exists_pull contMDiff_toSphereThree toSphereThree_injective
    (fun x => (preservesOrientationAt_toSphereThree x).bijective) hL'N
  have hinjT := injective_tangentMap toSphereThree_injective mfderiv_toSphereThree_injective
  have hmap : SkeinModule.threadEach (ManifoldOrientation.sphere 3) a L' (Sum.elim C P ∘ f.symm) =
      SkeinModule.map ℂ a contMDiff_toSphereThree toSphereThree_injective
        preservesOrientationAt_toSphereThree (SkeinModule.threadEach (standardOrientation 3) a X₀
          ((Sum.elim C P ∘ f.symm) ∘ e₀.symm)) := by
    rw [← SkeinModule.threadEach_map X₀ _ contMDiff_toSphereThree toSphereThree_injective
      preservesOrientationAt_toSphereThree]
    exact (SkeinModule.threadEach_of_band_eq (K := L') (K' := X₀.map contMDiff_toSphereThree
      toSphereThree_injective mfderiv_toSphereThree_injective) e₀
      (fun _ => false) (fun k t => hX₀ k t) _).symm
  rw [hmap, Skein.SpaceBracket.sphereForm_eq_mul, mul_comm]
  congr 2
  let f' : Fin F.numComponents ⊕ Fin L.numComponents ≃
      Fin (L.union Fv.toFramedLink hd).numComponents :=
    (Equiv.sumComm _ _).trans finSumFinEquiv
  refine (congrArg (SkeinModule.threadEach _ a X₀) ?_).trans
    ((hθ.isTubeSystem.threadEach_straight_eq_core L hθL (c := fun _ => 1) hw C P X₀
      (L.union Fv.toFramedLink hd) (fun _ => false) (f.trans e₀) f'
      (fun j t => hinjT ((hX₀ _ t).trans (hl j t))) (fun k t => hinjT ((hX₀ _ t).trans (hr k t)))
      (fun j t => ?_) fun k t => ?_).trans (congrArg (SkeinModule.threadEach _ a _) ?_))
  · rfl
  · exact (congrFun (Fin.append_right L.band Fv.toFramedLink.band j) t).trans
      (hθ.tangentMap_core j t).symm
  · exact congrFun (Fin.append_left L.band Fv.toFramedLink.band k) t
  · funext i
    obtain ⟨x, rfl⟩ := f'.surjective i
    rw [comp_apply, f'.symm_apply_apply]
    rcases x with j | k
    · exact (Fin.append_right P C j).symm
    · exact (Fin.append_left P C k).symm

/-- The normalisations of the two brackets. -/
private theorem normalisation {η κ B B₂ : ℂ} (hη : η ≠ 0) (hκ : κ ≠ 0) {n n₂ : ℕ} {s s₂ : ℤ}
    (h : η * B = η ^ (1 + (n₂ + n)) * κ ^ (-(s₂ - s)) * (((η ^ 2)⁻¹) ^ n * B₂)) :
    η ^ (1 + n) * κ ^ (-s) * B = η ^ (1 + n₂) * κ ^ (-s₂) * B₂ := by
  calc η ^ (1 + n) * κ ^ (-s) * B = η ^ n * κ ^ (-s) * (η * B) := by rw [pow_add, pow_one]; ring
    _ = _ := by
      rw [h, neg_sub, sub_eq_add_neg s, zpow_add₀ hκ, zpow_neg κ s, inv_pow, ← pow_mul]
      field_simp
      ring

/-- The signature of a presentation of the sphere with a given dual. -/
private theorem signature_of_dual (T : SpatialFramedLink)
    (e : Fin F₂.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents)
    (hdet : IsUnit T.linkingMatrix.det)
    (hnum : ∀ i, T.framingNumber (e (.inl i)) = F₂.framingNumber i)
    (hcurve : ∀ k, T.curve (e (.inl k)) = F₂.curve k)
    (sg : Fin F.numComponents → ℤˣ) (hsg : ∀ i j, F.linkingMatrix i j =
      -(sg i * sg j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j))) :
    IntegralForm.signature T.linkingMatrix =
      IntegralForm.signature F₂.linkingMatrix - IntegralForm.signature F.linkingMatrix := by
  refine IntegralForm.signature_eq_sub_of_dual T.isSymm_linkingMatrix hdet e (fun k l => ?_) sg hsg
  rcases eq_or_ne k l with rfl | hkl
  · simp [SpatialFramedLink.linkingMatrix, hnum]
  · simp [SpatialFramedLink.linkingMatrix, hkl, Link.linkingNumber, Canon.linkingNumber, hcurve]

/-- Two presentations of a manifold give a link read through either the same threaded bracket
beside the Kirby coloured links, after normalisation. -/
theorem threadedValue_eq_of_presentations (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ₂ : F₂.toLink.HasTubeFramings τ₂ F₂.framingNumber)
    (g₂ : F₂.toLink.IsSurgeryGluing M.orientation τ₂ ψ₂ σ₂)
    (hcores : ∀ i t, ∃ x ∉ F₂.toLink.image, ψ₂ (toSphereThree x) = σ i (t, 0))
    (L₀ L₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (h₀ : Disjoint L₀.image F.toFramedLink.image) (h₂ : Disjoint L₂.image F₂.toFramedLink.image)
    (eL : Fin L₂.numComponents ≃ Fin L₀.numComponents)
    (hL : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (L₀.band (eL i) t) =
      tangentMap (𝓡 3) (𝓡 3) (ψ₂ ∘ toSphereThree) (L₂.band i t))
    (P : Fin L₂.numComponents → Polynomial ℂ) :
    LinkDiagram.so3Eta p a ^ (1 + F.numComponents) *
        LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature F.linkingMatrix)) *
          spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a
            (L₀.union F.toFramedLink h₀)
            (Fin.append (P ∘ eL.symm) fun _ => levelKirbyColour a p)) =
      LinkDiagram.so3Eta p a ^ (1 + F₂.numComponents) *
        LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature F₂.linkingMatrix)) *
          spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a
            (L₂.union F₂.toFramedLink h₂) (Fin.append P fun _ => levelKirbyColour a p)) := by
  obtain ⟨T, e, τT, χ, σT, δ, δ₂, hδ, hδ₂, hτT, -, gT, hinl, hinlnum, hinr, -, hσr, hχ, hdet,
    sg, hsg⟩ := exists_dualPresentation hτ g hτ₂ g₂ hcores
  have hto := toSphereThree_injective
  have hd₀ := contMDiff_toSphereThree.mdifferentiable (by simp)
  have hoff₀ : ∀ i t, (L₀.band i t).proj ∉ F.toLink.image := fun i t hm =>
    h₀.notMem_of_mem_left (L₀.proj_band_mem_image i t) (F.image_toFramedLink.symm ▸ hm)
  have hoff₂ : ∀ i t, (L₂.band i t).proj ∉ F₂.toLink.image := fun i t hm =>
    h₂.notMem_of_mem_left (L₂.proj_band_mem_image i t) (F₂.image_toFramedLink.symm ▸ hm)
  have hsphT : ∀ x ∉ T.toLink.image, toSphereThree x ∉ T.toLink.sphereImage := fun x hx hm =>
    hx (hto.mem_set_image.1 hm)
  have hψL : ∀ i t, ψ (toSphereThree (L₀.band (eL i) t).proj) =
      ψ₂ (toSphereThree (L₂.band i t).proj) := fun i t =>
    congrArg Bundle.TotalSpace.proj (hL i t)
  have hcurveT : ∀ c u, T.curve c u = τT c (u, 0) := fun c u => (hτT.1.core c u).symm
  -- the link in the second reading avoids the presentation of the sphere
  have hL₂T : ∀ i t, (L₂.band i t).proj ∉ T.toLink.image := fun i t hm => by
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    rw [← hτT.1.core] at hu
    obtain ⟨k | j, rfl⟩ := e.surjective c
    · rw [hinl, squeeze_zero, hτ₂.1.core] at hu
      exact hoff₂ i t (mem_iUnion.2 ⟨k, u, hu⟩)
    · have h := hinr j (u, 0)
      rw [squeeze_zero, hu, ← hψL] at h
      exact g.core_notMem j u
        ⟨_, fun hm => hoff₀ _ t (hto.mem_set_image.1 hm), h⟩
  have hread : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) (L₂.band i t) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (L₀.band (eL i) t) := fun i t =>
    tangentMap_reading g gT (fun q hq => (hχ q hq).2) (hL₂T i t) (hoff₀ _ t) (hL i t)
  -- tubes of the duals missing the link
  have hcoresT : tubeCores τT ⊆ L₂.imageᶜ := fun x hx hm => by
    obtain ⟨c, u, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hm
    exact hL₂T i t (mem_iUnion.2 ⟨c, u, (hcurveT c u).trans hi.symm⟩)
  obtain ⟨δ', hδ', hsmall⟩ := hτT.1.isTubeSystem.exists_shrink_subset
    L₂.isCompact_image.isClosed.isOpen_compl hcoresT
  let τ' : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun c q => τT c (q.1, squeeze δ' q.2)
  have hτ' : T.toLink.HasTubeFramings τ' T.framingNumber := hτT.shrink fun _ => hδ'
  let σ' : Fin T.numComponents → ℝ × ℂ → SphereThree := fun c q => σT c (q.1, squeeze δ' q.2)
  have G : IsSurgeryExchange (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c q => toSphereThree (τ' c q)) σ' χ := gT.isSurgeryExchange.shrink hδ'
  let θ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun j q => τ j (q.1, squeeze δ (squeeze δ' q.2))
  have hθ : F.toLink.HasTubeFramings θ F.framingNumber :=
    (hτ.shrink fun _ => hδ).shrink fun _ => hδ'
  have hσ' : ∀ j, σ' (e (.inr j)) = toSphereThree ∘ θ j := fun j => funext fun q => hσr j _
  let θ₂ : Fin F₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun k q => τ₂ k (q.1, squeeze δ₂ (squeeze δ' q.2))
  have hθ₂ : F₂.toLink.HasTubeFramings θ₂ F₂.framingNumber :=
    (hτ₂.shrink fun _ => hδ₂).shrink fun _ => hδ'
  let Gv : SpatialFramedLink := ⟨F₂.toLink, Link.tubeVector θ₂, hθ₂.1.isFraming_tubeVector⟩
  let Tv : SpatialFramedLink := ⟨T.toLink, Link.tubeVector τ', hτ'.1.isFraming_tubeVector⟩
  let Fv : SpatialFramedLink := ⟨F.toLink, Link.tubeVector θ, hθ.1.isFraming_tubeVector⟩
  have hGT : ∀ k t, Tv.toFramedLink.band (e (.inl k)) t = Gv.toFramedLink.band k t := fun k t => by
    refine (hτ'.1.tangentMap_core (e (.inl k)) t).symm.trans ?_
    rw [show τ' (e (.inl k)) = θ₂ k from funext fun q => hinl k _]
    exact hθ₂.1.tangentMap_core k t
  have h₂v : Disjoint L₂.image Gv.toFramedLink.image := by
    rwa [Gv.image_toFramedLink, ← F₂.image_toFramedLink]
  have h₀v : Disjoint L₀.image Fv.toFramedLink.image := by
    rwa [Fv.image_toFramedLink, ← F.image_toFramedLink]
  obtain ⟨X, f, s, hs, hfl, hfr, hXT, herase⟩ := exists_dualMeridians hp ha hτ'.1 (G := Gv) e hGT L₂
    (fun j q => hsmall (e (.inr j)) q) hL₂T h₂v P
  have hχd : ∀ x ∈ T.toLink.complementOpens,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (χ ∘ toSphereThree) x := fun x hx =>
    (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn hto.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ x)).comp _ _
      (gT.exterior_localDiffeomorph _ (hsphT x hx))
  have hXU : X.image ⊆ T.toLink.complementOpens := fun x hx => by
    obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hXT k t
  obtain ⟨L', eX, hL'⟩ := X.exists_push T.toLink.complementOpens hXU (χ ∘ toSphereThree) hχd
    fun x hx y hy h => hto (gT.exterior_injective (hsphT x hx) (hsphT y hy) h)
  have hmer : ∀ j t, L'.band ((f.trans eX) (.inl j)) t = tangentMap (𝓡 3) (𝓡 3) toSphereThree
      (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, 1), ((0 : ℝ), (s j : ℂ) * Complex.I)⟩) :=
    fun j t => by
    rw [Equiv.trans_apply, hL', hfl]
    refine tangentMap_meridian G (e (.inr j)) (hσ' j)
      (fun q => (hτ'.1.isTubeSystem.isLocalDiffeomorph _ q).mdifferentiableAt (by simp))
      (fun q => (hθ.1.isTubeSystem.isLocalDiffeomorph j q).mdifferentiableAt (by simp)) t (s j)
      ((gT.exterior_localDiffeomorph _ (hsphT _ ?_)).mdifferentiableAt (by simp))
    have h := hXT (f (.inl j)) t
    rwa [hfl] at h
  have hband₀ : ∀ k t, L'.band ((((Equiv.refl _).sumCongr eL.symm).trans (f.trans eX)) (.inr k)) t =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (L₀.band k t) := fun k t => by
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
    rw [hL', hfr, hread, eL.apply_symm_apply]
  have hθL : ∀ j, Disjoint L₀.image (range (θ j)) := fun j => disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨i, rfl⟩ := eL.surjective i
    obtain ⟨q, hq⟩ := hx'
    by_cases hz : q.2 = 0
    · refine hoff₀ (eL i) t (mem_iUnion.2 ⟨j, q.1, ?_⟩)
      rw [← hq, show q = (q.1, 0) from Prod.ext rfl hz, hθ.1.core]
    · obtain ⟨z, hz⟩ := exists_mem_tube_of_exchange gT hτ'.1 G (hσ' j) hz (hL₂T i t)
        ((congrArg Bundle.TotalSpace.proj (hread i t)).trans (congrArg toSphereThree hq.symm))
      exact hsmall (e (.inr j)) z (by
        show τ' (e (.inr j)) z ∈ L₂.image
        rw [hz]
        exact L₂.proj_band_mem_image i t)
  -- the functional of the sphere on the pushed link
  have hTv : Tv.framingNumber = T.framingNumber :=
    funext fun c => T.framingNumber_tubeVector hτ' c
  have hTvM : Tv.linkingMatrix = T.linkingMatrix := by
    funext c d
    simp only [SpatialFramedLink.linkingMatrix, hTv]
    rfl
  have hτTv : Tv.toLink.HasTubeFramings τT Tv.framingNumber := by
    rw [hTv]; exact hτT
  have hXd : Disjoint X.image Tv.toFramedLink.image := disjoint_left.2 fun x hx hx' =>
    hXU hx (Tv.image_toFramedLink ▸ hx')
  obtain ⟨Φ, hΨ⟩ := gT.exists_presentationFunctional (G := Tv) hp ha hτTv
  have hΦ := fun (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hd : Disjoint K.image Tv.toFramedLink.image) (K' : FramedLink (𝓡 3) SphereThree)
      (c : Fin K.numComponents ≃ Fin K'.numComponents)
      (hb : ∀ i t, K'.band (c i) t = tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree) (K.band i t))
      (Q : Fin K.numComponents → Polynomial ℂ) =>
    hΨ.apply_threadEach_of_band_eq (G := Tv) (τ := τT) (σ := σT) gT K hd K' c.symm
      (fun j t => by simpa using hb (c.symm j) t) Q
  have hη := sphereFunctional_empty hp ha ⟨Tv, isIsotopicUnoriented_refl Tv,
      τT, χ, σT, hτTv, gT⟩ (hTvM.symm ▸ hdet) Φ hΦ
  have key := hΦ X hXd L' eX hL'
    (Sum.elim (fun _ => levelKirbyColour a p) P ∘ f.symm)
  have hleft := sphereForm_straight hθ.1 L₀ hθL h₀v L'
    (((Equiv.refl _).sumCongr eL.symm).trans (f.trans eX))
    (w := fun j => (s j : ℂ) * Complex.I) (fun j => by rcases hs j with h | h <;> simp [h])
    (fun j t => by simpa using hmer j t) hband₀
    (fun _ => levelKirbyColour a p) (P ∘ eL.symm) Φ
  have hcol : (Sum.elim (fun _ : Fin F.numComponents => levelKirbyColour a p) P ∘ f.symm) ∘
      eX.symm = Sum.elim (fun _ => levelKirbyColour a p) (P ∘ eL.symm) ∘
        (((Equiv.refl _).sumCongr eL.symm).trans (f.trans eX)).symm := by
    funext i
    obtain ⟨x, rfl⟩ := (f.trans eX).surjective i
    rcases x with j | k <;> simp
  have key₀ := (((congrArg (fun q => Φ (SkeinModule.threadEach _ a L' q)) hcol).trans
    hleft).symm.trans key).trans
      (congrArg _ ((congrArg (spaceBracket a) (herase hXd)).trans (map_smul _ _ _)))
  rw [hη] at key₀
  -- the normalisations
  have hσT := signature_of_dual T e hdet hinlnum (fun k => funext fun t =>
    (hcurveT _ t).trans ((hinl k (t, 0)).trans (by rw [squeeze_zero, hτ₂.1.core]))) sg hsg
  have hn : T.numComponents = F₂.numComponents + F.numComponents := by
    simpa using (Fintype.card_congr e).symm
  have hF := threadEach_union_eq_of_framingNumber_eq hθ.1.isFraming_tubeVector F.isFraming
    (fun i => F.framingNumber_tubeVector hθ i) L₀ h₀v h₀ (A := a) (P ∘ eL.symm)
    fun _ => levelKirbyColour a p
  have hF₂ := threadEach_union_eq_of_framingNumber_eq hθ₂.1.isFraming_tubeVector F₂.isFraming
    (fun i => F₂.framingNumber_tubeVector hθ₂ i) L₂ h₂v h₂ (A := a) P
    fun _ => levelKirbyColour a p
  have key₁ := ((congrArg (fun y => LinkDiagram.so3Eta p a * spaceBracket a y) hF).symm.trans
    key₀).trans (congrArg (fun y => LinkDiagram.so3Eta p a ^ (1 + Tv.numComponents) *
      LinkDiagram.bhmvKappa p a ^ (-(IntegralForm.signature Tv.linkingMatrix)) *
      ((LinkDiagram.so3Eta p a ^ 2)⁻¹ ^ F.numComponents • spaceBracket a y)) hF₂)
  have hn' : Tv.numComponents = F₂.numComponents + F.numComponents := hn
  have hσ₁ : IntegralForm.signature Tv.linkingMatrix =
      IntegralForm.signature F₂.linkingMatrix - IntegralForm.signature F.linkingMatrix :=
    (congrArg IntegralForm.signature hTvM).trans hσT
  rw [hσ₁, hn', smul_eq_mul] at key₁
  have h1 := LinkDiagram.bhmvKappa_mul_mirror ha hp
  exact normalisation (fun h => by simp [h] at h1) (fun h => by simp [h] at h1) key₁

end Comparison

end SpatialFramedLink

end Canon

end
