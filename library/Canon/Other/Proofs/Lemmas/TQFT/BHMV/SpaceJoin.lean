import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PushOutside
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Unions of links of space in skein classes

The class of the union of two links of space depends on their framed points alone. If the two
links lie on either side of a horizontal slab and each is a multiple of the empty link, then their
union is the product of the two multiples: each half space receives a copy of space by an
embedding which fixes the link in it.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map which is the identity near a link keeps its framed points. -/
lemma FramedLink.support_map_eq_self (L : FramedLink I M) {f : M → M} {hf : ContMDiff I I ∞ f}
    {hinj : Function.Injective f} {himm : ∀ x, Function.Injective (mfderiv I I f x)}
    (h : ∀ x ∈ L.image, f =ᶠ[𝓝 x] id) : (L.map hf hinj himm).support = L.support := by
  rw [FramedLink.support_map]
  refine (Set.image_congr (g := id) fun p hp => ?_).trans (image_id _)
  obtain ⟨x, v⟩ := p
  have hx := h x ⟨⟨x, v⟩, hp, rfl⟩
  show (⟨f x, mfderiv I I f x v⟩ : TangentBundle I M) = ⟨x, v⟩
  rw [hx.mfderiv_eq, mfderiv_id, hx.eq_of_nhds]
  rfl

end Map

namespace IsEmbeddingFamily

variable {g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The members of an embedding family are immersions of space as a manifold. -/
lemma injective_mfderiv (hg : IsEmbeddingFamily g) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (g s) x) := by
  rw [mfderiv_eq_fderiv]
  exact hg.injective_fderiv s x

/-- An embedding family of space is smooth as a family of maps of the manifold. -/
lemma contMDiff_family (hg : IsEmbeddingFamily g) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 :=
  hg.smooth.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The last member of an embedding family of space preserves its orientation. -/
lemma isOrientationPreserving_one (hg : IsEmbeddingFamily g) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (g 1) := fun x => by
  refine preservesOrientation_family (f := fun q : ℝ × _ => g q.1 q.2)
    (fun s => (hg.contMDiff_family (s, x)).of_le (by simp))
    (fun s => ⟨hg.injective_mfderiv s x, ?_⟩) _ _ ?_
  · exact (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 3) (𝓡 3) (g s) x).toLinearMap)).1 (hg.injective_mfderiv s x)
  · have h := isOrientationPreserving_id (standardOrientation 3) x
    rw [← hg.zero] at h
    exact h

end IsEmbeddingFamily

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

open Classical in
/-- The class of the union of two links of space, and zero if they meet. -/
def joinClass (L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    SkeinModule (standardOrientation 3) R A :=
  if h : Disjoint L.image K.image then SkeinModule.mk _ R A (L.union K h) else 0

/-- The class of the union of two disjoint links. -/
lemma joinClass_eq {L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : Disjoint L.image K.image) :
    joinClass R A L K = SkeinModule.mk _ R A (L.union K h) := dif_pos h

/-- The class of a union is that of any link with the framed points of both. -/
lemma joinClass_eq_mk {L K U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : Disjoint L.image K.image) (hU : U.support = L.support ∪ K.support) :
    joinClass R A L K = SkeinModule.mk _ R A U := by
  rw [joinClass_eq R A h]
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (by rw [FramedLink.support_union, hU]))

/-- Two links on either side of a horizontal slab which are multiples of the empty link have as
union the product of the multiples. -/
theorem joinClass_of_separated {P Q : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {a b : ℝ}
    (hab : a < b) (hP : ∀ x ∈ P.image, x 2 < a) (hQ : ∀ x ∈ Q.image, b < x 2) {s t : R}
    (hs : SkeinModule.mk (standardOrientation 3) R A P =
      s • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    (ht : SkeinModule.mk (standardOrientation 3) R A Q =
      t • SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) :
    joinClass R A P Q = (s * t) • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  obtain ⟨f, hf, hfd, hfix, hfb⟩ := exists_bounded_squeeze (a := a) (b := (a + b) / 2) (by linarith)
  obtain ⟨k, hk, hkd, hkfix, hkb⟩ := exists_bounded_squeeze (a := -b) (b := -((a + b) / 2))
    (by linarith)
  have hk' : ContDiff ℝ ∞ fun z => -k (-z) := (hk.comp contDiff_neg).neg
  have hkd' : ∀ z, 0 < deriv (fun z => -k (-z)) z := fun z => by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hkd (-z)
  obtain ⟨G, hG, hGv⟩ := exists_heightLift hf hfd
  obtain ⟨G', hG', hGv'⟩ := exists_heightLift hk' hkd'
  have hone : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hheight : ∀ x, G 1 x 2 = f (x 2) ∧ G' 1 x 2 = -k (-(x 2)) := fun x => by
    simp [(hGv 1 x).2, (hGv' 1 x).2, hone]
  have hext : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, planeCoord p = planeCoord q → p 2 = q 2 →
      p = q := fun {p q} h h2 => by
    simp only [planeCoord_apply, Complex.ext_iff] at h
    refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [h.1, h.2, h2]
  have hd2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
  have hPfix : ∀ x ∈ P.image, G 1 =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(isOpen_Iio.preimage hd2).mem_nhds (show x 2 ∈ Iio a from hP x hx)] with y hy
    exact hext (hGv 1 y).1 ((hheight y).1.trans (hfix _ (le_of_lt hy)))
  have hQfix : ∀ x ∈ Q.image, G' 1 =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(isOpen_Ioi.preimage hd2).mem_nhds (show x 2 ∈ Ioi b from hQ x hx)] with y hy
    refine hext (hGv' 1 y).1 ((hheight y).2.trans ?_)
    rw [hkfix _ (neg_le_neg (le_of_lt hy)), neg_neg]
    rfl
  have hdis : Disjoint (range (G 1)) (range (G' 1)) := disjoint_left.2 <| by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h2 : G' 1 y 2 = G 1 x 2 := congrArg (· 2) hy
    rw [(hheight x).1, (hheight y).2] at h2
    linarith [hfb (x 2), hkb (-(y 2))]
  let B := SkeinModule.union₂ R A (hG.contDiff_member 1).contMDiff (hG.injective 1)
    hG.isOrientationPreserving_one (hG'.contDiff_member 1).contMDiff (hG'.injective 1)
    hG'.isOrientationPreserving_one hdis
  have hd : Disjoint P.image Q.image := disjoint_left.2 fun x hx hx' => by
    linarith [hP x hx, hQ x hx']
  have h1 : B (SkeinModule.mk _ R A P) (SkeinModule.mk _ R A Q) = joinClass R A P Q := by
    rw [SkeinModule.union₂_mk]
    refine (joinClass_eq_mk R A hd ?_).symm
    rw [FramedLink.support_union, FramedLink.support_map_eq_self _ hPfix,
      FramedLink.support_map_eq_self _ hQfix]
  have h0 : B (SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
      (SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) =
        SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
    rw [SkeinModule.union₂_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]
  rw [← h1, hs, ht, LinearMap.map_smul₂, map_smul, h0, smul_smul]

end Skein

end Canon
