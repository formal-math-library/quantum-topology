import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Pairing an open piece of a manifold with links outside it

A link inside an open subset is a link of that open submanifold. A finite family of links outside
the subset pairs with its skein module: each class goes to the family of its unions with the
links. The value on a link moved into the subset is the class of the union in the manifold, as
long as the moves keep the two links apart.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The inclusion of an open subset is an immersion. -/
lemma injective_mfderiv_opens_val_of_isManifold (U : TopologicalSpace.Opens M) (x : U) :
    Injective (mfderiv I I (Subtype.val : U → M) x) :=
  ((U.isLocalDiffeomorph_val (I := I) (n := 1) x).mfderivToContinuousLinearEquiv
    one_ne_zero).injective

/-- A family of injective immersions that preserves an open subset restricts to it. -/
theorem exists_restrict_family (U : TopologicalSpace.Opens M) {k : ℝ → M → M}
    (hk : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => k p.1 p.2) (hinj : ∀ s, Injective (k s))
    (himm : ∀ s x, Injective (mfderiv I I (k s) x)) (hmaps : ∀ s, ∀ x ∈ U, k s x ∈ U) :
    ∃ k' : ℝ → U → U, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × U => k' p.1 p.2) ∧
      (∀ s, Injective (k' s)) ∧ (∀ s x, Injective (mfderiv I I (k' s) x)) ∧
      ∀ s x, (k' s x : M) = k s x := by
  set k' : ℝ → U → U := fun s x => ⟨k s x, hmaps s x x.2⟩
  have hk' : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × U => k' p.1 p.2 :=
    (ContMDiff.subtypeVal_comp_iff _ _).1
      (hk.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)))
  refine ⟨k', hk', fun s x y h => Subtype.ext (hinj s (congrArg Subtype.val h)), fun s x => ?_,
    fun s x => rfl⟩
  have hk's : MDifferentiableAt I I (k' s) x :=
    (hk'.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x
  have hks : MDifferentiableAt I I (k s) (x : M) :=
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
  have hval : ∀ y : U, MDifferentiableAt I I (Subtype.val : U → M) y :=
    fun y => contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) y
  have h1 := mfderiv_comp x (hval (k' s x)) hk's
  have h2 := mfderiv_comp x hks (hval x)
  rw [show (Subtype.val ∘ k' s : U → M) = k s ∘ Subtype.val from rfl, h2] at h1
  refine Injective.of_comp (f := mfderiv I I (Subtype.val : U → M) (k' s x)) ?_
  have hc := congrArg DFunLike.coe h1
  simp only [ContinuousLinearMap.coe_comp] at hc
  exact hc ▸ (himm s x).comp (injective_mfderiv_opens_val_of_isManifold _ x)

/-- A framed link inside an open subset is the image of a framed link of that open submanifold. -/
theorem FramedLink.exists_map_val_eq (U : TopologicalSpace.Opens M) (L : FramedLink I M)
    (h : L.image ⊆ U) :
    ∃ L' : FramedLink I U, L'.map contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold U) = L := by
  obtain ⟨n, band, hband⟩ := L
  replace h : ∀ i t, (band i t).proj ∈ U := fun i t =>
    h (proj_band_mem_image ⟨n, band, hband⟩ i t)
  rcases isEmpty_or_nonempty U with hU | hU
  · have : IsEmpty (Fin n) := ⟨fun i => hU.elim ⟨_, h i 0⟩⟩
    refine ⟨⟨n, fun i => isEmptyElim i, ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩⟩, ?_⟩
    simp only [FramedLink.map, FramedLink.mk.injEq, heq_eq_eq, true_and]
    exact funext fun i => isEmptyElim i
  set r : M → U := invFun Subtype.val with hr
  have hrval : ∀ x : U, r x = x := leftInverse_invFun Subtype.val_injective
  have hrs : ContMDiffOn I I ∞ r U := fun x hx => by
    refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_)
    rw [show (fun y : U => r y) = id from funext hrval]
    exact contMDiffAt_id
  have hmap : ∀ p : TangentBundle I M, p.proj ∈ U →
      tangentMap I I (Subtype.val : U → M) (tangentMap I I r p) = p := fun p hp => by
    have h1 : MDifferentiableAt I I r p.proj :=
      ((hrs p.proj hp).contMDiffAt (U.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I I (Subtype.val : U → M) (r p.proj) :=
      contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
    rw [← tangentMap_comp_at p h2 h1]
    have he : Subtype.val ∘ r =ᶠ[nhds p.proj] id :=
      Filter.eventually_of_mem (U.isOpen.mem_nhds hp) fun y hy => congrArg Subtype.val (hrval ⟨y,
        hy⟩)
    rw [tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
    rfl
  have hon : ContMDiffOn I.tangent I.tangent ∞ (tangentMap I I r)
      (Bundle.TotalSpace.proj ⁻¹' (U : Set M)) :=
    (hrs.contMDiffOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffWithinAt hp)
        (((hrs p.proj hp).contMDiffAt (U.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  have hs : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => tangentMap I I r (band i t) := fun i =>
    hon.comp_contMDiff (hband.smooth i) (h i)
  have hb : (fun i t => tangentMap I I (Subtype.val : U → M) (tangentMap I I r (band i t))) =
    band :=
    funext fun i => funext fun t => hmap _ (h i t)
  refine ⟨⟨n, fun i t => tangentMap I I r (band i t), .of_map hs contMDiff_subtype_val
    Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U) (by rw [hb]; exact hband)⟩,
    ?_⟩
  simp only [FramedLink.map, FramedLink.mk.injEq, heq_eq_eq, true_and]
  exact hb

namespace Skein

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} (R : Type*) [CommRing R] (A : Rˣ)
  (U : TopologicalSpace.Opens M) {B : Type*} (b : B → FramedLink I M)
  (hb : ∀ i, Disjoint (b i).image U)

/-- The pairing of the skein module of an open piece with a family of links outside it. -/
def pairingMap : SkeinModule (o.restrict U) R A →ₗ[R] B → SkeinModule o R A :=
  LinearMap.pi fun i => SkeinModule.unionMap R A contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict U) (b i) (by rw [Subtype.range_coe]; exact hb i)

variable {R A U b}

/-- The pairing sends a link to its unions. -/
lemma pairingMap_mk (L : FramedLink I U) (i : B) :
    pairingMap R A U b hb (SkeinModule.mk (o.restrict U) R A L) i =
      SkeinModule.mk o R A ((L.map contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold U)).union (b i)
        (L.disjoint_image_map contMDiff_subtype_val Subtype.val_injective
          (injective_mfderiv_opens_val_of_isManifold U)
          (by rw [Subtype.range_coe]; exact hb i))) := by
  rw [pairingMap, LinearMap.pi_apply, SkeinModule.unionMap_mk]

variable [T2Space M]

/-- A link carried into the open piece by a family of embeddings has as pairing the classes of
its unions with the links, when each link is carried to the paired one by a family that never
meets the first. -/
theorem exists_pairingMap_eq (x : FramedLink I M) {g : ℝ → M → M}
    (hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s p, Injective (mfderiv I I (g s) p))
    (hg0 : g 0 = id) (hgU : g 1 '' x.image ⊆ U)
    {b₀ : B → FramedLink I M} {k : B → ℝ → M → M}
    (hk : ∀ i, ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => k i p.1 p.2)
    (hkinj : ∀ i s, Injective (k i s)) (hkimm : ∀ i s p, Injective (mfderiv I I (k i s) p))
    (hk0 : ∀ i, k i 0 = id) (hk1 : ∀ i, (b i).support = tangentMap I I (k i 1) '' (b₀ i).support)
    (hd : ∀ i s, Disjoint (g s '' x.image) (k i s '' (b₀ i).image))
    (hd₀ : ∀ i, Disjoint x.image (b₀ i).image) :
    ∃ x' : FramedLink I U, x'.map contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold U) =
          x.map (f := g 1) (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1) ∧
      ∀ i, pairingMap R A U b hb (SkeinModule.mk (o.restrict U) R A x') i =
        SkeinModule.mk o R A (x.union (b₀ i) (hd₀ i)) := by
  have hs : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hks : ∀ i s, ContMDiff I I ∞ (k i s) := fun i s =>
    (hk i).comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨x', hx'⟩ := (x.map (hs 1) (hinj 1) (himm 1)).exists_map_val_eq U
    (by rw [FramedLink.image_map]; exact hgU)
  refine ⟨x', hx', fun i => ?_⟩
  have e₀ : Disjoint (x.map (hs 0) (hinj 0) (himm 0)).image
      ((b₀ i).map (hks i 0) (hkinj i 0) (hkimm i 0)).image := by
    rw [FramedLink.image_map, FramedLink.image_map]; exact hd i 0
  have e₁ : Disjoint (x.map (hs 1) (hinj 1) (himm 1)).image
      ((b₀ i).map (hks i 1) (hkinj i 1) (hkimm i 1)).image := by
    rw [FramedLink.image_map, FramedLink.image_map]; exact hd i 1
  have h₀ := FramedLink.isIsotopic_union_families x (b₀ i) hg (hk i) hinj (hkinj i) himm (hkimm i)
    (hd i) rfl rfl rfl rfl e₀ e₁
  rw [pairingMap_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ ?_ (.trans _ _ _ (.symm _ _ h₀) ?_))
  · refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, FramedLink.support_union, hx', hk1 i,
      FramedLink.support_map (b₀ i)]
  · refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map, hg0, hk0 i, tangentMap_id, image_id, image_id]

end Skein

end Canon
