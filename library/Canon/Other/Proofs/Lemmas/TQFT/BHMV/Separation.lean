import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Components
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceJoin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The links of the handlebodies separate their state space

A combination of links in a compact part of standard handlebodies is zero in the state space as
soon as it pairs to zero with every link of the handlebodies outside that part. For one handlebody
the outer links are pushed inside; for several, links of the separate handlebodies pair as the
products of the separate pairings, which is enough over a field.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

variable {genera : List ℕ}

/-- A link of the standard handlebodies as a link of space. -/
abbrev inSpace (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  L.map contMDiff_subtype_val Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv

/-- The points of a link of the handlebodies in space lie in the handlebodies. -/
lemma image_inSpace_subset (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    (inSpace L).image ⊆ standardHandlebodyUnion genera := by
  rw [inSpace, FramedLink.image_map]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- A link of space inside the handlebodies is one of their links. -/
lemma exists_inSpace_eq {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : K.image ⊆ standardHandlebodyUnion genera) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera), inSpace L = K :=
  FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) K (by rwa [Subtype.range_coe_subtype])

variable {R : Type*} [CommRing R] (A : Rˣ)

open Skein (joinClass joinClass_eq joinClass_eq_mk joinClass_of_separated)

variable (R) in
/-- Every link of space is a multiple of the empty link in the skein module. -/
def SpanSpace : Prop :=
  ∀ K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), ∃ t : R,
    SkeinModule.mk (standardOrientation 3) R A K = t • SkeinModule.mk _ R A
        (FramedLink.emptyLink _ _)

/-- The pairing of a vector of a link with a link outside the handlebodies. -/
lemma unionMap_eq_joinClass (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))) :
    SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
        (U := standardHandlebodyUnion genera)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
      (SkeinModule.mk _ R A L) = joinClass R A (inSpace L) K := by
  rw [SkeinModule.unionMap_mk, joinClass_eq]

/-- A combination of vectors of links is zero if it pairs to zero with every outer link. -/
lemma sum_vector_eq_zero_of_forall {ι : Type*} [Fintype ι] (r : ι → R)
    (L : ι → FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (h : ∀ K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) →
      ∑ i, r i • joinClass R A (inSpace (L i)) K = 0) :
    ∑ i, r i • bhmvStateSpace.vector R A (L i) = 0 := by
  simp only [bhmvStateSpace.vector, ← Submodule.mkQ_apply, ← map_smul, ← map_sum]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine mem_pairingRadical.2 fun K hK => ?_
  simp only [map_sum, map_smul, unionMap_eq_joinClass]
  exact h K (by rwa [Subtype.range_coe_subtype] at hK)

/-- Pushing an outer link into a handlebody does not change its pairings with links of a compact
part which it avoids on the way. -/
lemma exists_joinClass_eq (g : ℕ) {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsCompact D)
    (hDU : D ⊆ standardHandlebodyUnion [g]) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ a : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), Disjoint (inSpace a).image D ∧
      ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), (inSpace L).image ⊆ D →
        joinClass R A (inSpace L) K = joinClass R A (inSpace L) (inSpace a) := by
  obtain ⟨G, hG, hav, hin⟩ := exists_push_outside g hD hDU K hK
  let K' := K.map (hG.contDiff_member 1).contMDiff (hG.injective 1) (hG.injective_mfderiv 1)
  have hK' : K'.image = G 1 '' K.image := FramedLink.image_map ..
  obtain ⟨a, ha⟩ := exists_inSpace_eq (K := K') (genera := [g])
    (hK'.trans_subset (image_subset_iff.2 fun p hp => hin p hp))
  refine ⟨a, ?_, fun L hL => ?_⟩
  · rw [ha, hK', disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hD'
    exact hav 1 p hp hD'
  · have hd : Disjoint (inSpace L).image K.image :=
      (hK.mono_right (hL.trans hDU)).symm
    have hd' : Disjoint (inSpace L).image K'.image := by
      rw [hK', disjoint_right]
      rintro _ ⟨p, hp, rfl⟩ hL'
      exact hav 1 p hp (hL hL')
    rw [ha, joinClass_eq R A hd, joinClass_eq R A hd']
    refine SkeinModule.mk_eq_mk_of_isIsotopic ?_
    have hid : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3)
        (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x) := fun x => by
      rw [mfderiv_id]; exact Function.injective_id
    have key := (inSpace L).isIsotopic_union_families K (g := fun _ => id) (g' := G)
      contMDiff_snd hG.contMDiff_family (fun _ => Function.injective_id) hG.injective
      (fun _ => hid) hG.injective_mfderiv
      (fun s => by
        rw [image_id, disjoint_right]
        rintro _ ⟨p, hp, rfl⟩ hL'
        exact hav s p hp (hL hL'))
      (f₀ := id) (f₁ := id) (f₀' := id) (f₁' := G 1) rfl rfl hG.zero rfl
      (hf₀ := contMDiff_id) (hi₀ := Function.injective_id) (hd₀ := hid)
      (hf₁ := contMDiff_id) (hi₁ := Function.injective_id) (hd₁ := hid)
      (hf₀' := contMDiff_id) (hi₀' := Function.injective_id) (hd₀' := hid)
      (hf₁' := (hG.contDiff_member 1).contMDiff) (hi₁' := hG.injective 1)
      (hd₁' := hG.injective_mfderiv 1)
      (by simpa only [FramedLink.map_id_eq] using hd)
      (by simpa only [FramedLink.map_id_eq] using hd')
    simpa only [FramedLink.map_id_eq] using key

/-- The framed points in space of a split link. -/
lemma support_inSpace_split {g : ℕ} {l : List ℕ}
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))}
    {L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    (h : L.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' L₁.support ∪
      tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' L₂.support) :
    (inSpace L).support = (inSpace L₁).support ∪ tangentMap (𝓡 3) (𝓡 3) raiseTwo ''
      (inSpace L₂).support := by
  have hv := (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion (g :: l))
    (n := ∞)).mdifferentiable (by simp)
  rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, h, image_union,
    ← image_comp, ← tangentMap_comp hv ((contMDiff_firstIncl g l).mdifferentiable (by simp)),
    ← image_comp, ← tangentMap_comp hv ((contMDiff_restIncl g l).mdifferentiable (by simp)),
    ← image_comp, ← tangentMap_comp (contMDiff_raiseTwo.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))]
  rfl

/-- A link of the first handlebody and one of the others form one link of them all. -/
lemma exists_join (g : ℕ) (l : List ℕ) (L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l)),
      L.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' L₁.support ∪
        tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' L₂.support := by
  refine ⟨(L₁.map (contMDiff_firstIncl g l) (firstIncl_injective g l)
      (isOrientationPreserving_firstIncl g l).injective_mfderiv).union
    (L₂.map (contMDiff_restIncl g l) (restIncl_injective g l)
      (isOrientationPreserving_restIncl g l).injective_mfderiv) ?_, ?_⟩
  · rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_range_firstIncl_restIncl g l).mono (image_subset_range _ _)
      (image_subset_range _ _)
  · rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]

/-- Two links of the first handlebody and two of the others pair as the product of the two
pairings. -/
lemma joinClass_split {g : ℕ} {l : List ℕ}
    {L K : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))}
    {L₁ K₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {L₂ K₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    (hL : L.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' L₁.support ∪
      tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' L₂.support)
    (hK : K.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' K₁.support ∪
      tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' K₂.support)
    (h₁ : Disjoint (inSpace L₁).image (inSpace K₁).image)
    (h₂ : Disjoint (inSpace L₂).image (inSpace K₂).image) {s t : R}
    (hs : joinClass R A (inSpace L₁) (inSpace K₁) = s • SkeinModule.mk _ R A
        (FramedLink.emptyLink _ _))
    (ht : joinClass R A (inSpace L₂) (inSpace K₂) =
      t • SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) :
    joinClass R A (inSpace L) (inSpace K) =
      (s * t) • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  have hrinj : Function.Injective raiseTwo := fun _ _ h => add_right_cancel h
  let P := (inSpace L₁).union (inSpace K₁) h₁
  let Q₀ := (inSpace L₂).union (inSpace K₂) h₂
  let Q := Q₀.map contMDiff_raiseTwo hrinj
    isOrientationPreserving_raiseTwo.injective_mfderiv
  rw [joinClass_eq R A h₁] at hs
  rw [joinClass_eq R A h₂] at ht
  have htQ : SkeinModule.mk (standardOrientation 3) R A Q =
      t • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
    have h := congrArg (SkeinModule.map R A contMDiff_raiseTwo hrinj
      isOrientationPreserving_raiseTwo) ht
    rw [map_smul, SkeinModule.map_mk, SkeinModule.map_mk] at h
    refine h.trans (congrArg (t • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_)))
    rw [FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]
  have hP : ∀ x ∈ P.image, x 2 < 1 := fun x hx => by
    rw [FramedLink.image_union] at hx
    obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1
      (hx.elim (fun h => image_inSpace_subset L₁ h) fun h => image_inSpace_subset K₁ h)
    obtain ⟨k, hk0⟩ := k
    obtain rfl : k = 0 := by simpa using hk0
    simpa using hk.2
  have hQ : ∀ x ∈ Q.image, (3 / 2 : ℝ) < x 2 := fun x hx => by
    rw [FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [FramedLink.image_union] at hy
    obtain ⟨k, -, -, hk⟩ := mem_standardHandlebodyUnion.1
      (hy.elim (fun h => image_inSpace_subset L₂ h) fun h => image_inSpace_subset K₂ h)
    have : (0 : ℝ) ≤ 2 * ((k : ℕ) : ℝ) := by positivity
    have := hk.1
    simp [raiseTwo]
    linarith
  have hPQ : Disjoint P.image Q.image := disjoint_left.2 fun x hx hx' => by
    linarith [hP x hx, hQ x hx']
  have hS : (inSpace L).support ∪ (inSpace K).support = P.support ∪ Q.support := by
    rw [support_inSpace_split hL, support_inSpace_split hK, FramedLink.support_union,
      show Q.support = _ from FramedLink.support_map .., FramedLink.support_union, image_union,
      union_union_union_comm]
  have hLK : Disjoint (inSpace L).image (inSpace K).image := by
    have hQi : Q.image = raiseTwo '' (inSpace L₂).image ∪ raiseTwo '' (inSpace K₂).image := by
      rw [FramedLink.image_map, FramedLink.image_union, image_union]
    have hi : ∀ {M : FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l))} {M₁ M₂},
        M.support = tangentMap (𝓡 3) (𝓡 3) (firstIncl g l) '' M₁.support ∪
          tangentMap (𝓡 3) (𝓡 3) (restIncl g l) '' M₂.support →
        (inSpace M).image = (inSpace M₁).image ∪ raiseTwo '' (inSpace M₂).image :=
            fun {M M₁ M₂} h =>
      by
      simp only [FramedLink.image, support_inSpace_split h, image_union, image_image]
      rfl
    rw [hi hL, hi hK]
    rw [FramedLink.image_union, hQi, disjoint_union_left, disjoint_union_right,
      disjoint_union_right] at hPQ
    refine ((h₁.union_right hPQ.1.2).union_left (hPQ.2.1.symm.union_right ?_))
    exact (disjoint_image_iff hrinj).2 h₂
  rw [joinClass_eq_mk R A hLK (U := P.union Q hPQ)
      ((FramedLink.support_union ..).trans hS.symm), ← joinClass_eq R A hPQ]
  exact joinClass_of_separated R A (by norm_num : (1 : ℝ) < 3 / 2) hP hQ hs htQ

section Field

variable {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ}

/-- A combination of links in a compact part of the handlebodies is zero in the state space if it
pairs to zero with every link of the handlebodies outside that part. -/
theorem sum_vector_eq_zero_of_inner (hspan : SpanSpace 𝕜 A) :
    ∀ (genera : List ℕ) {ι : Type} [Fintype ι] (r : ι → 𝕜)
      (L : ι → FramedLink (𝓡 3) (standardHandlebodyUnion genera))
      (D : Set (EuclideanSpace ℝ (Fin 3))), IsCompact D → D ⊆ standardHandlebodyUnion genera →
      (∀ i, (inSpace (L i)).image ⊆ D) →
      (∀ a : FramedLink (𝓡 3) (standardHandlebodyUnion genera), Disjoint (inSpace a).image D →
        ∑ i, r i • joinClass 𝕜 A (inSpace (L i)) (inSpace a) = 0) →
      ∑ i, r i • bhmvStateSpace.vector 𝕜 A (L i) = 0 := by
  have single : ∀ (g : ℕ) {ι : Type} [Fintype ι] (r : ι → 𝕜)
      (L : ι → FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
      (D : Set (EuclideanSpace ℝ (Fin 3))), IsCompact D → D ⊆ standardHandlebodyUnion [g] →
      (∀ i, (inSpace (L i)).image ⊆ D) →
      (∀ a : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), Disjoint (inSpace a).image D →
        ∑ i, r i • joinClass 𝕜 A (inSpace (L i)) (inSpace a) = 0) →
      ∑ i, r i • bhmvStateSpace.vector 𝕜 A (L i) = 0 := by
    intro g ι _ r L D hD hDU hL h
    refine sum_vector_eq_zero_of_forall A r L fun K hK => ?_
    obtain ⟨a, ha, hpair⟩ := exists_joinClass_eq A g hD hDU K hK
    rw [← h a ha]
    exact Finset.sum_congr rfl fun i _ => by rw [hpair _ (hL i)]
  intro genera
  induction genera with
  | nil =>
    intro ι _ r L D hD hDU hL h
    refine sum_vector_eq_zero_of_forall A r L fun K hK => ?_
    obtain ⟨t, ht⟩ := hspan K
    have hempty : ∀ M : FramedLink (𝓡 3) (standardHandlebodyUnion []),
        (inSpace M).support = ∅ := fun M => eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨k, -⟩ := mem_standardHandlebodyUnion.1 (image_inSpace_subset M ⟨p, hp, rfl⟩)
      exact k.elim0
    have hval : ∀ i (M : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        joinClass 𝕜 A (inSpace (L i)) M = SkeinModule.mk _ 𝕜 A M := fun i M =>
      joinClass_eq_mk 𝕜 A (by simp [FramedLink.image, hempty (L i)]) (by simp [hempty (L i)])
    have h0 := h (FramedLink.emptyLink _ _) (by
      rw [FramedLink.image, hempty]
      simp)
    have hE : SkeinModule.mk (standardOrientation 3) 𝕜 A
        (inSpace (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion []))) =
          SkeinModule.mk _ 𝕜 A (FramedLink.emptyLink _ _) :=
      SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
        ((hempty _).trans (by simp [FramedLink.support, FramedLink.emptyLink])))
    simp only [hval, hE, ← Finset.sum_smul] at h0
    simp only [hval, ht, ← Finset.sum_smul]
    rw [smul_comm, h0, smul_zero]
  | cons g l ih =>
    intro ι _ r L D hD hDU hL h
    choose L₁ L₂ hvec hsup using fun i => exists_split g l 𝕜 A (L i)
    set D₁ := D \ lowerTwo ⁻¹' (standardHandlebodyUnion l : Set (EuclideanSpace ℝ (Fin 3)))
    set D₂ := lowerTwo '' (D \ standardHandlebodyUnion [g])
    have hcases : ∀ p ∈ D, p ∈ standardHandlebodyUnion [g] ∨
        lowerTwo p ∈ standardHandlebodyUnion l := fun p hp => (mem_union_cons g l).1 (hDU hp)
    have hexcl : ∀ p, p ∈ standardHandlebodyUnion [g] →
        lowerTwo p ∉ standardHandlebodyUnion l := fun p hp hp' =>
      disjoint_left.1 (disjoint_range_firstIncl_restIncl g l) ⟨⟨p, hp⟩, rfl⟩
        ⟨⟨_, hp'⟩, Subtype.ext (by simp [restIncl, firstIncl, raiseTwo, lowerTwo])⟩
    have hD₁ : IsCompact D₁ :=
      hD.diff ((standardHandlebodyUnion l).isOpen.preimage contMDiff_lowerTwo.continuous)
    have hD₁U : D₁ ⊆ standardHandlebodyUnion [g] := fun p hp =>
      (hcases p hp.1).resolve_right hp.2
    have hD₂ : IsCompact D₂ :=
      (hD.diff (standardHandlebodyUnion [g]).isOpen).image contMDiff_lowerTwo.continuous
    have hD₂U : D₂ ⊆ standardHandlebodyUnion l := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hcases p hp.1).resolve_left hp.2
    have himage : ∀ i, (inSpace (L i)).image =
        (inSpace (L₁ i)).image ∪ raiseTwo '' (inSpace (L₂ i)).image := fun i => by
      simp only [FramedLink.image, support_inSpace_split (hsup i), image_union, image_image]
      rfl
    have hL₁ : ∀ i, (inSpace (L₁ i)).image ⊆ D₁ := fun i p hp =>
      ⟨hL i (by rw [himage]; exact .inl hp), hexcl p (image_inSpace_subset _ hp)⟩
    have hL₂ : ∀ i, (inSpace (L₂ i)).image ⊆ D₂ := fun i q hq => by
      refine ⟨raiseTwo q, ⟨hL i (by rw [himage]; exact .inr (mem_image_of_mem _ hq)), fun hg => ?_⟩,
        by simp [lowerTwo, raiseTwo]⟩
      exact hexcl _ hg (by simpa [lowerTwo, raiseTwo] using image_inSpace_subset _ hq)
    set W := Submodule.span 𝕜 (range fun i => bhmvStateSpace.vector 𝕜 A (L₁ i))
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (finite_range _)
    let b := Module.finBasis 𝕜 W
    let x : ι → W := fun i =>
      ⟨bhmvStateSpace.vector 𝕜 A (L₁ i), Submodule.subset_span ⟨i, rfl⟩⟩
    have hY : ∀ k, ∑ i, (r i * b.repr (x i) k) • bhmvStateSpace.vector 𝕜 A (L₂ i) = 0 := by
      intro k
      refine ih _ L₂ D₂ hD₂ hD₂U hL₂ fun a₂ ha₂ => ?_
      choose t₂ ht₂ using fun i => hspan ((inSpace (L₂ i)).union (inSpace a₂)
        (ha₂.mono_right (hL₂ i)).symm)
      simp only [← joinClass_eq 𝕜 A] at ht₂
      have hX : ∑ i, (r i * t₂ i) • bhmvStateSpace.vector 𝕜 A (L₁ i) = 0 := by
        refine single g _ L₁ D₁ hD₁ hD₁U hL₁ fun a₁ ha₁ => ?_
        obtain ⟨a, hsa⟩ := exists_join g l a₁ a₂
        have ha : Disjoint (inSpace a).image D := by
          simp only [FramedLink.image, support_inSpace_split hsa, image_union, image_image,
            disjoint_union_left]
          refine ⟨disjoint_left.2 fun p hp hpD => ?_, disjoint_left.2 ?_⟩
          · exact disjoint_left.1 ha₁ hp ⟨hpD, hexcl p (image_inSpace_subset _ hp)⟩
          · rintro _ ⟨q, hq, rfl⟩ hpD
            have hq' : q.proj ∈ (inSpace a₂).image := ⟨q, hq, rfl⟩
            refine disjoint_left.1 ha₂ hq' ⟨_, ⟨hpD, fun hg => ?_⟩,
              show lowerTwo (raiseTwo q.proj) = q.proj by simp [lowerTwo, raiseTwo]⟩
            exact hexcl _ hg (show lowerTwo (raiseTwo q.proj) ∈ _ by
              simpa [lowerTwo, raiseTwo] using image_inSpace_subset _ hq')
        rw [← h a ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        have d₁ := (ha₁.mono_right (hL₁ i)).symm
        obtain ⟨t₁, ht₁⟩ := hspan ((inSpace (L₁ i)).union (inSpace a₁) d₁)
        rw [← joinClass_eq 𝕜 A] at ht₁
        rw [joinClass_split A (hsup i) hsa d₁ (ha₂.mono_right (hL₂ i)).symm ht₁ (ht₂ i), ht₁,
          smul_smul, smul_smul]
        ring_nf
      have hX' : ∑ i, (r i * t₂ i) • x i = 0 := Subtype.ext (by
        simpa [x] using hX)
      have hc : ∑ i, r i * t₂ i * b.repr (x i) k = 0 := by
        simpa using congrArg (fun v => b.repr v k) hX'
      simp only [ht₂, smul_smul, ← Finset.sum_smul]
      rw [show ∑ i, r i * b.repr (x i) k * t₂ i = 0 by
        rw [← hc]; exact Finset.sum_congr rfl fun i _ => by ring, zero_smul]
    calc ∑ i, r i • bhmvStateSpace.vector 𝕜 A (L i)
        = ∑ i, r i • splitQuot g l 𝕜 A (∑ k, b.repr (x i) k • (b k : bhmvStateSpace 𝕜 A [g]))
            (bhmvStateSpace.vector 𝕜 A (L₂ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hvec i]
          refine congrArg (fun v => r i • splitQuot g l 𝕜 A v _) ?_
          conv_lhs => rw [show bhmvStateSpace.vector 𝕜 A (L₁ i) = (x i : bhmvStateSpace 𝕜 A [g])
            from rfl, ← b.sum_repr (x i)]
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      _ = ∑ k, splitQuot g l 𝕜 A (b k)
            (∑ i, (r i * b.repr (x i) k) • bhmvStateSpace.vector 𝕜 A (L₂ i)) := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
            Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
      _ = 0 := by simp [hY]

end Field

section Collar

variable (R) in
/-- Pairing with a link outside the handlebodies, on their state space. -/
def outerPairing (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))) :
    bhmvStateSpace R A genera →ₗ[R] SkeinModule (standardOrientation 3) R A :=
  Submodule.liftQ _ (SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
      (U := standardHandlebodyUnion genera)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera) K
      (by rwa [Subtype.range_coe_subtype]))
    fun _ hx => LinearMap.mem_ker.2 (mem_pairingRadical.1 hx _ _)

/-- The pairing of the vector of a link with an outer link is the class of the two in space. -/
lemma outerPairing_vector (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))))
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    outerPairing R A K hK (bhmvStateSpace.vector R A L) = joinClass R A (inSpace L) K := by
  rw [bhmvStateSpace.vector, outerPairing, Submodule.liftQ_apply, unionMap_eq_joinClass]

variable (R) in
/-- Forgetting that a skein lies in the handlebodies, on their state space. -/
def emptyPairing (genera : List ℕ) :
    bhmvStateSpace R A genera →ₗ[R] SkeinModule (standardOrientation 3) R A :=
  outerPairing R A (FramedLink.emptyLink _ _)
    (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink])

/-- The empty pairing of the vector of a link is its class in space. -/
lemma emptyPairing_vector (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    emptyPairing R A genera (bhmvStateSpace.vector R A L) =
      SkeinModule.mk _ R A (inSpace L) := by
  rw [emptyPairing, outerPairing_vector]
  refine joinClass_eq_mk R A
      (by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]) ?_
  simp [FramedLink.support, FramedLink.emptyLink]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- A vector which every skein of a collar carries to a vector of empty pairing zero is zero. -/
theorem eq_zero_of_forall_emptyPairing_eq_zero {𝕜 : Type*} [Field 𝕜] {A : 𝕜ˣ}
    (hspan : SpanSpace 𝕜 A)
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o 𝕜 A L)))
    {v : bhmvStateSpace 𝕜 A genera}
    (hv : ∀ x, emptyPairing 𝕜 A genera (Φ x v) = 0) : v = 0 := by
  let a : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let S := {w : bhmvStateSpace 𝕜 A genera |
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      Disjoint L.image (c '' (univ ×ˢ Ici a)) ∧ bhmvStateSpace.vector 𝕜 A L = w}
  have hS : v ∈ Submodule.span 𝕜 S := by
    clear hv
    induction v using Submodule.Quotient.induction_on with | H z => ?_
    induction z using SkeinModule.induction_on with
    | h0 => exact zero_mem _
    | hadd x y hx hy => rw [Submodule.Quotient.mk_add]; exact add_mem hx hy
    | hmk t K =>
      rw [Submodule.Quotient.mk_smul]
      obtain ⟨K', hK', hd⟩ := hc.exists_vector_eq_disjoint (R := 𝕜) (A := A) a K
      exact Submodule.smul_mem _ t (Submodule.subset_span ⟨K', hd, hK'.symm⟩)
  obtain ⟨n, r, w, rfl⟩ := Submodule.mem_span_set'.1 hS
  choose L hLd hLw using fun i => (w i).2
  simp only [← hLw] at hv ⊢
  refine sum_vector_eq_zero_of_inner hspan genera r L
    (Subtype.val '' (c '' (univ ×ˢ Ioi a))ᶜ) ((hc.isCompact_compl a).image continuous_subtype_val)
    (by rintro _ ⟨q, -, rfl⟩; exact q.2) (fun i => ?_) fun K hK => ?_
  · rw [inSpace, FramedLink.image_map]
    refine image_mono fun p hp hp' => disjoint_left.1 (hLd i) hp ?_
    exact image_mono (prod_mono Subset.rfl Ioi_subset_Ici_self) hp'
  · rw [inSpace, FramedLink.image_map, disjoint_image_iff Subtype.val_injective,
      disjoint_compl_right_iff_subset] at hK
    obtain ⟨L₀, hL₀⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K
      (hK.trans (image_subset_range _ _))
    have hL₀a : L₀.image ⊆ univ ×ˢ Ioi a := fun p hp => by
      obtain ⟨q, hq, hqp⟩ := hK (show c p ∈ K.image by
        rw [← hL₀, FramedLink.image_map]; exact mem_image_of_mem c hp)
      exact hc.injective hqp ▸ hq
    rw [← hv (SkeinAlgebra.mk o 𝕜 A L₀)]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (r i • ·) ?_
    have hd : Disjoint (L₀.map hc.contMDiff hc.injective hc.injective_mfderiv).image
        (L i).image := by
      rw [FramedLink.image_map]
      exact ((hLd i).mono_right
        (image_mono (hL₀a.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
    rw [hΦ L₀ a (L i) hL₀a (hLd i) hd, emptyPairing_vector]
    have hd' : Disjoint (inSpace (L i)).image (inSpace K).image := by
      rw [inSpace, inSpace, FramedLink.image_map, FramedLink.image_map,
        disjoint_image_iff Subtype.val_injective, ← hL₀]
      exact hd.symm
    refine joinClass_eq_mk 𝕜 A hd' ?_
    rw [inSpace, inSpace, inSpace, FramedLink.support_map, FramedLink.support_map,
      FramedLink.support_map, FramedLink.support_union, image_union, ← hL₀, union_comm]

end Collar

end Canon.BHMVPlanar
