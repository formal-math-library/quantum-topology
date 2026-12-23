import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# Skeins of a collar given by loops near the boundary

A kind of loop near the boundary of the standard handlebodies consists of shapes, closed under
blending, with a relation "avoids" which every compact part of the handlebodies admits. All loops
of one kind which avoid a large compact part are isotopic in a collar of the boundary, so they
define one skein of the collar, and it acts by adding any loop of the kind which avoids the link
it acts on.

## Main results

* `Canon.BHMVPlanar.LoopKind.adds_of_avoids`, `Canon.BHMVPlanar.LoopKind.exists_apply_vector`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)

/-- A kind of loop near the boundary: shapes placed in space by a map, and when such a loop avoids
a part of the handlebodies. -/
structure LoopKind (genera : List ℕ) where
  /-- The map which places the loops in space. -/
  toFun : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ toFun
  injective : Injective toFun
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) toFun x)
  /-- The shapes of the kind. -/
  Allowed : LoopShape → Prop
  /-- When the loop of a shape avoids a set. -/
  Avoids : LoopShape → Set (EuclideanSpace ℝ (Fin 3)) → Prop
  allowed_blend : ∀ {S T}, Allowed S → Allowed T → ∀ s, Allowed (S.blend T s)
  avoids_blend : ∀ {S T D}, Avoids S D → Avoids T D → ∀ s, Avoids (S.blend T s) D
  avoids_mono : ∀ {S D D'}, D ⊆ D' → Avoids S D' → Avoids S D
  avoids_of_forall : ∀ {S D}, (∀ x ∈ D, Avoids S {x}) → Avoids S D
  image_subset : ∀ {S}, Allowed S → toFun '' S.curve ⊆ standardHandlebodyUnion genera
  disjoint : ∀ {S D}, Allowed S → Avoids S D → Disjoint (toFun '' S.curve) D
  exists_avoids : ∀ {D}, IsCompact D → D ⊆ standardHandlebodyUnion genera →
    ∃ S, Allowed S ∧ Avoids S D

namespace LoopKind

variable {genera : List ℕ} (κ : LoopKind genera)

/-- The framed points of the loop of a shape. -/
def support (S : LoopShape) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  tangentMap (𝓡 3) (𝓡 3) κ.toFun '' (Skein.Closure.lift '' S.curve)

/-- The loop of a shape as a link of space. -/
def link (S : LoopShape) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (LoopShape.link ![S] (LoopShape.isSeparated_of_subsingleton _)).map κ.contMDiff κ.injective
      κ.injective_mfderiv

lemma support_link (S : LoopShape) : (κ.link S).support = κ.support S := by
  rw [link, FramedLink.support_map, LoopShape.support_link, support]
  congr 2
  ext x
  simp

lemma proj_support (S : LoopShape) :
    Bundle.TotalSpace.proj '' κ.support S = κ.toFun '' S.curve := by
  rw [support, image_image, image_image]
  rfl

lemma image_link (S : LoopShape) : (κ.link S).image = κ.toFun '' S.curve := by
  rw [FramedLink.image, κ.support_link, proj_support]

/-- Loops of two shapes, together with a link which all the blends avoid, are isotopic inside any
open piece of space which holds the blends. -/
lemma isIsotopic_of_blend {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N] [Nonempty N]
    {j : N → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff J (𝓡 3) ∞ j) (hji : Injective j)
    (hjd : ∀ p, Bijective (mfderiv J (𝓡 3) j p)) {S T : LoopShape}
    (hr : ∀ s, κ.toFun '' (S.blend T s).curve ⊆ range j) {L L' : FramedLink J N}
    (hL : tangentMap J (𝓡 3) j '' L.support = κ.support S)
    (hL' : tangentMap J (𝓡 3) j '' L'.support = κ.support T) (K : FramedLink J N)
    (hd : ∀ s, Disjoint (κ.toFun '' (S.blend T s).curve) (j '' K.image))
    (d : Disjoint L.image K.image) (d' : Disjoint L'.image K.image) :
    (L.union K d).IsIsotopic (L'.union K d') := by
  have hb := LoopShape.isSmoothFamily_blend (n := 1) (S := ![S]) (T := ![T]) fun s =>
    LoopShape.isSeparated_of_subsingleton _
  have hΦ := hb.map κ.contMDiff κ.injective κ.injective_mfderiv
  have hsupp : ∀ s, (hΦ.member s).support = κ.support (S.blend T s) := fun s => by
    rw [support, ← LoopShape.range_band, ← range_comp]
    ext x
    simp [FramedLink.support, FramedLink.IsSmoothFamily.member]
  have himg : ∀ s, (hΦ.member s).image = κ.toFun '' (S.blend T s).curve := fun s => by
    rw [FramedLink.image, hsupp, proj_support]
  obtain ⟨Ψ, hΨ, hm⟩ := hΦ.exists_lift hj hji hjd fun s => (himg s).trans_subset (hr s)
  have hinj := injective_tangentMap hji fun p => (hjd p).injective
  have himgΨ : ∀ s, j '' (hΨ.member s).image = (hΦ.member s).image := fun s => by
    rw [FramedLink.image, FramedLink.image, ← hm, image_image, image_image]
    rfl
  have hdΨ : ∀ s, Disjoint (hΨ.member s).image K.image := fun s => by
    rw [← disjoint_image_iff hji, himgΨ, himg]
    exact hd s
  have e : ∀ (L₁ : FramedLink J N) (s : ℝ) (d₁ : Disjoint L₁.image K.image),
      tangentMap J (𝓡 3) j '' L₁.support = κ.support (S.blend T s) →
        (L₁.union K d₁).IsIsotopic ((hΨ.member s).union K (hdΨ s)) := fun L₁ s d₁ h₁ => by
    refine FramedLink.isIsotopic_of_support_eq ?_
    rw [FramedLink.support_union, FramedLink.support_union,
      hinj.image_injective (h₁.trans ((hsupp s).symm.trans (hm s).symm))]
  exact .trans _ _ _ (e L 0 d (by rw [hL, LoopShape.blend_zero]))
    (.trans _ _ _ (hΨ.isIsotopic_union K hdΨ)
      (.symm _ _ (e L' 1 d' (by rw [hL', LoopShape.blend_one]))))

/-- An operator of the state space adds a loop of the kind to the vector of every link: any loop
of the kind which avoids the link. -/
def Adds {R : Type*} [CommRing R] {A : Rˣ} (T : Module.End R (bhmvStateSpace R A genera)) : Prop :=
  ∀ (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (S : LoopShape), κ.Allowed S →
    κ.Avoids S (inSpace K).image →
      ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
        (inSpace L).support = κ.support S ∪ (inSpace K).support ∧
          T (bhmvStateSpace.vector R A K) = bhmvStateSpace.vector R A L

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

omit [CompactSpace F] in
/-- The skein of a loop of the kind in the collar, which avoids the part outside a level, adds to
the vector of a link any loop of the kind avoiding the link. -/
theorem adds_of_avoids
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L))) {a₀ : openUnitInterval}
    {S₀ : LoopShape} (hS₀ : κ.Allowed S₀)
    (hS₀D : κ.Avoids S₀ (Subtype.val '' (c '' (univ ×ˢ Ioi a₀))ᶜ))
    {L₀ : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL₀ : tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ c) '' L₀.support = κ.support S₀) :
    κ.Adds (Φ (SkeinAlgebra.mk o R A L₀)) := by
  have : T2Space (F × openUnitInterval) :=
    T2Space.of_injective_continuous hc.injective hc.contMDiff.continuous
  let j : F × openUnitInterval → EuclideanSpace ℝ (Fin 3) := Subtype.val ∘ c
  have hj : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ j := contMDiff_subtype_val.comp hc.contMDiff
  have hji : Injective j := Subtype.val_injective.comp hc.injective
  have hjd : ∀ p, Bijective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) j p) := fun p => by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ (c p)).comp
      (hc.bijective_mfderiv p)
  let out : openUnitInterval → Set (EuclideanSpace ℝ (Fin 3)) := fun a =>
    Subtype.val '' (c '' (univ ×ˢ Ioi a))ᶜ
  have hout : ∀ a, IsCompact (out a) ∧ out a ⊆ standardHandlebodyUnion genera := fun a =>
    ⟨(hc.isCompact_compl a).image continuous_subtype_val, by rintro _ ⟨q, -, rfl⟩; exact q.2⟩
  -- a loop avoiding the part outside a level lies in the collar above it
  have hlift : ∀ {S a}, κ.Allowed S → κ.Avoids S (out a) →
      κ.toFun '' S.curve ⊆ j '' (univ ×ˢ Ioi a) := fun {S a} hS hav p hp => by
    have hpU := κ.image_subset hS hp
    have hnot : (⟨p, hpU⟩ : standardHandlebodyUnion genera) ∈ c '' (univ ×ˢ Ioi a) := by
      by_contra hn
      exact disjoint_left.1 (κ.disjoint hS hav) hp ⟨⟨p, hpU⟩, hn, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hnot
    exact ⟨q, hq, congrArg Subtype.val hqp⟩
  have hpull : ∀ {S a}, κ.Allowed S → κ.Avoids S (out a) →
      ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
        tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) j '' L.support = κ.support S ∧
          L.image ⊆ univ ×ˢ Ioi a := fun {S a} hS hav => by
    obtain ⟨L, hL⟩ := FramedLink.exists_map_eq hj hji hjd (κ.link S)
      (by rw [image_link]; exact (hlift hS hav).trans (image_subset_range _ _))
    refine ⟨L, by rw [← κ.support_link, ← hL, FramedLink.support_map], fun p hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hlift hS hav (show j p ∈ κ.toFun '' S.curve by
      rw [← image_link, ← hL, FramedLink.image_map]
      exact mem_image_of_mem j hp)
    exact hji hqp ▸ hq
  intro K S hS hSK
  have hK : IsCompact (inSpace K).image := FramedLink.isCompact_image _
  obtain ⟨t, ht⟩ := hc.exists_disjoint K.image (FramedLink.isCompact_image _)
  let a : openUnitInterval :=
    ⟨max ((1 + t : ℝ) / 2) a₀, lt_max_of_lt_right a₀.2.1,
      max_lt (by linarith [t.2.2]) a₀.2.2⟩
  obtain ⟨T, hT, hTD⟩ := κ.exists_avoids ((hout a).1.union hK)
    (union_subset (hout a).2 (image_inSpace_subset K))
  have hTa := κ.avoids_mono subset_union_left hTD
  have hTK := κ.avoids_mono subset_union_right hTD
  have houta : out a₀ ⊆ out a := image_mono (compl_subset_compl.2 (image_mono
    (prod_mono Subset.rfl (Ioi_subset_Ioi (le_max_right ((1 + t : ℝ) / 2) (a₀ : ℝ))))))
  obtain ⟨L₁, hL₁, hL₁a⟩ := hpull hT hTa
  have hne : Nonempty (F × openUnitInterval) := by
    obtain ⟨q, -, -⟩ := hlift hS₀ hS₀D
      (mem_image_of_mem _ (S₀.proj_band_mem_curve 0))
    exact ⟨q⟩
  have he : (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).image = ∅ := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  have h01 : L₀.IsIsotopic L₁ := by
    have hav : ∀ s, κ.Avoids (S₀.blend T s) (out a₀) := fun s =>
      κ.avoids_blend hS₀D (κ.avoids_mono houta hTa) s
    have d₀ : Disjoint L₀.image (FramedLink.emptyLink (I.prod 𝓘(ℝ))
        (F × openUnitInterval)).image := by
      simp [he]
    have d₁ : Disjoint L₁.image (FramedLink.emptyLink (I.prod 𝓘(ℝ))
        (F × openUnitInterval)).image := by
      simp [he]
    have h := κ.isIsotopic_of_blend hj hji hjd (fun s => (hlift (κ.allowed_blend hS₀ hT s)
      (hav s)).trans (image_subset_range _ _)) hL₀ hL₁ (FramedLink.emptyLink _ _)
      (fun s => by simp [he]) d₀ d₁
    refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
      (.trans _ _ _ h (FramedLink.isIsotopic_of_support_eq ?_)) <;>
      · rw [FramedLink.support_union]
        simp [FramedLink.support, FramedLink.emptyLink]
  rw [SkeinAlgebra.mk_eq_of_isIsotopic o R A h01]
  have hKa : Disjoint K.image (c '' (univ ×ˢ Ici a)) :=
    ht.mono_right (image_mono (prod_mono Subset.rfl
      (Ici_subset_Ioi.2 (show (t : ℝ) < max ((1 + t : ℝ) / 2) a₀ from
        lt_max_of_lt_left (by linarith [t.2.2])))))
  have d₁ : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
    rw [FramedLink.image_map]
    exact (hKa.mono_right (image_mono (hL₁a.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))).symm
  have hT₁ : tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)) ''
        (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).support = κ.support T := by
    rw [FramedLink.support_map, ← hL₁, image_image]
    refine image_congr fun p _ => ?_
    rw [tangentMap_comp (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      (hc.contMDiff.mdifferentiable (by simp))]
    rfl
  obtain ⟨M, hM⟩ := exists_inSpace_eq (genera := genera) (K := κ.link S)
    (by rw [image_link]; exact κ.image_subset hS)
  have hMS : tangentMap (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)) '' M.support =
        κ.support S := by
    rw [← κ.support_link, ← hM, inSpace, FramedLink.support_map]
  have dM : Disjoint M.image K.image := by
    rw [← disjoint_image_iff Subtype.val_injective, ← FramedLink.image_map _ contMDiff_subtype_val
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation
        genera).injective_mfderiv]
    rw [show M.map _ _ _ = κ.link S from hM, image_link]
    exact (κ.disjoint hS hSK).mono_right (by rw [inSpace, FramedLink.image_map])
  refine ⟨M.union K dM, ?_, ?_⟩
  · rw [inSpace, inSpace, FramedLink.support_map, FramedLink.support_union, image_union, hMS,
      FramedLink.support_map]
  · rw [hΦ L₁ a K hL₁a hKa d₁]
    have : Nonempty (standardHandlebodyUnion genera) :=
      ⟨⟨_, image_inSpace_subset M (hM.symm ▸ (κ.image_link S).symm ▸
        mem_image_of_mem _ (S.proj_band_mem_curve 0))⟩⟩
    refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
    refine κ.isIsotopic_of_blend contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.bijective_differential_val _)
      (fun s => (κ.image_subset (κ.allowed_blend hT hS s)).trans fun p hp => ⟨⟨p, hp⟩, rfl⟩)
      hT₁ hMS K (fun s => (κ.disjoint (κ.allowed_blend hT hS s)
        (κ.avoids_blend hTK hSK s)).mono_right (by rw [inSpace, FramedLink.image_map])) _ _

omit [CompactSpace F] in
/-- A kind of loop is one skein of the collar, which adds to the vector of a link any loop of the
kind avoiding the link. -/
theorem exists_apply_vector
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o R A →ₐ[R] Module.End R (bhmvStateSpace R A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o R A L))) :
    ∃ x : SkeinAlgebra o R A, κ.Adds (Φ x) := by
  let j : F × openUnitInterval → EuclideanSpace ℝ (Fin 3) := Subtype.val ∘ c
  have hj : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ j := contMDiff_subtype_val.comp hc.contMDiff
  have hjd : ∀ p, Bijective (mfderiv (I.prod 𝓘(ℝ)) (𝓡 3) j p) := fun p => by
    rw [mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ (c p)).comp
      (hc.bijective_mfderiv p)
  let a₀ : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨S₀, hS₀, hS₀D⟩ := κ.exists_avoids (D := Subtype.val '' (c '' (univ ×ˢ Ioi a₀))ᶜ)
    ((hc.isCompact_compl a₀).image continuous_subtype_val)
    (by rintro _ ⟨q, -, rfl⟩; exact q.2)
  obtain ⟨L₀, hL₀⟩ := FramedLink.exists_map_eq hj
    (Subtype.val_injective.comp hc.injective) hjd (κ.link S₀) (by
      rw [image_link]
      intro p hp
      have hn : (⟨p, κ.image_subset hS₀ hp⟩ : standardHandlebodyUnion genera) ∈
          c '' (univ ×ˢ Ioi a₀) := by
        by_contra hn
        exact disjoint_left.1 (κ.disjoint hS₀ hS₀D) hp ⟨_, hn, rfl⟩
      obtain ⟨q, -, hqp⟩ := hn
      exact ⟨q, congrArg Subtype.val hqp⟩)
  exact ⟨_, κ.adds_of_avoids hΦ hS₀ hS₀D
    (L₀ := L₀) (by rw [← κ.support_link, ← hL₀, FramedLink.support_map])⟩

end Collar

end LoopKind

end Canon.BHMVPlanar
