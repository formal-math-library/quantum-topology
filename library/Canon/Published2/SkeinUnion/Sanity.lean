/-
Tests for the unions of skeins in disjoint pieces of an oriented manifold.
-/
import Canon.Published2.SkeinUnion
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Links2.SkeinUnion.HalfSpace
import Canon.Lemmas.Skein.StackUnion
import Canon.Manifold.Orientation.Interval.Sanity

/-!
# Tests for unions of skeins

* Values and uniqueness: the two maps are the only linear and bilinear maps with the stated values
  on the classes of framed links.
* Neighbours: for the empty link the union map is the homomorphism induced by the embedding; it is
  the library's `Skein.SkeinModule.unionRight`.  The union pairing with the class of one link is a
  union map, and exchanging the two pieces exchanges the arguments.
* Example: a thickened surface `F × ℝ` contains the slabs `F × [0, 1]` and `F × [-1, 0]`, which meet
  in the surface `F × 0`.  Their union pairing is the product of the skein algebra of `F`.
* Values: a fixed trivial framed knot `K` outside the embedded piece multiplies the induced
  homomorphism by `-(A² + A⁻²)`, so the union map is not the induced homomorphism.  When `A³ = -1`
  the union pairing is multiplicative for the functional that counts components.
-/

namespace Published2.SkeinUnion.Sanity

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] [IsManifold I' ∞ N] [T2Space N]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁} {o₂ : Manifold.Orientation I₂ M₂}
  {o' : Manifold.Orientation I' N} {R : Type*} [CommRing R] {A : Rˣ}

/-! ### The union with a fixed framed link -/

variable {j : M → N} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
  {K : FramedLink I' N} (hK : Disjoint (range j) (K : Set N))

/-- The union map sends the class of a framed link `L` to the class of the framed link with
underlying set `j(L) ∪ K`. -/
theorem unionMap_mk {L : FramedLink I M} {P : FramedLink I' N}
    (hP : (P : Set N) = j '' (L : Set M) ∪ K) :
    unionMap R A hj hinj ho K hK (SkeinModule.mk o R A L) = SkeinModule.mk o' R A P := by
  rw [unionMap, SkeinModule.lift_mk]
  exact congrArg _ (FramedLink.ext hP.symm)

/-- The union map is the only linear map with these values. -/
theorem unionMap_unique {f : SkeinModule o R A →ₗ[R] SkeinModule o' R A}
    (hf : ∀ (L : FramedLink I M) (P : FramedLink I' N), (P : Set N) = j '' (L : Set M) ∪ K →
      f (SkeinModule.mk o R A L) = SkeinModule.mk o' R A P) :
    unionMap R A hj hinj ho K hK = f :=
  SkeinModule.hom_ext o R A fun L =>
    (unionMap_mk hj hinj ho hK (FramedLink.coe_map_union hj hinj ho L hK)).trans
      (hf L _ (FramedLink.coe_map_union hj hinj ho L hK)).symm

/-- The union with the empty link is the homomorphism induced by the embedding. -/
theorem unionMap_empty : unionMap R A hj hinj ho ∅ (by simp) = SkeinModule.map o o' R A j :=
  unionMap_unique hj hinj ho _ fun _ _ hP => SkeinModule.map_mk_of_coe_eq hj hinj ho (by simpa using hP)

/-- The union map agrees with the library's total map `Skein.SkeinModule.unionRight`. -/
theorem unionMap_eq_unionRight :
    unionMap R A hj hinj ho K hK = SkeinModule.unionRight o o' R A j K :=
  unionMap_unique hj hinj ho hK fun _ _ hP => SkeinModule.unionRight_mk_of_coe_eq hj hinj ho hK hP

/-- The class of the empty link is sent to the class of `K`. -/
theorem unionMap_mk_empty [T2Space M] :
    unionMap R A hj hinj ho K hK (SkeinModule.mk o R A ∅) = SkeinModule.mk o' R A K :=
  unionMap_mk hj hinj ho hK (by simp)

/-- A value: if `K` is a trivial framed knot in a coordinate ball outside the image of `j`, the
union map is `-(A² + A⁻²)` times the homomorphism induced by `j`. -/
theorem unionMap_trivialKnot {φ : EuclideanSpace ℝ (Fin 3) → N} (hφ : IsOrientedBall o' φ)
    (hball : Disjoint (range j) (φ '' standardBall)) (hKφ : (K : Set N) = φ '' standardAnnulus) :
    unionMap R A hj hinj ho K hK =
      -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.map o o' R A j := by
  refine SkeinModule.hom_ext o R A fun L => ?_
  rw [unionMap_mk hj hinj ho hK (FramedLink.coe_map_union hj hinj ho L hK), LinearMap.smul_apply,
    SkeinModule.map_mk hj hinj ho, neg_smul, sq, sq]
  refine SkeinModule.mk_trivialUnion o' R A ⟨φ, hφ, ?_, ?_⟩
  · rw [FramedLink.coe_map hj hinj ho]
    exact hball.symm.mono_right (image_subset_range _ _)
  · rw [FramedLink.coe_map_union hj hinj ho L hK, FramedLink.coe_map hj hinj ho, hKφ]

/-! ### The union pairing -/

variable {j₁ : M₁ → N} {j₂ : M₂ → N}
  (h₁ : ContMDiff I₁ I' ∞ j₁) (hinj₁ : Injective j₁) (ho₁ : o₁.Preserves o' j₁)
  (h₂ : ContMDiff I₂ I' ∞ j₂) (hinj₂ : Injective j₂) (ho₂ : o₂.Preserves o' j₂)
  (hd : ∀ x₁ x₂, j₁ x₁ = j₂ x₂ → x₁ ∈ I₁.boundary M₁ ∧ x₂ ∈ I₂.boundary M₂)

/-- The union pairing sends the classes of two framed links to the class of the framed link with
underlying set `j₁(L₁) ∪ j₂(L₂)`. -/
theorem unionPairing_mk_mk {L₁ : FramedLink I₁ M₁} {L₂ : FramedLink I₂ M₂} {P : FramedLink I' N}
    (hP : (P : Set N) = j₁ '' (L₁ : Set M₁) ∪ j₂ '' (L₂ : Set M₂)) :
    unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd (SkeinModule.mk o₁ R A L₁)
      (SkeinModule.mk o₂ R A L₂) = SkeinModule.mk o' R A P := by
  rw [unionPairing, lift₂_mk_mk]
  exact congrArg _ (FramedLink.ext hP.symm)

include h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd in
/-- The images of two framed links form a framed link, so the value of the union pairing is never a
default. -/
theorem exists_coe_eq_union (L₁ : FramedLink I₁ M₁) (L₂ : FramedLink I₂ M₂) :
    ∃ P : FramedLink I' N, (P : Set N) = j₁ '' (L₁ : Set M₁) ∪ j₂ '' (L₂ : Set M₂) :=
  ⟨⟨_, exists_bands_image_union
    (K := ⟨_, FramedLink.exists_bands_image_of_preserves h₂ hinj₂ ho₂ L₂⟩) h₁ hinj₁ ho₁
    (disjoint_range_image (fun x₂ x₁ h => (hd x₁ x₂ h.symm).2) L₂) L₁⟩, rfl⟩

/-- The union pairing is the only bilinear map with these values. -/
theorem unionPairing_unique {f : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule o' R A}
    (hf : ∀ (L₁ : FramedLink I₁ M₁) (L₂ : FramedLink I₂ M₂) (P : FramedLink I' N),
      (P : Set N) = j₁ '' (L₁ : Set M₁) ∪ j₂ '' (L₂ : Set M₂) →
        f (SkeinModule.mk o₁ R A L₁) (SkeinModule.mk o₂ R A L₂) = SkeinModule.mk o' R A P) :
    unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd = f :=
  SkeinModule.hom_ext o₁ R A fun L₁ => SkeinModule.hom_ext o₂ R A fun L₂ => by
    obtain ⟨P, hP⟩ := exists_coe_eq_union h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd L₁ L₂
    rw [unionPairing_mk_mk h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd hP, hf L₁ L₂ P hP]

/-- The union pairing with the class of a framed link of the second piece is the union map for the
image of this link. -/
theorem unionPairing_mk_right (x : SkeinModule o₁ R A) {L₂ : FramedLink I₂ M₂} {K : FramedLink I' N}
    (hK : Disjoint (range j₁) (K : Set N)) (hL₂ : (K : Set N) = j₂ '' (L₂ : Set M₂)) :
    unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd x (SkeinModule.mk o₂ R A L₂) =
      unionMap R A h₁ hinj₁ ho₁ K hK x := by
  refine LinearMap.congr_fun (f := (unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd).flip
    (SkeinModule.mk o₂ R A L₂)) (SkeinModule.hom_ext o₁ R A fun L₁ => ?_) x
  have hP := FramedLink.coe_map_union h₁ hinj₁ ho₁ L₁ hK
  rw [LinearMap.flip_apply, unionMap_mk h₁ hinj₁ ho₁ hK hP]
  exact unionPairing_mk_mk h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd (hP.trans (by rw [hL₂]))

/-- Exchanging the two pieces exchanges the arguments of the union pairing. -/
theorem unionPairing_comm (x : SkeinModule o₁ R A) (y : SkeinModule o₂ R A) :
    unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd x y =
      unionPairing R A h₂ hinj₂ ho₂ h₁ hinj₁ ho₁ (fun x₂ x₁ h => (hd x₁ x₂ h.symm).symm) y x :=
  LinearMap.congr_fun₂ (g := (unionPairing R A h₂ hinj₂ ho₂ h₁ hinj₁ ho₁ _).flip)
    (unionPairing_unique h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd fun _ _ _ hP =>
      unionPairing_mk_mk h₂ hinj₂ ho₂ h₁ hinj₁ ho₁ _ (hP.trans (union_comm _ _))) x y

/-- At a parameter with `A³ = -1` the augmentation sends a framed link with `k` components to
`(A + A⁻¹) ^ k`.  It is multiplicative for the union pairing, since components add up; so the union
pairing of the classes of the two empty links is not zero. -/
theorem augmentation_unionPairing [T2Space M₁] [T2Space M₂] (hA : (A : R) ^ 3 = -1)
    (x : SkeinModule o₁ R A) (y : SkeinModule o₂ R A) :
    SkeinModule.augmentation o' R A hA (unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd x y) =
      SkeinModule.augmentation o₁ R A hA x * SkeinModule.augmentation o₂ R A hA y := by
  refine LinearMap.congr_fun₂ (f := (unionPairing R A h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd).compr₂
    (SkeinModule.augmentation o' R A hA)) (g := (LinearMap.mul R R).compl₁₂
    (SkeinModule.augmentation o₁ R A hA) (SkeinModule.augmentation o₂ R A hA))
    (SkeinModule.hom_ext o₁ R A fun L₁ => SkeinModule.hom_ext o₂ R A fun L₂ => ?_) x y
  obtain ⟨P, hP⟩ := exists_coe_eq_union h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd L₁ L₂
  rw [LinearMap.compr₂_apply, unionPairing_mk_mk h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hd hP,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', SkeinModule.augmentation_mk,
    SkeinModule.augmentation_mk, SkeinModule.augmentation_mk, ← pow_add,
    FramedLink.numComponents_eq_add h₁.continuous h₂.continuous hinj₁ hinj₂ ?_ hP]
  exact (disjoint_range_image (fun x₁ x₂ h => (hd x₁ x₂ h).1) L₁).symm.mono_right
    (image_subset_range _ _)

end General

/-! ### Two half-spaces and a flat ring -/

section HalfSpaces

open Manifold.Orientation

/-- The flat ring lies in the plane of height `0`.  Joining it to the empty link of the half-space
above the height `3` gives `-2` times the class of the empty link when `A = -1`. -/
theorem unionMap_flatRing :
    unionMap ℚ (-1) contMDiff_subtype_val Subtype.val_injective
        (restrictOpens_preserves (euclidean 3) (above 3)) flatRing
        (disjoint_above_flatRing (by norm_num)) (SkeinModule.mk _ ℚ (-1) ∅) =
      (-2 : ℚ) • SkeinModule.mk (euclidean 3) ℚ (-1) ∅ :=
  (unionMap_mk_empty ..).trans mk_flatRing

/-- The union pairing of the half-spaces above and below the height `3`, for the empty link of the
first and the flat ring in the second, at `A = -1`. -/
theorem unionPairing_flatRing (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (below 3))
    (hK : Subtype.val '' (K : Set (below 3)) = (flatRing : Set (EuclideanSpace ℝ (Fin 3)))) :
    unionPairing ℚ (-1) contMDiff_subtype_val Subtype.val_injective
        (restrictOpens_preserves (euclidean 3) (above 3)) contMDiff_subtype_val
        Subtype.val_injective (restrictOpens_preserves (euclidean 3) (below 3))
        (fun x y h => (above_ne_below x y h).elim) (SkeinModule.mk _ ℚ (-1) ∅)
        (SkeinModule.mk _ ℚ (-1) K) =
      (-2 : ℚ) • SkeinModule.mk (euclidean 3) ℚ (-1) ∅ :=
  (unionPairing_mk_mk _ _ _ _ _ _ _ (by rw [hK]; simp)).trans mk_flatRing

/-- There is such a framed link in the lower half-space. -/
theorem exists_flatRing_below : ∃ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (below 3),
    Subtype.val '' (K : Set (below 3)) = (flatRing : Set (EuclideanSpace ℝ (Fin 3))) :=
  flatRing.exists_opens (flatRing_subset_below (by norm_num))

end HalfSpaces

/-! ### Two slabs of a thickened surface -/

section Slabs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*}

/-- The inclusion of the slab `F × [a, b]` into the thickened surface `F × ℝ`. -/
def slab (F : Type*) (a b : ℝ) (p : F × Icc a b) : F × ℝ :=
  (p.1, p.2)

/-- The inclusion of a slab is injective. -/
theorem injective_slab (a b : ℝ) : Injective (slab F a b) := fun _ _ h =>
  Prod.ext (congrArg (fun x : F × ℝ => x.1) h) (Subtype.ext (congrArg (fun x : F × ℝ => x.2) h))

variable [TopologicalSpace F] [ChartedSpace H F] (a b c : ℝ) [hab : Fact (a < b)] [hbc : Fact (b < c)]

/-- The inclusion of a slab is smooth. -/
theorem contMDiff_slab : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞ (slab F a b) :=
  contMDiff_id.prodMap contMDiff_subtypeVal_Icc

/-- Two slabs one above the other meet in common boundary points only. -/
theorem slab_meet (p : F × Icc b c) (q : F × Icc a b) (h : slab F b c p = slab F a b q) :
    p ∈ (I.prod (𝓡∂ 1)).boundary (F × Icc b c) ∧ q ∈ (I.prod (𝓡∂ 1)).boundary (F × Icc a b) := by
  have h2 : (p.2 : ℝ) = q.2 := congrArg (fun x : F × ℝ => x.2) h
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc, boundary_Icc]
  exact ⟨Or.inl ⟨trivial, Or.inl (Subtype.ext (le_antisymm (h2 ▸ q.2.2.2) p.2.2.1))⟩,
    Or.inl ⟨trivial, Or.inr (Subtype.ext (le_antisymm q.2.2.2 (h2 ▸ p.2.2.1)))⟩⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)

/-- The inclusion of a slab preserves the product orientations. -/
theorem preserves_slab :
    (o.prod (Manifold.Orientation.icc a b)).Preserves (thickenedOrientation o) (slab F a b) :=
  Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
    (Manifold.Orientation.icc_preserves_subtypeVal a b) mdifferentiable_id
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp))

/-- **Gluing two thickened surfaces.**  The slabs `F × [b, c]` and `F × [a, b]` of `F × ℝ` meet in
the surface `F × {b}`.  The union of a skein of the upper slab with a skein of the lower slab is
their product in the skein algebra of `F`. -/
theorem unionPairing_slab [T2Space F] {R : Type*} [CommRing R] {A : Rˣ}
    (x : SkeinModule (o.prod (Manifold.Orientation.icc b c)) R A)
    (y : SkeinModule (o.prod (Manifold.Orientation.icc a b)) R A) :
    unionPairing R A (contMDiff_slab b c) (injective_slab b c) (preserves_slab b c o)
        (contMDiff_slab a b) (injective_slab a b) (preserves_slab a b o) (slab_meet a b c) x y =
      SkeinModule.map _ (thickenedOrientation o) R A (slab F b c) x *
        SkeinModule.map _ (thickenedOrientation o) R A (slab F a b) y := by
  refine LinearMap.congr_fun₂ (g := (SkeinAlgebra.mul o R A).compl₁₂
    (SkeinModule.map _ (thickenedOrientation o) R A (slab F b c))
    (SkeinModule.map _ (thickenedOrientation o) R A (slab F a b))) ?_ x y
  refine unionPairing_unique _ _ _ _ _ _ _ fun L₁ L₂ P hP => ?_
  rw [LinearMap.compl₁₂_apply, SkeinModule.map_mk (contMDiff_slab b c) (injective_slab b c)
    (preserves_slab b c o), SkeinModule.map_mk (contMDiff_slab a b) (injective_slab a b)
    (preserves_slab a b o)]
  have e₁ := FramedLink.coe_map (contMDiff_slab b c) (injective_slab b c) (preserves_slab b c o) L₁
  have e₂ := FramedLink.coe_map (contMDiff_slab a b) (injective_slab a b) (preserves_slab a b o) L₂
  refine SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height o R A (c := 0) ?_ ?_
  · rw [e₁, e₂]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ -
    rw [add_zero]
    refine lt_of_le_of_lt q.2.2.2 (lt_of_le_of_ne p.2.2.1 fun hb => ?_)
    refine Set.disjoint_left.1 (disjoint_range_image (j₁ := slab F a b)
      (fun p q h => (slab_meet (I := I) a b c p q h).1) L₁) ⟨(p.1, ⟨b, hab.out.le, le_rfl⟩), ?_⟩ ⟨p, hp, rfl⟩
    exact Prod.ext rfl hb
  · rw [hP, e₁, e₂]
    simp [Prod.map_def]

end Slabs

end

end Published2.SkeinUnion.Sanity
