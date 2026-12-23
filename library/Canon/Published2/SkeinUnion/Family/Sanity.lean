/-
Tests for the unions of skeins in finitely many pieces of an oriented manifold.
-/
import Canon.Lemmas.Links2.SkeinUnion.HalfSpace
import Canon.Lemmas.Skein.ComponentCountUnion
import Canon.Published2.SkeinUnion
import Canon.Published2.SkeinUnion.Family
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Tests for unions of skeins in finitely many pieces

The union is the only multilinear map with the stated values on framed links, and for two pieces it
is the union pairing.  When `A³ = -1` it is multiplicative for the functional that counts
components.  An example are two half-spaces of `ℝ³`, one of them with a flat ring.
-/

namespace Published2.SkeinUnion.FamilySanity

open Set Function Skein
open scoped Manifold ContDiff

section General

variable {κ : Type*} [Finite κ] {E : κ → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {H : κ → Type*} [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : κ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] {o : ∀ i, Manifold.Orientation (I i) (M i)}
  {o' : Manifold.Orientation I' N} {R : Type*} [CommRing R] {A : Rˣ} {j : ∀ i, M i → N}
  (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
  (ho : ∀ i, (o i).Preserves o' (j i))
  (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i))

/-- The value at the classes of framed links `L i` is the class of their union in `N`. -/
theorem unionFamily_mk {L : ∀ i, FramedLink (I i) (M i)} {K : FramedLink I' N}
    (hK : (K : Set N) = ⋃ i, j i '' (L i : Set (M i))) :
    unionFamily R A hj hinj ho hd (fun i => SkeinModule.mk (o i) R A (L i)) =
      SkeinModule.mk o' R A K :=
  (liftFamily_mk _ (isSkeinFunction_iUnion hj hinj ho hd
    (u := fun L => ⟨_, exists_bands_iUnion hj hinj ho hd L⟩) fun _ => rfl) L).trans
    (congrArg _ (FramedLink.ext hK.symm))

/-- The union is the only multilinear map with these values. -/
theorem unionFamily_unique
    {F : MultilinearMap R (fun i => SkeinModule (o i) R A) (SkeinModule o' R A)}
    (hF : ∀ (L : ∀ i, FramedLink (I i) (M i)) (K : FramedLink I' N),
      (K : Set N) = ⋃ i, j i '' (L i : Set (M i)) →
        F (fun i => SkeinModule.mk (o i) R A (L i)) = SkeinModule.mk o' R A K) :
    F = unionFamily R A hj hinj ho hd :=
  MultilinearMap.ext_of_span_eq_top (fun i => SkeinModule.span_range_mk (o i) R A) fun L => by
    obtain ⟨K, hK⟩ := exists_coe_eq_biUnion hj hinj ho hd L univ
    rw [biUnion_univ] at hK
    rw [hF L K hK, unionFamily_mk hj hinj ho hd hK]

/-- When `A³ = -1` the functional which sends a framed link with `k` components to `(A + A⁻¹) ^ k`
is multiplicative for the union. -/
theorem augmentation_unionFamily {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {H : κ → Type*}
    [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : κ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
    [∀ i, T2Space (M i)] {o : ∀ i, Manifold.Orientation (I i) (M i)} {j : ∀ i, M i → N}
    (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
    (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i)) (hA : (A : R) ^ 3 = -1)
    (x : ∀ i, SkeinModule (o i) R A) :
    SkeinModule.augmentation o' R A hA (unionFamily R A hj hinj ho hd x) =
      ∏ i, SkeinModule.augmentation (o i) R A hA (x i) := by
  classical
  have hn : ∀ (L : ∀ i, FramedLink (I i) (M i)) (s : Finset κ) (K : FramedLink I' N),
      (K : Set N) = ⋃ i ∈ s, j i '' (L i : Set (M i)) →
        K.numComponentsB = ∑ i ∈ s, (L i).numComponentsB := fun L s => by
    induction s using Finset.induction with
    | empty =>
      intro K hK
      rw [show K = ∅ from FramedLink.ext (by simpa using hK)]
      exact FramedLink.numComponents_empty
    | insert i s hi ih =>
      intro K hK
      obtain ⟨K', hK'⟩ := exists_coe_eq_biUnion hj hinj ho hd L s
      rw [Finset.sum_insert hi, ← ih K' hK']
      refine FramedLink.numComponents_eq_add (hj i).continuous continuous_id (hinj i)
        injective_id ?_ (by simp [hK, hK'])
      rw [image_id, hK', disjoint_iUnion₂_right]
      exact fun k hk => (disjoint_range_image
        (fun x y h => hd k i (fun h => hi (h ▸ hk)) x y h) (L k)).mono_left (image_subset_range _ _)
  have h : (SkeinModule.augmentation o' R A hA).compMultilinearMap
      (unionFamily R A hj hinj ho hd) = (MultilinearMap.mkPiAlgebra R κ R).compLinearMap
        fun i => SkeinModule.augmentation (o i) R A hA :=
    MultilinearMap.ext_of_span_eq_top (fun i => SkeinModule.span_range_mk (o i) R A) fun L => by
      obtain ⟨K, hK⟩ := exists_coe_eq_biUnion hj hinj ho hd L univ
      rw [LinearMap.compMultilinearMap_apply,
        unionFamily_mk hj hinj ho hd (hK.trans (biUnion_univ _)), SkeinModule.augmentation_mk,
        hn L Finset.univ K (by simpa using hK)]
      simp [SkeinModule.augmentation_mk, Finset.prod_pow_eq_pow_sum]
  exact DFunLike.congr_fun h x

end General

/-- For two pieces the union is the union pairing. -/
theorem unionFamily_fin_two {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {H : Fin 2 → Type*} [∀ i, TopologicalSpace (H i)]
    {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} {M : Fin 2 → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (H i) (M i)] [∀ i, IsManifold (I i) ∞ (M i)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] [T2Space N] {o : ∀ i, Manifold.Orientation (I i) (M i)}
    {o' : Manifold.Orientation I' N} {R : Type*} [CommRing R] {A : Rˣ} {j : ∀ i, M i → N}
    (hj : ∀ i, ContMDiff (I i) I' ∞ (j i)) (hinj : ∀ i, Injective (j i))
    (ho : ∀ i, (o i).Preserves o' (j i))
    (hd : ∀ i k, i ≠ k → ∀ x y, j i x = j k y → x ∈ (I i).boundary (M i))
    (x : ∀ i, SkeinModule (o i) R A) :
    unionFamily R A hj hinj ho hd x =
      unionPairing R A (hj 0) (hinj 0) (ho 0) (hj 1) (hinj 1) (ho 1)
        (fun y z h => ⟨hd 0 1 (by decide) y z h, hd 1 0 (by decide) z y h.symm⟩) (x 0) (x 1) := by
  let F : MultilinearMap R (fun i => SkeinModule (o i) R A) (SkeinModule o' R A) :=
    { toFun := fun x => unionPairing R A (hj 0) (hinj 0) (ho 0) (hj 1) (hinj 1) (ho 1)
        (fun y z h => ⟨hd 0 1 (by decide) y z h, hd 1 0 (by decide) z y h.symm⟩) (x 0) (x 1)
      map_update_add' := fun x i a b => by fin_cases i <;> simp
      map_update_smul' := fun x i a b => by fin_cases i <;> simp }
  refine (DFunLike.congr_fun (unionFamily_unique hj hinj ho hd (F := F) fun L K hK => ?_) x).symm
  change unionPairing _ _ _ _ _ _ _ _ _ (SkeinModule.mk _ _ _ _) (SkeinModule.mk _ _ _ _) = _
  rw [unionPairing, lift₂_mk_mk]
  refine congrArg _ (FramedLink.ext (Eq.trans ?_ hK.symm))
  change j 0 '' (L 0 : Set (M 0)) ∪ j 1 '' (L 1 : Set (M 1)) = _
  exact Set.ext fun y => by simp [Fin.exists_fin_two]

/-! ### Two half-spaces -/

/-- The half-spaces of `ℝ³` above and below the height `3`. -/
noncomputable def half (b : Bool) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  bif b then above 3 else below 3

/-- The two half-spaces have no common point. -/
theorem half_ne_half : ∀ b c, b ≠ c → ∀ (x : half b) (y : half c), x.1 ≠ y.1
  | true, false, _, x, y => above_ne_below x y
  | false, true, _, x, y => (above_ne_below y x).symm

/-- The flat ring lies in the lower half-space.  Its union with the empty link of the upper one is
`-2` times the class of the empty link when `A = -1`. -/
theorem exists_unionFamily_half :
    ∃ L : ∀ b, FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (half b), L true = ∅ ∧
      unionFamily ℚ (-1) (fun _ => contMDiff_subtype_val) (fun _ => Subtype.val_injective)
          (fun b => Manifold.Orientation.restrictOpens_preserves
            (Manifold.Orientation.euclidean 3) (half b))
          (fun b c h x y e => (half_ne_half b c h x y e).elim)
          (fun b => SkeinModule.mk _ ℚ (-1) (L b)) =
        (-2 : ℚ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) ∅ := by
  obtain ⟨K, hK⟩ := flatRing.exists_opens (flatRing_subset_below (h := 3) (by norm_num))
  refine ⟨fun b => match b with | true => ∅ | false => K, rfl,
    (unionFamily_mk _ _ _ _ (Set.ext fun y => ?_)).trans mk_flatRing⟩
  rw [mem_iUnion, Bool.exists_bool, ← hK]
  exact (or_iff_left (by simp)).symm

end Published2.SkeinUnion.FamilySanity
