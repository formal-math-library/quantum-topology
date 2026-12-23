import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.TubePairing
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift

/-!
# The union of three skeins

Three positive embeddings of one manifold with disjoint ranges give a trilinear map of skein
modules, which sends three links to the union of their images.

## Main results

* `Canon.Skein.IsDisjointTriple.tripleUnion`
* `Canon.Skein.IsDisjointTriple.tripleUnion_mk`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {o : ManifoldOrientation I N} {o' : ManifoldOrientation J P} {f : Fin 3 → N → P}

/-- Three positive embeddings with disjoint ranges. -/
structure IsDisjointTriple (o : ManifoldOrientation I N) (o' : ManifoldOrientation J P)
    (f : Fin 3 → N → P) : Prop where
  smooth : ∀ i, ContMDiff I J ∞ (f i)
  injective : ∀ i, Injective (f i)
  oriented : ∀ i, IsOrientationPreserving o o' (f i)
  disjoint : Pairwise fun i j => Disjoint (range (f i)) (range (f j))

namespace IsDisjointTriple

variable [Nonempty N] (h : IsDisjointTriple o o' f)

/-- The union of the first two ranges. -/
def pairRange : TopologicalSpace.Opens P :=
  ⟨range (f 0) ∪ range (f 1),
    (isOpen_range_and_contMDiffOn_invFun (h.smooth 0) (h.injective 0)
      fun x => (h.oriented 0 x).bijective).1.union
    (isOpen_range_and_contMDiffOn_invFun (h.smooth 1) (h.injective 1)
      fun x => (h.oriented 1 x).bijective).1⟩

/-- The first embedding into the union of the first two ranges. -/
def first (x : N) : h.pairRange := ⟨f 0 x, .inl ⟨x, rfl⟩⟩

/-- The second embedding into the union of the first two ranges. -/
def second (x : N) : h.pairRange := ⟨f 1 x, .inr ⟨x, rfl⟩⟩

/-- The first embedding is smooth. -/
lemma contMDiff_first : ContMDiff I J ∞ h.first :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (h.smooth 0)

/-- The second embedding is smooth. -/
lemma contMDiff_second : ContMDiff I J ∞ h.second :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (h.smooth 1)

/-- The first embedding is injective. -/
lemma first_injective : Injective h.first := fun _ _ e => h.injective 0 (congrArg Subtype.val e)

/-- The second embedding is injective. -/
lemma second_injective : Injective h.second := fun _ _ e => h.injective 1 (congrArg Subtype.val e)

/-- The first two ranges are apart in their union. -/
lemma disjoint_range_first_second : Disjoint (range h.first) (range h.second) :=
  disjoint_left.2 <| by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (h.disjoint (show (0 : Fin 3) ≠ 1 by decide)) ⟨x, rfl⟩
      ⟨y, congrArg Subtype.val hy⟩

/-- The union of the first two ranges is apart from the third. -/
lemma disjoint_range_val : Disjoint (range (Subtype.val : h.pairRange → P)) (range (f 2)) :=
  Subtype.range_coe.symm ▸ (h.disjoint (show (0 : Fin 3) ≠ 2 by decide)).union_left
    (h.disjoint (show (1 : Fin 3) ≠ 2 by decide))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The union of skeins in three pieces. -/
def tripleUnion : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R]
    SkeinModule o' R A :=
  (SkeinModule.union₂ R A h.contMDiff_first
    h.first_injective
    (IsOrientationPreserving.codRestrict (h.smooth 0) (h.oriented 0) _ _) h.contMDiff_second
    h.second_injective
    (IsOrientationPreserving.codRestrict (h.smooth 1) (h.oriented 1) _ _)
    h.disjoint_range_first_second).compr₂
    (SkeinModule.union₂ R A contMDiff_subtype_val Subtype.val_injective
      (o'.isOrientationPreserving_restrict h.pairRange) (h.smooth 2) (h.injective 2)
      (h.oriented 2) h.disjoint_range_val)

variable {R A}

/-- Some link has the union of the images of three links as framed points, and the union of their
skeins is its class. -/
theorem exists_tripleUnion_mk (L : Fin 3 → FramedLink I N) :
    ∃ L' : FramedLink J P, L'.support = ⋃ i, tangentMap I J (f i) '' (L i).support ∧
      h.tripleUnion R A (SkeinModule.mk o R A (L 0)) (SkeinModule.mk o R A (L 1))
        (SkeinModule.mk o R A (L 2)) = SkeinModule.mk o' R A L' := by
  simp only [tripleUnion, LinearMap.compr₂_apply]
  erw [SkeinModule.union₂_mk, SkeinModule.union₂_mk]
  refine ⟨_, ?_, rfl⟩
  have hv : MDifferentiable J J (Subtype.val : h.pairRange → P) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_union, image_union,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, ← image_comp,
    ← image_comp, ← tangentMap_comp hv (h.contMDiff_first.mdifferentiable (by simp)),
    ← tangentMap_comp hv (h.contMDiff_second.mdifferentiable (by simp))]
  rw [show Subtype.val ∘ h.first = f 0 from rfl, show Subtype.val ∘ h.second = f 1 from rfl]
  refine subset_antisymm (union_subset (union_subset ?_ ?_) ?_) (iUnion_subset fun i => ?_)
  · exact subset_iUnion (fun i => tangentMap I J (f i) '' (L i).support) 0
  · exact subset_iUnion (fun i => tangentMap I J (f i) '' (L i).support) 1
  · exact subset_iUnion (fun i => tangentMap I J (f i) '' (L i).support) 2
  · fin_cases i
    exacts [fun v hv => .inl (.inl hv), fun v hv => .inl (.inr hv), fun v hv => .inr hv]

/-- The union of three skeins of links is the class of any link with the union of their images as
framed points. -/
theorem tripleUnion_mk [T2Space P] {L₀ L₁ L₂ : FramedLink I N} {L : FramedLink J P}
    (hL : L.support = ⋃ i, tangentMap I J (f i) '' (![L₀, L₁, L₂] i).support) :
    h.tripleUnion R A (SkeinModule.mk o R A L₀) (SkeinModule.mk o R A L₁)
      (SkeinModule.mk o R A L₂) = SkeinModule.mk o' R A L := by
  obtain ⟨L', hs, he⟩ := h.exists_tripleUnion_mk (R := R) (A := A) ![L₀, L₁, L₂]
  exact he.trans (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq (hs.trans hL.symm)))

end IsDisjointTriple

end Canon.Skein

end
