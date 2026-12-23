import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.RibbonSkeinModule
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Maps of skein modules of ribbon categories

An injective smooth orientation preserving map of manifolds, alone or together with a fixed graph
outside its range, induces a linear map of the skein modules of a ribbon category.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory

namespace Canon

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {f : M → N}
  {R : Type w} [CommRing R]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Skein

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Agreement with a local picture is preserved by maps, with graphs outside the range added. -/
lemma GraphAgreesWith.map_union {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : RibbonPicture V (CouponColour V) I M} {P : SpacePicture V (CouponColour V)}
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (h : GraphAgreesWith φ K P T)
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (C : ClosedEmbeddedRibbonGraph V (CouponColour V) J N) (hC : Disjoint C.1.image (range f)) :
    GraphAgreesWith (f ∘ φ) ((K.map f).union (RibbonPicture.ofGraph C.1)) P
      ((T.map hf hinj himm).union C (T.disjoint_image_map hf hinj himm hC)) := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [RibbonPicture.points_union, RibbonPicture.points_map, RibbonPicture.points_ofGraph,
      image_comp, disjoint_union_left]
    exact ⟨(disjoint_image_iff hinj).2 h.1, hC.mono_right (image_subset_range _ _)⟩
  · refine (RibbonPicture.ofGraph_union (T.map hf hinj himm).1 C.1
      (T.disjoint_image_map hf hinj himm hC)).trans ?_
    show (RibbonPicture.ofGraph (T.1.map hf hinj himm)).union _ = _
    rw [EmbeddedRibbonGraph.ofGraph_map, h.2.1, RibbonPicture.map_union,
      RibbonPicture.map_map _ (hφ.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]
    simp only [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons]
    refine Prod.ext ?_ ?_ <;> exact union_right_comm _ _ _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Agreement with a local picture is preserved by maps. -/
lemma GraphAgreesWith.map {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : RibbonPicture V (CouponColour V) I M} {P : SpacePicture V (CouponColour V)}
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (h : GraphAgreesWith φ K P T)
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    GraphAgreesWith (f ∘ φ) (K.map f) P (T.map hf hinj himm) := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [RibbonPicture.points_map, image_comp]
    exact (disjoint_image_iff hinj).2 h.1
  · show RibbonPicture.ofGraph (T.1.map hf hinj himm) = _
    rw [EmbeddedRibbonGraph.ofGraph_map, h.2.1, RibbonPicture.map_union,
      RibbonPicture.map_map _ (hφ.mdifferentiable (by simp)) (hf.mdifferentiable (by simp))]

end Skein

namespace RibbonSkeinModule

variable [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  {W : Type*} [AddCommGroup W] [Module R W]

omit [IsManifold J ∞ N] [FiniteDimensional ℝ E'] in
/-- A function of graphs that is constant under isotopy and kills the relations in cubes gives a
linear map of the skein module. -/
def lift (F : ClosedEmbeddedRibbonGraph V (CouponColour V) I M → W)
    (hiso : ∀ T T', ClosedEmbeddedRibbonGraph.IsIsotopic T T' → F T = F T')
    (hrel : ∀ (φ : EuclideanSpace ℝ (Fin 3) → M) (K : Skein.RibbonPicture V (CouponColour V) I M)
      (n : ℕ) (s t : List (TangleEnd V)) (d : Fin n → SlicedTangle V (CouponColour V) s t)
      (P : Fin n → Skein.SpacePicture V (CouponColour V))
      (T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (c : Fin n → R),
      Skein.IsPositiveEmbedding o φ →
      (∀ i, Skein.IsDrawing (P i) (d i) ∧ Skein.GraphAgreesWith φ K (P i) (T i)) →
      ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0 → ∑ i, c i • F (T i) = 0) :
    RibbonSkeinModule o R V →ₗ[R] W :=
  (Skein.ribbonRelations o R V).liftQ
    (Finsupp.linearCombination R (Quotient.lift F hiso)) (Submodule.span_le.2 (by
      rintro x ⟨φ, K, n, s, t, d, P, T, c, hφ, hT, hc, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
      simp only [Finsupp.linearCombination_single]
      exact hrel φ K n s t d P T c hφ hT hc))

omit [IsManifold J ∞ N] [FiniteDimensional ℝ E'] in
/-- The value of a lifted function on the class of a graph. -/
lemma lift_mk (F : ClosedEmbeddedRibbonGraph V (CouponColour V) I M → W)
    {hiso} {hrel} (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) :
    lift (o := o) (R := R) F hiso hrel (mk o R T) = F T :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul R _)

/-- The classes of graphs span the skein module. -/
lemma span_range_mk :
    Submodule.span R (range (mk o R (V := V) : _ → RibbonSkeinModule o R V)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    induction z using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | single q r =>
      induction q using Quotient.ind with
      | _ T =>
        rw [show Submodule.Quotient.mk (Finsupp.single _ r) = r • mk o R T by
          simp [mk, ← Submodule.Quotient.mk_smul]]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨T, rfl⟩)

variable (R) in
/-- The linear map of skein modules that sends a graph to its image under an orientation
preserving embedding together with a fixed graph outside the range. -/
def unionMap (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (C : ClosedEmbeddedRibbonGraph V (CouponColour V) J N)
    (hC : Disjoint C.1.image (range f)) : RibbonSkeinModule o R V →ₗ[R] RibbonSkeinModule o' R V :=
  lift (fun T => mk o' R ((T.map hf hinj ho.injective_mfderiv).union C
      (T.disjoint_image_map hf hinj ho.injective_mfderiv hC)))
    (fun _ _ h => mk_eq_mk_of_isIsotopic R (h.map_union hf hinj ho.injective_mfderiv C hC))
    fun _ _ _ _ _ _ _ _ _ hφ hT hc => sum_smul_mk_eq_zero R (hφ.comp hf hinj ho)
      (fun i => ⟨(hT i).1, (hT i).2.map_union hφ.2.1 hf hinj ho.injective_mfderiv C hC⟩) hc

variable (R) in
/-- The linear map of skein modules induced by an orientation preserving embedding. -/
def map (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f) :
    RibbonSkeinModule o R V →ₗ[R] RibbonSkeinModule o' R V :=
  lift (fun T => mk o' R (T.map hf hinj ho.injective_mfderiv))
    (fun _ _ h => mk_eq_mk_of_isIsotopic R (h.map hf hinj ho.injective_mfderiv))
    fun _ _ _ _ _ _ _ _ _ hφ hT hc => sum_smul_mk_eq_zero R (hφ.comp hf hinj ho)
      (fun i => ⟨(hT i).1, (hT i).2.map hφ.2.1 hf hinj ho.injective_mfderiv⟩) hc

/-- A graph goes to its image together with the fixed graph. -/
lemma unionMap_mk (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (C : ClosedEmbeddedRibbonGraph V (CouponColour V) J N)
    (hC : Disjoint C.1.image (range f)) (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) :
    unionMap R hf hinj ho C hC (mk o R T) = mk o' R ((T.map hf hinj ho.injective_mfderiv).union C
      (T.disjoint_image_map hf hinj ho.injective_mfderiv hC)) :=
  lift_mk _ _

/-- A graph goes to its image. -/
lemma map_mk (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) :
    map R hf hinj ho (mk o R T) = mk o' R (T.map hf hinj ho.injective_mfderiv) :=
  lift_mk _ _

end RibbonSkeinModule

end Canon

end
