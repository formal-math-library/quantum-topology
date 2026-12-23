import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Numbering

/-!
# Classes of graphs that lie in an open piece

A closed graph of a manifold that lies in an open piece has a class in the skein module of the
piece, and relations in cubes that lie in the piece hold between these classes.

## Main definitions

* `Canon.RibbonSkeinModule.classIn`: the class in the piece of a graph lying in it.

## Main statements

* `Canon.RibbonSkeinModule.sum_smul_classIn_eq_zero`: the relations.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory

namespace Canon

universe w v u u' v'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace EmbeddedRibbonGraph

variable {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Graphs have the same pieces when their images under an injective immersion have. -/
lemma HasPieces.of_map {S T : EmbeddedRibbonGraph κ Coupon I M} {f : M → N}
    {hf : ContMDiff I J ∞ f} {hinj : Injective f} {himm : ∀ x, Injective (mfderiv I J f x)}
    (h : (S.map hf hinj himm).HasPieces (T.map hf hinj himm) (T.map hf hinj himm).loop
      (T.map hf hinj himm).edge (T.map hf hinj himm).coupon) :
    S.HasPieces T T.loop T.edge T.coupon := by
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  exact ⟨eL, eE, eC, hl, he, hc, fun i t => injective_tangentMap hinj himm (hL i t),
    fun i t ht => injective_tangentMap hinj himm (hE i t ht), fun c p hp => hinj (hC c p hp)⟩

end EmbeddedRibbonGraph

namespace Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The picture of which a picture in the target is the image, on the range of a map. -/
def RibbonPicture.preimage {κ : Type u'}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'} (f : M → N)
    (P : RibbonPicture κ Coupon J N) : RibbonPicture κ Coupon I M :=
  ((fun d => (tangentMap I J f d.framed, tangentMap I J f d.direction, d.colour)) ⁻¹' P.ribbons,
    (fun c => (f ∘ c.1, c.2)) ⁻¹' P.coupons)

omit [IsManifold I ∞ M] in
/-- The preimage of a union of pictures is the union of the preimages. -/
lemma RibbonPicture.preimage_union {κ : Type u'}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'} (f : M → N)
    (P Q : RibbonPicture κ Coupon J N) :
    ((P.union Q).preimage f : RibbonPicture κ Coupon I M) = (P.preimage f).union (Q.preimage f) :=
  rfl

omit [IsManifold I ∞ M] in
/-- An injective immersion takes back the image of a picture to the picture. -/
lemma RibbonPicture.preimage_map {κ : Type u'}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'} {f : M → N} (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (P : RibbonPicture κ Coupon I M) :
    ((P.map f : RibbonPicture κ Coupon J N).preimage f : RibbonPicture κ Coupon I M) = P := by
  refine Prod.ext (preimage_image_eq _ fun d d' h => ?_) (preimage_image_eq _ fun c c' h => ?_)
  · simp only [Prod.mk.injEq] at h
    have ht := injective_tangentMap (I := I) (J := J) hinj himm
    exact Prod.ext (ht h.1) (Prod.ext (ht h.2.1) h.2.2)
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (funext fun p => hinj (congrFun h.1 p)) h.2

omit [IsManifold I ∞ M] in
/-- The points of the preimage of a picture lie over those of the picture. -/
lemma RibbonPicture.image_points_preimage_subset {κ : Type u'}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'} (f : M → N)
    (P : RibbonPicture κ Coupon J N) :
    f '' (P.preimage f : RibbonPicture κ Coupon I M).points ⊆ P.points := by
  rintro _ ⟨z, hz | hz, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := hz
    exact .inl ⟨_, hd, rfl⟩
  · simp only [mem_iUnion] at hz
    obtain ⟨c, hc, p, rfl⟩ := hz
    exact .inr (mem_iUnion₂.2 ⟨_, hc, p, rfl⟩)

variable [IsManifold J ∞ N]

/-- Agreement with a local picture in coordinates that factor through an injective immersion
comes from the source. -/
lemma GraphAgreesWith.of_map {f : M → N} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : RibbonPicture V (CouponColour V) J N} {P : SpacePicture V (CouponColour V)}
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    {T' : ClosedEmbeddedRibbonGraph V (CouponColour V) J N}
    (h : GraphAgreesWith (f ∘ φ) K P T') (hφ : ContMDiff (𝓡 3) I ∞ φ) (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    (hT : (T.map hf hinj himm).1.HasPieces T'.1 T'.1.loop T'.1.edge T'.1.coupon) :
    GraphAgreesWith φ (K.preimage f) P T := by
  refine ⟨?_, ?_, h.2.2⟩
  · refine disjoint_left.2 fun z hz ⟨p, hp, hpz⟩ => ?_
    exact h.1.notMem_of_mem_left (RibbonPicture.image_points_preimage_subset f K ⟨z, hz, rfl⟩)
      ⟨p, hp, congrArg f hpz⟩
  · have he : (RibbonPicture.ofGraph T.1).map f = RibbonPicture.ofGraph T'.1 := by
      rw [← EmbeddedRibbonGraph.ofGraph_map T.1 hf hinj himm]
      exact hT.ofGraph_eq
    rw [h.2.1, ← RibbonPicture.map_map _ (hφ.mdifferentiable (by simp))
      (hf.mdifferentiable (by simp))] at he
    have := congrArg (RibbonPicture.preimage (I := I) f) he
    rwa [RibbonPicture.preimage_union, RibbonPicture.preimage_map hinj himm,
      RibbonPicture.preimage_map hinj himm] at this

end Skein

namespace RibbonSkeinModule

open Skein

variable [FiniteDimensional ℝ E] (o : ManifoldOrientation I M) (R : Type w) [CommRing R]
  (K : Type*) [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  (U : TopologicalSpace.Opens M)

/-- The class in the skein module of an open piece of a graph that lies in the piece. -/
def classIn (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (h : T.1.image ⊆ U) :
    K ⊗[R] RibbonSkeinModule (o.restrict U) R V :=
  classOver (o.restrict U) R K (T.exists_map_val U h).choose

variable {o R K U}

/-- A graph of the piece has the class of its image. -/
lemma classOver_eq_classIn (x : ClosedEmbeddedRibbonGraph V (CouponColour V) I U)
    {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (h : T.1.image ⊆ U)
    (hx : (pieceGraph x).1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon) :
    classOver (o.restrict U) R K x = classIn o R K U T h :=
  classOver_eq_of_hasPieces (EmbeddedRibbonGraph.HasPieces.of_map (f := (Subtype.val : U → M))
    (hf := contMDiff_subtype_val) (hinj := Subtype.val_injective)
    (himm := injective_mfderiv_opens_val_of_isManifold U)
    (hx.symm.trans (T.exists_map_val U h).choose_spec))

/-- Graphs with the same pieces have the same class in the piece. -/
lemma classIn_eq_of_hasPieces {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon) (hT : T.1.image ⊆ U)
    (hT' : T'.1.image ⊆ U) : classIn o R K U T hT = classIn o R K U T' hT' := by
  refine classOver_eq_classIn _ hT' ?_
  exact h.symm.trans (T.exists_map_val U hT).choose_spec

/-- An isotopy of the manifold that is supported in the piece keeps the class in the piece. -/
lemma classIn_eq_classIn_map {f : M → M} (hf : IsIsotopicToIdIn I U f)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (hT : T.1.image ⊆ U)
    (hs : ContMDiff I I ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I I f x))
    (hT' : (T.map hs hinj himm).1.image ⊆ U) :
    classIn o R K U T hT = classIn o R K U (T.map hs hinj himm) hT' := by
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, C, -, hCU, hfix⟩ := hf
  have hmem : ∀ (t : ℝ) (x : U), Φ t x ∈ U := fun t x => by
    by_cases h : Φ t x ∈ C
    · exact hCU h
    · exact ((Φ t).injective (hfix t _ h)).symm ▸ x.2
  set g : ℝ → U → U := fun t x => ⟨Φ t x, hmem t x⟩
  have hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × U => g p.1 p.2 := fun p =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U (fun p : ℝ × U => g p.1 p.2) univ p).1
      ((hΦ.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))) p)
      |>.contMDiffAt Filter.univ_mem
  have himmU := injective_mfderiv_opens_val_of_isManifold (I := I) U
  have hval : ∀ t, ContMDiff I I ∞ fun x : U => g t x := fun t =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hι : MDifferentiable I I (Subtype.val : U → M) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  have hcomm : ∀ t (x : U), (mfderiv I I Subtype.val (g t x)).comp (mfderiv I I (g t) x) =
      (mfderiv I I (Φ t) x).comp (mfderiv I I Subtype.val x) := fun t x => by
    rw [← mfderiv_comp x (hι _) ((hval t).mdifferentiableAt (by simp)),
      ← mfderiv_comp x ((Φ t).contMDiff.mdifferentiableAt (by simp)) (hι x)]
    rfl
  have hgimm : ∀ t (x : U), Injective (mfderiv I I (g t) x) := fun t x a b hab => by
    have := DFunLike.congr_fun (hcomm t x)
    refine himmU x (((Φ t).mfderivToContinuousLinearEquiv (by simp) x.1).injective ?_)
    exact (this a).symm.trans ((congrArg (mfderiv I I Subtype.val (g t x)) hab).trans (this b))
  have hgi : ∀ t, Injective (g t) := fun t x y h =>
    Subtype.ext ((Φ t).injective (congrArg Subtype.val h))
  set x := (T.exists_map_val U hT).choose
  refine ((classOver_eq_of_isIsotopic (x.isIsotopic_map hg hgi hgimm fun y => Subtype.ext
    (hΦ0 y))).trans ?_)
  refine classOver_eq_classIn _ hT' ?_
  have hx := (T.exists_map_val U hT).choose_spec.map hs hinj himm
  refine EmbeddedRibbonGraph.HasPieces.trans hx ?_
  have hp : ∀ b : TangentBundle I U, tangentMap I I Subtype.val (tangentMap I I (g 1) b) =
      tangentMap I I (Φ 1) (tangentMap I I Subtype.val b) := fun b =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (hcomm 1 b.proj) b.2))
  exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => hp _, fun _ _ _ => hp _, fun _ _ _ => rfl⟩

/-- A relation in a cube inside the piece holds between the classes in the piece. -/
theorem sum_smul_classIn_eq_zero {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsPositiveEmbedding o φ) (hφU : ∀ z, φ z ∈ U)
    {K₀ : Skein.RibbonPicture V (CouponColour V) I M} {n : ℕ}
    {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {P : Fin n → Skein.SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hTU : ∀ i, (T i).1.image ⊆ U)
    {c : Fin n → R} (hT : ∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K₀ (P i) (T i))
    (hc : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) :
    ∑ i, algebraMap R K (c i) • classIn o R K U (T i) (hTU i) = 0 := by
  set φU : EuclideanSpace ℝ (Fin 3) → U := fun z => ⟨φ z, hφU z⟩
  have hs : ContMDiff (𝓡 3) I ∞ φU := fun z =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U φU univ z).1 (hφ.2.1 z).contMDiffWithinAt
  refine sum_smul_classOver_eq_zero
    (hφ.of_comp (f := (Subtype.val : U → M)) (φ := φU) hs contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict U))
    (fun i => ⟨(hT i).1, GraphAgreesWith.of_map (f := (Subtype.val : U → M)) (hT i).2 hs
      contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold U) ((T i).exists_map_val U (hTU i)).choose_spec⟩)
    hc

/-- Two graphs in the piece with one drawing in a cube inside it, and alike outside the cube, have
the same class when the diagrams have the same value. -/
lemma classIn_eq_of_eval_eq {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsPositiveEmbedding o φ) (hφU : ∀ z, φ z ∈ U)
    {K₀ : Skein.RibbonPicture V (CouponColour V) I M}
    {s t : List (TangleEnd V)} {d d' : SlicedTangle V (CouponColour V) s t}
    {P P' : Skein.SpacePicture V (CouponColour V)}
    {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hT : T.1.image ⊆ U)
    (hT' : T'.1.image ⊆ U) (h : IsDrawing P d) (ha : GraphAgreesWith φ K₀ P T)
    (h' : IsDrawing P' d') (ha' : GraphAgreesWith φ K₀ P' T')
    (he : d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f)) :
    classIn o R K U T hT = classIn o R K U T' hT' := by
  have := sum_smul_classIn_eq_zero (R := R) (K := K) hφ hφU
    (T := ![T, T']) (d := ![d, d']) (P := ![P, P']) (c := ![1, -1])
    (hTU := Fin.forall_fin_two.2 ⟨hT, hT'⟩)
    (Fin.forall_fin_two.2 ⟨⟨h, ha⟩, ⟨h', ha'⟩⟩) (by simp [Fin.sum_univ_two, he])
  simpa [Fin.sum_univ_two, sub_eq_zero, ← sub_eq_add_neg] using this

end RibbonSkeinModule

end Canon

end
