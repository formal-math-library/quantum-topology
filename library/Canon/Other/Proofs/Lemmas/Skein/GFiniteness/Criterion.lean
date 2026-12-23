import Canon.Other.Proofs.Lemmas.LinearAlgebra.RankOneFinite
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Shapes
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Map
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# A criterion for finiteness of skein modules of ribbon categories

Let two disjoint open pieces of a manifold be given, such that every compact set missing a subset
of the first can be moved into the second by an isotopy preserving that subset. Suppose that the
colourings of any shape in the second piece are spanned by few colourings of one fixed shape, and
that in the first piece many graphs near the subset are told apart by colourings of one fixed shape
away from it. If the two numbers grow at the same rate, the skein module has finite dimension over
a field to which the coefficients are extended. No graph is measured: only the levels of colours.

## Main statements

* `Canon.Skein.finite_of_shapes`: the criterion.
-/

noncomputable section

open Set Function Submodule TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The image of a graph of an open piece in the manifold. -/
abbrev pieceGraph {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {U : TopologicalSpace.Opens M} (T : ClosedEmbeddedRibbonGraph κ Coupon I U) :
    ClosedEmbeddedRibbonGraph κ Coupon I M :=
  T.map contMDiff_subtype_val Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U)

/-- The image of a graph of an open piece lies in it. -/
lemma image_pieceGraph_subset {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {U : TopologicalSpace.Opens M} (T : ClosedEmbeddedRibbonGraph κ Coupon I U) :
    (pieceGraph T).1.image ⊆ U := by
  rw [pieceGraph, ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
  exact image_subset_iff.2 fun x _ => x.2

/-- A graph outside an open piece is outside the range of its inclusion. -/
lemma disjoint_range_val {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {U : TopologicalSpace.Opens M} {C : ClosedEmbeddedRibbonGraph κ Coupon I M}
    (h : Disjoint C.1.image U) : Disjoint C.1.image (range (Subtype.val : U → M)) := by
  rw [Subtype.range_coe]
  exact h

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A map applied to two cases of functions gives two cases. -/
lemma map_sumElim_apply {A B X α β : Type*} (φ : α → β) (g : A → X → α) (h : B → X → α)
    (d : A ⊕ B) (x : X) :
    φ (Sum.elim g h d x) = Sum.elim (fun a y => φ (g a y)) (fun b y => φ (h b y)) d x := by
  cases d <;> rfl

/-- The image of a union has the pieces of the union of the images. -/
lemma hasPieces_map_union (T S : EmbeddedRibbonGraph κ Coupon I M) (h : Disjoint T.image S.image)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (h' : Disjoint (T.map hf hinj himm).image (S.map hf hinj himm).image) :
    ((T.union S h).map hf hinj himm).HasPieces ((T.map hf hinj himm).union (S.map hf hinj himm) h')
      ((T.map hf hinj himm).union (S.map hf hinj himm) h').loop
      ((T.map hf hinj himm).union (S.map hf hinj himm) h').edge
      ((T.map hf hinj himm).union (S.map hf hinj himm) h').coupon := by
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · exact ((congrArg (fun l => tangentMap I J f (l t))
      (sumElim_symm_eq_append T.loop S.loop i).symm).trans (map_sumElim_apply _ _ _ _ t)).trans
      (congrFun (sumElim_symm_eq_append _ _ i) t)
  · exact map_sumElim_apply (tangentMap I J f) T.edge S.edge (finSumFinEquiv.symm i) t
  · exact map_sumElim_apply f T.coupon S.coupon (finSumFinEquiv.symm i) p

/-- The image under the identity has the same pieces. -/
lemma hasPieces_map_id (T : EmbeddedRibbonGraph κ Coupon I M) {f : M → M} (h : f = id)
    (hf : ContMDiff I I ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I I f x)) :
    (T.map hf hinj himm).HasPieces T T.loop T.edge T.coupon := by
  subst h
  exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => congrFun tangentMap_id (T.loop i t),
    fun i t _ => congrFun tangentMap_id (T.edge i t), fun _ _ _ => rfl⟩

/-- The image of the empty graph has the pieces of the empty graph. -/
lemma hasPieces_map_empty {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    ((ClosedEmbeddedRibbonGraph.empty κ Coupon I M).map hf hinj himm).1.HasPieces
      (ClosedEmbeddedRibbonGraph.empty κ Coupon J N).1
      (ClosedEmbeddedRibbonGraph.empty κ Coupon J N).1.loop
      (ClosedEmbeddedRibbonGraph.empty κ Coupon J N).1.edge
      (ClosedEmbeddedRibbonGraph.empty κ Coupon J N).1.coupon :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end EmbeddedRibbonGraph

variable [FiniteDimensional ℝ E] (o : ManifoldOrientation I M) (R : Type w) [CommRing R]
  (K : Type*) [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

namespace RibbonSkeinModule

/-- The class of a closed graph with coefficients extended to `K`. -/
def classOver (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) :
    K ⊗[R] RibbonSkeinModule o R V :=
  1 ⊗ₜ[R] mk o R T

variable {o R K}

/-- Graphs with the same pieces have the same class. -/
lemma classOver_eq_of_hasPieces {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon) :
    classOver o R K T = classOver o R K T' :=
  congrArg (fun x => (1 : K) ⊗ₜ[R] x) (mk_eq_mk_of_isIsotopic R (.rel _ _ (.of_hasPieces h)))

/-- Isotopic graphs have the same class. -/
lemma classOver_eq_of_isIsotopic {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : ClosedEmbeddedRibbonGraph.IsIsotopic T T') : classOver o R K T = classOver o R K T' :=
  congrArg (fun x => (1 : K) ⊗ₜ[R] x) (mk_eq_mk_of_isIsotopic R h)

/-- Classes that span the skein module span it after extending the coefficients. -/
lemma span_classOver_eq_top {A : Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I M)}
    (h : span R (mk o R '' A) = ⊤) : span K (classOver o R K '' A) = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a m =>
    have hm : (1 : K) ⊗ₜ[R] m ∈ span K (classOver o R K '' A) := by
      induction (h.symm ▸ mem_top : m ∈ span R (mk o R '' A)) using span_induction with
      | mem _ hy =>
        obtain ⟨T, hT, rfl⟩ := hy
        exact subset_span ⟨T, hT, rfl⟩
      | zero => rw [tmul_zero]; exact zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [tmul_add]; exact add_mem h₁ h₂
      | smul r _ _ h₁ => rw [tmul_smul]; exact smul_of_tower_mem _ r h₁
    have he : a ⊗ₜ[R] m = a • ((1 : K) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact smul_mem _ a hm

/-- A relation between evaluations in a cube holds between the classes after extending the
coefficients. -/
lemma sum_smul_classOver_eq_zero {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsPositiveEmbedding o φ) {P₀ : Skein.RibbonPicture V (CouponColour V) I M} {n : ℕ}
    {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {P : Fin n → Skein.SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {c : Fin n → R}
    (hT : ∀ i, Skein.IsDrawing (P i) (d i) ∧ Skein.GraphAgreesWith φ P₀ (P i) (T i))
    (hc : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) :
    ∑ i, algebraMap R K (c i) • classOver o R K (T i) = 0 := by
  simp only [classOver, algebraMap_smul, ← tmul_smul, ← tmul_sum,
    sum_smul_mk_eq_zero R hφ hT hc, tmul_zero]

end RibbonSkeinModule

open RibbonSkeinModule (classOver)

namespace Skein

/-- The colourings of each shape in the open piece are spanned, linearly in the level, by the
given families of graphs. -/
def SpansShapes (U : TopologicalSpace.Opens M) (lvl : V → ℕ)
    (S : ℕ → Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I U)) : Prop :=
  ∀ (n : ℕ) (X : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I U), ∃ c : ℕ,
    ∀ N, ∀ T : ClosedEmbeddedRibbonGraph V (CouponColour V) I U, X.IsColouring lvl N T →
      classOver (o.restrict U) R K T ∈
        span K (classOver (o.restrict U) R K '' S (c * (N + 1)))

/-- At every level, graphs inside any given neighbourhood of `G` and off the shape `Y`, as many
as `D` tells, are told apart by combinations of colourings of `Y` of linearly bounded level. -/
def HasShapeProbes (U₁ : TopologicalSpace.Opens M) (G : Set M) (lvl : V → ℕ) {n : ℕ}
    (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I U₁) (D : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ N, ∀ W : Set M, IsOpen W → G ⊆ W →
    ∃ (b : Fin (D N) → ClosedEmbeddedRibbonGraph V (CouponColour V) I U₁)
      (hd : ∀ t, Disjoint Y.1.image (b t).1.image), (∀ t, (pieceGraph (b t)).1.image ⊆ W) ∧
    ∀ s, ∃ (m : ℕ) (l : Fin m → ClosedEmbeddedRibbonGraph V (CouponColour V) I U₁)
      (hl : ∀ i, Y.IsColouring lvl (c * (N + 1)) (l i)) (a : Fin m → K), ∀ t,
        ∑ i, a i • classOver (o.restrict U₁) R K ((l i).union (b t) ((hl i).image_eq ▸ hd t)) =
          if s = t then classOver (o.restrict U₁) R K
            (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I U₁) else 0

variable {o R K}

/-- The class of a graph of an open piece goes to that of its union with a fixed graph outside
it. -/
def pairOver (U : TopologicalSpace.Opens M) (C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M)
    (hC : Disjoint C.1.image U) :
    K ⊗[R] RibbonSkeinModule (o.restrict U) R V →ₗ[K] K ⊗[R] RibbonSkeinModule o R V :=
  (RibbonSkeinModule.unionMap R contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict U) C (disjoint_range_val hC)).baseChange K

/-- The value of the pairing on a graph. -/
lemma pairOver_classOver {U : TopologicalSpace.Opens M}
    {C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hC : Disjoint C.1.image U)
    (x : ClosedEmbeddedRibbonGraph V (CouponColour V) I U) :
    pairOver U C hC (classOver (o.restrict U) R K x) = classOver o R K ((pieceGraph x).union C
      (hC.symm.mono_left (image_pieceGraph_subset x))) := by
  rw [pairOver, classOver, LinearMap.baseChange_tmul, RibbonSkeinModule.unionMap_mk]
  rfl

/-- A graph moved into the piece by a family that keeps it apart from the fixed graph pairs to
its union with that graph. -/
lemma pairOver_eq_of_family {U : TopologicalSpace.Opens M}
    {C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hC : Disjoint C.1.image U)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) {g : ℝ → M → M}
    (hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2) (hinj : ∀ s, Injective (g s))
    (himm : ∀ s p, Injective (mfderiv I I (g s) p)) (hg0 : g 0 = id)
    (hd : ∀ s, Disjoint (g s '' T.1.image) C.1.image)
    {x : ClosedEmbeddedRibbonGraph V (CouponColour V) I U}
    (hx : (pieceGraph x).1.HasPieces (T.map (hg.comp (contMDiff_const.prodMk contMDiff_id))
        (hinj 1) (himm 1)).1
      (T.map (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)).1.loop
      (T.map (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)).1.edge
      (T.map (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)).1.coupon)
    (hd₀ : Disjoint T.1.image C.1.image) :
    pairOver U C hC (classOver (o.restrict U) R K x) = classOver o R K (T.union C hd₀) := by
  have hsm : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have e : ∀ s, Disjoint (T.map (hsm s) (hinj s) (himm s)).1.image C.1.image := fun s => by
    rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    exact hd s
  rw [pairOver_classOver]
  refine (RibbonSkeinModule.classOver_eq_of_hasPieces
    (T := (T.map (hsm 1) (hinj 1) (himm 1)).union C (e 1))
    (hx.union (EmbeddedRibbonGraph.hasPieces_self C.1)
      (hC.symm.mono_left (image_pieceGraph_subset x)) (e 1))).symm.trans ?_
  refine (RibbonSkeinModule.classOver_eq_of_isIsotopic (.rel _ _
    (T.isotopyStep_map_family_union C hg hinj himm hd rfl rfl (e 0) (e 1)))).symm.trans ?_
  exact (RibbonSkeinModule.classOver_eq_of_hasPieces (T := T.union C hd₀)
    ((EmbeddedRibbonGraph.hasPieces_map_id T.1 hg0 (hsm 0) (hinj 0) (himm 0)).union
      (EmbeddedRibbonGraph.hasPieces_self C.1) (e 0) hd₀)).symm

/-- The pairing with `A` sends the union of `B` and `C` to that of `A` and `B` with `C`. -/
lemma pairOver_union {U : TopologicalSpace.Opens M}
    {A : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hA : Disjoint A.1.image U)
    (B C : ClosedEmbeddedRibbonGraph V (CouponColour V) I U) (h : Disjoint B.1.image C.1.image)
    (hAB : Disjoint A.1.image (pieceGraph B).1.image)
    (hABC : Disjoint (A.union (pieceGraph B) hAB).1.image (pieceGraph C).1.image) :
    pairOver U A hA (classOver (o.restrict U) R K (B.union C h)) =
      classOver o R K ((A.union (pieceGraph B) hAB).union (pieceGraph C) hABC) := by
  have hi := EmbeddedRibbonGraph.image_union A.1 (pieceGraph B).1 hAB
  have hBC : Disjoint (pieceGraph B).1.image (pieceGraph C).1.image :=
    hABC.mono_left (hi ▸ subset_union_right)
  have h' : Disjoint ((pieceGraph B).union (pieceGraph C) hBC).1.image A.1.image := by
    rw [ClosedEmbeddedRibbonGraph.union, EmbeddedRibbonGraph.image_union]
    exact disjoint_union_left.2 ⟨hAB.symm, (hABC.mono_left (hi ▸ subset_union_left)).symm⟩
  have hp₁ : (pieceGraph (B.union C h)).1.HasPieces ((pieceGraph B).union (pieceGraph C) hBC).1
      ((pieceGraph B).union (pieceGraph C) hBC).1.loop
      ((pieceGraph B).union (pieceGraph C) hBC).1.edge
      ((pieceGraph B).union (pieceGraph C) hBC).1.coupon :=
    EmbeddedRibbonGraph.hasPieces_map_union B.1 C.1 h contMDiff_subtype_val
      Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U) hBC
  have hd : Disjoint (pieceGraph (B.union C h)).1.image A.1.image :=
    hA.symm.mono_left (image_pieceGraph_subset _)
  have hp₂ : ((pieceGraph (B.union C h)).union A hd).1.HasPieces
      (((pieceGraph B).union (pieceGraph C) hBC).union A h').1
      (((pieceGraph B).union (pieceGraph C) hBC).union A h').1.loop
      (((pieceGraph B).union (pieceGraph C) hBC).union A h').1.edge
      (((pieceGraph B).union (pieceGraph C) hBC).union A h').1.coupon :=
    hp₁.union (EmbeddedRibbonGraph.hasPieces_self A.1) hd h'
  rw [pairOver_classOver]
  refine (RibbonSkeinModule.classOver_eq_of_hasPieces hp₂).symm.trans ?_
  refine (RibbonSkeinModule.classOver_eq_of_hasPieces
    (T := A.union ((pieceGraph B).union (pieceGraph C) hBC) h'.symm)
    (T' := ((pieceGraph B).union (pieceGraph C) hBC).union A h')
    (EmbeddedRibbonGraph.hasPieces_union_comm A.1
      ((pieceGraph B).union (pieceGraph C) hBC).1 h'.symm)).symm.trans ?_
  exact (RibbonSkeinModule.classOver_eq_of_hasPieces
    (T := (A.union (pieceGraph B) hAB).union (pieceGraph C) hABC)
    (T' := A.union ((pieceGraph B).union (pieceGraph C) hBC) h'.symm)
    (EmbeddedRibbonGraph.hasPieces_union_assoc A.1 (pieceGraph B).1 (pieceGraph C).1 hAB hABC hBC
      h'.symm)).symm

/-- The pairing sends the empty graph to the fixed graph. -/
lemma pairOver_empty {U : TopologicalSpace.Opens M}
    {C : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} (hC : Disjoint C.1.image U) :
    pairOver U C hC (classOver (o.restrict U) R K
      (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I U)) = classOver o R K C := by
  have he : Disjoint (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M).1.image
      C.1.image := by
    simp [EmbeddedRibbonGraph.image, ClosedEmbeddedRibbonGraph.empty]
  rw [pairOver_classOver]
  exact (RibbonSkeinModule.classOver_eq_of_hasPieces
    (T := (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M).union C he)
    ((EmbeddedRibbonGraph.hasPieces_map_empty contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold U)).union
      (EmbeddedRibbonGraph.hasPieces_self C.1) (hC.symm.mono_left (image_pieceGraph_subset _))
        he)).symm.trans
    (RibbonSkeinModule.classOver_eq_of_hasPieces
      (EmbeddedRibbonGraph.hasPieces_empty_union C.1 he)).symm

omit [FiniteDimensional ℝ E] [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- The colourings of two shapes in two pieces, moved together into a piece, are colourings of
one shape there, linearly in the level. -/
lemma exists_moved_shape {U₁ U₂ : TopologicalSpace.Opens M} {n₁ n₂ : ℕ}
    (Y : ClosedEmbeddedRibbonGraph (Fin n₁) (fun _ _ => PUnit.{1}) I U₁)
    (Z : ClosedEmbeddedRibbonGraph (Fin n₂) (fun _ _ => PUnit.{1}) I U₂)
    (hZY : Disjoint (pieceGraph Z).1.image (pieceGraph Y).1.image) {f : M → M}
    (hf : ContMDiff I I ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I I f x))
    (hfU : f '' ((pieceGraph Z).1.image ∪ (pieceGraph Y).1.image) ⊆ U₂) (lvl : V → ℕ) :
    ∃ X : ClosedEmbeddedRibbonGraph (Fin (n₂ + n₁)) (fun _ _ => PUnit.{1}) I U₂,
      ∀ N, ∀ z : ClosedEmbeddedRibbonGraph V (CouponColour V) I U₂, Z.IsColouring lvl N z →
        ∀ l : ClosedEmbeddedRibbonGraph V (CouponColour V) I U₁, Y.IsColouring lvl N l →
          ∀ hzl : Disjoint (pieceGraph z).1.image (pieceGraph l).1.image,
            ∃ x, X.IsColouring lvl N x ∧
              (pieceGraph x).1.HasPieces (((pieceGraph z).union (pieceGraph l) hzl).map hf hinj
                  himm).1
                (((pieceGraph z).union (pieceGraph l) hzl).map hf hinj himm).1.loop
                (((pieceGraph z).union (pieceGraph l) hzl).map hf hinj himm).1.edge
                (((pieceGraph z).union (pieceGraph l) hzl).map hf hinj himm).1.coupon := by
  set XM : ClosedEmbeddedRibbonGraph (Fin (n₂ + n₁)) (fun _ _ => PUnit.{1}) I M :=
    ((pieceGraph Z).recolour (Coupon' := fun _ _ => PUnit.{1}) (Fin.castAdd n₁) fun _ => ⟨⟩).union
      ((pieceGraph Y).recolour (Fin.natAdd n₂) fun _ => ⟨⟩) hZY
  have hXM : XM.1.image = (pieceGraph Z).1.image ∪ (pieceGraph Y).1.image :=
    EmbeddedRibbonGraph.image_union _ _ hZY
  obtain ⟨X₂, hX₂⟩ := (XM.map hf hinj himm).exists_map_val U₂ (by
    rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map, hXM]
    exact hfU)
  refine ⟨X₂, fun N z hz l hl hzl => ?_⟩
  obtain ⟨x₀, hx₀, hx₀p⟩ := ClosedEmbeddedRibbonGraph.IsColouring.exists_union hZY
    (hz.map contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold U₂))
    (hl.map contMDiff_subtype_val Subtype.val_injective
      (injective_mfderiv_opens_val_of_isManifold U₁)) hzl
  obtain ⟨x₁, hx₁, hx₁p⟩ := (hx₀.map hf hinj himm).exists_hasPieces hX₂
  obtain ⟨x, hx, rfl⟩ := ClosedEmbeddedRibbonGraph.IsColouring.exists_of_map
    contMDiff_subtype_val Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U₂) hx₁
  exact ⟨x, hx, (hx₀p.map hf hinj himm).trans hx₁p⟩

/-- When every compact set off `G` moves into the piece and the classes of the graphs off `G`
span, the spanning families of the piece exhaust the skein module. -/
lemma iSup_map_span_eq_top {U : TopologicalSpace.Opens M} {G : Set M}
    (hoff : span R (RibbonSkeinModule.mk (V := V) o R '' {T | Disjoint T.1.image G}) = ⊤)
    (hcarry : ∀ C, IsCompact C → Disjoint C G → ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s p, Injective (mfderiv I I (g s) p)) ∧ g 0 = id ∧ (∀ s, g s '' G = G) ∧ g 1 '' C ⊆ U)
    (lvl : V → ℕ) {S : ℕ → Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I U)}
    (hspan : SpansShapes o R K U lvl S) :
    ⨆ N, ⨆ n ≤ N, (span K (classOver (o.restrict U) R K '' S n)).map
      ((RibbonSkeinModule.map R contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict U)).baseChange K) = ⊤ := by
  refine eq_top_iff.2 (RibbonSkeinModule.span_classOver_eq_top (K := K) hoff ▸ span_le.2 ?_)
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨f, hf, hfinj, hfimm, hf0, -, hfU⟩ := hcarry L.1.image L.1.isCompact_image hL
  have hfs : ∀ s, ContMDiff I I ∞ (f s) := fun s =>
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨x, hx⟩ := (L.map (hfs 1) (hfinj 1) (hfimm 1)).exists_map_val U
    (by rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]; exact hfU)
  obtain ⟨n, X, x', N, hcol, hx'⟩ := x.exists_isColouring (lvl := lvl) (𝟙_ V)
  obtain ⟨c, hc⟩ := hspan n X
  have he : classOver o R K L = (RibbonSkeinModule.map R contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict U)).baseChange K
        (classOver (o.restrict U) R K x') := by
    rw [classOver, classOver, LinearMap.baseChange_tmul, RibbonSkeinModule.map_mk]
    refine (RibbonSkeinModule.classOver_eq_of_isIsotopic
      (L.isIsotopic_map hf hfinj hfimm (congrFun hf0))).trans ?_
    refine (RibbonSkeinModule.classOver_eq_of_hasPieces hx).trans ?_
    exact RibbonSkeinModule.classOver_eq_of_hasPieces (hx'.map contMDiff_subtype_val
      Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U))
  rw [SetLike.mem_coe, he]
  exact mem_iSup_of_mem (c * (N + 1)) (mem_iSup_of_mem (c * (N + 1)) (mem_iSup_of_mem le_rfl
    (mem_map_of_mem (hc N x' hcol))))

variable [T2Space M]

/-- Two disjoint pieces, the first with enough probes and the second spanned by few colourings of
one shape, make the skein module of a ribbon category finite-dimensional over `K`. -/
theorem finite_of_shapes {U₁ U₂ : TopologicalSpace.Opens M} (hU : Disjoint (U₁ : Set M) U₂)
    {G : Set M} (hG : G ⊆ U₁)
    (hoff : span R (RibbonSkeinModule.mk (V := V) o R '' {T | Disjoint T.1.image G}) = ⊤)
    (hcarry : ∀ C, IsCompact C → Disjoint C G → ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s p, Injective (mfderiv I I (g s) p)) ∧ g 0 = id ∧ (∀ s, g s '' G = G) ∧ g 1 '' C ⊆ U₂)
    (lvl : V → ℕ) {n₁ n₂ : ℕ}
    (Y : ClosedEmbeddedRibbonGraph (Fin n₁) (fun _ _ => PUnit.{1}) I U₁)
    (hY : Disjoint (pieceGraph Y).1.image G) {D₁ : ℕ → ℕ}
    (hprobe : HasShapeProbes o R K U₁ G lvl Y D₁)
    (Z : ClosedEmbeddedRibbonGraph (Fin n₂) (fun _ _ => PUnit.{1}) I U₂)
    {S : ℕ → Set (ClosedEmbeddedRibbonGraph V (CouponColour V) I U₂)} {D₂ : ℕ → ℕ}
    (hS : ∀ N, (S N).Finite) (hScard : ∀ N, (S N).ncard ≤ D₂ N) {c₂ : ℕ}
    (hSZ : ∀ N, ∀ z ∈ S N, Z.IsColouring lvl (c₂ * (N + 1)) z)
    (hspan : SpansShapes o R K U₂ lvl S)
    (hD₁ : ∀ N, 1 ≤ D₁ N) (hD : ∀ k : ℕ, ∃ C, ∀ n, ∃ m ≥ n, D₂ (k * (m + 1)) ≤ C * D₁ m) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) := by
  classical
  obtain ⟨c₁, hP⟩ := hprobe
  have hZG : Disjoint (pieceGraph Z).1.image G :=
    hU.symm.mono (image_pieceGraph_subset Z) hG
  have hZY : Disjoint (pieceGraph Z).1.image (pieceGraph Y).1.image :=
    hU.symm.mono (image_pieceGraph_subset Z) (image_pieceGraph_subset Y)
  set C₀ := (pieceGraph Z).1.image ∪ (pieceGraph Y).1.image
  have hC₀ : IsCompact C₀ :=
    (pieceGraph Z).1.isCompact_image.union (pieceGraph Y).1.isCompact_image
  obtain ⟨g₀, hg₀, hg₀inj, hg₀imm, hg₀0, hg₀G, hg₀C⟩ :=
    hcarry C₀ hC₀ (disjoint_union_left.2 ⟨hZG, hY⟩)
  -- the isotopy, stationary outside the unit interval of times
  set g : ℝ → M → M := fun s => g₀ (Real.smoothTransition s) with hgdef
  have hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2 :=
    hg₀.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hginj : ∀ s, Injective (g s) := fun s => hg₀inj _
  have hgimm : ∀ s p, Injective (mfderiv I I (g s) p) := fun s p => hg₀imm _ p
  have hg0 : g 0 = id := by simp only [hgdef, Real.smoothTransition.zero, hg₀0]
  have hg1 : g 1 = g₀ 1 := by simp only [hgdef, Real.smoothTransition.one]
  have hgs : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  set Sw : Set M := (fun p : ℝ × M => g₀ p.1 p.2) '' (Icc 0 1 ×ˢ C₀)
  have hSw : IsCompact Sw := (isCompact_Icc.prod hC₀).image hg₀.continuous
  have hgSw : ∀ s, g s '' C₀ ⊆ Sw := by
    rintro s _ ⟨x, hx, rfl⟩
    exact ⟨(_, x), ⟨⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, hx⟩, rfl⟩
  have hSwG : Disjoint Sw G := by
    rw [disjoint_left]
    rintro _ ⟨⟨s, x⟩, ⟨-, hx⟩, rfl⟩ hxG
    obtain ⟨y, hy, hyx⟩ := (hg₀G s).symm ▸ hxG
    exact (disjoint_union_left.2 ⟨hZG, hY⟩).notMem_of_mem_left hx (hg₀inj s hyx ▸ hy)
  set W : Set M := (U₁ : Set M) ∩ Swᶜ
  have hW : IsOpen W := U₁.2.inter hSw.isClosed.isOpen_compl
  have hGW : G ⊆ W := subset_inter hG hSwG.subset_compl_left
  -- the moved union of the two shapes, as a shape of the second piece
  obtain ⟨X₂, hX₂⟩ := exists_moved_shape Y Z hZY (hgs 1) (hginj 1) (hgimm 1)
    (hg1 ▸ hg₀C) lvl
  obtain ⟨cX, hcX⟩ := hspan _ X₂
  set k₀ := c₁ + c₂ + 1
  obtain ⟨Cd, hCd⟩ := hD (cX * k₀)
  -- the exhaustion
  set emb : K ⊗[R] RibbonSkeinModule (o.restrict U₂) R V →ₗ[K] K ⊗[R] RibbonSkeinModule o R V :=
    (RibbonSkeinModule.map R contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict U₂)).baseChange K with hemb
  set Wl : ℕ → Submodule K (K ⊗[R] RibbonSkeinModule o R V) := fun N =>
    ⨆ n ≤ N, (span K (classOver (o.restrict U₂) R K '' S n)).map emb
  have hmono : Monotone Wl := fun a b hab =>
    iSup₂_le fun n hn => le_iSup₂_of_le n (hn.trans hab) le_rfl
  have htop : ⨆ n, Wl n = ⊤ := iSup_map_span_eq_top hoff hcarry lvl hspan
  -- the pairings
  choose b hd hbW hid using fun N => hP N W hW hGW
  have hbU : ∀ N t, Disjoint (pieceGraph (b N t)).1.image U₂ := fun N t =>
    hU.mono_left ((hbW N t).trans inter_subset_left)
  set T : ∀ N, K ⊗[R] RibbonSkeinModule (o.restrict U₂) R V →ₗ[K]
      Fin (D₁ N) → K ⊗[R] RibbonSkeinModule o R V := fun N =>
    LinearMap.pi fun t => pairOver U₂ (pieceGraph (b N t)) (hbU N t)
  have : ∀ N, Nonempty (Fin (D₁ N)) := fun N => ⟨⟨0, hD₁ N⟩⟩
  have hfinS : ∀ N, Module.Finite K
      (span K (classOver (o.restrict U₂) R K '' S (cX * k₀ * (N + 1)))) := fun N =>
    FiniteDimensional.span_of_finite K ((hS _).image _)
  refine finite_of_frequently_single_mem hmono htop T
    (fun N => span K (classOver (o.restrict U₂) R K '' S (cX * k₀ * (N + 1)))) Cd (fun n => ?_) ?_
  · obtain ⟨m, hm, hmD⟩ := hCd n
    refine ⟨m, hm, ?_⟩
    rw [Fintype.card_fin]
    refine le_trans ?_ hmD
    have hfin := (hS (cX * k₀ * (m + 1))).image (classOver (o.restrict U₂) R K)
    have := hfin.fintype
    refine (finrank_span_le_card _).trans ?_
    rw [← ncard_eq_toFinset_card']
    exact (ncard_image_le (hS _)).trans (hScard _)
  intro m v hv s
  obtain ⟨q, l, hl, a, hla⟩ := hid m s
  suffices hz : ∀ n' ≤ m, ∀ z ∈ S n', Pi.single s (emb (classOver (o.restrict U₂) R K z)) ∈
      (span K (classOver (o.restrict U₂) R K '' S (cX * k₀ * (m + 1)))).map (T m) by
    have : Wl m ≤ comap (LinearMap.single K (fun _ : Fin (D₁ m) =>
        K ⊗[R] RibbonSkeinModule o R V) s)
        ((span K (classOver (o.restrict U₂) R K '' S (cX * k₀ * (m + 1)))).map (T m)) := by
      refine iSup₂_le fun n' hn' => ?_
      rw [map_le_iff_le_comap, span_le]
      rintro _ ⟨z, hzS, rfl⟩
      exact hz n' hn' z hzS
    exact this hv
  intro n' hn' z hzS
  set Nm := c₁ * (m + 1) + c₂ * (m + 1) + m
  have hzcol : Z.IsColouring lvl Nm z := (hSZ n' z hzS).mono _ (le_add_right
    (le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn'))))
  have hlcol : ∀ i, Y.IsColouring lvl Nm (l i) := fun i =>
    (hl i).mono _ (le_add_right (le_add_right le_rfl))
  set zp := pieceGraph z
  have hzp : zp.1.image = (pieceGraph Z).1.image := (hzcol.map _ _ _).image_eq
  have hlp : ∀ i, (pieceGraph (l i)).1.image = (pieceGraph Y).1.image := fun i =>
    ((hlcol i).map _ _ _).image_eq
  have hzl : ∀ i, Disjoint zp.1.image (pieceGraph (l i)).1.image := fun i => by
    rw [hzp, hlp]; exact hZY
  have hx : ∀ i, (zp.union (pieceGraph (l i)) (hzl i)).1.image = C₀ := fun i => by
    rw [ClosedEmbeddedRibbonGraph.union, EmbeddedRibbonGraph.image_union, hzp, hlp]
  have hd₀ : ∀ i t, Disjoint (zp.union (pieceGraph (l i)) (hzl i)).1.image
      (pieceGraph (b m t)).1.image := fun i t => by
    rw [hx]
    refine disjoint_left.2 fun y hy hyb => ?_
    exact (hbW m t hyb).2 (hgSw 0 ⟨y, hy, congrFun hg0 y⟩)
  have key : ∀ i, ∃ x' : ClosedEmbeddedRibbonGraph V (CouponColour V) I U₂,
      classOver (o.restrict U₂) R K x' ∈
        span K (classOver (o.restrict U₂) R K '' S (cX * k₀ * (m + 1))) ∧
      ∀ t, pairOver U₂ (pieceGraph (b m t)) (hbU m t) (classOver (o.restrict U₂) R K x') =
        classOver o R K ((zp.union (pieceGraph (l i)) (hzl i)).union (pieceGraph (b m t))
          (hd₀ i t)) := fun i => by
    obtain ⟨x', hx', hp⟩ := hX₂ Nm z hzcol (l i) (hlcol i) (hzl i)
    refine ⟨x', ?_, fun t => pairOver_eq_of_family _ _ hg hginj hgimm hg0 (fun s => ?_) hp _⟩
    · have h := hcX Nm x' hx'
      rwa [show cX * (Nm + 1) = cX * k₀ * (m + 1) by simp only [Nm, k₀]; ring] at h
    · rw [hx]
      exact disjoint_left.2 fun y hy hyb => (hbW m t hyb).2 (hgSw s hy)
  choose x' hx'S hx'T using key
  refine ⟨∑ i, a i • classOver (o.restrict U₂) R K (x' i),
    sum_mem fun i _ => smul_mem _ _ (hx'S i), funext fun t => ?_⟩
  -- the identity in the first piece, put beside the graph of the second
  have hzU : Disjoint zp.1.image U₁ := hU.symm.mono_left (image_pieceGraph_subset z)
  have hu := congrArg (pairOver (o := o) U₁ zp hzU) (hla t)
  simp only [map_sum, map_smul] at hu
  have hleft : ∀ i, pairOver U₁ zp hzU (classOver (o.restrict U₁) R K
      ((l i).union (b m t) ((hl i).image_eq ▸ hd m t))) =
      pairOver U₂ (pieceGraph (b m t)) (hbU m t) (classOver (o.restrict U₂) R K (x' i)) :=
    fun i => (pairOver_union hzU _ _ _ (hzl i) (hd₀ i t)).trans (hx'T i t).symm
  simp only [hleft] at hu
  calc T m (∑ i, a i • classOver (o.restrict U₂) R K (x' i)) t
      = ∑ i, a i • pairOver U₂ (pieceGraph (b m t)) (hbU m t)
          (classOver (o.restrict U₂) R K (x' i)) := by
        simp only [T, LinearMap.pi_apply, map_sum, map_smul]
    _ = _ := hu
    _ = (Pi.single s (emb (classOver (o.restrict U₂) R K z)) :
          Fin (D₁ m) → K ⊗[R] RibbonSkeinModule o R V) t := by
        rcases eq_or_ne s t with rfl | hst
        · rw [if_pos rfl, Pi.single_eq_same, pairOver_empty, hemb, classOver, classOver,
            LinearMap.baseChange_tmul, RibbonSkeinModule.map_mk]
        · rw [if_neg hst, map_zero, Pi.single_eq_of_ne hst.symm]

end Skein

end Canon

end
