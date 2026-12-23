import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# Relations between classes in the skein module of a ribbon category

Isotopic graphs have one class, and a relation between the evaluations in an embedded cube holds
between the classes.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory

namespace Canon

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : ManifoldOrientation I M) (R : Type w) [CommRing R]
  (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

namespace RibbonSkeinModule

variable {V}

variable {o}

/-- Isotopic graphs have the same class. -/
lemma mk_eq_mk_of_isIsotopic {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    (h : ClosedEmbeddedRibbonGraph.IsIsotopic T T') : mk o R T = mk o R T' :=
  congrArg Submodule.Quotient.mk (congrArg (Finsupp.single · 1) (Quotient.sound h))

/-- A relation between evaluations in a cube holds between the classes of the graphs. -/
lemma sum_smul_mk_eq_zero {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsPositiveEmbedding o φ)
    {K : Skein.RibbonPicture V (CouponColour V) I M} {n : ℕ} {s t : List (TangleEnd V)}
    {d : Fin n → SlicedTangle V (CouponColour V) s t}
    {P : Fin n → Skein.SpacePicture V (CouponColour V)}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {c : Fin n → R}
    (hT : ∀ i, Skein.IsDrawing (P i) (d i) ∧ Skein.GraphAgreesWith φ K (P i) (T i))
    (hc : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) : ∑ i, c i • mk o R (T i) = 0 := by
  have h : ∑ i, Finsupp.single
      (Quotient.mk (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) I M) (T i)) (c i) ∈
      Skein.ribbonRelations o R V :=
    Submodule.subset_span ⟨φ, K, n, s, t, d, P, T, c, hφ, hT, hc, rfl⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  simp [mk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single]

end RibbonSkeinModule

end Canon
