import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Topology.Connected.Basic

/-!
# The endpoint grading of the Muller algebra

The degree of a diagram counts its ends at each point. Every relation of the Muller algebra is
homogeneous for this degree, so the algebra has a coaction of the monoid algebra of the degrees
which puts the class of a link in the degree of the link, and on every component of the surface
the total degree is even.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D D' : CurveDiagram S}

/-- The number of ends of a diagram at each point. -/
def endDegree (D : CurveDiagram S) : S.carrier →₀ ℕ :=
  ∑ a : D.ends, Finsupp.single (D.endPoint a) 1

lemma endDegree_eq_of_equiv (E : D'.ends ≃ D.ends)
    (hE : ∀ a, D.endPoint (E a) = D'.endPoint a) : D'.endDegree = D.endDegree :=
  Fintype.sum_equiv E _ _ fun a => by rw [hE]

/-- Diagrams with the same points near the marked points have the same degree. -/
lemma endDegree_eq_of_diff {W : Set S.carrier} (hW : IsClosed W) (hWm : ∀ x ∈ S.marked, x ∉ W)
    (h : D'.image \ W = D.image \ W) : D'.endDegree = D.endDegree := by
  obtain ⟨E, hE⟩ := exists_endEquiv hW hWm h
  exact endDegree_eq_of_equiv E fun a => (hE a).1

lemma endDegree_eq_of_image_eq (h : D'.image = D.image) : D'.endDegree = D.endDegree :=
  endDegree_eq_of_diff isClosed_empty (fun _ _ => id) (by rw [h])

@[simp] lemma endDegree_empty : (CurveDiagram.empty S).endDegree = 0 :=
  Finset.sum_eq_zero fun a _ => a.1.1.elim0

lemma IsUnion.endDegree {D₁ D₂ : CurveDiagram S} (h : CurveDiagram.IsUnion D₁ D₂ D) :
    D.endDegree = D₁.endDegree + D₂.endDegree := by
  obtain ⟨E, hE, -⟩ := h.exists_endEquiv
  rw [CurveDiagram.endDegree, ← E.sum_comp, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => by rw [hE]; rfl)
    (Finset.sum_congr rfl fun c _ => by rw [hE]; rfl)

open scoped Classical in
/-- On every component of the surface the ends are even in number: both ends of an arc lie on
the component of the arc. -/
lemma endDegree_mapDomain_even (D : CurveDiagram S) :
    ∃ g, Finsupp.mapDomain (ConnectedComponents.mk (α := S.carrier)) D.endDegree = 2 • g := by
  refine ⟨∑ i, if D.isArc i = true then Finsupp.single (ConnectedComponents.mk (D.curve i 0)) 1
    else 0, ?_⟩
  have hc : ∀ i, D.isArc i = true →
      ConnectedComponents.mk (D.curve i 1) = ConnectedComponents.mk (D.curve i 0) := fun i hi => by
    have h := D.isTransverse.continuousOn i
    simp only [hi, paramDomain, Bool.cond_true] at h
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_Icc.image _ h).subset_connectedComponent
        (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
        (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
  have e : D.endDegree = ∑ p ∈ D.ends, Finsupp.single (D.curve p.1 (endParam p.2)) 1 :=
    Finset.sum_coe_sort D.ends fun p => Finsupp.single (D.curve p.1 (endParam p.2)) 1
  rw [e, CurveDiagram.ends, Finset.sum_filter, Fintype.sum_prod_type, Finsupp.mapDomain_finsetSum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : D.isArc i = true
  · simp only [hi, if_true, Fintype.sum_bool, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      endParam, Bool.cond_true, Bool.cond_false, hc i hi, two_smul]
  · simp [hi]

lemma IsResolution.endDegree {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ D DA DB) :
    DA.endDegree = D.endDegree ∧ DB.endDegree = D.endDegree := by
  obtain ⟨hw, -, -, -, hA, hB⟩ := h
  obtain ⟨W, hW, hsub, hWm⟩ := hw.exists_isClosed
  have key : ∀ E : CurveDiagram S,
      E.image \ φ '' modelSquare = D.image \ φ '' modelSquare → E.image \ W = D.image \ W :=
    fun E hE => by
      have : ∀ A : Set S.carrier, A \ W = (A \ φ '' modelSquare) \ W := fun A => by
        rw [sdiff_sdiff_left, sup_eq_right.2 hsub]
      rw [this, hE, ← this]
  exact ⟨endDegree_eq_of_diff hW hWm (key DA hA), endDegree_eq_of_diff hW hWm (key DB hB)⟩

lemma IsLoopRemoval.endDegree {k : ℕ} (h : CurveDiagram.IsLoopRemoval k D D') :
    D.endDegree = D'.endDegree := by
  obtain ⟨f, hf, -, hm, -, -, hD'⟩ := h
  refine endDegree_eq_of_diff ((((isClosed_eq (by fun_prop) continuous_const).isCompact).image
    hf.continuous).isClosed) (fun x hx hx' => (hm x hx').2 hx) ?_
  rw [hD', sdiff_sdiff_left, sup_idem]

end CurveDiagram

lemma Link.IsHomotopic.endDegree {L L' : Link S} (h : L.IsHomotopic L') :
    L.endDegree = L'.endDegree := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, -, h0, -, h1, -⟩ := hstep
    let E : L.ends ≃ (Φ 1).ends :=
      ((e 1).prodCongr (Equiv.refl Bool)).subtypeEquiv fun a => by
        simp [CurveDiagram.ends, hA 1 a.1]
    rw [← CurveDiagram.endDegree_eq_of_image_eq h1]
    exact CurveDiagram.endDegree_eq_of_equiv E fun a =>
      Link.family_apply_endParam hA hc h0 (CurveDiagram.isArc_of_mem_ends a) a.1.2 1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace MullerAlgebra

/-- The endpoint grading: the homomorphism which puts the class of a link in the degree of the
link. -/
theorem exists_endGrading (S : MarkedSurface) {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ δ : MullerAlgebra S R v →ₐ[R] AddMonoidAlgebra (MullerAlgebra S R v) (S.carrier →₀ ℕ),
      ∀ L, δ (mk R v L) = AddMonoidAlgebra.single L.endDegree (mk R v L) := by
  let g : FreeAlgebra R (Link S) →ₐ[R]
      AddMonoidAlgebra (MullerAlgebra S R v) (S.carrier →₀ ℕ) :=
    FreeAlgebra.lift R fun L => AddMonoidAlgebra.single L.endDegree (mk R v L)
  have hrel : ∀ {a b}, mullerRelation S R v a b →
      RingQuot.mkAlgHom R (mullerRelation S R v) a = RingQuot.mkAlgHom R (mullerRelation S R v) b :=
    fun h => RingQuot.mkAlgHom_rel R h
  have hr : ∀ a b, mullerRelation S R v a b → g a = g b := by
    intro a b hab
    have he := hrel hab
    rcases hab with ⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, ⟨φ, h, -⟩, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
      ⟨L, h, rfl, rfl⟩ <;>
      simp only [g, map_mul, map_smul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single] at he ⊢
    · rw [h.endDegree]; exact congrArg _ he
    · rw [show (Link.empty S).endDegree = 0 from CurveDiagram.endDegree_empty,
        AddMonoidAlgebra.one_def]
      exact congrArg _ he
    · rw [h.1.endDegree]; exact congrArg _ he
    · rw [CurveDiagram.endDegree_eq_of_image_eq h.1]; exact congrArg _ he
    · rw [h.endDegree.1, h.endDegree.2, ← AddMonoidAlgebra.single_add]; exact congrArg _ he
    · rw [h.1.endDegree]; exact congrArg _ he
    · rw [show mk R v L = 0 from he, AddMonoidAlgebra.single_zero]
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩, fun L => ?_⟩
  simp [mk, g]

end MullerAlgebra

end Canon.MarkedSurface

end
