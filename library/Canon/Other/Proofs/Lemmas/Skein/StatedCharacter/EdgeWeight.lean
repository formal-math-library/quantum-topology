import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Column
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two

/-!
# Weights of tangles from a matrix on every boundary edge

In an algebra over two elements let every boundary edge carry a two by two matrix of determinant
one. The state at each end selects a row; an arc weighs the determinant of its two rows and a
tangle without loops the product over its arcs. Expanding the rows writes this weight as a
combination of the values of no loops and opposite signs.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {A : Type*} [CommRing A]

variable (F A) in
/-- A matrix with rows and columns indexed by signs at every boundary point, constant along edges
and of determinant one in characteristic two. -/
structure EdgeMatrix where
  /-- The entries at a point. -/
  entry : F → ℤˣ → ℤˣ → A
  constant : ∀ x y, SameBoundaryEdge x y → entry x = entry y
  det_eq : ∀ x, entry x 1 1 * entry x (-1) (-1) + entry x 1 (-1) * entry x (-1) 1 = 1

variable (F A) in
/-- The identity matrix on every edge. -/
def EdgeMatrix.identity : EdgeMatrix F A where
  entry _ s t := if s = t then 1 else 0
  constant _ _ _ := rfl
  det_eq _ := by simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A continuous function without zeros on the boundary has constant sign on each edge. -/
lemma SameBoundaryEdge.neg_iff {f : F → ℝ} (hf : Continuous f)
    (h0 : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → f x ≠ 0) {x y : F} (h : SameBoundaryEdge x y) :
    f x < 0 ↔ f y < 0 := by
  set B := (𝓡∂ 2).boundary F
  have hxB : x ∈ B := connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  have hp := (isPreconnected_connectedComponentIn (F := B) (x := x)).image f hf.continuousOn
  have hne : (0 : ℝ) ∉ f '' connectedComponentIn B x := fun ⟨p, hp, e⟩ =>
    h0 p (connectedComponentIn_subset B x hp) e
  have hx : f x ∈ f '' connectedComponentIn B x := ⟨x, mem_connectedComponentIn hxB, rfl⟩
  have hy : f y ∈ f '' connectedComponentIn B x := ⟨y, h, rfl⟩
  constructor <;> intro hlt <;> by_contra hge
  · exact hne (hp.Icc_subset hx hy ⟨hlt.le, not_lt.1 hge⟩)
  · exact hne (hp.Icc_subset hy hx ⟨hlt.le, not_lt.1 hge⟩)

/-- The matrix `L` where the function `f` is negative and `N` elsewhere. -/
def EdgeMatrix.ofSide {f : F → ℝ} (hf : Continuous f)
    (h0 : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → f x ≠ 0) (L N : ℤˣ → ℤˣ → A)
    (hL : L 1 1 * L (-1) (-1) + L 1 (-1) * L (-1) 1 = 1)
    (hN : N 1 1 * N (-1) (-1) + N 1 (-1) * N (-1) 1 = 1) : EdgeMatrix F A where
  entry x := if f x < 0 then L else N
  constant _ _ h := if_congr (h.neg_iff hf h0) rfl rfl
  det_eq x := by
    split_ifs
    exacts [hL, hN]

/-- The symmetric pairing of two rows: their determinant in characteristic two. -/
def rowPairing (v w : ℤˣ → A) : A := v 1 * w (-1) + v (-1) * w 1

lemma rowPairing_comm (v w : ℤˣ → A) : rowPairing v w = rowPairing w v := by
  simp only [rowPairing]
  ring

namespace StatedTangle

/-- The row selected at an end. -/
def endRow (M : EdgeMatrix F A) (α : StatedTangle F) (p : α.End) : ℤˣ → A :=
  M.entry (α.endPoint p).proj.1 (α.state p)

/-- The weight of a stated tangle. -/
def edgeValue (M : EdgeMatrix F A) (α : StatedTangle F) : A :=
  if α.numLoops = 0 then ∏ i, rowPairing (α.endRow M (i, false)) (α.endRow M (i, true)) else 0

lemma IsotopyStep.edgeValue_eq {M : EdgeMatrix F A} {α β : StatedTangle F}
    (h : α.IsotopyStep β) : α.edgeValue M = β.edgeValue M := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, -, hΨ, hband, -, h0, -, h1⟩, hs⟩ := h
  have hrow : ∀ i b, β.endRow M (e i, xor (r i) b) = α.endRow M (i, b) := by
    intro i b
    have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    set c : ℝ → F := fun s => (Ψ i (s, endTime b)).proj.1
    have hc : ContinuousOn c (Icc 0 1) := continuous_fst.comp_continuousOn
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp_continuousOn
        ((hΨ i).continuousOn.comp (by fun_prop) fun s _ => ⟨trivial, ht⟩))
    have e0 : c 0 = (α.endPoint (i, b)).proj.1 := congrArg (·.proj.1) (h0 i _ ht)
    have e1 : c 1 = (β.endPoint (e i, xor (r i) b)).proj.1 := by
      refine congrArg (·.proj.1) ((h1 i _ ht).trans ?_)
      cases r i <;> cases b <;> simp [Tangle.endPoint, endTime]
    have hsub : c '' Icc 0 1 ⊆ (𝓡∂ 2).boundary F :=
      image_subset_iff.2 fun s _ => (hband s).end_boundary i b
    have hedge : SameBoundaryEdge (c 0) (c 1) :=
      (isPreconnected_Icc.image c hc).subset_connectedComponentIn
        (mem_image_of_mem c (left_mem_Icc.2 zero_le_one)) hsub
        (mem_image_of_mem c (right_mem_Icc.2 zero_le_one))
    rw [endRow, endRow, hs i b, ← e1, ← e0, M.constant _ _ hedge]
  have hl : α.numLoops = β.numLoops := Fin.equiv_iff_eq.1 ⟨e'⟩
  rw [edgeValue, edgeValue, hl]
  refine if_congr Iff.rfl ?_ rfl
  refine Fintype.prod_equiv e _ _ fun i => ?_
  have p := hrow i false
  have q := hrow i true
  cases hr : r i <;> simp only [hr, Bool.false_xor, Bool.true_xor, Bool.not_false,
      Bool.not_true] at p q
  · rw [p, q]
  · rw [p, q, rowPairing_comm]

lemma IsIsotopic.edgeValue_eq {M : EdgeMatrix F A} {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.edgeValue M = β.edgeValue M := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel _ _ h => exact h.edgeValue_eq

lemma edgeValue_empty (M : EdgeMatrix F A) : (StatedTangle.empty F).edgeValue M = 1 :=
  (if_pos rfl).trans (Finset.prod_eq_one fun i _ => i.elim0)

lemma edgeValue_stack (M : EdgeMatrix F A) (α β : StatedTangle F) :
    (α.stack β).edgeValue M = α.edgeValue M * β.edgeValue M := by
  simp only [edgeValue, Nat.add_eq_zero_iff]
  by_cases hα : α.numLoops = 0 <;> by_cases hβ : β.numLoops = 0 <;>
    simp [hα, hβ, Fin.prod_univ_add, endRow, Tangle.endPoint, heightMap, Fin.append_left,
      Fin.append_right]

open scoped Classical in
/-- The positions of the ends. -/
def endFinset (α : StatedTangle F) : Finset (F × ℝ) :=
  Finset.univ.image fun p => (α.endPoint p).proj

lemma coe_endFinset (α : StatedTangle F) :
    (α.endFinset : Set (F × ℝ)) = Prod.fst '' α.statedEnds := by
  classical
  simp [endFinset, statedEnds, ← range_comp, comp_def]

open scoped Classical in
/-- The sign of a point: positive on `T`. -/
def plusSign (T : Finset (F × ℝ)) (x : F × ℝ) : ℤˣ := if x ∈ T then 1 else -1

/-- The same tangle, positive exactly at the ends in `T`. -/
def withPlus (α : StatedTangle F) (T : Finset (F × ℝ)) : StatedTangle F :=
  ⟨α.toTangle, fun p => plusSign T (α.endPoint p).proj⟩

open scoped Classical in
/-- The sign at the position of an end. -/
def signAt (α : StatedTangle F) (x : F × ℝ) : ℤˣ := if x ∈ α.plusPoints then 1 else -1

lemma signAt_endPoint (α : StatedTangle F) (p : α.End) :
    α.signAt (α.endPoint p).proj = α.state p := by
  rcases Int.units_eq_one_or (α.state p) with h | h <;>
    simp [signAt, α.endPoint_mem_plusPoints_iff, h]

/-- The coefficient of a choice of positive ends. -/
def edgeCoeff (M : EdgeMatrix F A) (α : StatedTangle F) (T : Finset (F × ℝ)) : A :=
  ∏ x ∈ α.endFinset, M.entry x.1 (α.signAt x) (plusSign T x)

open scoped Classical in
/-- The weight is the sum over all choices of signs of the products of entries times the value of
no loops and opposite signs. -/
theorem edgeValue_eq_sum [Algebra (ZMod 2) A] (M : EdgeMatrix F A) (α : StatedTangle F) :
    α.edgeValue M = ∑ T ∈ α.endFinset.powerset, (α.withPlus T).signValue • α.edgeCoeff M T := by
  simp only [signValue, ite_smul, one_smul, zero_smul]
  set pt : α.End → F × ℝ := fun p => (α.endPoint p).proj with hpt
  have hpti : Injective pt := fun p q h => α.endPoint_proj_inj h
  by_cases hl : α.numLoops = 0
  swap
  · rw [edgeValue, if_neg hl, Finset.sum_eq_zero]
    exact fun T _ => if_neg fun h => hl h.1
  rw [edgeValue, if_pos hl, ← Finset.sum_filter]
  simp only [rowPairing]
  rw [Finset.prod_add]
  let τ : Finset (Fin α.numArcs) → Finset (F × ℝ) := fun t =>
    t.image (fun i => pt (i, false)) ∪ tᶜ.image fun i => pt (i, true)
  have hm0 : ∀ t i, pt (i, false) ∈ τ t ↔ i ∈ t := fun t i => by
    simp [τ, hpti.eq_iff]
  have hm1 : ∀ t i, pt (i, true) ∈ τ t ↔ i ∉ t := fun t i => by
    simp [τ, hpti.eq_iff]
  refine Finset.sum_nbij' τ (fun T => Finset.univ.filter fun i => pt (i, false) ∈ T) ?_ ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.union_subset ?_ ?_), hl, fun i => ?_⟩
    · exact Finset.image_subset_iff.2 fun i _ => Finset.mem_image_of_mem pt (Finset.mem_univ _)
    · exact Finset.image_subset_iff.2 fun i _ => Finset.mem_image_of_mem pt (Finset.mem_univ _)
    · show plusSign (τ t) (pt (i, false)) ≠ plusSign (τ t) (pt (i, true))
      by_cases hi : i ∈ t
      · rw [plusSign, if_pos ((hm0 t i).2 hi), plusSign, if_neg fun h => (hm1 t i).1 h hi]
        decide
      · rw [plusSign, if_neg (mt (hm0 t i).1 hi), plusSign, if_pos ((hm1 t i).2 hi)]
        decide
  · exact fun T _ => Finset.mem_powerset.2 (Finset.subset_univ _)
  · intro t _
    ext i
    simp [hm0]
  · intro T hT
    obtain ⟨hsub, -, hopp⟩ := Finset.mem_filter.1 hT
    have hiff : ∀ i, pt (i, true) ∈ T ↔ pt (i, false) ∉ T := fun i => by
      have h : plusSign T (pt (i, false)) ≠ plusSign T (pt (i, true)) := hopp i
      by_cases h0 : pt (i, false) ∈ T <;> by_cases h1 : pt (i, true) ∈ T <;>
        simp [plusSign, h0, h1] at h ⊢
    ext x
    constructor
    · intro hx
      simp only [τ, Finset.mem_union, Finset.mem_image, Finset.mem_compl, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      exacts [hi, (hiff i).2 hi]
    · intro hx
      obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hsub hx)
      cases b
      · exact (hm0 _ i).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
      · exact (hm1 _ i).2 fun h => (hiff i).1 hx (Finset.mem_filter.1 h).2
  · intro t _
    rw [edgeCoeff, endFinset, Finset.prod_image (hpti.injOn), Fintype.prod_prod_type,
      ← Finset.prod_mul_prod_compl t (fun i => ∏ b, _)]
    simp only [signAt_endPoint, Fintype.prod_bool, pt]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i hi => ?_
      show _ = M.entry _ _ (plusSign (τ t) (pt (i, true))) * M.entry _ _
        (plusSign (τ t) (pt (i, false)))
      simp [plusSign, hm0, hm1, hi, endRow, pt, mul_comm]
    · refine Finset.prod_congr (Finset.compl_eq_univ_sdiff t).symm fun i hi => ?_
      show _ = M.entry _ _ (plusSign (τ t) (pt (i, true))) * M.entry _ _
        (plusSign (τ t) (pt (i, false)))
      simp [plusSign, hm0, hm1, Finset.mem_compl.1 hi, endRow, pt, mul_comm]

end StatedTangle

end Canon.Skein

end
