import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeRelations
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The degree of a stated tangle at the boundary edges

Weigh the boundary edges by elements of an abelian group. The degree of a stated tangle, the sum
of the weights of its ends with their signs, is an isotopy invariant, adds up under stacking and
is the same for all terms of a relation. So the stated skein algebra is graded by it.

## Main results

* `Canon.Skein.StatedTangle.edgeDegree`: the degree.
* `Canon.Skein.StatedSkeinAlgebra.exists_algHom_edgeDegree`: the grading, after any algebra map.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {A : Type*} [AddCommGroup A]

namespace StatedTangle

/-- The sum of the weights of the edges at the ends, with the signs there. -/
def edgeDegree (w : F → A) (α : StatedTangle F) : A :=
  ∑ p : α.End, (α.state p : ℤ) • w (α.endPoint p).proj.1

lemma edgeDegree_empty (w : F → A) : (StatedTangle.empty F).edgeDegree w = 0 :=
  Finset.sum_eq_zero fun p _ => p.1.elim0

lemma edgeDegree_stack (w : F → A) (α β : StatedTangle F) :
    (α.stack β).edgeDegree w = α.edgeDegree w + β.edgeDegree w := by
  simp only [edgeDegree, Fintype.sum_prod_type]
  simp [Fin.sum_univ_add, Tangle.endPoint, heightMap, Fin.append_left, Fin.append_right]

/-- The degree is a sum over the positions of the ends. -/
lemma edgeDegree_eq_sum (w : F → A) (α : StatedTangle F) :
    α.edgeDegree w = ∑ x ∈ α.endFinset, (α.signAt x : ℤ) • w x.1 := by
  classical
  rw [endFinset, Finset.sum_image fun p _ q _ h => α.endPoint_proj_inj h]
  exact Finset.sum_congr rfl fun p _ => by rw [signAt_endPoint]

lemma edgeDegree_congr (w : F → A) {α β : StatedTangle F} (h : α.statedEnds = β.statedEnds) :
    α.edgeDegree w = β.edgeDegree w := by
  classical
  rw [edgeDegree_eq_sum, edgeDegree_eq_sum]
  refine Finset.sum_congr (endFinset_congr h) fun x _ => ?_
  rw [show α.signAt x = β.signAt x from if_congr (by rw [plusPoints, plusPoints, h]) rfl rfl]

/-- Two further ends add their weights with their signs. -/
lemma edgeDegree_pair (w : F → A) {α β : StatedTangle F} {H L : F × ℝ} {ε ε' : ℤˣ} (hne : H ≠ L)
    (hH : H ∉ β.endFinset) (hL : L ∉ β.endFinset)
    (hE : α.statedEnds = β.statedEnds ∪ {(H, ε), (L, ε')}) :
    α.edgeDegree w = (ε : ℤ) • w H.1 + (ε' : ℤ) • w L.1 + β.edgeDegree w := by
  classical
  have hs : ∀ (γ : StatedTangle F) {x : F × ℝ} {δ : ℤˣ}, (x, δ) ∈ γ.statedEnds →
      γ.signAt x = δ := fun γ x δ ⟨p, e⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
    exact γ.signAt_endPoint p
  have hf : α.endFinset = insert H (insert L β.endFinset) := Finset.coe_injective (by
    rw [coe_endFinset, hE, image_union, Finset.coe_insert, Finset.coe_insert, coe_endFinset,
      image_pair]
    simp only [union_insert, union_singleton])
  rw [edgeDegree_eq_sum, edgeDegree_eq_sum, hf, Finset.sum_insert (by simp [hne, hH]),
    Finset.sum_insert hL, hs α (δ := ε) (hE ▸ .inr (.inl rfl)),
    hs α (δ := ε') (hE ▸ .inr (.inr rfl)), add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun x hx => ?_))
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
  have hq : ((β.endPoint q).proj, β.state q) ∈ α.statedEnds := hE ▸ .inl ⟨q, rfl⟩
  rw [hs α hq, signAt_endPoint]

variable {w : F → A} (hw : ∀ x y, SameBoundaryEdge x y → w x = w y)
include hw

lemma IsotopyStep.edgeDegree_eq {α β : StatedTangle F} (h : α.IsotopyStep β) :
    α.edgeDegree w = β.edgeDegree w := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, -, hΨ, hband, -, h0, -, h1⟩, hs⟩ := h
  let σ : α.End ≃ β.End := (Equiv.prodShear e fun i =>
    ⟨fun b => xor (r i) b, fun b => xor (r i) b, fun b => by cases r i <;> simp,
      fun b => by cases r i <;> simp⟩)
  refine Fintype.sum_equiv σ _ _ fun ⟨i, b⟩ => ?_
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
  show (α.state (i, b) : ℤ) • _ = (β.state (e i, xor (r i) b) : ℤ) • _
  rw [hs i b, ← e0, hw _ _ hedge, e1]
  rfl

variable {o : ManifoldOrientation (𝓡∂ 2) F} {α α' αA αB β : StatedTangle F}

omit hw in
open StatedCharacter in
lemma edgeDegree_kauffman (h : IsStatedKauffmanTriple o α αA αB) :
    α.edgeDegree w = αA.edgeDegree w ∧ α.edgeDegree w = αB.edgeDegree w := by
  obtain ⟨ψ, c, r, K, E, -, -, hX, hA, hB⟩ := h
  exact ⟨edgeDegree_congr w ((statedEnds_eq_of_agrees hX).trans (statedEnds_eq_of_agrees hA).symm),
    edgeDegree_congr w ((statedEnds_eq_of_agrees hX).trans (statedEnds_eq_of_agrees hB).symm)⟩

omit hw in
open StatedCharacter in
lemma edgeDegree_trivialLoop (h : IsStatedTrivialLoop o β α) :
    α.edgeDegree w = β.edgeDegree w := by
  obtain ⟨ψ, c, r, -, -, hα⟩ := h
  exact edgeDegree_congr w (statedEnds_eq_of_agrees hα)

open StatedCharacter in
lemma edgeDegree_capExtension (h : IsCapExtension o 1 (-1) β α) :
    α.edgeDegree w = β.edgeDegree w := by
  obtain ⟨ψ, c, r, hψ, hk, -, hα⟩ := h
  obtain ⟨hne, hH, hL, hE⟩ := ends_capExtension hψ hk hα
  have hedge := hw _ _ (hψ.sameBoundaryEdge
    (p := halfPlanePoint capHighEnd) (q := halfPlanePoint capLowEnd)
    (by simp [halfPlanePoint, capHighEnd]) (by simp [halfPlanePoint, capLowEnd]))
  rw [edgeDegree_pair w hne hH hL hE]
  simp [column, hedge]

open StatedCharacter in
lemma edgeDegree_boundaryTriple (h : IsBoundaryTriple o α α' β) :
    α.edgeDegree w = β.edgeDegree w ∧ α'.edgeDegree w = β.edgeDegree w := by
  obtain ⟨ψ, c, r, K, E, hψ, hk, -, hA, hA', hβ⟩ := h
  obtain ⟨hne, hH, hL⟩ := ends_boundaryTriple hψ hk hβ
  have hedge := hw _ _ (hψ.sameBoundaryEdge
    (p := halfPlanePoint strandHighEnd) (q := halfPlanePoint strandLowEnd)
    (by simp [halfPlanePoint, strandHighEnd]) (by simp [halfPlanePoint, strandLowEnd]))
  have hEβ := statedEnds_eq_of_agrees hβ
  constructor
  · rw [edgeDegree_pair w hne hH hL (ε := -1) (ε' := 1)
      (by rw [hA.2, columnEnds, image_pair, hEβ])]
    simp [column, hedge]
  · rw [edgeDegree_pair w hne hH hL (ε := 1) (ε' := -1)
      (by rw [hA'.2, columnEnds, image_pair, hEβ])]
    simp [column, hedge]

end StatedTangle

namespace StatedSkeinAlgebra

variable {o : ManifoldOrientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {u : Rˣ} {B : Type*} [Ring B]
  [Algebra R B] {w : F → A}

/-- After any algebra map, the degree gives an algebra map into the monoid algebra of the
degrees. -/
theorem exists_algHom_edgeDegree (hw : ∀ x y, SameBoundaryEdge x y → w x = w y)
    (g : StatedSkeinAlgebra o u →ₐ[R] B) :
    ∃ h : StatedSkeinAlgebra o u →ₐ[R] AddMonoidAlgebra B A,
      ∀ α, h (mk o u α) = AddMonoidAlgebra.single (α.edgeDegree w) (g (mk o u α)) := by
  refine (existsUnique_algHom
    (fun α => AddMonoidAlgebra.single (α.edgeDegree w) (g (mk o u α))) (fun α β h => ?_) ?_
    (fun α β => ?_) (fun α αA αB h => ?_) (fun β α h => ?_) (fun β α h => ?_)
    (fun ε β α h => ?_) fun α α' β h => ?_).exists
  · have e : TangleClass.mk α = TangleClass.mk β := Quotient.sound (.rel _ _ h)
    simp only [h.edgeDegree_eq hw, mk, freeClass, e]
  · rw [StatedTangle.edgeDegree_empty, show mk o u (StatedTangle.empty F) = 1 from rfl, map_one]
    rfl
  · rw [AddMonoidAlgebra.single_mul_single, StatedTangle.edgeDegree_stack, ← map_mul, mk_mul_mk]
  · obtain ⟨hA, hB⟩ := StatedTangle.edgeDegree_kauffman (w := w) h
    rw [mk_kauffman h, ← hA, ← hB, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
      ← AddMonoidAlgebra.single_add, map_add, map_smul, map_smul]
  · rw [mk_trivialLoop h, StatedTangle.edgeDegree_trivialLoop h, AddMonoidAlgebra.smul_single,
      map_smul]
  · rw [mk_capExtension h, StatedTangle.edgeDegree_capExtension hw h, AddMonoidAlgebra.smul_single,
      map_smul]
  · rw [mk_capExtension_self h, map_zero, AddMonoidAlgebra.single_zero]
  · obtain ⟨hα, hα'⟩ := StatedTangle.edgeDegree_boundaryTriple hw h
    rw [mk_boundaryTriple h, hα, hα', AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
      ← AddMonoidAlgebra.single_add, map_add, map_smul, map_smul]

end StatedSkeinAlgebra

end Canon.Skein
