import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeDegree

/-!
# The trace of a triangle is homogeneous

An algebra map on the stated skein algebra of a triangle with the values on corner arcs respects
the degrees at the edges: when corner arcs generate, it sends every stated tangle to a multiple
of the monomial of the sums of its signs over the edges.

## Main results

* `Canon.IdealTriangulation.exists_value_eq_smul_monomial_signSum`
-/

noncomputable section

open scoped Manifold

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- An algebra map with the values of a triangle sends every stated tangle to a multiple of the
monomial of the sums of its signs over the edges, if the vertical arcs at corners generate. -/
theorem exists_value_eq_smul_monomial_signSum (T : IdealTriangulation P) (ω : Rˣ)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (hgen : Algebra.adjoin R (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ''
      {α : StatedTangle P.punctured | α.IsVerticalArc ∧ ∃ p q t n, p ≠ q ∧
        T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) ∧
        T.EndOnEdge α.toTangle q (T.gluing.side t n)}) = ⊤)
    (α : StatedTangle P.punctured) (onEdge : α.End → Fin T.numEdges)
    (hedge : ∀ p, T.EndOnEdge α.toTangle p (onEdge p)) :
    ∃ c : R, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) =
      c • monomial ω T.gluing.skewAdjacency (signSum onEdge α.state) := by
  classical
  -- the weight of a point is the indicator of its edge
  let w : P.punctured → Fin T.numEdges → ℤ := fun x i =>
    if (x : P.carrier) ∈ (T.edge i).inner then 1 else 0
  have hw : ∀ x y, SameBoundaryEdge x y → w x = w y := fun x y h => funext fun i => by
    refine if_congr ⟨fun hx => T.mem_edge_of_sameBoundaryEdge h hx, fun hy => ?_⟩ rfl rfl
    exact T.mem_edge_of_sameBoundaryEdge (x := y) (show x ∈ _ from connectedComponentIn_eq h ▸
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)) hy
  have hwp : ∀ (β : StatedTangle P.punctured) (p : β.End) (i : Fin T.numEdges),
      T.EndOnEdge β.toTangle p i → w (β.endPoint p).proj.1 = Pi.single i 1 := by
    intro β p i hi
    funext j
    rcases eq_or_ne j i with rfl | hne
    · rw [Pi.single_eq_same]
      exact if_pos hi
    · rw [Pi.single_eq_of_ne hne]
      exact if_neg fun hj => Set.disjoint_left.1 (T.edge_disjoint hne) hj hi
  have hdeg : ∀ (β : StatedTangle P.punctured) (e : β.End → Fin T.numEdges),
      (∀ p, T.EndOnEdge β.toTangle p (e p)) → β.edgeDegree w = signSum e β.state := by
    intro β e he
    funext i
    simp only [StatedTangle.edgeDegree, signSum, Finset.sum_apply, Finset.sum_filter,
      hwp β _ _ (he _), Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      eq_comm (a := i)]
  obtain ⟨h, hh⟩ := StatedSkeinAlgebra.exists_algHom_edgeDegree (w := w) hw g
  let v : (Fin T.numEdges → ℤ) →
      AddMonoidAlgebra (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ (Fin T.numEdges → ℤ) := fun d =>
    AddMonoidAlgebra.single d (op (monomial ω T.gluing.skewAdjacency d))
  let N := Submodule.span R (Set.range v)
  have hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N := fun x hx y hy => by
    refine (Submodule.span_mul_span R (Set.range v) (Set.range v)).le.trans ?_
      (Submodule.mul_mem_mul hx hy)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨d', rfl⟩, rfl⟩
    simp only [v, AddMonoidAlgebra.single_mul_single, ← op_mul, monomial_mul_monomial, op_smul,
      add_comm d']
    rw [← AddMonoidAlgebra.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d + d', rfl⟩)
  have hone : (1 : AddMonoidAlgebra (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ
      (Fin T.numEdges → ℤ)) ∈ N :=
    Submodule.subset_span ⟨0, by simp [v, monomial_zero, AddMonoidAlgebra.one_def]⟩
  have hN : Algebra.adjoin R (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ''
      {α : StatedTangle P.punctured | α.IsVerticalArc ∧ ∃ p q t n, p ≠ q ∧
        T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) ∧
        T.EndOnEdge α.toTangle q (T.gluing.side t n)}) ≤
      (N.toSubalgebra hone fun x y hx hy => hmul x hx y hy).comap h := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨β, ⟨hβ, p, q, t, n, hpq, hp, hq⟩, rfl⟩
    show h _ ∈ N
    rw [hh β]
    have hv := hg β p q hβ hpq t n hp hq
    by_cases hs : β.state p = -1 ∧ β.state q = 1
    · rw [if_pos hs] at hv
      rw [unop_injective (hv.trans unop_zero.symm), AddMonoidAlgebra.single_zero]
      exact zero_mem _
    · rw [if_neg hs] at hv
      refine Submodule.subset_span ⟨β.edgeDegree w, ?_⟩
      have huniv : (Finset.univ : Finset β.End) = {p, q} := by
        refine (Finset.eq_univ_of_card _ ?_).symm
        rw [Finset.card_pair hpq, Fintype.card_prod, Fintype.card_fin, hβ.2.1]
        rfl
      have hd : β.edgeDegree w = Pi.single (T.gluing.side t (n + 1)) (β.state p : ℤ) +
          Pi.single (T.gluing.side t n) (β.state q : ℤ) := by
        rw [StatedTangle.edgeDegree, huniv, Finset.sum_pair hpq, hwp β p _ hp, hwp β q _ hq]
        simp [← Pi.single_smul]
      show AddMonoidAlgebra.single _ _ = _
      rw [hd, ← hv]
      rfl
  have hα : h (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α) ∈ N :=
    (hgen.ge.trans hN) (Algebra.mem_top (R := R))
  rw [hh, hdeg α onEdge hedge] at hα
  have key : ∀ y ∈ N, ∀ d, ∃ c : R, y.coeff d = c • op (monomial ω T.gluing.skewAdjacency d) := by
    intro y hy d
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨d', rfl⟩ := hy
      rcases eq_or_ne d' d with rfl | hne
      · exact ⟨1, by simp [v]⟩
      · exact ⟨0, by simp [v, hne]⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      exact ⟨c + c', by simp [hc, hc', add_smul]⟩
    | smul r a _ ha =>
      obtain ⟨c, hc⟩ := ha
      exact ⟨r * c, by simp [hc, mul_smul]⟩
  obtain ⟨c, hc⟩ := key _ hα (signSum onEdge α.state)
  refine ⟨c, ?_⟩
  simpa using congrArg unop hc

end Canon.IdealTriangulation
