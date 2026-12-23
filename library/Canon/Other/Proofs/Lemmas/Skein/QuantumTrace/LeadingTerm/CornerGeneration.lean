import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.Homogeneous
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Decomposition.StatesModulo
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.PieceBasis
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.StackedEndHeights
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge

/-!
# Corner arcs generate the stated skein algebra of an ideal triangle

Over any commutative ring the vertical arcs between two different sides of an ideal triangle
generate its stated skein algebra. A stated tangle is a combination of simple diagrams with no
more ends on any side. In such a diagram every arc joins two different sides, and modulo tangles
with fewer ends it is a unit times the same diagram with its arcs stacked one above the next,
which is a product of single arcs. So a map with the corner values of an ideal triangle is
homogeneous for the degrees at the sides.

## Main results

* `Canon.IdealTriangulation.adjoin_verticalCornerArcs_eq_top`
* `Canon.IdealTriangulation.exists_value_eq_smul_monomial_endEdge`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus

variable {P : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- Stacked vertical arcs, each between two different sides of an ideal triangle, give a product
of single such arcs. -/
private theorem mk_mem_adjoin_of_stacked (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (α : StatedTangle P.punctured) (hloop : α.numLoops = 0)
    (hinj : ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (hne : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1)
    (hsep : ∀ i j, i < j → α.IsBelow i j) :
    StatedSkeinAlgebra.mk P.puncturedOrientation u α ∈
      Algebra.adjoin R (StatedSkeinAlgebra.mk P.puncturedOrientation u ''
        {α : StatedTangle P.punctured | α.IsVerticalArc ∧ ∃ p q t n, p ≠ q ∧
          T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) ∧
          T.EndOnEdge α.toTangle q (T.gluing.side t n)}) := by
  obtain ⟨k, hn⟩ : ∃ k, α.numArcs = k := ⟨_, rfl⟩
  induction k generalizing α with
  | zero =>
    have he : α.IsIsotopic (StatedTangle.empty P.punctured) := by
      refine StatedTangle.isIsotopic_of_support_eq ?_ fun p => (Fin.cast hn p.1).elim0
      ext x
      simp only [Tangle.support, Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h => h.elim (fun ⟨i, _⟩ => (Fin.cast hloop i).elim0)
          fun ⟨i, _⟩ => (Fin.cast hn i).elim0,
        fun h => h.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨i, _⟩ => i.elim0⟩
    rw [StatedSkeinAlgebra.mk_congr he]
    exact one_mem _
  | succ k ih =>
    let f : Fin 1 → Fin α.numArcs := fun _ => Fin.cast hn.symm (Fin.last k)
    let φ : Fin k → Fin α.numArcs := fun j => Fin.cast hn.symm j.castSucc
    have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
    have hφ : Function.Injective φ := (Fin.cast_injective _).comp (Fin.castSucc_injective _)
    have hbij : Function.Bijective (Fin.append f φ) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hn, add_comm]⟩
      exact Fin.append_injective_iff.2 ⟨hf, hφ, fun a b h =>
        (Fin.castSucc_lt_last b).ne' (Fin.cast_injective _ h)⟩
    rw [← StatedSkeinAlgebra.mk_congr (α.isIsotopic_stack_part hloop hf hφ hbij
      fun i j => hsep _ _ (Fin.castSucc_lt_last j)), ← StatedSkeinAlgebra.mk_mul_mk]
    refine mul_mem (Algebra.subset_adjoin ⟨α.part f hf, ⟨⟨rfl, rfl, fun i =>
        ⟨hinj _, hvert _⟩⟩, ?_⟩, rfl⟩)
      (ih (α.part φ hφ) rfl (fun i => hinj _) (fun i => hvert _) (fun i => hne _)
        (fun i j h => hsep _ _ h) rfl)
    obtain ⟨b, t, n, h, h'⟩ := exists_side_succ_of_ne hP T
      (fun p : (Fin 1) × Bool => T.endEdge (α.part f hf).toTangle p) (i := 0) fun h => hne (f 0)
        (sameBoundaryEdge_of_mem_edge T ((α.part f hf).isTangleBand.end_boundary 0 false)
          (T.endOnEdge_endEdge (α.part f hf).toTangle (0, false))
          (h ▸ T.endOnEdge_endEdge (α.part f hf).toTangle (0, true)))
    exact ⟨(0, b), (0, !b), t, n, by simp, (T.endEdge_eq_iff.1 h.symm :),
      (T.endEdge_eq_iff.1 h'.symm :)⟩

/-- The vertical arcs between two different sides generate the stated skein algebra of an ideal
triangle. -/
theorem adjoin_verticalCornerArcs_eq_top (hP : P.IsIdealTriangle) (T : IdealTriangulation P) :
    Algebra.adjoin R (StatedSkeinAlgebra.mk P.puncturedOrientation u ''
      {α : StatedTangle P.punctured | α.IsVerticalArc ∧ ∃ p q t n, p ≠ q ∧
        T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) ∧
        T.EndOnEdge α.toTangle q (T.gluing.side t n)}) = ⊤ := by
  set A := Algebra.adjoin R (StatedSkeinAlgebra.mk P.puncturedOrientation u ''
      {α : StatedTangle P.punctured | α.IsVerticalArc ∧ ∃ p q t n, p ≠ q ∧
        T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) ∧
        T.EndOnEdge α.toTangle q (T.gluing.side t n)})
  have hb := (hP.isPuncturedBordered T).2
  obtain ⟨(d : (StripModel.surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ P.punctured), -⟩ :=
    hP.exists_diffeomorph_model T
  have hy := StripModel.isEdgeSystem_sidePoint.map d
  set y : Fin 3 → P.punctured := d ∘ StripModel.sidePoint
  suffices hall : ∀ γ : StatedTangle P.punctured,
      StatedSkeinAlgebra.mk P.puncturedOrientation u γ ∈ A by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ (⊤ : Submodule R (StatedSkeinAlgebra P.puncturedOrientation u)) := trivial
    rw [← StatedSkeinAlgebra.span_simple_eq_top u hb] at hx
    refine (Submodule.span_le (p := Subalgebra.toSubmodule A)).2 ?_ hx
    rintro _ ⟨β, -, -, rfl⟩
    exact hall β
  intro γ
  induction hN : ∑ j, γ.endsOn (y j) using Nat.strong_induction_on generalizing γ with
  | _ N ih =>
  refine (Submodule.span_le (p := Subalgebra.toSubmodule A)).2 ?_
    (StatedSkeinAlgebra.mk_mem_span_simple u hb γ)
  rintro _ ⟨β, ⟨hs, -⟩, hle, -, rfl⟩
  have hβN : ∑ j, β.endsOn (y j) ≤ N := hN ▸ Finset.sum_le_sum fun j _ => hle _
  have hne := hs.not_sameBoundaryEdge hP T
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : SecondCountableTopology P.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) P.carrier
  have : SecondCountableTopology P.punctured :=
    (Topology.IsInducing.subtypeVal).secondCountableTopology
  have : LocallyCompactSpace P.punctured :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) _
  obtain ⟨v, hv, hbelow⟩ := hs.1.exists_stacked_endHeights fun i h =>
    hne i ((Tangle.sameBoundaryEdge_iff_endComponent_eq _ _).2 h)
  obtain ⟨s, -, -, c, hc⟩ := StatedTangle.exists_increasing_withEndHeights_modulo
    (o := P.puncturedOrientation) (u := u) β hs.1 hv
  have hfewer : fewerEnds P.puncturedOrientation u β.endsOn ≤ Subalgebra.toSubmodule A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨δ, hδ, rfl⟩
    refine ih _ (lt_of_lt_of_le ?_ hβN) δ rfl
    obtain ⟨j, hj⟩ : ∃ j, δ.endsOn (y j) < β.endsOn (y j) := by
      by_contra! h
      exact hδ.not_ge (hy.endsOn_le_iff.2 h)
    exact Finset.sum_lt_sum (fun j _ => hδ.le _) ⟨j, Finset.mem_univ j, hj⟩
  have hend : ∀ p, ((hs.1.withEndHeights v hv).endPoint p).proj.1 = (β.endPoint p).proj.1 :=
    fun p => (congrArg Prod.fst (hs.1.proj_endPoint_withEndHeights hv p) :)
  have hstack : StatedSkeinAlgebra.mk P.puncturedOrientation u
      ⟨hs.1.withEndHeights v hv, s⟩ ∈ A := by
    refine mk_mem_adjoin_of_stacked hP T _ (hs.numLoops_eq_zero hP T) (fun i => ?_)
      (fun i => (hs.1.isEmbeddedDiagram_withEndHeights hv).2.1 i)
      (fun i => by rw [hend, hend]; exact hne i) hbelow
    exact fun a ha b hb' e => (hs.1.2.2.2.2 i i a ha b hb' e).2
  have h := add_mem (hfewer hc)
    ((Subalgebra.toSubmodule A).smul_mem (c : R) hstack)
  rwa [sub_add_cancel] at h

/-- An algebra map on the stated skein algebra of an ideal triangle with the corner values is
homogeneous: it sends every stated tangle to a multiple of the monomial of the sums of its signs
over the sides. -/
theorem exists_value_eq_smul_monomial_endEdge (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P)
    (g : StatedSkeinAlgebra P.puncturedOrientation u⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra u)ᵐᵒᵖ)
    (hg : T.HasCornerValues u fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation u⁻¹ α)))
    (γ : StatedTangle P.punctured) :
    ∃ c : R, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation u⁻¹ γ)) =
      c • monomial u T.gluing.skewAdjacency (signSum (T.endEdge γ.toTangle) γ.state) :=
  T.exists_value_eq_smul_monomial_signSum u g hg (adjoin_verticalCornerArcs_eq_top hP T) γ
    (T.endEdge γ.toTangle) (T.endOnEdge_endEdge γ.toTangle)

end Canon.IdealTriangulation
