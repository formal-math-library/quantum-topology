import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Separated

/-!
# Stacks of arcs with value zero in an ideal triangle

A map with the corner values sends a stack of vertical arcs in an ideal triangle to zero when one
of them is a corner arc with signs of value zero or returns to its side with equal signs, as the
stack is a product with this arc as a factor.

## Main results

* `Canon.IdealTriangulation.value_eq_zero_of_zero_arc`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold

namespace Canon

namespace Skein.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) (⊤ : ℕ∞) F]

/-- Arcs that lie below all others make the lower factor of a stack. -/
lemma exists_isIsotopic_stack_compl (α : StatedTangle F) (hα : α.numLoops = 0) {m : ℕ}
    {g : Fin m → Fin α.numArcs} (hg : Injective g)
    (hsep : ∀ j, ∀ i ∉ range g, α.IsBelow (g j) i) :
    ∃ (m' : ℕ) (f : Fin m' → Fin α.numArcs) (hf : Injective f), range f = (range g)ᶜ ∧
      ((α.part f hf).stack (α.part g hg)).IsIsotopic α := by
  classical
  set e := (Fintype.equivFin {i // i ∉ range g}).symm
  have hf : Injective fun j => (e j : Fin α.numArcs) := Subtype.val_injective.comp e.injective
  refine ⟨_, _, hf, Subset.antisymm (range_subset_iff.2 fun j => (e j).2)
    fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩, α.isIsotopic_stack_part hα hf hg ⟨?_, fun i => ?_⟩
      fun i j => hsep j _ (e i).2⟩
  · exact Fin.append_injective_iff.2 ⟨hf, hg, fun a b h => (e a).2 ⟨b, h.symm⟩⟩
  · by_cases hi : i ∈ range g
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨Fin.natAdd _ j, Fin.append_right _ _ j⟩
    · exact ⟨Fin.castAdd _ (e.symm ⟨i, hi⟩), by rw [Fin.append_left]; simp⟩

end Skein.StatedTangle

namespace IdealTriangulation

open Skein BasedQuantumTorus
open Skein.BigonSkeinAlgebra (capValue)

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- A map with the values of a triangle is zero on vertical arcs one above the other if one of
them is a corner arc with signs `(-, +)` or has both ends on one boundary edge and equal signs. -/
theorem value_eq_zero_of_zero_arc (hP : P.IsIdealTriangle) (T : IdealTriangulation P) (ω : Rˣ)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (α : StatedTangle P.punctured) (hloop : α.numLoops = 0)
    (hinj : ∀ i, InjOn (fun t => (α.arc i t).proj.1) (Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (r : Fin α.numArcs → ℝ) (hr : Injective r) (hsep : ∀ i j, r i < r j → α.IsBelow i j)
    {i₀ : Fin α.numArcs}
    (h : (∃ b f n, T.EndOnEdge α.toTangle (i₀, b) (T.side f (n + 1)) ∧
        T.EndOnEdge α.toTangle (i₀, !b) (T.side f n) ∧
        α.state (i₀, b) = -1 ∧ α.state (i₀, !b) = 1) ∨
      (SameBoundaryEdge (α.endPoint (i₀, false)).proj.1 (α.endPoint (i₀, true)).proj.1 ∧
        α.state (i₀, false) = α.state (i₀, true))) :
    unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) = 0 := by
  classical
  -- the arcs up to `i₀`, and `i₀` alone
  set e := (Fintype.equivFin {i // r i ≤ r i₀}).symm
  have hd : Injective fun j => (e j : Fin α.numArcs) := Subtype.val_injective.comp e.injective
  obtain ⟨_, u, hu, -, hstack⟩ := α.exists_isIsotopic_stack_compl hloop hd fun j i hi =>
    hsep _ _ (lt_of_le_of_lt (e j).2 (lt_of_not_ge fun hle => hi ⟨e.symm ⟨i, hle⟩, by simp⟩))
  set D := α.part (fun j => (e j : Fin α.numArcs)) hd
  set j₀ := e.symm ⟨i₀, le_rfl⟩
  have hj₀ : ((e j₀ : {i // r i ≤ r i₀}) : Fin α.numArcs) = i₀ := by simp [j₀]
  set rest := (Fintype.equivFin {j : Fin D.numArcs // j ≠ j₀}).symm
  have hl : Injective fun j => (rest j : Fin D.numArcs) :=
    Subtype.val_injective.comp rest.injective
  obtain ⟨m', top, htop, htop', hstack'⟩ := D.exists_isIsotopic_stack_compl rfl hl fun j i hi => by
    obtain rfl : i = j₀ := not_not.1 fun hne => hi ⟨rest.symm ⟨i, hne⟩, by simp⟩
    have hlt : r (e (rest j : Fin D.numArcs)) < r i₀ :=
      lt_of_le_of_ne (e _).2 fun he => (rest j).2 (e.injective
        (Subtype.ext ((hr he).trans hj₀.symm)))
    exact hsep _ _ (hlt.trans_eq (congrArg r hj₀.symm))
  have hrange : range top = {j₀} := by
    rw [htop']
    ext j
    exact ⟨fun hj => not_not.1 fun hne => hj ⟨rest.symm ⟨j, hne⟩, by simp⟩,
      fun hj ⟨j', e'⟩ => (rest j').2 (e'.trans hj)⟩
  obtain rfl : m' = 1 := by
    have := congrArg Set.ncard hrange
    rwa [ncard_range_of_injective htop, ncard_singleton, Nat.card_fin] at this
  have h0 : top 0 = j₀ := (hrange.subset (mem_range_self 0) :)
  -- the single arc has value zero
  set A := D.part top htop
  have htop0 : ∀ i, ((e (top i) : {i // r i ≤ r i₀}) : Fin α.numArcs) = i₀ := fun i => by
    rw [show i = 0 from Subsingleton.elim i 0, h0, hj₀]
  have hA : A.IsVerticalArc := ⟨rfl, rfl, fun i => ⟨hinj _, hvert _⟩⟩
  have hpt : ∀ b, A.endPoint ((0 : Fin 1), b) = α.endPoint (i₀, b) ∧
      A.state ((0 : Fin 1), b) = α.state (i₀, b) := fun b => by
    constructor
    · show α.endPoint ((e (top 0) : Fin α.numArcs), b) = _
      rw [htop0 0]
    · show α.state ((e (top 0) : Fin α.numArcs), b) = _
      rw [htop0 0]
  have hzero : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ A)) = 0 := by
    rcases h with ⟨b, f, n, h₁, h₂, s₁, s₂⟩ | ⟨hedge, hs⟩
    · refine (hg A ((0 : Fin 1), b) ((0 : Fin 1), !b) hA (by simp) f n ?_ ?_).trans (if_pos ?_)
      · show ((A.endPoint ((0 : Fin 1), b)).proj.1 : P.carrier) ∈ _
        rw [(hpt b).1]; exact h₁
      · show ((A.endPoint ((0 : Fin 1), !b)).proj.1 : P.carrier) ∈ _
        rw [(hpt (!b)).1]; exact h₂
      · rw [(hpt b).2, (hpt (!b)).2]; exact ⟨s₁, s₂⟩
    · obtain ⟨Φ, hΦ⟩ := hP.exists_diffeomorph_model T
      obtain ⟨ψ, hψ, hr'⟩ := DiscTangle.exists_chart_edge_of_triangle hΦ
        (α.isTangleBand.end_boundary i₀ false)
      have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A.arc i t).proj.1 ∈ range ψ := fun i t ht => by
        refine hr' _ ?_
        show (𝓡∂ 2).IsInteriorPoint (α.arc (e (top i)) t).proj.1 ∨
          SameBoundaryEdge _ (α.arc (e (top i)) t).proj.1
        rw [htop0 i]
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
        · exact .inr (mem_connectedComponentIn (α.isTangleBand.end_boundary i₀ false))
        · exact .inr hedge
        · exact .inl (α.isTangleBand.arc_interior i₀ t ht')
      have hne :
          (A.endPoint ((0 : Fin 1), false)).height ≠ (A.endPoint ((0 : Fin 1), true)).height := by
        rw [(hpt false).1, (hpt true).1]
        exact α.isTangleBand.heights_ne (i₀, false) (i₀, true) (by simp) hedge
      obtain ⟨p, q, hpq, hpqs⟩ : ∃ p q : A.End, (A.endPoint q).height < (A.endPoint p).height ∧
          A.state p = A.state q := by
        rcases hne.lt_or_gt with hlt | hlt
        · exact ⟨_, _, hlt, by rw [(hpt _).2, (hpt _).2, hs]⟩
        · exact ⟨_, _, hlt, by rw [(hpt _).2, (hpt _).2, hs]⟩
      obtain ⟨v, hv⟩ := hmem p.1 _ (endTime_mem p.2)
      obtain ⟨w, hw⟩ := hmem q.1 _ (endTime_mem q.2)
      rw [StatedSkeinAlgebra.mk_uprightArc hψ hA.isUprightArc hmem hpq hv hw, hpqs, capValue,
        if_pos rfl]
      simp
  rw [← StatedSkeinAlgebra.mk_congr hstack, ← StatedSkeinAlgebra.mk_mul_mk, map_mul, unop_mul,
      ← StatedSkeinAlgebra.mk_congr hstack',
    ← StatedSkeinAlgebra.mk_mul_mk, map_mul, unop_mul, hzero, mul_zero, zero_mul]

end IdealTriangulation

end Canon
