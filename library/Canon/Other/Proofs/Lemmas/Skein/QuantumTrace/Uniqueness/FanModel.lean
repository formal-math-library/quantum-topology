import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.FanValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.SquareEnds
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Levels

/-!
# Triangular values of a fan

Isotopic tangles have corresponding ends on the same boundary edges. So a tangle isotopic to a fan
of straight upright strands has its ends in pairs of one bottom and one top end, and the values
of a corner assignment on its image in an ideal triangle are triangular in the signs of the pairs.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace Skein.Tangle

open scoped ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Isotopic tangles have corresponding ends, on the same boundary edges, so that states that
correspond give isotopic stated tangles. -/
theorem IsIsotopic.exists_endEquiv_sameBoundaryEdge {T T' : Tangle F} (h : T.IsIsotopic T') :
    ∃ f : T.End ≃ T'.End,
      (∀ p, SameBoundaryEdge (T.endPoint p).proj.1 (T'.endPoint (f p)).proj.1) ∧
      ∀ s : T'.End → ℤˣ, StatedTangle.IsIsotopic
        (⟨T, fun p => s (f p)⟩ : StatedTangle F) ⟨T', s⟩ := by
  induction h with
  | refl T =>
    exact ⟨Equiv.refl _, fun p => mem_connectedComponentIn (T.isTangleBand.end_boundary p.1 p.2),
      fun s => .refl _⟩
  | symm T T' _ ih =>
    obtain ⟨f, hf, hs⟩ := ih
    refine ⟨f.symm, fun q => ?_, fun s => ?_⟩
    · have e := hf (f.symm q)
      rw [f.apply_symm_apply] at e
      unfold SameBoundaryEdge at e ⊢
      rw [← connectedComponentIn_eq e]
      exact mem_connectedComponentIn (T.isTangleBand.end_boundary (f.symm q).1 (f.symm q).2)
    · have e := hs fun q => s (f.symm q)
      simp only [Equiv.symm_apply_apply] at e
      exact e.symm _ _
  | trans T T' T'' _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, hs⟩ := ih₁
    obtain ⟨g, hg, ht⟩ := ih₂
    exact ⟨f.trans g, fun p => by
        unfold SameBoundaryEdge at hf hg ⊢
        rw [connectedComponentIn_eq (hf p)]
        exact hg (f p),
      fun s => (hs fun q => s (g q)).trans _ _ _ (ht s)⟩
  | rel T T' h =>
    obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hB, h0, h0', h1, h1'⟩ := h
    let f : T.End ≃ T'.End :=
      { toFun := fun p => (e p.1, xor (r p.1) p.2)
        invFun := fun q => (e.symm q.1, xor (r (e.symm q.1)) q.2)
        left_inv := fun p => by simp
        right_inv := fun q => by simp }
    refine ⟨f, fun p => ?_, fun s => .rel _ _
      ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hB, h0, h0', h1, h1'⟩, fun _ _ => rfl⟩⟩
    let g : ℝ → F := fun σ => (Ψ p.1 (σ, endTime p.2)).proj.1
    have hg : Continuous g := continuous_fst.comp
      ((FiberBundle.continuous_proj (F := EuclideanSpace ℝ (Fin 2) × ℝ)
        (E := (TangentSpace thickeningModel : F × ℝ → Type _))).comp
          ((hΨ p.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
            fun σ => ⟨mem_univ σ, endTime_mem p.2⟩))
    have hsub : range g ⊆ (𝓡∂ 2).boundary F :=
      range_subset_iff.2 fun σ => (hB σ).end_boundary p.1 p.2
    have e₀ : g 0 = (T.endPoint p).proj.1 :=
      congrArg (fun x => x.proj.1) (h0' p.1 _ (endTime_mem p.2))
    have e₁ : g 1 = (T'.endPoint (f p)).proj.1 := by
      refine (congrArg (fun x => x.proj.1) (h1' p.1 _ (endTime_mem p.2))).trans ?_
      show _ = (T'.arc (e p.1) (endTime (xor (r p.1) p.2))).proj.1
      cases r p.1 <;> cases p.2 <;> simp [endTime]
    exact (isPreconnected_range hg).subset_connectedComponentIn ⟨0, e₀⟩ hsub ⟨1, e₁⟩

end Skein.Tangle

namespace IdealTriangulation.IsCornerAssignment

open Skein StripModel SmoothDisc

variable {K : Type*} [Field K] {ω : Kˣ} {P : MarkedSurface} {T' : IdealTriangulation P}
  {v v' : StatedTangle P.punctured → T'.gluing.ChekhovFockAlgebra ω}

/-- Corner assignments agree on the image of a vertical arc between different sides. -/
theorem eq_of_isVerticalArc (hv : T'.IsCornerAssignment ω v) (hv' : T'.IsCornerAssignment ω v')
    (hP : P.IsIdealTriangle)
    (φ : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (surface false).punctured P.punctured (⊤ : ℕ∞))
    {β : Tangle (surface false).punctured} (hβ : β.IsVerticalArc)
    (hne : ∀ p q : β.End, p ≠ q → ¬SameBoundaryEdge (β.endPoint p).proj.1 (β.endPoint q).proj.1)
    (s : β.End → ℤˣ) : v ⟨β.map φ, s⟩ = v' ⟨β.map φ, s⟩ := by
  obtain ⟨hloop, harc, hup⟩ := hβ
  have hne' : ∀ i, ¬SameBoundaryEdge ((β.map φ).endPoint (i, false)).proj.1
      ((β.map φ).endPoint (i, true)).proj.1 := fun i e => by
    have e' := e.map φ.symm
    refine hne (i, false) (i, true) (fun h => Bool.false_ne_true (congrArg Prod.snd h)) ?_
    rw [show ((β.map φ).endPoint (i, false)).proj.1 = φ (β.endPoint (i, false)).proj.1
        from rfl, show ((β.map φ).endPoint (i, true)).proj.1 =
        φ (β.endPoint (i, true)).proj.1 from rfl, φ.symm_apply_apply, φ.symm_apply_apply] at e'
    exact e'
  choose lead hlead using fun i => T'.exists_lead_of_not_sameBoundaryEdge hP i (hne' i)
  exact ((hv.exists_value_eq_of_separated ⟨β.map φ, s⟩ hloop
    (fun i t ht t' ht' e => (hup i).1 ht ht' (φ.injective e))
    (fun i t ht => by
      obtain ⟨c, hc, e⟩ := (hup i).2 t ht
      refine ⟨c, hc, (vector_framedMap φ (β.arc i t)).trans ?_⟩
      rw [e]
      exact Prod.ext (map_zero _) rfl)
    lead hlead (fun i => (i.val : ℝ)) (fun i j e => Fin.ext (Nat.cast_injective e))
    fun i j hij => absurd hij (by
      have hi : i.val < β.numArcs := i.isLt
      have hj : j.val < β.numArcs := j.isLt
      rw [show i = j from Fin.ext (by omega)]
      exact lt_irrefl _)).2.2 v' hv').symm

/-- On the image of a tangle of the model triangle isotopic to a fan, corner assignments agree,
and the values are triangular in the signs of the pairs of ends, with non-zero diagonal. -/
theorem exists_triangular_of_isFan (hv : T'.IsCornerAssignment ω v)
    (hv' : T'.IsCornerAssignment ω v') (hP : P.IsIdealTriangle)
    (φ : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (surface false).punctured P.punctured (⊤ : ℕ∞))
    {T : Tangle (surface false).punctured} (hT : IsFan T) :
    (∀ s, v ⟨T.map φ, s⟩ = v' ⟨T.map φ, s⟩) ∧
    ∃ (ι : T.End → T.End) (big : T.End → ℤˣ), (∀ p, ι (ι p) = p) ∧
      (∀ p, (coordAt false (T.endPoint (ι p)).proj).1 = 0 ↔
        (coordAt false (T.endPoint p).proj).1 = 1) ∧
      (∀ s : T.End → ℤˣ, (∀ p, s (ι p) = s p) → v ⟨T.map φ, s⟩ ≠ 0) ∧
      ∀ (s : T.End → ℤˣ) (p : T.End), (coordAt false (T.endPoint p).proj).1 = 0 → s p = big p →
        s (ι p) ≠ big p → v ⟨T.map φ, s⟩ = 0 := by
  obtain ⟨N, y, z, hB, hz, hiso⟩ := hT
  obtain ⟨f, hf, hstate⟩ := hiso.exists_endEquiv_sameBoundaryEdge
  let c : Fin N → ℝ → Bigon.Spot := fun i t => (t, y i, z i)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ stripSet false := fun i t ht =>
    hB.mem (.inr i) t ht
  have hcoord : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, coordAt false (hB.tangle.arc i t).proj = c i t :=
    fun i t ht => coordAt_pointAt (hmem i t ht)
  have hend : ∀ q : hB.tangle.End, (coordAt false (hB.tangle.endPoint q).proj).1 = endTime q.2 :=
    fun q => congrArg Prod.fst (hcoord q.1 _ (endTime_mem q.2))
  have hlevel : ∀ p, (coordAt false (T.endPoint p).proj).1 = endTime (f p).2 := fun p =>
    (sameEdge_of_sameBoundaryEdge (hf p)).1.trans (hend (f p))
  have hne : ∀ i : Fin hB.tangle.numArcs,
      ¬SameBoundaryEdge (hB.tangle.endPoint (i, false)).proj.1
        (hB.tangle.endPoint (i, true)).proj.1 :=
    fun i h => by
      have e := (sameEdge_of_sameBoundaryEdge h).1
      rw [hend, hend] at e
      simp [endTime] at e
  choose lead hlead using fun i => T'.exists_lead_of_not_sameBoundaryEdge (α := hB.tangle.map φ)
    hP i fun e => hne i (by
      have e' := e.map φ.symm
      rw [show ((hB.tangle.map φ).endPoint (i, false)).proj.1 =
          φ (hB.tangle.endPoint (i, false)).proj.1 from rfl,
        show ((hB.tangle.map φ).endPoint (i, true)).proj.1 =
          φ (hB.tangle.endPoint (i, true)).proj.1 from rfl,
        φ.symm_apply_apply, φ.symm_apply_apply] at e'
      exact e')
  have hU : ∀ S : hB.tangle.End → ℤˣ, _ := fun S =>
    hv.exists_value_eq_of_separated ⟨hB.tangle.map φ, S⟩ rfl
      (fun i t ht t' ht' e => by
        have e' : (hB.tangle.arc i t).proj = (hB.tangle.arc i t').proj :=
          Prod.ext (φ.injective e) rfl
        exact congrArg Prod.fst ((hcoord i t ht).symm.trans
          ((congrArg (coordAt false) e').trans (hcoord i t' ht'))))
      (fun i t ht => ⟨1, one_pos, (vector_framedMap φ (hB.tangle.arc i t)).trans (by
        rw [show (hB.tangle.arc i t).vector = (0, 1) from pointDeriv_vertical (hmem i t ht) 1]
        exact Prod.ext (map_zero _) rfl)⟩)
      lead hlead z hz
      (fun i j hij => ⟨fun _ _ _ _ _ => hij, fun _ _ _ => hij⟩)
  have hval : ∀ w, T'.IsCornerAssignment ω w → ∀ s : T.End → ℤˣ,
      w ⟨T.map φ, s⟩ = w ⟨hB.tangle.map φ, fun q => s (f.symm q)⟩ := fun w hw s => by
    have e := (hstate fun q => s (f.symm q)).map φ
    simp only [Equiv.symm_apply_apply] at e
    exact hw.eq_of_isIsotopic e
  refine ⟨fun s => ?_, fun p => f.symm ((f p).1, !(f p).2),
    fun p => if lead (f p).1 then 1 else -1, fun p => by simp, fun p => ?_, fun s hs => ?_,
    fun s p h0 hp hι => ?_⟩
  · exact (hval v hv s).trans (((hU _).2.2 v' hv').symm.trans (hval v' hv' s).symm)
  · rw [hlevel, hlevel, Equiv.apply_symm_apply]
    cases (f p).2 <;> simp [endTime]
  · rw [hval v hv]
    have hpair : ∀ (i : Fin hB.tangle.numArcs) (b : Bool),
        s (f.symm (i, !b)) = s (f.symm (i, b)) :=
      fun i b => by simpa using hs (f.symm (i, b))
    obtain ⟨a, ha, m, hm⟩ := (hU fun q => s (f.symm q)).2.1 fun ⟨i, h₁, h₂⟩ => by
      have h₃ : s (f.symm (i, lead i)) = 1 := (hpair i (lead i)).symm.trans h₂
      exact absurd (h₃.symm.trans h₁) (by decide)
    exact hm ▸ unit_smul_monomial_ne_zero ha m
  · rw [hval v hv]
    refine (hU _).1 ⟨(f p).1, ?_⟩
    have hfalse : (f p).2 = false := by
      have e := (hlevel p).symm.trans h0
      cases hb : (f p).2
      · rfl
      · simp [hb, endTime] at e
    have hp' : f.symm ((f p).1, false) = p := f.symm_apply_eq.2 (Prod.ext rfl hfalse.symm)
    have hι' : s (f.symm ((f p).1, true)) ≠ (if lead (f p).1 then 1 else -1) := by
      simpa [hfalse] using hι
    have hp₀ : s (f.symm ((f p).1, false)) = if lead (f p).1 then 1 else -1 := by
      rw [hp']
      exact hp
    change s (f.symm ((f p).1, lead (f p).1)) = -1 ∧ s (f.symm ((f p).1, !lead (f p).1)) = 1
    cases hb : lead (f p).1
    · rw [hb] at hp₀ hι'
      exact ⟨hp₀, (Int.units_eq_one_or _).resolve_right hι'⟩
    · rw [hb] at hp₀ hι'
      exact ⟨(Int.units_eq_one_or _).resolve_left hι', hp₀⟩

end IdealTriangulation.IsCornerAssignment

end Canon
