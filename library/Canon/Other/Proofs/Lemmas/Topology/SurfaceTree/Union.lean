import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Collared sets with disjoint middles

The collar of a collared set can be squeezed into any neighbourhood of the set, and two collared
sets that do not meet form one.

## Main definitions

* `Canon.Piece.ofSubset`: the pieces over a set as pieces over a larger one.

## Main results

* `Canon.Piece.ofSubset_injective`
* `Canon.TwoSidedCut.exists_range_collar_subset`
* `Canon.TwoSidedCut.exists_union`
-/

noncomputable section

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

namespace Piece

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {A B U : Set M}

/-- The piece over a larger set of a piece over a smaller one. -/
def ofSubset (h : A ⊆ B) : Piece x₀ A → Piece x₀ B :=
  Piece.lift
    { toFun := fun _ hx p => Piece.of (h hx) p
      map_loop := fun x hx g p => by
        show _ = g⁻¹ • Piece.of _ _
        rw [smul_of, inv_inv]
      map_path := fun x y hx hy p η hη => of_trans _ _ p η fun t => h (hη t) }

theorem ofSubset_smul (h : A ⊆ B) (g : FundamentalGroup M x₀) (v : Piece x₀ A) :
    ofSubset h (g • v) = g • ofSubset h v :=
  lift_smul _ g v

/-- A path in two closed sets that do not meet stays in the one where it starts. -/
theorem forall_mem_left {x y : M} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (η : Path x y) (hη : ∀ t, η t ∈ A ∪ B) (hx : x ∈ A) (t : unitInterval) : η t ∈ A := by
  have hc := isPreconnected_range η.continuous
  by_contra ht
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hc A B hA hB
    (range_subset_iff.2 hη) ⟨x, ⟨0, η.source⟩, hx⟩
    ⟨η t, mem_range_self t, (hη t).resolve_left ht⟩
  exact hAB.ne_of_mem hzA hzB rfl

/-- Pieces over one of two closed sets that do not meet stay apart over both. -/
theorem ofSubset_injective (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAU : A ⊆ U) (hU : U ⊆ A ∪ B) :
    Function.Injective (ofSubset (x₀ := x₀) hAU) := fun v w h => by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨y, hy, q, rfl⟩ := w.exists_of
  obtain ⟨η, hη, hq⟩ := of_eq_of_iff.1 h
  exact of_eq_of_iff.2 ⟨η, forall_mem_left hA hB hAB η (fun t => hU (hη t)) hx, hq⟩

/-- A piece over one of two closed sets that do not meet is none over the other. -/
theorem ofSubset_left_ne_right (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hU : U ⊆ A ∪ B) (v : Piece x₀ A) (w : Piece x₀ B) :
    ofSubset hAU v ≠ ofSubset hBU w := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨y, hy, q, rfl⟩ := w.exists_of
  intro h
  obtain ⟨η, hη, -⟩ := of_eq_of_iff.1 h
  have h1 := forall_mem_left hA hB hAB η (fun t => hU (hη t)) hx 1
  rw [η.target] at h1
  exact hAB.ne_of_mem h1 hy rfl

end Piece

namespace TwoSidedCut

variable {M : Type*} [TopologicalSpace M]

/-- A collar can be squeezed into any open set that holds the set. -/
theorem exists_range_collar_subset (C : TwoSidedCut M) {O : Set M} (hO : IsOpen O)
    (h : C.surface ⊆ O) :
    ∃ C' : TwoSidedCut M, C'.surface = C.surface ∧ range C'.collar ⊆ O := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := C.surface))
    (isCompact_singleton (x := (0 : ℝ))) (hO.preimage C.isOpenEmbedding.continuous) (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
      exact h ((C.collar_zero s).symm ▸ s.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  let φ := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  have hφs : φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hφ : IsOpenEmbedding φ := φ.isOpenEmbedding hφs
  have hball' : ∀ t, φ t ∈ V := fun t => hball <| by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
    exact φ.map_source (hφs ▸ mem_univ t)
  refine ⟨{ surface := C.surface
            collar := fun z => C.collar (z.1, φ z.2)
            isCompact := C.isCompact
            isOpenEmbedding := C.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hφ)
            collar_zero := fun s => by
              rw [OpenPartialHomeomorph.univBall_apply_zero]
              exact C.collar_zero s }, rfl, ?_⟩
  rintro _ ⟨⟨s, t⟩, rfl⟩
  exact hUV (mk_mem_prod (hU (mem_univ s)) (hball' t))

/-- Two collared sets that do not meet form one. -/
theorem exists_union [T2Space M] (C D : TwoSidedCut M) (h : Disjoint C.surface D.surface) :
    ∃ E : TwoSidedCut M, E.surface = C.surface ∪ D.surface := by
  classical
  obtain ⟨U, V, hU, hV, hCU, hDV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact C.isCompact
    D.isCompact h
  obtain ⟨C₁, hC₁, hC₁U⟩ := C.exists_range_collar_subset hU hCU
  obtain ⟨D₁, hD₁, hD₁V⟩ := D.exists_range_collar_subset hV hDV
  rw [← hC₁, ← hD₁] at h ⊢
  have : CompactSpace C₁.surface := isCompact_iff_compactSpace.1 C₁.isCompact
  have : CompactSpace D₁.surface := isCompact_iff_compactSpace.1 D₁.isCompact
  let j : C₁.surface ⊕ D₁.surface → ↥(C₁.surface ∪ D₁.surface) :=
    Sum.elim (inclusion subset_union_left) (inclusion subset_union_right)
  have hj : Continuous j :=
    (continuous_inclusion subset_union_left).sumElim (continuous_inclusion subset_union_right)
  have hjb : Function.Bijective j := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) hab <;> have h' := congrArg Subtype.val hab
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact (h.ne_of_mem a.2 b.2 h').elim
      · exact (h.ne_of_mem b.2 a.2 h'.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h')
    · rintro ⟨x, hx | hx⟩
      exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr ⟨x, hx⟩, rfl⟩]
  let e := hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  let g : (C₁.surface × ℝ) ⊕ (D₁.surface × ℝ) → M := Sum.elim C₁.collar D₁.collar
  have hg : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap
      (C₁.isOpenEmbedding.continuous.sumElim D₁.isOpenEmbedding.continuous) (by
        rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (C₁.isOpenEmbedding.injective hab)
        · exact (hUV.ne_of_mem (hC₁U ⟨a, rfl⟩) (hD₁V ⟨b, rfl⟩) hab).elim
        · exact (hUV.ne_of_mem (hC₁U ⟨b, rfl⟩) (hD₁V ⟨a, rfl⟩) hab.symm).elim
        · exact congrArg Sum.inr (D₁.isOpenEmbedding.injective hab))
      (C₁.isOpenEmbedding.isOpenMap.sumElim D₁.isOpenEmbedding.isOpenMap)
  refine ⟨{ surface := C₁.surface ∪ D₁.surface
            collar := fun z => g (Homeomorph.sumProdDistrib (e.symm z.1, z.2))
            isCompact := C₁.isCompact.union D₁.isCompact
            isOpenEmbedding := hg.comp
              ((e.symm.prodCongr (Homeomorph.refl ℝ)).trans
                Homeomorph.sumProdDistrib).isOpenEmbedding
            collar_zero := fun s => ?_ }, rfl⟩
  obtain ⟨a, rfl⟩ := e.surjective s
  rw [e.symm_apply_apply]
  rcases a with a | a
  exacts [C₁.collar_zero a, D₁.collar_zero a]

end TwoSidedCut

end Canon

end
