/-
Manifolds cut along tori into finitely many pieces of rate zero.
-/
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Cut
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Clopen
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Small

/-!
# Pieces of rate zero

A manifold made of finitely many open and closed parts of rate at most zero has rate at most
zero. Hence a manifold cut along finitely many disjoint tori into finitely many parts of rate at
most zero has rate at most zero, if cutting along one torus keeps a bound.

## Main results

* `TuraevViro.upperGrowthRate_le_zero_of_parts`
* `TuraevViro.upperGrowthRate_le_zero_of_cutTori`
-/

noncomputable section

open Set Topology TopologicalSpace

namespace TuraevViro

/-- A set inside another, as a subspace of it. -/
def homeomorphPreimageVal {X : Type*} [TopologicalSpace X] {A V : Set X} (h : A ⊆ V) :
    ↥A ≃ₜ ↥(Subtype.val ⁻¹' A : Set ↥V) where
  toFun x := ⟨⟨x, h x.2⟩, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A manifold made of finitely many open and closed parts, each of rate at most zero, has rate at
most zero. -/
theorem upperGrowthRate_le_zero_of_parts {N : Type} [TopologicalSpace N] [CompactSpace N]
    (hN : TopManifold.IsTopologicalManifold 3 N) {n : ℕ} (P : Fin n → Set N)
    (hP : ∀ i, IsClopen (P i)) (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hu : ⋃ i, P i = univ) (h : ∀ i (T : GluedTetrahedra ↥(P i)), T.upperGrowthRate ≤ 0)
    (T : GluedTetrahedra N) : T.upperGrowthRate ≤ 0 := by
  induction n generalizing N with
  | zero =>
    have : IsEmpty N := ⟨fun x => by simpa [← hu] using mem_univ x⟩
    exact T.upperGrowthRate_le_zero_of_isEmpty
  | succ n ih =>
    let U : Opens N := ⟨P 0, (hP 0).isOpen⟩
    let V : Opens N := ⟨(P 0)ᶜ, (hP 0).compl.isOpen⟩
    have hV : IsOpenEmbedding (Subtype.val : V → N) := V.isOpen.isOpenEmbedding_subtypeVal
    have : CompactSpace V := isCompact_iff_compactSpace.1 (hP 0).compl.isClosed.isCompact
    have hsub : ∀ i : Fin n, P i.succ ⊆ (P 0)ᶜ := fun i =>
      (hd (Fin.succ_ne_zero i)).subset_compl_right
    have := T.upperGrowthRate_le_of_clopen hN (U := U) (V := V) isCompl_compl
      (A := 0) (B := 0) (fun TU => (h 0 TU).trans_eq EReal.coe_zero.symm)
      fun TV => (ih (hN.of_isOpenEmbedding hV) (fun i => Subtype.val ⁻¹' P i.succ)
        (fun i => (hP _).preimage continuous_subtype_val)
        (fun i j hij => (hd fun h => hij (Fin.succ_injective _ h)).preimage _)
        (eq_univ_of_forall fun x => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hu.ge (mem_univ (x : N)))
          obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ j
          · exact absurd hj x.2
          · exact mem_iUnion.2 ⟨i, hj⟩)
        (fun i => Assembly.upperGrowthRate_le_of_homeomorph (homeomorphPreimageVal (hsub i))
          (h i.succ))
        TV).trans_eq EReal.coe_zero.symm
    simpa using this

/-- Cutting along finitely many disjoint tori into parts of rate at most zero. -/
theorem upperGrowthRate_le_zero_of_cutTori (hcut : Assembly.CutTorusBound) {n : ℕ} {M : Type}
    [TopologicalSpace M] (hM : Assembly.IsToralManifold M)
    (c : (Fin n × (Circle × Circle)) × ℝ → M) (hc : IsOpenEmbedding c)
    {m : ℕ} (P : Fin m → Set M) (hPc : ∀ i, IsClosed (P i))
    (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hu : ⋃ i, P i = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (h : ∀ i (T : GluedTetrahedra ↥(P i)), T.upperGrowthRate ≤ 0)
    (T : GluedTetrahedra M) : T.upperGrowthRate ≤ 0 := by
  have hN := hM.compl_band (Homeomorph.refl _) hc
  have := hN.compactSpace
  refine (Assembly.upperGrowthRate_le_of_bands hcut n M hM c hc (A := 0) (fun T' => ?_) T).trans_eq
    EReal.coe_zero
  refine (upperGrowthRate_le_zero_of_parts hN.manifold (fun i => Subtype.val ⁻¹' P i)
    (fun i => ⟨(hPc i).preimage continuous_subtype_val, ?_⟩) (fun i j hij => (hP hij).preimage _)
    (by rw [← preimage_iUnion, hu]; exact Subtype.coe_preimage_self _)
    (fun i => Assembly.upperGrowthRate_le_of_homeomorph
      (homeomorphPreimageVal ((subset_iUnion P i).trans hu.le)) (h i)) T').trans_eq
    EReal.coe_zero.symm
  have : Subtype.val ⁻¹' P i =
      ((⋃ j ∈ {j | j ≠ i}, Subtype.val ⁻¹' P j) : Set ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)ᶜ := by
    ext x
    refine ⟨fun hx hx' => ?_, fun hx => ?_⟩
    · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (hP hj) hjx hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hu.ge x.2)
      by_contra hxi
      exact hx (mem_iUnion₂.2 ⟨j, fun h => hxi (h ▸ hj), hj⟩)
  rw [this]
  exact (((toFinite _).isClosed_biUnion fun j _ =>
    (hPc j).preimage continuous_subtype_val)).isOpen_compl

end TuraevViro

end
