/-
The models of index 3 + √5 with an intermediate factor and without known graphs.
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.IntermediateDual
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FlipQuotientSeparation
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FlipQuotientVsFree
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Rank
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionDepth
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ModelClasses
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.ModelFamily
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.OrthogonalProjection
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.TensorSeparation

/-!
# The composite models

The free composition `A₃ * A₄`, the tensor product and the second quotient have five standard
invariants with their duals. The free composition has `A 0 2` of dimension at most three and
infinite depth; the tensor product has four there and a projection of the weight of a Jones
projection on both sides; the second quotient has one on one side only and `A 0 4` of dimension at
least `45`. An intermediate factor of index `2` at the bottom gives one of index `2` at the top of
the dual, which no free composition with that order of the indices has.

## Main definitions

* `FarTopology.Subfactor.HasFreeInvariant`, `HasTensorBoxes`, `HasFlipBoxes`

## Main results

* `FarTopology.Subfactor.not_haveDual_of_intermediate`
* `FarTopology.Subfactor.exists_composite_models`
-/

open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors
open Module
open scoped goldenRatio

namespace FarTopology.Subfactor

open _root_.Subfactor
open FreeComposition (IsFreeComposition)

universe u v

/-- The standard invariant of `A₃ * A₄` or its dual. -/
def HasFreeInvariant {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (P Q : VonNeumannAlgebra K), IsFreeComposition φ √2 P Q ∧ IsModel P Q ∧
      (HaveIsomorphicStandardInvariants P Q N M ∨ HaveDualStandardInvariants P Q N M)

/-- At least four dimensions at depth two and a projection of the weight of a Jones projection on
both sides. -/
def HasTensorBoxes {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) : Prop :=
  ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G →
      4 ≤ finrank ℂ (G.alg 0 2) ∧ ∀ i, HasUnitProjection G i

/-- At least `45` dimensions in `A 0 4`, the projection missing on one side, and neither the
standard invariant of `A₃ * A₄` nor its dual. -/
def HasFlipBoxes {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) : Prop :=
  (∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G →
      45 ≤ finrank ℂ (G.alg 0 4) ∧ (¬ HasUnitProjection G 0 ∨ ¬ HasUnitProjection G 1)) ∧
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P Q : VonNeumannAlgebra K), IsFreeComposition φ √2 P Q → IsModel P Q →
      ¬ HaveIsomorphicStandardInvariants P Q N M ∧ ¬ HaveDualStandardInvariants P Q N M

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- The loop values `φ`, `√2` are different and above one. -/
theorem one_lt_sqrt_two_and_ne : 1 < √2 ∧ φ ≠ √2 := by
  refine ⟨by rw [Real.lt_sqrt zero_le_one]; norm_num, fun h => ?_⟩
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← h, Real.goldenRatio_sq] at h2
  linarith [Real.one_lt_goldenRatio, show (φ : ℝ) = 1 by linarith]

/-- **The order of the indices is exchanged by duality.** The dual of a model with an intermediate
factor of index `2` at the bottom has not the standard invariant of `A₃ * A₄`. -/
theorem not_haveDual_of_intermediate {R S T : VonNeumannAlgebra H} (hR : R.IsIIOneFactor)
    (hS : S.IsIIOneFactor) (hm : IsModel R T) (hRS : R ≤ S) (hST : S ≤ T)
    (h2 : jonesIndex R S = ENNReal.ofReal (√2 ^ 2))
    (hφ : jonesIndex S T = ENNReal.ofReal (φ ^ 2)) (hfree : IsFreeComposition φ √2 P Q) :
    ¬ HaveDualStandardInvariants R T P Q := fun hd => by
  obtain ⟨M₁, S', hM₁, hS', hTS', hS'M₁, hd', hiφ, hi2⟩ := exists_intermediate_dual hR hS hm.2.1
    hRS hST hm.2.2.1 (pow_pos (Real.sqrt_pos.2 two_pos) 2) (pow_pos Real.goldenRatio_pos 2) h2 hφ
  exact one_lt_sqrt_two_and_ne.2 (hfree.eq_of_intermediate Real.one_lt_goldenRatio
    one_lt_sqrt_two_and_ne.1 hm.2.1 hS' hM₁ hTS' hS'M₁ hiφ hi2 (haveDual_unique hd hd'))

/-- A free composition with loop values `φ`, `√2` has an intermediate factor of index `2` at the
bottom. -/
theorem exists_intermediate_of_isFreeComposition (hfree : IsFreeComposition φ √2 N M)
    (hm : IsModel N M) :
    ∃ S : VonNeumannAlgebra H, S.IsIIOneFactor ∧ N ≤ S ∧ S ≤ M ∧
      jonesIndex N S = ENNReal.ofReal (√2 ^ 2) ∧ jonesIndex S M = ENNReal.ofReal (φ ^ 2) := by
  obtain ⟨B, _, _, _, _, T, e, tr, g, hJ, hg, hgp, heg, hte, htg, hdim⟩ :=
    hfree.exists_orthogonal_projection Real.goldenRatio_pos (Real.sqrt_pos.2 two_pos)
  obtain ⟨S, hS, hNS, hSM, h2, hr⟩ := exists_intermediate_of_orthogonal hJ hm.2.2.1 hg hgp heg
    (by
      rw [htg, hte, mul_pow, Real.sq_sqrt two_pos.le, mul_inv, Complex.ofReal_inj]
      ring) hdim (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]) hm.2.2.2.1
  refine ⟨S, hS, hNS, hSM, by rw [h2, Real.sq_sqrt two_pos.le], hr.trans ?_⟩
  rw [Real.goldenRatio_sq, Real.goldenRatio]
  ring_nf

/-- The box `A 0 2` of an inclusion with the invariant of a free composition, or its dual, has
dimension at most three. -/
theorem HasFreeInvariant.finrank_le (h : HasFreeInvariant N M) {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄}
    (hG : IsStandardInvariant N M G) : finrank ℂ (G.alg 0 2) ≤ 3 := by
  obtain ⟨K, _, _, _, P, Q, hfree, hm, h⟩ := h
  obtain ⟨B, _, _, _, _, T, e, tr, g, hJ, -, -, -, -, -, hdim⟩ :=
    hfree.exists_orthogonal_projection Real.goldenRatio_pos (Real.sqrt_pos.2 two_pos)
  obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := hm.exists_standardInvariant
  rw [FreeComposition.finrank_relativeCommutant_eq hJ hG' 0 2] at hdim
  rcases h with hiso | hd
  · exact ((finrank_box_congr hiso hG' hG 0 2).1).symm.trans_le hdim
  · exact (finrank_box_of_haveDual hd hG' hG 2).trans_le hdim

/-- **A free composition is not the tensor product.** -/
theorem HasFreeInvariant.not_haveIsomorphic_tensor (h : HasFreeInvariant N M) (hm : IsModel N M)
    (ht : HasTensorBoxes P Q) : ¬ HaveIsomorphicStandardInvariants N M P Q := fun e => by
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := hm.exists_standardInvariant
  obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := SmallIndexSubfactors.exists_standardInvariant
    ((isExtremal_congr e).1 hm.isExtremal).1 ((isExtremal_congr e).1 hm.isExtremal).2.1
    ((isExtremal_congr e).1 hm.isExtremal).2.2.1 ((isExtremal_congr e).1 hm.isExtremal).2.2.2.1
  have h1 := h.finrank_le hG
  rw [(finrank_box_congr e hG hG' 0 2).1] at h1
  exact absurd ((ht 𝔅 G' hG').1.trans h1) (by norm_num)

/-- **A free composition is not the second quotient.** -/
theorem HasFreeInvariant.not_haveIsomorphic_flip (h : HasFreeInvariant N M)
    (hf : HasFlipBoxes P Q) : ¬ HaveIsomorphicStandardInvariants N M P Q := fun e => by
  obtain ⟨K, _, _, _, R, S, hfree, hm, h⟩ := h
  rcases h with hiso | hd
  · exact (hf.2 _ R S hfree hm).1 (haveIsomorphic_trans hiso e)
  · exact (hf.2 _ R S hfree hm).2 (haveDual_congr hd
      (haveIsomorphic_refl hm.1 hm.2.1 hm.2.2.1.1 hm.index_ne_top) e)

/-- **The tensor product is not the second quotient.** -/
theorem HasTensorBoxes.not_haveIsomorphic_flip (ht : HasTensorBoxes N M) (hf : HasFlipBoxes P Q)
    (hP : IsModel P Q) (hm : IsModel N M) : ¬ HaveIsomorphicStandardInvariants N M P Q :=
  fun e => by
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := hm.exists_standardInvariant
  obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := hP.exists_standardInvariant
  rcases (hf.1 𝔅 G' hG').2 with h | h
  · exact h ((hasUnitProjection_congr e hG hG' 0).1 ((ht 𝔄 G hG).2 0))
  · exact h ((hasUnitProjection_congr e hG hG' 1).1 ((ht 𝔄 G hG).2 1))

/-- The free composition and its dual. -/
theorem exists_free_models :
    ∃ (H : Fin 2 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsModel (N k) (M k) ∧ HasFreeInvariant (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨K, _, _, _, N, M, hfree, hN, hM, hirr, hidx, -, -, hT⟩ :=
    FreeComposition.exists_models_three_add_sqrt_five.{u} (Or.inr ⟨rfl, rfl⟩)
  have hm : IsModel N M := ⟨hN, hM, hirr, hidx, hT⟩
  obtain ⟨P, Q, hPQ, hd, -⟩ := hm.exists_dual
  obtain ⟨S, hS, hNS, hSM, h2, hφ⟩ := exists_intermediate_of_isFreeComposition hfree hm
  have hrefl := haveIsomorphic_refl hN hM hirr.1 hm.index_ne_top
  have hne : ¬ HaveIsomorphicStandardInvariants N M P Q := fun e =>
    not_haveDual_of_intermediate hN hS hm hNS hSM h2 hφ hfree
      (haveDual_congr hd hrefl (haveIsomorphic_symm e))
  exact exists_family_pair (P := fun _ _ _ _ R T => IsModel R T ∧ HasFreeInvariant R T)
    ⟨hm, K, inferInstance, inferInstance, inferInstance, N, M, hfree, hm, Or.inl hrefl⟩
    ⟨hPQ, K, inferInstance, inferInstance, inferInstance, N, M, hfree, hm, Or.inr hd⟩ hne

/-- The second quotient and its dual. -/
theorem exists_flip_models :
    ∃ (H : Fin 2 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsModel (N k) (M k) ∧ HasFlipBoxes (N k) (M k)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hirr, hidx, -, -, hT, hbox, S, hS, hNS, hSM, h2, hr, hword⟩ :=
    exists_flipQuotient_unitProjection.{u, 0}
  have hm : IsModel N M := ⟨hN, hM, hirr, hidx, hT⟩
  obtain ⟨P, Q, hPQ, hd, hd'⟩ := hm.exists_dual
  have h2' : jonesIndex N S = ENNReal.ofReal (√2 ^ 2) := by
    rw [h2, Real.sq_sqrt two_pos.le]; norm_num
  have hφ : jonesIndex S M = ENNReal.ofReal (φ ^ 2) := by
    rw [hr, Real.goldenRatio_sq, Real.goldenRatio]; ring_nf
  have hrefl := haveIsomorphic_refl hN hM hirr.1 hm.index_ne_top
  have hrefl' := haveIsomorphic_refl hPQ.1 hPQ.2.1 hPQ.2.2.1.1 hPQ.index_ne_top
  obtain ⟨𝔄, _, _, _, _, G, hG⟩ := hm.exists_standardInvariant
  have hne : ¬ HaveIsomorphicStandardInvariants N M P Q :=
    not_haveIsomorphicStandardInvariants_dual hG (hbox 𝔄 G hG).1 (hbox 𝔄 G hG).2.1 hd
  have hboxN : HasFlipBoxes N M := by
    refine ⟨fun 𝔅 _ _ _ _ G' hG' => ⟨(hbox 𝔅 G' hG').2.2, Or.inr (hbox 𝔅 G' hG').2.1⟩,
      fun L _ _ _ R T hfree hRT => ⟨hfree.false_of_not_word Real.goldenRatio_pos
        (Real.sqrt_pos.2 two_pos) hN hS hM hNS hSM h2' hφ hword, fun h => ?_⟩⟩
    exact not_haveDual_of_intermediate hN hS hm hNS hSM h2' hφ hfree
      (haveDual_symm h hRT.isExtremal)
  have hboxP : HasFlipBoxes P Q := by
    refine ⟨fun 𝔅 _ _ _ _ G' hG' => ⟨?_, Or.inl fun h => ?_⟩,
      fun L _ _ _ R T hfree hRT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [finrank_box_of_haveDual hd hG hG' 4]
      exact (hbox 𝔄 G hG).2.2
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, d⟩ := hd
      exact (hbox 𝔄 G hG).2.1 ((hasUnitProjection_iff_of_isDual (d.congr
        (standardInvariant_isomorphic h₁ hG) (standardInvariant_isomorphic h₂ hG'))).1 h)
    · exact not_haveDual_of_intermediate hN hS hm hNS hSM h2' hφ hfree
        (haveDual_congr hd hrefl (haveIsomorphic_symm h))
    · exact hfree.false_of_not_word Real.goldenRatio_pos (Real.sqrt_pos.2 two_pos) hN hS hM hNS hSM
        h2' hφ hword (haveDual_unique (haveDual_symm h hRT.isExtremal) hd')
  exact exists_family_pair (P := fun _ _ _ _ R T => IsModel R T ∧ HasFlipBoxes R T)
    ⟨hm, hboxN⟩ ⟨hPQ, hboxP⟩ hne

/-- **Five composite models.** The free composition and its dual, the tensor product, the second
quotient and its dual have different standard invariants. -/
theorem exists_composite_models :
    ∃ (H : Fin 5 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsModel (N k) (M k) ∧ (HasFreeInvariant (N k) (M k) ∨ HasTensorBoxes (N k) (M k) ∨
        HasFlipBoxes (N k) (M k))) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hirr, hidx, -, -, hT, -, hbox⟩ :=
    exists_tensorModel_three_add_sqrt_five.{u, 0, 0}
  refine exists_family_append (m := 2) (n := 3)
    (P := fun _ _ _ _ R T => IsModel R T ∧ HasFreeInvariant R T)
    (Q := fun _ _ _ _ R T => IsModel R T ∧ (HasTensorBoxes R T ∨ HasFlipBoxes R T))
    (R := fun _ _ _ _ R T => IsModel R T ∧
      (HasFreeInvariant R T ∨ HasTensorBoxes R T ∨ HasFlipBoxes R T))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => h'.2.elim (h.2.not_haveIsomorphic_tensor h.1)
      fun hf => h.2.not_haveIsomorphic_flip hf)
    (fun _ _ _ _ _ _ h => ⟨h.1, Or.inl h.2⟩) (fun _ _ _ _ _ _ h => ⟨h.1, Or.inr h.2⟩)
    exists_free_models ?_
  exact exists_family_append (m := 1) (n := 2)
    (P := fun _ _ _ _ R T => IsModel R T ∧ HasTensorBoxes R T)
    (Q := fun _ _ _ _ R T => IsModel R T ∧ HasFlipBoxes R T)
    (R := fun _ _ _ _ R T => IsModel R T ∧ (HasTensorBoxes R T ∨ HasFlipBoxes R T))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h h' => h.2.not_haveIsomorphic_flip h'.2 h'.1 h.1)
    (fun _ _ _ _ _ _ h => ⟨h.1, Or.inl h.2⟩) (fun _ _ _ _ _ _ h => ⟨h.1, Or.inr h.2⟩)
    (exists_family_single (N := N) (M := M)
      (P := fun _ _ _ _ R T => IsModel R T ∧ HasTensorBoxes R T)
      ⟨⟨hN, hM, hirr, hidx, hT⟩, hbox⟩) exists_flip_models

end FarTopology.Subfactor
