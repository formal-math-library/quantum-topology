import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Loop monomials span the skein module of the handlebody

Products of traces of increasing products of generators span a character ring, so at `A = -1` the
loop monomials span the skein module of the open standard handlebody. Over the Laurent
polynomials they then span it up to every power of `T + 1`.

## Main results

* `Canon.LoopOperator.span_mk_loopLink`: the span at `A = -1`;
* `Canon.LoopOperator.top_le_span_mk_loopLink_sup`: the span up to a power of `T + 1`.
-/

noncomputable section

open Submodule
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.LoopOperator

open CharacterVariety

/-- An element and its inverse have the same trace element. -/
lemma traceElement_inv {G : Type*} [Group G] (x : G) :
    traceElement G x⁻¹ = traceElement G x := by
  apply Subtype.ext
  show (universalRepresentation G x⁻¹ : Matrix (Fin 2) (Fin 2) (representationRing G)).trace =
    (universalRepresentation G x : Matrix (Fin 2) (Fin 2) (representationRing G)).trace
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

/-- Products of traces of increasing products of generators span the character ring. -/
theorem span_prod_traceElement {G : Type*} [Group G] {g : ℕ} {a : Fin g → G}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    span ℂ (Set.range fun x : Σ k, Fin k → Finset (Fin g) =>
      ∏ i, traceElement G (((x.2 i).sort (· ≤ ·)).map a).prod) = ⊤ := by
  set X := Set.range fun s : Finset (Fin g) => traceElement G ((s.sort (· ≤ ·)).map a).prod
  have hP : (Submonoid.closure X : Set (characterRing G)) ⊆
      Set.range fun x : Σ k, Fin k → Finset (Fin g) =>
        ∏ i, traceElement G (((x.2 i).sort (· ≤ ·)).map a).prod := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      exact ⟨⟨1, fun _ => s⟩, Fin.prod_univ_one _⟩
    | one => exact ⟨⟨0, fun i => i.elim0⟩, Fin.prod_univ_zero _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨⟨k, S⟩, rfl⟩ := hy
      obtain ⟨⟨l, S'⟩, rfl⟩ := hz
      refine ⟨⟨k + l, Fin.append S S'⟩, ?_⟩
      simp [Fin.prod_univ_add]
  have hX : Algebra.adjoin ℂ X = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_traceElement, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have h := trace_mem_of_sortedProd ha (universalRepresentation G)
      (T := ((Algebra.adjoin ℂ X).map (characterRing G).val).toSubring)
      (fun s _ => ⟨traceElement G ((s.sort (· ≤ ·)).map a).prod,
        Algebra.subset_adjoin ⟨s, rfl⟩, rfl⟩) x
    obtain ⟨y, hy, hxy⟩ := h
    rwa [show traceElement G x = y from Subtype.ext hxy.symm]
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← hX, Algebra.adjoin_eq_span]
  exact span_mono hP

variable {g : ℕ}

/-- At `A = -1` the loop monomials span the skein module of the open standard handlebody. -/
theorem span_mk_loopLink :
    span ℂ (Set.range fun x : Σ k, Fin k → Finset (Fin g) =>
      SkeinModule.mk (standardHandlebodyOrientation [g]) ℂ (-1) (loopLink x.2)) = ⊤ := by
  have := locallyPathConnectedSpace_of_modelWithCorners (N := standardHandlebodyUnion [g]) (𝓡 3)
  obtain ⟨-, -, -, -, -, ψ, -, -, hψ⟩ := Skein.exists_characterRingEquiv
    finrank_euclideanSpace_fin (standardHandlebodyOrientation [g]) (HandlebodyGates.mark g 0)
    (Skein.mk_eq_of_loopRepresents_of_free
      (Skein.mk_eq_of_curve_eq _ ℂ finrank_euclideanSpace_fin) (by simp)
      finrank_euclideanSpace_fin)
    (Skein.exists_crossing_relation finrank_euclideanSpace_fin _ ℂ)
  set f := ψ.symm
  rw [eq_top_iff, ← LinearEquiv.range f, ← Submodule.map_top,
    ← span_prod_traceElement (closure_range_generator (g := g)), Submodule.map_span, span_le]
  rintro _ ⟨_, ⟨⟨k, S⟩, rfl⟩, rfl⟩
  obtain ⟨h, hS⟩ := loopRepresents_loopLink S
  have hψS := hψ (loopLink S) _ hS
  simp only [traceElement_inv] at hψS
  have hprod : ∏ i, traceElement (FundamentalGroup (standardHandlebodyUnion [g])
      (HandlebodyGates.mark g 0))
      (((S (Fin.cast h i)).sort (· ≤ ·)).map generator).prod =
      ∏ a, traceElement _ (((S a).sort (· ≤ ·)).map generator).prod :=
    Fintype.prod_equiv (finCongr h) _ _ fun i => rfl
  rw [hprod, h] at hψS
  have e' : ψ ((-1 : ℂ) ^ k •
      SkeinModule.mk (standardHandlebodyOrientation [g]) ℂ (-1) (loopLink S)) =
      ∏ a, traceElement _ (((S a).sort (· ≤ ·)).map generator).prod := by
    rw [map_smul, hψS, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨Finsupp.single ⟨k, S⟩ ((-1 : ℂ) ^ k), ?_⟩
  rw [Finsupp.sum_single_index (by simp)]
  dsimp only
  rw [← e']
  exact (ψ.symm_apply_apply _).symm

/-- Over the Laurent polynomials the loop monomials span up to every power of `T + 1`. -/
theorem top_le_span_mk_loopLink_sup (M : ℕ) :
    ⊤ ≤ span ℂ[T;T⁻¹] (Set.range fun x : Σ k, Fin k → Finset (Fin g) =>
        SkeinModule.mk (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] SkeinAlgebra.genericParameter
          (loopLink x.2)) ⊔
      Ideal.span {(LaurentPolynomial.T 1 + 1 : ℂ[T;T⁻¹])} ^ M •
        (⊤ : Submodule ℂ[T;T⁻¹] (SkeinModule (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹]
          SkeinAlgebra.genericParameter)) := by
  set o := standardHandlebodyOrientation [g]
  set P := span ℂ[T;T⁻¹] (Set.range fun x : Σ k, Fin k → Finset (Fin g) =>
    SkeinModule.mk o ℂ[T;T⁻¹] SkeinAlgebra.genericParameter (loopLink x.2))
  set f : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ)
  set J : Ideal ℂ[T;T⁻¹] := Ideal.span {(LaurentPolynomial.T 1 + 1 : ℂ[T;T⁻¹])}
  set F := SkeinModule.coeffMap (o := o) f (SkeinAlgebra.map_eval₂_genericParameter _ (-1 : ℂˣ))
  have hker : RingHom.ker f ≤ J := fun p hp => by
    refine Ideal.mem_span_singleton.2 ?_
    simpa using SkeinAlgebra.dvd_of_eval₂_eq_zero (-1 : ℂˣ) hp
  have h1 : ⊤ ≤ P ⊔ J • ⊤ := by
    intro x _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (span_mk_loopLink (g := g) ▸ Submodule.mem_top (x := F x))
    choose r hr using SkeinAlgebra.eval₂_surjective (-1 : ℂˣ)
    set y := ∑ i ∈ c.support,
      r (c i) • SkeinModule.mk o ℂ[T;T⁻¹] SkeinAlgebra.genericParameter (loopLink i.2)
    have hy : y ∈ P := sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    have hxy : F (x - y) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← hc, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, hr, SkeinModule.coeffMap_mk]
    rw [← add_sub_cancel y x]
    exact add_mem_sup hy (smul_mono_left hker
      (SkeinModule.mem_ker_smul_top_of_coeffMap_eq_zero f _
        (SkeinAlgebra.eval₂_surjective _) hxy))
  induction M with
  | zero => simp
  | succ M ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    calc J ^ M • ⊤ ≤ J ^ M • (P ⊔ J • ⊤) := smul_mono_right _ h1
      _ = J ^ M • P ⊔ J ^ (M + 1) • ⊤ := by
        rw [smul_sup, ← Submodule.smul_assoc, smul_eq_mul, pow_succ]
      _ ≤ P ⊔ J ^ (M + 1) • ⊤ := sup_le_sup_right smul_le_right _

end Canon.LoopOperator
