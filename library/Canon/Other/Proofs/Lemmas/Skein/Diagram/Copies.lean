import Canon.Other.Proofs.Lemmas.Skein.Diagram.Bands
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Parallel copies of diagrams and added curves

Every component of a simple diagram on an oriented surface can be replaced by the same number of
parallel copies, and curves that avoid a diagram and each other can be added to it. So the
exponents of diagrams are closed under these two operations.
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single)
open Module Set Function

namespace Canon.SimpleDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Parallel copies of the components of a diagram form a diagram. -/
theorem exists_exponent_eq_nsmul [FiniteDimensional ℝ E] [IsManifold I ∞ F] [I.Boundaryless]
    [T2Space F] (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) (D : SimpleDiagram I F)
    (n : ℕ) : ∃ D' : SimpleDiagram I F, D'.exponent = n • D.exponent := by
  obtain ⟨e, δ, hδ, he, hdis, hmid⟩ := exists_curveBands hE o D.component D.disjoint
  let s : Fin n → ℝ := fun j => δ * ((j : ℝ) + 1) / ((n : ℝ) + 1)
  have hs : ∀ j, |s j| < δ := fun j => by
    have : ((j : ℝ) + 1) < (n : ℝ) + 1 := by simp
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left this hδ
  have hsinj : Injective s := fun j j' h => by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    refine Fin.ext (Nat.cast_injective (R := ℝ) ?_)
    simpa [s, hn, hδ.ne', div_left_inj'] using h
  let c : Fin D.numComponents × Fin n → SimpleClosedCurve I F := fun p =>
    (he p.1).longitudeCurve (hs p.2).le
  have hc : Pairwise fun p q => Disjoint (c p).range (c q).range := fun p q hpq => by
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
    have ht'' : e p.1 (t, s p.2) = e q.1 (t', s q.2) := ht'.symm
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    obtain rfl : i = i' := hdis _ _ _ _ _ _ (hs j).le (hs j').le ht''
    exact hpq (Prod.ext rfl (hsinj ((he i).injective _ _ _ _ (hs j).le (hs j').le ht'').1))
  have hcls : ∀ p, (Quot.mk _ (c p) : SimpleClosedCurve.IsotopyClass I F)
      = Quot.mk _ (D.component p.1) := fun p => Quot.sound <| by
    have h0 : |(0 : ℝ)| ≤ δ := by rw [abs_zero]; exact hδ.le
    refine ((he p.1).isIsotopic_longitudeCurve (hs p.2).le h0).trans
      ⟨fun _ => (he p.1).longitudeCurve h0,
        ((he p.1).longitudeCurve h0).contMDiff_toFun.comp contMDiff_snd, rfl, ?_⟩
    exact congrArg Set.range (funext (hmid p.1))
  let ε : Fin (D.numComponents * n) ≃ Fin D.numComponents × Fin n := finProdFinEquiv.symm
  refine ⟨⟨_, c ∘ ε, hc.comp_of_injective ε.injective, fun k hk => ?_⟩, ?_⟩
  · exact D.not_boundsDisc (ε k).1
      ((he (ε k).1).boundsDisc_of_boundsDisc_longitudeCurve hE (hmid (ε k).1) (hs _) hk)
  · show ∑ k, single (Quot.mk _ (c (ε k))) 1 = _
    rw [ε.sum_comp (fun p => single (Quot.mk _ (c p)) (1 : ℕ)), Fintype.sum_prod_type, exponent,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hcls]

/-- Disjoint curves avoiding a diagram can be added to it. -/
theorem exists_exponent_eq_add (D : SimpleDiagram I F) {m : ℕ} (c : Fin m → SimpleClosedCurve I F)
    (hc : Pairwise fun i j => Disjoint (c i).range (c j).range)
    (hD : ∀ j, Disjoint (c j).range D.support) (hb : ∀ j, ¬(c j).BoundsDisc) :
    ∃ D' : SimpleDiagram I F, D'.exponent = D.exponent + ∑ j, single (Quot.mk _ (c j)) 1 := by
  refine ⟨⟨D.numComponents + m, Fin.append D.component c, fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · revert hij
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> intro hij
    · simpa using D.disjoint (by simpa using hij)
    · simpa using ((hD b).mono_right (subset_iUnion (fun i => (D.component i).range) a)).symm
    · simpa using (hD a).mono_right (subset_iUnion (fun i => (D.component i).range) b)
    · simpa using hc (by simpa using hij)
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa using D.not_boundsDisc a
    · simpa using hb a
  · rw [exponent, Fin.sum_univ_add]
    simp [exponent]

/-- Curves that have, away from every compact set, `N` disjoint isotopic copies bounding no disc
can be added to any diagram with multiplicities at most `N`. -/
theorem exists_exponent_eq_add_sum {ι : Type*} {N : ℕ} (P : ι → SimpleClosedCurve I F)
    (hloop : ∀ i (K : Set F), IsCompact K → ∃ c : Fin N → SimpleClosedCurve I F,
      (Pairwise fun a b => Disjoint (c a).range (c b).range) ∧
      ∀ a, Disjoint (c a).range K ∧ (c a).IsIsotopic (P i) ∧ ¬(c a).BoundsDisc)
    (D : SimpleDiagram I F) (s : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ s, e i ≤ N) :
    ∃ D' : SimpleDiagram I F,
      D'.exponent = D.exponent + ∑ i ∈ s, single (Quot.mk _ (P i)) (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D, by simp⟩
  | insert i s hi ih =>
    obtain ⟨D₁, hD₁⟩ := ih fun j hj => he j (Finset.mem_insert_of_mem hj)
    obtain ⟨c, hc, hc'⟩ := hloop i D₁.support
      (isCompact_iUnion fun k => (D₁.component k).periodic.compact_of_continuous one_ne_zero
        (D₁.component k).contMDiff_toFun.continuous)
    have hle : e i ≤ N := he i (Finset.mem_insert_self i s)
    obtain ⟨D₂, hD₂⟩ := D₁.exists_exponent_eq_add (c ∘ Fin.castLE hle)
      (hc.comp_of_injective (Fin.castLE_injective hle)) (fun j => (hc' _).1) fun j => (hc' _).2.2
    refine ⟨D₂, ?_⟩
    have hcls : ∀ j : Fin (e i), (Quot.mk _ ((c ∘ Fin.castLE hle) j) :
        SimpleClosedCurve.IsotopyClass I F) = Quot.mk _ (P i) := fun j => Quot.sound (hc' _).2.1
    rw [hD₂, hD₁, Finset.sum_insert hi, add_assoc,
      Finset.sum_congr rfl fun j _ => congrArg (fun q => single q (1 : ℕ)) (hcls j)]
    simp [add_comm]

end Canon.SimpleDiagram

end
