/-
Tests for the hat homology of the surgery mapping cones.
-/
import Canon.KnotFloer.MappingConeHomology.Sanity
import Canon.Lemmas.KnotFloer.HatCone.ConeDegrees
import Canon.Published2.HatMappingCone

/-!
# Tests for the hat homology of the surgery mapping cones

* The elements of the basis in the hat mapping cone are those with `max (i, j - s) = 0` in the copies of
  `A⁺ₛ` and those with `i = 0` in the copies of `B⁺`.
* The boundaries are cycles of the hat mapping cone.
* The hat homology is not zero exactly in the degrees of the classes of the mapping cone killed by `U`, and
  one above the degrees of its classes that are no multiples of `U`.
* For the surgery with the coefficient one on the unknot, which is the three-sphere, it is not zero
  exactly in the degree `0`, and for that on the torus knot `T(3, 4)` exactly in the degrees from `-2` to
  `1`.
-/

namespace Published2.HatMappingCone.Tests

open Finsupp KnotFloer KnotFloer.SurgeryFormula KnotFloer.HatCone KnotFloer.MappingConeHomologyTests
open FurtherTheory.SurgeryCone
open scoped Polynomial

set_option maxSynthPendingDepth 3

section Towers

variable {M : Type*} [AddCommGroup M] {deg : ℤ → AddSubgroup M} {d : ℤ} {n : ℕ} {r : Fin n → ℤ}
  {t : ℕ → M} {c : Fin n → M}

/-- An element of degree `m` is a sum of elements `c i` of degree `m`, or that and an element `t k` of
degree `m`. -/
theorem exists_eq_sum (hb : ∀ x, ∃! A : Finset (ℕ ⊕ Fin n), ∑ i ∈ A, Sum.elim t c i = x)
    (ht : ∀ k : ℕ, t k ∈ deg (d + 2 * k)) (hc : ∀ i, c i ∈ deg (r i)) (hdeg : DirectSum.IsInternal deg)
    {m : ℤ} {v : M} (hv : v ∈ deg m) : ∃ B : Finset (Fin n), (∀ i ∈ B, r i = m) ∧
      (v = ∑ i ∈ B, c i ∨ ∃ k : ℕ, d + 2 * k = m ∧ v = t k + ∑ i ∈ B, c i) := by
  classical
  obtain ⟨A, hA, -⟩ := hb v
  set g : ℕ ⊕ Fin n → ℤ := Sum.elim (fun k : ℕ => d + 2 * (k : ℤ)) r
  have hmem : ∀ i, Sum.elim t c i ∈ deg (g i) := by
    rintro (k | i)
    exacts [ht k, hc i]
  have h1 : ∑ i ∈ A with g i = m, Sum.elim t c i ∈ deg m := sum_mem fun i hi =>
    (Finset.mem_filter.1 hi).2 ▸ hmem i
  have h2 : ∑ i ∈ A with ¬ g i = m, Sum.elim t c i ∈ ⨆ j ≠ m, deg j := sum_mem fun i hi =>
    (le_iSup₂_of_le (f := fun j (_ : j ≠ m) => deg j) _ (Finset.mem_filter.1 hi).2 le_rfl) (hmem i)
  have h3 := AddSubgroup.disjoint_def.1 (hdeg.addSubgroup_iSupIndep m) (sub_mem hv h1)
    (by rwa [← hA, ← Finset.sum_filter_add_sum_filter_not A (g · = m), add_sub_cancel_left])
  rw [sub_eq_zero, ← Finset.toLeft_disjSum_toRight (u := A.filter (g · = m)), Finset.sum_disjSum] at h3
  refine ⟨(A.filter (g · = m)).toRight, fun i hi => (Finset.mem_filter.1 (Finset.mem_toRight.1 hi)).2, ?_⟩
  have hl : ∀ k ∈ (A.filter (g · = m)).toLeft, d + 2 * (k : ℤ) = m := fun k hk =>
    (Finset.mem_filter.1 (Finset.mem_toLeft.1 hk)).2
  rcases (A.filter (g · = m)).toLeft.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
  · exact Or.inl (by simpa [h0] using h3)
  · refine Or.inr ⟨k, hl k hk, ?_⟩
    rw [h3, Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun l h => by have := hl k hk; have := hl l h; omega⟩]
    simp

/-- The killed degrees of a sum of a tower and classes killed by the variable. -/
theorem mem_killedDegrees_of_isTowerSum [Module (ZMod 2)[X] M] (h : IsTowerSum deg d r)
    (hdeg : DirectSum.IsInternal deg) {x : ℤ} :
    x ∈ killedDegrees deg ↔ x = d ∨ ∃ i, x = r i ∨ x = r i + 1 := by
  classical
  obtain ⟨t, c, hb, ht0, hts, hc, htd, hcd⟩ := h
  have hne : ∀ A : Finset (ℕ ⊕ Fin n), ∑ i ∈ A, Sum.elim t c i = 0 → A = ∅ := fun A hA =>
    (hb 0).unique hA Finset.sum_empty
  have hX : ∀ B : Finset (Fin n), (Polynomial.X : (ZMod 2)[X]) • ∑ i ∈ B, c i = 0 := fun B => by
    rw [Finset.smul_sum, Finset.sum_eq_zero fun i _ => hc i]
  have ht : ∀ k, t k ≠ 0 := fun k h => by simpa using hne {Sum.inl k} (by simpa using h)
  constructor
  · rintro (⟨v, hv, hv0, hXv⟩ | ⟨v, hv, hw⟩)
    · obtain ⟨B, hB, h⟩ := exists_eq_sum hb htd hcd hdeg hv
      rcases B.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · obtain h | ⟨k, hk, h⟩ := h
        · exact absurd h hv0
        · obtain rfl : v = t k := by simpa using h
          obtain _ | k := k
          · exact Or.inl (by simpa using hk.symm)
          · exact absurd (hXv.symm.trans (hts k)).symm (ht k)
      · exact Or.inr ⟨i, Or.inl (hB i hi).symm⟩
    · obtain ⟨B, hB, h⟩ := exists_eq_sum hb htd hcd hdeg hv
      rcases B.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · obtain rfl | ⟨k, hk, h⟩ := h
        · exact absurd (by simp) (hw 0 (zero_mem _))
        · refine absurd ?_ (hw (t (k + 1)) ?_)
          · rw [hts, h, Finset.sum_empty, add_zero]
          · have h1 := htd (k + 1)
            rwa [show d + 2 * ((k + 1 : ℕ) : ℤ) = x + 1 by push_cast; omega] at h1
      · exact Or.inr ⟨i, Or.inr (by have := hB i hi; omega)⟩
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact Or.inl ⟨t 0, by simpa using htd 0, ht 0, ht0⟩
    · exact Or.inl ⟨c i, hcd i, fun h => by simpa using hne {Sum.inr i} (by simpa using h), hc i⟩
    · refine Or.inr ⟨c i, by simpa using hcd i, fun w hw h => ?_⟩
      obtain ⟨B, hB, h'⟩ := exists_eq_sum hb htd hcd hdeg hw
      have h0 : c i ≠ 0 := fun h => by simpa using hne {Sum.inr i} (by simpa using h)
      obtain rfl | ⟨k, -, rfl⟩ := h'
      · exact h0 (h.symm.trans (hX B))
      · rw [smul_add, hX, add_zero] at h
        obtain _ | k := k
        · exact h0 (h.symm.trans ht0)
        · simpa using (hb (c i)).unique (y₁ := {Sum.inl k}) (y₂ := {Sum.inr i})
            (by simpa using (hts k).symm.trans h) (by simp)

end Towers

variable {G : Type*} {C : KnotComplex G} {s : ℤ → ℤ} {step k : ℤ}

/-- Multiplication by `U` sends `[x, i]` to zero in a quotient complex exactly when `[x, i - 1]` is not in
its region. -/
theorem projection_shift_single_eq_zero {S : Set (G × ℤ)} (p : S) :
    projection (infinityShift G 1) S S (single p 1) = 0 ↔ (p.1.1, p.1.2 - 1) ∉ S := by
  have h : ∀ q : S, projection (infinityShift G 1) S S (single p 1) q =
      single (p.1.1, p.1.2 - 1) (1 : ZMod 2) q.1 := fun q => by
    rw [projection_apply_single, infinityShift, lmapDomain_apply, mapDomain_single]
  refine ⟨fun h0 hp => ?_, fun hp => Finsupp.ext fun q => ?_⟩
  · have h1 := h ⟨_, hp⟩
    rw [h0, single_eq_same] at h1
    exact zero_ne_one h1
  · rw [h, coe_zero, Pi.zero_apply]
    exact single_eq_of_ne fun e => hp (e ▸ q.2)

/-- An element `[x, i]` of the basis in a copy of `A⁺ₛ` is a chain of the hat mapping cone exactly when
`max (i, j - s) = 0`. -/
theorem single_inl_mem_chains {n : ℤ} (p : regionBasis C.alexander (aRegion (s n))) :
    single (Sum.inl ⟨n, p⟩) 1 ∈ chains C s step (coneGrading C s step (Sum.inl ⟨n, p⟩)) ↔
      max p.1.2 (p.1.2 + C.alexander p.1.1 - s n) = 0 := by
  have hp : 0 ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s n) := p.2
  have h : coneU C s (single (Sum.inl ⟨n, p⟩) 1) = 0 ↔
      (p.1.1, p.1.2 - 1) ∉ regionBasis C.alexander (aRegion (s n)) := by
    rw [← projection_shift_single_eq_zero, coneU, linearCombination_single, one_smul, Sum.elim_inl]
    exact map_eq_zero_iff _ (mapDomain_injective fun a b e => by simpa using e)
  rw [chains, Submodule.mem_inf, LinearMap.mem_ker, h,
    and_iff_left (single_mem_supported _ _ (by exact rfl))]
  simp only [regionBasis, aRegion, Set.mem_ofPred_eq]
  omega

/-- An element `[x, i]` of the basis in a copy of `B⁺` is a chain of the hat mapping cone exactly when
`i = 0`. -/
theorem single_inr_mem_chains {n : ℤ} (p : regionBasis C.alexander bRegion) :
    single (Sum.inr (n, p)) 1 ∈ chains C s step (coneGrading C s step (Sum.inr (n, p))) ↔
      p.1.2 = 0 := by
  have hp : 0 ≤ p.1.2 := p.2
  have h : coneU C s (single (Sum.inr (n, p)) 1) = 0 ↔
      (p.1.1, p.1.2 - 1) ∉ regionBasis C.alexander bRegion := by
    rw [← projection_shift_single_eq_zero, coneU, linearCombination_single, one_smul, Sum.elim_inr]
    exact map_eq_zero_iff _ (mapDomain_injective fun a b e => by simpa using e)
  rw [chains, Submodule.mem_inf, LinearMap.mem_ker, h,
    and_iff_left (single_mem_supported _ _ (by exact rfl))]
  simp only [regionBasis, bRegion, Set.mem_ofPred_eq]
  omega

/-- The boundaries are cycles of the hat mapping cone. -/
theorem map_chains_le (e : FlipEquivalence C) (hstep : step ≠ 0) :
    (chains C s step (k + 1)).map (coneDifferential C e s step) ≤
      chains C s step k ⊓ LinearMap.ker (coneDifferential C e s step) := by
  rintro _ ⟨z, ⟨hU, hz⟩, rfl⟩
  refine ⟨⟨?_, ?_⟩, differential_differential C e s step z⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker] at hU ⊢
    rw [← Module.End.mul_apply, (commute_coneU C e s step).eq, Module.End.mul_apply, hU, map_zero]
  · have h := apply_mem_supported (isHomogeneous_coneDifferential_of_ne_zero e hstep) hz
    rwa [add_neg_cancel_right] at h

/-- The hat homology is not zero in the degrees of the classes of the mapping cone killed by `U`, and in those
one above the degrees of its classes that are no multiples of `U`. -/
theorem nontrivial_homology_iff (hC : HasFlipEquivalence C) :
    Nontrivial (homology C hC s 1 k) ↔ k ∈ killedDegrees (coneHomologyDegree C hC s 1) := by
  rw [mem_killedDegrees_cone, homology]
  refine Submodule.Quotient.nontrivial_iff.trans ?_
  rw [Ne, Submodule.submoduleOf, Submodule.comap_subtype_eq_top, SetLike.not_le_iff_exists]
  constructor
  · rintro ⟨z, ⟨⟨hU, hz⟩, hd⟩, hne⟩
    refine ⟨z, hz, hU, hd, fun ⟨u, hu, huz⟩ => hne ⟨u.filter (coneGrading C s 1 · = k + 1), ⟨?_, ?_⟩, ?_⟩⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker] at hu ⊢
      rw [← filter_apply (isHomogeneous_coneU C s), hu, Finsupp.filter_zero]
    · exact filter_mem_degree u _
    · rw [← filter_apply (isHomogeneous_coneDifferential hC s), huz, add_neg_cancel_right]
      exact filter_eq_of_mem_supported hz
  · rintro ⟨z, hz, hU, hd, hne⟩
    exact ⟨z, ⟨⟨hU, hz⟩, hd⟩, fun ⟨u, hu, huz⟩ => hne ⟨u, hu.1, huz⟩⟩

/-- For the surgery with the coefficient one on the unknot the hat homology is not zero exactly in the
degree `0`. -/
theorem exists_unknot_homology :
    ∃ C : KnotComplex Unit, C.differential = 0 ∧ C.maslov = 0 ∧ C.alexander = 0 ∧
      ∃ e : FlipEquivalence C, ∀ k, Nontrivial (homology C e id 1 k) ↔ k = 0 := by
  have hC := hasFlipEquivalence_unknotComplex
  refine ⟨unknotComplex, rfl, rfl, rfl, hC, fun k => ?_⟩
  have h := ((unknot_surgeries unknotComplex rfl rfl rfl).2 hC 1 1 0 one_pos).1 le_rfl one_pos
  rw [show (fun k : ℤ => (0 + 1 * k) / 1) = id from funext fun k => by simp] at h
  rw [nontrivial_homology_iff, mem_killedDegrees_of_isTowerSum h
    (isInternal_coneHomologyDegree _ _ _ one_ne_zero)]
  simp

/-- For the surgery with the coefficient one on the torus knot `T(3, 4)` it is not zero exactly in the
degrees from `-2` to `1`. -/
theorem exists_torusKnot_homology :
    ∃ C, IsTorusKnotComplex C ∧ ∃ e : FlipEquivalence C, ∀ k,
      Nontrivial (homology C e id 1 k) ↔ -2 ≤ k ∧ k ≤ 1 := by
  have hC := hasFlipEquivalence_torusKnotComplex
  refine ⟨torusKnotComplex, ⟨rfl, rfl, infinityDifferential_torusKnot⟩, hC, fun k => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_equiv_torusKnot_one hC
  have h : IsTowerSum (coneHomologyDegree torusKnotComplex hC id 1) (-2) ![-2, -2, 0, 0] :=
    isTowerSum_of_equiv Φ fun k x => (hΦ k x).trans (by simp only [neg_add_eq_sub])
  rw [nontrivial_homology_iff, mem_killedDegrees_of_isTowerSum h
    (isInternal_coneHomologyDegree _ _ _ one_ne_zero)]
  simp [Fin.exists_fin_succ]
  omega

end Published2.HatMappingCone.Tests
