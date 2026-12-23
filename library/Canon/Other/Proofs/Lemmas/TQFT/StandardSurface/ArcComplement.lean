import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# The complement of a curve across a hole

The standard generators other than that of the loop about the hole on the upper sheet come from
loops that miss the curve across the hole on the positive side.

## Main results

* `Canon.StandardSurface.standard_mem_range_arcComplement`
-/

noncomputable section

open Set
open scoped Manifold
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ} {s : Bool}

/-- Points away from the band miss its core. -/
theorem offArc_subset_compl (hk : k < g) : offArc g s k ⊆ (arcCurve g s hk).rangeᶜ :=
  fun p hp hr => by
    obtain ⟨h0, h1⟩ := arcCurve_coord hk hr
    rcases hp with hp | hp
    · exact absurd hp (not_le.2 h1)
    · rw [h0, sub_self, abs_zero] at hp
      linarith

/-- The base point misses the curves across the holes. -/
theorem base_notMem_arcCurve (hk : k < g) : base g ∈ (arcCurve g s hk).rangeᶜ :=
  offArc_subset_compl hk (base_mem_offArc s k)

variable (g) in
/-- The fundamental group of the complement of a curve across a hole, mapped into that of the
surface. -/
def arcComplementHom (s : Bool) (hk : k < g) :
    FundamentalGroup ↥(arcCurve g s hk).rangeᶜ ⟨base g, base_notMem_arcCurve hk⟩ →*
      FundamentalGroup (Surface g) (base g) :=
  FundamentalGroup.mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl

/-- The class of a loop missing the curve comes from the complement. -/
theorem fromPath_mem_range (hk : k < g) {γ : Path (base g) (base g)}
    (hγ : ∀ t, γ t ∈ offArc g s k) :
    FundamentalGroup.fromPath (mk γ) ∈ (arcComplementHom g s hk).range := by
  let c : Path (⟨base g, base_notMem_arcCurve hk⟩ : ↥(arcCurve g s hk).rangeᶜ)
      ⟨base g, base_notMem_arcCurve hk⟩ :=
    { toFun := fun t => ⟨γ t, offArc_subset_compl hk (hγ t)⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact ⟨FundamentalGroup.fromPath (mk c), (FundamentalGroup.mapOfEq_apply _ _ _).trans
    (congrArg mk (Path.ext rfl))⟩

/-- Crossings of rays that miss the band come from the complement. -/
theorem crossing_mem_range (hk : k < g) {q q' : Bool × Bool} {l : ℕ} (hl : l ≤ g)
    (h : ¬(q.1 = s ∧ k < l)) (h' : ¬(q'.1 = s ∧ k < l)) :
    crossing g q q' l ∈ (arcComplementHom g s hk).range := by
  have hj := joinedIn_offArc_rightEnd (s := s) hl h
  have hj' := joinedIn_offArc_rightEnd (s := s) hl h'
  rw [crossing, switch,
    ← mk_eq_ray (rightEnd_mem l q) (range_subset_iff.2 fun t => (hj.somePath_mem t).1),
    ← mk_eq_ray (rightEnd_mem l q') (range_subset_iff.2 fun t => (hj'.somePath_mem t).1),
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine fromPath_mem_range hk fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  · exact (hj'.somePath_mem _).2
  · exact (hj.somePath_mem _).2

/-- Two crossings of rays that meet the band in the same way compose to a loop that comes from
the complement. -/
theorem crossing_mul_mem_range (hk : k < g) {a b τ τ' : Bool} {l m : ℕ} (hkl : k < l) (hl : l ≤ g)
    (hkm : k < m) (hm : m ≤ g) :
    crossing g (!s, b) (s, τ') m * crossing g (s, τ) (!s, a) l ∈
      (arcComplementHom g s hk).range := by
  have hne : ∀ {c : Bool} {n : ℕ}, ¬((!s, c).1 = s ∧ k < n) := fun h => by
    cases s <;> simp at h
  have hA := joinedIn_offArc_rightEnd (s := s) (k := k) (q := (!s, a)) hl hne
  have hB := joinedIn_offArc_rightEnd (s := s) (k := k) (q := (!s, b)) hm hne
  have hL := joinedIn_offArc_left hk s true false
  have hR := joinedIn_offArc_right hk s τ hkl hl
  have hR' := joinedIn_offArc_right hk s τ' hkm hm
  let across : Path (arcBand g k s (0, -1)) (arcBand g k s (0, 1)) :=
    { toFun := fun t => arcBand g k s (0, 2 * (t : ℝ) - 1)
      continuous_toFun := (isAnnularBand_arcBand hk s).contMDiff.continuous.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  have hray : ∀ (c : Bool) (n : ℕ)
      (δ : Path (arcBand g k s (0, 1)) (rightEnd g n)) (_ : range δ ⊆ quarter g (s, c)),
      ray (rightEnd_mem n (s, c)) = (mk (hL.somePath.trans across)).trans (mk δ) := fun c
          n δ hδ => by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine (mk_eq_ray (rightEnd_mem n (s, c)) ?_).symm
    simp only [Path.trans_range, union_subset_iff]
    refine ⟨⟨range_subset_iff.2 fun t => ?_, range_subset_iff.2 fun t =>
      ⟨(arcBand_coord hk s _).2.le, by simp [across, incl_arcBand hk, arcPoint]⟩⟩, hδ⟩
    cases c
    · exact (hL.somePath_mem t).1.2
    · exact (hL.somePath_mem t).1.1
  have e := hray τ l hR.somePath (range_subset_iff.2 fun t => (hR.somePath_mem t).1)
  have e' := hray τ' m hR'.somePath (range_subset_iff.2 fun t => (hR'.somePath_mem t).1)
  suffices crossing g (!s, b) (s, τ') m * crossing g (s, τ) (!s, a) l =
      FundamentalGroup.fromPath (mk (((hA.somePath.trans hR.somePath.symm).trans
        hR'.somePath).trans hB.somePath.symm)) by
    rw [this]
    refine fromPath_mem_range hk fun t => ?_
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (hA.somePath_mem _).2
    · exact (hR.somePath_mem _).2
    · exact (hR'.somePath_mem _).2
    · exact (hB.somePath_mem _).2
  simp only [crossing, switch, e, e', FundamentalGroup.mul_def, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, symm_trans,
      Path.Homotopic.Quotient.trans_assoc,
      ← mk_eq_ray (rightEnd_mem l (!s, a)) (range_subset_iff.2 fun t => (hA.somePath_mem t).1),
      ← mk_eq_ray (rightEnd_mem m (!s, b)) (range_subset_iff.2 fun t => (hB.somePath_mem t).1)]
  rw [← Path.Homotopic.Quotient.trans_assoc (mk hL.somePath).symm]
  simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc (mk across).symm]
  simp

/-- The standard generators other than that of the loop about the `k`-th hole come from the
complement of the curve across it on the positive side. -/
theorem standard_mem_range_arcComplement (hk : k < g) (l : Fin g) :
    (loops g).standard g (l, 0) ∈ (arcComplementHom g true hk).range ∧
      ((l : ℕ) ≠ k → (loops g).standard g (l, 1) ∈ (arcComplementHom g true hk).range) := by
  have hP : prefixProd (loops g).x (l : ℕ) = crossing g (false, true) (true, true) l := by
    rw [prefixProd_upperLoop, inv_eq_iff_mul_eq_one, crossing_mul]
    exact switch_self _
  have hs : (loops g).s l = crossing g (true, false) (true, true) l := by
    show (crossing g (true, true) (true, false) l)⁻¹ = _
    rw [inv_eq_iff_mul_eq_one, crossing_mul]
    exact switch_self _
  have hPinv : (prefixProd (loops g).x (l : ℕ))⁻¹ = crossing g (true, true) (false, true) l := by
    rw [prefixProd_upperLoop, inv_inv]
  refine ⟨?_, fun hne => ?_⟩
  · rw [show (loops g).standard g (l, 0) = crossing g (false, true) (true, true) l *
      crossing g (true, false) (false, true) l by
      simp only [Tuple.standard, Fin.isValue, if_true]
      rw [hPinv, hP, hs, mul_assoc, crossing_mul]]
    rcases lt_or_ge k (l : ℕ) with h | h
    · exact crossing_mul_mem_range (s := true) hk h l.2.le h l.2.le
    · exact mul_mem (crossing_mem_range hk l.2.le (by omega) (by omega))
        (crossing_mem_range hk l.2.le (by omega) (by omega))
  · rw [show (loops g).standard g (l, 1) = crossing g (false, true) (true, true) (l + 1) *
      crossing g (true, true) (false, true) l by
      simp only [Tuple.standard, Fin.isValue, one_ne_zero, if_false]
      rw [hPinv, ← prefixProd_succ, prefixProd_upperLoop]
      congr 1
      rw [inv_eq_iff_mul_eq_one, crossing_mul]
      exact switch_self _]
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_mem (crossing_mem_range hk l.2 (by omega) (by omega))
        (crossing_mem_range hk l.2.le (by omega) (by omega))
    · exact crossing_mul_mem_range (s := true) hk h l.2.le (show k < (l : ℕ) + 1 by omega) l.2

end Canon.StandardSurface

end
