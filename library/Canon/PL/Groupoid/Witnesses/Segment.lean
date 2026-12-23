import Canon.PL.Groupoid
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local affine selections on a segment

Support for the tests of the piecewise-linear groupoid and of piecewise-linear maps: on a segment
of the real line, a continuous function is near every point a selection among finitely many affine
functions exactly when it is affine on the intervals of a finite subdivision.

* `PL.exists_affine_eq_on_Icc`: a continuous selection among finitely many affine functions that
  do not cross inside an interval is one of them on the whole interval.
* `PL.exists_subdivision_of_isAffineSelectionAt`: from local selections to a finite subdivision.
* `PL.isAffineSelectionAt_of_subdivision`: from a finite subdivision to local selections.
-/

namespace PL

open Set Filter Topology

/-- An affine function on the line is given by its slope and its value at the origin. -/
theorem affine_apply_real (φ : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : φ t = φ.linear 1 * t + φ 0 := by
  have h1 : φ t = φ.linear t + φ 0 := by
    have := φ.map_vadd (0 : ℝ) t
    simpa using this
  have h2 : φ.linear t = φ.linear 1 * t := by
    have := φ.linear.map_smul t (1 : ℝ)
    simpa [mul_comm] using this
  rw [h1, h2]

/-- Two affine functions on the line that agree at two distinct points are equal. -/
theorem affine_eq_of_eq_at_two {φ ψ : ℝ →ᵃ[ℝ] ℝ} {s t : ℝ} (hst : s ≠ t) (hs : φ s = ψ s)
    (ht : φ t = ψ t) : φ = ψ := by
  rw [affine_apply_real φ, affine_apply_real ψ] at hs ht
  have hslope : φ.linear 1 = ψ.linear 1 := by
    have h : (φ.linear 1 - ψ.linear 1) * (s - t) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) hst
  have hval : φ 0 = ψ 0 := by rw [hslope] at hs; linarith
  ext y
  rw [affine_apply_real φ, affine_apply_real ψ, hslope, hval]

/-- A continuous function on the line which on an open interval takes at every point the value of
one of finitely many affine functions, no two of which cross inside the interval, is affine on
the closed interval. -/
theorem exists_affine_eq_on_Icc {G : ℝ → ℝ} (hG : Continuous G) (A : Finset (ℝ →ᵃ[ℝ] ℝ))
    {u v : ℝ} (huv : u < v) (hsel : ∀ y ∈ Ioo u v, ∃ φ ∈ A, G y = φ y)
    (hcross : ∀ φ ∈ A, ∀ ψ ∈ A, φ ≠ ψ → ∀ y ∈ Ioo u v, φ y ≠ ψ y) :
    ∃ φ ∈ A, ∀ y ∈ Icc u v, G y = φ y := by
  classical
  have hmid : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  obtain ⟨φ₀, hφ₀, h₀⟩ := hsel _ hmid
  refine ⟨φ₀, hφ₀, ?_⟩
  have hcl : ∀ ψ : ℝ →ᵃ[ℝ] ℝ, IsClosed {y : ℝ | G y = ψ y} := fun ψ =>
    isClosed_eq hG (by
      have : (ψ : ℝ → ℝ) = fun y => ψ.linear 1 * y + ψ 0 := funext (affine_apply_real ψ)
      rw [this]
      fun_prop)
  have hC₂ : IsClosed (⋃ ψ ∈ A.erase φ₀, {y : ℝ | G y = ψ y}) :=
    isClosed_biUnion_finset fun ψ _ => hcl ψ
  have hsub : Ioo u v ⊆ {y : ℝ | G y = φ₀ y} ∪ ⋃ ψ ∈ A.erase φ₀, {y : ℝ | G y = ψ y} := by
    intro y hy
    obtain ⟨ψ, hψ, hyψ⟩ := hsel y hy
    by_cases hψφ : ψ = φ₀
    · left
      rw [← hψφ]
      exact hyψ
    · right
      exact mem_biUnion (Finset.mem_erase.mpr ⟨hψφ, hψ⟩) hyψ
  have hIoo : Ioo u v ⊆ {y : ℝ | G y = φ₀ y} := by
    intro y hy
    rcases hsub hy with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo _ _ (hcl φ₀) hC₂
        hsub ⟨_, hmid, h₀⟩ ⟨y, hy, h⟩
      obtain ⟨ψ, hψ, hzψ⟩ := mem_iUnion₂.mp hz2
      have hψ' := Finset.mem_erase.mp hψ
      refine hcross φ₀ hφ₀ ψ hψ'.2 (Ne.symm hψ'.1) z hz ?_
      rw [← hz1, ← hzψ]
  have := closure_minimal hIoo (hcl φ₀)
  rwa [closure_Ioo huv.ne] at this

/-- A continuous function on a segment which is near every point a selection among finitely many
affine functions is affine on the intervals of a finite subdivision: there is a finite set `T` of
break points such that the function is affine on every subinterval with no break point in its
interior. -/
theorem exists_subdivision_of_isAffineSelectionAt {a b : ℝ} {g : Icc a b → ℝ} (hc : Continuous g)
    (hsel : ∀ p : Icc a b, IsAffineSelectionAt (Subtype.val : Icc a b → ℝ) g p) :
    ∃ T : Finset ℝ, ∀ u v : Icc a b, u ≤ v → (∀ t ∈ T, t ∉ Ioo (u : ℝ) v) →
      ∃ φ : ℝ →ᵃ[ℝ] ℝ, ∀ y : Icc a b, u ≤ y → y ≤ v → g y = φ y := by
  classical
  -- a finite set of affine functions that serves the whole segment
  choose U hU B hB using hsel
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover U fun p _ => hU p
  set A : Finset (ℝ →ᵃ[ℝ] ℝ) := F.biUnion B with hA
  have hglob : ∀ y : Icc a b, ∃ φ ∈ A, g y = φ y := by
    intro y
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.mp (hF (mem_univ y))
    obtain ⟨φ, hφ, hgφ⟩ := hB p y hy
    exact ⟨φ, Finset.mem_biUnion.mpr ⟨p, hp, hφ⟩, hgφ⟩
  -- the crossing points of these affine functions
  have hfin : (⋃ φ ∈ A, ⋃ ψ ∈ A, {t : ℝ | φ ≠ ψ ∧ φ t = ψ t}).Finite := by
    refine A.finite_toSet.biUnion fun φ _ => A.finite_toSet.biUnion fun ψ _ => ?_
    refine Set.Subsingleton.finite fun s hs t ht => ?_
    by_contra hst
    exact hs.1 (affine_eq_of_eq_at_two hst hs.2 ht.2)
  refine ⟨hfin.toFinset, fun u v huv hT => ?_⟩
  rcases eq_or_lt_of_le huv with h | h
  · refine ⟨AffineMap.const ℝ ℝ (g u), fun y hy hy' => ?_⟩
    have : y = u := le_antisymm (h ▸ hy') hy
    simp [this]
  · have hab : a ≤ b := u.2.1.trans u.2.2
    have hG : Continuous (IccExtend hab g) := hc.Icc_extend'
    have huv' : (u : ℝ) < v := h
    have hIcc : Icc (u : ℝ) v ⊆ Icc a b := Icc_subset_Icc u.2.1 v.2.2
    obtain ⟨φ, -, hφ⟩ := exists_affine_eq_on_Icc hG A huv'
      (fun y hy => by
        have hy' : y ∈ Icc a b := hIcc (Ioo_subset_Icc_self hy)
        rw [IccExtend_of_mem _ _ hy']
        exact hglob ⟨y, hy'⟩)
      (fun φ hφ ψ hψ hne y hy heq => hT y (by
        rw [Set.Finite.mem_toFinset]
        exact mem_biUnion hφ (mem_biUnion hψ ⟨hne, heq⟩)) hy)
    refine ⟨φ, fun y hy hy' => ?_⟩
    have := hφ y ⟨hy, hy'⟩
    rwa [IccExtend_of_mem _ _ y.2] at this

/-- A function on a segment that is affine on the intervals of a finite subdivision is near every
point a selection among two affine functions. -/
theorem isAffineSelectionAt_of_subdivision {a b : ℝ} {g : Icc a b → ℝ} (T : Finset ℝ)
    (hT : ∀ u v : Icc a b, u ≤ v → (∀ t ∈ T, t ∉ Ioo (u : ℝ) v) →
      ∃ φ : ℝ →ᵃ[ℝ] ℝ, ∀ y : Icc a b, u ≤ y → y ≤ v → g y = φ y) (p : Icc a b) :
    IsAffineSelectionAt (Subtype.val : Icc a b → ℝ) g p := by
  classical
  -- a neighbourhood of `p` without other break points
  have hopen : IsOpen ((T.erase p.1 : Finset ℝ) : Set ℝ)ᶜ :=
    (T.erase p.1).finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p.1 (by simp)
  have hfree : ∀ t ∈ T, t ≠ p.1 → ε ≤ |t - p.1| := by
    intro t ht hne
    by_contra hlt
    have : t ∈ Metric.ball p.1 ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact not_le.mp hlt
    exact hball this (by simp [ht, hne])
  let u₁ : Icc a b := ⟨max a (p.1 - ε), le_max_left _ _, max_le (p.2.1.trans p.2.2)
    (by linarith [p.2.2])⟩
  let v₂ : Icc a b := ⟨min b (p.1 + ε), le_min (p.2.1.trans p.2.2) (by linarith [p.2.1]),
    min_le_left _ _⟩
  have hu₁p : u₁ ≤ p := max_le p.2.1 (by linarith)
  have hpv₂ : p ≤ v₂ := le_min p.2.2 (by linarith)
  obtain ⟨φ₁, hφ₁⟩ := hT u₁ p hu₁p (fun t ht htI => by
    have h1 : p.1 - ε < t := (le_max_right _ _).trans_lt htI.1
    have := hfree t ht htI.2.ne
    rw [abs_of_neg (by linarith [htI.2])] at this
    linarith)
  obtain ⟨φ₂, hφ₂⟩ := hT p v₂ hpv₂ (fun t ht htI => by
    have h1 : t < p.1 + ε := htI.2.trans_le (min_le_right _ _)
    have := hfree t ht htI.1.ne'
    rw [abs_of_pos (by linarith [htI.1])] at this
    linarith)
  refine ⟨{y : Icc a b | |(y : ℝ) - p.1| < ε}, ?_, {φ₁, φ₂}, fun y hy => ?_⟩
  · have : IsOpen {y : Icc a b | |(y : ℝ) - p.1| < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    exact this.mem_nhds (by simpa using hε)
  · have hy' : -ε < (y : ℝ) - p.1 ∧ (y : ℝ) - p.1 < ε := abs_lt.mp hy
    rcases le_total y p with h | h
    · exact ⟨φ₁, by simp, hφ₁ y (max_le y.2.1 (by linarith [hy'.1])) h⟩
    · exact ⟨φ₂, by simp, hφ₂ y h (le_min y.2.2 (by linarith [hy'.2]))⟩

end PL
