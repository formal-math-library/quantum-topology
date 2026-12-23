/-
Tests for the lower handlebody.
-/
import Canon.Lemmas.Links2.Morse.Crossing
import Canon.Lemmas.Links2.Morse.SphereGradient
import Canon.Published2.Morse.Graph.Sanity
import Canon.Published2.Morse.LowerHandlebody
import Canon.Published2.Morse.StableManifold.Sanity

/-!
# Tests for the lower handlebody

For the saddle `-x² - y² + z²` of index two the lower handlebody is the complement of the `z`-axis, and
for the saddle `-x² + y² + z²` of index one it is the whole space. A trajectory that comes from a
critical point lies in it exactly when the index of that point is at most one. For a Heegaard flow it
contains the lower graph and all points at which the function is less than two. The three-sphere has a
Heegaard flow whose lower handlebody is the complement of the maximum.
-/

namespace Published2.LowerHandlebodySanity

open Export.Manifold.DiagQuadratic Manifold Published2.Morse Set
open scoped Manifold ContDiff

/-- For the saddle of index two the lower handlebody is the complement of the `z`-axis. -/
theorem lowerHandlebody_saddle_two :
    lowerHandlebody (quad ![-1, -1, 1]) (fun v => (grad ![-1, -1, 1] v :)) =
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ≠ 0 ∨ v 1 ≠ 0} := by
  have h₁ : {i | (![-1, -1, 1] : Fin 3 → ℝ) i < 0} = {0, 1} := by
    ext i
    fin_cases i <;> simp
  refine (congrArg compl (MorseGraphSanity.upperGraph_quad (fun i => by fin_cases i <;> simp)
    (by rw [h₁, ncard_pair (by decide)]))).trans ?_
  ext v
  simp [Fin.forall_fin_succ, imp_iff_not_or]

/-- For the saddle of index one the lower handlebody is everything. -/
theorem lowerHandlebody_saddle_one :
    lowerHandlebody (quad ![-1, 1, 1]) (fun v => (grad ![-1, 1, 1] v :)) = univ := by
  have h₁ : {i | (![-1, 1, 1] : Fin 3 → ℝ) i < 0} = {0} := by
    ext i
    fin_cases i <;> simp
  exact (congrArg compl (MorseGraphSanity.upperGraph_quad_eq_empty (by rw [h₁]; simp))).trans
    compl_empty

section GradientLike

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {p x : M}

/-- The trajectories that come from a critical point `p` lie in the lower handlebody exactly when the
index of `p` is at most one. -/
theorem mem_lowerHandlebody_iff (h : IsGradientLike (𝓡 3) f ξ) (hp : IsCriticalPoint (𝓡 3) f p)
    (hx : x ∈ unstableManifold ξ p) : x ∈ lowerHandlebody f ξ ↔ morseIndexB (𝓡 3) f p ≤ 1 := by
  have hu : ∀ q, x ∈ unstableManifold ξ q → q = p := fun q hq => by
    rw [← StableManifoldSanity.stableManifold_neg] at hx hq
    obtain ⟨γ, h0, hγ, hγp⟩ := hx
    obtain ⟨δ, h0', hδ, hδq⟩ := hq
    have h₁ := eqOn_Ici_of_isMIntegralCurveOn
      (h.contMDiff_field.of_le (by norm_cast)).neg_section hδ hγ (h0'.trans h0.symm)
    exact tendsto_nhds_unique hδq (hγp.congr' ((Filter.eventually_ge_atTop 0).mono fun t ht =>
      (h₁ ht).symm))
  constructor
  · intro hx'
    by_contra! hi
    exact hx' ⟨p, hp, hi, hx⟩
  · rintro hi ⟨q, -, hq', hq⟩
    rw [hu q hq] at hq'
    omega

end GradientLike

section HeegaardFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {f : M → ℝ}
  {ξ : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The lower handlebody of a Heegaard flow contains the points at which the function is less than
two. -/
theorem mem_lowerHandlebody_of_lt (h : IsHeegaardFlow f ξ) {x : M} (hx : f x < 2) :
    x ∈ lowerHandlebody f ξ :=
  fun h' => (MorseGraphSanity.two_le_of_mem_upperGraph h h').not_gt hx

/-- The lower handlebody of a Heegaard flow contains the lower graph. -/
theorem lowerGraph_subset (h : IsHeegaardFlow f ξ) : lowerGraph f ξ 1 ⊆ lowerHandlebody f ξ :=
  fun _ hx => mem_lowerHandlebody_of_lt h
    ((MorseGraphSanity.le_one_of_mem_lowerGraph h hx).trans_lt one_lt_two)

end HeegaardFlow

/-- The three-sphere has a Heegaard flow whose lower handlebody is the complement of one point. -/
theorem exists_lowerHandlebody_sphere :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (ξ : ∀ x, TangentSpace (𝓡 3) x)
      (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardFlow f ξ ∧ f q = 3 ∧ lowerHandlebody f ξ = {q}ᶜ := by
  obtain ⟨f, ξ, h, hs, hu, hk⟩ := exists_isSelfIndexing_poles (n := 3) (by norm_num)
  obtain ⟨q, ⟨hq, hq'⟩, huq⟩ := hu 3 (by simp)
  have hfq : f q = 3 := by rw [hs.apply_eq q hq, hq', Nat.cast_ofNat]
  have hmax : ∀ x, (∀ y, f y ≤ f x) → IsCriticalPoint (𝓡 3) f x := fun x hx => by
    by_contra hc
    have h₁ := (mem_closure_of_mfderiv_ne_zero ((h.contMDiff_field x).of_le (by norm_cast))
      ((h.contMDiff x).mdifferentiableAt (by simp)) (h.pos x hc).ne').2
    have h₂ : {y | f x < f y} = ∅ := eq_empty_of_forall_notMem fun y hy => (hx y).not_gt hy
    simp [h₂] at h₁
  have hle : ∀ x, f x ≤ 3 := fun x => by
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ h.contMDiff.continuous.continuousOn
    have hm' := hmax m fun y => hm (mem_univ y)
    refine (hm (mem_univ x)).trans ?_
    rw [hs.apply_eq m hm']
    rcases hk m hm' with h | h <;> rw [h] <;> norm_num
  refine ⟨f, ξ, q, ⟨hs, h, hu⟩, hfq, congrArg compl (eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩)⟩
  · exact ⟨q, hq, by omega, StableManifoldSanity.self_mem_unstableManifold (h.eq_zero hq)⟩
  · rintro x ⟨p, hp, hp', hx⟩
    obtain rfl : p = q := huq p ⟨hp, by
      have := hk p hp
      simp only [mem_insert_iff, mem_singleton_iff] at this
      omega⟩
    have h₁ : f x = 3 := (hle x).antisymm (hfq ▸ h.le_of_mem_unstableManifold hx)
    have h₂ := hmax x fun y => h₁ ▸ hle y
    exact huq x ⟨h₂, by exact_mod_cast (hs.apply_eq x h₂).symm.trans h₁⟩

end Published2.LowerHandlebodySanity
