import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Simply connected spaces are unicoherent

If a simply connected, locally path connected normal space is the union of two closed connected
sets, these meet in a connected set: a function that is zero on one part of their intersection and
one on the rest would give a map to the circle without a lift. Conversely two closed sets whose
union and intersection are connected are connected.

## Main results

* `Canon.isPreconnected_inter_of_isClosed_of_union_eq_univ`
* `Canon.isPreconnected_of_isClosed_of_union_eq_univ`
-/

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- A continuous integer-valued function, given through the circle, is constant on a preconnected
set. -/
private theorem eq_of_circleExp_eq_one {S : Set X} (hS : IsPreconnected S) {F : X → ℝ}
    (hF : ContinuousOn F S) (h : ∀ z ∈ S, Circle.exp (F z) = 1) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) : F a = F b := by
  wlog hab : F a ≤ F b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  by_contra hne
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h a ha)
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h b hb)
  have hnm : (n : ℝ) + 1 ≤ m := by
    have : (n : ℝ) < m := by
      have := hab.lt_of_ne hne
      rw [hn, hm] at this
      exact lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast this)
  obtain ⟨z, hz, hFz⟩ := hS.intermediate_value ha hb hF
    (show F a + Real.pi ∈ Icc (F a) (F b) from ⟨le_add_of_nonneg_right Real.pi_pos.le, by
      rw [hn, hm]; nlinarith [Real.pi_pos]⟩)
  obtain ⟨l, hl⟩ := Circle.exp_eq_one.1 (h z hz)
  rw [hFz, hn] at hl
  have : (2 * n + 1 : ℤ) = 2 * l := by
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero
      (show ((2 * n + 1 : ℤ) : ℝ) * Real.pi = ((2 * l : ℤ) : ℝ) * Real.pi by
        push_cast; linear_combination hl)
  omega

/-- In a simply connected, locally path connected normal space two closed connected sets that
cover it meet in a connected set. -/
theorem isPreconnected_inter_of_isClosed_of_union_eq_univ [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hAB : A ∪ B = univ) :
    IsPreconnected (A ∩ B) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcover ⟨a, haAB, hat⟩ ⟨b, hbAB, hbt⟩
  by_contra hne
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed ((hA.inter hB).inter ht)
    ((hA.inter hB).inter ht') (disjoint_left.2 fun z hz hz' => hne ⟨z, hz.1, hz.2, hz'.2⟩)
  classical
  let f : X → Circle := fun z => if z ∈ A then Circle.exp (2 * Real.pi * u z) else 1
  have hfB : ∀ z ∈ B, f z = 1 := fun z hz => by
    by_cases hzA : z ∈ A
    · rcases hcover ⟨hzA, hz⟩ with hzt | hzt
      · simp [f, hzA, hu0 ⟨⟨hzA, hz⟩, hzt⟩]
      · simp [f, hzA, hu1 ⟨⟨hzA, hz⟩, hzt⟩]
    · simp [f, hzA]
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← hAB]
    refine (ContinuousOn.congr ?_ fun z hz => if_pos hz).union_of_isClosed
      ((continuousOn_const (c := (1 : Circle))).congr hfB) hA hB
    exact (Circle.exp.continuous.comp (continuous_const.mul u.continuous)).continuousOn
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩ a _
    (Circle.exp_arg (f a))
  have hFf : ∀ z, Circle.exp (F z) = f z := congrFun hF
  have hconstA := eq_of_circleExp_eq_one hAc (F := fun z => F z - 2 * Real.pi * u z)
    (F.continuous.sub (continuous_const.mul u.continuous)).continuousOn
    (fun z hz => by rw [Circle.exp_sub, hFf, show f z = _ from if_pos hz, div_self'])
    haAB.1 hbAB.1
  have hconstB := eq_of_circleExp_eq_one hBc F.continuous.continuousOn
    (fun z hz => (hFf z).trans (hfB z hz)) haAB.2 hbAB.2
  simp only [hu0 ⟨haAB, hat⟩, hu1 ⟨hbAB, hbt⟩, Pi.zero_apply, Pi.one_apply, mul_zero, sub_zero,
    mul_one, hconstB] at hconstA
  linarith [Real.two_pi_pos]

/-- A closed set is connected if with another it has connected union and intersection. -/
theorem isPreconnected_of_isClosed_of_union_eq_univ [PreconnectedSpace X] (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (h : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcover ⟨a, haA, hat⟩ ⟨b, hbA, hbt⟩
  by_contra hne
  have hdis : ∀ z ∈ A, z ∈ t → z ∉ t' := fun z hz h1 h2 => hne ⟨z, hz, h1, h2⟩
  wlog hBt : A ∩ B ⊆ t generalizing t t' a b
  · refine this t' t ht' ht (union_comm t t' ▸ hcover) b hbA hbt a haA hat
      (fun ⟨z, hz, h1, h2⟩ => hne ⟨z, hz, h2, h1⟩) (fun z hz h1 h2 => hdis z hz h2 h1) ?_
    obtain ⟨w, hw, hwt⟩ := not_subset.1 hBt
    intro z hz
    by_contra hzt
    obtain ⟨v, hv, hv1, hv2⟩ := isPreconnected_closed_iff.1 h t t' ht ht'
      (inter_subset_left.trans hcover) ⟨z, hz, (hcover hz.1).resolve_right hzt⟩
      ⟨w, hw, (hcover hw.1).resolve_left hwt⟩
    exact hdis v hv.1 hv1 hv2
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X))
    ((A ∩ t) ∪ B) (A ∩ t') ((hA.inter ht).union hB) (hA.inter ht')
    (fun z _ => by
      rcases (hAB.ge (mem_univ z)) with hz | hz
      · exact (hcover hz).imp (fun h1 => Or.inl ⟨hz, h1⟩) fun h1 => ⟨hz, h1⟩
      · exact .inl (.inr hz))
    ⟨a, mem_univ _, .inl ⟨haA, hat⟩⟩ ⟨b, mem_univ _, hbA, hbt⟩
  rcases hz1 with hz1 | hz1
  exacts [hdis z hz2.1 hz1.2 hz2.2, hdis z hz2.1 (hBt ⟨hz2.1, hz1⟩) hz2.2]

end Canon
