import Canon.Models.LinkingNumber.Laws
import Canon.Models.LinkingNumber.Local

open Set Linking
open scoped unitInterval

namespace Khovanov.PlaneDiagram.TangencyArcs

lemma lerp_mem_Icc {a b x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (u : I) :
    x + u * (y - x) ∈ Icc a b := by
  have h0 : (0 : ℝ) ≤ u := u.2.1
  have h1 : (u : ℝ) ≤ 1 := u.2.2
  constructor <;> nlinarith

def shrinkArc (f : C(ℝ, E)) (a b a₁ b₁ : ℝ) : C(I × I, E) :=
  ⟨fun p => f ((a + p.1 * (a₁ - a)) + p.2 * ((b + p.1 * (b₁ - b)) - (a + p.1 * (a₁ - a)))), by
    fun_prop⟩

lemma shrinkArc_zero (f : C(ℝ, E)) (a b a₁ b₁ : ℝ) :
    (shrinkArc f a b a₁ b₁).comp ⟨fun u => (0, u), by fun_prop⟩ = arc f a b := by
  ext u : 1
  simp [shrinkArc]

lemma shrinkArc_one (f : C(ℝ, E)) (a b a₁ b₁ : ℝ) :
    (shrinkArc f a b a₁ b₁).comp ⟨fun u => (1, u), by fun_prop⟩ = arc f a₁ b₁ := by
  ext u : 1
  simp only [shrinkArc, ContinuousMap.comp_apply, ContinuousMap.coe_mk, arc_apply, Icc.coe_one]
  congr 2 <;> ring

lemma shrink_mem {a b a₁ b₁ : ℝ} (h1 : a ≤ a₁) (h2 : a₁ ≤ b₁) (h3 : b₁ ≤ b) (p : I × I) :
    (a + p.1 * (a₁ - a)) + p.2 * ((b + p.1 * (b₁ - b)) - (a + p.1 * (a₁ - a))) ∈ Icc a b := by
  have t0 : (0 : ℝ) ≤ p.1 := p.1.2.1
  have t1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
  refine lerp_mem_Icc ?_ ?_ ?_ p.2 <;> nlinarith

variable {χ : C(I × I, E) → ℤ}

theorem pass_shrink (hχ : IsCount χ) (f g : C(ℝ, E)) {a b a₁ b₁ a' b' a₁' b₁' s₀ t₀ : ℝ}
    (h1 : a ≤ a₁) (h2 : a₁ < s₀) (h3 : s₀ < b₁) (h4 : b₁ ≤ b)
    (h1' : a' ≤ a₁') (h2' : a₁' < t₀) (h3' : t₀ < b₁') (h4' : b₁' ≤ b')
    (hne : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', f s ≠ g t)
    (honly : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', f s - g t ∈ ray → s = s₀ ∧ t = t₀) :
    pass χ (arc f a b) (arc g a' b') = pass χ (arc f a₁ b₁) (arc g a₁' b₁') := by
  have mA := shrink_mem h1 (h2.trans h3).le h4
  have mB := shrink_mem h1' (h2'.trans h3').le h4'
  have key := Laws.pass_homotopy hχ (shrinkArc f a b a₁ b₁) (shrinkArc g a' b' a₁' b₁')
    (fun t u v => hne _ (mA (t, u)) _ (mB (t, v))) (Or.inl fun t v => ?_)
    (Or.inl fun t u => ?_)
  · rwa [shrinkArc_zero, shrinkArc_zero, shrinkArc_one, shrinkArc_one] at key
  · have t0 : (0 : ℝ) ≤ t := t.2.1
    have t1 : (t : ℝ) ≤ 1 := t.2.2
    constructor
    · intro hr
      have := (honly _ (mA (t, 0)) _ (mB (t, v)) hr).1
      simp only [Icc.coe_zero, zero_mul, add_zero] at this
      nlinarith
    · intro hr
      have := (honly _ (mA (t, 1)) _ (mB (t, v)) hr).1
      simp only [Icc.coe_one, one_mul] at this
      nlinarith
  · have t0 : (0 : ℝ) ≤ t := t.2.1
    have t1 : (t : ℝ) ≤ 1 := t.2.2
    constructor
    · intro hr
      have := (honly _ (mA (t, u)) _ (mB (t, 0)) hr).2
      simp only [Icc.coe_zero, zero_mul, add_zero] at this
      nlinarith
    · intro hr
      have := (honly _ (mA (t, u)) _ (mB (t, 1)) hr).2
      simp only [Icc.coe_one, one_mul] at this
      nlinarith

theorem pass_single (hχ : IsCount χ) (f g : C(ℝ, E)) {a b a' b' s₀ t₀ : ℝ} (f' g' : E)
    (hs : s₀ ∈ Ioo a b) (ht : t₀ ∈ Ioo a' b') (hf : HasDerivAt f f' s₀)
    (hg : HasDerivAt g g' t₀) (hhit : f s₀ - g t₀ ∈ ray)
    (hne : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', f s ≠ g t)
    (honly : ∀ s ∈ Icc a b, ∀ t ∈ Icc a' b', f s - g t ∈ ray → s = s₀ ∧ t = t₀)
    (htr : f'.2.2 * g'.1 - f'.1 * g'.2.2 ≠ 0) :
    pass χ (arc f a b) (arc g a' b') = SignType.sign (f'.2.2 * g'.1 - f'.1 * g'.2.2) := by
  obtain ⟨δ, hδ, hloc⟩ := pass_local hχ f g s₀ t₀ f' g' hf hg hhit
    (hne _ (Ioo_subset_Icc_self hs) _ (Ioo_subset_Icc_self ht)) htr
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  rw [pass_shrink hχ f g (a₁ := max a (s₀ - δ / 2)) (b₁ := min b (s₀ + δ / 2))
    (a₁' := max a' (t₀ - δ / 2)) (b₁' := min b' (t₀ + δ / 2)) (le_max_left _ _)
    (max_lt hs1 (by linarith)) (lt_min hs2 (by linarith)) (min_le_left _ _) (le_max_left _ _)
    (max_lt ht1 (by linarith)) (lt_min ht2 (by linarith)) (min_le_left _ _) hne honly]
  refine hloc _ _ _ _ ?_ (max_lt hs1 (by linarith)) (lt_min hs2 (by linarith)) ?_ ?_
    (max_lt ht1 (by linarith)) (lt_min ht2 (by linarith)) ?_
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

end Khovanov.PlaneDiagram.TangencyArcs
