/-
Tests of the cochain of a double cover.
-/
import Canon.Published3.Topology.DoubleCoverCochain
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the cochain of a double cover

The cochain of a double cover is a cocycle, another choice of points changes it by a coboundary, and
the cochain of a continuous section is zero.  That of the double cover of the circle has on a loop
the parity of its degree.
-/

namespace Published3

namespace DoubleCoverCochainTests

open CategoryTheory Simplicial

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {s : X → E}

/-- The cochain of a continuous section is zero. -/
theorem doubleCoverCochain_of_continuous (hs : Continuous s) (h : ∀ x, p (s x) = x) :
    doubleCoverCochain p s = 0 :=
  funext fun σ => if_pos ⟨⟨fun t => s (singularEdge σ t), hs.comp
    ((TopCat.toSSetObj₁Equiv σ).hom.continuous.comp continuous_uliftUp)⟩, fun _ => h _, rfl, rfl⟩

/-- On a constant edge the cochain is zero. -/
theorem doubleCoverCochain_const (h : ∀ x, p (s x) = x)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} {x : X} (hσ : ∀ t, singularEdge σ t = x) :
    doubleCoverCochain p s σ = 0 :=
  if_pos ⟨ContinuousMap.const _ (s x), fun t => (h x).trans (hσ t).symm, by simp [hσ], by simp [hσ]⟩

/-- For a double cover and a section, the value is zero on an edge if and only if a lift of the
edge, wherever it begins, has both ends or neither end at chosen points. -/
theorem doubleCoverCochain_eq_zero_iff (hp : IsCoveringMap p) (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2)
    (hs : ∀ x, p (s x) = x) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌} (l : C(unitInterval, E))
    (hl : ∀ t, p (l t) = singularEdge σ t) : doubleCoverCochain p s σ = 0 ↔
      (l 0 = s (singularEdge σ 0) ↔ l 1 = s (singularEdge σ 1)) := by
  have hu : ∀ l₁ l₂ : C(unitInterval, E), (∀ t, p (l₁ t) = singularEdge σ t) →
      (∀ t, p (l₂ t) = singularEdge σ t) → ∀ t, l₁ t = l₂ t → l₁ = l₂ := fun l₁ l₂ h₁ h₂ t ht =>
    DFunLike.coe_injective (hp.eq_of_comp_eq l₁.continuous l₂.continuous
      (funext fun t => (h₁ t).trans (h₂ t).symm) t ht)
  obtain ⟨l', hl', hl0⟩ := hp.exists_path_lifts
    ⟨singularEdge σ, (TopCat.toSSetObj₁Equiv σ).hom.continuous.comp continuous_uliftUp⟩
      (s (singularEdge σ 0)) (hs _).symm
  have hl' : ∀ t, p (l' t) = singularEdge σ t := congrFun hl'
  have key : doubleCoverCochain p s σ = 0 ↔ l' 1 = s (singularEdge σ 1) := by
    classical
    rw [doubleCoverCochain, ite_eq_left_iff]
    constructor
    · intro h
      obtain ⟨l₁, h₁, h0, h1⟩ := not_not.1 fun h' => one_ne_zero (h h')
      rwa [← hu l₁ l' h₁ hl' 0 (h0.trans hl0.symm)]
    · exact fun h h' => (h' ⟨l', hl', hl0, h⟩).elim
  rw [key]
  by_cases h0 : l 0 = s (singularEdge σ 0)
  · rw [hu l l' hl hl' 0 (h0.trans hl0.symm)]
    simp [hl0]
  · have h1 : l 1 ≠ l' 1 := fun h => h0 (by rw [hu l l' hl hl' 1 h, hl0])
    obtain ⟨u, v, -, huv⟩ := Set.ncard_eq_two.1 (h2 (singularEdge σ 1))
    have hm : ∀ e, p e = singularEdge σ 1 → e = u ∨ e = v := fun e he => by
      simpa [huv] using (show e ∈ p ⁻¹' {singularEdge σ 1} from he)
    have e1 := hm _ (hl 1)
    have e2 := hm _ (hl' 1)
    have e3 := hm _ (hs (singularEdge σ 1))
    grind

/-- Another choice of points changes the cochain of a double cover by the coboundary of the function
that is `1` where the two choices differ. -/
theorem doubleCoverCochain_sub {s' : X → E} (hp : IsCoveringMap p)
    (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2) (hs : ∀ x, p (s x) = x) (hs' : ∀ x, p (s' x) = x)
    {b : X → ZMod 2} (hb : ∀ x, b x = 0 ↔ s x = s' x)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    doubleCoverCochain p s' σ - doubleCoverCochain p s σ =
      b (singularEdge σ 1) - b (singularEdge σ 0) := by
  obtain ⟨l, hl, -⟩ := hp.exists_path_lifts
    ⟨singularEdge σ, (TopCat.toSSetObj₁Equiv σ).hom.continuous.comp continuous_uliftUp⟩
      (s (singularEdge σ 0)) (hs _).symm
  have hl : ∀ t, p (l t) = singularEdge σ t := congrFun hl
  have key : ∀ t, (l t = s' (singularEdge σ t) ↔
      (l t = s (singularEdge σ t) ↔ b (singularEdge σ t) = 0)) := fun t => by
    obtain ⟨u, v, -, huv⟩ := Set.ncard_eq_two.1 (h2 (singularEdge σ t))
    have hm : ∀ e, p e = singularEdge σ t → e = u ∨ e = v := fun e he => by
      simpa [huv] using (show e ∈ p ⁻¹' {singularEdge σ t} from he)
    have e1 := hm _ (hl t)
    have e2 := hm _ (hs (singularEdge σ t))
    have e3 := hm _ (hs' (singularEdge σ t))
    rw [hb]
    grind
  have h := doubleCoverCochain_eq_zero_iff hp h2 hs l hl
  have h' := doubleCoverCochain_eq_zero_iff hp h2 hs' l hl
  rw [key 0, key 1] at h'
  generalize doubleCoverCochain p s σ = c at h ⊢
  generalize doubleCoverCochain p s' σ = c' at h' ⊢
  generalize b (singularEdge σ 0) = b₀ at h' ⊢
  generalize b (singularEdge σ 1) = b₁ at h' ⊢
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 c with rfl | rfl <;> rcases h01 c' with rfl | rfl <;> rcases h01 b₀ with rfl | rfl <;>
    rcases h01 b₁ with rfl | rfl <;>
    first | decide | (exfalso; simp only [one_ne_zero, true_iff, false_iff] at h h'; tauto)

/-- The cochain of a double cover is a cocycle. -/
theorem coboundary_doubleCoverCochain (hp : IsCoveringMap p) (h2 : ∀ x, (p ⁻¹' {x}).ncard = 2)
    (hs : ∀ x, p (s x) = x) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    doubleCoverCochain p s ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) -
      doubleCoverCochain p s ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) +
        doubleCoverCochain p s ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) = 0 := by
  let f : C(stdSimplex ℝ (Fin 3), X) := TopCat.toSSetObjEquiv _ _ τ
  let d : Fin 3 → C(unitInterval, stdSimplex ℝ (Fin 3)) := fun i =>
    ⟨fun t => stdSimplex.map (SimplexCategory.δ i) (stdSimplexHomeomorphUnitInterval.symm t),
      (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous⟩
  have hf : ∀ i t, singularEdge ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) t = f (d i t) :=
    fun i t => rfl
  have hv0 : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) :=
    (Homeomorph.symm_apply_eq _).2 rfl
  have hv1 : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) :=
    (Homeomorph.symm_apply_eq _).2 rfl
  have hd0 : ∀ i, d i 0 = stdSimplex.vertex (SimplexCategory.δ i 0) := fun i =>
    (congrArg _ hv0).trans (stdSimplex.map_vertex _ _)
  have hd1 : ∀ i, d i 1 = stdSimplex.vertex (SimplexCategory.δ i 1) := fun i =>
    (congrArg _ hv1).trans (stdSimplex.map_vertex _ _)
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts f (stdSimplex.vertex 0)
    (s (f (stdSimplex.vertex 0))) (hs _)
  have key : ∀ i, doubleCoverCochain p s ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) = 0 ↔
      (F (d i 0) = s (f (d i 0)) ↔ F (d i 1) = s (f (d i 1))) := fun i =>
    doubleCoverCochain_eq_zero_iff hp h2 hs (F.comp (d i)) fun t => congrFun hF (d i t)
  simp only [hd0, hd1] at key
  have h01 : ∀ σ, doubleCoverCochain p s σ = 0 ∨ doubleCoverCochain p s σ = 1 := fun σ => by
    classical exact ite_eq_or_eq _ _ _
  let ε : Fin 3 → Prop := fun v => F (stdSimplex.vertex v) = s (f (stdSimplex.vertex v))
  have k0 : _ ↔ (ε 1 ↔ ε 2) := key 0
  have k1 : _ ↔ (ε 0 ↔ ε 2) := key 1
  have k2 : _ ↔ (ε 0 ↔ ε 1) := key 2
  rcases h01 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) with h0 | h0 <;>
    rcases h01 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) with h1 | h1 <;>
    rcases h01 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) with h2 | h2 <;>
    rw [h0] at k0 ⊢ <;> rw [h1] at k1 ⊢ <;> rw [h2] at k2 ⊢ <;>
    first | decide | (exfalso; simp only [one_ne_zero, false_iff, true_iff] at k0 k1 k2; tauto)

/-- For the double cover of the circle by itself the value of the cochain on the loop that runs `n`
times around the circle is the class of `n`, whatever the section. -/
theorem doubleCoverCochain_circle {s : Circle → Circle} (hs : ∀ z, s z ^ 2 = z) (n : ℤ)
    {σ : (TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌}
    (hσ : ∀ t, singularEdge σ t = Circle.exp (2 * Real.pi * n * t)) :
    doubleCoverCochain (fun z : Circle => z ^ 2) s σ = n := by
  have h0 : singularEdge σ 0 = 1 := by simp [hσ]
  have h1 : singularEdge σ 1 = 1 := by simp [hσ, Circle.exp_two_pi_mul_int]
  rw [doubleCoverCochain, h0, h1]
  rcases Int.even_or_odd n with hn | hn
  · rw [ZMod.intCast_eq_zero_iff_even.2 hn]
    obtain ⟨k, rfl⟩ := hn
    refine if_pos ⟨⟨fun t => s 1 * Circle.exp (Real.pi * (k + k : ℤ) * t), by fun_prop⟩,
      fun t => ?_, by simp, ?_⟩
    · rw [hσ, ContinuousMap.coe_mk, mul_pow, hs, one_mul, sq, ← Circle.exp_add]
      congr 1
      ring
    · rw [ContinuousMap.coe_mk, show Real.pi * (k + k : ℤ) * (1 : unitInterval) = 2 * Real.pi * k by
        push_cast; ring, Circle.exp_two_pi_mul_int, mul_one]
  · rw [ZMod.intCast_eq_one_iff_odd.2 hn]
    refine if_neg ?_
    rintro ⟨l, hl, hl0, hl1⟩
    have hT : ∀ t : unitInterval, ((l t * Circle.exp (-(Real.pi * n * t)) : Circle) : ℂ) ∈
        ({1, -1} : Set ℂ) := by
      intro t
      refine mul_self_eq_one_iff.1 ?_
      rw [← Circle.coe_mul, ← Circle.coe_one, mul_mul_mul_comm, ← sq, hl t, hσ, ← Circle.exp_add,
        ← Circle.exp_add, ← Circle.exp_zero]
      congr 2
      ring
    have h := isPreconnected_univ.constant_of_mapsTo (Set.toFinite {1, -1}).isDiscrete
      (f := fun t : unitInterval => ((l t * Circle.exp (-(Real.pi * n * t)) : Circle) : ℂ))
      (Continuous.continuousOn (by fun_prop)) (fun t _ => hT t) (Set.mem_univ 0) (Set.mem_univ 1)
    rw [Circle.coe_inj, hl0, hl1, mul_right_inj, eq_comm] at h
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, neg_zero, Circle.exp_zero] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have hm' : (n : ℝ) = -m + -m := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    exact Int.not_even_iff_odd.2 hn ⟨-m, by exact_mod_cast hm'⟩

end DoubleCoverCochainTests

end Published3
