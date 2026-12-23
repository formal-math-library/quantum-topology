/-
Tests for the one-dimensional representations of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Published3.QuantumGroup.CharacterLine
import Canon.Published3.QuantumGroup.WeightRepTensor
import Canon.QuantumGroup.LusztigRepTensor

/-!
# Tests for `Canon.Published3.QuantumGroup.CharacterLine`

The actions are computed, the line of weight `0` is the trivial representation, the tensor product
of two lines is the line of the sum of the weights, a line is determined by its weight, and a weight
that does not vanish on the coroots is the weight of no line.
-/

namespace Published3.QuantumGroup.CharacterLineSanity

universe u

open _root_.QuantumGroup
open TensorProduct CategoryTheory

/-! ### Weight representations -/

section WeightRep

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} {x y : X}

/-- If all vectors have weight `x`, then the operators `E_i` are zero. -/
theorem E_eq_zero {M : WeightRep D k q} (hM : M.weight x = ⊤) (i : I) : M.E i = 0 := by
  have h₀ : x + α i ≠ x := fun h₀ => by
    have := D i i
    rw [add_eq_left.1 h₀, map_zero, C.cartan_diag] at this
    exact absurd this (by decide)
  refine LinearMap.ext fun v => ?_
  have h₁ := M.iSupIndep_weight.pairwiseDisjoint h₀
  simp only [Function.onFun, hM, disjoint_top] at h₁
  have h₂ := M.E_mem i x v (by rw [hM]; exact Submodule.mem_top)
  rwa [h₁, Submodule.mem_bot] at h₂

/-- If all vectors have weight `x`, then the operators `F_i` are zero. -/
theorem F_eq_zero {M : WeightRep D k q} (hM : M.weight x = ⊤) (i : I) : M.F i = 0 := by
  have h₀ : x - α i ≠ x := fun h₀ => by
    have := D i i
    rw [sub_eq_self.1 h₀, map_zero, C.cartan_diag] at this
    exact absurd this (by decide)
  refine LinearMap.ext fun v => ?_
  have h₁ := M.iSupIndep_weight.pairwiseDisjoint h₀
  simp only [Function.onFun, hM, disjoint_top] at h₁
  have h₂ := M.F_mem i x v (by rw [hM]; exact Submodule.mem_top)
  rwa [h₁, Submodule.mem_bot] at h₂

/-- Two weight representations with isomorphic modules are isomorphic if all of their vectors have
the same weight. -/
theorem nonempty_iso {M N : WeightRep D k q} (hM : M.weight x = ⊤) (hN : N.weight x = ⊤)
    (e : M.V ≃ₗ[k] N.V) : Nonempty (M ≅ N) := by
  have h {M N : WeightRep D k q} (hM : M.weight x = ⊤) (hN : N.weight x = ⊤) (e : M.V →ₗ[k] N.V)
      (y : X) (v : M.V) (hv : v ∈ M.weight y) : e v ∈ N.weight y := by
    by_cases hy : y = x
    · rw [hy, hN]
      exact Submodule.mem_top
    · have h₁ := M.iSupIndep_weight.pairwiseDisjoint hy
      simp only [Function.onFun, hM, disjoint_top] at h₁
      rw [h₁, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact zero_mem _
  exact ⟨WeightRep.isoOfLinearEquiv e
    (fun i => by rw [E_eq_zero hM, E_eq_zero hN, LinearMap.comp_zero, LinearMap.zero_comp])
    (fun i => by rw [F_eq_zero hM, F_eq_zero hN, LinearMap.comp_zero, LinearMap.zero_comp])
    (h hM hN e.toLinearMap) (h hN hM e.symm.toLinearMap)⟩

variable (D k q) (hx : ∀ i, h i x = 0) (hy : ∀ i, h i y = 0)

/-- All vectors of the line have the weight `x`. -/
theorem weight_self : (WeightRep.characterLine D k q hx).weight x = ⊤ :=
  singleDegree_self k k x

/-- The element `K_μ` acts as `q ^ ⟨μ, x⟩`. -/
theorem K_apply (μ : X →+ ℤ) (v : (WeightRep.characterLine D k q hx).V) :
    (WeightRep.characterLine D k q hx).K μ v = ((q ^ μ x : kˣ) : k) • v :=
  (WeightRep.characterLine D k q hx).K_apply μ (by rw [weight_self]; exact Submodule.mem_top)

/-- A weight representation whose module is `k`, all of it of weight `x`, is isomorphic to the
line. -/
theorem nonempty_iso_characterLine {M : WeightRep D k q} (hM : M.weight x = ⊤) (e : M.V ≃ₗ[k] k) :
    Nonempty (M ≅ WeightRep.characterLine D k q hx) :=
  nonempty_iso hM (weight_self D k q hx) e

/-- The line of weight `0` is the trivial representation. -/
theorem characterLine_zero :
    WeightRep.characterLine D k q (x := 0) (fun i => map_zero (h i)) = WeightRep.trivial D k q :=
  rfl

/-- The tensor product of the lines of weights `x` and `y` is the line of weight `x + y`. -/
theorem nonempty_tensorObj_iso :
    Nonempty (WeightRep.tensorObj (WeightRep.characterLine D k q hx)
      (WeightRep.characterLine D k q hy) ≅
        WeightRep.characterLine D k q (x := x + y) fun i => by rw [map_add, hx, hy, add_zero]) := by
  refine nonempty_iso_characterLine D k q _ ?_ (TensorProduct.lid k k)
  refine top_unique fun t _ => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul v w =>
    exact Submodule.tmul_mem_tensorGrading (by rw [weight_self]; exact Submodule.mem_top)
      (by rw [weight_self]; exact Submodule.mem_top)
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)

end WeightRep

/-- Every integer is a character of the torus with the weights `ℤ`; the line of the character `3`
has the weight `3`. -/
theorem weight_three :
    (WeightRep.characterLine (C := WeightRep.noRoots) (α := fun i : Empty => (i.elim : ℤ))
      (h := fun i => i.elim) (fun i => i.elim) ℚ 1 (x := 3) fun i => i.elim).weight 3 = ⊤ :=
  weight_self _ _ _ _

/-- No nonzero representation of quantum `sl₂` has only vectors of the weight `1`, on which the
coroot is `1`. -/
theorem subsingleton_of_weight_one (M : WeightRep WeightRep.slTwo_pairing ℚ 1)
    (hM : M.weight 1 = ⊤) : Subsingleton M.V := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have h := M.lie_self () 1 v (by rw [hM]; exact Submodule.mem_top)
  rw [E_eq_zero hM, F_eq_zero hM] at h
  simpa using h.symm

/-! ### Representations of the integral form -/

section Lusztig

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ} {x y : Λ}

/-- If all vectors have degree `x`, then a nonzero multiple of a simple root moves them to `0`. -/
theorem weight_add_eq_bot {V : LusztigRep G k q} (hV : V.weight x = ⊤) (i : I) {r : ℤ}
    (hr : r ≠ 0) : V.weight (x + r • G.root i) = ⊥ := by
  have h : x + r • G.root i ≠ x := fun h => by
    have h₁ := congrArg (G.coroot i) (add_eq_left.1 h)
    rw [map_zsmul, G.coroot_root, map_zero, G.cartan.cartan_diag, smul_eq_mul] at h₁
    omega
  simpa only [Function.onFun, hV, disjoint_top] using V.iSupIndep_weight.pairwiseDisjoint h

/-- If all vectors have degree `x`, then the divided powers `E_i^(r)` with `r ≠ 0` act by zero. -/
theorem ρ_E {V : LusztigRep G k q} (hV : V.weight x = ⊤) (i : I) {r : ℕ} (hr : r ≠ 0) :
    V.ρ (RestrictedUq.E G.latticeDatum k q i r) = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := V.E_mem i r x v (by rw [hV]; exact Submodule.mem_top)
  rwa [← natCast_zsmul, weight_add_eq_bot hV i (by exact_mod_cast hr), Submodule.mem_bot] at h

/-- If all vectors have degree `x`, then the divided powers `F_i^(r)` with `r ≠ 0` act by zero. -/
theorem ρ_F {V : LusztigRep G k q} (hV : V.weight x = ⊤) (i : I) {r : ℕ} (hr : r ≠ 0) :
    V.ρ (RestrictedUq.F G.latticeDatum k q i r) = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := V.F_mem i r x v (by rw [hV]; exact Submodule.mem_top)
  rwa [sub_eq_add_neg, ← natCast_zsmul, ← neg_zsmul,
    weight_add_eq_bot hV i (by rw [neg_ne_zero]; exact_mod_cast hr), Submodule.mem_bot] at h

/-- Two objects with isomorphic modules are isomorphic if all of their vectors have the same
degree. -/
theorem nonempty_obj_iso {V W : LusztigRep G k q} (hV : V.weight x = ⊤) (hW : W.weight x = ⊤)
    (e : V.V ≃ₗ[k] W.V) : Nonempty (V ≅ W) := by
  have h {V W : LusztigRep G k q} (hV : V.weight x = ⊤) (hW : W.weight x = ⊤) (e : V.V →ₗ[k] W.V)
      (y : Λ) (v : V.V) (hv : v ∈ V.weight y) : e v ∈ W.weight y := by
    by_cases hy : y = x
    · rw [hy, hW]
      exact Submodule.mem_top
    · have h₁ := V.iSupIndep_weight.pairwiseDisjoint hy
      simp only [Function.onFun, hV, disjoint_top] at h₁
      rw [h₁, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact zero_mem _
  have h₂ : (e.conjAlgEquiv k).toAlgHom.comp V.ρ = W.ρ := by
    refine RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [RestrictedUq.E_zero, map_one, map_one]
      · rw [AlgHom.comp_apply, ρ_E hV i hn, ρ_E hW i hn, map_zero]
    · rcases eq_or_ne n 0 with rfl | hn
      · rw [RestrictedUq.F_zero, map_one, map_one]
      · rw [AlgHom.comp_apply, ρ_F hV i hn, ρ_F hW i hn, map_zero]
    · refine LinearMap.ext fun w => ?_
      rw [W.K_apply μ x w (by rw [hW]; exact Submodule.mem_top)]
      change e (V.ρ _ (e.symm w)) = _
      rw [V.K_apply μ x _ (by rw [hV]; exact Submodule.mem_top), map_smul, e.apply_symm_apply]
  refine ⟨LusztigRep.isoOfLinearEquiv e (fun a => LinearMap.ext fun v => ?_)
    (h hV hW e.toLinearMap) (h hW hV e.symm.toLinearMap)⟩
  rw [← h₂]
  change e (V.ρ a v) = e (V.ρ a (e.symm (e v)))
  rw [e.symm_apply_apply]

variable (G k q) (hx : ∀ i, G.coroot i x = 0) (hy : ∀ i, G.coroot i y = 0)

/-- All vectors of the line have the degree `x`. -/
theorem degree_self : (characterLine G k q hx).obj.weight x = ⊤ :=
  singleDegree_self k k x

/-- The element `K_μ` acts as `q ^ ⟨x, μ⟩`. -/
theorem ρ_K (μ : Λ →+ ℤ) (v : (characterLine G k q hx).obj.V) :
    (characterLine G k q hx).obj.ρ (RestrictedUq.K G.latticeDatum k q μ) v =
      ((q ^ μ x : kˣ) : k) • v :=
  (characterLine G k q hx).obj.K_apply μ x v (by rw [degree_self]; exact Submodule.mem_top)

/-- An object whose module is `k`, all of it of degree `x`, is isomorphic to the line. -/
theorem nonempty_iso_obj {V : LusztigRep G k q} (hV : V.weight x = ⊤) (e : V.V ≃ₗ[k] k) :
    Nonempty (V ≅ (characterLine G k q hx).obj) :=
  nonempty_obj_iso hV (degree_self G k q hx) e

/-- The line of weight `0` is the trivial object. -/
theorem nonempty_trivial_iso : Nonempty (LusztigRep.trivial G k q ≅
    (characterLine G k q (x := 0) fun i => map_zero (G.coroot i)).obj) :=
  nonempty_iso_obj G k q _ (singleDegree_self k k 0) (.refl k k)

/-- The tensor product of the lines of weights `x` and `y` is the line of weight `x + y`. -/
theorem nonempty_tensor_iso :
    Nonempty (LusztigRep.tensorObj (characterLine G k q hx).obj (characterLine G k q hy).obj ≅
      (characterLine G k q (x := x + y) fun i => by rw [map_add, hx, hy, add_zero]).obj) := by
  refine nonempty_iso_obj G k q _ ?_ (TensorProduct.lid k k)
  refine top_unique fun t _ => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul v w =>
    exact Submodule.tmul_mem_tensorGrading (by rw [degree_self]; exact Submodule.mem_top)
      (by rw [degree_self]; exact Submodule.mem_top)
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)

end Lusztig

/-- The determinant of `GL₂` is the line of the weight `(1, 1)`. -/
theorem degree_det :
    (characterLine ReductiveDatum.gl2 ℚ 1 (x := (1, 1)) (by decide)).obj.weight (1, 1) = ⊤ :=
  degree_self _ _ _ _

/-- No nonzero object for `GL₂` has only vectors of the degree `(1, 0)`, on which the coroot is
`1`. -/
theorem subsingleton_of_degree (V : LusztigRep ReductiveDatum.gl2 ℚ 1)
    (hV : V.weight (1, 0) = ⊤) : Subsingleton V.V := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  have h := V.kBinomial_apply 0 0 1 (1, 0) v (by rw [hV]; exact Submodule.mem_top)
  rw [← RestrictedUq.E_mul_F_sub, map_sub, map_mul, map_mul, ρ_E hV 0 one_ne_zero, zero_mul,
    mul_zero, sub_zero, LinearMap.zero_apply] at h
  have h₁ : ReductiveDatum.gl2.coroot 0 (1, 0) + 0 = 1 := by decide
  simpa [h₁, qBinomialInt] using h.symm

end Published3.QuantumGroup.CharacterLineSanity
