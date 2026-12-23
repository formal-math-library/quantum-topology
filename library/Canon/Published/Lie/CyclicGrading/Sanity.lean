import Canon.Published.Lie.CyclicGrading
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for gradings of a Lie algebra by the integers modulo `N`

* Over a field with a primitive `N`-th root of unity the gradings modulo `N` that are compatible
  with a bilinear form are the decompositions into eigenspaces of the automorphisms that preserve
  the form and whose `N`-th power is the identity.
* The Killing form is compatible with every grading.
* The square matrices are graded by the distance from the diagonal modulo `N`.
* Two families of subspaces that are not gradings: one violates the condition on the bracket, the
  other one the condition on the bilinear form.
-/

namespace Published.Lie

namespace CyclicGradingSanity

open DirectSum Module

section Field

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ}

/-- The powers of a root of unity add up along the residues. -/
theorem pow_val_add [NeZero N] {ζ : K} (hζ : ζ ^ N = 1) (i j : ZMod N) :
    ζ ^ (i + j).val = ζ ^ i.val * ζ ^ j.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ]

/-- Different residues give different powers of a primitive root of unity. -/
theorem pow_val_injective [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective fun j : ZMod N => ζ ^ j.val := fun i j h =>
  ZMod.val_injective N (hζ.pow_inj i.val_lt j.val_lt h)

/-- Property. The eigenspaces of an automorphism that preserves `B` and whose `N`-th power is the
identity form a grading modulo `N` that is compatible with `B`. -/
theorem isCyclicGrading_eigenspace [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (B : LinearMap.BilinForm K L) (σ : L ≃ₗ⁅K⁆ L) (hσ : ∀ x, σ^[N] x = x)
    (hB : ∀ x y, B (σ x) (σ y) = B x y) :
    IsCyclicGrading B fun j : ZMod N => End.eigenspace (σ : L →ₗ[K] L) (ζ ^ j.val) := by
  have hinj := pow_val_injective hζ
  have hmem : ∀ {x : L} {j : ZMod N},
      x ∈ End.eigenspace (σ : L →ₗ[K] L) (ζ ^ j.val) ↔ σ x = ζ ^ j.val • x :=
    End.mem_eigenspace_iff
  have hsup : ⨆ j : ZMod N, End.eigenspace (σ : L →ₗ[K] L) (ζ ^ j.val) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : NeZero ((N : ℕ) : K) := hζ.neZero'
    -- the projections to the eigenspaces
    let p (j : ZMod N) : L := ∑ k : ZMod N, ζ ^ (-j * k).val • σ^[k.val] x
    have hp (j : ZMod N) : σ (p j) = ζ ^ j.val • p j := by
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k + 1).val = (k.val + 1) % N := by
        rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      have hk' : σ^[(k + 1).val] x = σ (σ^[k.val] x) := by
        rw [hk, (show Function.IsPeriodicPt σ N x from hσ x).iterate_mod_apply,
          Function.iterate_succ_apply']
      rw [Equiv.coe_addRight, hk', map_smul, smul_smul, ← pow_val_add hζ.pow_eq_one]
      congr 3
      ring
    have hs : ∑ j, p j = (N : K) • x := by
      rw [Finset.sum_comm, Finset.sum_eq_single 0]
      · simp [Nat.cast_smul_eq_nsmul]
      · intro k _ hk
        rw [← Finset.sum_smul]
        suffices h : ∑ j : ZMod N, ζ ^ (-j * k).val = 0 by rw [h, zero_smul]
        have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => ζ ^ (-j * k).val
        have h' (j : ZMod N) : ζ ^ (-(j + 1) * k).val = ζ ^ (-k).val * ζ ^ (-j * k).val := by
          rw [← pow_val_add hζ.pow_eq_one]
          congr 2
          ring
        simp only [Equiv.coe_addRight, h', ← Finset.mul_sum] at h
        by_contra h0
        exact hk (neg_eq_zero.1 (hinj (by simpa using (mul_eq_right₀ h0).1 h)))
      · simp
    have h : x = (N : K)⁻¹ • ∑ j, p j := by
      rw [hs, inv_smul_smul₀ (NeZero.ne _)]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem j (hmem.2 (hp j)))
  refine ⟨⟨?_⟩, fun i j hij x hx y hy => ?_⟩
  · have hi := isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((End.eigenspaces_iSupIndep (σ : L →ₗ[K] L)).comp hinj) hsup
    exact { hi.chooseDecomposition with
      bracket_mem := fun i j x y hx hy => hmem.2 (by
        rw [LieEquiv.map_lie, hmem.1 hx, hmem.1 hy, smul_lie, lie_smul, smul_smul,
          pow_val_add hζ.pow_eq_one]) }
  · have h := hB x y
    rw [hmem.1 hx, hmem.1 hy, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm,
      ← pow_val_add hζ.pow_eq_one] at h
    by_contra h0
    exact hij (hinj (by simpa using (mul_eq_right₀ h0).1 h))

/-- Property. Every grading modulo `N` that is compatible with `B` is the decomposition into
eigenspaces of such an automorphism. -/
theorem exists_automorphism [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {B : LinearMap.BilinForm K L} {𝓛 : ZMod N → Submodule K L} (h : IsCyclicGrading B 𝓛) :
    ∃ σ : L ≃ₗ⁅K⁆ L, (∀ x, σ^[N] x = x) ∧ (∀ x y, B (σ x) (σ y) = B x y) ∧
      ∀ j, 𝓛 j = End.eigenspace (σ : L →ₗ[K] L) (ζ ^ j.val) := by
  obtain ⟨⟨_⟩, hB⟩ := h
  let f (c : K) : L →ₗ[K] L :=
    toModule K (ZMod N) L (fun j => c ^ j.val • (𝓛 j).subtype) ∘ₗ
      (decomposeLinearEquiv 𝓛).toLinearMap
  have hf (c : K) {j : ZMod N} (x : 𝓛 j) : f c x = c ^ j.val • (x : L) := by
    simp [f]
  have hmul (c d : K) (x : L) : f c (f d x) = f (c * d) x := by
    induction x using Decomposition.inductionOn 𝓛 with
    | zero => simp
    | homogeneous x => rw [hf, hf, map_smul, hf, smul_smul, mul_comm c, mul_pow]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hone (x : L) : f 1 x = x := by
    induction x using Decomposition.inductionOn 𝓛 with
    | zero => simp
    | homogeneous x => rw [hf, one_pow, one_smul]
    | add x y hx hy => rw [map_add, hx, hy]
  have hlie (x y : L) : f ζ ⁅x, y⁆ = ⁅f ζ x, f ζ y⁆ := by
    induction x using Decomposition.inductionOn 𝓛 with
    | zero => simp
    | add x x' hx hx' => rw [add_lie, map_add, map_add, add_lie, hx, hx']
    | @homogeneous i x =>
      induction y using Decomposition.inductionOn 𝓛 with
      | zero => simp
      | add y y' hy hy' => rw [lie_add, map_add, map_add, lie_add, hy, hy']
      | @homogeneous j y =>
        rw [hf, hf, smul_lie, lie_smul, smul_smul, ← pow_val_add hζ.pow_eq_one]
        exact hf ζ ⟨_, SetLike.GradedBracket.bracket_mem x.2 y.2⟩
  have hd (x : L) (i : ZMod N) :
      (decompose 𝓛 (f ζ x) i : L) = ζ ^ i.val • (decompose 𝓛 x i : L) := by
    induction x using Decomposition.inductionOn 𝓛 with
    | zero => simp
    | add x y hx hy => simp [decompose_add, hx, hy]
    | @homogeneous k x =>
      rw [hf, decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      obtain rfl | h := eq_or_ne k i
      · rfl
      · rw [decompose_of_mem_ne 𝓛 x.2 h, smul_zero, smul_zero]
  have h0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne N)
  let σ : L ≃ₗ⁅K⁆ L :=
    { f ζ with
      map_lie' := hlie _ _
      invFun := f ζ⁻¹
      left_inv := fun x => (hmul _ _ x).trans (by rw [inv_mul_cancel₀ h0, hone])
      right_inv := fun x => (hmul _ _ x).trans (by rw [mul_inv_cancel₀ h0, hone]) }
  have hσ (x : L) : σ x = f ζ x := rfl
  refine ⟨σ, fun x => ?_, fun x y => ?_, fun j => le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · have h (n : ℕ) : σ^[n] x = f (ζ ^ n) x := by
      induction n with
      | zero => rw [pow_zero, hone, Function.iterate_zero_apply]
      | succ n ih => rw [Function.iterate_succ_apply', ih, hσ, hmul, ← pow_succ']
    rw [h, hζ.pow_eq_one, hone]
  · rw [hσ, hσ]
    induction x using Decomposition.inductionOn 𝓛 with
    | zero => simp
    | add x x' hx hx' =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
    | @homogeneous i x =>
      induction y using Decomposition.inductionOn 𝓛 with
      | zero => simp
      | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
      | @homogeneous j y =>
        rw [hf, hf, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm,
          ← pow_val_add hζ.pow_eq_one]
        obtain h | h := eq_or_ne (i + j) 0
        · simp [h]
        · rw [hB h x x.2 y y.2, smul_zero]
  · exact End.mem_eigenspace_iff.2 (hf ζ ⟨x, hx⟩)
  · have h (i : ZMod N) :
        ζ ^ i.val • (decompose 𝓛 x i : L) = ζ ^ j.val • (decompose 𝓛 x i : L) := by
      rw [← hd, ← hσ, show σ x = ζ ^ j.val • x from End.mem_eigenspace_iff.1 hx, decompose_smul,
        DirectSum.smul_apply, Submodule.coe_smul]
    classical
    rw [← sum_support_decompose 𝓛 x]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : (decompose 𝓛 x i : L) ≠ 0 := by simpa using hi
    rw [← pow_val_injective hζ (smul_left_injective K hi' (h i))]
    exact SetLike.coe_mem _

/-- Property. The Killing form of a finite-dimensional Lie algebra is compatible with every grading
modulo `N`. -/
theorem isCyclicGrading_killingForm [FiniteDimensional K L] (𝓛 : ZMod N → Submodule K L)
    [GradedLieAlgebra 𝓛] : IsCyclicGrading (killingForm K L) 𝓛 := by
  refine ⟨⟨inferInstance⟩, fun i j hij x hx y hy => ?_⟩
  rw [killingForm_apply_apply]
  refine LinearMap.trace_eq_zero_of_mapsTo_ne (Decomposition.isInternal 𝓛)
    (fun k => i + (j + k)) (fun k h => hij ?_) fun k z hz => ?_
  · rwa [← add_assoc, add_eq_right] at h
  · exact SetLike.GradedBracket.bracket_mem hx (SetLike.GradedBracket.bracket_mem hy hz)

end Field

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Example. The square matrices of a given size are graded by the distance from the diagonal,
taken modulo `N`, and the trace form is compatible with this grading. -/
theorem exists_isCyclicGrading_matrix (n N : ℕ) :
    ∃ 𝓛 : ZMod N → Submodule ℚ (Matrix (Fin n) (Fin n) ℚ),
      IsCyclicGrading (K := ℚ) (L := Matrix (Fin n) (Fin n) ℚ)
        ((LinearMap.mul ℚ _).compr₂ (Matrix.traceLinearMap (Fin n) ℚ ℚ)) 𝓛 ∧
      ∀ i j : Fin n, Matrix.single i j 1 ∈ 𝓛 ((j : ℕ) - (i : ℕ)) := by
  let p (s : Set (ZMod N)) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
    { carrier := {x | ∀ i j : Fin n, ((j : ℕ) - (i : ℕ) : ZMod N) ∉ s → x i j = 0}
      add_mem' := fun hx hy i j h => by rw [Matrix.add_apply, hx i j h, hy i j h, add_zero]
      zero_mem' := fun i j _ => rfl
      smul_mem' := fun c x hx i j h => by rw [Matrix.smul_apply, hx i j h, smul_zero] }
  have hs (i j : Fin n) : Matrix.single i j (1 : ℚ) ∈ p {((j : ℕ) - (i : ℕ) : ZMod N)} := by
    intro k l h
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩
    exact h rfl
  have hmul {a b : ZMod N} {x y : Matrix (Fin n) (Fin n) ℚ} (hx : x ∈ p {a}) (hy : y ∈ p {b}) :
      x * y ∈ p {a + b} := by
    intro i j h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ha : ((k : ℕ) - (i : ℕ) : ZMod N) = a
    · rw [hy k j fun hb => h ?_, mul_zero]
      rw [Set.mem_singleton_iff] at hb ⊢
      rw [← ha, ← hb]
      ring
    · rw [hx i k ha, zero_mul]
  refine ⟨fun d => p {d}, ⟨⟨?_⟩, fun a b hab x hx y hy => ?_⟩, hs⟩
  · have hi : IsInternal fun d => p {d} := by
      refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) ?_
      · rw [Submodule.disjoint_def]
        intro x hx hx'
        have h : ⨆ e, ⨆ (_ : e ≠ d), p {e} ≤ p {d}ᶜ := iSup₂_le fun e he y hy i j h =>
          hy i j fun h' => h (by rw [Set.mem_singleton_iff.1 h']; exact he)
        ext i j
        by_cases hd : ((j : ℕ) - (i : ℕ) : ZMod N) ∈ ({d} : Set (ZMod N))
        · exact h hx' i j (not_not.2 hd)
        · exact hx i j hd
      · rw [eq_top_iff]
        intro x _
        rw [Matrix.matrix_eq_sum_single x]
        refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.mem_iSup_of_mem ((j : ℕ) - (i : ℕ)) ?_
        simpa using Submodule.smul_mem _ (x i j) (hs i j)
    exact { hi.chooseDecomposition with
      bracket_mem := fun a b x y hx hy => by
        rw [Ring.lie_def]
        exact Submodule.sub_mem _ (hmul hx hy) (by rw [add_comm]; exact hmul hy hx) }
  · change Matrix.trace (x * y) = 0
    refine Finset.sum_eq_zero fun i _ => hmul hx hy i i fun h => hab ?_
    rw [sub_self, Set.mem_singleton_iff] at h
    exact h.symm

/-- Non-example. The matrices of size two cannot all have degree one modulo two: the commutator of
two of them would have degree zero. -/
theorem not_isCyclicGrading_matrix :
    ¬ IsCyclicGrading (N := 2) (K := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ) 0
      fun d => if d = 1 then ⊤ else ⊥ := by
  rintro ⟨⟨h⟩, -⟩
  have h := h.bracket_mem (i := 1) (j := 1) (gi := !![0, 1; 0, 0]) (gj := !![0, 0; 1, 0])
    (by rw [if_pos rfl]; trivial) (by rw [if_pos rfl]; trivial)
  rw [if_neg (by decide), Submodule.mem_bot, Ring.lie_def] at h
  simpa using congrFun (congrFun h 0) 0

/-- Non-example. If the one-dimensional Lie algebra has degree one modulo three, then no nonzero
bilinear form is compatible with the grading. -/
theorem not_isCyclicGrading_mul :
    ¬ IsCyclicGrading (N := 3) (LinearMap.mul ℚ ℚ) fun d => if d = 1 then ⊤ else ⊥ := by
  intro h
  have h := h.orthogonal (i := 1) (j := 1) (by decide) 1 (by simp) 1 (by simp)
  simp at h

end CyclicGradingSanity

end Published.Lie
