import Canon.RingTheory.Sl2VerlindeRing
import Canon.RingTheory.ZPlusRing
import Canon.Lemmas.RingTheory.ChebyshevQuotient
import Canon.Lemmas.RingTheory.TruncatedClebschGordan
import Canon.Lemmas.ZPlusRing.Basic

/-!
# Tests for the Verlinde ring of `sl₂`
-/

namespace IsSl2VerlindeRing

open Module Polynomial

variable {k : ℕ} {A : Type*} [Ring A] {V : Basis (Fin (k + 1)) ℤ A}
  {dual : Fin (k + 1) → Fin (k + 1)}

/-- The fusion rules of `SU(2)` at level `k`: in a Verlinde ring `V i * V j` is the sum of the
`V m` with `|i - j| ≤ m ≤ min (i + j) (2 k - i - j)` and `m ≡ i + j` modulo `2`, each once. -/
theorem basis_mul_eq_sum_filter (h : IsSl2VerlindeRing k V dual) (i j : Fin (k + 1)) :
    V i * V j = ∑ m ∈ Finset.univ.filter fun m : Fin (k + 1) =>
      (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧ (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧
        (i : ℕ) + (j : ℕ) + (m : ℕ) ≤ 2 * k ∧ Even ((i : ℕ) + (j : ℕ) + (m : ℕ)), V m := by
  rw [h.2.2 i j, TruncatedClebschGordan.sum_Icc_eq_sum_filter]

/-- The structure constants of a Verlinde ring are the fusion coefficients of `SU(2)` at level
`k`: the coefficient of `V m` in `V i * V j` is `1` when `|i - j| ≤ m ≤ min (i + j) (2 k - i - j)`
and `m ≡ i + j` modulo `2`, and `0` otherwise. -/
theorem repr_basis_mul (h : IsSl2VerlindeRing k V dual) (i j m : Fin (k + 1)) :
    V.repr (V i * V j) m = if (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧
      (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) + (m : ℕ) ≤ 2 * k ∧
      Even ((i : ℕ) + (j : ℕ) + (m : ℕ)) then 1 else 0 := by
  classical
  rw [h.basis_mul_eq_sum_filter, map_sum, Finsupp.finsetSum_apply]
  simp only [Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' _ m fun _ => (1 : ℤ)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A ring with a basis is the Verlinde ring of level `k` exactly when its identity is `V 0`,
its duality is the identity and its structure constants are the fusion coefficients of `SU(2)`
at level `k`. -/
theorem iff_repr : IsSl2VerlindeRing k V dual ↔ V 0 = 1 ∧ (∀ i, dual i = i) ∧
    ∀ i j m : Fin (k + 1), V.repr (V i * V j) m =
      if (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧
        (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧ (i : ℕ) + (j : ℕ) + (m : ℕ) ≤ 2 * k ∧
        Even ((i : ℕ) + (j : ℕ) + (m : ℕ)) then 1 else 0 := by
  exact ⟨fun h => ⟨h.1, h.2.1, h.repr_basis_mul⟩,
    fun h => ⟨h.1, h.2.1, TruncatedClebschGordan.basis_mul_eq_sum_Icc V h.2.2⟩⟩

/-- Basis elements of a Verlinde ring commute. -/
theorem basis_mul_comm (h : IsSl2VerlindeRing k V dual) (i j : Fin (k + 1)) :
    V i * V j = V j * V i := by
  rw [h.basis_mul_eq_sum_filter i j, h.basis_mul_eq_sum_filter j i]
  refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
  rw [Nat.add_comm (i : ℕ) (j : ℕ)]
  tauto

/-- A Verlinde ring is commutative. -/
theorem mul_comm (h : IsSl2VerlindeRing k V dual) (x y : A) : x * y = y * x := by
  have key : LinearMap.mul ℤ A = (LinearMap.mul ℤ A).flip :=
    V.ext fun i => V.ext fun j => by simpa using h.basis_mul_comm i j
  simpa using congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] A => F x y) key

/-- Frobenius reciprocity: the coefficient of `V m` in `V i * V j` is the coefficient of `V j`
in `V i * V m`. -/
theorem repr_basis_mul_rotate (h : IsSl2VerlindeRing k V dual) (i j m : Fin (k + 1)) :
    V.repr (V i * V j) m = V.repr (V i * V m) j := by
  rw [h.repr_basis_mul, h.repr_basis_mul]
  refine if_congr ?_ rfl rfl
  rw [show (i : ℕ) + (j : ℕ) + (m : ℕ) = (i : ℕ) + (m : ℕ) + (j : ℕ) by omega]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅⟩ <;> exact ⟨by omega, by omega, by omega, h₄, h₅⟩

/-- The coefficient of the identity `V 0` in `V i * V j` is `1` when `i = j` and `0` otherwise:
every basis element is its own dual. -/
theorem repr_basis_mul_zero (h : IsSl2VerlindeRing k V dual) (i j : Fin (k + 1)) :
    V.repr (V i * V j) 0 = if i = j then 1 else 0 := by
  rw [h.repr_basis_mul]
  refine if_congr ⟨fun ⟨h₁, h₂, _⟩ => Fin.ext ?_, ?_⟩ rfl rfl
  · simp only [Fin.val_zero] at h₁ h₂
    omega
  · rintro rfl
    have := i.2
    simp only [Fin.val_zero]
    exact ⟨by omega, by omega, by omega, by omega, ⟨(i : ℕ), by omega⟩⟩

/-- The top basis element is a simple current: `V k * V i = V (k - i)`. -/
theorem basis_last_mul (h : IsSl2VerlindeRing k V dual) (i : Fin (k + 1)) :
    V (Fin.last k) * V i = V (Fin.rev i) := by
  have hi := i.2
  rw [h.basis_mul_eq_sum_filter, ← Finset.sum_singleton V (Fin.rev i)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  have hm := m.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_last, Fin.val_rev, Nat.even_iff]
  omega

/-- The top basis element of a Verlinde ring squares to the identity. -/
theorem basis_last_mul_last (h : IsSl2VerlindeRing k V dual) :
    V (Fin.last k) * V (Fin.last k) = 1 := by
  rw [h.basis_last_mul, Fin.rev_last, h.1]

/-- Multiplication by the fundamental element `V 1`: `V 1 * V i = V (i - 1) + V (i + 1)` for
`0 < i < k`. -/
theorem basis_one_mul (h : IsSl2VerlindeRing k V dual) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i < k) :
    V ⟨1, by omega⟩ * V ⟨i, by omega⟩ = V ⟨i - 1, by omega⟩ + V ⟨i + 1, by omega⟩ := by
  rw [h.basis_mul_eq_sum_filter,
    ← Finset.sum_pair (f := V) (a := ⟨i - 1, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (by simp only [ne_eq, Fin.mk.injEq]; omega)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  have hm := m.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Nat.even_iff]
  omega

/-- At the top the rule is cut off: `V 1 * V k = V (k - 1)`, without a term `V (k + 1)`. -/
theorem basis_one_mul_last (h : IsSl2VerlindeRing k V dual) (hk : 1 ≤ k) :
    V ⟨1, by omega⟩ * V (Fin.last k) = V ⟨k - 1, by omega⟩ := by
  rw [h.basis_mul_eq_sum_filter, ← Finset.sum_singleton V ⟨k - 1, by omega⟩]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  have hm := m.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_last, Nat.even_iff]
  omega

/-- The second description of the product: the coefficient of `V m` in `V i * V j` is the
multiplicity of `m` in the Clebsch–Gordan rule without cut-off minus the multiplicity of its
mirror image `2 (k + 1) - m`.  The terms `V n` with `n > k` are dropped, and with each of them
the term at the mirror image of `n`. -/
theorem repr_basis_mul_eq_sub (h : IsSl2VerlindeRing k V dual) (i j m : Fin (k + 1)) :
    V.repr (V i * V j) m =
      (if (i : ℕ) ≤ (j : ℕ) + (m : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + (m : ℕ) ∧ (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧
          Even ((i : ℕ) + (j : ℕ) + (m : ℕ)) then (1 : ℤ) else 0) -
        if (i : ℕ) ≤ (j : ℕ) + (2 * (k + 1) - (m : ℕ)) ∧
          (j : ℕ) ≤ (i : ℕ) + (2 * (k + 1) - (m : ℕ)) ∧
          2 * (k + 1) - (m : ℕ) ≤ (i : ℕ) + (j : ℕ) ∧
          Even ((i : ℕ) + (j : ℕ) + (2 * (k + 1) - (m : ℕ))) then (1 : ℤ) else 0 := by
  have hi := i.2
  have hj := j.2
  have hm := m.2
  rw [h.repr_basis_mul]
  simp only [Nat.even_iff]
  split_ifs <;> first | rfl | omega

/-- A Verlinde ring is a unital `ℤ₊`-ring: its structure constants are `0` or `1`, and its
identity is a basis element. -/
theorem isUnitalZPlusRing (h : IsSl2VerlindeRing k V dual) : IsUnitalZPlusRing V :=
  ⟨fun i j m => by rw [h.repr_basis_mul]; split_ifs <;> norm_num, 0, h.1⟩

/-- In a Verlinde ring the map `τ` of a `ℤ₊`-ring takes the coordinate at the identity `V 0`. -/
theorem tau_eq_repr_zero (h : IsSl2VerlindeRing k V dual) (x : A) :
    ZPlusRingB.tau V x = V.repr x 0 := by
  classical
  have key : V.constr ℤ ((ZPlusRingB.unitIndices V).indicator fun _ => (1 : ℤ)) =
      (Finsupp.lapply 0 : (Fin (k + 1) →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ V.repr.toLinearMap := by
    refine V.ext fun m => ?_
    rw [Basis.constr_basis, Set.indicator_apply]
    simp only [ZPlusRingB.unitIndices, Set.mem_ofPred_eq, ← h.1, Basis.repr_self,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hm : m = 0 <;> simp [hm, eq_comm]
  rw [ZPlusRingB.tau_apply, key]
  rfl

/-- A Verlinde ring is a fusion ring, and the identity map of the index set is its involution:
formula (3.2) holds with `i* = i`. -/
theorem isFusionRing (h : IsSl2VerlindeRing k V dual) : IsFusionRing V := by
  refine ⟨⟨⟨h.isUnitalZPlusRing.1, fun i => ?_⟩, id, fun _ => rfl, fun x y => ?_,
    fun j => ?_, fun i j hij => ?_⟩, ⟨0, h.1⟩, Finite.of_fintype _⟩
  · rw [← h.1, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  · have hid : V.constr ℤ (fun i => V (id i)) = LinearMap.id :=
      V.constr_self ℤ (LinearMap.id : A →ₗ[ℤ] A)
    rw [hid]
    exact h.mul_comm x y
  · rw [h.tau_eq_repr_zero, h.repr_basis_mul_zero]
    exact if_pos rfl
  · rw [h.tau_eq_repr_zero, h.repr_basis_mul_zero]
    exact if_neg hij

/-- The duality of a Verlinde ring is the involution of its based ring: a map `star` of the
index set with `τ (V (star j) * V j) = 1` for all `j`, as in formula (3.2), is the duality. -/
theorem dual_eq_of_tau (h : IsSl2VerlindeRing k V dual) {star : Fin (k + 1) → Fin (k + 1)}
    (hstar : ∀ j, ZPlusRingB.tau V (V (star j) * V j) = 1) : star = dual := by
  funext j
  have hj := hstar j
  rw [h.tau_eq_repr_zero, h.repr_basis_mul_zero] at hj
  rw [h.2.1 j]
  by_contra hne
  rw [if_neg hne] at hj
  exact zero_ne_one hj

/-- The Verlinde ring is determined by its level: two Verlinde rings of level `k` are isomorphic
by exactly one ring isomorphism that matches their bases. -/
theorem existsUnique_ringEquiv {B : Type*} [Ring B] {W : Basis (Fin (k + 1)) ℤ B}
    {dual' : Fin (k + 1) → Fin (k + 1)} (h : IsSl2VerlindeRing k V dual)
    (h' : IsSl2VerlindeRing k W dual') : ∃! e : A ≃+* B, ∀ i, e (V i) = W i := by
  have hVW : ∀ i, V.equiv W (Equiv.refl _) (V i) = W i := fun i => by simp
  have key : (LinearMap.mul ℤ A).compr₂ (V.equiv W (Equiv.refl _) : A →ₗ[ℤ] B) =
      ((LinearMap.mul ℤ B).comp (V.equiv W (Equiv.refl _) : A →ₗ[ℤ] B)).compl₂
        (V.equiv W (Equiv.refl _) : A →ₗ[ℤ] B) := by
    refine V.ext fun i => V.ext fun j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, hVW]
    rw [h.2.2 i j, h'.2.2 i j, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · exact hVW _
    · exact map_zero _
  have hmul : ∀ x y : A, V.equiv W (Equiv.refl _) (x * y) =
      V.equiv W (Equiv.refl _) x * V.equiv W (Equiv.refl _) y := fun x y => by
    simpa using congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] B => F x y) key
  refine ⟨{ (V.equiv W (Equiv.refl _)).toEquiv with
    map_mul' := hmul
    map_add' := (V.equiv W (Equiv.refl _)).map_add }, hVW, fun e he => ?_⟩
  have hlin : e.toAddMonoidHom.toIntLinearMap = (V.equiv W (Equiv.refl _) : A →ₗ[ℤ] B) :=
    V.ext fun i => by simpa using he i
  exact RingEquiv.ext fun x => congrArg (fun F : A →ₗ[ℤ] B => F x) hlin

/-- The elements `V j` with `j` even span a subring: the product of two of them is a sum of
elements `V m` with `m` even. -/
theorem basis_mul_mem_span_even (h : IsSl2VerlindeRing k V dual) {i j : Fin (k + 1)}
    (hi : Even (i : ℕ)) (hj : Even (j : ℕ)) :
    V i * V j ∈ Submodule.span ℤ (V '' {m | Even (m : ℕ)}) := by
  rw [h.basis_mul_eq_sum_filter]
  refine Submodule.sum_mem _ fun m hm => Submodule.subset_span ⟨m, ?_, rfl⟩
  obtain ⟨-, -, -, -, -, hpar⟩ := Finset.mem_filter.1 hm
  rw [Set.mem_ofPred_eq, Nat.even_iff]
  rw [Nat.even_iff] at hi hj hpar
  omega

/-- The Verlinde ring of every level exists: the classes of the Chebyshev polynomials
`S_0, …, S_k` in the quotient of `ℤ[X]` by `S_{k+1}` are a basis, and with it the quotient is the
Verlinde ring of level `k`. -/
theorem exists_basis_adjoinRoot (k : ℕ) :
    ∃ V : Basis (Fin (k + 1)) ℤ (AdjoinRoot (Chebyshev.S ℤ ((k : ℤ) + 1))),
      (∀ i, V i = AdjoinRoot.mk _ (Chebyshev.S ℤ ((i : ℕ) : ℤ))) ∧ IsSl2VerlindeRing k V id := by
  obtain ⟨V, hV⟩ := Chebyshev.exists_basis_mk_S k
  refine ⟨V, hV, ?_, fun _ => rfl, fun i j => ?_⟩
  · rw [hV]
    simp
  · have hi := i.2
    have hj := j.2
    rw [hV, hV, Chebyshev.mk_S_mul_mk_S k (by omega) (by omega)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_Icc.1 hl
    rw [dif_pos (by omega), hV]

/-- In a Verlinde ring of level `k ≥ 1` the basis elements are the Chebyshev polynomials of the
fundamental element: `V i = S_i (V 1)`. -/
theorem basis_eq_aeval_S (h : IsSl2VerlindeRing k V dual) (hk : 1 ≤ k) (i : Fin (k + 1)) :
    V i = Polynomial.aeval (V ⟨1, by omega⟩) (Chebyshev.S ℤ ((i : ℕ) : ℤ)) := by
  obtain ⟨n, hn⟩ := i
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn, ih with
    | 0, _, _ => simpa using h.1
    | 1, _, _ => simp
    | n + 2, hn, ih =>
      have h₁ := ih (n + 1) (by omega) (by omega)
      have h₀ := ih n (by omega) (by omega)
      have hmul := h.basis_one_mul (i := n + 1) (by omega) (by omega)
      have hS : Chebyshev.S ℤ ((n + 2 : ℕ) : ℤ) =
          X * Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ) - Chebyshev.S ℤ (n : ℤ) := by
        push_cast
        exact Chebyshev.S_add_two ℤ n
      simp only [hS, map_sub, map_mul, aeval_X, ← h₁, ← h₀, hmul]
      simp

/-- In a Verlinde ring of level `k ≥ 1` the fundamental element is a root of `S_{k+1}`. -/
theorem aeval_S_level (h : IsSl2VerlindeRing k V dual) (hk : 1 ≤ k) :
    Polynomial.aeval (V ⟨1, by omega⟩) (Chebyshev.S ℤ ((k : ℤ) + 1)) = 0 := by
  have h₁ := h.basis_eq_aeval_S hk (Fin.last k)
  have h₀ := h.basis_eq_aeval_S hk ⟨k - 1, by omega⟩
  have hc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  simp only [Fin.val_last, hc] at h₁ h₀
  rw [Chebyshev.S_add_one, map_sub, map_mul, aeval_X, ← h₁, ← h₀, h.basis_one_mul_last hk,
    sub_self]

/-- The Verlinde ring of level `0` is the ring of integers with the basis `1`. -/
theorem level_zero_int : IsSl2VerlindeRing 0 (Basis.singleton (Fin 1) ℤ) id := by
  refine ⟨by simp, fun _ => rfl, fun i j => ?_⟩
  fin_cases i
  fin_cases j
  simp

/-- The Verlinde ring of level `1` is the group ring of the group with two elements, with its
basis of group elements. -/
theorem level_one_groupRing : IsSl2VerlindeRing 1
    ((MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ).reindex
      (Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv)) id := by
  rw [iff_repr]
  refine ⟨?_, fun _ => rfl, fun i j m => ?_⟩
  · rw [Basis.reindex_apply]
    exact MonoidAlgebra.basis_one
  · rw [Basis.repr_reindex_apply, Basis.reindex_apply, Basis.reindex_apply,
      MonoidAlgebra.basis_repr_mul]
    revert i j m
    decide

/-- The Verlinde ring of level `1` as a quadratic ring: `ℤ[ω]` with `ω² = 1` and the basis
`1, ω`. -/
theorem level_one_quadratic : IsSl2VerlindeRing 1 (QuadraticAlgebra.basis (1 : ℤ) 0) id := by
  rw [iff_repr]
  refine ⟨QuadraticAlgebra.basis_zero_eq_one 1 0, fun _ => rfl, fun i j m => ?_⟩
  rw [QuadraticAlgebra.basis_repr_mul]
  revert i j m
  decide

/-- The Verlinde ring of level `2` is the Ising fusion ring with basis `1, V, χ` (`χ² = 1`,
`χ V = V`, `V² = 1 + χ`): `V 1` is the element `V` and `V 2` is the element `χ`. -/
theorem level_two_ising :
    IsSl2VerlindeRing 2 (StructureConstants.ising.basis.reindex (Equiv.swap 1 2)) id := by
  rw [iff_repr]
  refine ⟨?_, fun _ => rfl, fun i j m => ?_⟩
  · rw [Basis.reindex_apply]
    exact StructureConstants.ising_basis_zero
  · rw [Basis.repr_reindex_apply, Basis.reindex_apply, Basis.reindex_apply,
      StructureConstants.repr_basis_mul_basis]
    revert i j m
    decide

/-- In a Verlinde ring of level `1` the element `V 1` squares to the identity. -/
theorem level_one_mul {B : Type*} [Ring B] {W : Basis (Fin (1 + 1)) ℤ B}
    {d : Fin (1 + 1) → Fin (1 + 1)} (h : IsSl2VerlindeRing 1 W d) : W 1 * W 1 = 1 :=
  h.basis_last_mul_last

/-- The products in a Verlinde ring of level `2` are those of the Ising fusion ring:
`V 1 * V 1 = 1 + V 2`, `V 1 * V 2 = V 1` and `V 2 * V 2 = 1`. -/
theorem level_two_mul {B : Type*} [Ring B] {W : Basis (Fin (2 + 1)) ℤ B}
    {d : Fin (2 + 1) → Fin (2 + 1)} (h : IsSl2VerlindeRing 2 W d) :
    W 1 * W 1 = 1 + W 2 ∧ W 1 * W 2 = W 1 ∧ W 2 * W 2 = 1 := by
  refine ⟨?_, ?_, h.basis_last_mul_last⟩
  · rw [h.basis_mul_eq_sum_filter, ← h.1, ← Finset.sum_pair (f := W) (a := 0) (b := 2) (by decide)]
    exact Finset.sum_congr (by decide) fun _ _ => rfl
  · rw [h.mul_comm]
    exact h.basis_last_mul 1

/-- In a Verlinde ring of level `3` the element `X = V 2` satisfies `X * X = 1 + X`, the relation
of the Yang–Lee fusion ring, and `V 3 * V 3 = 1`. -/
theorem level_three_mul {B : Type*} [Ring B] {W : Basis (Fin (3 + 1)) ℤ B}
    {d : Fin (3 + 1) → Fin (3 + 1)} (h : IsSl2VerlindeRing 3 W d) :
    W 2 * W 2 = 1 + W 2 ∧ W 3 * W 3 = 1 := by
  refine ⟨?_, h.basis_last_mul_last⟩
  rw [h.basis_mul_eq_sum_filter, ← h.1, ← Finset.sum_pair (f := W) (a := 0) (b := 2) (by decide)]
  exact Finset.sum_congr (by decide) fun _ _ => rfl

/-- The Clebsch–Gordan rule is cut off: at level `2` the product `V 2 * V 2` is `1`, without
the term `V 2` of the rule for `sl₂` and of level `3`. -/
theorem level_two_basis_two_mul_ne {B : Type*} [Ring B] {W : Basis (Fin (2 + 1)) ℤ B}
    {d : Fin (2 + 1) → Fin (2 + 1)} (h : IsSl2VerlindeRing 2 W d) : W 2 * W 2 ≠ 1 + W 2 := by
  rw [h.level_two_mul.2.2]
  intro h0
  exact W.ne_zero 2 (by simpa using h0.symm)

/-- The ring of dual numbers `ℤ[ε]`, `ε² = 0`, with the basis `1, ε` is not the Verlinde ring
of level `1`. -/
theorem not_level_one_dualNumber : ¬IsSl2VerlindeRing 1 (QuadraticAlgebra.basis (0 : ℤ) 0) id := by
  intro h
  have h1 := h.repr_basis_mul 1 1 0
  rw [QuadraticAlgebra.basis_repr_mul] at h1
  revert h1
  decide

/-- The Yang–Lee ring `ℤ[ω]`, `ω² = 1 + ω`, with the basis `1, ω` is not the Verlinde ring of
level `1`: the term `ω` of the square is cut off at level `1`. -/
theorem not_level_one_yangLee : ¬IsSl2VerlindeRing 1 (QuadraticAlgebra.basis (1 : ℤ) 1) id := by
  intro h
  have h1 := h.repr_basis_mul 1 1 1
  rw [QuadraticAlgebra.basis_repr_mul] at h1
  revert h1
  decide

/-- The duality of a Verlinde ring is not the exchange of `V 0` and `V 1`. -/
theorem not_level_one_swap :
    ¬IsSl2VerlindeRing 1 (QuadraticAlgebra.basis (1 : ℤ) 0) (Equiv.swap 0 1) := by
  intro h
  have h0 := h.2.1 0
  revert h0
  decide

/-- The duality of a Verlinde ring is not a constant map: the map that sends both basis
elements of the Verlinde ring of level `1` to `V 1` is not an involution of the basis. -/
theorem not_level_one_const :
    ¬IsSl2VerlindeRing 1 (QuadraticAlgebra.basis (1 : ℤ) 0) fun _ => 1 := by
  intro h
  have h0 := h.2.1 0
  revert h0
  decide

/-- The order of the basis matters: the Ising fusion ring with its basis in the order
`1, χ, V` is not the Verlinde ring of level `2`, because `χ * χ = 1` has no term `V`. -/
theorem not_level_two_ising_reordered :
    ¬IsSl2VerlindeRing 2 StructureConstants.ising.basis id := by
  intro h
  have h1 := h.repr_basis_mul 1 1 2
  rw [StructureConstants.repr_basis_mul_basis] at h1
  revert h1
  decide

/-- The representation ring of the symmetric group on three letters, with basis `1, V, χ`
(`V² = 1 + χ + V`), is not the Verlinde ring of level `2`. -/
theorem not_level_two_repS3 :
    ¬IsSl2VerlindeRing 2 (StructureConstants.repS3.basis.reindex (Equiv.swap 1 2)) id := by
  intro h
  have h1 := h.repr_basis_mul 1 1 1
  rw [Basis.repr_reindex_apply, Basis.reindex_apply,
    StructureConstants.repr_basis_mul_basis] at h1
  revert h1
  decide

end IsSl2VerlindeRing
