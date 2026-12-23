/-
Tests of the components of the quasi-R-matrix on weight representations.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.WeightRepAction
import Canon.Published3.QuantumGroup.WeightRepQuasiR
import Canon.Published3.QuantumGroup.WordPairing.Sanity
import Canon.QuantumGroup.QNumber.Sanity

/-!
# The components of the quasi-R-matrix, tested

* The component of degree `0` is the identity, that of a multiple `n α_i` of a simple root is
  `(-1) ^ n q_i ^ (-n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]! F_i ^ n ⊗ E_i ^ n`, and that of a sum
  `α_i + α_j` of two different roots has four terms.
* In finite type the component acts as that of the quasi-R-matrix in the tensor square of the
  quantum group. So it does not depend on the canonical series.
* Only finitely many components act on a tensor, if `E`-products of great length kill the vectors of
  the second representation.
* On the square of the vector representation of quantum `sl₂`.
-/

namespace Published3.QuantumGroup.WeightRepQuasiRSanity

open _root_.QuantumGroup WeightRep TensorProduct

universe u

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j}

section Ring

variable {k : Type u} [CommRing k] {q : kˣ}
  (θ : {θ : List I → List I → k // IsCanonicalSeries q C θ}) (M N : WeightRep D k q)

open Classical in
/-- The component of degree `β` on a tensor of two vectors. -/
theorem quasiPart_tmul (β : Multiset I) (v : M.V) (w : N.V) :
    quasiPart θ M N β (v ⊗ₜ w) = ∑ a ∈ β.lists.toFinset, ∑ b ∈ β.lists.toFinset,
      θ.1 a b • ((a.map M.F).prod v ⊗ₜ[k] (b.map N.E).prod w) := by
  simp only [quasiPart, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]

/-- The component of degree `0` is the identity. -/
theorem quasiPart_zero : quasiPart θ M N 0 = 1 := by
  have h0 : (0 : Multiset I).lists = {[]} := by
    rw [← Multiset.coe_nil, Multiset.lists_coe, List.permutations_nil]
    rfl
  have h1 : θ.1 [] [] = 1 := WordPairingSanity.apply_nil_nil θ.2
  simp [quasiPart, h0, h1]

/-- The component of degree `n α_i` is a multiple of `F_i ^ n ⊗ E_i ^ n`. -/
theorem quasiPart_replicate (i : I) (n : ℕ) : quasiPart θ M N (Multiset.replicate n i) =
    θ.1 (List.replicate n i) (List.replicate n i) • TensorProduct.map (M.F i ^ n) (N.E i ^ n) := by
  classical
  have h1 : (Multiset.replicate n i).lists.toFinset = {List.replicate n i} := by
    ext a
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, Finset.mem_singleton,
      ← Multiset.coe_replicate]
    change ((List.replicate n i : List I) : Multiset I) = a ↔ _
    rw [Multiset.coe_eq_coe, List.perm_comm, List.perm_replicate]
  rw [quasiPart, h1, Finset.sum_singleton, Finset.sum_singleton, List.map_replicate,
    List.map_replicate, List.prod_replicate, List.prod_replicate]

/-- The component of degree `α_i + α_j`, for `i ≠ j`, has four terms. -/
theorem quasiPart_pair {i j : I} (hij : i ≠ j) (v : M.V) (w : N.V) :
    quasiPart θ M N {i, j} (v ⊗ₜ w) =
      θ.1 [i, j] [i, j] • (M.F i (M.F j v) ⊗ₜ[k] N.E i (N.E j w)) +
        θ.1 [i, j] [j, i] • (M.F i (M.F j v) ⊗ₜ[k] N.E j (N.E i w)) +
          (θ.1 [j, i] [i, j] • (M.F j (M.F i v) ⊗ₜ[k] N.E i (N.E j w)) +
            θ.1 [j, i] [j, i] • (M.F j (M.F i v) ⊗ₜ[k] N.E j (N.E i w))) := by
  classical
  have h1 : ({i, j} : Multiset I).lists.toFinset = {[i, j], [j, i]} := by
    ext a
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff, Finset.mem_insert, Finset.mem_singleton]
    change (([i, j] : List I) : Multiset I) = a ↔ _
    rw [Multiset.coe_eq_coe, List.pair_perm]
  have h2 : [i, j] ≠ [j, i] := fun e => hij (List.cons_eq_cons.1 e).1
  rw [quasiPart_tmul, h1, Finset.sum_pair h2, Finset.sum_pair h2, Finset.sum_pair h2]
  simp

variable {N} in
/-- If each vector of `N` is killed by all but finitely many products of the operators `E_i`, then
each tensor is killed by all but finitely many components, so that their sum is defined. -/
theorem finite_quasiPart (hN : ∀ w : N.V, {b : List I | (b.map N.E).prod w ≠ 0}.Finite)
    (t : M.V ⊗[k] N.V) : {β | quasiPart θ M N β t ≠ 0}.Finite := by
  classical
  induction t with
  | zero => simp
  | tmul v w =>
    refine ((hN w).image fun b : List I => (b : Multiset I)).subset fun β hβ => ?_
    by_contra h0
    refine hβ ?_
    rw [quasiPart_tmul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
    rw [Multiset.mem_toFinset, Multiset.mem_lists_iff] at hb
    have h1 : (b.map N.E).prod w = 0 := by
      by_contra h1
      exact h0 ⟨b, h1, hb.symm⟩
    rw [h1, tmul_zero, smul_zero]
  | add s t hs ht =>
    refine (hs.union ht).subset fun β hβ => ?_
    by_contra h0
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h0
    exact hβ (by rw [map_add, h0.1, h0.2, add_zero])

end Ring

section Field

variable {k : Type u} [Field k] {q : kˣ}

/-- The component acts as that of the quasi-R-matrix in the tensor square of the quantum group, in
finite type and for `q` not a root of unity. -/
theorem quasiPart_eq_action [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hq' : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)
    {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (hΘ : Uq.IsQuasiRMatrix k q C Θ) (θ : {θ : List I → List I → k // IsCanonicalSeries q C θ})
    (M N : WeightRep D k q) (x : List I) :
    quasiPart θ M N x = Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (M.action hq') (N.action hq')
        (Θ (x.map (RootDatum.rootLattice C).root).sum)) := by
  classical
  have hE : N.action hq' ∘ Uq.E k q (RootDatum.rootLattice C) = N.E := funext fun i => by
    simp [action]
  have hF : M.action hq' ∘ Uq.F k q (RootDatum.rootLattice C) = M.F := funext fun i => by
    simp [action]
  rw [WordPairingSanity.quasiRMatrix_apply hC hq hΘ θ.2, quasiPart, Multiset.lists_coe]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, map_list_prod, List.map_map, hE, hF]
  rfl

/-- In finite type, and for `q` not a root of unity, the component does not depend on the canonical
series. -/
theorem quasiPart_eq [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (θ θ' : {θ : List I → List I → k // IsCanonicalSeries q C θ}) (M N : WeightRep D k q)
    (β : Multiset I) : quasiPart θ M N β = quasiPart θ' M N β := by
  classical
  induction β using Quotient.inductionOn with | _ x
  have hq' (i : I) : (q ^ C.d i) ^ 2 ≠ 1 := by
    rw [← pow_mul]
    exact hq _ (mul_ne_zero (C.d_pos i).ne' two_ne_zero)
  have hΘ := Uq.isQuasiRMatrix_quasiFamily hC hq
  exact (quasiPart_eq_action hC hq hq' hΘ θ M N x).trans
    (quasiPart_eq_action hC hq hq' hΘ θ' M N x).symm

/-- The pairing of two powers of a letter, for `⟨F_i, E_i⟩ = 1`. -/
theorem wordPairing_replicate (q : kˣ) (i : I) (n : ℕ) :
    wordPairing q C 1 (List.replicate n i) (List.replicate n i) =
      ((q ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) * QuantumGroup.qFactorial (q ^ C.d i) n := by
  induction n with
  | zero => simp [WordPairingSanity.wordPairing_nil_nil, QuantumGroup.qFactorial]
  | succ n ih =>
    have h1 := zpow_mul_qInt_eq_geom_sum (q ^ C.d i) (n + 1)
    rw [Nat.cast_succ, add_sub_cancel_right, zpow_natCast, Units.val_pow_eq_pow_val] at h1
    rw [WordPairingSanity.wordPairing_replicate_succ, ih, qFactorial_succ, Nat.triangle_succ,
      pow_add]
    simp only [pow_mul, ← h1]
    push_cast
    ring

/-- The component of degree `n α_i` acts as
`(-1) ^ n q_i ^ (-n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]! F_i ^ n ⊗ E_i ^ n`. -/
theorem quasiPart_multiple (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (θ : {θ : List I → List I → k // IsCanonicalSeries q C θ}) (M N : WeightRep D k q) (i : I)
    (n : ℕ) : quasiPart θ M N (Multiset.replicate n i) =
      ((-1) ^ n * (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (n * (n - 1) / 2) *
        (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) ^ n /
          QuantumGroup.qFactorial (q ^ C.d i) n) •
          TensorProduct.map (M.F i ^ n) (N.E i ^ n) := by
  have hq' (n : ℕ) (hn : n ≠ 0) : (q ^ C.d i) ^ n ≠ 1 := by
    rw [← pow_mul]
    exact hq _ (mul_ne_zero (C.d_pos i).ne' hn)
  have h1 := WordPairingSanity.apply_replicate θ.2 i n
  have h2 := KBinomial.qFactorial_ne_zero hq' n
  have h3 : ((q ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) *
      (((q ^ C.d i)⁻¹ : kˣ) : k) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [wordPairing_replicate] at h1
  have h4 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) h2) h1
  rw [quasiPart_replicate]
  congr 1
  rw [eq_div_iff h2, mul_right_comm, ← mul_pow, neg_one_mul, neg_sub, ← h4]
  linear_combination -θ.1 (List.replicate n i) (List.replicate n i) *
    QuantumGroup.qFactorial (q ^ C.d i) n * h3

/-- On the square of the vector representation of quantum `sl₂`, where `F v₀ = v₁` and `E v₁ = v₀`,
the component of degree `α` sends `v₀ ⊗ v₁` to `-(q - q⁻¹) v₁ ⊗ v₀`. -/
theorem quasiPart_vectorRep (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (θ : {θ : List Unit → List Unit → k //
      IsCanonicalSeries q (CartanDatum.rankOne 1 Nat.one_pos) θ}) :
    quasiPart θ (vectorRep k q) (vectorRep k q) {()}
        ((![1, 0] : Fin 2 → k) ⊗ₜ[k] (![0, 1] : Fin 2 → k)) =
      -((q : k) - (q⁻¹ : kˣ)) • ((![0, 1] : Fin 2 → k) ⊗ₜ[k] (![1, 0] : Fin 2 → k)) := by
  have hd : (CartanDatum.rankOne 1 Nat.one_pos).d () = 1 := rfl
  refine (LinearMap.congr_fun (quasiPart_multiple hq θ (vectorRep k q) (vectorRep k q) () 1)
    ((![1, 0] : Fin 2 → k) ⊗ₜ[k] (![0, 1] : Fin 2 → k))).trans
      (congrArg₂ (fun (c : k) t => c • t) ?_ ((TensorProduct.map_tmul _ _ _ _).trans
        (congrArg₂ (· ⊗ₜ[k] ·) (vectorRep_F k q () ![1, 0]) (vectorRep_E k q () ![0, 1]))))
  simp [QuantumGroup.qFactorial, hd]

end Field

end Published3.QuantumGroup.WeightRepQuasiRSanity
