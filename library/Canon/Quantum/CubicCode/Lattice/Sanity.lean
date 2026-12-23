import Canon.Quantum.CubicCode.Lattice
import Canon.Quantum.CubicCode.Sanity
import Canon.Quantum.PauliCommutation.Sanity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Int
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Tests for the cubic code on the infinite lattice

The tests compute the excitations of operators on one qubit, show that excitations of a product
combine modulo 2, give examples of operators without excitations, and describe boxes and the
`ℓ∞` distance between sites. A plane of `σˣ` on the qubit `2`, orthogonal to the first axis,
excites no generator inside it, so it is a logical operator; on the qubit `1` it is not one.
-/

namespace Quantum

namespace CubicCode

namespace LatticeTest

open CubicCodeTest PauliCommutationTest

/-- The commutation of an operator on one qubit with another operator. -/
theorem pauliForm_single_left (q : Qubit ℤ) (a : ZMod 2 × ZMod 2)
    (Q : Qubit ℤ →₀ ZMod 2 × ZMod 2) :
    pauliForm (Finsupp.single q a) Q = a.1 * (Q q).2 + a.2 * (Q q).1 := by
  rw [pauliForm, Finsupp.sum_single_index]
  simp

/-- A generator of `X`-type carries only `σˣ` and the identity, one of `Z`-type only `σᶻ` and the
identity, on the qubits of their patterns. -/
theorem generator_apply (v : Fin 3 → ℤ) (q : Qubit ℤ) :
    generator (Sum.inl v) q = (xPattern v q, 0) ∧ generator (Sum.inr v) q = (0, zPattern v q) := by
  simp [generator]

/-- The `σˣ` of the qubit `1` of the origin excites exactly `B_v` for `v = 0, e₁, e₂, e₃`. -/
theorem excitation_x_single :
    excitation (Finsupp.single ((0, 0) : Qubit ℤ) (1, 0)) =
      Sum.inr '' {0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := by
  have h : ∀ n : ℕ, n ≤ 1 → ((n : ZMod 2) = 1 ↔ 0 < n) := fun n hn => by
    interval_cases n <;> simp
  have hnd : ([0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1] :
      List (Fin 3 → ℤ)).Nodup := by decide +kernel
  ext (v | v)
  · simp [excitation, pauliForm_single_left, generator_apply]
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_single_left, generator_apply,
      zPattern_apply, zero_mul, add_zero, one_mul, Matrix.cons_val_zero]
    rw [h _ (List.nodup_iff_count_le_one.1 hnd _), List.count_pos_iff]
    simp [neg_eq_iff_eq_neg]

/-- The `σᶻ` of the qubit `2` of the origin excites exactly `A_v` for
`v = 0, -e₁, -e₂, -e₃`. -/
theorem excitation_z_single :
    excitation (Finsupp.single ((0, 1) : Qubit ℤ) (0, 1)) =
      Sum.inl '' {0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1} := by
  have h : ∀ n : ℕ, n ≤ 1 → ((n : ZMod 2) = 1 ↔ 0 < n) := fun n hn => by
    interval_cases n <;> simp
  have hnd : ([0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] :
      List (Fin 3 → ℤ)).Nodup := by decide +kernel
  ext (v | v)
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_single_left, generator_apply,
      xPattern_apply, zero_mul, zero_add, one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h _ (List.nodup_iff_count_le_one.1 hnd _), List.count_pos_iff]
    simp [neg_eq_iff_eq_neg]
  · simp [excitation, pauliForm_single_left, generator_apply]

/-- The `σᶻ` of the qubit `1` of the origin excites exactly `A_v` for
`v = 0, -e₁ - e₂, -e₂ - e₃, -e₃ - e₁`. -/
theorem excitation_z_single_qubit_one :
    excitation (Finsupp.single ((0, 0) : Qubit ℤ) (0, 1)) =
      Sum.inl '' {0, -(Pi.single 0 1 + Pi.single 1 1), -(Pi.single 1 1 + Pi.single 2 1),
        -(Pi.single 2 1 + Pi.single 0 1)} := by
  have h : ∀ n : ℕ, n ≤ 1 → ((n : ZMod 2) = 1 ↔ 0 < n) := fun n hn => by
    interval_cases n <;> simp
  have hnd : ([0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
      Pi.single 2 1 + Pi.single 0 1] : List (Fin 3 → ℤ)).Nodup := by decide +kernel
  ext (v | v)
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_single_left, generator_apply,
      xPattern_apply, zero_mul, zero_add, one_mul, Matrix.cons_val_zero]
    rw [h _ (List.nodup_iff_count_le_one.1 hnd _), List.count_pos_iff]
    simp [neg_eq_iff_eq_neg]
  · simp [excitation, pauliForm_single_left, generator_apply]

/-- The `σˣ` of the qubit `2` of the origin excites exactly `B_v` for
`v = 0, e₁ + e₂, e₂ + e₃, e₃ + e₁`. -/
theorem excitation_x_single_qubit_two :
    excitation (Finsupp.single ((0, 1) : Qubit ℤ) (1, 0)) =
      Sum.inr '' {0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
        Pi.single 2 1 + Pi.single 0 1} := by
  have h : ∀ n : ℕ, n ≤ 1 → ((n : ZMod 2) = 1 ↔ 0 < n) := fun n hn => by
    interval_cases n <;> simp
  have hnd : ([0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
      -Pi.single 2 1 - Pi.single 0 1] : List (Fin 3 → ℤ)).Nodup := by decide +kernel
  ext (v | v)
  · simp [excitation, pauliForm_single_left, generator_apply]
  · simp only [excitation, Set.mem_ofPred_eq, pauliForm_single_left, generator_apply,
      zPattern_apply, zero_mul, add_zero, one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h _ (List.nodup_iff_count_le_one.1 hnd _), List.count_pos_iff]
    simp [sub_eq_add_neg, neg_eq_iff_eq_neg, add_comm]

/-- The table of the cubic code on the eight corners `-a` of the cube of `B_0`: both qubits carry
`σᶻ` at the corner `0`, the qubit `1` alone at `-e₁`, `-e₂`, `-e₃`, the qubit `2` alone at the
three corners opposite to these, and neither at the last one. -/
theorem generator_table_z :
    (List.ofFn fun k : Fin 8 =>
      ((generator (Sum.inr 0) (-(![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1],
          ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] : Fin 8 → Fin 3 → ℤ) k, 0)).2,
        (generator (Sum.inr 0) (-(![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1],
          ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] : Fin 8 → Fin 3 → ℤ) k, 1)).2)) =
      [(1, 1), (1, 0), (1, 0), (1, 0), (0, 1), (0, 1), (0, 1), (0, 0)] := by
  simp only [generator_apply, zPattern_apply]
  decide +kernel

/-- The table of the `X`-type generator, that of the `Z`-type one inverted about the centre of
the cube with the two qubits of a corner exchanged. -/
theorem generator_table_x :
    (List.ofFn fun k : Fin 8 =>
      ((generator (Sum.inl 0) ((![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1],
          ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] : Fin 8 → Fin 3 → ℤ) k, 0)).1,
        (generator (Sum.inl 0) ((![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1],
          ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]] : Fin 8 → Fin 3 → ℤ) k, 1)).1)) =
      [(1, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0), (0, 0)] := by
  simp only [generator_apply, xPattern_apply]
  decide +kernel

/-- A generator is the identity outside the eight corners of its cube. -/
theorem generator_eq_zero_of_outside (v p : Fin 3 → ℤ) (j : Fin 2) :
    ((∃ i, p i - v i ≠ 0 ∧ p i - v i ≠ 1) → generator (Sum.inl v) (p, j) = 0) ∧
      ((∃ i, v i - p i ≠ 0 ∧ v i - p i ≠ 1) → generator (Sum.inr v) (p, j) = 0) := by
  have key : ∀ (l : List (Fin 3 → ℤ)) (P : ℤ → Prop), (∀ o ∈ l, ∀ i, P (o i)) →
      (∃ i, ¬ P ((p - v) i)) → l.count (p - v) = 0 := fun l P hl ⟨i, hi⟩ =>
    List.count_eq_zero.2 fun hm => hi (hl _ hm i)
  have hx : ∀ j : Fin 2, ∀ o ∈ (![[0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
      Pi.single 2 1 + Pi.single 0 1], [0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]] j :
      List (Fin 3 → ℤ)), ∀ i, o i = 0 ∨ o i = 1 := by decide +kernel
  have hz : ∀ j : Fin 2, ∀ o ∈ (![[0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1],
      [0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
        -Pi.single 2 1 - Pi.single 0 1]] j : List (Fin 3 → ℤ)), ∀ i, -o i = 0 ∨ -o i = 1 := by
    decide +kernel
  refine ⟨fun ⟨i, h0, h1⟩ => ?_, fun ⟨i, h0, h1⟩ => ?_⟩
  · rw [(generator_apply v (p, j)).1, xPattern_apply,
      key _ (fun a => a = 0 ∨ a = 1) (hx j) ⟨i, by simpa [not_or] using ⟨h0, h1⟩⟩]
    simp
  · rw [(generator_apply v (p, j)).2, zPattern_apply,
      key _ (fun a => -a = 0 ∨ -a = 1) (hz j) ⟨i, by
        simp only [Pi.sub_apply, neg_sub, not_or]; exact ⟨h0, h1⟩⟩]
    simp

/-- The generators are the translates of those at the origin. -/
theorem generator_translate (v w p : Fin 3 → ℤ) (j : Fin 2) :
    generator (Sum.inl (v + w)) (p + w, j) = generator (Sum.inl v) (p, j) ∧
      generator (Sum.inr (v + w)) (p + w, j) = generator (Sum.inr v) (p, j) := by
  simp [generator_apply, pattern_translate]

/-- On every torus the two terms are the reductions of the generators modulo the side. -/
theorem generator_reduce (L : ℕ) (v : Fin 3 → ℤ) :
    ((generator (Sum.inl v)).mapRange Prod.fst rfl).mapDomain
        (fun q => ((fun i => (q.1 i : ZMod L)), q.2)) = xPattern (fun i => (v i : ZMod L)) ∧
      ((generator (Sum.inr v)).mapRange Prod.snd rfl).mapDomain
        (fun q => ((fun i => (q.1 i : ZMod L)), q.2)) = zPattern (fun i => (v i : ZMod L)) := by
  have hx : (generator (Sum.inl v)).mapRange Prod.fst rfl = xPattern v := by
    ext q; simp [generator_apply]
  have hz : (generator (Sum.inr v)).mapRange Prod.snd rfl = zPattern v := by
    ext q; simp [generator_apply]
  have h : ∀ a b : Fin 3 → ℤ, (fun i => ((a + b) i : ZMod L)) =
      (fun i => (a i : ZMod L)) + fun i => (b i : ZMod L) := fun a b => by ext i; simp
  have h' : ∀ a b : Fin 3 → ℤ, (fun i => ((a - b) i : ZMod L)) =
      (fun i => (a i : ZMod L)) - fun i => (b i : ZMod L) := fun a b => by ext i; simp
  have hs : ∀ k : Fin 3, (fun i => ((Pi.single k 1 : Fin 3 → ℤ) i : ZMod L)) = Pi.single k 1 :=
    fun k => by ext i; rcases eq_or_ne i k with rfl | h <;> simp [*]
  rw [hx, hz]
  constructor
  · simp only [xPattern_eq_sum, Finsupp.mapDomain_add, Finsupp.mapDomain_single, h, hs]
  · simp only [zPattern_eq_sum, Finsupp.mapDomain_add, Finsupp.mapDomain_single, h', h, hs]

/-- The product of all the corner operators of a generator is the identity. -/
theorem generator_corner_product (t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) :
    (generator t).mapDomain Prod.snd = 0 := by
  have h2 : ∀ a : ZMod 2 × ZMod 2, a + a = 0 := by decide
  have hj : ∀ (j : Fin 2) (a : ZMod 2 × ZMod 2),
      Finsupp.single j a + Finsupp.single j a = 0 := fun j a => by
    rw [← Finsupp.single_add, h2, Finsupp.single_zero]
  rcases t with v | v <;>
    simp [generator, xPattern_eq_sum, zPattern_eq_sum, Finsupp.mapRange_add,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_assoc, hj]

/-- A single site operator without excitations is the identity. -/
theorem excitation_site_eq_empty (a b : ZMod 2 × ZMod 2)
    (h : excitation (Finsupp.single ((0, 0) : Qubit ℤ) a + Finsupp.single (0, 1) b) = ∅) :
    a = 0 ∧ b = 0 := by
  have h' : ∀ t, pauliForm (Finsupp.single ((0, 0) : Qubit ℤ) a + Finsupp.single (0, 1) b)
      (generator t) ≠ 1 := fun t ht => by
    have hm : t ∈ excitation (Finsupp.single ((0, 0) : Qubit ℤ) a + Finsupp.single (0, 1) b) := ht
    rw [h] at hm
    exact hm
  have e := h' (Sum.inl 0)
  have f := h' (Sum.inr 0)
  have g := h' (Sum.inl (-Pi.single 0 1))
  have k := h' (Sum.inr (Pi.single 0 1))
  simp only [pauliForm_add_left, pauliForm_single_left, generator_apply, xPattern_apply,
    zPattern_apply] at e f g k
  simp [funext_iff, Fin.forall_fin_succ] at e f g k
  clear h h'
  revert a b
  decide

/-- The identity has no excitation. -/
theorem excitation_zero : excitation 0 = ∅ := by
  simp [excitation, pauliForm]

/-- A generator is excited by a product exactly when it is excited by exactly one of the two
factors. -/
theorem excitation_add (P Q : Qubit ℤ →₀ ZMod 2 × ZMod 2) :
    excitation (P + Q) = symmDiff (excitation P) (excitation Q) := by
  ext t
  have h := pauliForm_add_left P Q (generator t)
  simp only [excitation, Set.mem_symmDiff, Set.mem_ofPred_eq, h]
  generalize pauliForm P (generator t) = a
  generalize pauliForm Q (generator t) = b
  revert a b
  decide

/-- A generator commutes with the generators of its own type, and `A_0` with `B_v` for a
neighbouring `v`. -/
theorem generator_commute (u v : Fin 3 → ℤ) :
    Sum.inl v ∉ excitation (generator (Sum.inl u)) ∧
      Sum.inr v ∉ excitation (generator (Sum.inr u)) ∧
      Sum.inr (Pi.single 0 1) ∉ excitation (generator (Sum.inl 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [excitation, pauliForm, generator_apply, Finsupp.sum]
  · simp [excitation, pauliForm, generator_apply, Finsupp.sum]
  · have hs : generator (Sum.inl (0 : Fin 3 → ℤ)) =
        Finsupp.single ((0, 0) : Qubit ℤ) ((1, 0) : ZMod 2 × ZMod 2) +
          Finsupp.single (Pi.single 0 1 + Pi.single 1 1, 0) (1, 0) +
          Finsupp.single (Pi.single 1 1 + Pi.single 2 1, 0) (1, 0) +
          Finsupp.single (Pi.single 2 1 + Pi.single 0 1, 0) (1, 0) +
        (Finsupp.single (0, 1) (1, 0) + Finsupp.single (Pi.single 0 1, 1) (1, 0) +
          Finsupp.single (Pi.single 1 1, 1) (1, 0) + Finsupp.single (Pi.single 2 1, 1) (1, 0)) := by
      simp [generator, xPattern_eq_sum, Finsupp.mapRange_add]
    simp only [excitation, hs, Set.mem_ofPred_eq, pauliForm_add_left, pauliForm_single_left,
      generator_apply, zPattern_apply]
    decide +kernel

/-- A generator anticommutes with no generator, so it excites none. -/
theorem excitation_generator (t : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)) : excitation (generator t) = ∅ := by
  have hsymm : ∀ P Q : Qubit ℤ →₀ ZMod 2 × ZMod 2, pauliForm P Q = pauliForm Q P := by
    intro P Q
    classical
    rw [pauliForm, pauliForm,
      Finsupp.sum_of_support_subset P (s := P.support ∪ Q.support) Finset.subset_union_left _
        (fun i _ => by simp),
      Finsupp.sum_of_support_subset Q (s := P.support ∪ Q.support) Finset.subset_union_right _
        (fun i _ => by simp)]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hxz : ∀ u v, pauliForm (generator (Sum.inl u)) (generator (Sum.inr v)) = 0 := fun u v => by
    have hs : generator (Sum.inl u) =
        Finsupp.single ((u, 0) : Qubit ℤ) ((1, 0) : ZMod 2 × ZMod 2) +
          Finsupp.single (u + (Pi.single 0 1 + Pi.single 1 1), 0) (1, 0) +
          Finsupp.single (u + (Pi.single 1 1 + Pi.single 2 1), 0) (1, 0) +
          Finsupp.single (u + (Pi.single 2 1 + Pi.single 0 1), 0) (1, 0) +
        (Finsupp.single (u, 1) (1, 0) + Finsupp.single (u + Pi.single 0 1, 1) (1, 0) +
          Finsupp.single (u + Pi.single 1 1, 1) (1, 0) +
          Finsupp.single (u + Pi.single 2 1, 1) (1, 0)) := by
      simp [generator, xPattern_eq_sum, Finsupp.mapRange_add]
    let g : (Fin 3 → ℤ) → ℕ := fun z => if z = 0 then 1 else 0
    have hk : ∀ x y : Fin 3 → ℤ, (if (x == y) = true then 1 else 0 : ℕ) = g (y - x) := fun x y => by
      by_cases h : x = y
      · simp [g, h]
      · simp [g, h, sub_eq_zero, Ne.symm h]
    simp only [hs, pauliForm_add_left, pauliForm_single_left, generator_apply, zPattern_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, List.count_cons, List.count_nil, hk, Nat.cast_add,
      one_mul, zero_mul, add_zero, zero_add]
    abel_nf
    simp [show (2 : ZMod 2) = 0 from rfl, show (6 : ZMod 2) = 0 from rfl]
  ext s
  rcases t with u | u <;> rcases s with v | v
  · simp [excitation, pauliForm, generator_apply, Finsupp.sum]
  · simp [excitation, hxz]
  · simp [excitation, hsymm (generator (Sum.inr u)), hxz]
  · simp [excitation, pauliForm, generator_apply, Finsupp.sum]

/-- A box of width `1` is a single site, and one of width `0` is empty. -/
theorem box_small (v : Fin 3 → ℤ) : box v 1 = {v} ∧ box v 0 = ∅ := by
  constructor
  · ext u
    simp only [box, Nat.cast_one, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    exact forall_congr' fun i => by omega
  · ext u
    simp only [box, Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := h 0
    omega

/-- A box of width `w` consists of `w ^ 3` sites. -/
theorem box_ncard (v : Fin 3 → ℤ) (w : ℕ) : (box v w).ncard = w ^ 3 := by
  have h : box v w = ↑(Fintype.piFinset fun i => Finset.Ico (v i) (v i + w)) := by
    ext u
    simp [box]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp

/-- The two opposite corners belong to a box, the next site does not. -/
theorem box_corners :
    ![1, 2, 3] ∈ box ![1, 2, 3] 4 ∧ ![4, 5, 6] ∈ box ![1, 2, 3] 4 ∧
      ![4, 5, 7] ∉ box ![1, 2, 3] 4 := by
  simp only [box, Set.mem_ofPred_eq]
  decide

/-- The distance between two sites is the `ℓ∞` distance. -/
theorem dist_site (x y : Fin 3 → ℤ) (r : ℝ) (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ i, |(x i : ℝ) - y i| ≤ r := by
  rw [dist_pi_le_iff hr]
  rfl

/-- The plane operator `σ_IX^[100]` is logical: a `σˣ` on the qubit `2` of each of a finite set
of sites of a plane orthogonal to the first axis excites no `A_v`, and no `B_v` of which it
holds all the qubits `2` in that plane, so none at all as the set exhausts the plane. -/
theorem plane_logical (c : ℤ) (v : Fin 3 → ℤ) (s : Finset (Fin 3 → ℤ))
    (hs : ∀ p ∈ s, p 0 = c)
    (hv : ∀ p : Fin 3 → ℤ, p 0 = c → generator (Sum.inr v) (p, 1) ≠ 0 → p ∈ s) :
    Sum.inl v ∉ excitation (∑ p ∈ s, Finsupp.single ((p, 1) : Qubit ℤ) (1, 0)) ∧
      Sum.inr v ∉ excitation (∑ p ∈ s, Finsupp.single ((p, 1) : Qubit ℤ) (1, 0)) := by
  have hsum : ∀ Q, pauliForm (∑ p ∈ s, Finsupp.single ((p, 1) : Qubit ℤ) (1, 0)) Q =
      ∑ p ∈ s, (Q (p, 1)).2 := fun Q => by
    clear hs hv
    induction s using Finset.cons_induction with
    | empty => simp [pauliForm]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, pauliForm_add_left, pauliForm_single_left, ih]
      simp
  constructor
  · simp [excitation, hsum, generator_apply]
  have hx : ∀ a : Fin 3 → ℤ, ∑ p ∈ s, (if v + a = p then 1 else 0 : ZMod 2) =
      if v + a ∈ s then 1 else 0 := fun a => by rw [Finset.sum_ite_eq]
  have hm : ∀ a ∈ ([0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
      -Pi.single 2 1 - Pi.single 0 1] : List (Fin 3 → ℤ)), v + a ∈ s ↔ v 0 + a 0 = c := by
    intro a ha
    refine ⟨fun h => hs _ h, fun h => hv _ h ?_⟩
    rw [(generator_apply v _).2, zPattern_apply, add_sub_cancel_left]
    have key : ∀ a ∈ ([0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
        -Pi.single 2 1 - Pi.single 0 1] : List (Fin 3 → ℤ)),
      (((0 : ZMod 2), ((![[0, -Pi.single 0 1, -Pi.single 1 1, -Pi.single 2 1],
        [0, -Pi.single 0 1 - Pi.single 1 1, -Pi.single 1 1 - Pi.single 2 1,
          -Pi.single 2 1 - Pi.single 0 1]] 1 : List (Fin 3 → ℤ)).count a : ZMod 2))) ≠ 0 := by
      decide +kernel
    exact key a ha
  simp only [excitation, Set.mem_ofPred_eq, hsum, generator_apply, zPattern_eq_sum,
    Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Finset.sum_add_distrib,
    sub_eq_add_neg, neg_add]
  have h4 := hm 0 (by simp)
  have h5 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h6 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h7 := hm (-Pi.single 2 1 - Pi.single 0 1) (by simp)
  simp only [sub_eq_add_neg, add_zero] at h4 h5 h6 h7
  simp only [zero_ne_one, and_false, if_false, and_true, zero_add, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq, hx, hx, hx]
  simp only [h4, h5, h6, h7]
  simp
  by_cases h0 : v 0 = c <;> by_cases h1 : v 0 + -1 = c <;> simp [h0, h1]

/-- On the qubit `1` the plane of `σˣ` is not logical: of the qubits `1` of `B_0` three lie in
the plane through the origin, so the part of the plane that holds them excites `B_0`. -/
theorem plane_qubit_one_not_logical :
    Sum.inr 0 ∈ excitation (Finsupp.single ((0, 0) : Qubit ℤ) (1, 0) +
      Finsupp.single (-Pi.single 1 1, 0) (1, 0) + Finsupp.single (-Pi.single 2 1, 0) (1, 0)) := by
  simp only [excitation, Set.mem_ofPred_eq, pauliForm_add_left, pauliForm_single_left,
    generator_apply, zPattern_apply]
  decide +kernel

end LatticeTest

end CubicCode

end Quantum
