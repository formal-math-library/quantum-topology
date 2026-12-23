/-
Tests of the connected components of the Dynkin diagram of a Cartan datum.
-/
import Canon.QuantumGroup.Component
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `Canon.QuantumGroup.Component`

The components of a Cartan datum are compared with Mathlib's connected components of the graph
on the index set in which two distinct indices `i`, `j` are joined when `a i j ≠ 0`: the two
quotients of the index set are the same.  Two indices have the same component exactly when a
chain joins them, and a function on the index set that is constant along edges is a function of
the component.

A datum on a finite index set is indecomposable, in the sense of `CartanDatum.IsIndecomposable`,
exactly when it has one component.

Values: the data of types `A_n`, `B₂`, `G₂` and affine `A₁` have one component; a datum whose
Cartan matrix is diagonal has one component for each index; the datum of `𝔰𝔩₃ × 𝔰𝔩₂` has two
components, one with two indices and one with one.
-/

namespace QuantumGroup.CartanDatum.ComponentSanity

variable {I : Type*} (C : CartanDatum I)

/-! ### Chains and Mathlib's connected components -/

/-- Two indices lie in the same component exactly when a chain `i = i₀, i₁, …, iₙ = j` joins
them with `a iₖ iₖ₊₁ ≠ 0` at each step: no step has to be taken backwards, because `a i j ≠ 0`
forces `a j i ≠ 0`. -/
theorem component_eq_iff_reflTransGen (i j : I) :
    C.component i = C.component j ↔
      Relation.ReflTransGen (fun a b => C.cartan a b ≠ 0) i j := by
  have hsymm : ∀ a b, C.cartan a b ≠ 0 → C.cartan b a ≠ 0 := by
    intro a b h h0
    have h1 := C.symm a b
    rw [h0, mul_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (C.d_pos a).ne' (by exact_mod_cast h1)
    · exact h h1
  have : Std.Symm fun a b : I => C.cartan a b ≠ 0 := ⟨hsymm⟩
  change Quot.mk _ i = Quot.mk _ j ↔ _
  rw [Quot.eq, Relation.EqvGen.eqvGen_eq_reflTransGen]

/-- Two indices lie in the same component exactly when one can be reached from the other in
the graph on the index set whose edges are the pairs `i ≠ j` with `a i j ≠ 0` or `a j i ≠ 0`. -/
theorem component_eq_iff_reachable (i j : I) :
    C.component i = C.component j ↔
      (SimpleGraph.fromRel fun a b => C.cartan a b ≠ 0).Reachable i j := by
  rw [component_eq_iff_reflTransGen, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hbc' : b = c
      · exact hbc' ▸ ih
      · exact ih.tail ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hbc', Or.inl hbc⟩)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp hbc).2 with h1 | h1
      · exact ih.tail h1
      · exact ih.trans ((component_eq_iff_reflTransGen C b c).mp
          (component_eq_of_cartan_ne_zero h1).symm)

/-- The set of components is the set of connected components, in Mathlib's sense, of the graph
on the index set whose edges are the pairs `i ≠ j` with `a i j ≠ 0` or `a j i ≠ 0`; the
component of an index corresponds to its connected component. -/
theorem exists_equiv_connectedComponent :
    ∃ e : C.Component ≃ (SimpleGraph.fromRel fun a b => C.cartan a b ≠ 0).ConnectedComponent,
      ∀ i, e (C.component i) =
        (SimpleGraph.fromRel fun a b => C.cartan a b ≠ 0).connectedComponentMk i := by
  refine ⟨⟨Quot.lift (fun i => SimpleGraph.connectedComponentMk _ i) fun i j h =>
      SimpleGraph.ConnectedComponent.sound
        ((component_eq_iff_reachable C i j).mp (component_eq_of_cartan_ne_zero h)),
    Quot.lift (fun i => C.component i) fun i j h => (component_eq_iff_reachable C i j).mpr h,
    ?_, ?_⟩, fun i => rfl⟩
  · rintro ⟨i⟩
    rfl
  · rintro ⟨i⟩
    rfl

/-- A function on the index set that takes the same value at `i` and `j` whenever `a i j ≠ 0`
is a function of the component, in exactly one way. -/
theorem existsUnique_comp_component {X : Type*} (f : I → X)
    (hf : ∀ i j, C.cartan i j ≠ 0 → f i = f j) :
    ∃! g : C.Component → X, ∀ i, g (C.component i) = f i := by
  refine ⟨Quot.lift f hf, fun i => rfl, fun g hg => ?_⟩
  funext c
  obtain ⟨i, rfl⟩ := C.component_surjective c
  exact hg i

/-- When the Cartan matrix is diagonal, distinct indices lie in distinct components. -/
theorem component_injective_of_diagonal (h : ∀ i j, i ≠ j → C.cartan i j = 0) :
    Function.Injective C.component := by
  intro i j hij
  have hf : ∀ a b : I, C.cartan a b ≠ 0 → a = b := fun a b hab =>
    by_contra fun hne => hab (h a b hne)
  obtain ⟨g, hg, -⟩ := existsUnique_comp_component C id hf
  have := congrArg g hij
  rwa [hg, hg] at this

/-- A finite index set has at most as many components as indices. -/
theorem card_component_le [Finite I] : Nat.card C.Component ≤ Nat.card I :=
  Nat.card_le_card_of_surjective C.component C.component_surjective

/-! ### Data with one component -/

/-- Two consecutive indices of type `A_n` lie in the same component. -/
theorem component_typeA_succ (n : ℕ) (i : Fin n) :
    (typeA (n + 1)).component i.castSucc = (typeA (n + 1)).component i.succ := by
  apply component_eq_of_cartan_ne_zero
  change CartanMatrix.A (n + 1) i.castSucc i.succ ≠ 0
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simp [CartanMatrix.A, Matrix.of_apply, hne]

/-- The datum of type `A_n` has a single component. -/
theorem component_typeA (n : ℕ) (i j : Fin n) :
    (typeA n).component i = (typeA n).component j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h0 : ∀ i : Fin (n + 1), (typeA (n + 1)).component i = (typeA (n + 1)).component 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← component_typeA_succ, ih]
    rw [h0 i, h0 j]

/-- The two indices of type `A₂` lie in the same component. -/
theorem component_typeA_two : (typeA 2).component 0 = (typeA 2).component 1 :=
  component_typeA 2 0 1

/-- The datum of type `A_n` with `n ≥ 1` has exactly one component. -/
theorem card_component_typeA (n : ℕ) : Nat.card (typeA (n + 1)).Component = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨(typeA (n + 1)).component 0⟩⟩
  obtain ⟨i, rfl⟩ := (typeA (n + 1)).component_surjective a
  obtain ⟨j, rfl⟩ := (typeA (n + 1)).component_surjective b
  exact component_typeA (n + 1) i j

/-- The two indices of type `B₂`, which carry different symmetrizers, lie in the same
component. -/
theorem component_typeB2 : typeB2.component 0 = typeB2.component 1 :=
  component_eq_of_cartan_ne_zero (by decide)

/-- The two indices of type `G₂` lie in the same component. -/
theorem component_typeG2 : typeG2.component 0 = typeG2.component 1 :=
  component_eq_of_cartan_ne_zero (by decide)

/-- The two indices of the affine datum `A₁⁽¹⁾`, joined by a double edge, lie in the same
component. -/
theorem component_affineA1 : affineA1.component 0 = affineA1.component 1 :=
  component_eq_of_cartan_ne_zero (by decide)

/-! ### Indecomposable data -/

/-- A Cartan datum on a finite index set is indecomposable exactly when its Dynkin diagram has
one connected component. -/
theorem isIndecomposable_iff_card_component [Fintype I] :
    C.IsIndecomposable ↔ Nat.card C.Component = 1 := by
  classical
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨i₀⟩, h⟩
    refine ⟨⟨fun a b => ?_⟩, ⟨C.component i₀⟩⟩
    have hS := h (Finset.univ.filter fun i => C.component i = C.component i₀)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ (fun i hi j hj => by
        by_contra hij
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (component_eq_of_cartan_ne_zero hij).symm.trans (Finset.mem_filter.mp hi).2⟩))
    have hall : ∀ i, C.component i = C.component i₀ := by
      intro i
      have hi : i ∈ Finset.univ.filter fun i => C.component i = C.component i₀ := by
        rw [hS]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    obtain ⟨i, rfl⟩ := C.component_surjective a
    obtain ⟨j, rfl⟩ := C.component_surjective b
    rw [hall i, hall j]
  · rintro ⟨hsub, ⟨c⟩⟩
    obtain ⟨i₀, -⟩ := C.component_surjective c
    refine ⟨⟨i₀⟩, fun S hS hsep => ?_⟩
    have hf : ∀ i j, C.cartan i j ≠ 0 → (i ∈ S) = (j ∈ S) := by
      intro i j hij
      have hji : C.cartan j i ≠ 0 := by
        intro h0
        have h1 := C.symm i j
        rw [h0, mul_zero, mul_eq_zero] at h1
        rcases h1 with h1 | h1
        · exact (C.d_pos i).ne' (by exact_mod_cast h1)
        · exact hij h1
      refine propext ⟨fun hi => ?_, fun hj => ?_⟩
      · by_contra hj
        exact hij (hsep i hi j hj)
      · by_contra hi
        exact hji (hsep j hj i hi)
    obtain ⟨g, hg, -⟩ := existsUnique_comp_component C (fun i => i ∈ S) hf
    obtain ⟨j₀, hj₀⟩ := hS
    refine Finset.eq_univ_of_forall fun i => ?_
    have := hg i
    rw [Subsingleton.elim (C.component i) (C.component j₀), hg j₀] at this
    exact this.mp hj₀

/-- The data of types `B₂` and `G₂` and the affine datum `A₁⁽¹⁾` have exactly one
component. -/
theorem card_component_rank_two :
    Nat.card typeB2.Component = 1 ∧ Nat.card typeG2.Component = 1 ∧
      Nat.card affineA1.Component = 1 := by
  have h2 : ∀ C : CartanDatum (Fin 2), C.component 0 = C.component 1 →
      Nat.card C.Component = 1 := by
    intro C h01
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨C.component 0⟩⟩
    have hall : ∀ i : Fin 2, C.component i = C.component 0 := by
      intro i
      fin_cases i
      · rfl
      · exact h01.symm
    obtain ⟨i, rfl⟩ := C.component_surjective a
    obtain ⟨j, rfl⟩ := C.component_surjective b
    rw [hall i, hall j]
  exact ⟨h2 _ component_typeB2, h2 _ component_typeG2, h2 _ component_affineA1⟩

/-! ### Data with several components -/

/-- In a datum of rank two with `a 0 1 = 0`, as for `𝔰𝔩₂ × 𝔰𝔩₂`, the two indices lie in
different components. -/
theorem component_zero_ne_one_of_cartan_eq_zero (C : CartanDatum (Fin 2))
    (h : C.cartan 0 1 = 0) : C.component 0 ≠ C.component 1 := by
  intro h01
  have h10 : C.cartan 1 0 = 0 := by
    have h1 := C.symm 1 0
    rw [h, mul_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd (by exact_mod_cast h1) (C.d_pos 1).ne'
    · exact h1
  have hinj := component_injective_of_diagonal C (fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h10
    · exact absurd rfl hij)
  exact absurd (hinj h01) (by decide)

/-- The Cartan datum of `𝔰𝔩₃ × 𝔰𝔩₂`: the first two indices are joined, the third is joined to
neither. -/
def sl3sl2 : CartanDatum (Fin 3) :=
  ofSymm !![2, -1, 0; -1, 2, 0; 0, 0, 2] (by decide)
    (show ∀ i j : Fin 3, i ≠ j →
      (![![2, -1, 0], ![-1, 2, 0], ![0, 0, 2]] : Fin 3 → Fin 3 → ℤ) i j ≤ 0 by decide)
    (by decide)

/-- In the datum of `𝔰𝔩₃ × 𝔰𝔩₂` the first two indices lie in one component and the third in
another. -/
theorem component_sl3sl2 :
    sl3sl2.component 0 = sl3sl2.component 1 ∧ sl3sl2.component 0 ≠ sl3sl2.component 2 := by
  refine ⟨component_eq_of_cartan_ne_zero (by decide), fun h => ?_⟩
  have hf : ∀ i j : Fin 3, sl3sl2.cartan i j ≠ 0 → (i = 2 ↔ j = 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨g, hg, -⟩ := existsUnique_comp_component sl3sl2 (fun i : Fin 3 => (i = 2 : Prop))
    (fun i j hij => propext (hf i j hij))
  have h' := congrArg g h
  rw [hg, hg] at h'
  exact absurd (h'.mpr rfl) (by decide)

/-- The datum of `𝔰𝔩₃ × 𝔰𝔩₂` has exactly two components. -/
theorem card_component_sl3sl2 : Nat.card sl3sl2.Component = 2 := by
  have h01 := component_sl3sl2.1
  have h02 := component_sl3sl2.2
  have hall : ∀ c : sl3sl2.Component, c = sl3sl2.component 0 ∨ c = sl3sl2.component 2 := by
    intro c
    obtain ⟨i, rfl⟩ := sl3sl2.component_surjective c
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl h01.symm
    · exact Or.inr rfl
  rw [Nat.card_eq_two_iff]
  exact ⟨_, _, h02, Set.eq_univ_of_forall fun c => by
    rcases hall c with h | h <;> simp [h]⟩

end QuantumGroup.CartanDatum.ComponentSanity
