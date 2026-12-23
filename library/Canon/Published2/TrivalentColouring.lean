/-
Admissible colourings of trivalent graphs and of combs.
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Admissible colourings

A trivalent graph in a handlebody whose edges carry natural numbers stands for an element of the
skein module when the three numbers at each vertex form an admissible triple. The admissible
colourings can be added. A comb is a chain of vertices: its spine runs through all of them, and each
vertex has a tooth.

## Main definitions

* `Published2.TrivalentColouring.colourings ends`: the admissible colourings of a trivalent graph.
* `Published2.TrivalentColouring.combColourings n`: the admissible colourings of the comb with `n`
  teeth.
* `Published2.TrivalentColouring.closedCombColourings n`: those that vanish at both ends of the
  spine.
-/

namespace Published2.TrivalentColouring

/-- The **admissible colourings** of a trivalent graph by natural numbers: at every vertex the
colours of the three edges form an admissible triple, that is, none of them is greater than the sum
of the two others, and their sum is even. They form an additive monoid.

See more: cooke-samuelson-genus-two-skein p.8
Convention: the graph is given by its incidences, `ends v 0`, `ends v 1` and `ends v 2` being the edges at the vertex `v`; a loop occurs twice, and edges may have free ends. -/
def colourings {V E : Type*} (ends : V → Fin 3 → E) : AddSubmonoid (E → ℕ) where
  carrier := {σ | ∀ v, (∀ i, σ (ends v i) ≤ σ (ends v (i + 1)) + σ (ends v (i + 2))) ∧
    Even (σ (ends v 0) + σ (ends v 1) + σ (ends v 2))}
  zero_mem' v := ⟨fun _ => le_rfl, Even.zero⟩
  add_mem' {σ τ} hσ hτ v := by
    refine ⟨fun i => ?_, ?_⟩
    · have h₁ := (hσ v).1 i
      have h₂ := (hτ v).1 i
      simp only [Pi.add_apply]
      omega
    · have h := (hσ v).2.add (hτ v).2
      rwa [add_add_add_comm, add_add_add_comm (σ (ends v 0))] at h

/-- The **admissible colourings of the comb** with `n` teeth, a chain of `n` trivalent vertices: the
`i`-th vertex lies between the edges `i` and `i + 1` of the spine and carries the `i`-th tooth.

See more: cooke-samuelson-genus-two-skein p.8
Convention: edges of the spine are `Sum.inl` and teeth `Sum.inr`. -/
def combColourings (n : ℕ) : AddSubmonoid (Fin (n + 1) ⊕ Fin n → ℕ) :=
  colourings fun i : Fin n => ![Sum.inl i.castSucc, Sum.inr i, Sum.inl i.succ]

/-- The admissible colourings of the comb with `n` teeth in which both **ends of the spine** have
the colour `0`, as if they were absent.

See more: cooke-samuelson-genus-two-skein p.8 -/
def closedCombColourings (n : ℕ) : AddSubmonoid (Fin (n + 1) ⊕ Fin n → ℕ) where
  carrier := {σ | σ ∈ combColourings n ∧ σ (.inl 0) = 0 ∧ σ (.inl (Fin.last n)) = 0}
  zero_mem' := ⟨zero_mem _, rfl, rfl⟩
  add_mem' hσ hτ := ⟨add_mem hσ.1 hτ.1, by simp [hσ.2.1, hτ.2.1], by simp [hσ.2.2, hτ.2.2]⟩

end Published2.TrivalentColouring
