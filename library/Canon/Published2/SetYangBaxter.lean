/-
Set-theoretical solutions of the Yang–Baxter equation and their braid group actions.
-/
import Canon.Lemmas.Braid.Basic

/-!
# Set-theoretical solutions of the Yang–Baxter equation

A bijection `r` of `X × X` acts on the tuples of elements of `X` in the places `i` and `i + 1`. It
solves the Yang–Baxter equation if these actions satisfy the braid relation on triples. Then the
braid group on `n` strands acts on the `n`-tuples.

## Main definitions

* `Published2.SetYangBaxter.act r i`: the action of `r` in the places `i` and `i + 1`.
* `Published2.SetYangBaxter.IsSolution r`: `r` solves the Yang–Baxter equation.
* `Published2.SetYangBaxter.braidAction`: the action of the braid group given by a solution.
-/

namespace Published2.SetYangBaxter

open Braid

variable {X : Type*} {n : ℕ}

private def left (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

private def right (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

private def onPair (f : X × X → X × X) (i : Fin (n - 1)) (x : Fin n → X) : Fin n → X :=
  Function.update (Function.update x (left i) (f (x (left i), x (right i))).1) (right i)
    (f (x (left i), x (right i))).2

private theorem onPair_symm (r : X × X ≃ X × X) (i : Fin (n - 1)) (x : Fin n → X) :
    onPair r.symm i (onPair r i x) = x := by
  have h : left i ≠ right i := by simp [left, right]
  funext j
  simp only [onPair, Function.update_self, Function.update_of_ne h, Prod.mk.eta,
    Equiv.symm_apply_apply]
  by_cases h1 : j = right i <;> by_cases h2 : j = left i <;> simp_all

/-- The action of a bijection `r` of `X × X` on the `n`-tuples of elements of `X` in the places `i`
and `i + 1`: it replaces the pair of these two entries by its image under `r`.

See more: standard textbooks
Convention: the places are numbered from 0. -/
def act (r : X × X ≃ X × X) (i : Fin (n - 1)) : Equiv.Perm (Fin n → X) :=
  ⟨onPair r i, onPair r.symm i, onPair_symm r i, onPair_symm r.symm i⟩

/-- A **set-theoretical solution of the Yang–Baxter equation** on `X`: a bijection `r` of `X × X`
with `r₁₂ r₂₃ r₁₂ = r₂₃ r₁₂ r₂₃` on the triples of elements of `X`, where `r₁₂` and `r₂₃` act in the
places that they name.

See more: standard textbooks -/
def IsSolution (r : X × X ≃ X × X) : Prop :=
  act (n := 3) r 0 * act r 1 * act r 0 = act r 1 * act r 0 * act r 1

private theorem act_comp (r : X × X ≃ X × X) {m : ℕ} {e : Fin m → Fin n}
    (he : Function.Injective e) {a : Fin (m - 1)} {i : Fin (n - 1)} (h1 : e (left a) = left i)
    (h2 : e (right a) = right i) (x : Fin n → X) : act r i x ∘ e = act r a (x ∘ e) := by
  change onPair r i x ∘ e = onPair r a (x ∘ e)
  simp only [onPair, ← h1, ← h2, Function.update_comp_eq_of_injective _ he, Function.comp_apply]

private theorem act_of_ne (r : X × X ≃ X × X) {i : Fin (n - 1)} {k : Fin n} (h1 : k ≠ left i)
    (h2 : k ≠ right i) (x : Fin n → X) : act r i x k = x k :=
  (Function.update_of_ne h2 _ _).trans (Function.update_of_ne h1 _ _)

private theorem act_comm (r : X × X ≃ X × X) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    act r i * act r j = act r j * act r i := by
  have h1 : left i ≠ left j := by simp [left]; omega
  have h2 : left i ≠ right j := by simp [right, left]; omega
  have h3 : right i ≠ left j := by simp [right, left]; omega
  have h4 : right i ≠ right j := by simp [right]; omega
  refine Equiv.ext fun x => ?_
  change onPair r i (onPair r j x) = onPair r j (onPair r i x)
  simp only [onPair, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
    Function.update_of_ne h4, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
    Function.update_of_ne h3.symm, Function.update_of_ne h4.symm]
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

private theorem act_braid {r : X × X ≃ X × X} (hr : IsSolution r) (i j : Fin (n - 1))
    (h : i.val + 1 = j.val) : act r i * act r j * act r i = act r j * act r i * act r j := by
  refine Equiv.ext fun x => funext fun k => ?_
  let e : Fin 3 → Fin n := fun a => ⟨i + a, by omega⟩
  have he : Function.Injective e := fun a b hab => Fin.ext (by simpa [e] using hab)
  have hi (y : Fin n → X) : act r i y ∘ e = act (n := 3) r 0 (y ∘ e) := act_comp r he rfl rfl y
  have hj (y : Fin n → X) : act r j y ∘ e = act (n := 3) r 1 (y ∘ e) :=
    act_comp (m := 3) (a := 1) r he (Fin.ext h) (Fin.ext (congrArg (· + 1) h)) y
  by_cases hk : k ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hk
    refine congrFun (?_ : (act r i (act r j (act r i x))) ∘ e =
      (act r j (act r i (act r j x))) ∘ e) a
    rw [hi, hj, hi, hj, hi, hj]
    exact Equiv.congr_fun hr (x ∘ e)
  · have h1 : k ≠ left i := fun h' => hk ⟨0, h'.symm⟩
    have h2 : k ≠ right i := fun h' => hk ⟨1, h'.symm⟩
    have h3 : k ≠ left j := fun h' => hk ⟨1, (Fin.ext h : e 1 = left j).trans h'.symm⟩
    have h4 : k ≠ right j := fun h' =>
      hk ⟨2, (Fin.ext (congrArg (· + 1) h) : e 2 = right j).trans h'.symm⟩
    simp only [Equiv.Perm.mul_apply, act_of_ne r h1 h2, act_of_ne r h3 h4]

/-- The action of the braid group on `n` strands on the `n`-tuples of elements of `X` that a
set-theoretical solution `r` of the Yang–Baxter equation gives: the Artin generator `σ i` acts by
`r` in the places `i` and `i + 1`.

See more: standard textbooks
Convention: the places are numbered from 0; permutations multiply by composition, as in Mathlib. -/
def braidAction {r : X × X ≃ X × X} (hr : IsSolution r) (n : ℕ) :
    BraidGroup n →* Equiv.Perm (Fin n → X) :=
  BraidGroup.lift (act r) (act_comm r) (act_braid hr)

end Published2.SetYangBaxter
