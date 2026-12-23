/-
Tests for the Euler number of a Seifert fibration.
-/
import Canon.Published3.Seifert.EulerNumber
import Canon.Published3.Seifert.Orbifold
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Sections
import Mathlib.Tactic.NormNum

/-!
# The Euler number, tested

* Values: the Hopf fibration and the fibration of the Poincaré sphere.
* The Euler number of a symbol does not change when a pair `(α, β)` becomes `(α, β + α)` and `b`
  becomes `b - 1`, and it changes its sign with the direction of the fibres.
* All Seifert invariants of one fibration have the same Euler number, and it changes its sign with
  the orientation of the manifold.
* The Euler number can be read off the fundamental group, from any elements above the generators of
  the group of the base orbifold.
-/

namespace Published3.SeifertEulerNumberTest

open Published3.Seifert Manifold3
open FreeGroup (of)

/-- Value.  The Hopf fibration, with `b = -1` and no exceptional fibre, has Euler number `1`. -/
theorem hopf : symbolEulerNumber ⟨-1, true, 0, 0⟩ = 1 := by
  norm_num [symbolEulerNumber]

/-- Value.  The Poincaré sphere, with `b = -1` and the pairs `(2, 1)`, `(3, 1)`, `(5, 1)`, has Euler
number `-1 / 30`. -/
theorem poincare : symbolEulerNumber ⟨-1, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ = -1 / 30 := by
  norm_num [symbolEulerNumber]

/-- Another section outside the exceptional fibres gives other invariants with the same Euler
number. -/
theorem change_section (b : ℤ) (o : Bool) (g : ℕ) (P : Multiset (ℕ × ℤ)) (α : ℕ) (β : ℤ)
    (hα : α ≠ 0) :
    symbolEulerNumber ⟨b - 1, o, g, (α, β + α) ::ₘ P⟩ =
      symbolEulerNumber ⟨b, o, g, (α, β) ::ₘ P⟩ := by
  have : (α : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hα
  simp only [symbolEulerNumber, Multiset.map_cons, Multiset.sum_cons]
  push_cast
  field_simp
  ring

/-- The opposite direction of the fibres, with the pairs `(α, α - β)` and `-b - r` in place of `b`,
changes the sign. -/
theorem reverse (b : ℤ) (o : Bool) (g : ℕ) (P : Multiset (ℕ × ℤ)) (hP : ∀ p ∈ P, p.1 ≠ 0) :
    symbolEulerNumber ⟨-b - P.card, o, g, P.map fun p => (p.1, p.1 - p.2)⟩ =
      -symbolEulerNumber ⟨b, o, g, P⟩ := by
  induction P using Multiset.induction_on with
  | empty => simp [symbolEulerNumber]
  | cons p P ih =>
    have h := ih fun q hq => hP q (Multiset.mem_cons_of_mem hq)
    have : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hP p (Multiset.mem_cons_self _ _))
    simp only [symbolEulerNumber, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h ⊢
    push_cast at h ⊢
    rw [sub_div, div_self this]
    linarith

section Fibration

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I I' : SeifertSymbol}

/-- Property.  All Seifert invariants of a fibration have the same Euler number. -/
theorem eq_of_hasInvariants (h : S.HasInvariants o I) (h' : S.HasInvariants o I') :
    symbolEulerNumber I' = symbolEulerNumber I :=
  congrArg Neg.neg (h.iff.mp h').2.2.2

/-- Property.  The Euler number of a fibration changes its sign with the orientation of the
manifold. -/
theorem eq_neg_of_hasInvariants (h : S.HasInvariants o I) (h' : S.HasInvariants (-o) I') :
    symbolEulerNumber I' = -symbolEulerNumber I := by
  rw [eq_of_hasInvariants h.neg h']
  simp [symbolEulerNumber, neg_div, add_comm]

end Fibration

variable {o : Bool} {g r : ℕ}

/-- The invariants that belong to elements above the generators of the orbifold group, when every
relator `w` becomes the power `h ^ χ w` of the fibre `h`: the long relator is `h ^ b`, and the power
`a_i ^ α_i` is `h ^ (-β_i)`. -/
def liftedSymbol (α : Fin r → ℕ) (χ : FreeGroup (Generator g r o) → ℤ) : SeifertSymbol :=
  ⟨χ (orbifoldWord g r o), o, g, Finset.univ.val.map fun i => (α i, -χ (of (.a i) ^ α i))⟩

/-- Property.  The Euler number is an invariant of the fundamental group as an extension of the
orbifold group: if the element above the generator `x` is multiplied by `h ^ f x`, the exponent of a
word `w` changes by `φ w`, where `φ (u v) = φ u + ε(u) φ v` with the orientation character `ε`, and
the Euler number remains the same. -/
theorem independent (α : Fin r → ℕ) (hα : ∀ i, α i ≠ 0) (χ φ : FreeGroup (Generator g r o) → ℤ)
    (hφ : ∀ u v, φ (u * v) = φ u + (FreeGroup.lift Generator.sign u : ℤˣ) • φ v) :
    symbolEulerNumber (liftedSymbol α (χ + φ)) = symbolEulerNumber (liftedSymbol α χ) := by
  have e1 : φ 1 = 0 := by simpa using hφ 1 1
  have ep : ∀ L : List (FreeGroup (Generator g r o)),
      (∀ u ∈ L, FreeGroup.lift Generator.sign u = 1) → φ L.prod = (L.map φ).sum := fun L hL => by
    induction L with
    | nil => exact e1
    | cons u L ih =>
      rw [List.prod_cons, hφ, hL u List.mem_cons_self, one_smul,
        ih fun v hv => hL v (List.mem_cons_of_mem _ hv), List.map_cons, List.sum_cons]
  have ea : ∀ i, FreeGroup.lift Generator.sign (of (.a i : Generator g r o)) = 1 := fun i => by
    cases o <;> simp [Generator.sign]
  have h1 : ∀ i (n : ℕ), φ (of (.a i) ^ n) = n * φ (of (.a i)) := fun i n => by
    rw [← List.prod_replicate, ep _ fun u hu => (List.eq_of_mem_replicate hu).symm ▸ ea i]
    simp
  have ei : ∀ u, FreeGroup.lift Generator.sign u = 1 → φ u⁻¹ = -φ u := fun u hu => by
    have := hφ u u⁻¹
    rw [mul_inv_cancel, e1, hu, one_smul] at this
    linarith
  have el : ∀ {n} (f : Fin n → FreeGroup (Generator g r o)),
      (∀ i, FreeGroup.lift Generator.sign (f i) = 1) →
        φ (List.ofFn f).prod = ∑ i, φ (f i) := fun f hf => by
    rw [ep _ fun u hu => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu; exact hf i, List.map_ofFn,
      List.sum_ofFn]
    rfl
  have es : FreeGroup.lift Generator.sign
      (List.ofFn fun i : Fin r => of (.a i : Generator g r o)).prod = 1 := by
    rw [map_list_prod, List.map_ofFn]
    simp [Function.comp_def, ea]
  have h0 : φ (orbifoldWord g r o) = ∑ i, φ (of (.a i)) := by
    cases o
    · have h : ∀ j : Fin g, φ (of (.v j) ^ 2) = 0 := fun j => by
        rw [pow_two, hφ]
        simp [Generator.sign, Units.smul_def]
      rw [orbifoldWord, hφ, es, one_smul, el _ ea, el _ fun j => by simp [Generator.sign]]
      simp [h]
    · have h : ∀ j : Fin g,
          φ (of (.u j) * of (.v j) * (of (.u j))⁻¹ * (of (.v j))⁻¹) = 0 := fun j => by
        rw [hφ, hφ, hφ, ei _ (by simp [Generator.sign]), ei _ (by simp [Generator.sign])]
        simp [Generator.sign]
      rw [orbifoldWord, hφ, es, one_smul, el _ ea, el _ fun j => by simp [Generator.sign]]
      simp [h]
  have h2 : ∀ ψ : FreeGroup (Generator g r o) → ℤ, symbolEulerNumber (liftedSymbol α ψ) =
      -(ψ (orbifoldWord g r o) - ∑ i, (ψ (of (.a i) ^ α i) : ℚ) / α i) := fun ψ => by
    rw [symbolEulerNumber, liftedSymbol, Multiset.map_map, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg (fun x : ℚ => -(ψ (orbifoldWord g r o) + x))
      (Finset.sum_congr rfl fun i _ => ?_)
    simp [neg_div]
  rw [h2, h2]
  simp only [Pi.add_apply, h0, h1, Int.cast_add, add_div, Finset.sum_add_distrib]
  have h3 : ∀ i, ((α i * φ (of (.a i)) : ℤ) : ℚ) / α i = φ (of (.a i)) := fun i => by
    push_cast
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hα i))
  simp only [h3]
  push_cast
  ring

end Published3.SeifertEulerNumberTest
