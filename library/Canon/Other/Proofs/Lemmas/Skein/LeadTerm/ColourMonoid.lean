import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Colour
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finsupp.PWO
import Mathlib.GroupTheory.Finiteness

/-!
# The monoid of colours is finitely generated

A colour together with the numbers of ends that close on the sides, and the two slacks of their
bounds, is a solution in natural numbers of linear equations. Such solutions are closed under
differences, so Dickson's lemma makes them a finitely generated monoid; the colours are its image.
The monoid is also saturated: a difference of two colours with a multiple that is a colour is one.

## Main results

* `Canon.Skein.LeadTerm.colourings_vanishing_fg`
* `Canon.ChordCalculus.colours_fg`
* `Canon.ChordCalculus.colours_saturated`
-/

namespace Canon.Skein.LeadTerm

variable {κ : Type*} [Finite κ] {n : ℕ} (band : Fin n → κ)

/-- The colourings that vanish on a set of boundaries form a finitely generated monoid. -/
theorem colourings_vanishing_fg (Z : Set (Fin (n + 1))) (M : AddSubmonoid (κ ⊕ Fin (n + 1) → ℕ))
    (hM : ∀ c, c ∈ M ↔ c ∈ colourings band ∧ ∀ j ∈ Z, c (.inr j) = 0) : M.FG := by
  let S : AddSubmonoid ((κ ⊕ Fin (n + 1)) ⊕ Fin n × Fin 3 → ℕ) :=
    { carrier := {x | x (.inl (.inr 0)) = 0 ∧ x (.inl (.inr (Fin.last n))) = 0 ∧
        (∀ v : Fin n, x (.inr (v, 0)) + x (.inr (v, 1)) = x (.inl (.inr v.castSucc)) ∧
          x (.inr (v, 0)) + x (.inr (v, 2)) = x (.inl (.inl (band v))) ∧
          x (.inl (.inr v.succ)) + 2 * x (.inr (v, 0)) =
            x (.inl (.inr v.castSucc)) + x (.inl (.inl (band v)))) ∧
        ∀ j ∈ Z, x (.inl (.inr j)) = 0}
      zero_mem' := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
      add_mem' := by
        rintro x y ⟨x₁, x₂, x₃, x₄⟩ ⟨y₁, y₂, y₃, y₄⟩
        refine ⟨by simp [x₁, y₁], by simp [x₂, y₂], fun v => ?_,
          fun j hj => by simp [x₄ j hj, y₄ j hj]⟩
        have := x₃ v
        have := y₃ v
        simp only [Pi.add_apply]
        omega }
  have hS : S.FG := by
    refine AddSubmonoid.fg_of_subtractive ?_
    rintro x ⟨x₁, x₂, x₃, x₄⟩ y ⟨h₁, h₂, h₃, h₄⟩
    simp only [Pi.add_apply] at h₁ h₂ h₃ h₄
    refine ⟨by omega, by omega, fun v => ?_, fun j hj => by
      have := h₄ j hj
      omega⟩
    have := x₃ v
    have := h₃ v
    omega
  let π : ((κ ⊕ Fin (n + 1)) ⊕ Fin n × Fin 3 → ℕ) →+ (κ ⊕ Fin (n + 1) → ℕ) :=
    { toFun := fun x i => x (.inl i), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : M = S.map π := by
    ext c
    rw [hM, AddSubmonoid.mem_map]
    constructor
    · rintro ⟨⟨c₁, c₂, c₃⟩, hZ⟩
      choose k hk₁ hk₂ hk₃ using c₃
      refine ⟨Sum.elim c fun p =>
        ![k p.1, c (.inr p.1.castSucc) - k p.1, c (.inl (band p.1)) - k p.1] p.2,
        ⟨c₁, c₂, fun v => ?_, hZ⟩, rfl⟩
      have := hk₁ v
      have := hk₂ v
      have := hk₃ v
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega
    · rintro ⟨x, ⟨x₁, x₂, x₃, x₄⟩, rfl⟩
      refine ⟨⟨x₁, x₂, fun v => ⟨x (.inr (v, 0)), ?_⟩⟩, x₄⟩
      have := x₃ v
      simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      omega
  exact this ▸ hS.map π

omit [Finite κ] in
/-- A difference of two colourings with a positive multiple that is a colouring is a colouring. -/
theorem colourings_saturated {N : ℕ} (hN : 0 < N) {x v : κ ⊕ Fin (n + 1) → ℕ}
    (hv : v ∈ colourings band) (hvx : v + x ∈ colourings band) (hNx : N • x ∈ colourings band) :
    x ∈ colourings band := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · simpa [hv.1] using hvx.1
  · simpa [hv.2.1] using hvx.2.1
  obtain ⟨a, -, -, ha⟩ := hv.2.2 i
  obtain ⟨b, -, -, hb⟩ := hvx.2.2 i
  obtain ⟨c, hc₁, hc₂, hc⟩ := hNx.2.2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb hc hc₁ hc₂
  -- the number of closing ends is the difference, and `N` times it is that of the multiple
  have hdiff : (x (.inr i.succ) : ℤ) + 2 * ((b : ℤ) - a) =
      x (.inr i.castSucc) + x (.inl (band i)) := by omega
  have hcz : (N : ℤ) * x (.inr i.succ) + 2 * c =
      N * x (.inr i.castSucc) + N * x (.inl (band i)) := by exact_mod_cast hc
  have hc' : (N : ℤ) * ((b : ℤ) - a) = c := by
    have h : (N : ℤ) * (2 * ((b : ℤ) - a)) = 2 * c := by
      rw [eq_sub_of_add_eq' hdiff, mul_sub, mul_add]
      omega
    rw [mul_left_comm] at h
    omega
  have hN' : (0 : ℤ) < N := Int.natCast_pos.2 hN
  have h₀ : (0 : ℤ) ≤ (b : ℤ) - a :=
    nonneg_of_mul_nonneg_right (hc' ▸ Int.natCast_nonneg c) hN'
  have h₁ : (b : ℤ) - a ≤ x (.inr i.castSucc) :=
    le_of_mul_le_mul_left (hc' ▸ (by exact_mod_cast hc₁)) hN'
  have h₂ : (b : ℤ) - a ≤ x (.inl (band i)) :=
    le_of_mul_le_mul_left (hc' ▸ (by exact_mod_cast hc₂)) hN'
  exact ⟨b - a, by omega, by omega, by omega⟩

end Canon.Skein.LeadTerm

namespace Canon.ChordCalculus

variable {β : Type*} [Fintype β]

/-- The colours form a finitely generated monoid. -/
theorem colours_fg {pos : β × Bool → ℕ} (hpos : Function.Injective pos) (disc : β × Bool → ℕ) :
    (colours hpos disc).FG :=
  Skein.LeadTerm.colourings_vanishing_fg (bandAt hpos)
    {j | IsDiscBoundary pos disc j} _ fun _ => Iff.rfl

/-- A difference of two colours with a positive multiple that is a colour is a colour. -/
theorem colours_saturated {pos : β × Bool → ℕ} (hpos : Function.Injective pos)
    (disc : β × Bool → ℕ) {N : ℕ} (hN : 0 < N)
    {x v : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ} (hv : v ∈ colours hpos disc)
    (hvx : v + x ∈ colours hpos disc) (hNx : N • x ∈ colours hpos disc) :
    x ∈ colours hpos disc :=
  ⟨Skein.LeadTerm.colourings_saturated (bandAt hpos) hN hv.1 hvx.1 hNx.1, fun j hj => by
    simpa [hv.2 j hj] using hvx.2 j hj⟩

end Canon.ChordCalculus
