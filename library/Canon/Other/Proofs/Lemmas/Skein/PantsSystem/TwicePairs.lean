import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Choices

/-!
# The values of the smoothings of bays and cuts with their partners

Curves over a bay and over the section below its hole, or over a cut and its dual, have values
that separate their two smoothings, whichever of their two points of the equator they pass first.

## Main results

* `Canon.StandardSurface.exists_values_bay`
* `Canon.StandardSurface.exists_values_cut`
-/

noncomputable section

open Set TopologicalSpace
open scoped unitInterval Manifold
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ}

/-- The numbers of items left of abscissae near the centre of a hole. -/
theorem itemsBelow_near_hole {i : ℕ} (hi : i < g) {x : ℝ}
    (hx : |x - 3 * ((i : ℝ) + 1)| < 3 / 2) :
    itemsBelow g p x = if 3 * ((i : ℝ) + 1) < x then i + 1 else i := by
  have hc : countBelow (markAbscissa g p) x = 0 := Finset.card_eq_zero.2
    (Finset.filter_eq_empty_iff.2 fun j _ => not_lt.2 (by
      have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
      linarith [(markAbscissa_mem (g := g) j).1, (abs_lt.1 hx).2]))
  rw [itemsBelow, hc, add_zero]
  exact leftCount_near_hole ⟨i, hi⟩ hx

variable {U : Opens (Surface g)}
  (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ)

/-- A curve in the surface less the marked points runs from `s₀` on the upper sheet to one of
two points of the equator, on the lower sheet past `s₁` to the other, and back on the upper. -/
def HasGates (f : C(ℝ, U)) (s₀ s₁ : ℝ) (e e' : ℝ × ℝ) : Prop :=
  ∃ u u', u ∈ Ioo s₀ s₁ ∧ u' ∈ Ioo s₁ (s₀ + 1) ∧
    (plane (f u : Surface g) = e ∧ plane (f u' : Surface g) = e' ∨
      plane (f u : Surface g) = e' ∧ plane (f u' : Surface g) = e) ∧
    (∀ t ∈ Icc s₀ u ∪ Icc u' (s₀ + 1), 0 ≤ incl (f t : Surface g) 2) ∧
    ∀ t ∈ Icc u u', incl (f t : Surface g) 2 ≤ 0

/-- The factors of the boundary circles at the horizontal coordinates of a point. -/
theorem factor_incl_eq_plane (x : Surface g) (o : Option (Fin g)) :
    factor g o (incl x) = factor g o !₂[(plane x).1, (plane x).2, 0] := by
  cases o <;> simp [factor, plane]

include hU

/-- A bay and the section below its hole: values that separate the smoothings and that are not
trivial on the bay. -/
theorem exists_values_bay {i : ℕ} (hi : 1 ≤ i) (hig : i < g) (hin : i + 2 ≤ g + p)
    {f f' : C(ℝ, U)} {s₀ s₁ t₀ t₁ : ℝ} (h₁ : f s₁ = f' t₁) {e e' d d' : ℝ × ℝ}
    (hf : ∀ (t : ℝ) (l : Fin g), (plane (f t : Surface g)).1 = 3 * (((l : ℕ) : ℝ) + 1) →
      (plane (f t : Surface g)).2 < 0)
    (hf' : ∀ (t : ℝ) (l : Fin g), (plane (f' t : Surface g)).1 = 3 * (((l : ℕ) : ℝ) + 1) →
      (plane (f' t : Surface g)).2 < 0)
    (hfg : HasGates f s₀ s₁ e e') (hf'g : HasGates f' t₀ t₁ d d')
    (he : factor g none !₂[e.1, e.2, 0] = 0 ∧ 0 < e.2 ∧ e.1 < 3 * ((i : ℝ) + 1) ∧
      |e.1 - 3 * ((i : ℝ) + 1)| < 3 / 2)
    (he' : factor g none !₂[e'.1, e'.2, 0] = 0 ∧ 0 < e'.2 ∧ 3 * ((i : ℝ) + 1) < e'.1 ∧
      |e'.1 - 3 * ((i : ℝ) + 1)| < 3 / 2)
    (hd : factor g (some ⟨i, hig⟩) !₂[d.1, d.2, 0] = 0)
    (hd' : factor g none !₂[d'.1, d'.2, 0] = 0 ∧ d'.2 < 0) :
    ∃ Ψ : ∀ x y : U, Quotient x y → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
      curveValue Ψ f s₀ (s₀ + 1) ≠ 1 ∧
      let A₁ := curveValue Ψ f s₀ s₁
      let A₂ := curveValue Ψ f s₁ (s₀ + 1)
      let B₁ := curveValue Ψ f' t₀ t₁
      let B₂ := curveValue Ψ f' t₁ (t₀ + 1)
      let w := B₂ * A₂⁻¹ * B₁⁻¹ * A₁
      let w' := B₁⁻¹ * A₂⁻¹ * B₂ * A₁
      w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  obtain ⟨Q, η, hQ0, hQn, hη, hsep⟩ := exists_bayChoice (n := g + p) hi hin
  obtain ⟨Φ, K, hΦ, hK, hK', hu, hd''⟩ :=
    exists_itemValue Q η rimValue hQ0 (fun m _ => hη m) hQn U hU
  have hA := exists_piece_values hΦ hu hd'' f (.inl hf) hfg
    (a := Q i * rimValue * (Q i)⁻¹) (c := Q (i + 1) * rimValue * (Q (i + 1))⁻¹)
    (fun x hx hxe => by
      rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, he.1]), hxe, if_pos he.2.1,
        itemsBelow_near_hole hig he.2.2.2, if_neg he.2.2.1.not_gt])
    (fun x hx hxe => by
      rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, he'.1]), hxe, if_pos he'.2.1,
        itemsBelow_near_hole hig he'.2.2.2, if_pos he'.2.2.1])
  have hB := exists_piece_values hΦ hu hd'' f' (.inl hf') hf'g (a := η i) (c := rimValue)
    (fun x hx hxe => hK x ⟨i, hig⟩ hx (by rw [factor_incl_eq_plane, hxe, hd]))
    (fun x hx hxe => by
      rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, hd'.1]), hxe, if_neg hd'.2.not_gt])
  refine ⟨Φ, hΦ, ?_, hsep.of_pieces hA (h₁ ▸ hB)⟩
  rw [← hΦ.curveValue_mul f s₀ s₁ (s₀ + 1)]
  exact mul_ne_one_of_pieces hsep.1 hA

/-- A cut and its dual: values that separate the smoothings and that are not trivial on the cut.
The dual ends on the outermost holes or on the segments past the neighbouring items. -/
theorem exists_values_cut {k : ℕ} (hk : 1 ≤ k) (hkn : k < g + p)
    {f f' : C(ℝ, U)} {s₀ s₁ t₀ t₁ : ℝ} (h₁ : f s₁ = f' t₁) {e e' d d' : ℝ × ℝ}
    (hf : ∀ (t : ℝ) (l : Fin g), (plane (f t : Surface g)).1 = 3 * (((l : ℕ) : ℝ) + 1) →
      (plane (f t : Surface g)).2 < 0)
    (hf' : ∀ (t : ℝ) (l : Fin g), (plane (f' t : Surface g)).1 = 3 * (((l : ℕ) : ℝ) + 1) →
      (plane (f' t : Surface g)).2 < 0)
    (hfg : HasGates f s₀ s₁ e e') (hf'g : HasGates f' t₀ t₁ d d')
    (he : factor g none !₂[e.1, e.2, 0] = 0 ∧ 0 < e.2 ∧ itemsBelow g p e.1 = k)
    (he' : factor g none !₂[e'.1, e'.2, 0] = 0 ∧ e'.2 < 0)
    (hd : if k = 1 then ∃ l : Fin g, (l : ℕ) = 0 ∧ factor g (some l) !₂[d.1, d.2, 0] = 0
      else factor g none !₂[d.1, d.2, 0] = 0 ∧ 0 < d.2 ∧ itemsBelow g p d.1 = k - 1)
    (hd' : if k + 1 = g + p then
        ∃ l : Fin g, (l : ℕ) = k ∧ factor g (some l) !₂[d'.1, d'.2, 0] = 0
      else factor g none !₂[d'.1, d'.2, 0] = 0 ∧ 0 < d'.2 ∧ itemsBelow g p d'.1 = k + 1) :
    ∃ Ψ : ∀ x y : U, Quotient x y → Equiv.Perm (Fin 5), IsPathValue Ψ ∧
      curveValue Ψ f s₀ (s₀ + 1) ≠ 1 ∧
      let A₁ := curveValue Ψ f s₀ s₁
      let A₂ := curveValue Ψ f s₁ (s₀ + 1)
      let B₁ := curveValue Ψ f' t₀ t₁
      let B₂ := curveValue Ψ f' t₁ (t₀ + 1)
      let w := B₂ * A₂⁻¹ * B₁⁻¹ * A₁
      let w' := B₁⁻¹ * A₂⁻¹ * B₂ * A₁
      w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  obtain ⟨Q, η, hQ0, hQn, hη, hsep⟩ := exists_cutChoice (n := g + p) hk hkn
  obtain ⟨Φ, K, hΦ, hK, hK', hu, hd''⟩ :=
    exists_itemValue Q η rimValue hQ0 (fun m _ => hη m) hQn U hU
  have hA := exists_piece_values hΦ hu hd'' f (.inl hf) hfg
    (a := Q k * rimValue * (Q k)⁻¹) (c := rimValue)
    (fun x hx hxe => by
      rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, he.1]), hxe, if_pos he.2.1, he.2.2])
    (fun x hx hxe => by
      rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, he'.1]), hxe, if_neg he'.2.not_gt])
  have hB := exists_piece_values hΦ hu hd'' f' (.inl hf') hf'g
    (a := if k = 1 then η 0 else Q (k - 1) * rimValue * (Q (k - 1))⁻¹)
    (c := if k + 1 = g + p then η k else Q (k + 1) * rimValue * (Q (k + 1))⁻¹)
    (fun x hx hxe => by
      split_ifs with h
      · obtain ⟨l, hl, hl'⟩ := (if_pos h).mp hd
        rw [hK x l hx (by rw [factor_incl_eq_plane, hxe, hl']), hl]
      · obtain ⟨hl, hy, hl'⟩ := (if_neg h).mp hd
        rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, hl]), hxe, if_pos hy, hl'])
    (fun x hx hxe => by
      split_ifs with h
      · obtain ⟨l, hl, hl'⟩ := (if_pos h).mp hd'
        rw [hK x l hx (by rw [factor_incl_eq_plane, hxe, hl']), hl]
      · obtain ⟨hl, hy, hl'⟩ := (if_neg h).mp hd'
        rw [hK' x hx (by rw [factor_incl_eq_plane, hxe, hl]), hxe, if_pos hy, hl'])
  refine ⟨Φ, hΦ, ?_, hsep.of_pieces hA (h₁ ▸ hB)⟩
  rw [← hΦ.curveValue_mul f s₀ s₁ (s₀ + 1)]
  exact mul_ne_one_of_pieces hsep.1 hA

end Canon.StandardSurface

end
