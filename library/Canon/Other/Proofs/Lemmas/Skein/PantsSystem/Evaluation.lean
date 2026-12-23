import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.CurveValue
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.SectionArc
import Mathlib.GroupTheory.Perm.Fin

/-!
# Values of the doubles of plane arcs

On the standard surface less chosen points of the rim take the values given by a sequence of
elements, one for each cut between items, and by values of the holes. A closed curve that runs on
the upper sheet to one point of the equator and on the lower sheet to another has as value the
quotient of the values of the two points. For two such curves crossing twice this gives the values
of their two smoothings, which a count of fixed points separates.

## Main results

* `Canon.StandardSurface.exists_itemValue`: the values.
* `Canon.StandardSurface.IsSeparated.smoothings`: the values of the smoothings are separated.
-/

noncomputable section

open Set TopologicalSpace
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Path.Homotopic (Quotient)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ} {G : Type*} [Group G]

/-- A chosen point left of an abscissa has every hole left of it. -/
theorem leftCount_eq_of_markAbscissa_lt {j : Fin p} {x : ℝ} (h : markAbscissa g p j < x) :
    leftCount g x = g := by
  rw [leftCount, Finset.filter_true_of_mem fun i _ => ?_, Finset.card_univ, Fintype.card_fin]
  have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  linarith [(markAbscissa_mem (g := g) j).1]

/-- Values on the paths of the surface less the chosen points from values of the cuts between
items and of the holes: on either sheet and over the plane slit upwards, or over a vertical line
slit downwards, nothing changes but by the values of the ends on the lower sheet. -/
theorem exists_itemValue (Q η : ℕ → G) (w : G) (hQ0 : Q 0 = 1)
    (hη : ∀ i < g, Commute (η i) (Q (i + 1) * (Q i)⁻¹)) (hQn : Commute w (Q (g + p)))
    (U : Opens (Surface g))
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ) :
    ∃ (Φ : ∀ x y : U, Quotient x y → G) (K : U → G), IsPathValue Φ ∧
      (∀ (x : U) (i : Fin g), incl (x : Surface g) 2 = 0 →
        factor g (some i) (incl (x : Surface g)) = 0 → K x = η i) ∧
      (∀ x : U, incl (x : Surface g) 2 = 0 → factor g none (incl (x : Surface g)) = 0 →
        K x = if 0 < (plane (x : Surface g)).2 then
          Q (itemsBelow g p (plane (x : Surface g)).1) * w *
            (Q (itemsBelow g p (plane (x : Surface g)).1))⁻¹
          else w) ∧
      (∀ (x y : U) (γ : Path x y), (∀ t, 0 ≤ incl (γ t : Surface g) 2) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = 1) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          Q (leftCount g (plane (y : Surface g)).1) *
            (Q (leftCount g (plane (x : Surface g)).1))⁻¹)) ∧
      ∀ (x y : U) (γ : Path x y), (∀ t, incl (γ t : Surface g) 2 ≤ 0) →
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            (plane (γ t : Surface g)).2 < 0) → Φ x y (mk γ) = K y * (K x)⁻¹) ∧
        ((∀ t, ∀ i : Fin g, (plane (γ t : Surface g)).1 = 3 * (((i : ℕ) : ℝ) + 1) →
            0 < (plane (γ t : Surface g)).2) → Φ x y (mk γ) =
          K y * (Q (leftCount g (plane (y : Surface g)).1) *
            (Q (leftCount g (plane (x : Surface g)).1))⁻¹) * (K x)⁻¹) := by
  obtain ⟨Φ, K, hK, hΦ, hu, hd⟩ := exists_surfaceValue (g := g) (p := p) (a := markAbscissa g p)
    (fun j => abs_lt.2 ⟨by linarith [(markAbscissa_mem (g := g) j).1,
        (Nat.cast_nonneg g : (0 : ℝ) ≤ g)], (markAbscissa_mem j).2⟩)
    Q η (fun j => (Q g)⁻¹ * (Q (if j = 0 then g else g + j) * w *
      (Q (if j = 0 then g else g + j))⁻¹) * Q g) w hQ0 hη (by simp [mul_assoc])
    (by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [if_pos rfl]
        rw [add_zero] at hQn
        calc _ = Q g * w * (Q g)⁻¹ := by group
          _ = w := by rw [← hQn.eq, mul_inv_cancel_right]
      · rw [if_neg hp.ne']
        calc _ = Q (g + p) * w * (Q (g + p))⁻¹ := by group
          _ = w := by rw [← hQn.eq, mul_inv_cancel_right]) U hU
  have hplane : ∀ (x : U) (o : Option (Fin g)), factor g o (incl (x : Surface g)) = 0 →
      factor g o !₂[(plane (x : Surface g)).1, (plane (x : Surface g)).2, 0] < 1 / 4 := by
    intro x o h
    refine lt_of_eq_of_lt ?_ (by norm_num : (0 : ℝ) < 1 / 4)
    cases o <;> simpa [factor, plane] using h
  refine ⟨Φ, K, hΦ, fun x i hx h => (hK x hx).trans (segmentGate_hole (hplane x _ h)),
    fun x hx h => (hK x hx).trans ((segmentGate_rim (hplane x _ h)).trans ?_), hu, hd⟩
  rcases eq_or_ne (countBelow (markAbscissa g p) (plane (x : Surface g)).1) 0 with h0 | h0
  · simp only [itemsBelow, h0, if_pos, add_zero]
    exact ite_congr rfl (fun _ => by group) fun _ => rfl
  · obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h0
    simp only [itemsBelow, leftCount_eq_of_markAbscissa_lt (Finset.mem_filter.1 hj).2, if_neg h0]
    exact ite_congr rfl (fun _ => by group) fun _ => rfl

/-- Inverses of conjugate elements are conjugate. -/
private theorem isConj_inv_inv {x y : G} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨t, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨t, by group⟩

/-- Four values are separated: the two words of the smoothings are not trivial, and neither
conjugate nor inverse up to conjugation to each other. -/
def IsSeparated (a b c d : G) : Prop :=
  a ≠ c ∧ b ≠ d ∧ d * c⁻¹ * b * a⁻¹ ≠ 1 ∧ b * c⁻¹ * d * a⁻¹ ≠ 1 ∧
    ¬IsConj (d * c⁻¹ * b * a⁻¹) (b * c⁻¹ * d * a⁻¹) ∧
    ¬IsConj (d * c⁻¹ * b * a⁻¹) (b * c⁻¹ * d * a⁻¹)⁻¹

namespace IsSeparated

variable {a b c d : G}

/-- Exchanging the second pair exchanges the smoothings. -/
theorem swap_right (h : IsSeparated a b c d) : IsSeparated a d c b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2.symm, h4, h3, fun e => h5 e.symm,
    fun e => h6 (by simpa only [inv_inv] using isConj_inv_inv e.symm)⟩

/-- Exchanging the first pair exchanges the smoothings up to conjugation. -/
theorem swap_left (h : IsSeparated a b c d) : IsSeparated c b a d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have c1 : IsConj (b * c⁻¹ * d * a⁻¹) (d * a⁻¹ * b * c⁻¹) :=
    isConj_iff.2 ⟨(b * c⁻¹)⁻¹, by group⟩
  have c2 : IsConj (d * c⁻¹ * b * a⁻¹) (b * a⁻¹ * d * c⁻¹) :=
    isConj_iff.2 ⟨(d * c⁻¹)⁻¹, by group⟩
  refine ⟨h1.symm, h2, fun e => h4 (isConj_one_left.1 (e ▸ c1)),
    fun e => h3 (isConj_one_left.1 (e ▸ c2)),
    fun e => h5 (c2.trans (e.symm.trans c1.symm)), fun e => h6 ?_⟩
  simpa only [inv_inv] using
    isConj_inv_inv ((c1.trans e).trans (isConj_inv_inv c2.symm)).symm

end IsSeparated

/-- Permutations of a finite type that fix different numbers of points are not conjugate. -/
theorem not_isConj_of_card_fixed_ne {α : Type*} [Fintype α] [DecidableEq α] {f h : Equiv.Perm α}
    (hne : (Finset.univ.filter fun i => f i = i).card ≠
      (Finset.univ.filter fun i => h i = i).card) :
    ¬IsConj f h := by
  rintro e
  obtain ⟨t, rfl⟩ := isConj_iff.1 e
  refine hne (Finset.card_bij (fun i _ => t i) (fun i hi => ?_) (fun i _ j _ e => t.injective e)
    fun i hi => ⟨t.symm i, ?_, t.apply_symm_apply i⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simp [hi]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact t.injective (by simpa using hi)

/-- A criterion by fixed points for permutations to be separated. -/
theorem IsSeparated.of_perm {n : ℕ} {a b c d : Equiv.Perm (Fin n)} (h₁ : a ≠ c) (h₂ : b ≠ d)
    (h₃ : d * c⁻¹ * b * a⁻¹ ≠ 1) (h₄ : b * c⁻¹ * d * a⁻¹ ≠ 1)
    (h₅ : (Finset.univ.filter fun i => (d * c⁻¹ * b * a⁻¹) i = i).card ≠
      (Finset.univ.filter fun i => (b * c⁻¹ * d * a⁻¹) i = i).card) :
    IsSeparated a b c d := by
  refine ⟨h₁, h₂, h₃, h₄, not_isConj_of_card_fixed_ne h₅, not_isConj_of_card_fixed_ne ?_⟩
  rwa [Finset.filter_congr fun i _ => show (b * c⁻¹ * d * a⁻¹)⁻¹ i = i ↔
    (b * c⁻¹ * d * a⁻¹) i = i by rw [Equiv.Perm.inv_eq_iff_eq]; exact eq_comm]

variable {U : Opens (Surface g)} {Φ : ∀ x y : U, Quotient x y → G} {K : U → G}

/-- A curve that runs on the upper sheet to `u`, on the lower to `u'` and back on the upper one,
over a domain where the value changes only on the lower sheet, by the values of the ends. -/
theorem curveValue_gates (hΦ : IsPathValue Φ) (f : C(ℝ, U))
    {s₀ u s₁ u' : ℝ} (h₀ : s₀ ≤ u) (h₁ : u ≤ s₁) (h₂ : s₁ ≤ u') (h₃ : u' ≤ s₀ + 1)
    (hup : ∀ {a b : ℝ}, uIcc a b ⊆ Icc s₀ u ∪ Icc u' (s₀ + 1) → curveValue Φ f a b = 1)
    (hdown : ∀ {a b : ℝ}, uIcc a b ⊆ Icc u u' → curveValue Φ f a b = K (f b) * (K (f a))⁻¹) :
    curveValue Φ f s₀ s₁ = K (f s₁) * (K (f u))⁻¹ ∧
      curveValue Φ f s₁ (s₀ + 1) = K (f u') * (K (f s₁))⁻¹ := by
  constructor
  · rw [← hΦ.curveValue_mul f s₀ u s₁,
      hup (a := s₀) (b := u) (by rw [uIcc_of_le h₀]; exact subset_union_left),
      hdown (a := u) (b := s₁) (by rw [uIcc_of_le h₁]; exact Icc_subset_Icc le_rfl h₂), mul_one]
  · rw [← hΦ.curveValue_mul f s₁ u' (s₀ + 1),
      hup (a := u') (b := s₀ + 1) (by rw [uIcc_of_le h₃]; exact subset_union_right),
      hdown (a := s₁) (b := u') (by rw [uIcc_of_le h₂]; exact Icc_subset_Icc h₁ le_rfl), one_mul]

/-- The smoothings of two curves with separated values at the ends have separated values. -/
theorem IsSeparated.smoothings {A₁ A₂ B₁ B₂ q : G} {a b c d : G} (h : IsSeparated a b c d)
    (hA₁ : A₁ = q * a⁻¹) (hA₂ : A₂ = c * q⁻¹) (hB₁ : B₁ = q * b⁻¹) (hB₂ : B₂ = d * q⁻¹) :
    B₂ * A₂⁻¹ * B₁⁻¹ * A₁ ≠ 1 ∧ B₁⁻¹ * A₂⁻¹ * B₂ * A₁ ≠ 1 ∧
      ¬IsConj (B₂ * A₂⁻¹ * B₁⁻¹ * A₁) (B₁⁻¹ * A₂⁻¹ * B₂ * A₁) ∧
      ¬IsConj (B₂ * A₂⁻¹ * B₁⁻¹ * A₁) (B₁⁻¹ * A₂⁻¹ * B₂ * A₁)⁻¹ := by
  have e1 : B₂ * A₂⁻¹ * B₁⁻¹ * A₁ = d * c⁻¹ * b * a⁻¹ := by
    rw [hA₁, hA₂, hB₁, hB₂]; group
  have e2 : B₁⁻¹ * A₂⁻¹ * B₂ * A₁ = b * c⁻¹ * d * a⁻¹ := by
    rw [hA₁, hA₂, hB₁, hB₂]; group
  rw [e1, e2]
  exact h.2.2

end Canon.StandardSurface

end
