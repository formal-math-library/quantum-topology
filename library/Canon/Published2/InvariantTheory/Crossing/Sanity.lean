/-
Tests for the crossings of a perfect matching.
-/
import Canon.Published2.InvariantTheory.Crossing
import Canon.Published2.NoncrossingChords
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Circular.ZMod

/-!
# Tests for `Published2.InvariantTheory.PerfectMatching.IsCrossing`

* Values: the crossings of the matchings of four points.
* The sign of a matching in the Pfaffian of four points is negative exactly when its edges cross.
* Link: a matching without crossings is a noncrossing family of chords of a circle.
-/

namespace Published2.InvariantTheory.CrossingSanity

open PerfectMatching NoncrossingChords

/-- The only crossing of a matching of four points is that of `02` and `13`. -/
theorem isCrossing_iff_of_four (σ : PerfectMatching (Fin 4)) (a b : Fin 4) :
    σ.IsCrossing a b ↔ σ.partner 0 = 2 ∧ a = 0 ∧ b = 1 := by
  obtain ⟨f, hf, hne⟩ := σ
  have key : ∀ f : Fin 4 → Fin 4, (∀ i, f (f i) = i) → (∀ i, f i ≠ i) → ∀ a b,
      (a < b ∧ b < f a ∧ f a < f b ↔ f 0 = 2 ∧ a = 0 ∧ b = 1) := by
    decide +kernel
  exact key f hf hne a b

/-- In the Pfaffian of a skew-symmetric matrix of size four the product `x_{ij} x_{kl}`, `i < j` and
`k < l`, has the sign of the permutation `(i, j, k, l)`. It is negative exactly when the edges `ij`
and `kl` cross. -/
theorem sign_eq_neg_one_iff (σ : PerfectMatching (Fin 4)) (w : Equiv.Perm (Fin 4)) (h : w 0 < w 1)
    (h' : w 2 < w 3) (hσ : σ.partner (w 0) = w 1) (hσ' : σ.partner (w 2) = w 3) :
    Equiv.Perm.sign w = -1 ↔ σ.IsCrossing (w 0) (w 2) ∨ σ.IsCrossing (w 2) (w 0) := by
  have key : ∀ w : Equiv.Perm (Fin 4), w 0 < w 1 → w 2 < w 3 → (Equiv.Perm.sign w = -1 ↔
      w 0 < w 2 ∧ w 2 < w 1 ∧ w 1 < w 3 ∨ w 2 < w 0 ∧ w 0 < w 3 ∧ w 3 < w 1) := by decide +kernel
  rw [IsCrossing, IsCrossing, hσ, hσ', key w h h']

/-- Link. A matching of points on a circle has no crossing, in the linear order from some base point
on, exactly when its edges are a noncrossing family of chords. -/
theorem isNoncrossing_iff {n : ℕ} (σ : PerfectMatching (Fin n)) :
    IsNoncrossing (fun i => s(i, σ.partner i)) ↔ ∀ a b, ¬ σ.IsCrossing a b := by
  constructor
  · rintro h a b ⟨h1, h2, h3⟩
    exact h a b a (σ.partner a) b (σ.partner b) rfl rfl (Fin.sbtw_iff.2 (by omega))
      (Fin.sbtw_iff.2 (by omega))
  · intro h i j a b x y hi hj h1 h2
    have hij : ∀ {c d : Fin n} {k : Fin n}, s(k, σ.partner k) = s(c, d) → σ.partner c = d := by
      intro c d k hk
      rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, σ.involutive k]
    have key : ∀ {c d e f : Fin n}, σ.partner c = d → σ.partner e = f → c < e → e < d →
        ¬ d < f := by
      rintro c d e f rfl rfl h1 h2 h3
      exact h c e ⟨h1, h2, h3⟩
    have ha := hij hi
    have hb := hij (hi.trans Sym2.eq_swap)
    have hx := hij hj
    have hy := hij (hj.trans Sym2.eq_swap)
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · omega
    · exact key hy ha h2 h1 h1'
    · exact key ha hx h1 h1' h2'
    · exact key hx hb h1 h2 h2'
    · omega
    · omega
    · exact key hb hy h2 h2' h1'
    · omega
    · omega

end Published2.InvariantTheory.CrossingSanity
