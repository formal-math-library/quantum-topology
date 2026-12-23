/-
The laws of twists of a marked surface from the bounds on one family of curves.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Laws
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Fields
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Systole
import Mathlib.Computability.Primrec.List

/-!
# The laws of twists of a marked surface

The laws which do not speak of twists or band sums reduce to bounds for one family of curves in
the identity marking.  A bound for these becomes a bound of the laws by adding up to the argument
and adding a power which exceeds the elementary operations.

## Main definitions

* `NormalSurfaces.Conjugacy.boundHull`: the bound of the laws from the bound of the family.

## Main results

* `NormalSurfaces.Conjugacy.computable_boundHull`: this bound is computable.
* `NormalSurfaces.Conjugacy.MarkedSurface.twistLaws`: the laws.
* `NormalSurfaces.Conjugacy.MarkedSurface.weight_family_le`: weights are bounded by lengths.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- A monotone bound which exceeds the given one and the elementary operations. -/
def boundHull (g : ℕ → ℕ) (N : ℕ) : ℕ :=
  (∑ n ∈ Finset.range (N + 1), g n) + (N + 8) ^ (N + 8)

variable {g : ℕ → ℕ}

/-- The hull exceeds the bound. -/
theorem le_boundHull (g : ℕ → ℕ) (N : ℕ) : g N ≤ boundHull g N :=
  (Finset.single_le_sum (fun n _ => Nat.zero_le (g n)) (Finset.self_mem_range_succ N)).trans
    (Nat.le_add_right _ _)

/-- The hull exceeds the squares. -/
theorem sq_le_boundHull (g : ℕ → ℕ) (N : ℕ) : 2 * (2 * N + 1) ^ 2 ≤ boundHull g N := by
  calc 2 * (2 * N + 1) ^ 2 ≤ (N + 8) * (N + 8) ^ 2 := by nlinarith
    _ = (N + 8) ^ 3 := by ring
    _ ≤ (N + 8) ^ (N + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := Nat.le_add_left _ _

/-- The hull exceeds the argument. -/
theorem self_le_boundHull (g : ℕ → ℕ) (N : ℕ) : N ≤ boundHull g N :=
  ((Nat.le_add_right N 8).trans (Nat.le_self_pow (by omega) _)).trans (Nat.le_add_left _ _)

/-- The hull is monotone. -/
theorem monotone_boundHull (g : ℕ → ℕ) : Monotone (boundHull g) := fun _ _ h =>
  Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The hull exceeds the elementary operations. -/
theorem op_le_boundHull (g : ℕ → ℕ) {x y N : ℕ} (hx : x ≤ N) (hy : y ≤ N) :
    x ^ y ≤ boundHull g N ∧ x * y ≤ boundHull g N ∧ x + y + 2 ≤ boundHull g N := by
  have h : (N + 8) ^ (N + 8) ≤ boundHull g N := Nat.le_add_left _ _
  have h2 : (N + 8) ^ 2 ≤ (N + 8) ^ (N + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans ?_ h, le_trans (le_trans ?_ h2) h, le_trans (le_trans ?_ h2) h⟩
  · exact (Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.mul_le_mul hx hy).trans (by nlinarith)
  · nlinarith

/-- The hull of a computable bound is computable. -/
theorem computable_boundHull {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable₂ fun G => boundHull (g G) := by
  have hsum : Computable fun p : ℕ × ℕ => ∑ n ∈ Finset.range (p.2 + 1), g p.1 n := by
    refine (Computable.nat_rec (Computable.succ.comp Computable.snd) (Computable.const 0)
      (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + g p.1 q.1)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hg.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).to₂).of_eq fun p => ?_
    have key : ∀ k, Nat.rec 0 (fun n y => y + g p.1 n) k = ∑ n ∈ Finset.range k, g p.1 n := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Finset.sum_range_succ, ← ih]
    exact key (p.2 + 1)
  have hpow : Primrec fun p : ℕ × ℕ => (p.2 + 8) ^ (p.2 + 8) := by
    have h8 : Primrec fun p : ℕ × ℕ => p.2 + 8 :=
      Primrec.nat_add.comp Primrec.snd (Primrec.const 8)
    refine (Primrec.nat_rec' h8 (Primrec.const 1) (h := fun p q => q.2 * (p.2 + 8))
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (h8.comp Primrec.fst)).to₂).of_eq
      fun p => ?_
    generalize p.2 + 8 = a
    suffices ∀ k, Nat.rec 1 (fun _ y => y * a) k = a ^ k from this a
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ← ih]
  exact (Primrec.nat_add.to_comp.comp hsum hpow.to_comp).to₂

namespace MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {F₀ : Finset M.Curve} {H : ℕ}

/-- Weights on the family of a marking are those of the translated curve on the first family. -/
theorem weight_family (a : MulAut (SurfaceGroup G)) (c : M.Curve) :
    (M.curveData F₀).weight ((M.curveData F₀).family a) c =
      (M.curveData F₀).weight F₀ (a⁻¹ • c) := by
  show ∑ x ∈ F₀.image (a • ·), M.inter x c = ∑ x ∈ F₀, M.inter x (a⁻¹ • c)
  rw [Finset.sum_image fun x _ y _ h => smul_left_cancel a h]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← M.inter_smul a x (a⁻¹ • c), smul_inv_smul]

/-- **Weights are bounded by lengths**, from the bound in the identity marking. -/
theorem weight_family_le
    (hwt : ∀ c : M.Curve, (M.curveData F₀).weight F₀ c ≤ g H * classLength c.1)
    (a : MulAut (SurfaceGroup G)) (c : M.Curve) :
    (M.curveData F₀).weight ((M.curveData F₀).family a) c ≤
      boundHull g H * (M.curveData F₀).len a c := by
  rw [weight_family]
  exact (hwt _).trans (Nat.mul_le_mul_right _ (le_boundHull g H))

/-- **The laws of twists**, from the bounds on the first family and the laws of twists proper. -/
theorem twistLaws (hH : 3 * G - 3 ≤ H) (hcard : F₀.card ≤ H)
    (hlen : ∀ x ∈ F₀, classLength x.1 ≤ g H)
    (hfill : ∀ c : M.Curve, classLength c.1 ≤ g H * (M.curveData F₀).weight F₀ c)
    (hinter : ∀ {N} (c x : M.Curve), classLength c.1 ≤ N → classLength x.1 ≤ N →
      M.inter c x ≤ g N)
    (hconj : ∀ {N} (φ : MulAut (SurfaceGroup G)),
      (∀ x ∈ F₀, classLength (φ • x).1 ≤ N) → IsSmallOuter (g N) φ)
    {d : M.Curve → M.Curve → M.Curve → ℤ}
    (habs : ∀ {c x y}, M.inter c x ≠ 0 → M.inter c y ≠ 0 →
      (d c x y).natAbs ≤ H * (M.inter x y + 1))
    (hadd : ∀ {c x y z}, M.inter c x ≠ 0 → M.inter c y ≠ 0 → M.inter c z ≠ 0 →
      (d c x z - (d c x y + d c y z)).natAbs ≤ H)
    (hsmul : ∀ (φ : MulAut (SurfaceGroup G)) {c x y}, M.inter c x ≠ 0 → M.inter c y ≠ 0 →
      (d (φ • c) (φ • x) (φ • y)).natAbs ≤ (d c x y).natAbs + H)
    (htwist : ∀ {C}, (M.curveData F₀).IsMulti C → ∀ s : M.Curve → ℤ,
      ∃ φ : MulAut (SurfaceGroup G), (∀ x, (∀ c ∈ C, M.inter c x = 0) → φ • x = x) ∧
        ∀ c ∈ C, ∀ x y, M.inter c x ≠ 0 → M.inter c y ≠ 0 →
          (d c (φ • x) y - (d c x y - s c)).natAbs ≤ H)
    (hbands : ∀ {C}, (M.curveData F₀).IsMulti C → ∀ y, ∃ Z : Finset M.Curve,
      Z.card ≤ H * ((M.curveData F₀).weight C y + 1) ∧
      (∀ z ∈ Z, z ∈ C ∨ (M.curveData F₀).Off C z) ∧
      (∀ q, ∀ z ∈ Z, M.inter q z ≤ H * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x, x ∉ C → M.inter x y ≤ H * (((M.curveData F₀).weight C y + 1) *
        ∑ z ∈ Z, M.inter x z + ∑ c ∈ C, M.inter c x * M.inter c y * ((d c x y).natAbs + 1)))
    (hmax : ∀ {C}, (M.curveData F₀).IsMulti C → (∀ c, ¬ (M.curveData F₀).Off C c) →
      ∃ m, ∀ c ∈ C, (M.curveData F₀).len m c ≤ g H) :
    TwistLaws (M.curveData F₀) H (boundHull g) d where
  le_f := self_le_boundHull g
  mono_f := monotone_boundHull g
  op_le_f := op_le_boundHull g
  small_mono := IsSmallOuter.mono
  small_inv := IsSmallOuter.inv
  len_smul := M.len_smul F₀
  one_le_len := M.one_le_len F₀
  len_mul_le := M.len_mul_le F₀
  inter_comm := M.inter_comm
  inter_self := M.inter_self
  inter_smul := M.inter_smul
  isMulti_iff _ := Iff.rfl
  card_le h := (card_le F₀ h).trans hH
  card_family _ := Finset.card_image_le.trans hcard
  len_family a x hx := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    show classLength (a⁻¹ • a • y).1 ≤ _
    rw [inv_smul_smul]
    exact (hlen y hy).trans (le_boundHull g H)
  len_le_weight a c := by
    rw [weight_family]
    exact (hfill (a⁻¹ • c)).trans (Nat.mul_le_mul_right _ (le_boundHull g H))
  inter_le a c x hc hx := by
    show M.inter c x ≤ _
    rw [← M.inter_smul a⁻¹ c x]
    exact (hinter _ _ hc hx).trans (le_boundHull g _)
  small_conj_of_len {N φ} a h := (hconj (a⁻¹ * φ * a) fun x hx => by
    rw [mul_smul, mul_smul]
    exact h (a • x) (Finset.mem_image_of_mem _ hx)).mono (le_boundHull g N)
  inter_le_of_fills {C c x P N} _ hc hx hfills hcN hxN _ := by
    rcases eq_or_ne ((M.curveData F₀).inter c x) 0 with h | h
    · exact h ▸ Nat.zero_le _
    refine (M.inter_le_of_systole F₀ P P 1 0 1 hc
      (.single ⟨hc, hx, h⟩) one_pos (fun e he => ?_) (by simpa using hcN) (by simpa using hxN)
      (le_refl N)).trans (sq_le_boundHull g N)
    have hoff : (M.curveData F₀).Off C e := by
      rcases Relation.ReflTransGen.cases_tail he with rfl | ⟨b, -, -, h, -⟩
      exacts [hc, h]
    obtain ⟨p, hp, hpe⟩ := hfills e hoff
    rw [one_mul, zero_mul, add_zero]
    exact (Nat.one_le_iff_ne_zero.2 hpe).trans
      (Finset.single_le_sum (f := fun y => (M.curveData F₀).inter y e)
        (fun y _ => Nat.zero_le _) hp)
  abs_twist_le := habs
  twist_add := hadd
  twist_smul := hsmul
  exists_twist := htwist
  exists_bands := hbands
  exists_marking_of_maximal hC h := (hmax hC h).imp fun _ hm c hc =>
    (hm c hc).trans (le_boundHull g H)

end MarkedSurface

end NormalSurfaces.Conjugacy

end
