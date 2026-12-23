/-
The named conjugates that fix the rim of the first hole, as twists of the surface group.
-/
import Canon.Surface.Wajnryb.Proofs.Relations.ChainAction
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Generators

/-!
# The conjugates that fix the first rim

In automorphisms of the surface group with the rules of the chain, the conjugate of the twist
round two holes to the other boundary circle is the twist along the lower circle round two holes,
and the one shifted by one hole is the twist along the upper circle round the second and third.

## Main results

* `Surface.Wajnryb.isChainAction_surfaceAut`
* `Surface.Wajnryb.otherWord_eq_surfaceAut`, `Surface.Wajnryb.lanternWord_zero_eq_surfaceAut`
-/

open Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

noncomputable section

namespace Surface.Wajnryb

variable {π : Type*} [Group π]

namespace IsBlockAction

variable {a : ℕ → MulAut π} {m u v p q r t : π} (h : IsBlockAction a m u v p q r t)
include h

/-- The conjugate to the other boundary circle multiplies the first two loops across on the left
by the product of the two lower loops. -/
theorem otherWord_apply {B : MulAut π} (hB : ∀ z ∈ [m, u, v, r, t], B z = z)
    (hp : B p = p * m * p⁻¹ * (q * u * q⁻¹) * p) (hq : B q = p * m * p⁻¹ * (q * u * q⁻¹) * q) :
    ∀ z ∈ [m, u, v, p, q, r, t], otherWord a z = B z := by
  obtain ⟨i1p, i2m, i2u, i3q, i4u, i4v, -, -⟩ := h.inv_moves
  have f1 : ∀ z ∈ [m, u, v, q, r, t], (a 1)⁻¹ z = z := fun z hz => h.inv_fix (h.one_fix z hz)
  have f2 : ∀ z ∈ [v, p, q, r, t], (a 2)⁻¹ z = z := fun z hz => h.inv_fix (h.two_fix z hz)
  have f3 : ∀ z ∈ [m, u, v, p, r, t], (a 3)⁻¹ z = z := fun z hz => h.inv_fix (h.three_fix z hz)
  have f4 : ∀ z ∈ [m, p, q, r, t], (a 4)⁻¹ z = z := fun z hz => h.inv_fix (h.four_fix z hz)
  simp only [MulAut.inv_def] at i1p i2m i2u i3q i4u i4v f1 f2 f3 f4
  simp [otherWord, otherMover, MulAut.inv_def, hB, hp, hq, h.zero_m, h.zero_u, h.zero_p, h.zero_q,
    h.zero_v, h.zero_r, h.zero_t, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q,
    h.three_fix, h.four_u, h.four_v, h.four_fix, i1p, i2m, i2u, i3q, i4u, i4v, f1, f2, f3, f4,
    mul_assoc]

/-- The conjugate shifted by one hole is the twist round the second and third holes. -/
theorem lanternWord_zero_apply {B : MulAut π} (hB : ∀ z ∈ [m, p, t], B z = z)
    (hu : B u = (u * v)⁻¹ * u * (u * v)) (hv : B v = (u * v)⁻¹ * v * (u * v))
    (hq : B q = q * (u * v)) (hr : B r = r * (u * v)) :
    ∀ z ∈ [m, u, v, p, q, r, t], lanternWord a 0 z = B z := by
  obtain ⟨i1p, i2m, i2u, i3q, i4u, i4v, i5r, -⟩ := h.inv_moves
  have f1 : ∀ z ∈ [m, u, v, q, r, t], (a 1)⁻¹ z = z := fun z hz => h.inv_fix (h.one_fix z hz)
  have f2 : ∀ z ∈ [v, p, q, r, t], (a 2)⁻¹ z = z := fun z hz => h.inv_fix (h.two_fix z hz)
  have f3 : ∀ z ∈ [m, u, v, p, r, t], (a 3)⁻¹ z = z := fun z hz => h.inv_fix (h.three_fix z hz)
  have f4 : ∀ z ∈ [m, p, q, r, t], (a 4)⁻¹ z = z := fun z hz => h.inv_fix (h.four_fix z hz)
  have f5 : ∀ z ∈ [m, u, v, p, q, t], (a 5)⁻¹ z = z := fun z hz => h.inv_fix (h.five_fix z hz)
  simp only [MulAut.inv_def] at i1p i2m i2u i3q i4u i4v i5r f1 f2 f3 f4 f5
  simp [lanternWord, skipMover, shiftMover, MulAut.inv_def, hB, hu, hv, hq, hr, h.zero_m,
    h.zero_u, h.zero_p, h.zero_q, h.zero_v, h.zero_r, h.zero_t, h.one_p, h.one_fix, h.two_m,
    h.two_u, h.two_fix, h.three_q, h.three_fix, h.four_u, h.four_v, h.four_fix, h.five_r,
    h.five_fix, i1p, i2m, i2u, i3q, i4u, i4v, i5r, f1, f2, f3, f4, f5, mul_assoc]

end IsBlockAction

variable {g : ℕ}

/-- The values of a single twist of the surface group on the tuple. -/
theorem surfaceAut_one_apply {σ : Circle} (hσ : σ.Valid g) (l : ℕ) :
    Circle.surfaceAut hσ 1 ((universalTuple g).x l) =
        (σ.act g (σ.center (universalTuple g)) (universalTuple g)).x l ∧
      Circle.surfaceAut hσ 1 ((universalTuple g).s l) =
        (σ.act g (σ.center (universalTuple g)) (universalTuple g)).s l := by
  have e := surfaceAut_apply hσ 1 l
  rwa [zpow_one] at e

/-- The twists of the surface group along rims, gaps and the circle round two holes obey the
rules of the chain. -/
theorem isChainAction_surfaceAut (a : ℕ → MulAut (SurfaceGroup g)) (hg : 2 ≤ g)
    (h0 : ∀ h, a 0 = Circle.surfaceAut (σ := .upper 0 2) (g := g) h 1)
    (hodd : ∀ k, ∀ h, a (2 * k + 1) = Circle.surfaceAut (σ := .rim k) (g := g) h 1)
    (heven : ∀ k, ∀ h, a (2 * k + 2) = Circle.surfaceAut (σ := .gap k) (g := g) h 1) :
    IsChainAction g (universalTuple g) a := by
  have hc : (universalTuple g).x 0 * (universalTuple g).x 1 =
      (Circle.upper 0 2).center (universalTuple g) := by
    simp [Circle.center, prefixProd_succ]
  refine ⟨(isSupported_universalTuple g g le_rfl).2, fun k hk l _ => ?_, fun k hk l _ => ?_,
    fun k hk l hl => ?_, fun k hk l _ => ?_, fun l _ => ?_, fun l _ => ?_⟩
  · rw [hodd k hk]
    exact (surfaceAut_one_apply (σ := .rim k) hk l).1
  · rw [hodd k hk]
    refine (surfaceAut_one_apply (σ := .rim k) hk l).2.trans ?_
    simp only [Circle.act, Circle.center]
    split_ifs with h <;> simp [h]
  · rw [heven k hk]
    refine (surfaceAut_one_apply (σ := .gap k) hk l).1.trans ?_
    simp only [Circle.act, Circle.center]
    split_ifs <;> first | rfl | omega
  · rw [heven k hk]
    exact (surfaceAut_one_apply (σ := .gap k) hk l).2
  · rw [h0 ⟨Nat.zero_le _, hg⟩]
    refine (surfaceAut_one_apply (σ := .upper 0 2) ⟨Nat.zero_le _, hg⟩ l).1.trans ?_
    simp only [Circle.act, Nat.zero_le, true_and, hc]
  · rw [h0 ⟨Nat.zero_le _, hg⟩]
    refine (surfaceAut_one_apply (σ := .upper 0 2) ⟨Nat.zero_le _, hg⟩ l).2.trans ?_
    simp only [Circle.act, Nat.zero_le, true_and, hc]

namespace IsChainAction

variable {a : ℕ → MulAut (SurfaceGroup g)}

/-- An element of a subgroup generated by twists fixing `z` fixes `z`. -/
theorem word_fix {z : SurfaceGroup g} (hz : ∀ i ∈ [0, 1, 2, 3, 4, 5], a i z = z) :
    otherWord a z = z ∧ lanternWord a 0 z = z := by
  have hi : ∀ i ∈ [0, 1, 2, 3, 4, 5], (a i)⁻¹ z = z := fun i hi =>
    IsBlockAction.inv_apply_eq (hz i hi)
  simp only [MulAut.inv_def] at hi
  constructor <;> simp [otherWord, otherMover, lanternWord, shiftMover, skipMover,
    MulAut.inv_def, hz, hi]

/-- Beyond the third hole the first six twists fix the tuple. -/
theorem fix_beyond (h : IsChainAction g (universalTuple g) a) (hg : 3 ≤ g) {l : ℕ} (hl : 3 ≤ l)
    (hlg : l < g) : ∀ i ∈ [0, 1, 2, 3, 4, 5],
      a i ((universalTuple g).x l) = (universalTuple g).x l ∧
        a i ((universalTuple g).s l) = (universalTuple g).s l := by
  have hne : l ≠ 0 ∧ l ≠ 1 ∧ l ≠ 2 ∧ ¬l < 2 := by omega
  simp [h.zero_x l hlg, h.zero_s l hlg, h.odd_x 0 (by omega) l hlg, h.odd_s 0 (by omega) l hlg,
    h.odd_x 1 (by omega) l hlg, h.odd_s 1 (by omega) l hlg, h.odd_x 2 (by omega) l hlg,
    h.odd_s 2 (by omega) l hlg, h.even_x 0 (by omega) l hlg, h.even_s 0 (by omega) l hlg,
    h.even_x 1 (by omega) l hlg, h.even_s 1 (by omega) l hlg, hne]

end IsChainAction

/-- The values of a twist of the surface group decide equality with it. -/
theorem eq_surfaceAut {σ : Circle} (hσ : σ.Valid g) {f : MulAut (SurfaceGroup g)}
    (h : ∀ l < g, f ((universalTuple g).x l) = Circle.surfaceAut hσ 1 ((universalTuple g).x l) ∧
      f ((universalTuple g).s l) = Circle.surfaceAut hσ 1 ((universalTuple g).s l)) :
    f = Circle.surfaceAut hσ 1 := by
  refine MulEquiv.ext fun z => DFunLike.congr_fun (surfaceHom_ext (f := f.toMonoidHom)
    (f' := (Circle.surfaceAut hσ 1).toMonoidHom) (tuple_ext (fun l => ?_) fun l => ?_)) z <;>
    rcases lt_or_ge l g with hl | hl
  · exact (h l hl).1
  · simp [Tuple.map, (isSupported_universalTuple g l hl).1]
  · exact (h l hl).2
  · simp [Tuple.map, (isSupported_universalTuple g l hl).2]

/-- **The other boundary circle.** The conjugate is the twist along the lower circle round two
holes. -/
theorem otherWord_eq_surfaceAut {a : ℕ → MulAut (SurfaceGroup g)}
    (h : IsChainAction g (universalTuple g) a) (hg : 3 ≤ g)
    (hv : (Circle.lower 2).Valid g) :
    otherWord a = Circle.surfaceAut hv 1 := by
  refine eq_surfaceAut hv fun l hl => ?_
  rcases Nat.lt_or_ge l 3 with h3 | h3
  · have hc : (Circle.lower 2).center (universalTuple g) =
        (universalTuple g).s 0 * (universalTuple g).x 0 * ((universalTuple g).s 0)⁻¹ *
          ((universalTuple g).s 1 * (universalTuple g).x 1 * ((universalTuple g).s 1)⁻¹) := by
      simp [Circle.center, prefixProd_succ, Tuple.y]
    have key := (h.isBlockAction hg).otherWord_apply (B := Circle.surfaceAut hv 1)
      (by
        have h3s : Circle.surfaceAut hv 1 ((universalTuple g).s 3) = (universalTuple g).s 3 := by
          rw [(surfaceAut_one_apply hv 3).2]; rfl
        simp [surfaceAut_one_apply, h3s, Circle.act])
      (by rw [(surfaceAut_one_apply hv 0).2, hc]; simp [Circle.act])
      (by rw [(surfaceAut_one_apply hv 1).2, hc]; simp [Circle.act])
    interval_cases l <;> exact ⟨key _ (by simp), key _ (by simp)⟩
  · obtain ⟨hx, hs⟩ := surfaceAut_one_apply hv l
    rw [hx, hs, (IsChainAction.word_fix fun i hi => (h.fix_beyond hg h3 hl i hi).1).1,
      (IsChainAction.word_fix fun i hi => (h.fix_beyond hg h3 hl i hi).2).1]
    simp only [Circle.act, show ¬l < 2 by omega, if_false, and_self]

/-- **The shifted circle.** The conjugate is the twist along the upper circle round the second
and third holes. -/
theorem lanternWord_zero_eq_surfaceAut {a : ℕ → MulAut (SurfaceGroup g)}
    (h : IsChainAction g (universalTuple g) a) (hg : 3 ≤ g)
    (hv : (Circle.upper 1 3).Valid g) :
    lanternWord a 0 = Circle.surfaceAut hv 1 := by
  refine eq_surfaceAut hv fun l hl => ?_
  rcases Nat.lt_or_ge l 3 with h3 | h3
  · have hc : (Circle.upper 1 3).center (universalTuple g) =
        (universalTuple g).x 1 * (universalTuple g).x 2 := by
      simp [Circle.center, prefixProd_succ, mul_assoc]
    have key := (h.isBlockAction hg).lanternWord_zero_apply (B := Circle.surfaceAut hv 1)
      (by simp [surfaceAut_one_apply, Circle.act])
      (by rw [(surfaceAut_one_apply hv 1).1, hc]; simp [Circle.act])
      (by rw [(surfaceAut_one_apply hv 2).1, hc]; simp [Circle.act])
      (by rw [(surfaceAut_one_apply hv 1).2, hc]; simp [Circle.act])
      (by rw [(surfaceAut_one_apply hv 2).2, hc]; simp [Circle.act])
    interval_cases l <;> exact ⟨key _ (by simp), key _ (by simp)⟩
  · obtain ⟨hx, hs⟩ := surfaceAut_one_apply hv l
    rw [hx, hs, (IsChainAction.word_fix fun i hi => (h.fix_beyond hg h3 hl i hi).1).2,
      (IsChainAction.word_fix fun i hi => (h.fix_beyond hg h3 hl i hi).2).2]
    simp [Circle.act, show ¬l < 3 by omega]

end Surface.Wajnryb

end
