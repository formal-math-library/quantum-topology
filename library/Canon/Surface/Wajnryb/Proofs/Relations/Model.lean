/-
The twists of the configuration on the standard surface and the automorphisms they induce.
-/
import Canon.Bridge.Proofs.Surface.ModelTwists
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.ClosedOriented
import Canon.Surface.Wajnryb.Proofs.Relations.ChainAction
import Canon.Surface.Wajnryb.Proofs.Relations.ModelChain

/-!
# The twists of the configuration on the standard surface

The twist round consecutive holes, the twist over a gap and the twist along a rim are left-handed
Dehn twists (`Canon.StandardSurface.exists_roundTwist`, `Canon.StandardSurface.exists_ovalTwist`),
and they induce on the loops of the standard surface the automorphisms of a chain action.

## Main results

* `Canon.StandardSurface.exists_chainTwists`: the twists of the configuration act as a chain.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation)

variable {g i j k : ℕ}

/-- **The twists of the configuration act as a chain.** -/
theorem exists_chainTwists (hg : 2 ≤ g) :
    ∃ (F : ℕ → _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : ℕ → MulAut (LoopGroup g)),
      (∀ n ≤ 2 * g,
        _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g n) (QuotientGroup.mk (F n)) ∧
        (F n : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) (a n)) ∧
      _root_.Surface.Wajnryb.IsChainAction g (loops g) a := by
  have key : ∀ n, ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      (n ≤ 2 * g → _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g n)
          (QuotientGroup.mk F) ∧ (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a) ∧
      (n = 0 → (∀ l, a ((loops g).x l) = if l < 2 then
            ((loops g).x 0 * (loops g).x 1)⁻¹ * (loops g).x l * ((loops g).x 0 * (loops g).x 1)
          else (loops g).x l) ∧
        ∀ l, a ((loops g).s l) =
          if l < 2 then (loops g).s l * ((loops g).x 0 * (loops g).x 1) else (loops g).s l) ∧
      (∀ k < g, n = 2 * k + 1 → (∀ l, a ((loops g).x l) = (loops g).x l) ∧
        ∀ l, a ((loops g).s l) =
          if l = k then (loops g).s l * (loops g).x l else (loops g).s l) ∧
      ∀ k < g, n = 2 * k + 2 → (∀ l, a ((loops g).x l) =
          if l = k then (loops g).x l * (((loops g).s k)⁻¹ * (loops g).s (k + 1))
          else if l = k + 1 then
            (((loops g).s k)⁻¹ * (loops g).s (k + 1))⁻¹ * (loops g).x l
          else (loops g).x l) ∧
        ∀ l, a ((loops g).s l) = (loops g).s l := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_roundTwist (g := g) (show 0 < 2 by norm_num) hg
      have hm : (prefixProd (loops g).x 0)⁻¹ * prefixProd (loops g).x 2 =
          (loops g).x 0 * (loops g).x 1 := by
        rw [prefixProd_succ, prefixProd_succ, prefixProd_zero, one_mul, inv_one, one_mul]
      refine ⟨F, a, fun _ => ⟨h1, h2⟩, fun _ => ⟨fun l => ?_, fun l => ?_⟩,
        fun k _ h => by omega, fun k _ h => by omega⟩
      · simp only [hx, hm, zero_le, true_and]
      · simp only [hs, hm, zero_le, true_and]
    rcases Nat.lt_or_ge (2 * g) n with hbig | hle
    · exact ⟨1, 1, fun h => by omega, fun h => by omega, fun k hk h => by omega,
        fun k hk h => by omega⟩
    rcases stdCurve_cases g hn with ⟨m, rfl, e⟩ | ⟨m, hm, rfl, e⟩
    · have hmg : m < g := by omega
      obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_roundTwist (Nat.lt_succ_self m) hmg
      have hp : (prefixProd (loops g).x m)⁻¹ * prefixProd (loops g).x (m + 1) =
          (loops g).x m := by rw [prefixProd_succ, inv_mul_cancel_left]
      refine ⟨F, a, fun _ => ⟨e ▸ h1.of_isotopic (isotopic_roundCircle_rimCircle hmg), h2⟩,
        fun h => by omega, fun k hk h => ?_, fun k hk h => by omega⟩
      obtain rfl : k = m := by omega
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [hx, hp]
        split_ifs with hl
        · obtain rfl : l = k := by omega
          group
        · rfl
      · rw [hs, hp]
        by_cases hl : l = k
        · subst hl
          rw [if_pos ⟨le_rfl, Nat.lt_succ_self l⟩, if_pos rfl]
        · rw [if_neg (show ¬(k ≤ l ∧ l < k.succ) by omega), if_neg hl]
    · obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_ovalTwist (g := g) (k := m) (by omega) hm
      refine ⟨F, a, fun _ => ⟨e ▸ h1, h2⟩, fun h => by omega, fun k hk h => by omega,
        fun k hk h => ?_⟩
      obtain rfl : m = k + 1 := by omega
      refine ⟨fun l => ?_, hs⟩
      simp only [hx, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
  choose F a h1 h0 hodd heven using key
  refine ⟨F, a, h1,
    { s_top := loops_s_eq_one le_rfl
      odd_x := fun k hk l _ => (hodd _ k hk rfl).1 l
      odd_s := fun k hk l _ => (hodd _ k hk rfl).2 l
      even_x := fun k hk l _ => (heven _ k hk rfl).1 l
      even_s := fun k hk l _ => (heven _ k hk rfl).2 l
      zero_x := fun l _ => (h0 0 rfl).1 l
      zero_s := fun l _ => (h0 0 rfl).2 l }⟩

end Canon.StandardSurface

end
