/-
Tests for braid words read on more strands.
-/
import Canon.Export.FiniteType.StrandInclusion
import Canon.Lemmas.Braid.MarkovWord
import Canon.Published2.Braid.Widen

/-!
# Tests for braid words read on more strands

Values on words; composition; products; the standard inclusion of braid groups; words of one braid
stay words of one braid; generators that do not occur.
-/

namespace Published2.Braid.WidenSanity

open _root_.Braid

/-- Value. The word `σ₀ σ₁⁻¹` on three strands, read on five strands. -/
theorem widen_three_five :
    widen (show 3 ≤ 5 by decide) [(0, true), (1, false)] = [(0, true), (1, false)] := by
  decide

/-- Property. On the same number of strands the word does not change. -/
theorem widen_refl {k : ℕ} (w : List (Fin (k - 1) × Bool)) : widen le_rfl w = w :=
  List.map_id w

/-- Property. Strands can be added in two steps. -/
theorem widen_widen {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) (w : List (Fin (k - 1) × Bool)) :
    widen h' (widen h w) = widen (h.trans h') w :=
  List.map_map

/-- Property. A product of two words is read factor by factor. -/
theorem widen_append {k m : ℕ} (h : k ≤ m) (w w' : List (Fin (k - 1) × Bool)) :
    widen h (w ++ w') = widen h w ++ widen h w' :=
  List.map_append

/-- Property. Different words stay different. -/
theorem widen_injective {k m : ℕ} (h : k ≤ m) : Function.Injective (widen h) :=
  List.map_injective_iff.2 fun _ _ hab => Prod.ext
    (Fin.castLE_injective _ (Prod.mk.inj hab).1) (Prod.mk.inj hab).2

/-- Link. The braid of a word read on one more strand is its image under the standard inclusion of
braid groups. -/
theorem mk_widen_succ {k : ℕ} (w : List (Fin (k - 1) × Bool)) :
    BraidGroup.mk (k + 1) (FreeGroup.mk (widen k.le_succ w)) =
      Export.strandInclusion k (BraidGroup.mk k (FreeGroup.mk w)) :=
  (BraidGroup.inclSucc_mk_mk k w).symm

/-- Property. Two words of one braid are words of one braid on more strands. -/
theorem mk_widen_eq {k m : ℕ} (h : k ≤ m) {w w' : List (Fin (k - 1) × Bool)}
    (hw : BraidGroup.mk k (FreeGroup.mk w) = BraidGroup.mk k (FreeGroup.mk w')) :
    BraidGroup.mk m (FreeGroup.mk (widen h w)) = BraidGroup.mk m (FreeGroup.mk (widen h w')) := by
  induction m, h using Nat.le_induction with
  | base => rwa [widen_refl, widen_refl]
  | succ m h ih =>
    rw [← widen_widen h m.le_succ, ← widen_widen h m.le_succ, mk_widen_succ, mk_widen_succ, ih]

/-- Non-example. The generator that crosses the last two of three strands is not a word on two
strands. -/
theorem ne_widen (w : List (Fin (2 - 1) × Bool)) :
    widen (show 2 ≤ 3 by decide) w ≠ [(1, true)] := by
  intro h
  have hmem : ((1 : Fin (3 - 1)), true) ∈ widen (show 2 ≤ 3 by decide) w := by
    rw [h]
    exact List.mem_singleton_self _
  obtain ⟨a, -, ha⟩ := List.mem_map.1 hmem
  have h1 : a.1.val = 1 := congrArg Fin.val (Prod.mk.inj ha).1
  have h2 := a.1.isLt
  omega

end Published2.Braid.WidenSanity
