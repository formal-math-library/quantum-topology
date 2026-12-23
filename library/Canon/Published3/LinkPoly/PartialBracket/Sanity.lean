/-
Tests for the Kauffman bracket of a partial smoothing.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Resolve
import Canon.LinkPoly.KauffmanBracket
import Canon.Published3.LinkPoly.PartialBracket
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the bracket of a partial smoothing

If all crossings are left, the sum is the Kauffman bracket; if none is left, it counts circles.  A
crossing that is left can be smoothed in two ways, with the weights `A` and `A⁻¹`, and a crossing
that is smoothed already can be removed from the diagram.
-/

namespace Published3

namespace PartialBracketSanity

open Diagram Finset

variable {R : Type*} [CommRing R] (A : Rˣ) (D : PD)

/-- Value. If no crossing is smoothed yet, the bracket is the Kauffman bracket of the diagram. -/
theorem partialBracket_univ (s : D.State) :
    partialBracket A D univ s = LinkPoly.bracketAt A D := by
  rw [partialBracket, LinkPoly.bracketAt, powerset_univ]
  refine Finset.sum_bij' (fun T _ c => decide (c ∈ T)) (fun t _ => univ.filter fun c => t c = true)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun T _ => by simp) (fun t _ => by simp)
    fun T _ => ?_
  simp only [mem_univ, if_true, decide_eq_true_eq, decide_eq_false_iff_not, filter_univ_mem,
    filter_notMem_eq_sdiff]

/-- Value. If all crossings are smoothed, only the circles of the state count. -/
theorem partialBracket_empty (s : D.State) :
    partialBracket A D ∅ s = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  simp [partialBracket]

/-- Property. At a crossing that is left, the bracket is `A` times the bracket with the
`A`-smoothing there plus `A⁻¹` times the bracket with the `B`-smoothing. -/
theorem partialBracket_insert {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L) (s : D.State) :
    partialBracket A D (insert c L) s =
      (A : R) * partialBracket A D L (Function.update s c false) +
        ((A⁻¹ : Rˣ) : R) * partialBracket A D L (Function.update s c true) := by
  have hT : ∀ {T}, T ∈ L.powerset → c ∉ T := fun hT h => hc (mem_powerset.1 hT h)
  rw [partialBracket, sum_powerset_insert hc, partialBracket, partialBracket, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T h => ?_
    have hs : (fun x => if x ∈ insert c L then decide (x ∈ T) else s x) =
        fun x => if x ∈ L then decide (x ∈ T) else Function.update s c false x := by
      funext x
      by_cases hx : x = c
      · subst hx
        simp [hc, hT h]
      · simp [hx]
    rw [hs, insert_sdiff_of_notMem _ (hT h), card_insert_of_notMem fun h' => hc (mem_sdiff.1 h').1]
    ring
  · refine sum_congr rfl fun T h => ?_
    have hs : (fun x => if x ∈ insert c L then decide (x ∈ insert c T) else s x) =
        fun x => if x ∈ L then decide (x ∈ T) else Function.update s c true x := by
      funext x
      by_cases hx : x = c
      · subst hx
        simp [hc]
      · simp [hx]
    rw [hs, insert_sdiff_insert, sdiff_insert_of_notMem hc, card_insert_of_notMem (hT h)]
    ring

/-- The crossings that are left when the crossing `c` is removed, as crossings of `D`. -/
def keep (c : D.Crossing) (b : Bool) : (D.resolve c b).Crossing → D.Crossing := PD.skip c

theorem keep_injective (c : D.Crossing) (b : Bool) : Function.Injective (keep D c b) :=
  PD.skip_injective c

/-- The crossings of a set `L` among those that are left when the crossing `c` is removed. -/
noncomputable def remaining (c : D.Crossing) (b : Bool) (L : Finset D.Crossing) :
    Finset (D.resolve c b).Crossing :=
  L.preimage (keep D c b) (keep_injective D c b).injOn

theorem mem_remaining {c : D.Crossing} {b : Bool} {L : Finset D.Crossing}
    {x : (D.resolve c b).Crossing} : x ∈ remaining D c b L ↔ keep D c b x ∈ L :=
  mem_preimage

/-- Property. A crossing that is smoothed already can be removed from the diagram. -/
theorem partialBracket_resolve {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L)
    (s : D.State) :
    partialBracket A D L s = partialBracket A (D.resolve c (s c)) (remaining D c (s c) L)
      fun x => s (keep D c (s c) x) := by
  have inj := keep_injective D c (s c)
  have himage : ∀ T, T ⊆ L → (remaining D c (s c) T).image (keep D c (s c)) = T := by
    intro T hT
    ext y
    rw [mem_image]
    refine ⟨fun ⟨x, hx, h⟩ => h ▸ (mem_remaining D).1 hx, fun hy => ?_⟩
    have hy' : y ≠ c := fun h => hc (hT (h ▸ hy))
    have h : keep D c (s c) (PD.unskip c y hy') = y := PD.skip_unskip c y hy'
    exact ⟨PD.unskip c y hy', (mem_remaining D).2 (h.symm ▸ hy), h⟩
  have hcard : ∀ T, T ⊆ L → (remaining D c (s c) T).card = T.card := fun T hT => by
    conv_rhs => rw [← himage T hT, card_image_of_injective _ inj]
  rw [partialBracket, partialBracket]
  refine sum_bij' (fun T _ => remaining D c (s c) T) (fun T' _ => T'.image (keep D c (s c)))
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_powerset] at hT ⊢
    exact fun x h => (mem_remaining D).2 (hT ((mem_remaining D).1 h))
  · intro T' hT'
    rw [mem_powerset] at hT' ⊢
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact (mem_remaining D).1 (hT' hx)
  · exact fun T hT => himage T (mem_powerset.1 hT)
  · intro T' _
    ext x
    rw [mem_remaining, mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => inj h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  · intro T hT
    rw [mem_powerset] at hT
    have h1 : remaining D c (s c) L \ remaining D c (s c) T = remaining D c (s c) (L \ T) := by
      ext x
      simp only [mem_sdiff, mem_remaining]
    have h2 := PD.numCircles_resolve_of_eq D c (s c)
      (fun x => if x ∈ L then decide (x ∈ T) else s x) (if_neg hc)
    rw [h1, hcard _ sdiff_subset, hcard _ hT, ← h2]
    simp only [mem_remaining]
    rfl

/-- Value. If a single crossing is smoothed, the bracket is the Kauffman bracket of the diagram in
which that crossing is replaced by its smoothing. -/
theorem partialBracket_compl_singleton (c : D.Crossing) (s : D.State) :
    partialBracket A D {c}ᶜ s = LinkPoly.bracketAt A (D.resolve c (s c)) := by
  rw [partialBracket_resolve A D (by simp : c ∉ ({c}ᶜ : Finset D.Crossing)),
    ← partialBracket_univ A (D.resolve c (s c)) fun x => s (keep D c (s c) x)]
  congr 1
  ext x
  rw [mem_remaining, mem_compl, mem_singleton]
  exact iff_of_true (PD.skip_ne c x) (mem_univ x)

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- Example. The `A`-smoothing of one crossing of the Hopf link leaves a circle with a positive
curl, of bracket `-A ^ 3 * δ`, and the `B`-smoothing a circle with a negative curl, of bracket
`-A ^ (-3) * δ`; here `A = 2`, so that `δ = -2 ^ 2 - 2 ^ (-2)`. -/
theorem partialBracket_hopf :
    partialBracket two Example.hopf {(1 : Fin 2)} (fun _ => false) = -2 ^ 3 * (-2 ^ 2 - 51 ^ 2) ∧
      partialBracket two Example.hopf {(1 : Fin 2)} (fun _ => true) =
        -51 ^ 3 * (-2 ^ 2 - 51 ^ 2) := by
  decide

end PartialBracketSanity

end Published3
