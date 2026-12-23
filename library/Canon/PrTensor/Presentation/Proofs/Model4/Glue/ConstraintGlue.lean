import Canon.PrTensor.Presentation.Proofs.Model4.Glue.Constraint
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.Point

/-!
# Gluing comparisons of multimorphisms

On points with two added top elements, comparisons of two multimorphisms given on the old boxes
and on the boxes of the two last points, equal at the junction, are the restrictions of a
family on all boxes, provided composites through the junction determine transformations. The
family is invertible where the two given ones are.

## Main results

* `BraidedDualizability.BrTensModel.Multimorphism.exists_glue_compar`: the glued comparisons.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

/-- The inclusion of the two last points keeps the order. -/
theorem lastLe {I : Type} [Preorder I] {a b : WithTop PUnit.{1}} (h : a ≤ b) :
    LE.le (α := WithTop (WithTop I)) (Tail.lastPoints I a) (Tail.lastPoints I b) :=
  (Tail.lastPoints I).monotone h

namespace Multimorphism

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {S : SourceCells k (WithTop (WithTop I))} {D : Collage k (WithTop (WithTop I))}
  {Φ Ψ : Multimorphism S D}

/-- Composites through the junction determine transformations. -/
def DeterminesAtJunction (S : SourceCells k (WithTop (WithTop I))) : Prop :=
  ∀ x : WithTop I, S.Determines (j := junctionPoint I) (l := (⊤ : WithTop (WithTop I)))
    (coeLe (le_top : x ≤ ⊤)) le_top

variable (ol : ∀ x y : WithTop I, ∀ h : x ≤ y, Compar Φ Ψ (x : WithTop (WithTop I)) y (coeLe h))
  (la : ∀ a b : WithTop PUnit.{1}, ∀ h : a ≤ b,
    Compar Φ Ψ (Tail.lastPoints I a) (Tail.lastPoints I b) (lastLe h))

/-- Comparisons on the old boxes and on those of the two last points, equal at the junction, come
from comparisons on all boxes. -/
theorem exists_glue_compar (hS : DeterminesAtJunction S)
    (hol : ∀ {x y w : WithTop I} (h : x ≤ y) (h' : y ≤ w),
      Compatible (ol x y h) (ol y w h') (ol x w (h.trans h')))
    (hla : ∀ {a b c : WithTop PUnit.{1}} (h : a ≤ b) (h' : b ≤ c),
      Compatible (la a b h) (la b c h') (la a c (h.trans h')))
    (hmid : ol ⊤ ⊤ le_rfl = la firstOfLast firstOfLast le_rfl) :
    ∃ τ : ∀ i j h, Compar Φ Ψ i j h,
      (∀ {i j l} (h : i ≤ j) (h' : j ≤ l),
        Compatible (τ i j h) (τ j l h') (τ i l (h.trans h'))) ∧
      (∀ x y h, τ _ _ (coeLe h) = ol x y h) ∧
      (∀ a b h, τ _ _ (lastLe h) = la a b h) ∧
      ((∀ x y h, IsIso (ol x y h)) → (∀ a b h, IsIso (la a b h)) →
        ∀ i j h, IsIso (τ i j h)) := by
  let e : Compar Φ Ψ (junctionPoint I) ⊤ le_top := la firstOfLast ⊤ le_top
  let z : Compar Φ Ψ ⊤ ⊤ le_rfl := la ⊤ ⊤ le_rfl
  have hoe : Compatible (ol ⊤ ⊤ le_rfl) e e := by
    rw [hmid]
    exact hla (a := firstOfLast) (b := firstOfLast) (c := ⊤) le_rfl le_top
  have hez : Compatible e z e := hla (a := firstOfLast) (b := ⊤) (c := ⊤) le_top le_rfl
  choose c hc hc' using fun x : WithTop I ↦
    existsUnique_compatible (hS x) (hol (x := x) (y := ⊤) (w := ⊤) le_top le_rfl) hoe
  have hce : c ⊤ = e := (hc' ⊤ e hoe).symm
  let τ : ∀ i j h, Compar Φ Ψ i j h := fun i j h ↦ match i, j, h with
    | some x, some y, h => ol x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ => c x
    | none, none, _ => z
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  refine ⟨τ, fun {i j l} h h' ↦ ?_, fun _ _ _ ↦ rfl, fun a b h ↦ ?_, fun io il i j h ↦ ?_⟩
  · exact match i, j, l, h, h' with
    | some x, some y, some w, h, h' =>
      hol (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some x, some y, none, h, _ =>
      Compatible.of_cut_left (h := h) (h' := coeLe le_top) (h'' := le_top) (hS y)
        (hol (WithTop.coe_le_coe.1 h) le_top) (hc y) (hc x)
    | some x, none, none, _, _ =>
      Compatible.of_cut_right (h := coeLe le_top) (h' := le_top) (h'' := le_rfl) (hS x) (hc x)
        hez (hc x)
    | none, none, none, _, _ => hla (a := ⊤) (b := ⊤) (c := ⊤) le_rfl le_rfl
    | _, none, some w, _, h' => absurd h' (WithTop.not_top_le_coe w)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  · exact match a, b, h with
    | some ⟨⟩, some ⟨⟩, _ => hmid
    | some ⟨⟩, none, _ => hce
    | none, none, _ => rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  · exact match i, j, h with
    | some x, some y, h => io x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ =>
      haveI : IsIso (ol x ⊤ le_top) := io x ⊤ le_top
      haveI : IsIso (ol ⊤ ⊤ le_rfl) := io ⊤ ⊤ le_rfl
      haveI : IsIso e := il firstOfLast ⊤ le_top
      Compatible.isIso (hS x) (hol le_top le_rfl) hoe (hc x)
    | none, none, _ => il ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

end Multimorphism

end BraidedDualizability.BrTensModel

end
