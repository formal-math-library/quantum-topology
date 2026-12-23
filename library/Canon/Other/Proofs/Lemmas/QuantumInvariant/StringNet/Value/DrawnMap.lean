import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Assembly
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants

/-!
# Morphisms drawn by blocks

A morphism between lines of ends is drawn by blocks when, put among identities on a drawn line,
it gives the line drawn with these blocks as well. Such morphisms compose and go among identities.
A block with ends bent down through nested caps is one.

## Main definitions

* `Canon.StringNet.Block.IsDrawnBy`: morphisms drawn by blocks;
* `Canon.StringNet.Block.nestedCap`: the caps that close a word with the reversed word to its
  right;
* `Canon.StringNet.Block.bendBoth`: a block with ends on either side bent down.

## Main results

* `Canon.StringNet.Block.isDrawnBy_bendBoth`: a bent block is drawn by its block.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet.Block

open TuraevViro (reverseEnds)

universe v u x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type x} {F : κ → C}

/-- The morphism `g` is drawn by the blocks `S`: on every drawn line it gives a drawn line. -/
def IsDrawnBy {s t : List (TangleEnd κ)} (g : endsObject F s ⟶ endsObject F t)
    (S : List (Block F)) : Prop :=
  ∀ (l r : List (TangleEnd κ)) {T : List (Block F)}
    {v : 𝟙_ C ⟶ endsObject F (l ++ (s ++ r))},
    Drawn (l ++ (s ++ r)) T v → Drawn (l ++ (t ++ r)) (S ++ T) (v ≫ padEnds F l r g)

/-- A block is a morphism from the empty word drawn by itself. -/
theorem isDrawnBy_block (w : List (TangleEnd κ)) (φ : 𝟙_ C ⟶ endsObject F w) :
    IsDrawnBy (s := []) φ [⟨w, φ⟩] :=
  fun l r _ _ h => h.insert l r w φ

/-- A cap is drawn by no blocks. -/
theorem isDrawnBy_capEnd (a : TangleEnd κ) :
    IsDrawnBy (s := [a, a.flip]) (t := []) (capEnd F a) [] :=
  fun l r _ _ h => h.cap l r a

/-- An equality of words is drawn by no blocks. -/
theorem isDrawnBy_eqToHom {s t : List (TangleEnd κ)} (e : s = t) :
    IsDrawnBy (eqToHom (congrArg (endsObject F) e)) [] := by
  intro l r T v h
  refine h.of_heq (by rw [e]) ?_
  rw [padEnds_eqToHom F l r e]
  exact (comp_eqToHom_heq ..).symm

/-- Drawn morphisms compose, the blocks of the later one first. -/
theorem IsDrawnBy.comp {s t u : List (TangleEnd κ)} {g : endsObject F s ⟶ endsObject F t}
    {g' : endsObject F t ⟶ endsObject F u} {S S' : List (Block F)}
    (h : IsDrawnBy g S) (h' : IsDrawnBy g' S') : IsDrawnBy (g ≫ g') (S' ++ S) := by
  intro l r T v hv
  rw [padEnds_comp, ← Category.assoc, List.append_assoc]
  exact h' l r (h l r hv)

/-- A drawn morphism stays drawn among identities. -/
theorem IsDrawnBy.padEnds {s t : List (TangleEnd κ)} {g : endsObject F s ⟶ endsObject F t}
    {S : List (Block F)} (h : IsDrawnBy g S) (a b : List (TangleEnd κ)) :
    IsDrawnBy (Canon.padEnds F a b g) S := by
  intro l r T v hv
  have e : ∀ x : List (TangleEnd κ), l ++ ((a ++ (x ++ b)) ++ r) = (l ++ a) ++ (x ++ (b ++ r)) :=
    fun x => by simp
  have hd := h (l ++ a) (b ++ r)
    (hv.of_heq (v' := v ≫ eqToHom (congrArg (endsObject F) (e s))) (e s)
      (comp_eqToHom_heq ..).symm)
  refine hd.of_heq (e t).symm ?_
  exact endsComp_heq F (s := []) (s' := []) rfl (e s).symm (e t).symm (comp_eqToHom_heq ..)
    (padEnds_padEnds F a b l r g).symm

/-- A morphism from the empty word drawn by blocks draws them. -/
theorem IsDrawnBy.drawn {t : List (TangleEnd κ)} {g : 𝟙_ C ⟶ endsObject F t}
    {S : List (Block F)} (h : IsDrawnBy (s := []) g S) : Drawn t S g := by
  have hd := h [] [] Drawn.nil
  rw [List.append_nil S] at hd
  refine hd.of_heq (by simp) ?_
  exact (heq_of_eq (Category.id_comp _)).trans (padEnds_nil_nil (F := F) (s := []) g)

variable (F) in
/-- The caps that close a word with the reversed word to its right, the innermost first. -/
def nestedCap : ∀ s : List (TangleEnd κ), endsObject F (s ++ reverseEnds s) ⟶ endsObject F []
  | [] => 𝟙 _
  | a :: s =>
    eqToHom (congrArg (endsObject F)
      (by simp [reverseEnds] : a :: s ++ reverseEnds (a :: s) =
        [a] ++ ((s ++ reverseEnds s) ++ [a.flip]))) ≫
      Canon.padEnds F [a] [a.flip] (nestedCap s) ≫ capEnd F a

/-- Nested caps are drawn by no blocks. -/
theorem isDrawnBy_nestedCap : ∀ s : List (TangleEnd κ), IsDrawnBy (nestedCap F s) []
  | [] => by
    have := isDrawnBy_eqToHom (F := F) (rfl : ([] : List (TangleEnd κ)) = [])
    exact this
  | a :: s => (isDrawnBy_eqToHom (by simp [reverseEnds])).comp
      (((isDrawnBy_nestedCap s).padEnds [a] [a.flip]).comp (isDrawnBy_capEnd a))

omit [PivotalCategory C] in
/-- The reverse of the reversed word is the word. -/
theorem reverseEnds_reverseEnds : ∀ s : List (TangleEnd κ), reverseEnds (reverseEnds s) = s := by
  have hsnoc : ∀ (w : List (TangleEnd κ)) (b : TangleEnd κ),
      reverseEnds (w ++ [b]) = b.flip :: reverseEnds w := by
    intro w b
    induction w with
    | nil => rfl
    | cons c w ih => simp [reverseEnds, ih]
  intro s
  induction s with
  | nil => rfl
  | cons a s ih => simp [reverseEnds, hsnoc, ih]

/-- A block whose word begins and ends with bent ends: the ends of `s₁` on the left and of `s₂`
on the right are bent down. -/
def bendBoth (s₁ s₂ t : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (reverseEnds s₁ ++ (t ++ reverseEnds s₂))) :
    endsObject F (s₁ ++ s₂) ⟶ endsObject F t :=
  eqToHom (congrArg (endsObject F) (by simp : s₁ ++ s₂ = s₁ ++ ([] ++ s₂))) ≫
    Canon.padEnds F s₁ s₂ (s := []) φ ≫
      eqToHom (congrArg (endsObject F)
        (by simp : s₁ ++ ((reverseEnds s₁ ++ (t ++ reverseEnds s₂)) ++ s₂) =
          [] ++ ((s₁ ++ reverseEnds s₁) ++ (t ++ (reverseEnds s₂ ++ s₂))))) ≫
        Canon.padEnds F [] (t ++ (reverseEnds s₂ ++ s₂)) (nestedCap F s₁) ≫
          eqToHom (congrArg (endsObject F)
            (by simp [reverseEnds_reverseEnds] : [] ++ ([] ++ (t ++ (reverseEnds s₂ ++ s₂))) =
              t ++ ((reverseEnds s₂ ++ reverseEnds (reverseEnds s₂)) ++ []))) ≫
            Canon.padEnds F t [] (nestedCap F (reverseEnds s₂)) ≫
              eqToHom (congrArg (endsObject F) (by simp : t ++ ([] ++ []) = t))

/-- A bent block is drawn by its block. -/
theorem isDrawnBy_bendBoth (s₁ s₂ t : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (reverseEnds s₁ ++ (t ++ reverseEnds s₂))) :
    IsDrawnBy (bendBoth s₁ s₂ t φ) [⟨reverseEnds s₁ ++ (t ++ reverseEnds s₂), φ⟩] := by
  have h₁ := (isDrawnBy_block _ φ).padEnds s₁ s₂
  have h₂ := (isDrawnBy_nestedCap (F := F) s₁).padEnds [] (t ++ (reverseEnds s₂ ++ s₂))
  have h₃ := (isDrawnBy_nestedCap (F := F) (reverseEnds s₂)).padEnds t []
  exact IsDrawnBy.comp (S' := [⟨reverseEnds s₁ ++ (t ++ reverseEnds s₂), φ⟩])
    (isDrawnBy_eqToHom (by simp))
    (IsDrawnBy.comp h₁ (IsDrawnBy.comp (isDrawnBy_eqToHom (by simp))
      (IsDrawnBy.comp h₂ (IsDrawnBy.comp (isDrawnBy_eqToHom (by simp [reverseEnds_reverseEnds]))
        (IsDrawnBy.comp h₃ (isDrawnBy_eqToHom (by simp)))))))

end Canon.StringNet.Block
