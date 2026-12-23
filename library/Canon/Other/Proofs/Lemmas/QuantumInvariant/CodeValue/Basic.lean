import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarWords
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.FinCases

/-!
# Values of crossing codes that are invariant under the moves of Heegaard diagrams

Two families of circles on a surface give a code: numbered crossings, the list of those on each
circle in its direction, and their signs. A value of codes that does not see numbering, starting
points and directions, is unchanged by a bigon and by slides of either family between planar codes
and is
multiplied by fixed scalars when a handle or a circle without crossings is added gives an
invariant of three-manifolds. A code is planar when the surface cut along the lower circles,
drawn from the code, is: each lower circle leaves the cyclic words of its two sides.

## Main definitions

* `Canon.CrossingCode`: codes;
* `Canon.CrossingCode.sideWords`, `Canon.CrossingCode.IsPlanarPair`: both families cut the
  surface of the code into planar pieces;
* `Canon.CrossingCode.IsBigon`, `Canon.CrossingCode.IsSlide`: the moves;
* `Canon.CodeValue`: invariant values of codes, and `Canon.CodeValue.swap`.
-/

noncomputable section

namespace Canon

/-- A code of crossings of `g` upper and `g'` lower circles. -/
structure CrossingCode (g g' n : ℕ) where
  /-- The crossings on each upper circle. -/
  upper : Fin g → List (Fin n)
  /-- The crossings on each lower circle. -/
  lower : Fin g' → List (Fin n)
  /-- Whether the lower velocity followed by the upper one is a positive frame. -/
  isPositive : Fin n → Bool

namespace CrossingCode

variable {g g' n n₁ : ℕ}

/-- Each crossing lies once on one upper and once on one lower circle. -/
structure IsSimple (c : CrossingCode g g' n) : Prop where
  /-- No upper list repeats a crossing. -/
  nodup_upper : ∀ i, (c.upper i).Nodup
  /-- No lower list repeats a crossing. -/
  nodup_lower : ∀ j, (c.lower j).Nodup
  /-- Each crossing lies on one upper circle. -/
  existsUnique_upper : ∀ p, ∃! i, p ∈ c.upper i
  /-- Each crossing lies on one lower circle. -/
  existsUnique_lower : ∀ p, ∃! j, p ∈ c.lower j

/-- The code with the two families exchanged, on the reversed surface. -/
def swap (c : CrossingCode g g' n) : CrossingCode g' g n :=
  ⟨c.lower, c.upper, c.isPositive⟩

theorem IsSimple.swap {c : CrossingCode g g' n} (h : c.IsSimple) : c.swap.IsSimple :=
  ⟨h.2, h.1, h.4, h.3⟩

/-- Reversing one upper circle changes the signs of its crossings. -/
def reverseUpper (c : CrossingCode g g' n) (i : Fin g) : CrossingCode g g' n :=
  ⟨Function.update c.upper i (c.upper i).reverse, c.lower,
    fun p => bif decide (p ∈ c.upper i) then !c.isPositive p else c.isPositive p⟩

/-- Reversing one lower circle changes the signs of its crossings. -/
def reverseLower (c : CrossingCode g g' n) (j : Fin g') : CrossingCode g g' n :=
  ((c.swap).reverseUpper j).swap

/-- A handle added: one new crossing of a new upper and a new lower circle. -/
def addHandle (c : CrossingCode g g' n) (σ : Bool) : CrossingCode (g + 1) (g' + 1) (n + 1) :=
  ⟨Fin.cons [Fin.last n] fun i => (c.upper i).map Fin.castSucc,
    Fin.cons [Fin.last n] fun j => (c.lower j).map Fin.castSucc, Fin.snoc c.isPositive σ⟩

/-- A lower circle without crossings added. -/
def addEmptyLower (c : CrossingCode g g' n) : CrossingCode g (g' + 1) n :=
  ⟨c.upper, Fin.cons [] c.lower, c.isPositive⟩

/-- The successor of a crossing on its upper circle. -/
def nextUpper (c : CrossingCode g g' n) : Equiv.Perm (Fin n) :=
  (List.ofFn fun i => (c.upper i).formPerm).prod

/-- The end at a crossing of the segment of the upper circle on one side of the lower circle. A
segment is named by the crossing where it starts, and its start counts as leaving: at a positive
crossing it is on the left. -/
def sideEnd (c : CrossingCode g g' n) (left : Bool) (p : Fin n) : TangleEnd (Fin n) :=
  bif left == c.isPositive p then (p, true) else (c.nextUpper.symm p, false)

/-- The ends on one side of a lower circle, anticlockwise round the disc that caps that side: on
the left this is against the direction of the circle. -/
def sideWord (c : CrossingCode g g' n) (j : Fin g') (left : Bool) : List (TangleEnd (Fin n)) :=
  (bif left then (c.lower j).reverse else c.lower j).map (c.sideEnd left)

/-- The cyclic words of the two sides of all lower circles. -/
def sideWords (c : CrossingCode g g' n) : List (List (TangleEnd (Fin n))) :=
  (List.finRange g').flatMap fun j => [c.sideWord j true, c.sideWord j false]

/-- The surface cut along the lower circles is planar. -/
def IsPlanar (c : CrossingCode g g' n) : Prop :=
  StringNet.PlanarWords.IsPlanar c.sideWords

/-- The surface cut along either family is planar. -/
def IsPlanarPair (c : CrossingCode g g' n) : Prop :=
  c.IsPlanar ∧ c.swap.IsPlanar

theorem IsPlanarPair.swap {c : CrossingCode g g' n} (h : c.IsPlanarPair) : c.swap.IsPlanarPair :=
  ⟨h.2, h.1⟩

/-- The code `c₁` is `c` with two crossings `p`, `q` of opposite signs inserted, next to one
another on an upper and on a lower circle. -/
def IsBigon (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁) : Prop :=
  ∃ (old : Fin n → Fin n₁) (p q : Fin n₁) (i : Fin g) (j : Fin g')
    (u v u' v' : List (Fin n)),
    Function.Bijective (Sum.elim old ![p, q]) ∧ c.upper i = u ++ v ∧ c.lower j = u' ++ v' ∧
      c₁.upper i = u.map old ++ ([p, q] ++ v.map old) ∧
      (c₁.lower j = u'.map old ++ ([p, q] ++ v'.map old) ∨
        c₁.lower j = u'.map old ++ ([q, p] ++ v'.map old)) ∧
      (∀ i₁, i₁ ≠ i → c₁.upper i₁ = (c.upper i₁).map old) ∧
      (∀ j₁, j₁ ≠ j → c₁.lower j₁ = (c.lower j₁).map old) ∧
      (∀ r, c₁.isPositive (old r) = c.isPositive r) ∧ c₁.isPositive q = !c₁.isPositive p

/-- A bigon is one for the families exchanged. -/
theorem IsBigon.swap {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} (h : c.IsBigon c₁) :
    c.swap.IsBigon c₁.swap := by
  obtain ⟨old, p, q, i, j, u, v, u', v', hbij, hi, hj, hi₁, hj₁, hu, hl, hs, hpq⟩ := h
  rcases hj₁ with hj₁ | hj₁
  · exact ⟨old, p, q, j, i, u', v', u, v, hbij, hj, hi, hj₁, Or.inl hi₁, hl, hu, hs, hpq⟩
  · refine ⟨old, q, p, j, i, u', v', u, v, ?_, hj, hi, hj₁, Or.inr hi₁, hl, hu, hs, ?_⟩
    · convert hbij.comp ((Equiv.refl _).sumCongr (Equiv.swap 0 1)).bijective using 1
      funext x
      rcases x with x | x
      · rfl
      · fin_cases x <;> simp
    · show c₁.isPositive p = !c₁.isPositive q
      rw [hpq, Bool.not_not]

/-- The crossings that replace `p` when a copy of the circle with the list `l` is drawn on one
side of it: on the left, the copy comes second exactly at positive crossings. -/
def withCopy (old mate : Fin n → Fin n₁) (s : Fin n → Bool) (l : List (Fin n)) (left : Bool)
    (p : Fin n) : List (Fin n₁) :=
  if p ∈ l then bif left == s p then [old p, mate p] else [mate p, old p] else [old p]

/-- The code `c₁` is `c` with the lower circle `r` slid over the lower circle `j` on either side,
in either direction. -/
def IsSlide (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁) : Prop :=
  ∃ (r j : Fin g') (left rev : Bool) (old mate : Fin n → Fin n₁) (u v : List (Fin n)),
    r ≠ j ∧ Function.Bijective (Sum.elim old fun p : {p // p ∈ c.lower j} => mate p) ∧
      c.lower r = u ++ v ∧
      (∀ i, c₁.upper i = (c.upper i).flatMap (withCopy old mate c.isPositive (c.lower j) left)) ∧
      c₁.lower r = u.map old ++
        ((bif rev then (c.lower j).reverse else c.lower j).map mate ++ v.map old) ∧
      (∀ i, i ≠ r → c₁.lower i = (c.lower i).map old) ∧
      (∀ p, c₁.isPositive (old p) = c.isPositive p) ∧
      ∀ p ∈ c.lower j, c₁.isPositive (mate p) = (c.isPositive p ^^ rev)

end CrossingCode

/-- A value of codes that is invariant under the moves of Heegaard diagrams, with the scalars by
which a handle and a circle without crossings multiply it. -/
structure CodeValue (k : Type*) [Field k] where
  /-- The value. -/
  value : ∀ {g g' n : ℕ}, CrossingCode g g' n → k
  /-- The factor of a lower circle without crossings. -/
  lowerFactor : k
  /-- The factor of an upper circle without crossings. -/
  upperFactor : k
  /-- The factor of a handle. -/
  handleFactor : k
  lowerFactor_ne_zero : lowerFactor ≠ 0
  upperFactor_ne_zero : upperFactor ≠ 0
  handleFactor_ne_zero : handleFactor ≠ 0
  value_equiv : ∀ {g g' n g₁ g₁' n₁ : ℕ} (c : CrossingCode g g' n) (c₁ : CrossingCode g₁ g₁' n₁)
    (e : Fin n ≃ Fin n₁) (σ : Fin g ≃ Fin g₁) (τ : Fin g' ≃ Fin g₁'), c.IsSimple →
    (∀ i, c₁.upper (σ i) = (c.upper i).map e) → (∀ j, c₁.lower (τ j) = (c.lower j).map e) →
    (∀ p, c₁.isPositive (e p) = c.isPositive p) → value c₁ = value c
  value_isRotated : ∀ {g g' n : ℕ} (c c₁ : CrossingCode g g' n), c.IsSimple →
    (∀ i, c.upper i ~r c₁.upper i) → (∀ j, c.lower j ~r c₁.lower j) →
    c₁.isPositive = c.isPositive → value c₁ = value c
  value_reverseUpper : ∀ {g g' n : ℕ} (c : CrossingCode g g' n) (i : Fin g), c.IsSimple →
    value (c.reverseUpper i) = value c
  value_reverseLower : ∀ {g g' n : ℕ} (c : CrossingCode g g' n) (j : Fin g'), c.IsSimple →
    value (c.reverseLower j) = value c
  value_bigon : ∀ {g g' n n₁ : ℕ} (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁),
    c.IsSimple → c.IsPlanarPair → c₁.IsPlanarPair → c.IsBigon c₁ → value c₁ = value c
  value_slideLower : ∀ {g g' n n₁ : ℕ} (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁),
    c.IsSimple → c.IsPlanarPair → c₁.IsPlanarPair → c.IsSlide c₁ → value c₁ = value c
  value_slideUpper : ∀ {g g' n n₁ : ℕ} (c : CrossingCode g g' n) (c₁ : CrossingCode g g' n₁),
    c.IsSimple → c.IsPlanarPair → c₁.IsPlanarPair → c.swap.IsSlide c₁.swap → value c₁ = value c
  value_addHandle : ∀ {g g' n : ℕ} (c : CrossingCode g g' n) (σ : Bool), c.IsSimple →
    value (c.addHandle σ) = handleFactor * value c
  value_addEmptyLower : ∀ {g g' n : ℕ} (c : CrossingCode g g' n), c.IsSimple →
    value c.addEmptyLower = lowerFactor * value c
  value_addEmptyUpper : ∀ {g g' n : ℕ} (c : CrossingCode g g' n), c.IsSimple →
    value c.swap.addEmptyLower.swap = upperFactor * value c

namespace CodeValue

variable {k : Type*} [Field k]

/-- The same value read with the two families exchanged. -/
def swap (E : CodeValue k) : CodeValue k where
  value c := E.value c.swap
  lowerFactor := E.upperFactor
  upperFactor := E.lowerFactor
  handleFactor := E.handleFactor
  lowerFactor_ne_zero := E.upperFactor_ne_zero
  upperFactor_ne_zero := E.lowerFactor_ne_zero
  handleFactor_ne_zero := E.handleFactor_ne_zero
  value_equiv c c₁ e σ τ h hu hl hs := E.value_equiv c.swap c₁.swap e τ σ h.swap hl hu hs
  value_isRotated c c₁ h hu hl hs := E.value_isRotated c.swap c₁.swap h.swap hl hu hs
  value_reverseUpper c i h := E.value_reverseLower c.swap i h.swap
  value_reverseLower c j h := E.value_reverseUpper c.swap j h.swap
  value_bigon c c₁ h hc hc₁ hb := E.value_bigon c.swap c₁.swap h.swap hc.swap hc₁.swap hb.swap
  value_slideLower c c₁ h hc hc₁ hs :=
    E.value_slideUpper c.swap c₁.swap h.swap hc.swap hc₁.swap hs
  value_slideUpper c c₁ h hc hc₁ hs :=
    E.value_slideLower c.swap c₁.swap h.swap hc.swap hc₁.swap hs
  value_addHandle c σ h := E.value_addHandle c.swap σ h.swap
  value_addEmptyLower c h := E.value_addEmptyUpper c.swap h.swap
  value_addEmptyUpper c h := E.value_addEmptyLower c.swap h.swap

end CodeValue

end Canon
