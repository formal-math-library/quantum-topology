import Canon.Braid.Perm
import Canon.Soergel.Bimodule
import Canon.Soergel.Singular.Crossing
import Canon.Soergel.Singular.Extension

/-!
# The complex of singular Soergel bimodules of a coloured braid word

A word on `n` strands whose slots have the colours `μ` at the start gets a complex of bimodules
over `R^μ` and the ring of the colours at its end: the tensor product over the rings in between of
the complexes of its crossings, each extended to the other strands.

## Main definitions

* `Soergel.Singular.endColours w μ`: the colours of the slots at the end of a word.
* `Soergel.Singular.braidComplex k μ w`: the complex `F(β)`.
-/

noncomputable section

namespace Soergel.Singular

open Braid.BraidGroup

variable {n : ℕ}

/-- The variables of `R^μ`: one for each slot and each coefficient below the top one of its monic
polynomial. -/
abbrev ColourVar (μ : Fin n → ℕ) : Type := Σ s : Fin n, Fin (μ s)

/-- The degree of a variable of `R^μ`: the coefficient of `T ^ r` of the polynomial of a slot of
colour `a` has degree `2 (a - r)`. -/
def colourWeight (μ : Fin n → ℕ) (x : ColourVar μ) : ℤ := 2 * ((μ x.1 : ℤ) - x.2)

/-- The colours of the slots at the end of a word whose slots have the colours `μ` at the start:
every letter exchanges the colours of its two slots.  A coloured word is closable when they are
the colours at the start.

See more: webster-williamson-geometric-construction-colored p.18
Convention: colours are read by slots, slot `0` first; the first letter of the word acts first, so words act on the right; both signs of a letter exchange alike. -/
def endColours : List (Fin (n - 1) × Bool) → (Fin n → ℕ) → Fin n → ℕ
  | [], μ => μ
  | l :: w, μ => endColours w (μ ∘ adjSwap n l.1)

theorem adjSwap_apply_of_ne (j : Fin (n - 1)) {s : Fin n} (h : s ≠ lo n j) (h' : s ≠ hi n j) :
    adjSwap n j s = s :=
  Equiv.swap_apply_of_ne_of_ne h h'

theorem colour_swap_lo (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    (μ ∘ adjSwap n j) (lo n j) = μ (hi n j) :=
  congrArg μ (Equiv.swap_apply_left _ _)

theorem colour_swap_hi (μ : Fin n → ℕ) (j : Fin (n - 1)) :
    (μ ∘ adjSwap n j) (hi n j) = μ (lo n j) :=
  congrArg μ (Equiv.swap_apply_right _ _)

variable (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- The variables of `R^μ` outside the two slots of the `j`-th crossing. -/
abbrev OtherVar : Type := {x : ColourVar μ // x.1 ≠ lo n j ∧ x.1 ≠ hi n j}

/-- A variable of `R^μ` as one of the two crossing slots or one of the others. -/
def leftStrandVar (x : ColourVar μ) :
    (Fin (μ (lo n j)) ⊕ Fin (μ (hi n j))) ⊕ OtherVar μ j :=
  if h : x.1 = lo n j then .inl (.inl (Fin.cast (by rw [h]) x.2))
  else if h' : x.1 = hi n j then .inl (.inr (Fin.cast (by rw [h']) x.2))
  else .inr ⟨x, h, h'⟩

/-- A variable of the ring of the colours after the crossing, the two slots having exchanged
their colours. -/
def rightStrandVar (x : ColourVar (μ ∘ adjSwap n j)) :
    (Fin (μ (hi n j)) ⊕ Fin (μ (lo n j))) ⊕ OtherVar μ j :=
  if h : x.1 = lo n j then .inl (.inl (Fin.cast (by rw [h, colour_swap_lo]) x.2))
  else if h' : x.1 = hi n j then .inl (.inr (Fin.cast (by rw [h', colour_swap_hi]) x.2))
  else .inr ⟨⟨x.1, Fin.cast (by simp [adjSwap_apply_of_ne j h h']) x.2⟩, h, h'⟩

theorem weight_leftStrandVar (x : ColourVar μ) :
    Sum.elim (pairWeight (μ (lo n j)) (μ (hi n j)))
      (fun y : OtherVar μ j => colourWeight μ y.1) (leftStrandVar μ j x) = colourWeight μ x := by
  rw [leftStrandVar]
  split_ifs with h h' <;> simp [pairWeight, colourWeight, *]

theorem weight_rightStrandVar (x : ColourVar (μ ∘ adjSwap n j)) :
    Sum.elim (pairWeight (μ (hi n j)) (μ (lo n j)))
      (fun y : OtherVar μ j => colourWeight μ y.1) (rightStrandVar μ j x) =
      colourWeight (μ ∘ adjSwap n j) x := by
  rw [rightStrandVar]
  split_ifs with h h'
  · simp [pairWeight, colourWeight, h,
      show adjSwap n j (lo n j) = hi n j from Equiv.swap_apply_left _ _]
  · simp [pairWeight, colourWeight, h',
      show adjSwap n j (hi n j) = lo n j from Equiv.swap_apply_right _ _]
  · simp [colourWeight, adjSwap_apply_of_ne j h h']

variable (k : Type) [CommRing k]

/-- The complex of one letter: the complex of a crossing of the colours of its two slots, positive
for a generator and negative for an inverse, extended by the variables of the other slots.

See more: webster-williamson-geometric-construction-colored p.25 -/
def letterComplex (e : Bool) :
    GradedBimoduleComplex k (colourWeight μ) (colourWeight (μ ∘ adjSwap n j)) :=
  ((if e then positiveCrossing k (μ (lo n j)) (μ (hi n j))
    else negativeCrossing k (μ (lo n j)) (μ (hi n j))).extendScalars
      (fun y : OtherVar μ j => colourWeight μ y.1)).comap (leftStrandVar μ j)
    (rightStrandVar μ j) (weight_leftStrandVar μ j) (weight_rightStrandVar μ j)

/-- The complex `F(β)` of a coloured braid word: the tensor product, in the order of the word and
over the rings of the colours in between, of the complexes of its letters.  Its left ring is that
of the colours at the start, its right ring that of the colours at the end; the empty word gives
the ring itself.

Over a field of characteristic zero it is, for all colours, the complex of the cohomology of the
resolutions of its crossings (`WebsterWilliamson.LevelWebs.exists_braidComplex_equiv`), and for a
closed braid the homology of its Hochschild complex is the second page of the weight filtration of
the sheaf of the diagram (`FurtherNotions.WebsterWilliamson.exists_isPerverse_page_colouredClosure`).

See more: webster-williamson-geometric-construction-colored p.25
Convention: built by the tensor product of p.25, not from the sheaf on `GL_N` (agreement proved, see above); a complex, not its homotopy class; any commutative coefficients; colour 0 allowed; `(i, true)` is the generator `σ_(i+1)`, with the complex of `j_*`, and `(i, false)` its inverse. In full: by the tensor product of p.25, not read off the sheaf on `GL_N`; for all colours the library proves the comparison with the cohomology of the resolutions (p.22-23); a complex, not its homotopy class; any commutative coefficients; colour 0 allowed; `(i, true)` is the generator of the slots `i`, `i + 1`, counted from zero, with the complex of `j_*`, and `(i, false)` its inverse. -/
def braidComplex : ∀ (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)),
    GradedBimoduleComplex k (colourWeight μ) (colourWeight (endColours w μ))
  | μ, [] => regularGraded k (colourWeight μ)
  | μ, (j, e) :: w => (letterComplex μ j k e).tensor (braidComplex (μ ∘ adjSwap n j) w)

end Soergel.Singular
