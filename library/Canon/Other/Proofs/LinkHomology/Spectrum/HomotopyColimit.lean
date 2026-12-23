import Canon.Other.Proofs.LinkHomology.Spectrum.Refinement
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions

/-!
# Homotopy coherent diagrams over a poset and their homotopy colimits

A poset is read as the category with one morphism from `x` to `y` whenever `y ≤ x`. It has no
isomorphisms besides identities, so a homotopy coherent diagram is given by its values on
chains of non-identity morphisms.
-/

namespace Canon

namespace LinkHomology

open scoped unitInterval

/-- A homotopy coherent diagram of based spaces on the category of a poset `P` (one morphism
from `x` to `y` when `y ≤ x`): a based space at each element and, for each chain
`x > v₁ > ⋯ > v_m > y`, a continuous based family over `[0, 1]^m` of maps from the space of
`x` to that of `y`. Where `tᵢ = 1` it is the family of the chain without `vᵢ`; where `tᵢ = 0`
it is the composite of the families of the two halves of the chain at `vᵢ`.



-/
structure HomotopyCoherentDiagram (P : Type) [PartialOrder P] where
  /-- The underlying type of the space at an element. -/
  space : P → Type
  topologicalSpace : ∀ x, TopologicalSpace (space x)
  /-- The base point. -/
  base : ∀ x, space x
  /-- The family of maps of a chain. -/
  map : ∀ {x y : P} {m : ℕ} {c : Fin m → P}, IsChainBetween x c y →
    C((Fin m → I) × space x, space y)
  map_base : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I),
    map hc (t, base x) = base y
  map_one : ∀ {x y : P} {m : ℕ} {c : Fin (m + 1) → P} (hc : IsChainBetween x c y)
    (i : Fin (m + 1)) (t : Fin (m + 1) → I) (_ : t i = 1) (p : space x),
    map hc (t, p) = map (hc.removeNth i) (t ∘ i.succAbove, p)
  map_zero : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y)
    (i : Fin m) (t : Fin m → I) (_ : t i = 0) (p : space x),
    map hc (t, p) = map (hc.after i)
      (fun j => t ⟨i + 1 + j, by omega⟩, map (hc.before i) (t ∘ Fin.castLE i.isLt.le, p))

instance {P : Type} [PartialOrder P] (D : HomotopyCoherentDiagram P) (x : P) :
    TopologicalSpace (D.space x) :=
  D.topologicalSpace x

/-- A chain `x > c 0 > ⋯ > c (m - 1)` in a poset, of any length: a sequence of composable
non-identity morphisms of the category of the poset. -/
def ChainBelow (P : Type) [PartialOrder P] : Type :=
  Σ (x : P) (m : ℕ), {c : Fin m → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}

namespace ChainBelow

variable {P : Type} [PartialOrder P]

/-- The greatest element of a chain. -/
abbrev top (C : ChainBelow P) : P := C.1

/-- The number of steps of a chain. -/
abbrev length (C : ChainBelow P) : ℕ := C.2.1

/-- The elements below the greatest one, in decreasing order. -/
abbrev vertices (C : ChainBelow P) : Fin C.length → P := C.2.2.1

theorem lt_top (C : ChainBelow P) (i : Fin C.length) : C.vertices i < C.top := C.2.2.2.1 i

theorem anti (C : ChainBelow P) (i j : Fin C.length) (h : i < j) : C.vertices j < C.vertices i :=
  C.2.2.2.2 i j h

/-- The chain with one of the elements below the greatest removed. -/
def removeNth {top : P} {m : ℕ} (c : Fin (m + 1) → P) (h₁ : ∀ i, c i < top)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) : ChainBelow P :=
  ⟨top, m, c ∘ i.succAbove, fun _ => h₁ _, fun _ _ hjk =>
    h₂ _ _ (Fin.strictMono_succAbove i hjk)⟩

/-- The part of a chain from one of its elements on. -/
def drop (C : ChainBelow P) (i : Fin C.length) : ChainBelow P :=
  ⟨C.vertices i, C.length - (i + 1), fun j => C.vertices ⟨i + 1 + j, by omega⟩,
    fun _ => C.anti _ _ (by simp only [Fin.lt_def]; omega),
    fun _ _ hjk => C.anti _ _ (by simp only [Fin.lt_def] at hjk ⊢; omega)⟩

/-- The chain from the greatest element down to element number `i`. -/
theorem isChainBetween_take (C : ChainBelow P) (i : Fin C.length) :
    IsChainBetween C.top (C.vertices ∘ Fin.castLE i.isLt.le) (C.vertices i) :=
  ⟨C.lt_top i, fun _ => C.lt_top _, fun j => C.anti _ _ j.isLt, fun _ _ hjk => C.anti _ _ hjk⟩

end ChainBelow

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P] (D : HomotopyCoherentDiagram P)

/-- The cells glued to form a homotopy colimit: a cube of times over each chain, times the
space at its top, and one extra point. -/
abbrev Cells : Type := (Σ C : ChainBelow P, (Fin C.length → I) × D.space C.top) ⊕ PUnit.{1}

/-- A cell at time `tᵢ = 1` is identified with the chain without its element `i`; at `tᵢ = 0`
the point is pushed to element `i`; base points are identified with the extra point. -/
def CellRel (a b : D.Cells) : Prop :=
  (∃ (x : P) (m : ℕ) (c : Fin (m + 1) → P) (h₁ : ∀ i, c i < x)
      (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) (t : Fin (m + 1) → I) (p : D.space x),
    t i = 1 ∧ a = .inl ⟨⟨x, m + 1, c, h₁, h₂⟩, t, p⟩ ∧
      b = .inl ⟨ChainBelow.removeNth c h₁ h₂ i, t ∘ i.succAbove, p⟩) ∨
  (∃ (C : ChainBelow P) (i : Fin C.length) (t : Fin C.length → I) (p : D.space C.top),
    t i = 0 ∧ a = .inl ⟨C, t, p⟩ ∧
      b = .inl ⟨C.drop i, (fun j : Fin (C.length - (i + 1)) => t ⟨i + 1 + j, by omega⟩),
        D.map (C.isChainBetween_take i) (t ∘ Fin.castLE i.isLt.le, p)⟩) ∨
  ∃ (C : ChainBelow P) (t : Fin C.length → I),
    a = .inl ⟨C, t, D.base C.top⟩ ∧ b = .inr PUnit.unit

/-- The homotopy colimit of a homotopy coherent diagram on a poset, in Vogt's form: the
quotient of a base point and one copy of `[0, 1]^m × D.space x` for each chain
`x = x₀ > x₁ > ⋯ > x_m`, by three families of identifications. Where `tᵢ = 1` the element
`xᵢ` is dropped (also for `i = m`), where `tᵢ = 0` the point is moved to `xᵢ` by the diagram,
and all base points are collapsed.


-/
def hocolim : TopCat.{0} := TopCat.of (Quot D.CellRel)

/-- The points of the homotopy colimit. -/
abbrev Hocolim : Type := D.hocolim

/-- The base point of a homotopy colimit. -/
def Hocolim.basePoint : D.Hocolim := Quot.mk _ (.inr PUnit.unit)

end HomotopyCoherentDiagram

end LinkHomology

end Canon
