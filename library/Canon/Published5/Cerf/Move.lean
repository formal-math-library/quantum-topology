/-
The moves between the attaching links in a four-manifold.
-/
import Canon.Manifold.CompactIsotopy
import Canon.Published5.Cerf.HandleMove

/-!
# Moves of attaching links

Two handle decompositions of a closed four-manifold are related by isotopies, slides of 2-handles
and births and deaths of pairs of handles that cancel.  This file lists what these do to the
attaching links of the 2-handles.

## Main definitions

* `Published5.Cerf.AttachingLink.IsAmbientIsotopic`: an isotopy of the manifold carries one
  attaching link to the other.
* `Published5.Cerf.AttachingLink.IsTubeIsotopic`: an isotopy in the level carries the solid tori of
  one attaching link to those of the other.
* `Published5.Cerf.AttachingLink.IsReparametrisation`: the attaching links differ by reflections of
  the solid tori.
* `Published5.Cerf.AttachingLink.IsMove`: the moves.
-/

open Manifold Set
open scoped Manifold ContDiff

namespace Published5.Cerf.AttachingLink

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- The pairs `(t, w)` at which the parametrisation of a solid torus of an attaching link counts:
those with `w` in the closed unit disc. -/
def solidTorus : Set (ℝ × ℂ) := {p | ‖p.2‖ ≤ 1}

/-- An isotopy of `M` carries the attaching link `L` to the attaching link `L'`: its last stage
carries the part below the level of `L` to the part below the level of `L'`, and the solid tori of
`L` with their parametrisations to those of `L'`, in some order. -/
def IsAmbientIsotopic (L L' : AttachingLink M) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsCompactlySupportedIsotopy (𝓡 4) ψ ∧
    (∀ x, L'.cut (ψ 1 x) ≤ 0 ↔ L.cut x ≤ 0) ∧
    ∃ σ : Fin L.numTubes ≃ Fin L'.numTubes, ∀ i,
      EqOn (L'.tube (σ i)) (ψ 1 ∘ L.tube i) solidTorus

/-- The attaching links `L` and `L'` have the same function, and an isotopy of disjoint solid tori
in its zero level carries the solid tori of `L` with their parametrisations to those of `L'`, in
some order. -/
def IsTubeIsotopic (L L' : AttachingLink M) : Prop :=
  L'.cut = L.cut ∧ ∃ (T : ℝ → Fin L.numTubes → ℝ × ℂ → M) (σ : Fin L.numTubes ≃ Fin L'.numTubes),
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun p : ℝ × ℝ × ℂ => T p.1 i p.2) ∧
    (∀ s, IsTubeFamily L.cut (T s)) ∧
    ∀ i, EqOn (T 0 i) (L.tube i) solidTorus ∧ EqOn (T 1 i) (L'.tube (σ i)) solidTorus

/-- The attaching links `L` and `L'` have the same function and the same solid tori, in some order,
and the parametrisations of these differ by reflections of the circle or the disc. -/
def IsReparametrisation (L L' : AttachingLink M) : Prop :=
  L'.cut = L.cut ∧ ∃ (σ : Fin L.numTubes ≃ Fin L'.numTubes) (a b : Fin L.numTubes → Bool), ∀ i,
    EqOn (L'.tube (σ i)) (fun p => L.tube i (bif a i then -p.1 else p.1,
      bif b i then (starRingEnd ℂ) p.2 else p.2)) solidTorus

/-- The attaching link `L'` arises from the attaching link `L` by a **move**: an isotopy of `M`, an
isotopy of the solid tori in the level, a reflection of solid tori, a slide of one of the 2-handles
over another one, or the birth or the death of a pair of cancelling handles, of the indices one and
two or of the indices two and three.

See more: barenz-barrett-dichromatic-state-sum p.27
Convention: attaching links are not taken up to isotopy, and a 2-handle has no preferred orientations, so that isotopies and reflections are moves. The 1-handles are given by their union alone, so that slides over a 1-handle are isotopies. A death is a birth read backwards. -/
def IsMove (L L' : AttachingLink M) : Prop :=
  L.IsAmbientIsotopic L' ∨ L.IsTubeIsotopic L' ∨ L.IsReparametrisation L' ∨ L.IsSlide L' ∨
    L.IsBirthOneTwo L' ∨ L'.IsBirthOneTwo L ∨ L.IsBirthTwoThree L' ∨ L'.IsBirthTwoThree L

end Published5.Cerf.AttachingLink
