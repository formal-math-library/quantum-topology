/-
The map of a dotted annulus between the homologies of two cables.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.CabledHomology

/-!
# The map of a dotted annulus

An annulus with one dot, born along a component of a framed link, is a cobordism from a cable to the
cable with a further pair of parallels of opposite directions.  On `gl₂` Khovanov–Rozansky homology
it induces a map that raises the quantum degree by `2`.

## Main definitions

* `StatementNotions.IsPairInsertion K T i φ`: the dotted annulus induces `φ`.
-/

open scoped Manifold DirectSum
open Lasagna Metric

noncomputable section

namespace StatementNotions

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- In any lasagna algebra `A`: an annulus with `N - 1` dots, born along the `i`-th component, acts
by the maps `φ`, one for every bidegree. -/
def IsPairInsertion.InTheory {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
    (φ : ∀ d : ℤ × ℤ, A.space (cable T c) d →ₗ[R]
      A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2 * ((N : ℤ) - 1)))) :
    Prop :=
  letI := optionOrder Unit
  ∃ E x, (A.IsDot x ∧ E.IsDottedAnnulus T i) ∧ ∀ d (v : A.space (cable T c) d),
    DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
          fun b => match b with
          | none => x
          | some () => v) =
      DirectSum.of (fun p => A.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) p)
        (d + (0, 2 * ((N : ℤ) - 1))) (φ d v)

variable {k : Type} [Field k]

/-- The maps `φ`, one for every bidegree, are **induced by the dotted annulus** on `gl₂`
Khovanov–Rozansky homology.  The annulus is born along the `i`-th component and adds a pair of
parallels of opposite directions to the cable `L(k⁺, k⁻)`; its maps raise the quantum degree by `2`.

See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: `KhR₂` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; the cable is written `L(k⁺, k⁻)`, on the page `L(r⁻, r⁺)`; `k` is any field, in the source one of characteristic `0`; that there is exactly one `φ` is a theorem. -/
def IsPairInsertion (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
    (T : Knot.Tube L) {c : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
    (φ : ∀ d : ℤ × ℤ, K.1.space (cable T c) d →ₗ[k]
      K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2))) : Prop :=
  IsPairInsertion.InTheory K.1 T i φ

end StatementNotions

end
