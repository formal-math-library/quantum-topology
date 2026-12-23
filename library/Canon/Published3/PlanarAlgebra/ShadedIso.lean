import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.Published3.TemperleyLieb.Bending

/-!
# Isomorphisms of shaded planar algebras

A shaded planar algebra is a Temperley–Lieb planar algebra of loop value `δ` when it is isomorphic
to `TL(δ)`, in which the operations of tangles are computed with crossingless pairings. Its elements
with `2 n` marked points then form the Temperley–Lieb algebra on `n` strands.

## Main definitions

* `Published3.ShadedPlanarIso O O'`: isomorphisms of shaded planar algebras.
* `Published3.ShadedPlanarIso.toTL`: the elements of a Temperley–Lieb planar algebra with `2 n`
  marked points as elements of the Temperley–Lieb algebra on `n` strands.
-/

namespace Published3

open ShadedPlanar

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {Q : Colour → Type v} [∀ c, AddCommGroup (Q c)] [∀ c, Module ℂ (Q c)]

/-- An **isomorphism of planar algebras**: bijective linear maps between the spaces of each colour
which commute with the operation of every planar tangle. The planar algebras are shaded, and are
given by the operations of their tangles.

See more: jones-planar-algebras-i p.20
See more: jones-planar-algebras-i p.21
Convention: in the form of the source's Proposition 1.20, without presenting maps; a space belongs to each number of marked points and each shading at the distinguished interval, where the source has the unshaded one only. No involution has to be kept. -/
structure ShadedPlanarIso (O : Operations P) (O' : Operations Q) where
  /-- The isomorphism of the spaces of colour `c`. -/
  toEquiv : ∀ c, P c ≃ₗ[ℂ] Q c
  map_act : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
    toEquiv Y (O.act T x) = O'.act T fun i => toEquiv (X i) (x i)

/-- **The Temperley–Lieb algebras in a Temperley–Lieb planar algebra.** For an isomorphism `Φ` of a
shaded planar algebra with `TL(δ)`, this is the linear isomorphism of its space with `2 n` marked
points and unshaded distinguished interval with the Temperley–Lieb algebra on `n` strands of loop
value `δ`. The crossingless pairing of `2 n` points on a line that `Φ` gives is drawn with the first
`n` points, the outgoing ones, on the top edge, and the last `n`, the incoming ones, on the bottom
edge. It carries the product of the planar algebra to the product of the Temperley–Lieb algebra.

See more: jones-planar-algebras-i p.28
Convention: one loop value `δ = δ₁ = δ₂`; the source takes the algebras themselves as the spaces of the planar algebra, so that there the isomorphism is the identity. -/
noncomputable def ShadedPlanarIso.toTL {O : Operations P} {δ : ℝ}
    (Φ : ShadedPlanarIso O (temperleyLieb δ)) (n : ℕ) :
    P (false, n) ≃ₗ[ℂ] TemperleyLiebB.TL ℂ (δ : ℂ) n :=
  (Φ.toEquiv (false, n)).trans (TemperleyLieb.bendHom (by omega : 0 + 2 * n = n + n))

end Published3
