/-
Polynomials in the bubbles of a region of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.Bubble

/-!
# Polynomials in the bubbles of a region

The closed diagrams in a region `λ` of the 2-category `U` of Khovanov and Lauda are 2-endomorphisms
of the identity 1-morphism `1_λ`. They commute, so a polynomial has a value at the bubbles of the
region.

* `Published3.KacMoody.evalBubbles`: the value of a polynomial at the bubbles of positive degree.
-/

universe u v w

namespace Published3.KacMoody

open CategoryTheory Bicategory _root_.KacMoody

/-- The closed diagrams in a region `a`, the 2-endomorphisms of its identity 1-morphism, form a
commutative ring. -/
@[instance_reducible]
def endIdCommRing {C : Type*} [Bicategory C] (a : C) [Preadditive (a ⟶ a)] :
    CommRing (End (𝟙 a)) :=
  { (inferInstance : Ring (End (𝟙 a))) with
    mul_comm := fun s t => by
      have h (s t : 𝟙 a ⟶ 𝟙 a) : s ≫ t = t ≫ s := by
        simpa [unitors_equal] using (whisker_exchange s t).symm
      exact h t s }

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The homomorphism from the ring `Π_λ` to the 2-endomorphisms of the identity 1-morphism `1_λ` of
the 2-category `U` of Khovanov and Lauda. The ring `Π_λ` is the commutative algebra freely generated
by the bubbles of positive degree in the region `λ`, one for each colour `i` and each `a > 0`: if
`⟨h_i, λ⟩ ≥ 0` it is the clockwise bubble with `⟨h_i, λ⟩ - 1 + a` dots, and if `⟨h_i, λ⟩ < 0` it is
the counterclockwise bubble with `-⟨h_i, λ⟩ - 1 + a` dots. The homomorphism interprets each of these
generators as the 2-endomorphism of `1_λ` that the bubble is.

See more: khovanov-lauda-iii p.28
See more: khovanov-lauda-iii p.29
Convention: `Π_λ` is the polynomial ring over `k` in the variables `(i, a)`; `KacMoody.U` for any `Q` and compatible bubble parameters `c`, bubbles as in `KacMoody.U.dottedBubbles`. -/
noncomputable def evalBubbles (lam : X) :
    MvPolynomial (I × ℕ+) k →ₐ[k] End (𝟙 (U.obj k α h Q c lam)) :=
  letI := endIdCommRing (U.obj k α h Q c lam)
  MvPolynomial.aeval fun p =>
    if 0 ≤ h p.1 lam then (U.dottedBubbles k α h Q c p.1 lam).1.1 (h p.1 lam - 1 + p.2).toNat
    else (U.dottedBubbles k α h Q c p.1 lam).1.2 (-h p.1 lam - 1 + p.2).toNat

end Published3.KacMoody
