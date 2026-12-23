import Canon.Skein.Chebyshev.Threading
import Canon.Skein.SolidTorus.Smooth
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

noncomputable section

open Set LaurentPolynomial unitInterval
open scoped TensorProduct Manifold ContDiff

namespace FramedLink

/-- The core `S¹ × {0} × {0}` of the solid torus `S¹ × (-1,1) × (-1,1)`, framed by the annulus:
thickening `(θ, s, u) ↦ (θ, (s - ½)/2, (u - ½)/2)`, framing annulus `S¹ × [-⅛, ⅛] × {0}`.
See more: gilmer-masbaum-skein-surface-times-circle, §5, unnumbered.
Catalogue: qt-con-skein-algebra-of-the-solid-torus. -/
def annulusCore : FramedLink ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := ⟨fun x => ((x.1, ⟨((x.2.1 : ℝ) - 1 / 2) / 2, by
      constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), ⟨((x.2.2 : ℝ) - 1 / 2) / 2, by
      constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]⟩), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, hs⟩ := Prod.mk.inj h1
    obtain rfl : s = s' := Subtype.ext (by have := congrArg Subtype.val hs; dsimp at this; linarith)
    obtain rfl : u = u' := Subtype.ext (by have := congrArg Subtype.val h2; dsimp at this; linarith)
    rfl

/-- The framed knot `* × S¹ ⊂ F × S¹` over the centre `* = D(½, ½)` of an embedded square
`D : I × I → F`, with the product framing: thickening `(θ, x) ↦ (D x, θ)`.
See more: gilmer-masbaum-skein-surface-times-circle, §6, unnumbered (proof of Theorem 4).
Catalogue: qt-con-the-skein-i-in-g-s-1. -/
def fiberKnot {F : Type*} [TopologicalSpace F] (D : C(I × I, F)) (hD : Function.Injective D) :
    FramedLink (F × Circle) where
  ι := Unit
  toFun _ := ⟨fun x => (D x.2, x.1), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, x⟩ ⟨⟨⟩, θ', x'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain rfl := hD h1
    rfl

end FramedLink

namespace Kauffman

section SolidTorus

variable (o : ManifoldOrientation (OpenAnnulus.model.prod 𝓘(ℝ, ℝ))
    ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The skein algebra `K(D² × S¹) = K(I × I × S¹)`, realised here as the skein
algebra of the annulus `S¹ × (-1,1)`, the product stacking in the last `(-1,1)` factor.
See more: gilmer-masbaum-skein-surface-times-circle, §5, unnumbered.
Catalogue: qt-con-skein-algebra-of-the-solid-torus. -/
abbrev SolidTorusSkeinAlgebra : Type _ := SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) o R A

/-- The generator `z ∈ K(D² × S¹)`: the class of the core `{½} × {½} × S¹`, framed by an
`I`-factor (`FramedLink.annulusCore`).
See more: gilmer-masbaum-skein-surface-times-circle, §5, unnumbered.
Catalogue: qt-con-skein-algebra-of-the-solid-torus. -/
def solidTorusZ : SolidTorusSkeinAlgebra o R A := SkeinAlgebra.of _ o R _ FramedLink.annulusCore

/-- The basis element `e_i ∈ K(D² × S¹)`: `e_0 = ∅ = 1`, `e_1 = z`, `e_{i+1} = z e_i - e_{i-1}`,
that is `e_i = S_i(z)` for Mathlib's `Chebyshev.S`.
See more: gilmer-masbaum-skein-surface-times-circle, §5, unnumbered.
Catalogue: qt-con-basis-e-i-of-the-solid-torus-skein-module. -/
def solidTorusBasis (i : ℕ) : SolidTorusSkeinAlgebra o R A :=
  Polynomial.aeval (solidTorusZ o R A) (Polynomial.Chebyshev.S R i)

end SolidTorus















/-- The BHMV normalisation `D² = -p / (A² - A⁻²)²`.
See more: gilmer-masbaum-skein-surface-times-circle, Definition 8.
Catalogue: qt-def-witten-reshetikhin-turaev-invariant-skein-theoretic-bhmv-nor. -/
def bhmvDSq (p : ℕ) (A : ℂˣ) : ℂ := -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2

/-- Admissibility of Turaev–Viro colours is decidable: membership in a finite set and inequalities
of naturals (the `p`-admissible SO(3) triples of BHMV are the Turaev–Viro triples of level `p`).
See more: gilmer-masbaum-skein-surface-times-circle, §6, unnumbered.
Catalogue: qt-not-verlinde-formula. -/
instance (r a b c : ℕ) : Decidable (QuantumGroup.IsAdmissibleTuraevViroTriple r a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of `p`-admissible colourings of a caterpillar graph: a spine entering with colour `s`
and closed by colour `0`, carrying for each `none` a handle (a loop `a` on a stem `b`, vertex
`(a, a, b)`) and for each `some c` a leg to a point coloured `c`. A vertex `(a, b, c)` is
`p`-admissible when it is a Turaev–Viro admissible triple of level `p`
(`QuantumGroup.IsAdmissibleTuraevViroTriple p`: even colours `< p - 2`, the triangle
inequalities, `a + b + c ≤ 2(p - 2)`).
See more: gilmer-masbaum-skein-surface-times-circle, §6, unnumbered.
Catalogue: qt-not-verlinde-formula. -/
def so3ChainCount (p : ℕ) : List (Option ℕ) → ℕ → ℕ
  | [], s => if s = 0 then 1 else 0
  | none :: l, s => ∑ b ∈ Finset.range (p - 2), ∑ t ∈ Finset.range (p - 2),
      if QuantumGroup.IsAdmissibleTuraevViroTriple p s b t then
        ((Finset.range (p - 2)).filter fun a =>
          QuantumGroup.IsAdmissibleTuraevViroTriple p a a b).card * so3ChainCount p l t
      else 0
  | some c :: l, s => ∑ t ∈ Finset.range (p - 2),
      if QuantumGroup.IsAdmissibleTuraevViroTriple p s c t then so3ChainCount p l t else 0

/-- The Verlinde number `D_g^{(2c)} = dim V_p(Σ_g, 2c)` of the `SO(3)`-theory at an odd level
`p = 2d + 1 ≥ 3`, for an allowed colour `2c ≤ p - 3`: the number of `p`-admissible colourings of
the caterpillar graph with `g` handles and one leg coloured `2c`, which index the basis of
Blanchet, Habegger, Masbaum and Vogel.
Convention: outside the source's domain the value is the same count; it is `0` if `2c > p - 3`.
See more: gilmer-masbaum-skein-surface-times-circle, §6, unnumbered.
Catalogue: qt-not-verlinde-formula.
See more: gilmer-masbaum-skein-surface-times-circle p.7 -/
def verlindeDimension (p g c : ℕ) : ℕ := so3ChainCount p (some (2 * c) :: List.replicate g none) 0

/-- `K_{s,y} = dim V_p(Σ_1, (p - 2s - 1, p - 2y - 1))`, `1 ≤ s, y ≤ (p-1)/2`: the genus-one surface
with two points coloured `p - 2s - 1`, `p - 2y - 1`, as a colouring count.
See more: gilmer-masbaum-skein-surface-times-circle, §7, unnumbered.
Catalogue: qt-def-genus-one-two-point-fusion-coefficients-k-s-y. -/
def genusOneFusion (p s y : ℕ) : ℕ :=
  so3ChainCount p [some (p - 2 * s - 1), some (p - 2 * y - 1), none] 0

open scoped Classical in
/-- The BHMV invariant `⟨M, L₀⟩_A = D^{-1-n} ⟨L̄(Ω_p) ⊔ L₀⟩` at `A` (a primitive `2p`-th root of
unity, `p ≥ 3` odd): `M` is surgery on the components `S` of `L` (`n = |S|`, linking matrix of
signature zero), `L₀` the others, coloured `z`; `Ω_p = Σ_{i<(p-1)/2} ⟨e_i⟩ e_i` is
`kirbyColor o ((p+1)/2)`; `D` a chosen square root of `bhmvDSq p A`.
See more: gilmer-masbaum-skein-surface-times-circle, Definition 8.
Catalogue: qt-def-witten-reshetikhin-turaev-invariant-skein-theoretic-bhmv-nor. -/
def _root_.FramedLink.bhmvInvariant (L : FramedLink (ℝ × ℝ × ℝ))
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (S : Set L.ι)
    (_Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ ∧ Λ.intSignature = 0}) (p : ℕ)
    (_hp : Odd p ∧ 3 ≤ p) (A : ℂˣ) (_hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (D : {D : ℂ // D ^ 2 = bhmvDSq p A}) : ℂ :=
  D.1 ^ (-1 - (Nat.card S : ℤ)) * eval₂ (Int.castRingHom ℂ) A (multiBracket o L
    (⨂ₜ[ℤ[T;T⁻¹]] k, if k ∈ S then kirbyColor o ((p + 1) / 2) else Polynomial.X))

end Kauffman
