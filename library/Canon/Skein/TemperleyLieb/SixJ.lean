import Canon.Skein.Spider.Clasp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

universe u v w

open Spider TensorProduct

namespace LinearSpiderData

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
  (D : LinearSpiderData.{u, v, w} S R) {Λ : Type*} [Preorder Λ] (wt : S → Λ)

/-- The composite `x ∘ y = σ_{a,b,c}(x ✶ y) ∈ W(ac)` of `x ∈ W(ab)` and `y ∈ W(b* c)`, the segment
`b` of `x` glued to the segment `b*` of `y` (`LinearSpiderData.compose`), as a bilinear map.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def composeₗ (a b c : S) : D.W (a * b) →ₗ[R] D.W (star b * c) →ₗ[R] D.W (a * c) :=
  (D.join (a * b) (star b * c)).compr₂
    (D.rotate c a ∘ₗ D.stitch b (c * a) ∘ₗ
      (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v)) (mul_assoc _ c a)).toLinearMap ∘ₗ
      D.rotate a (b * star b * c) ∘ₗ
      (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
          (by simp only [mul_assoc])).toLinearMap)

/-- Gluing `x ∈ W(t s)` to `y ∈ W(u s*)` along `s`, with the internal clasp `P` of type `s`
inserted on the glued edge: `(x ∘ P) ∘ ρ_{u,s*}(y) ∈ W(t u)`.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def claspedGlue {s : S} (P : D.InternalClasp wt s) (t u : S) :
    D.W (t * s) →ₗ[R] D.W (u * star s) →ₗ[R] D.W (t * u) :=
  (D.composeₗ t s u).compl₁₂ ((D.composeₗ t s s).flip P.val) (D.rotate u (star s))

/-- The web `x ∈ W(t s)` with the internal clasp `P` of type `s` inserted on its last segment, that
segment then turned to the front: `ρ_{t,s}(x ∘ P) ∈ W(s t)`.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def claspTurn {s : S} (P : D.InternalClasp wt s) (t : S) : D.W (t * s) →ₗ[R] D.W (s * t) :=
  D.rotate t s ∘ₗ (D.composeₗ t s s).flip P.val

/-- The web `x ∈ W(a b c d)` with the internal clasps `Pa`, `Pb`, `Pc`, `Pd` inserted on its four
boundary segments (one full turn of the boundary).
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def claspFour {a b c d : S} (Pa : D.InternalClasp wt a) (Pb : D.InternalClasp wt b)
    (Pc : D.InternalClasp wt c) (Pd : D.InternalClasp wt d) :
    D.W (a * b * c * d) →ₗ[R] D.W (a * b * c * d) :=
  (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
      (by simp only [mul_assoc])).toLinearMap ∘ₗ
    D.claspTurn wt Pa (b * c * d) ∘ₗ
    (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
        (by simp only [mul_assoc])).toLinearMap ∘ₗ
    D.claspTurn wt Pb (c * d * a) ∘ₗ
    (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
        (by simp only [mul_assoc])).toLinearMap ∘ₗ
    D.claspTurn wt Pc (d * a * b) ∘ₗ
    (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
        (by simp only [mul_assoc])).toLinearMap ∘ₗ
    D.claspTurn wt Pd (a * b * c)

/-- The first gluing of §8.2, `W(c₁₂ c₁₃ c₁₄) × W(c₄₃ c₄₂ c₄₁) → W(c₁₂ c₁₃ c₄₃ c₄₂)`, along
`e = c₁₄` with the internal clasp `P` of type `e` inserted, on unclasped web spaces.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def sixJGlueLeft (a b c d : S) {e : S} (P : D.InternalClasp wt e) :
    D.W (a * b * e) →ₗ[R] D.W (c * d * star e) →ₗ[R] D.W (a * b * c * d) :=
  (D.claspedGlue wt P (a * b) (c * d)).compr₂
    (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v)) (mul_assoc _ c d).symm).toLinearMap

/-- The tetrahedron symbol of §8.2: the value in `W(∅)` of the closed compound web assembling
`w₁ ∈ W(c₁₂ c₁₃ c₁₄)`, `w₂ ∈ W(c₂₁ c₂₄ c₂₃)`, `w₃ ∈ W(c₃₄ c₃₁ c₃₂)`, `w₄ ∈ W(c₄₃ c₄₂ c₄₁)` along
the six edges of a tetrahedron, with the internal clasp `P_ij` of type `c_ij` on the edge `ij`
(`a, b, c, d, e, f = c₁₂, c₁₃, c₄₃, c₄₂, c₁₄, c₃₂`): `w₁` and `w₄` are glued along `e`, `w₃` and
`w₂` along `f`, and the two results, in `W(a b c d)` and (after a rotation) `W((a b c d)*`), are
paired by a stitch.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-tetrahedron-symbol-unnormalized-quantum-6j-symbol. -/
def tetrahedronSymbol {a b c d e f : S} (Pa : D.InternalClasp wt a) (Pb : D.InternalClasp wt b)
    (Pc : D.InternalClasp wt c) (Pd : D.InternalClasp wt d) (Pe : D.InternalClasp wt e)
    (Pf : D.InternalClasp wt f) (w₁ : D.W (a * b * e)) (w₂ : D.W (star a * star d * star f))
    (w₃ : D.W (star c * star b * f)) (w₄ : D.W (c * d * star e)) : D.W 1 :=
  D.stitch (a * b * c * d) 1 (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
      (mul_one _).symm
    (D.join (a * b * c * d) (star (a * b * c * d))
      (D.claspFour wt Pa Pb Pc Pd (D.sixJGlueLeft wt a b c d Pe w₁ w₄))
      (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
          (by simp only [star_mul, mul_assoc])
        (D.rotate (star c * star b * star a) (star d)
          (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v)) (by simp only [mul_assoc])
            (D.claspedGlue wt Pf (star c * star b) (star a * star d) w₃ w₂))))))

/-- The second gluing of §8.2, `W(c₄₂ c₁₂ c₃₂) × W(c₁₃ c₄₃ c₂₃) → W(c₁₂ c₁₃ c₄₃ c₄₂)`, along
`f = c₃₂` with the internal clasp `P` of type `f` inserted, followed by the rotation bringing
`c₄₂` to the end, on unclasped web spaces.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-quantum-6j-symbol-5. -/
def sixJGlueRight (a b c d : S) {f : S} (P : D.InternalClasp wt f) :
    D.W (d * a * f) →ₗ[R] D.W (b * c * star f) →ₗ[R] D.W (a * b * c * d) :=
  (D.claspedGlue wt P (d * a) (b * c)).compr₂
    ((LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
        (by simp only [mul_assoc])).toLinearMap ∘ₗ
      D.rotate d (a * (b * c)) ∘ₗ
      (LinearEquiv.cast (R := R) (M := fun x => (D.W x : Type v))
          (mul_assoc d a (b * c))).toLinearMap)

/-- A bilinear gluing `g : W(C₁) × W(C₂) → W(C)` of unclasped web spaces descends to the clasped web
spaces: it sends the clasp kernel of `C₁` (against anything) and that of `C₂` into that of `C`.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-quantum-6j-symbol-5. -/
def GluingDescends (C₁ C₂ C : ClaspSeq S) (g : D.W (ClaspSeq.unclasp C₁) →ₗ[R]
    D.W (ClaspSeq.unclasp C₂) →ₗ[R] D.W (ClaspSeq.unclasp C)) : Prop :=
  D.claspKernel wt C₁ ≤ LinearMap.ker (g.compr₂ (D.claspKernel wt C).mkQ) ∧
    D.claspKernel wt C₂ ≤ LinearMap.ker (g.compr₂ (D.claspKernel wt C).mkQ).flip

variable {D wt} in
/-- The gluing of clasped web spaces `W(C₁) × W(C₂) → W(C)` induced by a gluing that descends.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-quantum-6j-symbol-5. -/
def GluingDescends.lift {C₁ C₂ C : ClaspSeq S} {g : D.W (ClaspSeq.unclasp C₁) →ₗ[R]
    D.W (ClaspSeq.unclasp C₂) →ₗ[R] D.W (ClaspSeq.unclasp C)} (h : D.GluingDescends wt C₁ C₂ C g) :
    D.ClaspedWebSpace wt C₁ →ₗ[R] D.ClaspedWebSpace wt C₂ →ₗ[R] D.ClaspedWebSpace wt C :=
  (g.compr₂ (D.claspKernel wt C).mkQ).liftQ₂ _ _ h.1 h.2

open ClaspSeq in
/-- The generalised 6j symbol of §8.2: the change of basis from
`⨁_{c₁₄} W(c₁₂ c₁₃ c₁₄) ⊗ W(c₄₃ c₄₂ c₄₁)` to `⨁_{c₂₃} W(c₄₂ c₁₂ c₃₂) ⊗ W(c₁₃ c₄₃ c₂₃)` (clasped web
spaces), via the identifications of both with `W(c₁₂ c₁₃ c₄₃ c₄₂)` by gluing along `c₁₄ = e i`,
resp. `c₃₂ = f j`, with the internal clasps `Pe i`, `Pf j`. The summands run over families of
clasps `e : I → S`, `f : J → S`; `a, b, c, d = c₁₂, c₁₃, c₄₃, c₄₂`. Defined when both gluings
descend to clasped web spaces (`he`, `hf`) and the second identification is bijective (`hbij`).
The first identification need not be bijective: the map is the source's change of basis exactly
when it is.
See more: kuperberg-spiders, p. 29, prose, section 8.2.
Catalogue: qt-def-quantum-6j-symbol-5. -/
def sixJSymbol {I J : Type*} [DecidableEq I] [DecidableEq J] (a b c d : S) (e : I → S)
    (f : J → S) (Pe : ∀ i, D.InternalClasp wt (e i)) (Pf : ∀ j, D.InternalClasp wt (f j))
    (he : ∀ i, D.GluingDescends wt (ofTypes [a, b, e i]) (ofTypes [c, d, star (e i)])
      (ofTypes [a, b, c, d]) (D.sixJGlueLeft wt a b c d (Pe i)))
    (hf : ∀ j, D.GluingDescends wt (ofTypes [d, a, f j]) (ofTypes [b, c, star (f j)])
      (ofTypes [a, b, c, d]) (D.sixJGlueRight wt a b c d (Pf j)))
    (hbij : Function.Bijective
      (DirectSum.toModule R J _ fun j => TensorProduct.lift (hf j).lift)) :
    (DirectSum I fun i => D.ClaspedWebSpace wt (ofTypes [a, b, e i]) ⊗[R]
        D.ClaspedWebSpace wt (ofTypes [c, d, star (e i)])) →ₗ[R]
      DirectSum J fun j => D.ClaspedWebSpace wt (ofTypes [d, a, f j]) ⊗[R]
        D.ClaspedWebSpace wt (ofTypes [b, c, star (f j)]) :=
  (LinearEquiv.ofBijective _ hbij).symm.toLinearMap ∘ₗ
    DirectSum.toModule R I _ fun i => TensorProduct.lift (he i).lift

end LinearSpiderData
