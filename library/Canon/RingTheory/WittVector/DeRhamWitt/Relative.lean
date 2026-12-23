import Canon.RingTheory.WittVector.PTypical
import Canon.RingTheory.WittVector.StrictPRing
import Canon.RingTheory.Perfectoid.Integral
import Canon.NumberTheory.PAdicHodge.AInfCohomology.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.AdicCompletion.Basic

open CategoryTheory

universe u u' u'' v v'

noncomputable section

/-- An F-V-procomplex for `B/A` (Langer–Zink): commutative differential graded `W_r(A)`-algebras
`W_r^• = ⊕_{n ≥ 0} W_r^n`, a restriction `R : W_{r+1}^• → W_r^•` of differential graded algebras,
a Frobenius `F : W_{r+1}^• → W_r^•` of graded algebras, a Verschiebung `V : W_r^• → W_{r+1}^•` of
graded `W_{r+1}(A)`-modules and `λ_r : W_r(B) → W_r^0` commuting with `F`, `R`, `V`, such that `R`
commutes with `F` and `V` (`RV = VR` on `W_r^•` for `r ≥ 2`, as level `0` is not a source
level), `FV = p`, `FdV = d`, `V(F(x)y) = xV(y)` and
`F dλ_{r+1}([b]) = λ_r([b])^{p-1} dλ_r([b])`.
See more: bms-integral-padic-hodge, Definition 10.5.
Catalogue: nt-def-f-v-procomplex-langer-zink-witt-complex. -/
structure FVProcomplex (p : ℕ) [Fact p.Prime] (A : Type u) (B : Type u') [CommRing A]
    [CommRing B] [Algebra A B] where
  /-- The total algebra `W_r^•` at level `r`. -/
  obj : ℕ → Type v
  [ring : ∀ r, Ring (obj r)]
  [algebra : ∀ r, Algebra (TruncatedWittVector p r A) (obj r)]
  /-- The graded pieces `W_r^n`. -/
  grade : ∀ r, ℕ → Submodule (TruncatedWittVector p r A) (obj r)
  isInternal : ∀ r, DirectSum.IsInternal (grade r)
  one_mem : ∀ r, (1 : obj r) ∈ grade r 0
  mul_mem : ∀ r m n (x y : obj r), x ∈ grade r m → y ∈ grade r n → x * y ∈ grade r (m + n)
  mul_comm_of_mem : ∀ r m n (x y : obj r), x ∈ grade r m → y ∈ grade r n →
    y * x = (-1 : ℤ) ^ (m * n) • (x * y)
  mul_self_of_odd : ∀ r n (x : obj r), x ∈ grade r n → Odd n → x * x = 0
  /-- The differential `d`. -/
  d : ∀ r, obj r →ₗ[TruncatedWittVector p r A] obj r
  d_mem : ∀ r n (x : obj r), x ∈ grade r n → d r x ∈ grade r (n + 1)
  d_d : ∀ r (x : obj r), d r (d r x) = 0
  d_mul : ∀ r m (x y : obj r), x ∈ grade r m →
    d r (x * y) = d r x * y + (-1 : ℤ) ^ m • (x * d r y)
  /-- The restriction `R`. -/
  restriction : ∀ r, obj (r + 1) →+* obj r
  restriction_mem : ∀ r n (x : obj (r + 1)), x ∈ grade (r + 1) n → restriction r x ∈ grade r n
  restriction_algebraMap : ∀ r (a : TruncatedWittVector p (r + 1) A),
    restriction r (algebraMap _ _ a) = algebraMap _ _ (TruncatedWittVector.truncate r.le_succ a)
  restriction_d : ∀ r (x : obj (r + 1)), restriction r (d (r + 1) x) = d r (restriction r x)
  /-- The Frobenius `F`. -/
  frobenius : ∀ r, obj (r + 1) →+* obj r
  frobenius_mem : ∀ r n (x : obj (r + 1)), x ∈ grade (r + 1) n → frobenius r x ∈ grade r n
  frobenius_algebraMap : ∀ r (a : TruncatedWittVector p (r + 1) A),
    frobenius r (algebraMap _ _ a) = algebraMap _ _ (TruncatedWittVector.frobenius r a)
  /-- The Verschiebung `V`. -/
  verschiebung : ∀ r, obj r →+ obj (r + 1)
  verschiebung_mem : ∀ r n (x : obj r), x ∈ grade r n → verschiebung r x ∈ grade (r + 1) n
  verschiebung_frobenius_mul : ∀ r (x : obj (r + 1)) (y : obj r),
    verschiebung r (frobenius r x * y) = x * verschiebung r y
  restriction_frobenius : ∀ r (x : obj (r + 1 + 1)),
    restriction r (frobenius (r + 1) x) = frobenius r (restriction (r + 1) x)
  restriction_verschiebung : ∀ r (x : obj (r + 1 + 1)),
    restriction (r + 1 + 1) (verschiebung (r + 1 + 1) x) =
      verschiebung (r + 1) (restriction (r + 1) x)
  frobenius_verschiebung : ∀ r (x : obj r), frobenius r (verschiebung r x) = p • x
  frobenius_d_verschiebung : ∀ r (x : obj r), frobenius r (d (r + 1) (verschiebung r x)) = d r x
  /-- The structure map `λ_r : W_r(B) → W_r^0`. -/
  structureMap : ∀ r, TruncatedWittVector p r B →+* obj r
  structureMap_mem : ∀ r x, structureMap r x ∈ grade r 0
  structureMap_algebraMap : ∀ r (a : TruncatedWittVector p r A),
    structureMap r (TruncatedWittVector.mk p fun i => algebraMap A B (a.coeff i)) =
      algebraMap _ _ a
  restriction_structureMap : ∀ r x, restriction r (structureMap (r + 1) x) =
    structureMap r (TruncatedWittVector.truncate r.le_succ x)
  frobenius_structureMap : ∀ r x, frobenius r (structureMap (r + 1) x) =
    structureMap r (TruncatedWittVector.frobenius r x)
  verschiebung_structureMap : ∀ r x, verschiebung r (structureMap r x) =
    structureMap (r + 1) (TruncatedWittVector.verschiebung p x)
  frobenius_d_teichmuller : ∀ r (b : B),
    frobenius r (d (r + 1) (structureMap (r + 1) (TruncatedWittVector.teichmuller p (r + 1) b))) =
      structureMap r (TruncatedWittVector.teichmuller p r b) ^ (p - 1) *
        d r (structureMap r (TruncatedWittVector.teichmuller p r b))

attribute [instance] FVProcomplex.ring FVProcomplex.algebra

namespace FVProcomplex

variable {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type u'} {B' : Type u''} [CommRing A]
  [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B']

/-- A morphism of F-V-procomplexes `W → W'` lying over an `A`-algebra map `g : B → B'`: graded
`W_r(A)`-algebra maps commuting with `d`, `R`, `F`, `V`, with `λ'_r ∘ W_r(g) = f_r ∘ λ_r`
(`W_r(g)` acts on Witt coordinates). For `g = id` these are the morphisms of F-V-procomplexes for
`B/A`; the map induced by `B → B/I` is one over the quotient map.
See more: bms-integral-padic-hodge, Definition 10.5.
Catalogue: nt-def-f-v-procomplex-langer-zink-witt-complex. -/
structure Hom (W : FVProcomplex.{u, u', v} p A B) (W' : FVProcomplex.{u, u'', v'} p A B')
    (g : B →ₐ[A] B') where
  /-- The level-`r` component. -/
  app : ∀ r, W.obj r →ₐ[TruncatedWittVector p r A] W'.obj r
  app_mem : ∀ r n x, x ∈ W.grade r n → app r x ∈ W'.grade r n
  app_d : ∀ r x, app r (W.d r x) = W'.d r (app r x)
  app_restriction : ∀ r x, app r (W.restriction r x) = W'.restriction r (app (r + 1) x)
  app_frobenius : ∀ r x, app r (W.frobenius r x) = W'.frobenius r (app (r + 1) x)
  app_verschiebung : ∀ r x, app (r + 1) (W.verschiebung r x) = W'.verschiebung r (app r x)
  app_structureMap : ∀ r (x : TruncatedWittVector p r B),
    app r (W.structureMap r x) = W'.structureMap r (TruncatedWittVector.mk p fun i => g (x.coeff i))

/-- The continuous de Rham–Witt group `W_rΩ^{i,cont} = lim_s W_rΩ^i / p^s`: the `p`-adic
completion of the degree-`i` piece at level `r`, as a `W_r(A)`-module. Applied to the relative
de Rham–Witt complex of `R/A` it is `W_rΩ^{i,cont}_{R/A}`.
See more: bms-integral-padic-hodge, Definition 10.11.
Catalogue: nt-def-continuous-de-rham-witt-complex. -/
def continuousDeRhamWitt (W : FVProcomplex.{u, u', v} p A B) (r i : ℕ) : Type v :=
  AdicCompletion (Ideal.span {(p : TruncatedWittVector p r A)}) (W.grade r i)

/-- The differential `d : W_rΩ^{i,cont} → W_rΩ^{i+1,cont}` of the continuous de Rham–Witt
complex (`continuousDeRhamWitt W r i → continuousDeRhamWitt W r (i + 1)`, written on the underlying
`AdicCompletion`s): the map induced on `p`-adic completions by `d : W_r^i → W_r^{i+1}`.
See more: bms-integral-padic-hodge, Definition 10.11.
Catalogue: nt-def-continuous-de-rham-witt-complex. -/
def continuousD (W : FVProcomplex.{u, u', v} p A B) (r i : ℕ) :
    AdicCompletion (Ideal.span {(p : TruncatedWittVector p r A)}) (W.grade r i) →ₗ[
      TruncatedWittVector p r A]
      AdicCompletion (Ideal.span {(p : TruncatedWittVector p r A)}) (W.grade r (i + 1)) :=
  (AdicCompletion.map (Ideal.span {(p : TruncatedWittVector p r A)})
    ((W.d r).restrict fun x hx => W.d_mem r i x hx)).restrictScalars _

/-- The kernel in degree `n` at level `r` of a morphism of F-V-procomplexes. For the morphism
`W_rΩ^•_{R/A} → W_rΩ^•_{(R/I)/A}` over `R → R/I` this is `W_rΩ^n_{(R,I)/A}`.
See more: bms-integral-padic-hodge, p. 82, prose (before Lemma 10.9).
Catalogue: nt-not-de-rham-witt-complex-relative-to-an-ideal. -/
def Hom.kerGrade {W : FVProcomplex.{u, u', v} p A B} {W' : FVProcomplex.{u, u'', v'} p A B'}
    {g : B →ₐ[A] B'}
    (f : W.Hom W' g) (r n : ℕ) : Submodule (TruncatedWittVector p r A) (W.obj r) :=
  W.grade r n ⊓ LinearMap.ker (f.app r).toLinearMap

end FVProcomplex

namespace Ainf

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `ξ̃_r = φ^r(ξ_r) = φ(ξ)φ²(ξ)⋯φ^r(ξ) ∈ A_inf(O)`, `φ` the Witt vector Frobenius of `O♭`,
`ξ = Ainf.xi ε`; `ξ̃_0 = 1`.
Regime: `ε` is any element of `O♭`, `O` any commutative ring with `p` not a unit. BMS §11.1.2
takes `ε = (1, ζ_p, ζ_{p²}, …)` for primitive `p`-power roots of unity in a perfectoid,
`p`-torsion-free `S`, with `μ = [ε] - 1` a non-zero-divisor; here that is the hypothesis
`Ainf.CyclotomicRegime ε` of the results.
See more: bms-integral-padic-hodge, p. 91, prose.
See more: bms-integral-padic-hodge, §11.1.2, prose.
Catalogue: nt-not-the-groups-wr-n-d. -/
def xiTilde (ε : PreTilt O p) : ℕ → Ainf O p
  | 0 => 1
  | r + 1 => xiTilde ε r * WittVector.map (iterateFrobenius (PreTilt O p) p (r + 1)) (xi ε)

/-- `W_r^n(D) = H^n(Lη_μ D ⊗^L_{A_inf} A_inf/ξ̃_r)`, `μ = [ε] - 1`, for a complex `D` of
`A_inf`-modules on whose terms `μ` acts injectively: the `n`-th cohomology of the mapping cone of
multiplication by `ξ̃_r` on `η_μ D`.
Regime: `ε` is any element of `O♭`, `O` any commutative ring with `p` not a unit. BMS §11.1.2
takes `ε = (1, ζ_p, ζ_{p²}, …)` for primitive `p`-power roots of unity in a perfectoid,
`p`-torsion-free `S`, with `μ` a non-zero-divisor; here that is the hypothesis
`Ainf.CyclotomicRegime ε` of the results. The cone computes `- ⊗^L A_inf/ξ̃_r` only where `ξ̃_r`
is a non-zero-divisor. Off the regime the value can be degenerate: at `ε = 1`, `μ = 0`, so `hD`
forces every term of `D` to be `0` and the group is `0`.
See more: bms-integral-padic-hodge, p. 91, prose.
See more: bms-integral-padic-hodge, §11.1.2, prose.
Catalogue: nt-not-the-groups-wr-n-d. -/
def wittGroup (ε : PreTilt O p) (D : CochainComplex (ModuleCat.{u} (Ainf O p)) ℤ)
    (hD : ∀ i, Mono ((Linear.toCatCenter (Ainf O p) _ (mu ε)).app (D.X i))) (r n : ℕ) :
    ModuleCat.{u} (Ainf O p) :=
  (CochainComplex.mappingCone (xiTilde ε r • 𝟙 (D.eta _ hD))).homology (n : ℤ)

end Ainf
