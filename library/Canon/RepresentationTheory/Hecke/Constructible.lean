import Canon.RepresentationTheory.Hecke.Asymptotic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.RepresentationTheory.FDRep

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace FDRep

variable (G : Type) [Group G]

/-- `Irr G`: the isomorphism classes of simple finite-dimensional complex representations of `G`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def Irr : Type 1 := {X : Quotient (isIsomorphicSetoid (FDRep ℂ G)) // Simple X.out}

/-- `K(G)`: the `ℂ`-vector space with basis `Irr G` (the complexified Grothendieck group).
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
abbrev GrothendieckSpace : Type 1 := Irr G →₀ ℂ

variable {G}

/-- A chosen simple representation in the class `E ∈ Irr G`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def Irr.rep (E : Irr G) : FDRep ℂ G := E.1.out

/-- The representative of `E ∈ Irr G` is simple.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
instance (E : Irr G) : Simple E.rep := E.2

open Classical in
/-- The element of `K(G)` with coefficients `f`, or `0` if `f` has infinite support.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def Irr.finsuppOfFun (f : Irr G → ℂ) : GrothendieckSpace G :=
  if h : (Function.support f).Finite then Finsupp.ofSupportFinite f h else 0

/-- The class `Σ_E [E : V] E ∈ K(G)` of a representation `V`, `[E : V] = dim Hom_G(E, V)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def classOf (V : FDRep ℂ G) : GrothendieckSpace G :=
  Irr.finsuppOfFun fun E ↦ (finrank ℂ (E.rep ⟶ V) : ℂ)

variable {K : Type} [Group K]

/-- The coefficient of `E` in `j(E'')`: `[E'' : E] = dim Hom_K(E'', Res_φ E)` if `a_E = a'_{E''}`,
and `0` otherwise.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def truncatedInductionCoeff (φ : K →* G) (a : Irr G → ℕ) (a' : Irr K → ℕ) (E'' : Irr K)
    (E : Irr G) : ℂ :=
  if a E = a' E'' then (finrank ℂ (E''.rep ⟶ (Action.res _ φ).obj E.rep) : ℂ) else 0

/-- Truncated induction `j : K(K) → K(G)`, `j(E'') = Σ_{E ∈ Irr G, a_E = a'_{E''}} [E'' : E] E`,
extended `ℂ`-linearly; for `φ : W_I ↪ W` and Lusztig's `a`-invariants it is `j_{W_I}^W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §20.15, p. 98.
Catalogue: rt-con-truncated-induction. -/
def truncatedInduction (φ : K →* G) (a : Irr G → ℕ) (a' : Irr K → ℕ) :
    GrothendieckSpace K →ₗ[ℂ] GrothendieckSpace G :=
  Finsupp.linearCombination ℂ fun E'' ↦ Irr.finsuppOfFun (truncatedInductionCoeff φ a a' E'')

end FDRep

namespace CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The inclusion `W_J ↪ W_I` of standard parabolic subgroups for `J ⊆ I`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.29, p. 116.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations. -/
def parabolicInclusion {J I : Set B} (h : J ⊆ I) :
    cs.parabolicSubgroup J →* cs.parabolicSubgroup I :=
  Subgroup.inclusion (Subgroup.closure_mono (Set.image_mono h))

/-- The sign representation of `W_I` on `ℂ`: `w` acts by `sgn(w) = (-1)^{ℓ(w)}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.29, p. 116.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations. -/
def signRep (I : Set B) : FDRep ℂ (cs.parabolicSubgroup I) :=
  FDRep.of (V := ℂ)
    { toFun := fun w ↦ ((cs.sign w : ℤ) : ℂ) • LinearMap.id
      map_one' := by
        simp only [OneMemClass.coe_one, map_one, Units.val_one, Int.cast_one, one_smul,
          Module.End.one_eq_id]
      map_mul' := fun w w' ↦ by
        ext
        simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, Module.End.mul_apply,
          LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one] }

/-- `E ↦ E ⊗ sgn` on `K(W_I)`, extended `ℂ`-linearly.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.29, p. 116.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations. -/
def signTwist (I : Set B) :
    FDRep.GrothendieckSpace (cs.parabolicSubgroup I) →ₗ[ℂ]
      FDRep.GrothendieckSpace (cs.parabolicSubgroup I) :=
  Finsupp.linearCombination ℂ fun E ↦ FDRep.classOf (E.rep ⊗ cs.signRep I)

/-- `IsConstructible a I x`: `x ∈ Con(W_I)` for the `a`-invariants `a J` on `Irr W_J`. `Con(W_∅)` is
the unit representation; for `I ≠ ∅`, `Con(W_I)` consists of `j(E')` and `j(E') ⊗ sgn` with
`j = j_{W_J}^{W_I}`, `J ⊊ I`, `E' ∈ Con(W_J)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.1, p. 103.
Catalogue: rt-def-lusztig-s-constructible-representations. -/
inductive IsConstructible (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ) :
    (I : Set B) → FDRep.GrothendieckSpace (cs.parabolicSubgroup I) → Prop
  | unit : IsConstructible a ∅ (FDRep.classOf (𝟙_ _))
  | induce {J I : Set B} (h : J ⊂ I) {x} : IsConstructible a J x →
      IsConstructible a I (FDRep.truncatedInduction (cs.parabolicInclusion h.subset) (a I) (a J) x)
  | sign {J I : Set B} (h : J ⊂ I) {x} : IsConstructible a J x →
      IsConstructible a I (cs.signTwist I
        (FDRep.truncatedInduction (cs.parabolicInclusion h.subset) (a I) (a J) x))

/-- `Con(W) = Con(W_S)`, the constructible representations of `W` for the `a`-invariants `a`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.1, p. 103.
Catalogue: rt-def-lusztig-s-constructible-representations. -/
def constructibleSet (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ) :
    Set (FDRep.GrothendieckSpace (cs.parabolicSubgroup Set.univ)) :=
  {x | cs.IsConstructible a Set.univ x}

/-- `L : W → ℤ` is a weight function: `L(ww') = L(w) + L(w')` whenever `ℓ(ww') = ℓ(w) + ℓ(w')`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §3.1, p. 22.
Catalogue: rt-def-weight-function. -/
def IsWeightFunction (L : W → ℤ) : Prop :=
  ∀ w w', cs.length (w * w') = cs.length w + cs.length w' → L (w * w') = L w + L w'

/-- Weight functions `L : W → ℕ` with `L(s) > 0` for every simple reflection `s`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.29, p. 116.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations. -/
def PositiveWeightFunction : Type :=
  {L : W → ℕ // cs.IsWeightFunction (fun w ↦ (L w : ℤ)) ∧ ∀ i, 0 < L (cs.simple i)}

/-- `L ~ L'`: `Con_L(W) = Con_{L'}(W)`, where `aInv L` is the family of `a`-invariants of
`(W_I, L)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.29, p. 116.
Catalogue: rt-def-equivalence-weight-functions-constructible-representations. -/
def constructibleEquiv
    (aInv : (W → ℕ) → (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ) :
    Setoid cs.PositiveWeightFunction :=
  Setoid.ker fun L ↦ cs.constructibleSet (aInv L.1)

end CoxeterSystem
