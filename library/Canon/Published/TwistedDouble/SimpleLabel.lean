/-
The labels of the simple modules over the twisted quantum double of a finite group.
-/
import Canon.Lemmas.Links.TwistedDouble.InducedIso
import Canon.TensorCat.Simples

/-!
# Labels of the simple modules over the twisted quantum double

Let `G` be a finite group and `ω` a normalized 3-cocycle of `G` with values in the units of a field
`k`. The simple modules over the twisted quantum double `D^ω G` are parametrized by the couples
`(g, χ)` of a representative `g` of a conjugacy class of `G` and an irreducible `α_g`-projective
representation `χ` of the centralizer of `g`, up to isomorphism. The simple module of `(g, χ)` is
induced from `χ`.

## Main definitions

* `Published.TwistedDouble.SimpleLabel ω r`: the couples `(g, χ)`, for a choice `r` of
  representatives of the conjugacy classes.
* `Published.TwistedDouble.SimpleLabel.simpleClass hω l`: the isomorphism class of the simple module
  with the label `l`. That this is a bijection is proved in
  `Canon.Lemmas.Links.TwistedDouble.SimpleLabelEquiv`.
-/

universe u

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G]

/-- The labels of the simple modules over the twisted quantum double `D^ω G`: the couples `(g, χ)` of
a representative `g` of a conjugacy class of `G` and the isomorphism class `χ` of an irreducible
`α_g`-projective representation of the centralizer of `g`. The function `r` chooses a representative
of each conjugacy class.

See more: mignard-schauenburg-modular-categories-are p.6
Convention: a character is given by the isomorphism class of its representation. -/
def SimpleLabel (ω : G × G × G → kˣ) (r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}) :
    Type (u + 1) :=
  Σ c : ConjClasses G, TensorCat.SimpleClass
    (TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {r.1 c}) (stabilizerCocycle ω (r.1 c)))

/-- The simple module over `D^ω G` with the label `(g, χ)`, up to isomorphism: the module induced from
`χ`.

See more: mignard-schauenburg-modular-categories-are p.6 -/
noncomputable def SimpleLabel.simpleClass [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
    {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}}
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (l : SimpleLabel ω r) :
    TensorCat.SimpleClass (RepObj ω hω) :=
  Quotient.liftOn l.2
    (fun V => have := V.2; have := simple_inducedModule (V := V.1) (hω := hω)
      TensorCat.SimpleClass.mk (inducedModule (r.1 l.1) V.1 hω))
    fun _ _ ⟨f⟩ => Quotient.sound (s := TensorCat.simpleSetoid (RepObj ω hω)) ⟨inducedIso hω f⟩

end Published.TwistedDouble
