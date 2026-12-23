import Mathlib.RingTheory.Flat.Basic

/-- An integral domain `R` is a *Prüfer ring* (a Prüfer domain) if every ideal `I` of `R` is a
flat `R`-module, `I` carrying the `R`-module structure of a submodule of `R`. The zero ring is not
a Prüfer ring (it is not a domain).

Original citation: May, Ponto, More Concise Algebraic Topology, p. 433.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2 §1, before Lemma 1.2.
Catalogue: ht-def-pr-fer-ring. -/
class IsPruferDomain (R : Type*) [CommRing R] : Prop extends IsDomain R where
  /-- Every ideal of `R`, as an `R`-module, is flat.

  Original citation: May, Ponto, More Concise Algebraic Topology, p. 433.
  See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2 §1, before Lemma 1.2.
  Catalogue: ht-def-pr-fer-ring. -/
  flat_ideal (I : Ideal R) : Module.Flat R I
