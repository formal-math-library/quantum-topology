/-
Proof of Kuperberg's theorem on the B2 spider.
-/
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Clasp
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.QuantumGroup.GenericParameterFact
import Canon.Skein.Spider.B2Functor.Statements
import Mathlib.Analysis.Complex.Basic

/-!
# The B2 spider presents the fundamental tensor category of `U_q(sp_4)`: proof

The classification of the non-elliptic webs gives their injection into weight paths; spanning,
leading terms and the bound on the invariants then give the bases and the equivalence, and the
equivalence the dimensions of the clasped web spaces.
-/

open CategoryTheory MonoidalCategory

namespace Skein.B2

open QuantumGroup FurtherNotions.B2Clasp

/-- Over `ℂ(q)` the B2 spider presents the category of the tensor products of the two fundamental
modules of `U_q(sp_4)`, the non-elliptic webs give bases, and the clasped web spaces have the
dimensions of the invariants of tensor products of irreducible modules.

Route: the interpretation functor, which the source takes from its reference 9, is
`Skein.B2.interpretation`; that it respects the relations is checked on state sums
(`Skein.B2.stateOp_ideal`).  The relations show that non-elliptic webs span
(`Skein.B2.span_basisWeb_eq_top`).
Departures: that every invariant comes from webs, the source proves at `q = 1` by Tannaka–Krein
duality and then has for generic `q`.  Here the duality is not used; dimensions are compared over
`ℂ(q)` itself.  The source proves the clasped case first, by minimal cut paths, cores and a
comparison with the Grothendieck ring.  Here the unclasped case comes first.  A non-elliptic web is
brought to cups and crossings followed by merges (`Skein.B2.normal_of_run`); crossing the merged
chords and doubling the double ones gives a matching without three pairwise crossing chords that
determines the web, and its rows give an injection into dominant paths to zero
(`Skein.B2.exists_code_nonElliptic`, `Skein.B2.exists_code`).  Webs with prescribed leading paths
show that the state sums have at least this rank (`Skein.B2.card_le_finrank_reach`), and the
invariants are at most as many as the paths (`Skein.B2.finrank_invariants_le`).  The equality of
dimensions gives the bases, and bending strands full faithfulness
(`Skein.PlanarWebCategory.full_and_faithful_of_bijective_map`).  That the intertwiners of the vertex
form a line is read off from the basis (`Skein.B2.finrank_vertex_of_code`).  The clasped case
follows (`Skein.B2.finrank_claspedWebSpace`): the module of a clasp splits off the irreducible
module of its highest weight, and the rest factors through words of smaller weight. -/
theorem exists_spiderFunctor_equivalence_proved :
    Module.finrank (RatFunc ℂ)
        (B2Fundamental.V₁ (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) ⊗ B2Fundamental.V₁
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) ⟶
          B2Fundamental.V₂ (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) = 1 ∧
      (∃ Φ : SpiderFunctor (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero),
        (Φ.functor.Full ∧ Φ.functor.Faithful ∧
          Φ.functor.essImage = isTensorWord (strandRep
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))) ∧
        ∀ s : List signature.Colour,
          (LinearIndependent (RatFunc ℂ) (basisWeb
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (s := s)) ∧
            Submodule.span (RatFunc ℂ) (Set.range (basisWeb
                (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) (s := s))) = ⊤) ∧
          (LinearIndependent (RatFunc ℂ)
              (fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
                Φ.invariant c.1) ∧
            Submodule.span (RatFunc ℂ)
                (Set.range fun c : {c : extendedSignature.WebClass [] s // IsNonElliptic c} =>
                  Φ.invariant c.1) = ⊤) ∧
          Module.finrank (RatFunc ℂ) ((⟨[]⟩ : Spider
              (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) ⟶ ⟨s⟩) =
            Module.finrank (RatFunc ℂ)
              (𝟙_ (Hopf.FDRep (RatFunc ℂ)
                  (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                    (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
                tensorWord (strandRep
                    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)) s)) ∧
      ∀ C : List (List signature.Colour),
        Module.finrank (RatFunc ℂ) (ClaspedWebSpace
            (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C) =
          Module.finrank (RatFunc ℂ)
            (𝟙_ (Hopf.FDRep (RatFunc ℂ)
                (Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                  (RootDatum.rootLattice CartanDatum.typeB2))) ⟶
              tensorWord (simpleRep (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero))
                (C.map weight)) := by
  obtain ⟨h1, Φ, h, hs⟩ := spiderFunctor_equivalence_of_code (q := genericParameter ℂ)
    exists_code_nonElliptic
  have := h.1
  have := h.2.1
  exact ⟨h1, ⟨Φ, h, hs⟩, finrank_claspedWebSpace Φ two_ne_zero⟩

end Skein.B2
