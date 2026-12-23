import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Lemmas.LMO.GlueGraft
import Canon.Lemmas.LMO.Trees
import Mathlib.Data.Set.Card

/-!
# Formal integration in negative dimension

The invariant of Le, Murakami and Ohtsuki is a formal integral over variables of dimension `-2 m`
(Bar-Natan, Garoufalidis, Rozansky and Thurston, *The Århus integral of rational homology 3-spheres
III*).  The integrand is a combination of uni-trivalent graphs whose legs are coloured by the
variables. Only the graphs with exactly `2 m` legs of each colour contribute, each by the sum over
all ways of pairing up the legs of each colour.  The value lies in the space of trivalent graphs
modulo two relations: a circle without vertices is `-2 m`, and the sum over all pairings of
`2 m + 2` legs is zero.

## Main definitions

* `Published2.NegativeIntegral.IsBalanced m col`: there are `2 m` legs of each colour.
* `Published2.NegativeIntegral.LegPairing col`: the pairings of the legs of each colour.
* `Published2.NegativeIntegral.gluePairs δ col`: the sum over these pairings of the glued graphs.
* `Published2.NegativeIntegral.value k X m`: the integral before the second relation is imposed.
* `Published2.NegativeIntegral.pairingRelation k m`: the second relation.
* `Published2.NegativeIntegral.integral k X m`: the formal integral.
-/

noncomputable section

open Jacobi FiniteTypeFoundations

universe u

namespace Published2.NegativeIntegral

variable {L X : Type}

/-- Legs coloured by `X` are **balanced** for the integral in dimension `-2 m` if there are exactly
`2 m` legs of each colour.

See more: bgrt-aarhus-integral-rational-2 p.2 -/
def IsBalanced (m : ℕ) (col : L → X) : Prop := ∀ x, (col ⁻¹' {x}).encard = 2 * m

/-- The **pairings of the legs of each colour**: the ways of dividing the legs into pairs of legs of
the same colour, each given by the permutation that exchanges the two legs of every pair.

See more: bgrt-aarhus-integral-rational-2 p.2 -/
abbrev LegPairing (col : L → X) : Type :=
  {φ : Equiv.Perm L // ∀ l, φ (φ l) = l ∧ φ l ≠ l ∧ col (φ l) = col l}

instance (col : L → X) (φ : LegPairing col) : IsEmpty {l : L // φ.1 l = l} :=
  ⟨fun l => (φ.2 l.1).2.1 l.2⟩

variable {k : Type u} [CommRing k] [Fintype L] [DecidableEq L]

open Classical in
/-- The **sum over all ways of pairing up the legs of each colour**, as a linear map on the
combinations of graphs with the legs `L`: the legs of each pair are glued, which leaves a graph
without legs.

See more: bgrt-aarhus-integral-rational-2 p.2
Convention: a circle without vertices that arises is replaced by the factor `δ`. -/
def gluePairs (δ : k) (col : L → X) : Space k L →ₗ[k] Space k Empty :=
  letI := Fintype.ofFinite (LegPairing col)
  ∑ φ : LegPairing col, (Space.relabelLegs k (Equiv.equivOfIsEmpty {l : L // φ.1 l = l} Empty)).comp
    (Space.contract k δ φ.1 fun l => (φ.2 l).1)

/-- The pairings of the legs correspond under a renaming of the legs. -/
private def LegPairing.congr {L M : Type} (e : L ≃ M) (col : M → X) :
    LegPairing (col ∘ e) ≃ LegPairing col :=
  e.permCongr.subtypeEquiv fun φ => by
    rw [← e.forall_congr_right]
    simp [Equiv.permCongr_apply]

private theorem gluePairs_relabelLegs {M : Type} [Fintype M] [DecidableEq M] (δ : k) (e : L ≃ M)
    (col : M → X) (x : Space k L) :
    gluePairs δ col (Space.relabelLegs k e x) = gluePairs δ (col ∘ e) x := by
  classical
  let _ := Fintype.ofFinite (LegPairing col)
  let _ := Fintype.ofFinite (LegPairing (col ∘ e))
  rw [gluePairs, gluePairs, LinearMap.sum_apply, LinearMap.sum_apply]
  refine (Fintype.sum_equiv (LegPairing.congr e col) _ _ fun φ => ?_).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    Space.contract_relabelLegs k δ e (fun l => (φ.2 l).1)
      (fun l => ((LegPairing.congr e col φ).2 l).1) fun l => by
        change e.permCongr φ.1 (e l) = _
        simp, LMO.relabelLegs_relabelLegs]
  congr 2
  exact Subsingleton.elim _ _

/-- The **formal integral in dimension `-2 m`**, before the relation `P_{m+1}` is imposed, as a
linear map from the combinations of graphs with legs coloured by `X` to those of trivalent graphs.
A graph with exactly `2 m` legs of each colour goes to the sum over all ways of pairing up the legs
of each colour, where every circle without vertices counts as `-2 m`; every other graph goes to
zero.

See more: bgrt-aarhus-integral-rational-2 p.2
Convention: the source's pairing of the integrand with struts, modulo its relation `O_m`, which replaces a circle by `-2 m`; the integrand is a finite combination of graphs, and the colours form any set. -/
def value (k : Type u) [CommRing k] (X : Type) (m : ℕ) : DiagramSpace k X →ₗ[k] Space k Empty :=
  open Classical in
  DiagramSpace.lift (fun L _ _ col => if IsBalanced m col then gluePairs (-2 * m : k) col else 0)
    fun L M _ _ _ _ e col x => by
      have h : IsBalanced m (col ∘ e) ↔ IsBalanced m col := by
        refine forall_congr' fun c => ?_
        rw [Set.preimage_comp, ← Equiv.image_symm_eq_preimage, e.symm.injective.encard_image]
      by_cases hb : IsBalanced m col
      · rw [if_pos hb, if_pos (h.2 hb), gluePairs_relabelLegs]
      · rw [if_neg hb, if_neg (mt h.1 hb), LinearMap.zero_apply, LinearMap.zero_apply]

/-- The **relation `P_{m+1}`**, together with the relation `O_m`: the submodule of the space of
trivalent graphs spanned by the sums over all ways of gluing the legs of a graph with `2 m + 2` legs
in pairs, where every circle without vertices counts as `-2 m`.

See more: bgrt-aarhus-integral-rational-2 p.2 -/
def pairingRelation (k : Type u) [CommRing k] (m : ℕ) : Submodule k (Space k Empty) :=
  LinearMap.range (gluePairs (-2 * m : k) fun _ : Fin (2 * m + 2) => ())

/-- The **formal integral in dimension `-2 m`**: the class of `value k X m G` modulo the relation
`P_{m+1}`.

See more: bgrt-aarhus-integral-rational-2 p.2 -/
def integral (k : Type u) [CommRing k] (X : Type) (m : ℕ) :
    DiagramSpace k X →ₗ[k] Space k Empty ⧸ pairingRelation k m :=
  (pairingRelation k m).mkQ.comp (value k X m)

end Published2.NegativeIntegral
