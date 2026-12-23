/-
The Artin monoid of a Coxeter matrix and its simple elements.
-/
import Canon.Lemmas.Coxeter.ArtinTits
import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# Artin monoids

The braid relations of a Coxeter matrix involve no inverses, so that they present a monoid beside
the Artin group.  The elements of the Coxeter group lift to the monoid along reduced expressions.

## Main definitions

* `Published3.Coxeter.ArtinMonoid M`: the monoid presented by the generators `σ_s` and the braid
  relations of `M`.
* `Published3.Coxeter.ArtinMonoid.generator M s`: the generator `σ_s`.
* `Published3.Coxeter.ArtinMonoid.toArtinGroup M`: the natural homomorphism to the Artin group.
* `Published3.Coxeter.ArtinMonoid.simpleElement M w`: the lift `κ(w)` of an element `w` of the
  Coxeter group.
-/

namespace Published3.Coxeter

variable {B : Type*} (M : CoxeterMatrix B)

/-- The braid relations as relations between positive words: for two different indices `s`, `t`
with a finite entry `m_st` of `M`, the words `s t s ⋯` and `t s t ⋯` with `m_st` letters, which
alternate between `s` and `t`, are related. -/
def braidRel (u v : FreeMonoid B) : Prop :=
  ∃ s t, s ≠ t ∧ M s t ≠ 0 ∧ u = FreeMonoid.ofList (CoxeterSystem.braidWord M s t) ∧
    v = FreeMonoid.ofList (CoxeterSystem.braidWord M t s)

/-- The **Artin monoid** of the Coxeter matrix `M`: the monoid presented by a generator `σ_s` for
each index `s` and by the relations `σ_s σ_t σ_s ⋯ = σ_t σ_s σ_t ⋯`, with `m_st` factors on each
side, for the indices `s ≠ t` whose entry `m_st` is finite.

See more: paris-braid-groups-artin p.18
Convention: an infinite entry of `M` is written `0`, as in Mathlib. -/
def ArtinMonoid : Type _ := PresentedMonoid (braidRel M)
deriving Monoid

namespace ArtinMonoid

/-- The generator `σ_s` of the Artin monoid.

See more: paris-braid-groups-artin p.18 -/
def generator (s : B) : ArtinMonoid M := PresentedMonoid.of (braidRel M) s

/-- The **natural homomorphism** from the Artin monoid to the Artin group of the same Coxeter
matrix, which sends each generator `σ_s` to the generator `σ_s`.  Its values are the positive
elements of the Artin group.

See more: paris-braid-groups-artin p.18 -/
def toArtinGroup : ArtinMonoid M →* M.BraidGroup :=
  PresentedMonoid.lift M.braidGenerator (by
    rintro _ _ ⟨s, t, -, -, rfl, rfl⟩
    simpa [FreeMonoid.lift_ofList] using M.braidGenerator_braidWord s t)

/-- The **simple element** `κ(w)` of the Artin monoid that lifts the element `w` of the Coxeter
group: the product `σ_{s₁} ⋯ σ_{s_l}` for a reduced expression `w = s₁ ⋯ s_l`.

See more: paris-braid-groups-artin p.18
Convention: the reduced expression is a chosen one; by a theorem of Tits the product does not depend on it. -/
noncomputable def simpleElement (w : M.Group) : ArtinMonoid M :=
  ((M.toCoxeterSystem.exists_isReduced w).choose.map (generator M)).prod

end ArtinMonoid

end Published3.Coxeter
