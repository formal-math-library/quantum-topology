/-
Free abelian groups on oriented points, and homomorphisms that count with signs.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Chain groups of oriented points

When each point of a set carries two orientations, the sum over the points of the infinite cyclic
groups on their orientations is presented by all oriented points, with a relation for each pair
that stand for one point: they agree up to the sign that compares their orientations.  A count of
configurations between oriented points, each with a sign, gives a homomorphism of such groups.

## Main definitions

* `FarTopology.Excision.SignedQuotient`: the group on oriented points modulo a signed relation.
* `FarTopology.Excision.countHom`: the homomorphism of a signed count.
-/

open Set

noncomputable section

namespace FarTopology.Excision

variable {α : Type*} {β : Type*} {X : Type*}

/-- The relations of a signed relation: `p = ε q` when `p` and `q` are related with the sign `ε`,
which is `1` or `-1`. -/
def signedRelations (R : α → α → ℤ → Prop) : AddSubgroup (α →₀ ℤ) :=
  AddSubgroup.closure {z | ∃ p q ε, R p q ε ∧ IsUnit ε ∧
    z = Finsupp.single p 1 - Finsupp.single q ε}

/-- The free abelian group on `α` modulo the relations of a signed relation. -/
abbrev SignedQuotient (R : α → α → ℤ → Prop) : Type _ :=
  (α →₀ ℤ) ⧸ signedRelations R

/-- The element of the oriented point `p`. -/
def SignedQuotient.point (R : α → α → ℤ → Prop) (p : α) : SignedQuotient R :=
  QuotientAddGroup.mk (Finsupp.single p 1)

/-- Two related points give elements that differ by the sign of the relation. -/
theorem SignedQuotient.point_eq_zsmul {R : α → α → ℤ → Prop} {p q : α} {ε : ℤ} (h : R p q ε)
    (hε : IsUnit ε) : point R p = ε • point R q := by
  rw [point, point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one,
    eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  exact AddSubgroup.subset_closure ⟨p, q, ε, h, hε, rfl⟩

open Classical in
/-- The sum over the configurations `x` of `σ q`, where `N p x q σ` says that `x` leads from `p`
to `q` with the sign `σ`.  A configuration without exactly one such element contributes `0`, and
so does an infinite sum. -/
def countValue (R : β → β → ℤ → Prop) (N : α → X → β → ℤ → Prop) (p : α) : SignedQuotient R :=
  ∑ᶠ x, if h : ∃! v, ∃ q σ, N p x q σ ∧ IsUnit σ ∧ v = σ • SignedQuotient.point R q then h.choose
    else 0

open Classical in
/-- The homomorphism of a signed count: it sends `p` to `countValue R' N p` when this respects the
relations of the source, and is `0` otherwise. -/
def countHom (R : α → α → ℤ → Prop) (R' : β → β → ℤ → Prop) (N : α → X → β → ℤ → Prop) :
    SignedQuotient R →+ SignedQuotient R' :=
  if h : signedRelations R ≤
      (Finsupp.liftAddHom fun p => zmultiplesHom (SignedQuotient R') (countValue R' N p)).ker then
    QuotientAddGroup.lift _ _ h
  else 0

/-- A count that respects the relations sends each oriented point to its sum. -/
theorem countHom_point {R : α → α → ℤ → Prop} {R' : β → β → ℤ → Prop}
    {N : α → X → β → ℤ → Prop}
    (h : ∀ p q ε, R p q ε → IsUnit ε → countValue R' N p = ε • countValue R' N q) (p : α) :
    countHom R R' N (SignedQuotient.point R p) = countValue R' N p := by
  have hle : signedRelations R ≤
      (Finsupp.liftAddHom fun p => zmultiplesHom (SignedQuotient R') (countValue R' N p)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨a, b, ε, hR, hε, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, h a b ε hR hε, one_zsmul, sub_self]
  rw [countHom, dif_pos hle, SignedQuotient.point, QuotientAddGroup.lift_mk,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

end FarTopology.Excision
