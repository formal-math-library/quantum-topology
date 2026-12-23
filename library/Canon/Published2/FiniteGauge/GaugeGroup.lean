import Canon.Lemmas.Covering.GaugeGroup

/-!
# The gauge group relative to a subset

A flat principal bundle over a space `X` with structure group `G` and a chosen point in every fibre
is a path transport, an element of `G` for every path.  The gauge transformations, the functions
from `X` to `G`, change the chosen points.  Those that are `1` on a subset `B` fix the points over
`B`; for a manifold with boundary `B`, they are the gauge transformations of the fields with a fixed
restriction to the boundary.

## Main definitions

* `Published2.FiniteGauge.relativeGaugeGroup G B`: the functions to `G` that are `1` on `B`.
* `Published2.FiniteGauge.gaugeAction B C hC`: its action on the path transports in `C`.
-/

namespace Published2.FiniteGauge

variable {X : Type*} {G : Type*} [Group G]

variable (G) in
/-- The **relative gauge group** of a set `X` and a subset `B`: the group of the functions from `X`
to `G` that are `1` on `B`, with pointwise multiplication.  The functions need not be continuous.

See more: standard textbooks -/
def relativeGaugeGroup (B : Set X) : Subgroup (X → G) := Subgroup.pi B fun _ => ⊥

@[simp]
theorem mem_relativeGaugeGroup {B : Set X} {k : X → G} :
    k ∈ relativeGaugeGroup G B ↔ ∀ x ∈ B, k x = 1 := Iff.rfl

variable [TopologicalSpace X]

/-- The **action of the relative gauge group** on the path transports of a set `C` that it
preserves. The gauge transformation `k` changes the transport `g` of a path from `x` to `y` to
`k x * g * (k y)⁻¹`: it acts by the gauge transformation by `k⁻¹`.

See more: standard textbooks
Convention: gauge transformations act from the right; their inverses act from the left. -/
@[implicit_reducible]
def gaugeAction (B : Set X) (C : Set (PathTransport X G))
    (hC : ∀ τ ∈ C, ∀ k ∈ relativeGaugeGroup G B, τ.gauge k ∈ C) :
    MulAction (relativeGaugeGroup G B) C where
  smul k τ := ⟨τ.1.gauge (k⁻¹).1, hC τ τ.2 (k⁻¹).1 (k⁻¹).2⟩
  one_smul τ := Subtype.ext <| (congrArg τ.1.gauge (funext fun _ => inv_one)).trans τ.1.gauge_one
  mul_smul k l τ := Subtype.ext <| (congrArg τ.1.gauge (funext fun _ => mul_inv_rev _ _)).trans
    (τ.1.gauge_gauge (l⁻¹).1 (k⁻¹).1).symm

end Published2.FiniteGauge
