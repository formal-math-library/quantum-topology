import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The logarithm of the wheels element and its operator

The wheels element is the exponential of a series of wheels whose coefficients are the modified
Bernoulli numbers. That series acts on Jacobi diagrams as a diagrammatic differential operator,
whose exponential is the wheeling map.

## Main definitions

* `Published2.WheelsLogarithm.series k`: the series `∑ b_m w_m`.
* `Published2.WheelsLogarithm.operator k s hs`: its operator `∑ b_m ∂_{w_m}` on the legs at `s`.
-/

noncomputable section

namespace Published2.WheelsLogarithm

open Jacobi TangleSpace

variable (k : Type*) [Field k] [CharZero k]

/-- The **series of wheels** `∑ b_m w_m`, the logarithm of the wheels element `Ω`: its term of
degree `m` is the wheel with `m` spokes, times the modified Bernoulli number `b_m`.

See more: bar-natan-le-thurston-wheels p.5
See more: cdm-vassiliev-book p.326
Convention: in the completed algebra of open diagrams of one colour, over any field of characteristic zero. The number `b_m` is zero for `m = 0` and for odd `m`, so that only even wheels occur. -/
def series : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk) :=
  GradedCompletion.mk _ fun m => ⟨algebraMap ℚ k (modifiedBernoulli m) • wheel k m,
    Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩

variable {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- A wheel with more spokes than there are legs acts by zero. -/
private theorem finite_support (x : TangleSpace k κ) :
    (Function.support fun m => algebraMap ℚ k (modifiedBernoulli m) •
      diffOp k s hs (wheel k m) x).Finite := by
  obtain ⟨n, hn⟩ := exists_mem_legsLE k κ s x
  refine (Finset.range (n + 1)).finite_toSet.subset fun m hm => ?_
  by_contra h
  have hw : wheel k m ∈ OpenSpace.balancedPart k m :=
    Submodule.subset_span ⟨wheelDiagram m, Fintype.card_fin m, Fintype.card_fin m, rfl⟩
  exact hm ((congrArg _ (diffOp_apply_eq_zero_of_mem_legsLE k s hs hw hn (by simpa using h))).trans
    (smul_zero _))

/-- The **operator of the logarithm of the wheels element**, `∑ b_m ∂_{w_m}`, on the Jacobi diagrams
with sites `S`. The operator `∂_{w_m}` of the wheel with `m` spokes glues all its legs to legs at
the site `s`, a colour, in all possible ways. On a given diagram the sum over `m` is finite, since
the wheel must not have more spokes than the diagram has legs at `s`. The exponential of the
operator is the wheeling map.

See more: cdm-vassiliev-book p.327
Convention: the diagrams may have a skeleton and legs of other colours, which the operator leaves alone; a gluing that leaves a component without a leg does not count, as for `Jacobi.diffOp`. -/
def operator : TangleSpace k κ →ₗ[k] TangleSpace k κ where
  toFun x := ∑ᶠ m, algebraMap ℚ k (modifiedBernoulli m) • diffOp k s hs (wheel k m) x
  map_add' x y := by
    rw [← finsum_add_distrib (finite_support k s hs x) (finite_support k s hs y)]
    simp only [map_add, smul_add]
  map_smul' r x := by
    rw [RingHom.id_apply, smul_finsum' r (finite_support k s hs x)]
    simp only [map_smul, smul_comm r]

end Published2.WheelsLogarithm

end
