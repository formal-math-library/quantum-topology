/-
The vacua of `sl(N)` on the pointed curves of a labelled marked surface, with the operators by
which they propagate and by which the motions of curves act.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations

/-!
# Vacua on pointed curves

For weights of `sl(N)` of level `K` at the marked points of a surface, the vacua of a pointed
curve are the linear forms on the tensor product of the integrable modules of these weights and of
the weight `0` at the further points that are killed by the matrix-valued functions regular off
all the points.  A form for the curve with more of these points restricts to one for fewer by
inserting highest vectors, and a motion of curves acts by Sugawara's operators.

## Main definitions

* `FarTopology.ConformalBlocks.vacua`: the vacua of a pointed curve.
* `FarTopology.ConformalBlocks.IsPropagation`: forms which propagation of vacua relates.
* `FarTopology.ConformalBlocks.motionOperator`: the operator of the expansions of a motion.
-/

noncomputable section

open scoped TensorProduct Topology Manifold ContDiff
open BordismB CFT LieAlgebra QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- The weights of `sl(N)` of level `K`. -/
abbrev Weight (N K : ℕ) : Type :=
  {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} {S : MarkedSurface} {m : ℕ}

/-- The weight `0`, as a weight of level `K`. -/
def zeroWeight : Weight N K :=
  ⟨0, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun _ => le_rfl, by simp⟩⟩

/-- The weights at all points of a pointed curve: the given ones at the marked points and `0` at
the further points. -/
def pointWeight (l : S.points → Weight N K) : PointIndex S m → Weight N K :=
  Sum.elim l fun _ => zeroWeight hN

/-- The tensor product of the integrable modules at all points of a pointed curve. -/
abbrev StateSpace (l : S.points → Weight N K) (m : ℕ) : Type :=
  ⨂[ℂ] i : PointIndex S m, slModule hN (pointWeight hN l i)

/-- The **space of vacua** of a pointed curve with weights of level `K` at the marked points: the
linear forms on the tensor product of the integrable modules of these weights, and of the weight
`0` at the further points, which vanish on the image of every `f ⊗ x`, for `x` in `sl(N)` and `f`
holomorphic off the points and meromorphic at them; that is, the dual of the coinvariants.  The
surface may be disconnected or empty: on the empty surface the space is `ℂ`, and on a disjoint
union the functions of the components are independent.

See more: andersen-ueno-rt-from-cft p.22
Convention: the vacua of a labelled surface are met on curves with further points of weight `0`, as propagation of vacua allows, so that every component has a point; each weight stands for one chosen module, unique up to isomorphism. -/
def vacua (c : PointedCurve S m) (l : S.points → Weight N K) :
    Submodule ℂ (Module.Dual ℂ (StateSpace hN l m)) :=
  haveI := Classical.decEq (PointIndex S m)
  (conformalRelations c.insertion fun i => slRep hN (pointWeight hN l i)).dualAnnihilator

/-- The pointed curve `c'` has the complex structure of `c`, the points of `c`, the further one
with index `k` as that with index `j k`, and near these the same coordinates; it may have more
points. -/
def IsExtension {m' : ℕ} (j : Fin m ↪ Fin m') (c : PointedCurve S m) (c' : PointedCurve S m') :
    Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) (M' := c'.complexStructure.Curve)
      (id : S.surface.carrier → S.surface.carrier) ∧
    ∀ i, c'.point (i.map id j) = c.point i ∧ c'.coord (i.map id j) =ᶠ[𝓝 (c.point i)] c.coord i

/-- The form `Φ'` for more points and the form `Φ` for fewer are related by **propagation of
vacua** along `j`: `Φ'` takes a tensor with the highest vector of weight `0` at every new point to
the value of `Φ` at the tensor of the other factors.

See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Section 4.4, Theorem 4.3 (after Tsuchiya, Ueno, Yamada, 1989)
Convention: a relation between forms, given on the pure tensors, which span. -/
def IsPropagation {m' : ℕ} (j : Fin m ↪ Fin m') (l : S.points → Weight N K)
    (Φ : Module.Dual ℂ (StateSpace hN l m)) (Φ' : Module.Dual ℂ (StateSpace hN l m')) : Prop :=
  ∀ (u : ∀ i : PointIndex S m, slModule hN (pointWeight hN l i))
      (u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)),
    (∀ p, u' (Sum.inl p) = u (Sum.inl p)) → (∀ k, u' (Sum.inr (j k)) = u (Sum.inr k)) →
      (∀ k ∉ Set.range j, u' (Sum.inr k) = slHighestVector hN (zeroWeight hN)) →
        Φ' (PiTensorProduct.tprod ℂ u') = Φ (PiTensorProduct.tprod ℂ u)

/-- Sugawara's operator `L n` on the integrable module of a weight, for the trace form. -/
def sugawaraOperator (w : Weight N K) (n : ℤ) : Module.End ℂ (slModule hN w) :=
  haveI : NeZero N := ⟨by omega⟩
  (AffineLaurent.currents (slRep hN w) (isSmoothModule_slRep hN w)).sugawara
    SpecialLinear.traceForm_nondegenerate (Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ))
    (slTraceForm_isSymm N) (N : ℂ) n

/-- Each vector is killed by the operators `L n` of high index. -/
theorem exists_sugawaraOperator_apply_eq_zero (w : Weight N K) (u : slModule hN w) :
    ∃ b : ℤ, ∀ n, b < n → sugawaraOperator hN w n u = 0 :=
  haveI : NeZero N := ⟨by omega⟩
  (AffineLaurent.currents (slRep hN w)
    (isSmoothModule_slRep hN w)).exists_sugawara_apply_eq_zero _ _ _ u

/-- The operator of the vector field `ℓ(s) d/ds` on the module of a weight: `-∑ aₖ L (k - 1)`
for `ℓ = ∑ aₖ sᵏ`, whose bracket with a loop `f ⊗ x` is `ℓ f' ⊗ x`. -/
def fieldOperator (w : Weight N K) (ℓ : LaurentSeries ℂ) : Module.End ℂ (slModule hN w) :=
  -LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero hN w)
    (HahnSeries.single (-1) 1 * ℓ)

/-- The **operator of a motion**, by the Sugawara construction: for expansions `ℓ i` at the
points, the sum over the points of the operator of `ℓ i` on the factor there.

See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Sections 4.2 and 6.1 (after Tsuchiya, Ueno, Yamada, 1989)
Convention: it is `-T[ℓ]` for `T[ℓ] = ∑ aₖ L (k - 1)`, the sign with which its bracket with a loop `f ⊗ x` is `ℓ f' ⊗ x`; forms move by composing with it. As for the vacua, the points include further ones of weight `0`, as propagation of vacua allows. -/
def motionOperator (l : S.points → Weight N K) (ℓ : PointIndex S m → LaurentSeries ℂ) :
    Module.End ℂ (StateSpace hN l m) :=
  haveI := Classical.decEq (PointIndex S m)
  ∑ i, PiTensorProduct.map
    (Function.update (fun _ => LinearMap.id) i (fieldOperator hN (pointWeight hN l i) (ℓ i)))

end FarTopology.ConformalBlocks

end
