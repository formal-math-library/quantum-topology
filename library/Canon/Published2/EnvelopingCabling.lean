/-
The maps between the tensor powers of an enveloping algebra that copy, delete and move factors.
-/
import Canon.Lie.EnvelopingTensorPower

/-!
# Cabling on tensor powers of an enveloping algebra

The coproduct of `U(g)` copies a tensor factor, the counit deletes it and the unit inserts a new
one.  Together they give a map between tensor powers for every partial map of the factors.

## Main definitions

* `Published2.EnvelopingCabling.cabling k g f`: this map.
-/

noncomputable section

namespace Published2.EnvelopingCabling

open UniversalEnvelopingAlgebra

open scoped TensorProduct

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]
  {J J' : Type*} [DecidableEq J']

attribute [local instance] LieRing.ofAssociativeRing

/-- The element `x` of `g` in the tensor factor `a`, with `1` in the other factors. -/
private def place (a : J') : g →ₗ⁅k⁆ ⨂[k] _ : J', UniversalEnvelopingAlgebra k g :=
  (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : J' => UniversalEnvelopingAlgebra k g)
    a).toLieHom.comp (ι k)

private theorem place_commute {a b : J'} (h : a ≠ b) (x y : g) :
    Commute (place k g a x) (place k g b y) := by
  change Commute (PiTensorProduct.singleAlgHom (R := k) a _) (PiTensorProduct.singleAlgHom b _)
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply]
  exact Commute.tprod (Pi.mulSingle_commute (f := fun _ : J' => UniversalEnvelopingAlgebra k g) h _ _)

/-- The sum of the copies of `x` in the factors in `s`, the iterated coproduct of `x`. -/
private def copies (s : Finset J') : g →ₗ⁅k⁆ ⨂[k] _ : J', UniversalEnvelopingAlgebra k g where
  toLinearMap := ∑ a ∈ s, (place k g a).toLinearMap
  map_lie' := fun {x y} => by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.sum_apply,
      LieHom.coe_toLinearMap, LieHom.map_lie, sum_lie, lie_sum]
    exact Finset.sum_congr rfl fun a ha => Eq.symm <| Finset.sum_eq_single_of_mem
      (f := fun b => ⁅place k g b x, place k g a y⁆) a ha
      fun b _ hb => sub_eq_zero.2 (place_commute k g hb x y)

private theorem copies_commute {s t : Finset J'} (h : Disjoint s t) (x y : g) :
    Commute (copies k g s x) (copies k g t y) := by
  change Commute ((∑ a ∈ s, (place k g a).toLinearMap) x) ((∑ a ∈ t, (place k g a).toLinearMap) y)
  simp only [LinearMap.sum_apply]
  exact Commute.sum_left _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb =>
    place_commute k g (h.forall_ne_finset ha hb) x y

variable [Fintype J] [DecidableEq J] [Fintype J']

/-- The *cabling* of the tensor powers of `U(g)` along a map `f` that gives for each new factor `a`
an old factor or none: the algebra map that copies the factor `j` into all factors `a` with
`f a = j`, by the iterated coproduct.  For `x` in `g` it sends `x` in the factor `j` to the sum of
the copies of `x` in these factors.  A factor without copies is deleted by the counit, and `1` is
put in a factor `a` without an old one.

See more: standard notion (cosimplicial notation for tensor powers of an enveloping algebra, such as `Φ^{12,3,4}`)
-/
def cabling (f : J' → Option J) : (⨂[k] _ : J, UniversalEnvelopingAlgebra k g) →ₐ[k]
    ⨂[k] _ : J', UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (fun j => lift k (copies k g {a | f a = some j}))
    fun _ _ h => lift_commute _ _ (copies_commute k g (Finset.disjoint_filter.2
      fun _ _ hi hj => h (Option.some.inj (hi.symm.trans hj))))

end Published2.EnvelopingCabling

end
