import Canon.Published2.EnvelopingCabling

/-!
# Tests for the cabling of tensor powers of an enveloping algebra
-/

namespace Published2.EnvelopingCablingSanity

open EnvelopingCabling PiTensorProduct UniversalEnvelopingAlgebra

open scoped TensorProduct

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]
  {J J' J'' : Type*} [Fintype J] [Fintype J'] [Fintype J''] [DecidableEq J] [DecidableEq J']
  [DecidableEq J'']

/-- Value: an element of `g` in the factor `j` goes to the sum of its copies. -/
theorem cabling_single (f : J' → Option J) (j : J) (x : g) :
    cabling k g f (singleAlgHom (A := fun _ => UniversalEnvelopingAlgebra k g) j (ι k x)) =
      ∑ a with f a = some j, singleAlgHom (R := k)
        (A := fun _ => UniversalEnvelopingAlgebra k g) a (ι k x) :=
  (liftCommute_single _ _ j _).trans ((lift_ι_apply k _ x).trans (LinearMap.sum_apply _ _ _))

/-- Algebra maps out of a tensor power agree when they agree on the elements of `g` in each
factor. -/
private theorem hom_ext' {S : Type*} [Ring S] [Algebra k S]
    {φ ψ : (⨂[k] _ : J, UniversalEnvelopingAlgebra k g) →ₐ[k] S}
    (h : ∀ j x, φ (singleAlgHom (A := fun _ => UniversalEnvelopingAlgebra k g) j (ι k x)) =
      ψ (singleAlgHom (A := fun _ => UniversalEnvelopingAlgebra k g) j (ι k x))) : φ = ψ := by
  refine PiTensorProduct.algHom_ext fun j => ?_
  let := LieRing.ofAssociativeRing (A := S)
  apply UniversalEnvelopingAlgebra.hom_ext
  ext x
  exact h j x

/-- Comparison: between tensor powers indexed by numbers it is the map of the library. -/
theorem cabling_eq_tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m)) :
    cabling k g f = tensorPowerMap k g f := by
  refine hom_ext' k g fun j x => (cabling_single k g f j x).trans (Eq.symm ?_)
  exact (liftCommute_single _ _ j _).trans ((lift_ι_apply k _ x).trans (legSum_apply k g n _ x))

/-- Comparison: the coproduct in the factor `i`. -/
theorem cabling_predAbove {n : ℕ} (i : Fin n) :
    cabling k g (fun a => some (i.predAbove a)) = comulAt k g i :=
  cabling_eq_tensorPowerMap k g _

/-- Comparison: the counit in the factor `i`. -/
theorem cabling_succAbove {n : ℕ} (i : Fin (n + 1)) :
    cabling k g (fun a => some (i.succAbove a)) = counitAt k g i :=
  cabling_eq_tensorPowerMap k g _

/-- Comparison: the factors moved along an injection, with `1` in the other factors. -/
theorem cabling_partialInv {m n : ℕ} (e : Fin m ↪ Fin n) :
    cabling k g (Function.partialInv e) = legs k g e := by
  refine hom_ext' k g fun j x => (cabling_single k g _ j x).trans ?_
  have h : ∀ a, Function.partialInv e a = some j ↔ e j = a :=
    e.injective.isPartialInv j
  simp only [h]
  rw [Finset.sum_filter, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  refine Eq.symm ?_
  exact liftCommute_single _ _ j _

/-- Property: when every factor is kept, nothing happens. -/
theorem cabling_some : cabling k g (some : J → Option J) = AlgHom.id k _ := by
  refine hom_ext' k g fun j x => (cabling_single k g _ j x).trans ?_
  simp only [Option.some_inj]
  rw [Finset.sum_filter, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rfl

/-- Property: two cablings in succession are one cabling. -/
theorem cabling_comp (f : J' → Option J) (f' : J'' → Option J') :
    (cabling k g f').comp (cabling k g f) = cabling k g fun a => (f' a).bind f := by
  refine hom_ext' k g fun j x => ?_
  rw [AlgHom.comp_apply, cabling_single, cabling_single, map_sum]
  simp only [cabling_single]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
    simp [Option.bind_eq_some_iff, and_comm]
  · intro a _ b _ h
    exact Finset.disjoint_filter.2 fun c _ ha hb => h (Option.some.inj (ha.symm.trans hb))

end Published2.EnvelopingCablingSanity
