/-
Linearity of the operations on vectors of germs and of the values of vertices.
-/
import Canon.Lemmas.TensorCat.Shadow.Perfect
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Legs

/-!
# Vectors of germs

Relisting a vector of a germ is linear, a vector moved to equal legs is the vector, and the
6j-symbol is linear in each of its four vectors.  The vector chosen as dual to a member of a
basis is the member of the dual family.

## Main results

* `Geometry.SimplicialComplex.recast_eq`, `Geometry.SimplicialComplex.recast_self`.
* `Geometry.SimplicialComplex.relistLinear`: relisting as a linear map.
* `Geometry.SimplicialComplex.dualGermVector_eq`.
* `Geometry.SimplicialComplex.isLinearMap_normalisedSixJ_first` and its companions.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork

noncomputable section

namespace Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} (V : ι → C) [Preadditive C]

omit [BraidedCategory C] in
/-- A vector moved to equal legs. -/
theorem recast_eq {x y z x' y' z' : ι × Bool} (f : multiplicitySpace V x y z) (hx : x = x')
    (hy : y = y') (hz : z = z') :
    (recast V f : multiplicitySpace V x' y' z') = f ≫ eqToHom (by rw [hx, hy, hz]) := by
  simp [recast, hx, hy, hz]

omit [BraidedCategory C] in
/-- A vector moved to its own legs. -/
theorem recast_self {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    (recast V f : multiplicitySpace V x y z) = f := by
  simp [recast]

variable {k : Type w} [Field k] [Linear k C]

omit [BraidedCategory C] in
/-- Moving to equal legs is linear. -/
theorem isLinearMap_recast {x y z x' y' z' : ι × Bool} :
    IsLinearMap k (recast V : multiplicitySpace V x y z → multiplicitySpace V x' y' z') := by
  constructor <;> intros <;> by_cases h : x = x' ∧ y = y' ∧ z = z' <;>
    simp [recast, h, Preadditive.add_comp, Linear.smul_comp]

variable (k) (r : ι → k) [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The transposition of the first two legs is linear. -/
theorem isLinearMap_swapFirst {x y z : ι × Bool} :
    IsLinearMap k (swapFirst k V r (x := x) (y := y) (z := z)) := by
  constructor <;> intros <;> simp [swapFirst, smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The transposition of the last two legs is linear. -/
theorem isLinearMap_swapLast {x y z : ι × Bool} :
    IsLinearMap k (swapLast k V r (x := x) (y := y) (z := z)) := by
  constructor <;> intros <;> simp [swapLast, smul_smul, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Relisting is linear. -/
theorem isLinearMap_relist {E : Type*} [DecidableEq E] (leg : E → ι × Bool) (p q : Fin 3 → E) :
    IsLinearMap k (relist k V r leg p q) := by
  have hf : ∀ {x y z}, IsLinearMap k (swapFirst k V r (x := x) (y := y) (z := z)) :=
    fun {x y z} => isLinearMap_swapFirst V k r
  have hl : ∀ {x y z}, IsLinearMap k (swapLast k V r (x := x) (y := y) (z := z)) :=
    fun {x y z} => isLinearMap_swapLast V k r
  have hc : ∀ {x y z x' y' z'},
      IsLinearMap k (recast V : multiplicitySpace V x y z → multiplicitySpace V x' y' z') :=
    fun {x y z x' y' z'} => isLinearMap_recast V
  constructor <;> intros <;> unfold relist <;> split_ifs <;>
    simp only [hc.map_add, hc.map_smul, hf.map_add,
      hf.map_smul, hl.map_add, hl.map_smul]

/-- A vector at the first end of an edge as one at the second: moved and relisted. -/
def relistLinear {E : Type*} [DecidableEq E] (leg : E → ι × Bool) (p q : Fin 3 → E) {x y z : ι × Bool} :
    multiplicitySpace V x y z →ₗ[k] multiplicitySpace V (leg (q 0)) (leg (q 1)) (leg (q 2)) :=
  (isLinearMap_relist V k r leg p q).mk'.comp (isLinearMap_recast V).mk'

variable [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The chosen dual vector is the member of the dual family. -/
theorem dualGermVector_eq {x y z : ι × Bool} {κ : Type*}
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) [DecidableEq κ]
    {g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)}
    (h : ∀ g', (∀ j, multiplicityPairing k θ V (b j) g' = if j = i then 1 else 0) ↔ g' = g) :
    dualGermVector k θ V b i = g := by
  have e : ∃! g', ∀ j, multiplicityPairing k θ V (b j) g' =
      @ite k (j = i) (Classical.propDecidable _) 1 0 := by
    refine ⟨g, fun j => ?_, fun g' hg => (h g').1 fun j => ?_⟩
    · convert (h g).2 rfl j
    · convert hg j
  rw [dualGermVector, dif_pos e]
  exact (h _).1 fun j => by convert e.choose_spec.1 j

section SixJ

variable {a b c d e f : ι × Bool} {k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The 6j-symbol is linear in its first vector. -/
theorem isLinearMap_normalisedSixJ_first (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    IsLinearMap k fun f₀ : multiplicitySpace V a b c => normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  have h := IsTensor.unit_end (k := k) (C := C)
  constructor <;> intros <;> simp [normalisedSixJ, endScalar_add h, endScalar_smul h]

/-- The 6j-symbol is linear in its second vector. -/
theorem isLinearMap_normalisedSixJ_second (f₀ : multiplicitySpace V a b c)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    IsLinearMap k fun f₁ : multiplicitySpace V (negLeg c) d e =>
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  have h := IsTensor.unit_end (k := k) (C := C)
  constructor <;> intros <;> simp [normalisedSixJ, bendLeg, endScalar_add h, endScalar_smul h]

/-- The 6j-symbol is linear in its third vector. -/
theorem isLinearMap_normalisedSixJ_third (f₀ : multiplicitySpace V a b c)
    (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    IsLinearMap k fun f₂ : multiplicitySpace V (negLeg e) f (negLeg a) =>
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  have h := IsTensor.unit_end (k := k) (C := C)
  constructor <;> intros <;> simp [normalisedSixJ, bendLeg, endScalar_add h, endScalar_smul h]

/-- The 6j-symbol is linear in its fourth vector. -/
theorem isLinearMap_normalisedSixJ_fourth (f₀ : multiplicitySpace V a b c)
    (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a)) :
    IsLinearMap k fun f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b) =>
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  have h := IsTensor.unit_end (k := k) (C := C)
  constructor <;> intros <;> simp [normalisedSixJ, bendLeg, endScalar_add h, endScalar_smul h]

end SixJ

end Geometry.SimplicialComplex

end
