/-
Tests of the monoidal structure of the restriction of topologically free modules.
-/
import Canon.Published5.ModuleRestriction
import Canon.Published5.ModuleRestriction.Functor.Sanity
import Canon.Lemmas.Hadic.BialgebraLink
import Canon.Lemmas.Hadic.ModuleCategory
import Canon.Lemmas.QuantumGroup.UhHopf
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `Canon.Published5.ModuleRestriction`

The tensor isomorphism and the unit isomorphism are the identity maps, and for a map of bialgebras
they satisfy the axioms of a monoidal functor.  Every map of bialgebras in Mathlib's sense respects
the coproducts and the counits, so does the map of monoid algebras of a homomorphism `f : G → G'`,
for which `g` acts on the restricted module as `f g`.  The map `k⟦X⟧[T] → U_h(𝔤)` that sends `T` to
a Cartan generator `H_i` respects the coproducts.

The two hypotheses are needed.  On the polynomial algebra `ℚ⟦X⟧[T]` with `T` primitive, the map
`T ↦ T²` does not respect the coproduct, and for the module `M` on which `T` acts by `1` the element
`T` acts on `φ*M ⊗ φ*M` by `2` and on `φ*(M ⊗ M)` by `4`, so that these modules are not isomorphic.
The map `T ↦ T + 1` does not respect the counit, and the restriction of the unit module is not
isomorphic to the unit module.
-/

namespace Published5.ModuleRestrictionSanity

open CategoryTheory PowerSeries Hadic
open scoped TensorProduct

universe u v w

/-! ### The monoidal structure -/

section Monoidal

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
  {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B} {ε' : B →ₐ[k⟦X⟧] k⟦X⟧} {φ : A →ₐ[k⟦X⟧] B}

/-- The tensor isomorphism keeps the tensor product of two vectors. -/
theorem restrictionTensorIso_hom_apply (hΔ : ∀ a, Δ' (φ a) = completedTensorMap k φ φ (Δ a))
    (M N : TopologicallyFreeModule k B) (v : M.V) (w : N.V) :
    (restrictionTensorIso hΔ M N).hom.1 0 (v ⊗ₜ[k] w) = v ⊗ₜ[k] w :=
  rfl

/-- The tensor isomorphism has no terms of positive degree. -/
theorem restrictionTensorIso_hom_succ (hΔ : ∀ a, Δ' (φ a) = completedTensorMap k φ φ (Δ a))
    (M N : TopologicallyFreeModule k B) (n : ℕ) :
    (restrictionTensorIso hΔ M N).hom.1 (n + 1) = 0 :=
  rfl

/-- The unit isomorphism is the identity of `k[[h]]`. -/
theorem restrictionUnitIso_hom_apply (hε : ∀ a, ε' (φ a) = ε a) (n : ℕ) (c : k) :
    (restrictionUnitIso hε).hom.1 n c = if n = 0 then c else 0 := by
  cases n <;> rfl

/-- For a map of bialgebras the restriction functor is monoidal, with the tensor isomorphism and
the unit isomorphism for structure. -/
noncomputable def restrictionCoreMonoidal (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (hΔ : ∀ a, Δ' (φ a) = completedTensorMap k φ φ (Δ a)) (hε : ∀ a, ε' (φ a) = ε a) :
    letI := TopologicallyFreeModule.monoidalCategory hA
    letI := TopologicallyFreeModule.monoidalCategory hB
    (restriction φ).CoreMonoidal :=
  letI := TopologicallyFreeModule.monoidalCategory hA
  letI := TopologicallyFreeModule.monoidalCategory hB
  { εIso := restrictionUnitIso hε
    μIso := restrictionTensorIso hΔ
    μIso_hom_natural_left := fun {M M'} f N => Subtype.ext (by
      change FormalHom.comp (FormalHom.const LinearMap.id) (FormalHom.rTensor N.V f.1) =
        FormalHom.comp (FormalHom.rTensor N.V f.1) (FormalHom.const LinearMap.id)
      rw [FormalHom.const_id_comp, FormalHom.comp_const_id])
    μIso_hom_natural_right := fun {M M'} N f => Subtype.ext (by
      change FormalHom.comp (FormalHom.const LinearMap.id) (FormalHom.lTensor N.V f.1) =
        FormalHom.comp (FormalHom.lTensor N.V f.1) (FormalHom.const LinearMap.id)
      rw [FormalHom.const_id_comp, FormalHom.comp_const_id])
    associativity := fun M N P => Subtype.ext (by
      change FormalHom.comp (FormalHom.comp
          (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
          (FormalHom.const LinearMap.id)) (FormalHom.rTensor P.V
            (FormalHom.const (LinearMap.id : M.V ⊗[k] N.V →ₗ[k] M.V ⊗[k] N.V))) =
        FormalHom.comp (FormalHom.comp (FormalHom.const LinearMap.id) (FormalHom.lTensor M.V
            (FormalHom.const (LinearMap.id : N.V ⊗[k] P.V →ₗ[k] N.V ⊗[k] P.V))))
          (FormalHom.const (TensorProduct.assoc k M.V N.V P.V).toLinearMap)
      rw [FormalHom.comp_const_id, FormalHom.const_id_comp, FormalHom.rTensor_const_id,
        FormalHom.lTensor_const_id, FormalHom.comp_const_id, FormalHom.const_id_comp])
    left_unitality := fun M => Subtype.ext (by
      change FormalHom.const (TensorProduct.lid k M.V).toLinearMap =
        FormalHom.comp (FormalHom.comp (FormalHom.const (TensorProduct.lid k M.V).toLinearMap)
          (FormalHom.const LinearMap.id))
            (FormalHom.rTensor M.V (FormalHom.const (LinearMap.id : k →ₗ[k] k)))
      rw [FormalHom.comp_const_id, FormalHom.rTensor_const_id, FormalHom.comp_const_id])
    right_unitality := fun M => Subtype.ext (by
      change FormalHom.const (TensorProduct.rid k M.V).toLinearMap =
        FormalHom.comp (FormalHom.comp (FormalHom.const (TensorProduct.rid k M.V).toLinearMap)
          (FormalHom.const LinearMap.id))
            (FormalHom.lTensor M.V (FormalHom.const (LinearMap.id : k →ₗ[k] k)))
      rw [FormalHom.comp_const_id, FormalHom.lTensor_const_id, FormalHom.comp_const_id]) }

end Monoidal

/-! ### Maps of bialgebras -/

section Bialgebra

variable {k : Type u} [CommRing k] {H : Type*} [Ring H] [Bialgebra k⟦X⟧ H] {H' : Type*} [Ring H']
  [Bialgebra k⟦X⟧ H']

/-- A map of bialgebras over `k⟦X⟧` in Mathlib's sense respects the coproducts, read in the
completed tensor squares. -/
theorem comul_bialgHom (φ : H →ₐc[k⟦X⟧] H') (a : H) :
    ((toCompletion k (H' ⊗[k⟦X⟧] H')).comp (Bialgebra.comulAlgHom k⟦X⟧ H'))
        ((φ : H →ₐ[k⟦X⟧] H') a) =
      completedTensorMap k (φ : H →ₐ[k⟦X⟧] H') (φ : H →ₐ[k⟦X⟧] H')
        (((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H)) a) := by
  refine Eq.trans ?_ (completedTensorMap_toCompletion k (φ : H →ₐ[k⟦X⟧] H') (φ : H →ₐ[k⟦X⟧] H')
    (Coalgebra.comul a)).symm
  exact congrArg (toCompletion k (H' ⊗[k⟦X⟧] H')) (CoalgHomClass.map_comp_comul_apply φ a).symm

/-- A map of bialgebras over `k⟦X⟧` in Mathlib's sense respects the counits. -/
theorem counit_bialgHom (φ : H →ₐc[k⟦X⟧] H') (a : H) :
    Bialgebra.counitAlgHom k⟦X⟧ H' ((φ : H →ₐ[k⟦X⟧] H') a) = Bialgebra.counitAlgHom k⟦X⟧ H a :=
  CoalgHomClass.counit_comp_apply φ a

end Bialgebra

/-! ### Examples: homomorphisms of groups and the quantum group -/

section Group

variable {k : Type u} [CommRing k] {G G' : Type*} [Monoid G] [Monoid G']

/-- The pullback functor of a homomorphism `f : G → G'` is monoidal. -/
noncomputable def groupMapCoreMonoidal (f : G →* G') :
    letI := TopologicallyFreeModule.monoidalCategory
      (isBialgebra_of_bialgebra k (MonoidAlgebra k⟦X⟧ G))
    letI := TopologicallyFreeModule.monoidalCategory
      (isBialgebra_of_bialgebra k (MonoidAlgebra k⟦X⟧ G'))
    (restriction (groupMap k f)).CoreMonoidal :=
  restrictionCoreMonoidal _ _ (comul_bialgHom (MonoidAlgebra.mapDomainBialgHom k⟦X⟧ f))
    (counit_bialgHom (MonoidAlgebra.mapDomainBialgHom k⟦X⟧ f))

end Group

section QuantumGroup

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type*} (C : QuantumGroup.CartanDatum I)
  (t : k⟦X⟧)

/-- The coproduct of the polynomial algebra `k⟦X⟧[T]` for which `T` is primitive. -/
noncomputable def polynomialComul (k : Type u) [CommRing k] :
    Polynomial k⟦X⟧ →ₐ[k⟦X⟧] completedTensor k (Polynomial k⟦X⟧) (Polynomial k⟦X⟧) :=
  Polynomial.aeval (tmul k (Polynomial.X : Polynomial k⟦X⟧) 1 + tmul k 1 Polynomial.X)

/-- The map `k⟦X⟧[T] → U_h(𝔤)` that sends `T` to the Cartan generator `H_i`. -/
noncomputable def cartanMap (i : I) : Polynomial k⟦X⟧ →ₐ[k⟦X⟧] QuantumGroup.UhB k C t :=
  Polynomial.aeval (QuantumGroup.UhB.H k C t i)

/-- The map `T ↦ H_i` respects the coproducts. -/
theorem comul_cartanMap (i : I) (p : Polynomial k⟦X⟧) :
    QuantumGroup.UhB.comul k C t (cartanMap C t i p) =
      completedTensorMap k (cartanMap C t i) (cartanMap C t i) (polynomialComul k p) := by
  refine AlgHom.congr_fun (φ₁ := (QuantumGroup.UhB.comul k C t).comp (cartanMap C t i))
    (φ₂ := (completedTensorMap k (cartanMap C t i) (cartanMap C t i)).comp (polynomialComul k))
    (Polynomial.algHom_ext ?_) p
  have h : cartanMap C t i Polynomial.X = QuantumGroup.UhB.H k C t i := Polynomial.aeval_X _
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h, polynomialComul, Polynomial.aeval_X, map_add,
    completedTensorMap_tmul, completedTensorMap_tmul, h, map_one]
  exact QuantumGroup.UhB.lift_H _ _ _ _ i

/-- For modules of `U_h(𝔤)` the element `T` acts on the tensor product of two modules restricted
along `T ↦ H_i` as `H_i` does on their tensor product, by the Leibniz rule. -/
noncomputable def cartanTensorIso (i : I)
    (M N : TopologicallyFreeModule k (QuantumGroup.UhB k C t)) :
    TopologicallyFreeModule.tensorObj (polynomialComul k) ((restriction (cartanMap C t i)).obj M)
        ((restriction (cartanMap C t i)).obj N) ≅
      (restriction (cartanMap C t i)).obj
        (TopologicallyFreeModule.tensorObj (QuantumGroup.UhB.comul k C t) M N) :=
  restrictionTensorIso (comul_cartanMap C t i) M N

end QuantumGroup

/-! ### The hypotheses are needed -/

section Polynomial

/-- The counit of the polynomial algebra `ℚ⟦X⟧[T]`, which sends `T` to `0`. -/
noncomputable def polynomialCounit : Polynomial ℚ⟦X⟧ →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  Polynomial.aeval 0

/-- The map `T ↦ T²` of `ℚ⟦X⟧[T]`. -/
noncomputable def square : Polynomial ℚ⟦X⟧ →ₐ[ℚ⟦X⟧] Polynomial ℚ⟦X⟧ :=
  Polynomial.aeval (Polynomial.X ^ 2)

/-- The map `T ↦ T + 1` of `ℚ⟦X⟧[T]`. -/
noncomputable def shift : Polynomial ℚ⟦X⟧ →ₐ[ℚ⟦X⟧] Polynomial ℚ⟦X⟧ :=
  Polynomial.aeval (Polynomial.X + 1)

/-- When a primitive element acts on two modules by numbers, it acts on their tensor product by the
sum of these numbers. -/
theorem tensorObj_ρ_of_algebraMap {A : Type v} [Ring A] [Algebra ℚ⟦X⟧ A]
    {Δ : A →ₐ[ℚ⟦X⟧] completedTensor ℚ A A} {M N : TopologicallyFreeModule ℚ A} {a : A} {c d : ℚ}
    (h : Δ a = tmul ℚ a 1 + tmul ℚ 1 a)
    (hM : M.ρ a = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C c))
    (hN : N.ρ a = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ N.V)) (C d)) :
    (TopologicallyFreeModule.tensorObj Δ M N).ρ a =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ (M.V ⊗[ℚ] N.V))) (C (c + d)) := by
  change TopologicallyFreeModule.tensorAction M N (Δ a) = _
  rw [h, map_add, TopologicallyFreeModule.tensorAction_tmul,
    TopologicallyFreeModule.tensorAction_tmul, map_one, map_one, map_one, map_one, mul_one,
    one_mul, hM, hN, AlgHom.commutes, AlgHom.commutes, ← map_add, ← map_add]

/-- When an element acts on a module by a number, its square acts by the square of that number. -/
theorem ρ_sq_of_algebraMap {A : Type v} [Ring A] [Algebra ℚ⟦X⟧ A] {M : TopologicallyFreeModule ℚ A}
    {a : A} {c : ℚ} (hM : M.ρ a = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C c)) :
    M.ρ (a ^ 2) = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C (c ^ 2)) := by
  rw [map_pow, hM, ← map_pow, ← map_pow]

/-- When `φ a` acts on `M` by `c` and on `M ⊗ M` by `d`, a primitive element `a` with `c + c ≠ d`
tells `φ*M ⊗ φ*M` from `φ*(M ⊗ M)`. -/
theorem isEmpty_tensorObj_restriction {A : Type v} [Ring A] [Algebra ℚ⟦X⟧ A] {B : Type w} [Ring B]
    [Algebra ℚ⟦X⟧ B] {Δ : A →ₐ[ℚ⟦X⟧] completedTensor ℚ A A}
    {Δ' : B →ₐ[ℚ⟦X⟧] completedTensor ℚ B B} {φ : A →ₐ[ℚ⟦X⟧] B} {M : TopologicallyFreeModule ℚ B}
    (h0 : Nontrivial (M.V ⊗[ℚ] M.V)) {a : A} {c d : ℚ} (h : Δ a = tmul ℚ a 1 + tmul ℚ 1 a)
    (h1 : M.ρ (φ a) = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ M.V)) (C c))
    (h2 : (TopologicallyFreeModule.tensorObj Δ' M M).ρ (φ a) =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ (M.V ⊗[ℚ] M.V))) (C d)) (hcd : c + c ≠ d) :
    IsEmpty (TopologicallyFreeModule.tensorObj Δ ((restriction φ).obj M) ((restriction φ).obj M) ≅
      (restriction φ).obj (TopologicallyFreeModule.tensorObj Δ' M M)) :=
  isEmpty_iso_of_ne
    (M := TopologicallyFreeModule.tensorObj Δ ((restriction φ).obj M) ((restriction φ).obj M))
    (N := (restriction φ).obj (TopologicallyFreeModule.tensorObj Δ' M M)) h0
    (tensorObj_ρ_of_algebraMap (M := (restriction φ).obj M) (N := (restriction φ).obj M) h h1 h1)
    h2 hcd

/-- Without the condition on the coproducts the two tensor products can differ: for the map
`φ : T ↦ T²` and the module `M` on which `T` acts by `1`, the element `T` acts on `φ*M ⊗ φ*M` by `2`
and on `φ*(M ⊗ M)` by `4`. -/
theorem isEmpty_tensorObj_restriction_square :
    IsEmpty (TopologicallyFreeModule.tensorObj (polynomialComul ℚ)
        ((restriction square).obj (weightModule 1)) ((restriction square).obj (weightModule 1)) ≅
      (restriction square).obj (TopologicallyFreeModule.tensorObj (polynomialComul ℚ)
        (weightModule 1) (weightModule 1))) := by
  have h : polynomialComul ℚ Polynomial.X =
      tmul ℚ (Polynomial.X : Polynomial ℚ⟦X⟧) 1 + tmul ℚ 1 Polynomial.X := Polynomial.aeval_X _
  have hs : square Polynomial.X = Polynomial.X ^ 2 := by rw [square, Polynomial.aeval_X]
  refine isEmpty_tensorObj_restriction (c := 1 ^ 2) (d := (1 + 1) ^ 2)
    (TensorProduct.lid ℚ ℚ).toEquiv.nontrivial h ?_ ?_ (by norm_num)
  · rw [hs]
    exact ρ_sq_of_algebraMap (weightModule_ρ_X 1)
  · rw [hs]
    exact ρ_sq_of_algebraMap
      (tensorObj_ρ_of_algebraMap h (weightModule_ρ_X 1) (weightModule_ρ_X 1))

/-- Without the condition on the counits the two unit modules can differ: for the map
`φ : T ↦ T + 1` the element `T` acts on the unit module by `0` and on its restriction by `1`. -/
theorem isEmpty_unit_restriction_shift :
    IsEmpty (TopologicallyFreeModule.unit polynomialCounit ≅
      (restriction shift).obj (TopologicallyFreeModule.unit polynomialCounit)) := by
  have h1 : (TopologicallyFreeModule.unit polynomialCounit).ρ Polynomial.X =
      algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ
        (TopologicallyFreeModule.unit polynomialCounit).V)) (C 0) :=
    congrArg (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ ℚ)))
      ((Polynomial.aeval_X _).trans (map_zero C).symm)
  have e : polynomialCounit (shift Polynomial.X) = C 1 := by
    rw [shift, Polynomial.aeval_X, polynomialCounit, map_add, Polynomial.aeval_X, map_one, map_one,
      zero_add]
  have h2 : ((restriction shift).obj (TopologicallyFreeModule.unit polynomialCounit)).ρ
      Polynomial.X = algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ
        (TopologicallyFreeModule.unit polynomialCounit).V)) (C 1) :=
    congrArg (algebraMap ℚ⟦X⟧ (FormalSeries (Module.End ℚ ℚ))) e
  exact isEmpty_iso_of_ne (inferInstanceAs (Nontrivial ℚ)) h1 h2 zero_ne_one

end Polynomial

end Published5.ModuleRestrictionSanity
