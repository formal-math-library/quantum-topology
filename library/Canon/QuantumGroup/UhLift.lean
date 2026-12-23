/-
The universal property of the h-adic quantum group and its defining relations.
-/
import Canon.QuantumGroup.Uh
import Canon.QuantumGroup.Basic
import Canon.Lemmas.Hadic.PowerSeries

/-!
# The universal property of `U_h(𝔤)`

The algebra `QuantumGroup.UhB k C t` is separated and complete for the `h`-adic topology, and
it is universal among the separated and complete `k⟦X⟧`-algebras that contain elements
`e i`, `f i`, `h i` subject to the Drinfeld–Jimbo relations.

## Main definitions

* `QuantumGroup.UhB.preEval`: evaluation of the ambient power series ring at elements of a
  complete algebra.
* `QuantumGroup.UhB.cartanEval`: the value `P(b)` at an element `b` of a complete algebra of a
  power series `P` in `h` with coefficients polynomials in one variable.
* `QuantumGroup.UhB.liftEquiv`: the universal property as a bijection between the families of
  elements on which the relators vanish and the algebra homomorphisms out of `U_h(𝔤)`.
* `QuantumGroup.UhB.lift`: the algebra homomorphism out of `U_h(𝔤)` given by elements on
  which the relators vanish; `QuantumGroup.UhB.preEval_eq_zero_of_relations` derives this
  hypothesis from the relations in their usual form.
* `QuantumGroup.UhB.cartan`: the elements `P(H_i)` of `U_h(𝔤)`.

## Main statements

* `QuantumGroup.UhB.instIsAdicComplete`: `U_h(𝔤)` is separated and complete.
* `QuantumGroup.UhB.hom_ext`: homomorphisms to separated algebras are determined by the
  generators.
* `QuantumGroup.UhB.H_mul_E_sub`, `QuantumGroup.UhB.E_mul_F_sub`, `QuantumGroup.UhB.qSerre_E`, …:
  the defining relations hold in `U_h(𝔤)`.
-/

namespace QuantumGroup

open PowerSeries

variable {I : Type*}

namespace UhB

section Eval

variable (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- The ring homomorphism from the free `k`-algebra on the generators to a `k⟦X⟧`-algebra `B`
that sends `E_i`, `F_i`, `H_i` to `e i`, `f i`, `h i`, and a scalar `c` to the constant power
series `c`. -/
noncomputable def genHom (e f h : I → B) : FreeAlgebra k (I ⊕ I ⊕ I) →+* B :=
  (FreeAlgebra.lift k⟦X⟧ (Sum.elim e (Sum.elim f h))).toRingHom.comp
    (FreeAlgebra.lift k
      (FreeAlgebra.ι k⟦X⟧ : I ⊕ I ⊕ I → FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I))).toRingHom

variable {k}

@[simp]
theorem genHom_ι (e f h : I → B) (x : I ⊕ I ⊕ I) :
    genHom k e f h (FreeAlgebra.ι k x) = Sum.elim e (Sum.elim f h) x := by
  simp [genHom]

theorem genHom_algebraMap (e f h : I → B) (c : k) :
    genHom k e f h (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c) = algebraMap k⟦X⟧ B (C c) := by
  simp only [genHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply k k⟦X⟧ (FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I)), AlgHom.commutes]
  rfl

variable (k)

/-- Evaluation of polynomials with coefficients in `k` at an element `b` of a `k⟦X⟧`-algebra,
as a ring homomorphism. -/
noncomputable def polyHom (b : B) : Polynomial k →+* B :=
  (Polynomial.aeval b).toRingHom.comp (Polynomial.mapRingHom (C : k →+* k⟦X⟧))

variable {k}

@[simp]
theorem polyHom_X (b : B) : polyHom k b Polynomial.X = b := by
  simp [polyHom]

@[simp]
theorem polyHom_C (b : B) (c : k) : polyHom k b (Polynomial.C c) = algebraMap k⟦X⟧ B (C c) := by
  simp [polyHom]

theorem genHom_comp_aeval (e f h : I → B) (i : I) :
    (genHom k e f h).comp
      (Polynomial.aeval (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))).toRingHom =
      polyHom k (h i) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp [genHom_algebraMap]
  · simp

variable (k) [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Evaluation of the ambient ring `k⟨E_i, F_i, H_i⟩⟦X⟧` in a complete `k⟦X⟧`-algebra `B`:
the ring homomorphism that sends the constant series `E_i`, `F_i`, `H_i` to `e i`, `f i`, `h i`
and a power series `∑ aₙ Xⁿ` to the sum of the series `∑ Xⁿ • aₙ(e, f, h)`. -/
noncomputable def preEval (e f h : I → B) : Pre k I →+* B :=
  Hadic.seriesEval (X : k⟦X⟧) (genHom k e f h)

/-- Evaluation at an element `b` of a complete `k⟦X⟧`-algebra of a power series in `X` whose
coefficients are polynomials in one variable `T` over `k`: the sum of the series
`∑ Xⁿ • pₙ(b)`. -/
noncomputable def cartanEval (b : B) : (Polynomial k)⟦X⟧ →+* B :=
  Hadic.seriesEval (X : k⟦X⟧) (polyHom k b)

variable {k}

@[simp]
theorem preEval_preE (e f h : I → B) (i : I) : preEval k e f h (preE k i) = e i := by
  simp [preEval, preE]

@[simp]
theorem preEval_preF (e f h : I → B) (i : I) : preEval k e f h (preF k i) = f i := by
  simp [preEval, preF]

@[simp]
theorem preEval_preH (e f h : I → B) (i : I) : preEval k e f h (preH k i) = h i := by
  simp [preEval, preH]

@[simp]
theorem preEval_X (e f h : I → B) : preEval k e f h (X : Pre k I) = (X : k⟦X⟧) • (1 : B) :=
  Hadic.seriesEval_X _ _

@[simp]
theorem preEval_preScalar (e f h : I → B) (r : k⟦X⟧) :
    preEval k e f h (preScalar k r) = algebraMap k⟦X⟧ B r :=
  Hadic.seriesEval_map_algebraMap _ (genHom_algebraMap e f h) r

@[simp]
theorem preEval_preCartan (e f h : I → B) (i : I) (P : (Polynomial k)⟦X⟧) :
    preEval k e f h (preCartan k i P) = cartanEval k (h i) P := by
  rw [preEval, preCartan, Hadic.seriesEval_map, genHom_comp_aeval, cartanEval]

theorem preEval_preSerre [Algebra ℚ k] (t : k⟦X⟧) (C : CartanDatum I) (e f h : I → B)
    (i j : I) (x y : Pre k I) :
    preEval k e f h (preSerre k t C i j x y) =
      qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (preEval k e f h x) (preEval k e f h y) := by
  rw [preSerre, qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_mul, preEval_preScalar, Algebra.smul_def, map_pow]

end Eval

section Lift

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

theorem mk_X : mk k C t (X : Pre k I) = (X : k⟦X⟧) • (1 : UhB k C t) := by
  rw [Algebra.smul_def, mul_one]
  change _ = mk k C t (preScalar k X)
  rw [preScalar, map_X]

theorem mk_eq_zero_iff {p : Pre k I} : mk k C t p = 0 ↔ p ∈ ideal k t C :=
  Hadic.mk'_eq_zero_iff (ideal k t C)

theorem mk_preScalar_mul (r : k⟦X⟧) (p : Pre k I) :
    mk k C t (preScalar k r * p) = r • mk k C t p := by
  rw [Algebra.smul_def, map_mul]
  rfl

/-- The algebra `U_h(𝔤)` is separated and complete for the `h`-adic topology. -/
instance instIsAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (UhB k C t) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧) (relators k t C) (mk k C t)
    (mk_surjective k C t) (mk_X k C t) fun _ => mk_eq_zero_iff k C t

/-- The defining relators vanish in `U_h(𝔤)`. -/
theorem mk_eq_zero_of_mem_relators {r : Pre k I} (hr : r ∈ relators k t C) :
    mk k C t r = 0 :=
  (mk_eq_zero_iff k C t).2 ((TwoSidedIdeal.mem_iInf _).2 fun _ =>
    TwoSidedIdeal.mem_sup_left (TwoSidedIdeal.subset_span hr))

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

variable {k C t}

/-- Two algebra homomorphisms from `U_h(𝔤)` to a separated `k⟦X⟧`-algebra that agree on the
generators `E i`, `F i`, `H i` are equal. -/
theorem hom_ext {B' : Type*} [Ring B'] [Algebra k⟦X⟧ B'] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B']
    {φ ψ : UhB k C t →ₐ[k⟦X⟧] B'} (hE : ∀ i, φ (E k C t i) = ψ (E k C t i))
    (hF : ∀ i, φ (F k C t i) = ψ (F k C t i)) (hH : ∀ i, φ (H k C t i) = ψ (H k C t i)) :
    φ = ψ := by
  have hX : ∀ χ : UhB k C t →ₐ[k⟦X⟧] B',
      ((χ : UhB k C t →+* B').comp (mk k C t)) (X : Pre k I) = (X : k⟦X⟧) • (1 : B') := fun χ => by
    rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
  have hS : ∀ (χ : UhB k C t →ₐ[k⟦X⟧] B') (c : k),
      χ (mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c))) =
        algebraMap k⟦X⟧ B' (PowerSeries.C c) :=
    fun χ c => by
      have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
          algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
        change _ = mk k C t (preScalar k (PowerSeries.C c))
        rw [preScalar, PowerSeries.map_C]
      rw [h1, AlgHom.commutes]
  have key : (φ : UhB k C t →+* B').comp (mk k C t) = (ψ : UhB k C t →+* B').comp (mk k C t) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ (hX φ) (hX ψ) fun a => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [hS, hS]
    | grade1 x =>
      rcases x with i | i | i
      · exact hE i
      · exact hF i
      · exact hH i
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  exact congrArg (fun g : Pre k I →+* B' => g p) key

/-- An algebra homomorphism from `U_h(𝔤)` to a separated and complete algebra is the evaluation
of the ambient ring at the images of the generators. -/
theorem algHom_mk (φ : UhB k C t →ₐ[k⟦X⟧] B) (p : Pre k I) :
    φ (mk k C t p) = preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i))
      (fun i => φ (H k C t i)) p := by
  have key : (φ : UhB k C t →+* B).comp (mk k C t) =
      preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i)) fun i => φ (H k C t i) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (preEval_X _ _ _) fun a => ?_
    · rw [RingHom.comp_apply, mk_X, RingHom.coe_coe, map_smul, map_one]
    · rw [preEval, Hadic.seriesEval_C]
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      induction a using FreeAlgebra.induction with
      | grade0 c =>
        have h1 : mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
            algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
          change _ = mk k C t (preScalar k (PowerSeries.C c))
          rw [preScalar, PowerSeries.map_C]
        rw [h1, AlgHom.commutes, genHom_algebraMap]
      | grade1 x =>
        rw [genHom_ι]
        rcases x with i | i | i <;> rfl
      | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  exact congrArg (fun g : Pre k I →+* B => g p) key

/-- The images of the generators under an algebra homomorphism from `U_h(𝔤)` to a separated and
complete algebra are elements on which the evaluation of every defining relator vanishes. -/
theorem preEval_algHom_eq_zero (φ : UhB k C t →ₐ[k⟦X⟧] B) :
    ∀ r ∈ relators k t C, preEval k (fun i => φ (E k C t i)) (fun i => φ (F k C t i))
      (fun i => φ (H k C t i)) r = 0 := fun r hr => by
  rw [← algHom_mk, mk_eq_zero_of_mem_relators k C t hr, map_zero]

variable (k C t)

/-- The universal property of `U_h(𝔤)` as a bijection: the triples of families `e`, `f`, `h` of
elements of a separated and complete `k⟦X⟧`-algebra `B` on which the evaluation of every
defining relator vanishes correspond to the algebra homomorphisms `φ : U_h(𝔤) → B`.  The triple
`(e, f, h)` goes to the homomorphism induced by the evaluation of the ambient ring at it, and
`φ` comes from the triple of the families `φ (E i)`, `φ (F i)`, `φ (H i)`. -/
noncomputable def liftEquiv :
    {p : (I → B) × (I → B) × (I → B) //
        ∀ r ∈ relators k t C, preEval k p.1 p.2.1 p.2.2 r = 0} ≃ (UhB k C t →ₐ[k⟦X⟧] B) where
  toFun p :=
    { (ideal k t C).ringCon.lift (preEval k p.1.1 p.1.2.1 p.1.2.2) (fun x y hxy => by
        rw [RingCon.ker_apply, ← sub_eq_zero, ← map_sub]
        exact Hadic.eq_zero_of_mem_iInf_span_sup (X : k⟦X⟧) (relators k t C) _
          (preEval_X _ _ _) p.2 _ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)) with
      commutes' := fun r => preEval_preScalar _ _ _ r }
  invFun φ := ⟨(fun i => φ (E k C t i), fun i => φ (F k C t i), fun i => φ (H k C t i)),
    preEval_algHom_eq_zero φ⟩
  left_inv p := Subtype.ext (Prod.ext (funext fun i => preEval_preE _ _ _ i)
    (Prod.ext (funext fun i => preEval_preF _ _ _ i) (funext fun i => preEval_preH _ _ _ i)))
  right_inv φ := hom_ext (fun i => preEval_preE _ _ _ i) (fun i => preEval_preF _ _ _ i)
    fun i => preEval_preH _ _ _ i

/-- The universal property of `U_h(𝔤)`: elements `e i`, `f i`, `h i` of a separated and
complete `k⟦X⟧`-algebra `B` on which the evaluation of every defining relator vanishes
determine an algebra homomorphism `U_h(𝔤) → B` sending `E i`, `F i`, `H i` to them. -/
noncomputable def lift (e f h : I → B)
    (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0) : UhB k C t →ₐ[k⟦X⟧] B :=
  liftEquiv k C t ⟨(e, f, h), hrel⟩

variable {k C t}

@[simp]
theorem lift_mk (e f h : I → B) (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0)
    (p : Pre k I) : lift k C t e f h hrel (mk k C t p) = preEval k e f h p :=
  rfl

@[simp]
theorem lift_E (e f h : I → B) (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (E k C t i) = e i :=
  preEval_preE e f h i

@[simp]
theorem lift_F (e f h : I → B) (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (F k C t i) = f i :=
  preEval_preF e f h i

@[simp]
theorem lift_H (e f h : I → B) (hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0) (i : I) :
    lift k C t e f h hrel (H k C t i) = h i :=
  preEval_preH e f h i

/-- The evaluation of every defining relator vanishes as soon as the elements `e i`, `f i`,
`h i` of `B` satisfy the Drinfeld–Jimbo relations. -/
theorem preEval_eq_zero_of_relations (e f h : I → B)
    (hhh : ∀ i j, h i * h j = h j * h i)
    (hhe : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j)
    (hhf : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j))
    (hef : ∀ i, e i * f i - f i * e i = cartanEval k (h i) (cartanSeries k (C.d i • t)))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j → qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j → qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  rintro r ((((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩) |
    ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩)
  · simp [hhh i j]
  · simp [hhe i j]
  · simp [hhf i j]
  · simp [hef i]
  · simp [hef' i j hij]
  · rw [preEval_preSerre, preEval_preE, preEval_preE, hse i j hij]
  · rw [preEval_preSerre, preEval_preF, preEval_preF, hsf i j hij]

end Lift

section Relations

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The element `P(H_i)` of `U_h(𝔤)`, for a power series `P` in `X` whose coefficients are
polynomials in one variable `T` over `k`: the class of the series obtained by substituting
`H_i` for `T` in every coefficient. -/
noncomputable def cartan (i : I) : (Polynomial k)⟦X⟧ →+* UhB k C t :=
  (mk k C t).comp (preCartan k i)

theorem K_val (i : I) : (K k C t i : UhB k C t) =
    cartan k C t i ((exp (Polynomial k)).subst (cartanArg k (C.d i • t))) :=
  rfl

theorem K_inv_val (i : I) : ((K k C t i)⁻¹ : (UhB k C t)ˣ) =
    cartan k C t i ((exp (Polynomial k)).subst (-cartanArg k (C.d i • t))) :=
  rfl

theorem H_mul_H (i j : I) : H k C t i * H k C t j = H k C t j * H k C t i := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t (r := preH k i * preH k j - preH k j * preH k i)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨i, j, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem H_mul_E_sub (i j : I) :
    H k C t i * E k C t j - E k C t j * H k C t i = C.cartan i j • E k C t j := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := preH k i * preE k j - preE k j * preH k i - C.cartan i j • preE k j)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, j, rfl⟩)
  simp only [map_sub, map_mul, map_zsmul] at h
  exact h

theorem H_mul_F_sub (i j : I) :
    H k C t i * F k C t j - F k C t j * H k C t i = -(C.cartan i j • F k C t j) := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := preH k i * preF k j - preF k j * preH k i + C.cartan i j • preF k j)
    (Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, j, rfl⟩)
  simp only [map_sub, map_add, map_mul, map_zsmul] at h
  exact h

theorem E_mul_F_sub (i : I) :
    E k C t i * F k C t i - F k C t i * E k C t i =
      cartan k C t i (cartanSeries k (C.d i • t)) := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t
    (r := preE k i * preF k i - preF k i * preE k i - preCartan k i (cartanSeries k (C.d i • t)))
    (Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem E_mul_F_of_ne {i j : I} (hij : i ≠ j) :
    E k C t i * F k C t j = F k C t j * E k C t i := by
  rw [← sub_eq_zero]
  have h := mk_eq_zero_of_mem_relators k C t (r := preE k i * preF k j - preF k j * preE k i)
    (Or.inl <| Or.inl <| Or.inr ⟨i, j, hij, rfl⟩)
  simp only [map_sub, map_mul] at h
  exact h

theorem mk_preSerre (i j : I) (x y : Pre k I) :
    mk k C t (preSerre k t C i j x y) =
      qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (mk k C t x) (mk k C t y) := by
  rw [preSerre, qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mk_preScalar_mul, map_mul, map_mul, map_pow, map_pow]

theorem qSerre_E {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (E k C t i) (E k C t j) = 0 := by
  have h := mk_eq_zero_of_mem_relators k C t (r := preSerre k t C i j (preE k i) (preE k j))
    (Or.inl <| Or.inr ⟨i, j, hij, rfl⟩)
  rwa [mk_preSerre] at h

theorem qSerre_F {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (q k t ^ C.d i) (C.serreExp i j) (F k C t i) (F k C t j) = 0 := by
  have h := mk_eq_zero_of_mem_relators k C t (r := preSerre k t C i j (preF k i) (preF k j))
    (Or.inr ⟨i, j, hij, rfl⟩)
  rwa [mk_preSerre] at h

variable {k C t}

/-- An algebra homomorphism from `U_h(𝔤)` to a complete algebra sends `P(H_i)` to the value
of `P` at the image of `H_i`. -/
theorem map_cartan {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ : UhB k C t →ₐ[k⟦X⟧] B) (i : I)
    (P : (Polynomial k)⟦X⟧) : φ (cartan k C t i P) = cartanEval k (φ (H k C t i)) P := by
  have key : (φ : UhB k C t →+* B).comp (cartan k C t i) = cartanEval k (φ (H k C t i)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (Hadic.seriesEval_X _ _)
      fun p => ?_
    · rw [RingHom.comp_apply, cartan, RingHom.comp_apply, preCartan, map_X, mk_X,
        RingHom.coe_coe, map_smul, map_one]
    · rw [cartanEval, Hadic.seriesEval_C]
      have h2 : ((φ : UhB k C t →+* B).comp (cartan k C t i)).comp (PowerSeries.C) =
          polyHom k (φ (H k C t i)) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simp only [RingHom.comp_apply, cartan, preCartan, PowerSeries.map_C, polyHom_C]
          have h1 : mk k C t (PowerSeries.C ((Polynomial.aeval
              (FreeAlgebra.ι k (Sum.inr (Sum.inr i) : I ⊕ I ⊕ I))).toRingHom (Polynomial.C c))) =
              algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
            change _ = mk k C t (preScalar k (PowerSeries.C c))
            rw [preScalar, PowerSeries.map_C]
            simp [Polynomial.aeval_C]
          rw [h1, RingHom.coe_coe, AlgHom.commutes]
        · simp only [RingHom.comp_apply, cartan, preCartan, PowerSeries.map_C, polyHom_X]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          rfl
      exact congrArg (fun g : Polynomial k →+* B => g p) h2
  exact congrArg (fun g : (Polynomial k)⟦X⟧ →+* B => g P) key

/-- The element `P(H_i)` is the value of the series `P` at `H_i`. -/
theorem cartan_eq_cartanEval (i : I) (P : (Polynomial k)⟦X⟧) :
    cartan k C t i P = cartanEval k (H k C t i) P :=
  map_cartan (AlgHom.id k⟦X⟧ (UhB k C t)) i P

end Relations

end UhB

end QuantumGroup
