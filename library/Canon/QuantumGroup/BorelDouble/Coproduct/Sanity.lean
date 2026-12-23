/-
Tests for the coproduct of `D_q(𝔟)`.
-/
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.BorelDouble.Sanity
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tests for the coproduct of `D_q(𝔟)`

The values on all generators; coassociativity; the counit and its two laws, so that the coproduct
is injective; the antipode and its two laws; descent to `U_q(sl_(n+1))`; matrix entries in the square of the natural
representation of `sl₂`, which separate it from the opposite coproduct.
-/

namespace QuantumGroup.BorelDouble.Coproduct.Sanity

open BorelDouble TensorProduct

variable (k : Type) [Field k] (q : kˣ) (n : ℕ)

/-- The coproduct on the image of an element of the free algebra. -/
theorem comul_mk (a : FreeAlgebra k (Gen n)) :
    comul k q n (mk k q n a) = FreeAlgebra.lift k (comulGen k q n) a :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ a

/-- The values of the coproduct on `E i`, `F i`, the `K`s and their inverses. -/
theorem comul_values (i : Fin n) :
    comul k q n (E k q n i) = E k q n i ⊗ₜ 1 + K k q n i ⊗ₜ E k q n i ∧
      comul k q n (F k q n i) = F k q n i ⊗ₜ K' k q n i + 1 ⊗ₜ F k q n i ∧
      comul k q n (K k q n i) = K k q n i ⊗ₜ K k q n i ∧
      comul k q n (Kinv k q n i) = Kinv k q n i ⊗ₜ Kinv k q n i ∧
      comul k q n (K' k q n i) = K' k q n i ⊗ₜ K' k q n i ∧
      comul k q n (K'inv k q n i) = K'inv k q n i ⊗ₜ K'inv k q n i := by
  simp [E, F, K, Kinv, K', K'inv, comul_mk, comulGen]

/-- Maps out of `D_q(𝔟)` that agree on the generators are equal. -/
theorem ext_generators {B : Type} [Semiring B] [Algebra k B] {f g : BorelDouble k q n →ₐ[k] B}
    (h : ∀ x, f (mk k q n (FreeAlgebra.ι k x)) = g (mk k q n (FreeAlgebra.ι k x))) : f = g :=
  RingQuot.ringQuot_ext' k f g (FreeAlgebra.hom_ext (funext h))

/-- The coproduct is coassociative. -/
theorem comul_coassoc :
    ((Algebra.TensorProduct.assoc k k k (BorelDouble k q n) (BorelDouble k q n)
          (BorelDouble k q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comul k q n) (AlgHom.id k (BorelDouble k q n))).comp
          (comul k q n))) =
      (Algebra.TensorProduct.map (AlgHom.id k (BorelDouble k q n)) (comul k q n)).comp
        (comul k q n) := by
  refine ext_generators k q n fun x => ?_
  cases x <;> rename_i i <;> obtain ⟨hE, hF, hK, hKi, hK', hK'i⟩ := comul_values k q n i <;>
    simp only [E, F, K, Kinv, K', K'inv] at hE hF hK hKi hK' hK'i <;>
    simp [hE, hF, hK, hKi, hK', hK'i, add_tmul, tmul_add, Algebra.TensorProduct.one_def,
      add_assoc]

/-- A counit, with both of its laws: the character that kills `E i`, `F i` and sends the `K`s to
`1`. -/
theorem exists_counit :
    ∃ ε : BorelDouble k q n →ₐ[k] k,
      (∀ i, ε (E k q n i) = 0 ∧ ε (F k q n i) = 0 ∧ ε (K k q n i) = 1 ∧ ε (K' k q n i) = 1) ∧
      (∀ x, Algebra.TensorProduct.lid k (BorelDouble k q n)
        (Algebra.TensorProduct.map ε (AlgHom.id k _) (comul k q n x)) = x) ∧
      ∀ x, Algebra.TensorProduct.rid k k (BorelDouble k q n)
        (Algebra.TensorProduct.map (AlgHom.id k _) ε (comul k q n x)) = x := by
  let g : Gen n → k := BorelDouble.Sanity.characterGen k n 1
  have hw : ∀ ⦃a b⦄, Rel k q n a b → FreeAlgebra.lift k g a = FreeAlgebra.lift k g b := by
    intro a b h
    cases h <;> simp [g, BorelDouble.Sanity.characterGen]
  let ε : BorelDouble k q n →ₐ[k] k := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, hw⟩
  have hε : ∀ x, ε (mk k q n (FreeAlgebra.ι k x)) = g x := fun x =>
    (BorelDouble.Sanity.lift_mk k q n _ hw _).trans (FreeAlgebra.lift_ι_apply g x)
  refine ⟨ε, fun i => ?_, ?_, ?_⟩
  · simp [E, F, K, K', hε, g, BorelDouble.Sanity.characterGen]
  · suffices h : (Algebra.TensorProduct.lid k (BorelDouble k q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map ε (AlgHom.id k _)).comp (comul k q n)) = AlgHom.id k _ from
      fun x => congrArg (fun f : BorelDouble k q n →ₐ[k] BorelDouble k q n => f x) h
    refine ext_generators k q n fun x => ?_
    cases x <;> rename_i i <;> obtain ⟨hE, hF, hK, hKi, hK', hK'i⟩ := comul_values k q n i <;>
      simp only [E, F, K, Kinv, K', K'inv] at hE hF hK hKi hK' hK'i <;>
      simp [hE, hF, hK, hKi, hK', hK'i, hε, g, BorelDouble.Sanity.characterGen]
  · suffices h : (Algebra.TensorProduct.rid k k (BorelDouble k q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id k _) ε).comp (comul k q n)) = AlgHom.id k _ from
      fun x => congrArg (fun f : BorelDouble k q n →ₐ[k] BorelDouble k q n => f x) h
    refine ext_generators k q n fun x => ?_
    cases x <;> rename_i i <;> obtain ⟨hE, hF, hK, hKi, hK', hK'i⟩ := comul_values k q n i <;>
      simp only [E, F, K, Kinv, K', K'inv] at hE hF hK hKi hK' hK'i <;>
      simp [hE, hF, hK, hKi, hK', hK'i, hε, g, BorelDouble.Sanity.characterGen]

/-- A relation `a * x = c • (x * a)` moves `x` past the inverse of `a`. -/
theorem mul_inv_of_smul_comm {A : Type} [Ring A] [Algebra k A] {a a' x : A} {c : k}
    (h₁ : a * a' = 1) (h₂ : a' * a = 1) (h : a * x = c • (x * a)) :
    x * a' = c • (a' * x) := by
  calc x * a' = a' * (a * x) * a' := by rw [← mul_assoc a', h₂, one_mul]
    _ = c • (a' * x) := by
      rw [h, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc _ a, h₁, mul_one]

/-- If `u`, `u'` satisfy the quantum Serre relation then so do `t • (w * u)`, `t • (w' * u')`,
when `w`, `w'` commute and pass `u`, `u'` up to the powers of `c` of the Cartan matrix. -/
theorem serre_twist {A : Type} [Ring A] [Algebra k A] {c d t : k} (hd : c * d = 1)
    {u u' w w' : A} (hw : w' * w = w * w') (h₁ : u * w = c ^ 2 • (w * u))
    (h₂ : u * w' = d • (w' * u)) (h₃ : u' * w = d • (w * u'))
    (hu : u ^ 2 * u' + u' * u ^ 2 = (c + d) • (u * u' * u)) :
    (t • (w * u)) ^ 2 * (t • (w' * u')) + t • (w' * u') * (t • (w * u)) ^ 2 =
      (c + d) • (t • (w * u) * (t • (w' * u')) * (t • (w * u))) := by
  have a₁ : ∀ z, u * (w * z) = c ^ 2 • (w * (u * z)) := fun z => by
    rw [← mul_assoc, h₁, smul_mul_assoc, mul_assoc]
  have a₂ : ∀ z, u * (w' * z) = d • (w' * (u * z)) := fun z => by
    rw [← mul_assoc, h₂, smul_mul_assoc, mul_assoc]
  have a₃ : ∀ z, u' * (w * z) = d • (w * (u' * z)) := fun z => by
    rw [← mul_assoc, h₃, smul_mul_assoc, mul_assoc]
  have a₄ : ∀ z, w' * (w * z) = w * (w' * z) := fun z => by
    rw [← mul_assoc, hw, mul_assoc]
  simp only [pow_two, mul_assoc] at hu
  rw [← sub_eq_zero] at hu ⊢
  calc (t • (w * u)) ^ 2 * (t • (w' * u')) + t • (w' * u') * (t • (w * u)) ^ 2 -
        (c + d) • (t • (w * u) * (t • (w' * u')) * (t • (w * u)))
      = t ^ 3 • (w * (w * (w' *
          (u * (u * u') + u' * (u * u) - (c + d) • (u * (u' * u)))))) := by
        simp only [pow_two, mul_add, mul_sub, mul_assoc, a₁, a₂, a₃, a₄, mul_smul_comm,
          smul_mul_assoc, smul_add, smul_sub, smul_smul]
        match_scalars <;> grobner
    _ = 0 := by rw [hu, mul_zero, mul_zero, mul_zero, smul_zero]

open MulOpposite in
/-- The antipode `S (E i) = -(K i)⁻¹ E i`, `S (F i) = -F i (K' i)⁻¹`, `S (K i) = (K i)⁻¹`,
`S (K' i) = (K' i)⁻¹`, an algebra map to the opposite algebra, with both of its laws. -/
theorem exists_antipode :
    ∃ (S : BorelDouble k q n →ₐ[k] (BorelDouble k q n)ᵐᵒᵖ) (ε : BorelDouble k q n →ₐ[k] k),
      (∀ i, unop (S (E k q n i)) = -(Kinv k q n i * E k q n i) ∧
        unop (S (F k q n i)) = -(F k q n i * K'inv k q n i) ∧
        unop (S (K k q n i)) = Kinv k q n i ∧ unop (S (K' k q n i)) = K'inv k q n i) ∧
      (∀ i, ε (E k q n i) = 0 ∧ ε (F k q n i) = 0 ∧ ε (K k q n i) = 1 ∧ ε (K' k q n i) = 1) ∧
      ∀ x, LinearMap.mul' k (BorelDouble k q n) (TensorProduct.map
          ((opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap) LinearMap.id (comul k q n x)) =
            algebraMap k _ (ε x) ∧
        LinearMap.mul' k (BorelDouble k q n) (TensorProduct.map LinearMap.id
          ((opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap) (comul k q n x)) =
            algebraMap k _ (ε x) := by
  have hK := fun i => BorelDouble.Sanity.K_inverse k q n i
  let κ : Fin n → (BorelDouble k q n)ˣ := fun i => ⟨_, _, (hK i).1, (hK i).2.1⟩
  let κ' : Fin n → (BorelDouble k q n)ˣ := fun i => ⟨_, _, (hK i).2.2.1, (hK i).2.2.2⟩
  have KK : ∀ i j, Commute (Kinv k q n i) (Kinv k q n j) ∧
      Commute (K'inv k q n i) (K'inv k q n j) ∧ Commute (Kinv k q n i) (K'inv k q n j) := by
    intro i j
    obtain ⟨h₁, h₂, h₃⟩ := BorelDouble.Sanity.K_commute k q n i j
    exact ⟨(h₁.units_inv_left (u := κ i)).units_inv_right (u := κ j),
      (h₂.units_inv_left (u := κ' i)).units_inv_right (u := κ' j),
      (h₃.units_inv_left (u := κ i)).units_inv_right (u := κ' j)⟩
  -- the generators pass the inverses of the `K`s and `K'`s
  have EK := fun i j => mul_inv_of_smul_comm k (hK i).1 (hK i).2.1
    (BorelDouble.Sanity.K_mul_E k q n i j)
  have EK' := fun i j => mul_inv_of_smul_comm k (hK i).2.2.1 (hK i).2.2.2
    (BorelDouble.Sanity.K'_mul_E k q n i j)
  have FK := fun i j => mul_inv_of_smul_comm k (hK i).1 (hK i).2.1
    (BorelDoubleSanity.K_mul_F (k := k) (q := q) i j).1
  have FK' := fun i j => mul_inv_of_smul_comm k (hK i).2.2.1 (hK i).2.2.2
    (BorelDoubleSanity.K_mul_F (k := k) (q := q) i j).2
  have symm : ∀ i j, CartanMatrix.A n i j = CartanMatrix.A n j i := fun i j => by
    simp [CartanMatrix.A, Matrix.of_apply, eq_comm, or_comm]
  have diag : ∀ i, CartanMatrix.A n i i = 2 := fun i => by simp [CartanMatrix.A]
  have cd : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  have mix : ∀ i j, F k q n j * K'inv k q n j * (Kinv k q n i * E k q n i) =
      Kinv k q n i * (F k q n j * E k q n i) * K'inv k q n j := by
    intro i j
    calc _ = F k q n j * (Kinv k q n i * (K'inv k q n j * E k q n i)) := by
          rw [← mul_assoc (Kinv k q n i), (KK i j).2.2.eq, mul_assoc, mul_assoc]
      _ = _ := by
          simp only [mul_assoc, EK' j i, mul_smul_comm]
          rw [← mul_assoc (F k q n j), FK i j, symm j i, smul_mul_assoc, mul_assoc]
  let e : Fin n → (BorelDouble k q n)ᵐᵒᵖ := fun i => op (-(Kinv k q n i * E k q n i))
  let f : Fin n → (BorelDouble k q n)ᵐᵒᵖ := fun i => op (-(F k q n i * K'inv k q n i))
  let u : Fin n → ((BorelDouble k q n)ᵐᵒᵖ)ˣ := fun i =>
    ⟨op (Kinv k q n i), op (K k q n i), unop_injective (hK i).1, unop_injective (hK i).2.1⟩
  let u' : Fin n → ((BorelDouble k q n)ᵐᵒᵖ)ˣ := fun i =>
    ⟨op (K'inv k q n i), op (K' k q n i), unop_injective (hK i).2.2.1,
      unop_injective (hK i).2.2.2⟩
  obtain ⟨S, hS, -⟩ := BorelDoubleSanity.existsUnique_algHom (q := q) e f u u'
    (fun i j => (KK i j).1.op) (fun i j => (KK i j).2.1.op) (fun i j => (KK i j).2.2.op)
    (fun i j => unop_injective <| by
      simp [e, u, mul_assoc, EK i j, mul_smul_comm, ← mul_assoc (Kinv k q n j),
        (KK j i).1.eq])
    (fun i j => unop_injective <| by
      simp only [f, u, unop_mul, unop_op, unop_smul, neg_mul, mul_neg, smul_neg, mul_assoc,
        ← (KK i j).2.2.eq]
      rw [← mul_assoc, FK i j, smul_mul_assoc, mul_assoc])
    (fun i j => unop_injective <| by
      simp [e, u', mul_assoc, EK' i j, mul_smul_comm, ← mul_assoc (Kinv k q n j),
        (KK j i).2.2.eq])
    (fun i j => unop_injective <| by
      simp only [f, u', unop_mul, unop_op, unop_smul, neg_mul, mul_neg, smul_neg, mul_assoc,
        (KK j i).2.1.eq]
      rw [← mul_assoc, FK' i j, smul_mul_assoc, mul_assoc])
    (fun i => unop_injective <| by
      simp only [e, f, u, u', unop_sub, unop_mul, unop_op, unop_smul, neg_mul_neg]
      rw [mix i i, mul_assoc (Kinv k q n i), mul_assoc (Kinv k q n i) (E k q n i),
        ← mul_assoc (E k q n i), ← mul_sub, ← sub_mul, ← neg_sub (E k q n i * F k q n i),
        BorelDouble.Sanity.E_mul_F_sub, ← smul_neg, neg_sub, smul_mul_assoc, mul_smul_comm,
        sub_mul, mul_sub, ← mul_assoc, ← mul_assoc, (hK i).2.1, one_mul, mul_assoc,
        (hK i).2.2.1, mul_one])
    (fun i j hij => unop_injective <| by
      simp only [e, f, unop_mul, unop_op, neg_mul_neg]
      rw [mix i j, ← BorelDouble.Sanity.E_F_ne_rel k q n i j hij]
      simp only [mul_assoc])
    (fun i j hij => unop_injective <| by
      simp only [e, unop_add, unop_mul, unop_pow, unop_op, unop_smul]
      rw [add_comm, ← neg_one_smul k, ← neg_one_smul k (Kinv k q n j * _), ← mul_assoc]
      refine serre_twist k cd (KK j i).1 ?_ ?_ ?_
        (BorelDouble.Sanity.serre_E_rel k q n i j hij)
      · simp [EK i i, diag]
      · simp [EK j i, symm j i, hij]
      · simp [EK i j, hij])
    (fun i j hij => unop_injective <| by
      have hF : F k q n i ^ 2 * F k q n j + F k q n j * F k q n i ^ 2 =
          ((q : k) + (q⁻¹ : kˣ)) • (F k q n i * F k q n j * F k q n i) := by
        simpa [F] using mk_rel k q n (.serre_F i j hij)
      simp only [f, unop_add, unop_mul, unop_pow, unop_op, unop_smul, FK', diag, ← neg_smul]
      rw [add_comm, ← mul_assoc]
      refine serre_twist k cd (KK j i).2.1 ?_ ?_ ?_ hF
      · simp [FK' i i, diag]
      · simp [FK' j i, symm j i, hij]
      · simp [FK' i j, hij])
    (fun i j hij => unop_injective <| by
      simp only [e, unop_mul, unop_op, neg_mul_neg, mul_assoc]
      rw [← mul_assoc (E k q n j), ← mul_assoc (E k q n i), EK i j, EK j i, symm j i, hij]
      simp only [zpow_zero, Units.val_one, one_smul, mul_assoc]
      rw [← mul_assoc (Kinv k q n j), ← mul_assoc (Kinv k q n i), (KK i j).1.eq,
        BorelDouble.Sanity.comm_E_rel k q n i j hij])
    (fun i j hij => unop_injective <| by
      have hF : F k q n i * F k q n j = F k q n j * F k q n i := by
        simpa [F] using mk_rel k q n (.comm_F i j hij)
      simp only [f, unop_mul, unop_op, neg_mul_neg, FK', diag, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      rw [← mul_assoc (F k q n j), ← mul_assoc (F k q n i), FK' i j, FK' j i, symm j i, hij]
      simp only [zpow_zero, Units.val_one, one_smul, mul_assoc]
      rw [← mul_assoc (K'inv k q n j), ← mul_assoc (K'inv k q n i), (KK i j).2.1.eq, hF])
  have hSK : ∀ i, unop (S (Kinv k q n i)) = K k q n i ∧
      unop (S (K'inv k q n i)) = K' k q n i := by
    intro i
    constructor
    · refine left_inv_eq_right_inv ?_ (hK i).2.1
      have h := congrArg (fun x => unop (S x)) (hK i).1
      simpa [(hS i).2.2.1, u] using h
    · refine left_inv_eq_right_inv ?_ (hK i).2.2.2
      have h := congrArg (fun x => unop (S x)) (hK i).2.2.1
      simpa [(hS i).2.2.2, u'] using h
  obtain ⟨ε, hε, -⟩ := exists_counit k q n
  have hεK : ∀ i, ε (Kinv k q n i) = 1 ∧ ε (K'inv k q n i) = 1 := fun i =>
    ⟨by have h := congrArg ε (hK i).1; rwa [map_mul, map_one, (hε i).2.2.1, one_mul] at h,
      by have h := congrArg ε (hK i).2.2.1; rwa [map_mul, map_one, (hε i).2.2.2, one_mul] at h⟩
  refine ⟨S, ε, fun i => ?_, hε, fun x => ?_⟩
  · obtain ⟨a, b, c, d⟩ := hS i
    simp [a, b, c, d, e, f, u, u']
  let φ := (opLinearEquiv k).symm.toLinearMap.comp S.toLinearMap
  let L := (LinearMap.mul' k _).comp (TensorProduct.map φ LinearMap.id)
  let R := (LinearMap.mul' k _).comp (TensorProduct.map LinearMap.id φ)
  show L (comul k q n x) = algebraMap k _ (ε x) ∧ R (comul k q n x) = algebraMap k _ (ε x)
  have hL : ∀ w c d, L (w * c ⊗ₜ d) = φ c * L w * d := fun w c d => by
    induction w with
    | zero => simp
    | tmul a b => simp [L, φ, mul_assoc]
    | add w w' h h' => rw [add_mul, map_add, map_add, h, h', mul_add, add_mul]
  have hR : ∀ w c d, R (c ⊗ₜ d * w) = c * R w * φ d := fun w c d => by
    induction w with
    | zero => simp
    | tmul a b => simp [R, φ, mul_assoc]
    | add w w' h h' => rw [mul_add, map_add, map_add, h, h', mul_add, add_mul]
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q n) x
  change L (comul k q n (mk k q n a)) = algebraMap k _ (ε (mk k q n a)) ∧
    R (comul k q n (mk k q n a)) = algebraMap k _ (ε (mk k q n a))
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [L, R, φ, Algebra.TensorProduct.algebraMap_apply]
  | grade1 g =>
    suffices h : ∀ i, ∀ y ∈ [E k q n i, F k q n i, K k q n i, Kinv k q n i, K' k q n i,
        K'inv k q n i], L (comul k q n y) = algebraMap k _ (ε y) ∧
          R (comul k q n y) = algebraMap k _ (ε y) by
      cases g <;> rename_i i <;> exact h i _ (by simp [E, F, K, Kinv, K', K'inv])
    intro i
    obtain ⟨cE, cF, cK, cKi, cK', cK'i⟩ := comul_values k q n i
    obtain ⟨sE, sF, sK, sK'⟩ := hS i
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hε i
    obtain ⟨k₁, k₂, k₃, k₄⟩ := hK i
    simp [L, R, φ, cE, cF, cK, cKi, cK', cK'i, sE, sF, sK, sK', k₁, k₂, k₃, k₄, e₁, e₂, e₃, e₄,
      hSK, hεK, e, f, u, u', mul_assoc, ← mul_assoc (K k q n i)]
  | add a b ha hb =>
    simp only [map_add]
    exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
  | mul a b ha hb =>
    simp only [map_mul]
    constructor
    · suffices h : ∀ z, L (comul k q n (mk k q n a) * z) = ε (mk k q n a) • L z by
        rw [h, hb.1, Algebra.smul_def]
      intro z
      induction z with
      | zero => simp
      | tmul c d =>
        rw [hL, ha.1, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
        simp [L, φ]
      | add z z' h h' => rw [mul_add, map_add, map_add, h, h', smul_add]
    · suffices h : ∀ z, R (z * comul k q n (mk k q n b)) = ε (mk k q n b) • R z by
        rw [h, ha.2, Algebra.smul_def, ← map_mul, mul_comm, map_mul]
      intro z
      induction z with
      | zero => simp
      | tmul c d =>
        rw [hR, hb.2, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
        simp [R, φ]
      | add z z' h h' => rw [add_mul, map_add, map_add, h, h', smul_add]

/-- The coproduct is injective. -/
theorem comul_injective : Function.Injective (comul k q n) := fun x y h => by
  obtain ⟨ε, -, h₁, -⟩ := exists_counit k q n
  rw [← h₁ x, h, h₁ y]

/-- The coproduct descends to `U_q(sl_(n+1))`: the image of `K i K' i` there is `1`. -/
theorem comul_descends (i : Fin n) :
    Algebra.TensorProduct.map (toUq k q n) (toUq k q n)
      (comul k q n (K k q n i * K' k q n i)) = 1 := by
  obtain ⟨-, -, hK, -, hK', -⟩ := comul_values k q n i
  have h := BorelDouble.Sanity.toUq_K_mul_K' k q n i
  rw [map_mul (comul k q n), hK, hK', Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.map_tmul, h, Algebra.TensorProduct.one_def]

/-- The coproduct induces one of `U_q(sl_(n+1))` along the quotient map. -/
theorem exists_comul_uqSlSucc :
    ∃ Δ : UqSlSucc k q n →ₐ[k] UqSlSucc k q n ⊗[k] UqSlSucc k q n,
      Δ.comp (toUq k q n) =
        (Algebra.TensorProduct.map (toUq k q n) (toUq k q n)).comp (comul k q n) :=
  (BorelDouble.Sanity.toUq_factors k q n
    ((Algebra.TensorProduct.map (toUq k q n) (toUq k q n)).comp (comul k q n))
    (comul_descends k q n)).exists

/-- The coproduct keeps the Borel part generated by the `E i`, `K i` and their inverses in its own
tensor square. -/
theorem comul_borel (x : BorelDouble k q n)
    (hx : x ∈ Algebra.adjoin k (Set.range (E k q n) ∪ Set.range (K k q n) ∪
      Set.range (Kinv k q n))) :
    let B := Algebra.adjoin k (Set.range (E k q n) ∪ Set.range (K k q n) ∪ Set.range (Kinv k q n))
    comul k q n x ∈ (Algebra.TensorProduct.map B.val B.val).range := by
  intro B
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
      obtain ⟨hE, -, hK, hKi, -, -⟩ := comul_values k q n i
    · have e : E k q n i ∈ B := Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
      have g : K k q n i ∈ B := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      exact ⟨(⟨_, e⟩ : B) ⊗ₜ (1 : B) + (⟨_, g⟩ : B) ⊗ₜ (⟨_, e⟩ : B), by simp [hE]⟩
    · have g : K k q n i ∈ B := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      exact ⟨(⟨_, g⟩ : B) ⊗ₜ (⟨_, g⟩ : B), by simp [hK]⟩
    · have g : Kinv k q n i ∈ B := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      exact ⟨(⟨_, g⟩ : B) ⊗ₜ (⟨_, g⟩ : B), by simp [hKi]⟩
  | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | add y z _ _ hy hz => rw [map_add]; exact Subalgebra.add_mem _ hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact Subalgebra.mul_mem _ hy hz

/-- In the square of the natural representation of `sl₂` for `q = 2`, `E` sends `e₁ ⊗ e₀` to
`e₀ ⊗ e₀` with the coefficient `q - q⁻¹ = 3/2`; for the opposite coproduct it would be `3`. -/
theorem comul_E_natural
    (ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hE : ρ (E _ _ _ 0) = !![0, 3/2; 0, 0]) (hK : ρ (K _ _ _ 0) = !![2, 0; 0, 1/2]) :
    LinearMap.mul' ℚ ℚ
      (TensorProduct.map ((Matrix.entryLinearMap ℚ ℚ 0 1).comp ρ.toLinearMap)
        ((Matrix.entryLinearMap ℚ ℚ 0 0).comp ρ.toLinearMap)
        (comul ℚ (Units.mk0 2 two_ne_zero) 1 (E _ _ _ 0))) = 3/2 := by
  rw [(comul_values _ _ _ 0).1]
  simp [hE, hK]

/-- In the square of the natural representation of `sl₂` for `q = 2`, `F` sends `e₀ ⊗ e₀` to
`e₁ ⊗ e₀` with coefficient `3/2` times the value `1/2` of `K'` at `e₀`. -/
theorem comul_F_natural
    (ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hF : ρ (F _ _ _ 0) = !![0, 0; 3/2, 0]) (hK' : ρ (K' _ _ _ 0) = !![1/2, 0; 0, 2]) :
    LinearMap.mul' ℚ ℚ
      (TensorProduct.map ((Matrix.entryLinearMap ℚ ℚ 1 0).comp ρ.toLinearMap)
        ((Matrix.entryLinearMap ℚ ℚ 0 0).comp ρ.toLinearMap)
        (comul ℚ (Units.mk0 2 two_ne_zero) 1 (F _ _ _ 0))) = 3/4 := by
  rw [(comul_values _ _ _ 0).2.1]
  simp [hF, hK']
  norm_num

/-- In the square of the natural representation of `sl₂` for `q = 2`, `K` fixes the line of
`e₀ ⊗ e₀` with eigenvalue `4`. -/
theorem comul_K_natural
    (ρ : BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hK : ρ (K _ _ _ 0) = !![2, 0; 0, 1/2]) :
    LinearMap.mul' ℚ ℚ
      (TensorProduct.map ((Matrix.entryLinearMap ℚ ℚ 0 0).comp ρ.toLinearMap)
        ((Matrix.entryLinearMap ℚ ℚ 0 0).comp ρ.toLinearMap)
        (comul ℚ (Units.mk0 2 two_ne_zero) 1 (K _ _ _ 0))) = 4 := by
  rw [(comul_values _ _ _ 0).2.2.1]
  simp [hK]
  norm_num

/-- The coproduct is not cocommutative. -/
theorem comul_not_cocommutative :
    Algebra.TensorProduct.comm ℚ (BorelDouble ℚ (Units.mk0 2 two_ne_zero) 1) _
      (comul ℚ (Units.mk0 2 two_ne_zero) 1 (E _ _ _ 0)) ≠
        comul ℚ (Units.mk0 2 two_ne_zero) 1 (E _ _ _ 0) := by
  obtain ⟨ρ, hE, -, hK⟩ := BorelDouble.Sanity.exists_natural_representation
  intro h
  have h' := comul_E_natural ρ hE hK
  rw [← h, (comul_values _ _ _ 0).1] at h'
  norm_num [hE, hK] at h'

end QuantumGroup.BorelDouble.Coproduct.Sanity
