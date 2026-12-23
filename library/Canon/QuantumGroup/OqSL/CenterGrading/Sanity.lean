/-
Tests for the grading of the comodules over the quantized coordinate ring of `SL_n` by the
characters of the centre.
-/
import Canon.QuantumGroup.OqSL.CenterGrading
import Canon.QuantumGroup.OqSL.VectorComodule
import Canon.TensorCat.CocycleTwist
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for `QuantumGroup.OqSL.centerGrading`

The restriction to the centre is computed on the generators. The vector comodule has the
degree of the generator of `ℤ/n` and no other degree; the unit comodule has degree `1` and
no other; the `r`-th tensor power `vectorPow q n r` of the vector comodule has dimension
`n ^ r` and degree `r` modulo `n`, and no other. So every degree has a nonzero comodule, a
nonzero comodule has at most one degree, and there is no nonzero map between tensor powers
of the vector comodule whose exponents differ modulo `n`. The degree passes to subcomodules,
so every subcomodule of the `r`-th tensor power has degree `r` modulo `n`. The degrees are the
characters of the centre: a scalar matrix `ζ` with `ζ ^ n = 1` is a point of `O_q(SL_n)` for
every `q`, and it acts on a comodule of degree `a` as `ζ ^ a`.

The grading is what the twist by a 3-cocycle needs: in the twist by `ω` of the category of
comodules, the associativity isomorphism of the tensor powers of the vector comodule with
exponents `r`, `s`, `t` is that of comodules multiplied by `ω (r, s, t)`.
-/

namespace QuantumGroup

namespace OqSL

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u

section Fixtures

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The `r`-th tensor power of the vector comodule, bracketed to the left. -/
noncomputable def vectorPow : ℕ → FDComod k (OqSL k q n).1
  | 0 => 𝟙_ (FDComod k (OqSL k q n).1)
  | r + 1 => vectorPow r ⊗ vectorComodule q n

/-- A comodule over `O_q(SL_n)`, read as an object of the twist by `ω` of the category of
comodules graded by the characters of the centre. -/
noncomputable def inTwist [NeZero n]
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → kˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) (M : FDComod k (OqSL k q n).1) :
    ((centerGrading q n).Twist ω hω).1 :=
  M

end Fixtures

section Tests

variable {k : Type u} [Field k]

/-- Restriction to the centre sends a diagonal generator to the generator of `ℤ/n`. -/
theorem centerMap_x_diag : ∀ (q : kˣ) (n : ℕ) (i : Fin n),
    centerMap q n (x i i) = MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k) := by
  intro q n i
  rw [centerMap_x, if_pos rfl]

/-- Restriction to the centre kills the generators off the diagonal. -/
theorem centerMap_x_of_ne : ∀ (q : kˣ) (n : ℕ) (i j : Fin n), i ≠ j →
    centerMap q n (x i j) = 0 := by
  intro q n i j hij
  rw [centerMap_x, if_neg hij]

/-- A comodule has degree `a` when the coaction followed by restriction to the centre is
`m ↦ m ⊗ a`. -/
theorem centerGrading_component_iff : ∀ (q : kˣ) (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n))
    (M : FDComod k (OqSL k q n).1), (centerGrading q n).component a M ↔
      ∀ m : M,
        (centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor M
          (M.coact m) = m ⊗ₜ[k] MonoidAlgebra.single a (1 : k) :=
  fun _ _ _ _ _ => Iff.rfl

/-- The vector comodule has the degree of the generator of `ℤ/n`. -/
theorem component_vectorComodule : ∀ (q : kˣ) (n : ℕ) [NeZero n],
    (centerGrading q n).component (Multiplicative.ofAdd (1 : ZMod n)) (vectorComodule q n) := by
  intro q n _ v
  have hx : ∀ i j : Fin n,
      (centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))) (x i j) =
        if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k) else 0 :=
    centerMap_x q n
  have key : ((centerMap q n :
      (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor (Fin n → k)) ∘ₗ
        vectorCoact q n =
      (TensorProduct.mk k (Fin n → k) (MonoidAlgebra k (Multiplicative (ZMod n)))).flip
        (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1) := by
    refine (Pi.basisFun k (Fin n)).ext fun j => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, vectorCoact_single, map_sum,
      LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, hx]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i _ hij
      rw [if_neg hij, TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  exact LinearMap.congr_fun key v

/-- The identity of a comodule of nonzero dimension is not zero. -/
theorem id_ne_zero_of_finrank_ne_zero : ∀ (q : kˣ) (n : ℕ) (M : FDComod k (OqSL k q n).1),
    Module.finrank k M ≠ 0 → 𝟙 M ≠ 0 := by
  intro q n M hM h
  have h1 : (LinearMap.id : M →ₗ[k] M) = 0 := congrArg FDComod.Hom.toLinearMap h
  have h2 : Subsingleton M := ⟨fun v w => by
    have hv : v = 0 := LinearMap.congr_fun h1 v
    have hw : w = 0 := LinearMap.congr_fun h1 w
    rw [hv, hw]⟩
  exact hM ((Module.finrank_eq_zero_iff_of_free k M).2 h2)

/-- A nonzero comodule has at most one degree. -/
theorem component_unique : ∀ (q : kˣ) (n : ℕ) [NeZero n] (M : FDComod k (OqSL k q n).1)
    (a b : Multiplicative (ZMod n)), Module.finrank k M ≠ 0 →
      (centerGrading q n).component a M → (centerGrading q n).component b M → a = b := by
  intro q n _ M a b hM ha hb
  by_contra hab
  exact id_ne_zero_of_finrank_ne_zero q n M hM
    ((centerGrading q n).eq_zero_of_ne hab ha hb (𝟙 M))

/-- The vector comodule has the degree of the generator and no other. -/
theorem component_vectorComodule_iff : ∀ (q : kˣ) (n : ℕ) [NeZero n]
    (a : Multiplicative (ZMod n)), (centerGrading q n).component a (vectorComodule q n) ↔
      a = Multiplicative.ofAdd (1 : ZMod n) := by
  intro q n _ a
  constructor
  · intro ha
    refine component_unique q n (vectorComodule q n) a _ ?_ ha (component_vectorComodule q n)
    change Module.finrank k (Fin n → k) ≠ 0
    rw [Module.finrank_fin_fun]
    exact NeZero.ne n
  · rintro rfl
    exact component_vectorComodule q n

/-- The unit comodule has degree `1` and no other. -/
theorem component_unit_iff : ∀ (q : kˣ) (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n)),
    (centerGrading q n).component a (𝟙_ (FDComod k (OqSL k q n).1)) ↔ a = 1 := by
  intro q n _ a
  constructor
  · intro ha
    refine component_unique q n _ a 1 ?_ ha (centerGrading q n).unit_mem
    change Module.finrank k k ≠ 0
    rw [Module.finrank_self]
    exact one_ne_zero
  · rintro rfl
    exact (centerGrading q n).unit_mem

/-- The `r`-th tensor power of the vector comodule has dimension `n ^ r`. -/
theorem finrank_vectorPow : ∀ (q : kˣ) (n r : ℕ), Module.finrank k (vectorPow q n r) = n ^ r := by
  intro q n r
  induction r with
  | zero => exact Module.finrank_self k
  | succ r ih =>
    change Module.finrank k ((vectorPow q n r) ⊗[k] (Fin n → k)) = n ^ (r + 1)
    rw [Module.finrank_tensorProduct, ih, Module.finrank_fin_fun, pow_succ]

/-- The `r`-th tensor power of the vector comodule has degree `r` modulo `n`. -/
theorem component_vectorPow : ∀ (q : kˣ) (n : ℕ) [NeZero n] (r : ℕ),
    (centerGrading q n).component (Multiplicative.ofAdd (r : ZMod n)) (vectorPow q n r) := by
  intro q n _ r
  induction r with
  | zero =>
    rw [Nat.cast_zero, ofAdd_zero]
    exact (centerGrading q n).unit_mem
  | succ r ih =>
    have h := (centerGrading q n).tensor_mem ih (component_vectorComodule q n)
    rw [← ofAdd_add, ← Nat.cast_succ] at h
    exact h

/-- The `r`-th tensor power of the vector comodule has no degree other than `r` modulo `n`. -/
theorem component_vectorPow_iff : ∀ (q : kˣ) (n : ℕ) [NeZero n] (r : ℕ)
    (a : Multiplicative (ZMod n)), (centerGrading q n).component a (vectorPow q n r) ↔
      a = Multiplicative.ofAdd (r : ZMod n) := by
  intro q n _ r a
  constructor
  · intro ha
    refine component_unique q n (vectorPow q n r) a _ ?_ ha (component_vectorPow q n r)
    rw [finrank_vectorPow]
    exact pow_ne_zero r (NeZero.ne n)
  · rintro rfl
    exact component_vectorPow q n r

/-- Every degree has a nonzero comodule: the grading is faithful. -/
theorem centerGrading_isFaithful : ∀ (q : kˣ) (n : ℕ) [NeZero n],
    (centerGrading (k := k) q n).IsFaithful := by
  intro q n _ a
  refine ⟨vectorPow q n (Multiplicative.toAdd a).val, ?_, ?_⟩
  · have h := component_vectorPow (k := k) q n (Multiplicative.toAdd a).val
    rwa [ZMod.natCast_zmod_val, ofAdd_toAdd] at h
  · intro hz
    refine id_ne_zero_of_finrank_ne_zero q n _ ?_ ((Limits.IsZero.iff_id_eq_zero _).1 hz)
    rw [finrank_vectorPow]
    exact pow_ne_zero _ (NeZero.ne n)

/-- There is no nonzero map between tensor powers of the vector comodule whose exponents
differ modulo `n`. -/
theorem hom_vectorPow_eq_zero : ∀ (q : kˣ) (n : ℕ) [NeZero n] (r s : ℕ), ¬ r ≡ s [MOD n] →
    ∀ f : vectorPow (k := k) q n r ⟶ vectorPow q n s, f = 0 := by
  intro q n _ r s hrs f
  refine (centerGrading q n).eq_zero_of_ne ?_ (component_vectorPow q n r)
    (component_vectorPow q n s) f
  intro h
  exact hrs ((ZMod.natCast_eq_natCast_iff r s n).1 (Multiplicative.ofAdd.injective h))

/-- The degree passes to subcomodules: the source of an injective map of comodules into a
comodule of degree `a` has degree `a`. -/
theorem component_of_injective : ∀ (q : kˣ) (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n))
    (Y M : FDComod k (OqSL k q n).1) (i : Y ⟶ M), Function.Injective (FDComod.Hom.toLinearMap i) →
      (centerGrading q n).component a M → (centerGrading q n).component a Y := by
  intro q n _ a Y M i hi hM y
  have hinj : Function.Injective ((FDComod.Hom.toLinearMap i).rTensor
      (MonoidAlgebra k (Multiplicative (ZMod n)))) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hi
  apply hinj
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, ← FDComod.Hom.comm_apply, LinearMap.rTensor_tmul]
  exact hM (FDComod.Hom.toLinearMap i y)

/-- Every subcomodule of the `r`-th tensor power of the vector comodule has degree `r`
modulo `n`. -/
theorem component_of_injective_vectorPow : ∀ (q : kˣ) (n : ℕ) [NeZero n] (r : ℕ)
    (Y : FDComod k (OqSL k q n).1) (i : Y ⟶ vectorPow q n r),
      Function.Injective (FDComod.Hom.toLinearMap i) →
        (centerGrading q n).component (Multiplicative.ofAdd (r : ZMod n)) Y := by
  intro q n _ r Y i hi
  exact component_of_injective q n _ Y (vectorPow q n r) i hi (component_vectorPow q n r)

/-- A scalar matrix `ζ • 1` with `ζ ^ n = 1` is a point of `SL_n` for every `q`: there is a
character of `O_q(SL_n)` with `x i j ↦ δ_ij ζ`. -/
theorem exists_algHom_x_eq_ite : ∀ (q : kˣ) (n : ℕ) (ζ : k), ζ ^ n = 1 →
    ∃ φ : (OqSL k q n).1 →ₐ[k] k, ∀ i j : Fin n, φ (x i j) = if i = j then ζ else 0 := by
  intro q n ζ hζ
  have hprod : (List.ofFn fun _ : Fin n => ζ).prod = 1 := by
    rw [List.ofFn_const, List.prod_replicate, hζ]
  exact ⟨lift (fun i j => if i = j then ζ else 0)
    (rel_diagonal q (fun _ => ζ) (fun _ _ => rfl) hprod), fun i j => lift_x _ _ i j⟩

/-- The character `a ↦ ζ ^ a` of `ℤ/n` given by an `n`-th root of unity `ζ`. -/
noncomputable def rootChar (n : ℕ) [NeZero n] (ζ : k) (hζ : ζ ^ n = 1) :
    Multiplicative (ZMod n) →* k where
  toFun a := ζ ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]

/-- The grading is by the characters of the centre: a point `χ` of `O_q(SL_n)` that is a scalar
matrix `ζ`, with `ζ ^ n = 1`, acts on a comodule of degree `a` as the scalar `ζ ^ a`. -/
theorem centerGrading_central_character : ∀ (q : kˣ) (n : ℕ) [NeZero n] (ζ : k), ζ ^ n = 1 →
    ∀ χ : (OqSL k q n).1 →ₐ[k] k, (∀ i j, χ (x i j) = if i = j then ζ else 0) →
    ∀ (a : ZMod n) (M : FDComod k (OqSL k q n).1),
      (centerGrading q n).component (Multiplicative.ofAdd a) M →
      ∀ m : M, χ.toLinearMap.lTensor M (M.coact m) = m ⊗ₜ[k] (ζ ^ a.val) := by
  intro q n _ ζ hζ χ hχ a M hM m
  have h1 : ζ ^ (1 : ZMod n).val = ζ := by
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ, pow_one]
  have hcomp : χ = (MonoidAlgebra.lift k k (Multiplicative (ZMod n)) (rootChar n ζ hζ)).comp
      (centerMap q n : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n))) := by
    apply hom_ext
    intro i j
    have hx : (centerMap q n : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n)))
        (x i j) = if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) (1 : k)
          else 0 := centerMap_x q n i j
    rw [hχ, AlgHom.comp_apply, hx]
    split_ifs
    · rw [MonoidAlgebra.lift_single, one_smul]
      exact h1.symm
    · rw [map_zero]
  have h2 : χ.toLinearMap.lTensor M (M.coact m) =
      (MonoidAlgebra.lift k k (Multiplicative (ZMod n)) (rootChar n ζ hζ)).toLinearMap.lTensor M
        ((centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor M
          (M.coact m)) := by
    rw [hcomp, ← LinearMap.lTensor_comp_apply]
    rfl
  rw [h2, hM m, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, MonoidAlgebra.lift_single,
    one_smul]
  rfl

/-- The twist of the category of comodules has the tensor product and the unit object of the
category of comodules. -/
theorem inTwist_tensor : ∀ (q : kˣ) (n : ℕ) [NeZero n]
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → kˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) (M N : FDComod k (OqSL k q n).1),
    inTwist q n ω hω (M ⊗ N) = inTwist q n ω hω M ⊗ inTwist q n ω hω N ∧
      inTwist q n ω hω (𝟙_ (FDComod k (OqSL k q n).1)) =
        𝟙_ ((centerGrading q n).Twist ω hω).1 :=
  fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- In the twist by a 3-cocycle `ω` of the comodules over `O_q(SL_n)`, graded by
the characters of the centre, the associativity isomorphism of the tensor powers of the vector
comodule with exponents `r`, `s`, `t` sends `(x ⊗ y) ⊗ z` to `ω (r, s, t) • x ⊗ (y ⊗ z)`. -/
theorem twist_associator_vectorPow_tmul : ∀ (q : kˣ) (n : ℕ) [NeZero n]
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → kˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) (r s t : ℕ) (x : vectorPow q n r)
    (y : vectorPow q n s) (z : vectorPow q n t),
    FDComod.Hom.toLinearMap (α_ (inTwist q n ω hω (vectorPow q n r))
        (inTwist q n ω hω (vectorPow q n s)) (inTwist q n ω hω (vectorPow q n t))).hom
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z : (vectorPow q n r ⊗[k] vectorPow q n s) ⊗[k] vectorPow q n t) =
      (ω (Multiplicative.ofAdd (r : ZMod n)) (Multiplicative.ofAdd (s : ZMod n))
          (Multiplicative.ofAdd (t : ZMod n)) : k) • (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  intro q n _ ω hω r s t x y z
  have h := TensorCat.Twist.associator_hom_of_proj_eq_id (centerGrading q n).proj
    (centerGrading q n).degrees (TensorCat.Grading.proj_comp_proj (centerGrading q n))
    (TensorCat.Grading.sum_degrees_proj (centerGrading q n)) ω
    (X := vectorPow q n r) (Y := vectorPow q n s) (Z := vectorPow q n t)
    (by rw [TensorCat.Grading.proj_of_mem _ (component_vectorPow q n r), if_pos rfl])
    (by rw [TensorCat.Grading.proj_of_mem _ (component_vectorPow q n s), if_pos rfl])
    (by rw [TensorCat.Grading.proj_of_mem _ (component_vectorPow q n t), if_pos rfl])
  exact congrArg (fun f => FDComod.Hom.toLinearMap f ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) h

end Tests

end OqSL

end QuantumGroup
