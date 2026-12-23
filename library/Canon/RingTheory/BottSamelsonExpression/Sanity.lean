import Canon.RingTheory.BottSamelsonExpression
import Canon.Lemmas.RingTheory.BottSamelsonRealization
import Canon.Lemmas.RingTheory.SlotTensorGraded
import Canon.RepresentationTheory.Coxeter.Realization.Sanity

/-!
# Tests for the canonical maps of Bott–Samelson bimodules

Tests for `BottSamelsonBimodule.mu` and `BottSamelsonBimodule.IsCanonicalMaps`, on the bimodule
`BottSamelsonBimodule.Expression s x` of an expression. The tests of the sections before
`Realization` are for any commutative ring with endomorphisms `s` and elements `α` indexed by the
letters, on the clauses `IsCanonicalMaps.ofRoots` and `IsCanonicalMaps.HasDegrees`; those of the
section `Realization` are for a realization of a Coxeter system, the source's case.

* The bimodule `BS(x)`: an element is the same in the slots `j` and `j + 1` exactly when the
  `j`-th letter fixes it; pure tensors span; the empty expression gives `R` and an expression of
  one letter gives the bimodule `R ⊗ R` of its letter; `1 ⊗ ⋯ ⊗ 1` has the degree `-m` for an
  expression of `m` letters, and no other.
* `μ`: it is Mathlib's `Algebra.TensorProduct.lmul'` over the subring fixed by `s`; its values on
  pure tensors, on `c_id` and on `c_s`, linearity on both sides, surjectivity, failure of
  injectivity, and its degree one.
* The canonical maps: they exist when relation (3.2) holds for the letter, in particular for a
  reflection with its root, for every family of reflections of the polynomial functions on `k^σ`,
  and for every letter of every expression of a realization; they are unique; `Br_i` is
  multiplication by `c_s` in the `i`-th factor, `φ_i` is the ring map multiplying the slots `i`
  and `i + 1`, for an expression of one letter it is `μ` from `B_s` to `R`, `Br_i = χ_i ∘ φ_i`
  (relation (3) of the source), `φ_i ∘ χ_i` is multiplication by the root, all three are linear
  on the right as well, and the maps with these values have the degrees 2, 1 and 1. For a
  realization `φ_i` is not injective, as the reflection sends its root to the negative, and
  `χ_i (1)` has the degree `1 - m` for an expression of `m + 1` letters, and no other.
* Failures: the zero map is not `χ_i` and the identity is not `Br_i`; for an element `α` that is
  fixed by the first letter instead of being its root, the maps do not exist.
* Soergel's realization of `A₁` on the real line, with the expression of one letter.
-/

namespace BottSamelsonBimodule

namespace ExpressionSanity

open TensorProduct MulOpposite

section General

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R)

section Word

variable {m : ℕ} (x : Fin m → ι)

/-- The left action of `R` on `BS(x)` is multiplication by the element put in slot `0`. -/
theorem smul_eq_slot_zero_mul (r : R) (y : Expression s x) :
    r • y = Expression.slot s x 0 r * y :=
  Algebra.smul_def r y

/-- The pure tensor `b_1 ⋯ b_m` is the product of the `b_j` put in as `j`-th factor. -/
theorem tensor_eq_prod (b : ∀ j, BottSamelsonBimodule (s (x j))) :
    Expression.tensor s x b = ∏ j, Expression.factor s x j (b j) :=
  rfl

/-- The `j`-th factor `a ⊗ b` is `a` in slot `j` times `b` in slot `j + 1`. -/
theorem factor_tmul (j : Fin m) (a b : R) :
    Expression.factor s x j (a ⊗ₜ[RingHom.eqLocus (s (x j)) (RingHom.id R)] b) =
      Expression.slot s x j.castSucc a * Expression.slot s x j.succ b :=
  SlotTensor.factorHom_tmul s x j a b

/-- An element fixed by the `j`-th letter is the same in the slots `j` and `j + 1`: the `j`-th
tensor sign is over the subring fixed by the `j`-th letter. -/
theorem slot_castSucc_eq_slot_succ (j : Fin m) {r : R} (h : s (x j) r = r) :
    Expression.slot s x j.castSucc r = Expression.slot s x j.succ r :=
  SlotTensor.slotHom_castSucc_eq_succ j h

/-- An element is the same in the slots `j` and `j + 1` only when the `j`-th letter fixes it. -/
theorem slot_castSucc_eq_slot_succ_iff (j : Fin m) (r : R) :
    Expression.slot s x j.castSucc r = Expression.slot s x j.succ r ↔ s (x j) r = r :=
  SlotTensor.slotHom_castSucc_eq_succ_iff s x j r

/-- Every element of `BS(x)` is a sum of multiples `r · b_1 ⋯ b_m` of pure tensors. -/
theorem mem_closure_smul_tensor (y : Expression s x) :
    y ∈ AddSubgroup.closure {z : Expression s x | ∃ (r : R)
      (b : ∀ j, BottSamelsonBimodule (s (x j))), z = r • Expression.tensor s x b} :=
  SlotTensor.mem_closure_slotHom_mul_prod_factorHom s x y

/-- Two maps out of `BS(x)`, linear for the left action of `R`, agree when they agree on the pure
tensors. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Expression s x →ₗ[R] M}
    (h : ∀ b : ∀ j, BottSamelsonBimodule (s (x j)),
      f (Expression.tensor s x b) = g (Expression.tensor s x b)) : f = g := by
  refine LinearMap.ext fun y => ?_
  refine AddSubgroup.closure_induction (p := fun y _ => f y = g y) ?_ ?_ ?_ ?_
    (mem_closure_smul_tensor s x y)
  · rintro _ ⟨r, b, rfl⟩
    rw [map_smul, map_smul, h]
  · rw [map_zero, map_zero]
  · intro a b _ _ ha hb
    rw [map_add, map_add, ha, hb]
  · intro a _ ha
    rw [map_neg, map_neg, ha]

end Word

section Letter

variable (α : ι → R) [Invertible (2 : R)] {m : ℕ} (x : Fin (m + 1) → ι) (i : Fin (m + 1))

/-- Relation (3.2) for the `i`-th letter, in `BS(x)`: the `i`-th factor `c_s` does not tell the
slots `i` and `i + 1` apart. -/
theorem factor_cRoot_mul_slot
    (h : ∀ r : R, r • cRoot (s (x i)) (α (x i)) = op r • cRoot (s (x i)) (α (x i))) (r : R) :
    Expression.factor s x i (cRoot (s (x i)) (α (x i))) * Expression.slot s x i.castSucc r =
      Expression.factor s x i (cRoot (s (x i)) (α (x i))) * Expression.slot s x i.succ r := by
  have h1 : FixedTensor.half (s (x i)) (α (x i)) * r ⊗ₜ[RingHom.eqLocus (s (x i)) (RingHom.id R)] 1
      = FixedTensor.half (s (x i)) (α (x i)) * 1 ⊗ₜ r := by
    have h2 : (r ⊗ₜ[RingHom.eqLocus (s (x i)) (RingHom.id R)] (1 : R)) *
        FixedTensor.half (s (x i)) (α (x i)) = (1 ⊗ₜ r) * FixedTensor.half (s (x i)) (α (x i)) := by
      rw [← FixedTensor.smul_eq_tmul_one_mul]
      exact h r
    rw [mul_comm, h2, mul_comm]
  exact (SlotTensor.factorHom_mul_slotHom_castSucc s x i _ r).trans
    ((congrArg _ h1).trans (SlotTensor.factorHom_mul_slotHom_succ s x i _ r).symm)

/-- The canonical maps exist when relation (3.2), `r · c_s = c_s · r`, holds for the `i`-th
letter. `Br` is multiplication by `c_s` put in as `i`-th factor, `φ` is the ring map multiplying
the slots `i` and `i + 1`, `χ` inserts an empty slot `i + 1` and multiplies by `c_s`, and `Br` is
`χ` after `φ`. -/
theorem exists_isCanonicalMaps
    (h : ∀ r : R, r • cRoot (s (x i)) (α (x i)) = op r • cRoot (s (x i)) (α (x i))) :
    ∃ Br φ χ, IsCanonicalMaps.ofRoots s α x i Br φ χ ∧
      (∀ y, Br y = Expression.factor s x i (cRoot (s (x i)) (α (x i))) * y) ∧
      (∀ k r, φ (Expression.slot s x k r) =
        Expression.slot s (x ∘ i.succAbove) (i.predAbove k) r) ∧
      (∀ y y', φ (y * y') = φ y * φ y') ∧ (∀ y, χ (φ y) = Br y) ∧ Function.Surjective φ ∧
      (∀ r : Fin (m + 2) → R, φ (∏ k, Expression.slot s x k (r k)) =
        Expression.slot s (x ∘ i.succAbove) i (r i.succ) *
          ∏ k, Expression.slot s (x ∘ i.succAbove) k (r (i.succ.succAbove k))) ∧
      ∀ r : Fin (m + 1) → R, χ (∏ k, Expression.slot s (x ∘ i.succAbove) k (r k)) =
        Expression.factor s x i (cRoot (s (x i)) (α (x i))) *
          ∏ k, Expression.slot s x (i.succ.succAbove k) (r k) := by
  have hc := factor_cRoot_mul_slot s α x i h
  refine ⟨LinearMap.mulLeft R (Expression.factor s x i (cRoot (s (x i)) (α (x i)))),
    { toFun := SlotTensor.mergeHom s x i
      map_add' := map_add _
      map_smul' := fun r y => ?_ },
    { toFun := SlotTensor.insertMulHom s x i _ hc
      map_add' := map_add _
      map_smul' := fun r y => ?_ }, ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩, fun y => rfl,
    fun k r => SlotTensor.mergeHom_slotHom s x i k r,
    fun y y' => map_mul (SlotTensor.mergeHom s x i) y y',
    fun y => SlotTensor.insertMulHom_mergeHom s x i _ hc y,
    SlotTensor.mergeHom_surjective s x i,
    fun r => SlotTensor.mergeHom_prod_slotHom s x i r,
    fun r => SlotTensor.insertMulHom_prod_slotHom s x i _ hc r⟩
  · exact (map_mul (SlotTensor.mergeHom s x i) _ y).trans
      (congrArg (· * _) ((SlotTensor.mergeHom_slotHom s x i 0 r).trans
        (by rw [Fin.predAbove_right_zero]; rfl)))
  · exact SlotTensor.insertMulHom_slotHom_zero_mul s x i _ hc r y
  · exact (SlotTensor.prod_factorHom_update s x b i _).symm
  · exact SlotTensor.mergeHom_prod_factorHom s x i b
  · exact (SlotTensor.insertMulHom_prod_factorHom s x i _ hc b).trans
      (SlotTensor.prod_factorHom_insertNth s x i _ b).symm

variable {s α x i}

/-- The canonical maps are unique: pure tensors span `BS(x)` over `R`. -/
theorem isCanonicalMaps_unique {Br Br' : Expression s x →ₗ[R] Expression s x}
    {φ φ' : Expression s x →ₗ[R] Expression s (x ∘ i.succAbove)}
    {χ χ' : Expression s (x ∘ i.succAbove) →ₗ[R] Expression s x}
    (h : IsCanonicalMaps.ofRoots s α x i Br φ χ) (h' : IsCanonicalMaps.ofRoots s α x i Br' φ' χ') :
    Br = Br' ∧ φ = φ' ∧ χ = χ' :=
  ⟨linearMap_ext s x fun b => (h.1 b).trans (h'.1 b).symm,
    linearMap_ext s x fun b => (h.2.1 b).trans (h'.2.1 b).symm,
    linearMap_ext s (x ∘ i.succAbove) fun b => (h.2.2 b).trans (h'.2.2 b).symm⟩

variable {Br : Expression s x →ₗ[R] Expression s x}
  {φ : Expression s x →ₗ[R] Expression s (x ∘ i.succAbove)}
  {χ : Expression s (x ∘ i.succAbove) →ₗ[R] Expression s x}

/-- `φ` replaces the `i`-th factor by its image under `μ`, put in slot `i`. -/
theorem phi_factor (hcan : IsCanonicalMaps.ofRoots s α x i Br φ χ)
    (b : BottSamelsonBimodule (s (x i))) :
    φ (Expression.factor s x i b) =
      Expression.slot s (x ∘ i.succAbove) i (mu (s (x i)) b) := by
  have h := hcan.2.1 (Function.update (fun _ => 1) i b)
  have h1 : Expression.tensor s x (Function.update (fun _ => 1) i b) =
      Expression.factor s x i b := by
    rw [tensor_eq_prod, Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj, map_one]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : Expression.tensor s (x ∘ i.succAbove)
      (fun j => Function.update (fun _ => 1 : ∀ j, BottSamelsonBimodule (s (x j))) i b
        (i.succAbove j)) = 1 := by
    rw [tensor_eq_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Function.update_of_ne (Fin.succAbove_ne i j)]
    exact map_one _
  rw [h1, Function.update_self, h2, mul_one] at h
  exact h

/-- `χ` sends `1` to `c_s` put in as `i`-th factor. -/
theorem chi_one (hcan : IsCanonicalMaps.ofRoots s α x i Br φ χ) :
    χ 1 = Expression.factor s x i (cRoot (s (x i)) (α (x i))) := by
  have h := hcan.2.2 fun _ => 1
  have h1 : Expression.tensor s (x ∘ i.succAbove) (fun _ => 1) = 1 := by
    rw [tensor_eq_prod]
    exact Finset.prod_eq_one fun j _ => map_one _
  have h2 : Expression.tensor s x (i.insertNth (α := fun j => BottSamelsonBimodule (s (x j)))
      (cRoot (s (x i)) (α (x i))) fun _ => 1) =
        Expression.factor s x i (cRoot (s (x i)) (α (x i))) := by
    rw [tensor_eq_prod, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove, map_one, Finset.prod_const_one, mul_one]
  rw [h1, h2] at h
  exact h

/-- The zero map is not the canonical map `χ` when `α` of the `i`-th letter is not zero. -/
theorem not_isCanonicalMaps_zero (hα : α (x i) ≠ 0) : ¬ IsCanonicalMaps.ofRoots s α x i Br φ 0 := by
  intro hcan
  have h := chi_one hcan
  rw [LinearMap.zero_apply] at h
  have h2 : SlotTensor.mulAll s x (Expression.factor s x i (cRoot (s (x i)) (α (x i)))) = α (x i) :=
    (SlotTensor.mulAll_factorHom s x i _).trans FixedTensor.mulHom_half
  have h1 : (0 : R) = α (x i) :=
    (map_zero (SlotTensor.mulAll s x)).symm.trans ((congrArg (SlotTensor.mulAll s x) h).trans h2)
  exact hα h1.symm

/-- The identity is not the canonical map `Br` when `α` of the `i`-th letter is not one. -/
theorem not_isCanonicalMaps_id (hα : α (x i) ≠ 1) :
    ¬ IsCanonicalMaps.ofRoots s α x i LinearMap.id φ χ := by
  intro hcan
  have h := hcan.1 fun _ => 1
  have h1 : Expression.tensor s x (fun _ => 1) = 1 := by
    rw [tensor_eq_prod]
    exact Finset.prod_eq_one fun j _ => map_one _
  have h2 : Expression.tensor s x
      (Function.update (fun _ => 1 : ∀ j, BottSamelsonBimodule (s (x j)))
        i (1 * cRoot (s (x i)) (α (x i)))) =
          Expression.factor s x i (cRoot (s (x i)) (α (x i))) := by
    rw [tensor_eq_prod, Finset.prod_eq_single i]
    · rw [Function.update_self, one_mul]
    · intro j _ hj
      rw [Function.update_of_ne hj, map_one]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1, LinearMap.id_apply] at h
  have h4 : SlotTensor.mulAll s x (Expression.factor s x i (cRoot (s (x i)) (α (x i)))) = α (x i) :=
    (SlotTensor.mulAll_factorHom s x i _).trans FixedTensor.mulHom_half
  have h3 : (1 : R) = α (x i) :=
    (map_one (SlotTensor.mulAll s x)).symm.trans
      ((congrArg (SlotTensor.mulAll s x) (h.trans h2)).trans h4)
  exact hα h3.symm

section Relation

variable (h32 : ∀ r : R, r • cRoot (s (x i)) (α (x i)) = op r • cRoot (s (x i)) (α (x i)))
  (hcan : IsCanonicalMaps.ofRoots s α x i Br φ χ)

include h32 hcan

/-- `Br` is multiplication by `c_s` put in as `i`-th factor, in the ring `BS(x)`. -/
theorem br_apply (y : Expression s x) :
    Br y = Expression.factor s x i (cRoot (s (x i)) (α (x i))) * y := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, hBr, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hBr y

/-- `φ` is the ring map that multiplies the slots `i` and `i + 1`: on slots. -/
theorem phi_slot (k : Fin (m + 2)) (r : R) :
    φ (Expression.slot s x k r) = Expression.slot s (x ∘ i.succAbove) (i.predAbove k) r := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, hφ, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hφ k r

/-- `φ` is multiplicative. -/
theorem phi_mul (y y' : Expression s x) : φ (y * y') = φ y * φ y' := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, -, hφ, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hφ y y'

/-- Relation (3) of the source: `Br_i = χ_i ∘ φ_i`. -/
theorem chi_comp_phi : χ ∘ₗ φ = Br := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, -, -, hχ, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact LinearMap.ext hχ

/-- `φ` is onto. -/
theorem phi_surjective : Function.Surjective φ := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, -, -, -, hφ, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hφ

/-- `φ` on `r_0 ⊗ ⋯ ⊗ r_(m+1)`: the entries of the slots `i` and `i + 1` are multiplied. -/
theorem phi_prod_slot (r : Fin (m + 2) → R) :
    φ (∏ k, Expression.slot s x k (r k)) =
      Expression.slot s (x ∘ i.succAbove) i (r i.succ) *
        ∏ k, Expression.slot s (x ∘ i.succAbove) k (r (i.succ.succAbove k)) := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, -, -, -, -, hφ, -⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hφ r

/-- `χ` on `r_0 ⊗ ⋯ ⊗ r_m`: the slots after `i` move up by one, slot `i + 1` gets `1`, and the
result is multiplied by `c_s` put in as `i`-th factor. -/
theorem chi_prod_slot (r : Fin (m + 1) → R) :
    χ (∏ k, Expression.slot s (x ∘ i.succAbove) k (r k)) =
      Expression.factor s x i (cRoot (s (x i)) (α (x i))) *
        ∏ k, Expression.slot s x (i.succ.succAbove k) (r k) := by
  obtain ⟨Br₀, φ₀, χ₀, h₀, -, -, -, -, -, -, hχ⟩ := exists_isCanonicalMaps s α x i h32
  obtain ⟨rfl, rfl, rfl⟩ := isCanonicalMaps_unique hcan h₀
  exact hχ r

/-- `φ_i ∘ χ_i` is multiplication by `α` of the `i`-th letter, put in slot `i`. -/
theorem phi_chi (y : Expression s (x ∘ i.succAbove)) :
    φ (χ y) = Expression.slot s (x ∘ i.succAbove) i (α (x i)) * y := by
  obtain ⟨y, rfl⟩ := phi_surjective h32 hcan y
  have h1 : χ (φ y) = Br y := DFunLike.congr_fun (chi_comp_phi h32 hcan) y
  rw [h1, br_apply h32 hcan, phi_mul h32 hcan, phi_factor hcan]
  exact congrArg (fun a => Expression.slot s (x ∘ i.succAbove) i a * φ y) FixedTensor.mulHom_half

/-- `Br` is linear for the right action of `R`, through the last slot. -/
theorem br_mul_slot_last (y : Expression s x) (r : R) :
    Br (y * Expression.slot s x (Fin.last (m + 1)) r) =
      Br y * Expression.slot s x (Fin.last (m + 1)) r := by
  rw [br_apply h32 hcan, br_apply h32 hcan, mul_assoc]

/-- `φ` is linear for the right action of `R`, through the last slots. -/
theorem phi_mul_slot_last (y : Expression s x) (r : R) :
    φ (y * Expression.slot s x (Fin.last (m + 1)) r) =
      φ y * Expression.slot s (x ∘ i.succAbove) (Fin.last m) r := by
  rw [phi_mul h32 hcan, phi_slot h32 hcan, Fin.predAbove_right_last]

/-- `χ` is linear for the right action of `R`, through the last slots. -/
theorem chi_mul_slot_last (y : Expression s (x ∘ i.succAbove)) (r : R) :
    χ (y * Expression.slot s (x ∘ i.succAbove) (Fin.last m) r) =
      χ y * Expression.slot s x (Fin.last (m + 1)) r := by
  obtain ⟨y, rfl⟩ := phi_surjective h32 hcan y
  have h1 : ∀ z, χ (φ z) = Br z := DFunLike.congr_fun (chi_comp_phi h32 hcan)
  rw [← phi_mul_slot_last h32 hcan, h1, h1, br_mul_slot_last h32 hcan]

end Relation

end Letter

end General

section Mu

variable {R : Type*} [CommRing R] (s : R →+* R)

/-- `μ (a ⊗ b) = a * b`. -/
theorem mu_tmul (a b : R) : mu s (a ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] b) = a * b :=
  FixedTensor.mulHom_tmul s a b

/-- `μ` is Mathlib's multiplication map `Algebra.TensorProduct.lmul'` of `R`, as an algebra over
the subring fixed by `s`. -/
theorem mu_eq_lmul' (b : BottSamelsonBimodule s) :
    mu s b = Algebra.TensorProduct.lmul' (S := R) (RingHom.eqLocus s (RingHom.id R)) b :=
  rfl

/-- `μ c_id = 1`. -/
theorem mu_cId : mu s (cId s) = 1 :=
  (mu_tmul s 1 1).trans (mul_one 1)

/-- `μ c_s = α`. -/
theorem mu_cRoot [Invertible (2 : R)] (α : R) : mu s (cRoot s α) = α :=
  FixedTensor.mulHom_half

/-- `μ` is linear for the left action of `R`. -/
theorem mu_smul (r : R) (b : BottSamelsonBimodule s) : mu s (r • b) = r * mu s b :=
  FixedTensor.mulHom_smul r b

/-- `μ` is linear for the right action of `R`. -/
theorem mu_op_smul (r : R) (b : BottSamelsonBimodule s) : mu s (op r • b) = mu s b * r := by
  exact (map_mul (FixedTensor.mulHom s) ((1 : R) ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] r) b).trans
    (by rw [FixedTensor.mulHom_tmul, one_mul, mul_comm]; rfl)

/-- `μ` is onto. -/
theorem mu_surjective : Function.Surjective (mu s) := fun r =>
  ⟨r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] 1, (mu_tmul s r 1).trans (mul_one r)⟩

/-- `μ` is not one to one when `s` moves an element: it does not tell `r ⊗ 1` and `1 ⊗ r`
apart. -/
theorem mu_tmul_one_eq_mu_one_tmul (r : R) :
    mu s (r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] 1) = mu s (1 ⊗ₜ r) ∧
      ((r ⊗ₜ[RingHom.eqLocus s (RingHom.id R)] (1 : R) = 1 ⊗ₜ r) ↔ s r = r) :=
  ⟨by rw [mu_tmul, mu_tmul, mul_one, one_mul], FixedTensor.tmul_one_eq_one_tmul_iff s r⟩

/-- `μ` has degree one: it maps the part of degree `d` of `B_s` to the part of degree `d + 1`
of `R`. -/
theorem mu_mem_of_mem_piece {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ)
    [GradedRing 𝒜] {d : ℤ} {b : BottSamelsonBimodule s} (hb : b ∈ piece s 𝒜 d) :
    mu s b ∈ 𝒜 (d + 1) := by
  refine AddSubgroup.closure_induction (p := fun b _ => mu s b ∈ 𝒜 (d + 1)) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i, j, a, b, ha, hb, hij, rfl⟩
    rw [mu_smul, mu_op_smul, mu_cId, one_mul, ← hij]
    exact SetLike.mul_mem_graded ha hb
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha

end Mu

section Degree

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- Multiplying by an element of degree `e₀` put in a slot raises the degree by `e₀`. -/
theorem slot_mul_mem_piece {m : ℕ} (x : Fin m → ι) (k : Fin (m + 1)) {a : R} {e₀ d : ℤ}
    (ha : a ∈ 𝒜 e₀) {y : Expression s x} (hy : y ∈ Expression.piece s x 𝒜 d) :
    Expression.slot s x k a * y ∈ Expression.piece s x 𝒜 (d + e₀) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => Expression.slot s x k a * y ∈ Expression.piece s x 𝒜 (d + e₀)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, e, hr, he, rfl⟩
    refine AddSubgroup.subset_closure ⟨Function.update r k (a * r k),
      Function.update e k (e₀ + e k), fun j => ?_, ?_,
      SlotTensor.slotHom_mul_prod_slotHom s x k a r⟩
    · rcases eq_or_ne j k with rfl | hj
      · rw [Function.update_self, Function.update_self]
        exact SetLike.mul_mem_graded ha (hr j)
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hr j
    · rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
        add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ k), he]
      ring
  · rw [mul_zero]
    exact AddSubgroup.zero_mem _
  · intro y y' _ _ h h'
    rw [mul_add]
    exact AddSubgroup.add_mem _ h h'
  · intro y _ h
    rw [mul_neg]
    exact AddSubgroup.neg_mem _ h

variable (α : ι → R) [Invertible (2 : R)]

/-- Multiplying by `c_s` put in as `i`-th factor raises the degree by two, when `α` of the
`i`-th letter has degree two. -/
theorem factor_cRoot_mul_mem_piece {m : ℕ} (x : Fin m → ι) (i : Fin m)
    (h2 : (⅟2 : R) ∈ 𝒜 0) (hα : α (x i) ∈ 𝒜 2) {d : ℤ} {y : Expression s x}
    (hy : y ∈ Expression.piece s x 𝒜 d) :
    Expression.factor s x i (cRoot (s (x i)) (α (x i))) * y ∈ Expression.piece s x 𝒜 (d + 2) := by
  have hc : Expression.factor s x i (cRoot (s (x i)) (α (x i))) =
      Expression.slot s x i.castSucc (⅟2 * α (x i)) +
        Expression.slot s x i.castSucc ⅟2 * Expression.slot s x i.succ (α (x i)) :=
    SlotTensor.factorHom_half s x i (α (x i))
  rw [hc, add_mul, mul_assoc]
  refine AddSubgroup.add_mem _ ?_ ?_
  · have h := slot_mul_mem_piece s 𝒜 x i.castSucc (SetLike.mul_mem_graded h2 hα) hy
    rwa [zero_add] at h
  · have h := slot_mul_mem_piece s 𝒜 x i.castSucc h2
      (slot_mul_mem_piece s 𝒜 x i.succ hα hy)
    rwa [add_zero] at h

variable {s α} {m : ℕ} {x : Fin (m + 1) → ι} {i : Fin (m + 1)}
  {Br : Expression s x →ₗ[R] Expression s x}
  {φ : Expression s x →ₗ[R] Expression s (x ∘ i.succAbove)}
  {χ : Expression s (x ∘ i.succAbove) →ₗ[R] Expression s x}
  (h32 : ∀ r : R, r • cRoot (s (x i)) (α (x i)) = op r • cRoot (s (x i)) (α (x i)))
  (hcan : IsCanonicalMaps.ofRoots s α x i Br φ χ)

include h32 hcan

/-- `Br_i` has degree two: it is a map from `BS(x)` to `BS(x)(2)`. -/
theorem br_mem_piece (h2 : (⅟2 : R) ∈ 𝒜 0) (hα : α (x i) ∈ 𝒜 2) {d : ℤ}
    {y : Expression s x} (hy : y ∈ Expression.piece s x 𝒜 d) :
    Br y ∈ Expression.piece s x 𝒜 (d + 2) := by
  rw [br_apply h32 hcan]
  exact factor_cRoot_mul_mem_piece s 𝒜 α x i h2 hα hy

/-- `φ_i` has degree one: it is a map from `BS(x)` to `BS(x̂_i)(1)`. -/
theorem phi_mem_piece {d : ℤ} {y : Expression s x} (hy : y ∈ Expression.piece s x 𝒜 d) :
    φ y ∈ Expression.piece s (x ∘ i.succAbove) 𝒜 (d + 1) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => φ y ∈ Expression.piece s (x ∘ i.succAbove) 𝒜 (d + 1)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, e, hr, he, rfl⟩
    rw [phi_prod_slot h32 hcan]
    have h1 : ∏ k, Expression.slot s (x ∘ i.succAbove) k (r (i.succ.succAbove k)) ∈
        Expression.piece s (x ∘ i.succAbove) 𝒜 (∑ k, e (i.succ.succAbove k) - m) :=
      AddSubgroup.subset_closure ⟨fun k => r (i.succ.succAbove k),
        fun k => e (i.succ.succAbove k), fun k => hr _, by ring, rfl⟩
    have h3 := slot_mul_mem_piece s 𝒜 (x ∘ i.succAbove) i (hr i.succ) h1
    have hd : ∑ k, e (i.succ.succAbove k) - m + e i.succ = d + 1 := by
      rw [Fin.sum_univ_succAbove e i.succ] at he
      push_cast at he
      linarith
    rwa [hd] at h3
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]
    exact AddSubgroup.add_mem _ h h'
  · intro y _ h
    rw [map_neg]
    exact AddSubgroup.neg_mem _ h

/-- `χ_i` has degree one: it is a map from `BS(x̂_i)` to `BS(x)(1)`. -/
theorem chi_mem_piece (h2 : (⅟2 : R) ∈ 𝒜 0) (hα : α (x i) ∈ 𝒜 2) {d : ℤ}
    {y : Expression s (x ∘ i.succAbove)} (hy : y ∈ Expression.piece s (x ∘ i.succAbove) 𝒜 d) :
    χ y ∈ Expression.piece s x 𝒜 (d + 1) := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => χ y ∈ Expression.piece s x 𝒜 (d + 1)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, e, hr, he, rfl⟩
    rw [chi_prod_slot h32 hcan]
    have h1 : ∏ k, Expression.slot s x (i.succ.succAbove k) (r k) ∈
        Expression.piece s x 𝒜 (d - 1) := by
      refine AddSubgroup.subset_closure ⟨i.succ.insertNth (α := fun _ => R) 1 r,
        i.succ.insertNth (α := fun _ => ℤ) 0 e, ?_, ?_, ?_⟩
      · rw [Fin.forall_iff_succAbove i.succ]
        refine ⟨?_, fun k => ?_⟩
        · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          exact SetLike.GradedOne.one_mem
        · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact hr k
      · rw [Fin.sum_univ_succAbove _ i.succ, Fin.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove]
        rw [he]
        push_cast
        ring
      · rw [Fin.prod_univ_succAbove _ i.succ, Fin.insertNth_apply_same, map_one, one_mul]
        simp only [Fin.insertNth_apply_succAbove]
    have h3 := factor_cRoot_mul_mem_piece s 𝒜 α x i h2 hα h1
    have hd : d - 1 + 2 = d + 1 := by ring
    rwa [hd] at h3
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]
    exact AddSubgroup.add_mem _ h h'
  · intro y _ h
    rw [map_neg]
    exact AddSubgroup.neg_mem _ h

/-- The canonical maps have the degrees 2, 1 and 1. -/
theorem hasDegrees (h2 : (⅟2 : R) ∈ 𝒜 0) (hα : α (x i) ∈ 𝒜 2) :
    IsCanonicalMaps.HasDegrees s 𝒜 x i Br φ χ :=
  ⟨fun _ _ hy => br_mem_piece 𝒜 h32 hcan h2 hα hy,
    fun _ _ hy => phi_mem_piece 𝒜 h32 hcan hy,
    fun _ _ hy => chi_mem_piece 𝒜 h32 hcan h2 hα hy⟩

end Degree

section DegreeExists

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R) {σ : Type*} [SetLike σ R]
  [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The multiplication of all slots sends the piece of degree `d` of `BS(x)`, for `x` of `m`
letters, into the elements of degree `d + m` of `R`: the degrees of `R ⊗ ⋯ ⊗ R` are lowered by
the number of letters. -/
theorem mulAll_mem_of_mem_piece {m : ℕ} (x : Fin m → ι) {d : ℤ} {y : Expression s x}
    (hy : y ∈ Expression.piece s x 𝒜 d) : SlotTensor.mulAll s x y ∈ 𝒜 (d + m) :=
  SlotTensor.mulAll_mem s x 𝒜 hy

/-- In `BS(x)`, for `x` of `m` letters, the element `1 ⊗ ⋯ ⊗ 1` has degree `-m` and no other,
unless `R` is zero. -/
theorem one_mem_piece_iff [Nontrivial R] {m : ℕ} (x : Fin m → ι) (d : ℤ) :
    (1 : Expression s x) ∈ Expression.piece s x 𝒜 d ↔ d = -(m : ℤ) := by
  constructor
  · intro h
    have h1 : (1 : R) ∈ 𝒜 (d + m) := by
      have h2 := mulAll_mem_of_mem_piece s 𝒜 x h
      have e : SlotTensor.mulAll s x (1 : Expression s x) = 1 := map_one (SlotTensor.mulAll s x)
      rwa [e] at h2
    have := DirectSum.degree_eq_of_mem_mem 𝒜 h1 (SetLike.one_mem_graded 𝒜) one_ne_zero
    omega
  · rintro rfl
    refine AddSubgroup.subset_closure ⟨fun _ => 1, fun _ => 0, fun _ => SetLike.one_mem_graded 𝒜,
      ?_, ?_⟩
    · rw [Finset.sum_const_zero, neg_add_cancel]
    · exact (Finset.prod_eq_one fun k _ => map_one _).symm

variable (α : ι → R) [Invertible (2 : R)] {m : ℕ} (x : Fin (m + 1) → ι) (i : Fin (m + 1))

/-- When relation (3.2) holds for the `i`-th letter, `½` has degree `0` and the element `α` of
the letter has degree `2`, the canonical maps exist and have the degrees 2, 1 and 1. -/
theorem exists_isCanonicalMaps_hasDegrees
    (h32 : ∀ r : R, r • cRoot (s (x i)) (α (x i)) = op r • cRoot (s (x i)) (α (x i)))
    (h2 : (⅟2 : R) ∈ 𝒜 0) (hα : α (x i) ∈ 𝒜 2) :
    ∃ Br φ χ, IsCanonicalMaps.ofRoots s α x i Br φ χ ∧
      IsCanonicalMaps.HasDegrees s 𝒜 x i Br φ χ := by
  obtain ⟨Br, φ, χ, hcan, _⟩ := exists_isCanonicalMaps s α x i h32
  exact ⟨Br, φ, χ, hcan, hasDegrees 𝒜 h32 hcan h2 hα⟩

end DegreeExists

section Source

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R) (α : ι → R) [Invertible (2 : R)]
  {m : ℕ}

/-- The canonical maps of the `i`-th letter exist when that letter acts as a reflection with
root `α`: an involution sending `α` to `-α`, with `α` regular and dividing every `r - s r`. -/
theorem exists_isCanonicalMaps_of_reflection (x : Fin (m + 1) → ι) (i : Fin (m + 1))
    (hs : ∀ r, s (x i) (s (x i) r) = r) (hα : s (x i) (α (x i)) = -α (x i))
    (hreg : ∀ r, α (x i) * r = 0 → r = 0) (hdiv : ∀ r, α (x i) ∣ r - s (x i) r) :
    ∃ Br φ χ, IsCanonicalMaps.ofRoots s α x i Br φ χ := by
  obtain ⟨Br, φ, χ, h, -⟩ := exists_isCanonicalMaps s α x i fun r => by
    have h := FixedTensor.tmul_one_mul_half hs hα hreg hdiv r
    rw [← FixedTensor.smul_eq_tmul_one_mul] at h
    exact h
  exact ⟨Br, φ, χ, h⟩

omit [Invertible (2 : R)] in
/-- The bimodule of the empty expression is `R`, through slot `0`. -/
theorem slot_bijective_of_isEmpty (x : Fin 0 → ι) : Function.Bijective (Expression.slot s x 0) :=
  SlotTensor.slotHom_bijective_of_isEmpty s x

omit [Invertible (2 : R)] in
/-- The bimodule of an expression of one letter is the Bott–Samelson bimodule `B_s` of that
letter. -/
theorem factor_bijective_of_one (x : Fin 1 → ι) : Function.Bijective (Expression.factor s x 0) :=
  SlotTensor.factorHom_bijective_of_one s x

/-- An expression `x` of one letter `s`: `BS(x)` is the bimodule `B_s` of the letter, the
bimodule of the empty expression is `R`, and under these two identifications `φ_0` is the
multiplication map `μ` from `B_s` to `R`. -/
theorem phi_eq_mu_of_one_letter {x : Fin 1 → ι} {Br : Expression s x →ₗ[R] Expression s x}
    {φ : Expression s x →ₗ[R] Expression s (x ∘ (0 : Fin 1).succAbove)}
    {χ : Expression s (x ∘ (0 : Fin 1).succAbove) →ₗ[R] Expression s x}
    (hcan : IsCanonicalMaps.ofRoots s α x 0 Br φ χ) :
    Function.Bijective (Expression.factor s x 0) ∧
      Function.Bijective (Expression.slot s (x ∘ (0 : Fin 1).succAbove) 0) ∧
      ∀ b, φ (Expression.factor s x 0 b) =
        Expression.slot s (x ∘ (0 : Fin 1).succAbove) 0 (mu (s (x 0)) b) :=
  ⟨factor_bijective_of_one s x, slot_bijective_of_isEmpty s _, phi_factor hcan⟩

/-- `c_s` is `1` when `α` is `1`. -/
theorem cRoot_one (t : R →+* R) : cRoot t 1 = 1 := by
  change ⅟(2 : R) • (((1 : R) ⊗ₜ[RingHom.eqLocus t (RingHom.id R)] (1 : R)) +
    (1 : R) ⊗ₜ[RingHom.eqLocus t (RingHom.id R)] (1 : R)) =
      (1 : R) ⊗ₜ[RingHom.eqLocus t (RingHom.id R)] (1 : R)
  rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- When `α` of the first letter is `1`, which the first letter fixes, so that it is no root
unless the letter acts trivially, the canonical maps of the first letter of an expression of at
least two letters do not exist: `c_s` would be `1`, and `χ` would not be linear. -/
theorem not_exists_isCanonicalMaps_of_one (x : Fin (m + 2) → ι) (hα : α (x 0) = 1) {r : R}
    (hr : s (x 0) r ≠ r) : ¬ ∃ Br φ χ, IsCanonicalMaps.ofRoots s α x 0 Br φ χ := by
  rintro ⟨Br, φ, χ, -, -, hχ⟩
  have hc : Expression.factor s x 0 (cRoot (s (x 0)) (α (x 0))) = 1 := by
    rw [hα, cRoot_one, map_one]
  have e3 : ∀ b : ∀ j : Fin (m + 1), BottSamelsonBimodule (s (x ((0 : Fin (m + 2)).succAbove j))),
      Expression.tensor s x ((0 : Fin (m + 2)).insertNth
        (α := fun j => BottSamelsonBimodule (s (x j))) (cRoot (s (x 0)) (α (x 0))) b) =
        ∏ j, Expression.factor s x ((0 : Fin (m + 2)).succAbove j) (b j) := fun b => by
    have h' : Expression.tensor s x ((0 : Fin (m + 2)).insertNth
        (α := fun j => BottSamelsonBimodule (s (x j))) (cRoot (s (x 0)) (α (x 0))) b) =
        Expression.factor s x 0 (cRoot (s (x 0)) (α (x 0))) *
          ∏ j, Expression.factor s x ((0 : Fin (m + 2)).succAbove j) (b j) :=
      SlotTensor.prod_factorHom_insertNth s x 0 _ b
    rw [h', hc, one_mul]
  have h1 : χ 1 = 1 := by
    have h := hχ fun _ => 1
    have e1 : Expression.tensor s (x ∘ (0 : Fin (m + 2)).succAbove) (fun _ => 1) = 1 := by
      rw [tensor_eq_prod]
      exact Finset.prod_eq_one fun j _ => map_one _
    rw [e1, e3] at h
    exact h.trans (Finset.prod_eq_one fun j _ => map_one _)
  let b : ∀ j : Fin (m + 1), BottSamelsonBimodule (s (x ((0 : Fin (m + 2)).succAbove j))) :=
    fun j => (if j = 0 then r else 1) ⊗ₜ[RingHom.eqLocus
      (s (x ((0 : Fin (m + 2)).succAbove j))) (RingHom.id R)] (1 : R)
  have e2 : Expression.tensor s (x ∘ (0 : Fin (m + 2)).succAbove) b =
      r • (1 : Expression s (x ∘ (0 : Fin (m + 2)).succAbove)) :=
    (SlotTensor.prod_factorHom_ite s (x ∘ (0 : Fin (m + 2)).succAbove) id 0 r).trans
      ((mul_one (Expression.slot s (x ∘ (0 : Fin (m + 2)).succAbove) 0 r)).symm.trans
        (smul_eq_slot_zero_mul s _ r 1).symm)
  have h4 : χ (Expression.tensor s (x ∘ (0 : Fin (m + 2)).succAbove) b) =
      r • (1 : Expression s x) :=
    (congrArg χ e2).trans ((map_smul χ r 1).trans (congrArg (r • ·) h1))
  have h5 : r • (1 : Expression s x) =
      ∏ j, Expression.factor s x ((0 : Fin (m + 2)).succAbove j) (b j) :=
    h4.symm.trans ((hχ b).trans (e3 b))
  have h3 : Expression.slot s x (0 : Fin (m + 2)).castSucc r =
      Expression.slot s x (0 : Fin (m + 2)).succ r :=
    ((mul_one (Expression.slot s x 0 r)).symm.trans (smul_eq_slot_zero_mul s x r 1).symm).trans
      (h5.trans (SlotTensor.prod_factorHom_ite s x (0 : Fin (m + 2)).succAbove 0 r))
  exact hr ((slot_castSucc_eq_slot_succ_iff s x 0 r).mp h3)

/-- An instance of `not_exists_isCanonicalMaps_of_one`: for the swap of the two factors of
`ℚ × ℚ` and `α = 1`, the canonical maps of the first of two letters do not exist. -/
theorem not_exists_isCanonicalMaps_swap [Invertible (2 : ℚ × ℚ)] :
    ¬ ∃ Br φ χ, IsCanonicalMaps.ofRoots
      (fun _ : Unit => (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom) (fun _ => 1)
      (fun _ : Fin 2 => ()) 0 Br φ χ :=
  not_exists_isCanonicalMaps_of_one _ _ (fun _ : Fin 2 => ()) rfl (r := (1, 0)) (by
    intro h
    have h1 := congrArg Prod.fst h
    simp at h1)

/-- For the swap of the two factors of `ℚ × ℚ`, a reflection with root `(1, -1)`, the canonical
maps of every letter of every expression exist. -/
theorem exists_isCanonicalMaps_swap [Invertible (2 : ℚ × ℚ)] (x : Fin (m + 1) → Unit)
    (i : Fin (m + 1)) :
    ∃ Br φ χ, IsCanonicalMaps.ofRoots
      (fun _ : Unit => (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom) (fun _ => (1, -1))
      x i Br φ χ :=
  exists_isCanonicalMaps_of_reflection _ _ x i (fun r => rfl) rfl
    (fun r h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      exact Prod.ext h1 h2)
    (fun r => ⟨(r.1 - r.2, r.1 - r.2), by
      apply Prod.ext
      · simp
      · simp⟩)

end Source

section Polynomial

open MvPolynomial

variable {ι σ k : Type*} [Fintype σ] [CommRing k] [IsDomain k]
  [Invertible (2 : MvPolynomial σ k)] {m : ℕ}

/-- The source's case: for the polynomial functions on `k^σ` and a family of reflections with
roots `α_j = ∑ a_j l x_l` and coroots `c_j`, the canonical maps of every letter of every
expression exist. -/
theorem reflection_exists_isCanonicalMaps (a c : ι → σ → k) (h : ∀ j, ∑ l, a j l * c j l = 2)
    (x : Fin (m + 1) → ι) (i : Fin (m + 1)) :
    ∃ Br φ χ, IsCanonicalMaps.ofRoots (fun j => (PolynomialReflection.hom (a j) (c j)).toRingHom)
      (fun j => PolynomialReflection.root (a j)) x i Br φ χ :=
  exists_isCanonicalMaps_of_reflection
    (fun j => (PolynomialReflection.hom (a j) (c j)).toRingHom)
    (fun j => PolynomialReflection.root (a j)) x i (PolynomialReflection.hom_hom (h (x i)))
    (PolynomialReflection.hom_root (h (x i)))
    (PolynomialReflection.root_mul_eq_zero (h (x i))
      (PolynomialReflection.two_ne_zero_of_invertible (σ := σ)))
    PolynomialReflection.root_dvd

end Polynomial

section Realization

open Module

attribute [local instance] invertibleTwo

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [Field k] [Invertible (2 : k)]
  [AddCommGroup h] [Module k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) {m : ℕ} (x : Fin (m + 1) → B)
  (i : Fin (m + 1))

/-- Relation (3.2) for a simple reflection `s` of a realization: `r · c_s = c_s · r`. -/
theorem smul_cSimple (s : B) (r : SymmetricAlgebra k (Dual k h)) :
    r • cSimple P cs s = op r • cSimple P cs s := by
  have h1 := FixedTensor.tmul_one_mul_half (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) r
  rw [← FixedTensor.smul_eq_tmul_one_mul] at h1
  exact h1

/-- The canonical maps of every letter of every expression exist: `Br_i` is multiplication by
`c_s` put in as `i`-th factor, `φ_i` is a ring map onto `BS(x̂_i)` that moves the slots after
`i` down by one, `Br_i = χ_i ∘ φ_i` (relation (3) of the source), and `φ_i ∘ χ_i` is
multiplication by the root of the `i`-th letter. -/
theorem exists_isCanonicalMaps_simple :
    ∃ Br φ χ, IsCanonicalMaps P cs x i Br φ χ ∧
      (∀ y, Br y = Expression.factor (simpleReflection P cs) x i (cSimple P cs (x i)) * y) ∧
      (∀ l r, φ (Expression.slot (simpleReflection P cs) x l r) =
        Expression.slot (simpleReflection P cs) (x ∘ i.succAbove) (i.predAbove l) r) ∧
      (∀ y y', φ (y * y') = φ y * φ y') ∧ Function.Surjective φ ∧ χ ∘ₗ φ = Br ∧
      ∀ y, φ (χ y) =
        Expression.slot (simpleReflection P cs) (x ∘ i.succAbove) i (simpleRoot P (x i)) * y := by
  have h32 := smul_cSimple P cs (x i)
  obtain ⟨Br, φ, χ, hcan, hBr, hφ, hmul, hχφ, hsurj, _⟩ :=
    exists_isCanonicalMaps (simpleReflection P cs) (simpleRoot P) x i h32
  exact ⟨Br, φ, χ, ⟨hcan, hasDegrees (SymmetricAlgebra.doubledIntGrading k (Dual k h)) h32 hcan
      (FixedTensor.invOf_two_mem _) (simpleRoot_mem P (x i))⟩,
    hBr, hφ, hmul, hsurj, LinearMap.ext hχφ, phi_chi h32 hcan⟩

variable {P cs x i}
  {Br : Expression (simpleReflection P cs) x →ₗ[SymmetricAlgebra k (Dual k h)]
    Expression (simpleReflection P cs) x}
  {φ : Expression (simpleReflection P cs) x →ₗ[SymmetricAlgebra k (Dual k h)]
    Expression (simpleReflection P cs) (x ∘ i.succAbove)}
  {χ : Expression (simpleReflection P cs) (x ∘ i.succAbove) →ₗ[SymmetricAlgebra k (Dual k h)]
    Expression (simpleReflection P cs) x}

/-- The canonical maps of a letter are unique. -/
theorem isCanonicalMaps_simple_unique
    {Br' : Expression (simpleReflection P cs) x →ₗ[SymmetricAlgebra k (Dual k h)]
      Expression (simpleReflection P cs) x}
    {φ' : Expression (simpleReflection P cs) x →ₗ[SymmetricAlgebra k (Dual k h)]
      Expression (simpleReflection P cs) (x ∘ i.succAbove)}
    {χ' : Expression (simpleReflection P cs) (x ∘ i.succAbove) →ₗ[SymmetricAlgebra k (Dual k h)]
      Expression (simpleReflection P cs) x}
    (hcan : IsCanonicalMaps P cs x i Br φ χ) (hcan' : IsCanonicalMaps P cs x i Br' φ' χ') :
    Br = Br' ∧ φ = φ' ∧ χ = χ' :=
  isCanonicalMaps_unique hcan.1 hcan'.1

/-- Relation (3) of the source: `Br_i = χ_i ∘ φ_i`. -/
theorem chi_comp_phi_simple (hcan : IsCanonicalMaps P cs x i Br φ χ) : χ ∘ₗ φ = Br :=
  chi_comp_phi (smul_cSimple P cs (x i)) hcan.1

/-- `φ_i` replaces the `i`-th factor by its image under `μ`, put in slot `i`. -/
theorem phi_factor_simple (hcan : IsCanonicalMaps P cs x i Br φ χ)
    (b : BottSamelsonBimodule (simpleReflection P cs (x i))) :
    φ (Expression.factor (simpleReflection P cs) x i b) =
      Expression.slot (simpleReflection P cs) (x ∘ i.succAbove) i
        (mu (simpleReflection P cs (x i)) b) :=
  phi_factor hcan.1 b

/-- `φ_i` sends `f ⊗ g`, put in as `i`-th factor, to the product `f g` in slot `i`. -/
theorem phi_factor_tmul_simple (hcan : IsCanonicalMaps P cs x i Br φ χ)
    (f g : SymmetricAlgebra k (Dual k h)) :
    φ (Expression.factor (simpleReflection P cs) x i (f ⊗ₜ g)) =
      Expression.slot (simpleReflection P cs) (x ∘ i.succAbove) i (f * g) :=
  (phi_factor_simple hcan _).trans (congrArg _ (mu_tmul _ f g))

/-- `φ_i` is not injective. The reflection of the `i`-th letter sends its root to the negative,
so `BS(x)` tells the root in slot `i` from the root in slot `i + 1`; `φ_i` sends both to the root
in slot `i`. -/
theorem not_injective_phi_simple (hcan : IsCanonicalMaps P cs x i Br φ χ) :
    simpleReflection P cs (x i) (simpleRoot P (x i)) = -simpleRoot P (x i) ∧
      Expression.slot (simpleReflection P cs) x i.castSucc (simpleRoot P (x i)) ≠
        Expression.slot (simpleReflection P cs) x i.succ (simpleRoot P (x i)) ∧
      ¬ Function.Injective φ := by
  have hne : Expression.slot (simpleReflection P cs) x i.castSucc (simpleRoot P (x i)) ≠
      Expression.slot (simpleReflection P cs) x i.succ (simpleRoot P (x i)) := fun h0 =>
    simpleReflection_simpleRoot_ne P cs (x i)
      ((slot_castSucc_eq_slot_succ_iff (simpleReflection P cs) x i _).mp h0)
  refine ⟨simpleReflection_simpleRoot P cs (x i), hne, fun hinj => hne (hinj ?_)⟩
  have h32 := smul_cSimple P cs (x i)
  rw [phi_slot h32 hcan.1, phi_slot h32 hcan.1, Fin.predAbove_castSucc_self,
    Fin.predAbove_succ_self]

/-- `χ_i` sends `1` to `c_s` put in as `i`-th factor, an element of degree `1 - m` of `BS(x)`
for `x` of `m + 1` letters, as `1` has degree `-m` in `BS(x̂_i)`, and of no other degree. -/
theorem chi_one_simple (hcan : IsCanonicalMaps P cs x i Br φ χ) (d : ℤ) :
    χ 1 = Expression.factor (simpleReflection P cs) x i (cSimple P cs (x i)) ∧
      (χ 1 ∈ Expression.piece (simpleReflection P cs) x
        (SymmetricAlgebra.doubledIntGrading k (Dual k h)) d ↔ d = -(m : ℤ) + 1) := by
  have h1 : χ 1 = Expression.factor (simpleReflection P cs) x i (cSimple P cs (x i)) :=
    chi_one hcan.1
  refine ⟨h1, fun hd => ?_, ?_⟩
  · have h2 := mulAll_mem_of_mem_piece (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) x hd
    have h3 : SlotTensor.mulAll (simpleReflection P cs) x (χ 1) = simpleRoot P (x i) := by
      rw [h1]
      exact (SlotTensor.mulAll_factorHom _ x i _).trans FixedTensor.mulHom_half
    rw [h3] at h2
    have h4 := DirectSum.degree_eq_of_mem_mem _ h2 (simpleRoot_mem P (x i))
      (simpleRoot_ne_zero P (x i))
    push_cast at h4
    omega
  · rintro rfl
    exact hcan.2.2.2 _ _ ((one_mem_piece_iff (simpleReflection P cs)
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) (x ∘ i.succAbove) _).mpr rfl)

/-- The zero map is not `χ_i`. -/
theorem not_isCanonicalMaps_simple_zero : ¬ IsCanonicalMaps P cs x i Br φ 0 := fun hcan =>
  not_isCanonicalMaps_zero (simpleRoot_ne_zero P (x i)) hcan.1

/-- The identity is not `Br_i`. -/
theorem not_isCanonicalMaps_simple_id : ¬ IsCanonicalMaps P cs x i LinearMap.id φ χ := by
  intro hcan
  refine not_isCanonicalMaps_id (fun h1 => ?_) hcan.1
  have h2 : simpleRoot P (x i) ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) 0 := by
    rw [h1]
    exact SetLike.one_mem_graded _
  exact absurd (DirectSum.degree_eq_of_mem_mem _ h2 (simpleRoot_mem P (x i))
    (simpleRoot_ne_zero P (x i))) (by decide)

end Realization

section Example

open CoxeterMatrix.Realization.Sanity

/-- The source's case in rank one: for Soergel's realization of `A₁` on the real line and the
expression of one letter, the canonical maps exist. -/
theorem a1_real :
    (a1 ℝ).IsSoergelGeometric ∧
      ∃ Br φ χ, IsCanonicalMaps (a1 ℝ) csA1 (fun _ : Fin 1 => (0 : Fin 1)) 0 Br φ χ := by
  obtain ⟨Br, φ, χ, hcan, _⟩ :=
    exists_isCanonicalMaps_simple (a1 ℝ) csA1 (fun _ : Fin 1 => (0 : Fin 1)) 0
  exact ⟨isSoergelGeometric_a1, Br, φ, χ, hcan⟩

end Example

end ExpressionSanity

end BottSamelsonBimodule
