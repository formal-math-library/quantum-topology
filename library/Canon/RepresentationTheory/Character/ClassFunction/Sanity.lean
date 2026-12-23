import Canon.RepresentationTheory.Character.ClassFunction
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.TensorProduct.Pi

open scoped TensorProduct InnerProductSpace Quaternion
open Representation InnerProductSpace

namespace ClassFunctionSanity

/-- The character of a finite-dimensional representation is a class function.
Catalogue: ht-def-class-function. -/
theorem character_mem_classFunctions {G k V : Type*} [Group G] [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    ρ.character ∈ classFunctions G k := by
  show ∀ g h : G, ρ.character (h * g * h⁻¹) = ρ.character g
  exact fun g h => ρ.char_conj g h

/-- On an abelian group every function is a class function.
Catalogue: ht-def-class-function. -/
theorem classFunctions_eq_top (G k : Type*) [CommGroup G] [CommSemiring k] :
    classFunctions G k = ⊤ := by
  refine eq_top_iff.2 fun χ _ => ?_
  show ∀ g h : G, χ (h * g * h⁻¹) = χ g
  intro g h
  rw [mul_comm h g, mul_inv_cancel_right]

/-- The indicator function of the transposition `(0 1)` in `Σ₃` is not a class function.
Catalogue: ht-def-class-function. -/
theorem swap_indicator_not_mem_classFunctions :
    (fun g : Equiv.Perm (Fin 3) => if g = Equiv.swap 0 1 then (1 : ℚ) else 0) ∉
      classFunctions (Equiv.Perm (Fin 3)) ℚ := by
  intro h
  have h' : ∀ g k : Equiv.Perm (Fin 3), (if k * g * k⁻¹ = Equiv.swap 0 1 then (1 : ℚ) else 0) =
      if g = Equiv.swap 0 1 then 1 else 0 := h
  have := h' (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [if_pos rfl, if_neg (by decide)] at this
  exact zero_ne_one this

/-- A nonzero representation in which every nonzero vector generates everything is
irreducible. -/
theorem isIrreducible_of_span {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] (ρ : Representation ℝ G V)
    (h : ∀ v : V, v ≠ 0 → ∀ w : V, w ∈ Submodule.span ℝ (Set.range fun g => ρ g v)) :
    ρ.IsIrreducible := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => hv₀ ?_⟩, eq_bot_or_eq_top := fun s => ?_ }
  · have hm : v₀ ∈ (⊤ : Subrepresentation ρ) := (Submodule.mem_top : v₀ ∈ (⊤ : Submodule ℝ V))
    rw [← hbt] at hm
    exact (Submodule.mem_bot ℝ).1 (hm : v₀ ∈ (⊥ : Submodule ℝ V))
  · by_cases hs : ∀ x ∈ s, x = 0
    · left
      refine SetLike.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rw [hs x hx]
        exact (⊥ : Subrepresentation ρ).toSubmodule.zero_mem
      · rw [(Submodule.mem_bot ℝ).1 (hx : x ∈ (⊥ : Submodule ℝ V))]
        exact s.toSubmodule.zero_mem
    · right
      push Not at hs
      obtain ⟨v, hv, hv0⟩ := hs
      refine SetLike.ext fun w => ⟨fun _ => (Submodule.mem_top : w ∈ (⊤ : Submodule ℝ V)),
        fun _ => ?_⟩
      exact Submodule.span_le.2 (Set.range_subset_iff.2 fun g => s.apply_mem_toSubmodule g hv)
        (h v hv0 w)

/-- If every intertwining endomorphism of a representation on a field `K` is multiplication by
its value at `1`, and every value occurs, the intertwining endomorphisms form the algebra `K`. -/
theorem nonempty_intertwiningEnd_algEquiv {G K : Type*} [Group G] [Field K] [Algebra ℝ K]
    (ρ : Representation ℝ G K) (key : ∀ (f : IntertwiningMap ρ ρ) (x : K), f x = x * f 1)
    (surj : ∀ z : K, ∃ f : IntertwiningMap ρ ρ, f 1 = z) :
    Nonempty (IntertwiningMap ρ ρ ≃ₐ[ℝ] K) := by
  let ψ : IntertwiningMap ρ ρ →ₐ[ℝ] K :=
    { toFun := fun f => f 1
      map_one' := rfl
      map_mul' := fun f g => by
        show f (g 1) = f 1 * g 1
        rw [key f (g 1), mul_comm]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by
        show (algebraMap ℝ (IntertwiningMap ρ ρ) r) 1 = algebraMap ℝ K r
        simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨AlgEquiv.ofBijective ψ ⟨fun f g hfg => ?_, fun z => ?_⟩⟩
  · change f 1 = g 1 at hfg
    exact IntertwiningMap.ext (LinearMap.ext fun x => by
      show f x = g x
      rw [key f x, key g x, hfg])
  · obtain ⟨f, hf⟩ := surj z
    exact ⟨f, hf⟩

/-- The trivial one-dimensional real representation is of real type, and of no other type.
Catalogue: ht-def-real-complex-and-quaternionic-type-of-an-irreducible-represe. -/
theorem trivial_hasFrobeniusSchurType_iff (G : Type) [Group G] (t : FrobeniusSchurType) :
    (Representation.trivial ℝ G ℝ).HasFrobeniusSchurType t ↔ t = .real := by
  have hirr : (Representation.trivial ℝ G ℝ).IsIrreducible :=
    isIrreducible_of_span _ fun v hv w => by
      have hw : (w / v) • Representation.trivial ℝ G ℝ 1 v = w := by
        simp [div_mul_cancel₀ w hv]
      rw [← hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  obtain ⟨e⟩ := nonempty_intertwiningEnd_algEquiv (Representation.trivial ℝ G ℝ)
    (fun f x => by simpa using map_smul f.toLinearMap x (1 : ℝ))
    (fun z => ⟨algebraMap ℝ _ z, by simp⟩)
  cases t with
  | real => exact ⟨fun _ => rfl, fun _ => ⟨hirr, ⟨e⟩⟩⟩
  | complex =>
    constructor
    · rintro ⟨_, ⟨f⟩⟩
      have := (e.symm.trans f).toLinearEquiv.finrank_eq
      simp [Complex.finrank_real_complex] at this
    · intro h
      cases h
  | quaternionic =>
    constructor
    · rintro ⟨_, ⟨f⟩⟩
      have := (e.symm.trans f).toLinearEquiv.finrank_eq
      simp [Quaternion.finrank_eq_four] at this
    · intro h
      cases h

/-- `ℂˣ` acting on `ℂ ≅ ℝ²` by multiplication, as a real representation. -/
noncomputable def unitsMul : Representation ℝ ℂˣ ℂ where
  toFun u := LinearMap.mulLeft ℝ (u : ℂ)
  map_one' := LinearMap.ext fun z => by simp
  map_mul' u v := LinearMap.ext fun z => by simp

/-- The action of `unitsMul` is multiplication. -/
theorem unitsMul_apply (u : ℂˣ) (z : ℂ) : unitsMul u z = u * z := rfl

/-- `ℂ` with `ℂˣ` acting by multiplication is an irreducible real representation of complex type.
Catalogue: ht-def-real-complex-and-quaternionic-type-of-an-irreducible-represe. -/
theorem unitsMul_hasFrobeniusSchurType_complex :
    unitsMul.HasFrobeniusSchurType .complex := by
  refine ⟨isIrreducible_of_span _ fun v hv w => ?_, nonempty_intertwiningEnd_algEquiv _
    (fun f x => ?_) (fun z => ?_)⟩
  · by_cases hw : w = 0
    · rw [hw]
      exact Submodule.zero_mem _
    · have hu : unitsMul (Units.mk0 (w / v) (div_ne_zero hw hv)) v = w := by
        simp [unitsMul_apply, div_mul_cancel₀ w hv]
      rw [← hu]
      exact Submodule.subset_span ⟨_, rfl⟩
  · by_cases hx : x = 0
    · simp [hx]
    · have := LinearMap.congr_fun (f.isIntertwining' (Units.mk0 x hx)) 1
      simpa [unitsMul_apply] using this
  · exact ⟨⟨LinearMap.mulLeft ℝ z, fun u => LinearMap.ext fun y => by
      simp [unitsMul_apply, mul_left_comm]⟩, by simp⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On pure tensors, `[q ⊗ v, r ⊗ w] = ⟨v, w⟩ q r̄`.
Catalogue: ht-def-quaternionic-extension-of-scalars-and-induced-sesquilinear-f. -/
theorem quaternionicForm_tmul_tmul (q r : ℍ[ℝ]) (v w : V) :
    quaternionicForm V (q ⊗ₜ v) (r ⊗ₜ w) = ⟪v, w⟫_ℝ • (q * star r) := by
  simp [quaternionicForm]

/-- The defining property `[1 ⊗ v, 1 ⊗ w] = ⟨v, w⟩`.
Catalogue: ht-def-quaternionic-extension-of-scalars-and-induced-sesquilinear-f. -/
theorem quaternionicForm_one_tmul_one_tmul (v w : V) :
    quaternionicForm V ((1 : ℍ[ℝ]) ⊗ₜ v) ((1 : ℍ[ℝ]) ⊗ₜ w) = (⟪v, w⟫_ℝ : ℍ[ℝ]) := by
  rw [quaternionicForm_tmul_tmul, star_one, mul_one]
  ext <;> simp

/-- The form is `ℍ`-linear in the first variable: `[q x, y] = q [x, y]`.
Catalogue: ht-def-quaternionic-extension-of-scalars-and-induced-sesquilinear-f. -/
theorem quaternionicForm_smul_left (q : ℍ[ℝ]) (x y : ℍ[ℝ] ⊗[ℝ] V) :
    quaternionicForm V (q • x) y = q * quaternionicForm V x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | tmul r v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, mul_add]
    | tmul s w =>
      rw [quaternionicForm_tmul_tmul, quaternionicForm_tmul_tmul, mul_smul_comm, mul_assoc]

/-- The form is Hermitian: `[y, x]` is the quaternionic conjugate of `[x, y]`.
Catalogue: ht-def-quaternionic-extension-of-scalars-and-induced-sesquilinear-f. -/
theorem quaternionicForm_swap (x y : ℍ[ℝ] ⊗[ℝ] V) :
    quaternionicForm V y x = star (quaternionicForm V x y) := by
  induction x using TensorProduct.induction_on with
  | zero => ext <;> simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
    ext <;> simp <;> ring
  | tmul q v =>
    induction y using TensorProduct.induction_on with
    | zero => ext <;> simp
    | add y₁ y₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, map_add, h₁, h₂]
      ext <;> simp <;> ring
    | tmul r w =>
      rw [quaternionicForm_tmul_tmul, quaternionicForm_tmul_tmul, real_inner_comm v w]
      ext <;> simp

variable (V) in
/-- Multiplication by a nonzero real scalar, as an `ℍ`-linear automorphism of `ℍ ⊗_ℝ V`. -/
noncomputable def quaternionScalar (c : ℝ) (hc : c ≠ 0) :
    (ℍ[ℝ] ⊗[ℝ] V) ≃ₗ[ℍ[ℝ]] (ℍ[ℝ] ⊗[ℝ] V) where
  toFun x := (c : ℍ[ℝ]) • x
  invFun x := ((c⁻¹ : ℝ) : ℍ[ℝ]) • x
  map_add' x y := smul_add _ x y
  map_smul' q x := by
    rw [RingHom.id_apply, smul_smul, smul_smul, Quaternion.coe_commutes]
  left_inv x := by
    simp only [smul_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ hc, Quaternion.coe_one, one_smul]
  right_inv x := by
    simp only [smul_smul, ← Quaternion.coe_mul, mul_inv_cancel₀ hc, Quaternion.coe_one, one_smul]

/-- Non-instance: for `V ≠ 0`, the `ℍ`-linear automorphism `x ↦ 2x` is not in `Sp(V)`.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem quaternionScalar_two_not_mem (v : V) (hv : v ≠ 0) :
    quaternionScalar V 2 two_ne_zero ∉ compactSymplecticGroup V := by
  intro hA
  have h := hA ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v) ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v)
  change quaternionicForm V (((2 : ℝ) : ℍ[ℝ]) • ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v))
    (((2 : ℝ) : ℍ[ℝ]) • ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v)) =
      quaternionicForm V ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v) ((1 : ℍ[ℝ]) ⊗ₜ[ℝ] v) at h
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, quaternionicForm_tmul_tmul,
    quaternionicForm_tmul_tmul, Quaternion.star_coe, star_one, mul_one,
    ← Quaternion.coe_mul] at h
  have h2 : ⟪v, v⟫_ℝ * (2 * 2) = ⟪v, v⟫_ℝ * 1 := congrArg (fun a : ℍ[ℝ] => a.re) h
  have h0 : ⟪v, v⟫_ℝ = 0 := by linarith
  exact inner_self_ne_zero.2 hv h0

/-- Every orthogonal transformation `e` of `V` gives the element `id_ℍ ⊗ e` of `Sp(V)`.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem orthogonal_mem_compactSymplecticGroup (e : V ≃ₗᵢ[ℝ] V) :
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℍ[ℝ] ℍ[ℝ]) e.toLinearEquiv ∈
      compactSymplecticGroup V := by
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul q v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul r w =>
      simp only [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
        quaternionicForm_tmul_tmul, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.inner_map_map]

section SymplecticOrthogonalSpace

open scoped Matrix
open OrthogonalSpace MonoidValuedOrthogonalSpace

/-- `ℍ ⊗_ℝ ℝⁿ ≅ ℍⁿ`, `q ⊗ v ↦ (vᵢ q)ᵢ`, over `ℝ`. -/
noncomputable def quaternionCoordReal (n : ℕ) :
    (ℍ[ℝ] ⊗[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin n → ℍ[ℝ]) :=
  (TensorProduct.congr (LinearEquiv.refl ℝ ℍ[ℝ]) (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).trans
    (TensorProduct.piScalarRight ℝ ℝ ℍ[ℝ] (Fin n))

theorem quaternionCoordReal_tmul (n : ℕ) (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin n)) :
    quaternionCoordReal n (q ⊗ₜ v) = fun i => v i • q := by
  ext i <;> simp [quaternionCoordReal]

/-- `ℍ ⊗_ℝ ℝⁿ ≅ ℍⁿ` as left `ℍ`-modules, `q ⊗ v ↦ (vᵢ q)ᵢ`. -/
noncomputable def quaternionCoord (n : ℕ) :
    (ℍ[ℝ] ⊗[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗ[ℍ[ℝ]] (Fin n → ℍ[ℝ]) :=
  { quaternionCoordReal n with
    map_smul' := fun q x => by
      change quaternionCoordReal n (q • x) = q • quaternionCoordReal n x
      induction x using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
      | tmul r v =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, quaternionCoordReal_tmul,
          quaternionCoordReal_tmul]
        ext i : 1
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul_comm] }

theorem quaternionCoord_tmul (n : ℕ) (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    quaternionCoord n (q ⊗ₜ v) i = v i • q :=
  congrFun (quaternionCoordReal_tmul n q v) i

/-- In coordinates, `[x, y] = ∑ᵢ xᵢ ȳᵢ`. -/
theorem quaternionicForm_eq_dotProduct (n : ℕ) (x y : ℍ[ℝ] ⊗[ℝ] EuclideanSpace ℝ (Fin n)) :
    quaternionicForm _ x y = quaternionCoord n x ⬝ᵥ star (quaternionCoord n y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_dotProduct]
  | tmul q v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, star_add, dotProduct_add]
    | tmul r w =>
      rw [quaternionicForm_tmul_tmul]
      simp only [dotProduct, Pi.star_apply, quaternionCoord_tmul, PiLp.inner_apply,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Quaternion.star_smul, smul_smul, mul_comm]

/-- `(u M) · (w M)* = (u M Mᴴ) · w*` for quaternionic vectors and matrices. -/
theorem vecMul_dotProduct_star_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (u w : Fin n → ℍ[ℝ]) :
    (u ᵥ* M) ⬝ᵥ star (w ᵥ* M) = (u ᵥ* (M * Mᴴ)) ⬝ᵥ star w := by
  rw [Matrix.star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

/-- The action `x ↦ x Aᴴ` of a unitary quaternionic matrix on `ℍⁿ`. -/
noncomputable def unitaryVecMul {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]] (Fin n → ℍ[ℝ]) :=
  Matrix.toLinearEquivRight'OfInv (Unitary.mul_star_self_of_mem A.2)
    (Unitary.star_mul_self_of_mem A.2)

theorem unitaryVecMul_apply {n : ℕ} (A : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (u : Fin n → ℍ[ℝ]) : unitaryVecMul A u = u ᵥ* star (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  rfl

/-- The homomorphism `Sp(n) → Sp(ℝⁿ)`: a unitary quaternionic matrix `A` acts on
`ℍ ⊗_ℝ ℝⁿ ≅ ℍⁿ` by `x ↦ x Aᴴ`. -/
noncomputable def symplecticGroupToCompact (n : ℕ) :
    unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →* compactSymplecticGroup (EuclideanSpace ℝ (Fin n)) where
  toFun A := ⟨(quaternionCoord n).trans ((unitaryVecMul A).trans (quaternionCoord n).symm),
    fun x y => by
      rw [quaternionicForm_eq_dotProduct, quaternionicForm_eq_dotProduct]
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, unitaryVecMul_apply]
      rw [vecMul_dotProduct_star_vecMul, ← Matrix.star_eq_conjTranspose, star_star,
        Unitary.star_mul_self_of_mem A.2, Matrix.vecMul_one]⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun x => by
    simp [unitaryVecMul_apply]
  map_mul' A B := Subtype.ext <| LinearEquiv.ext fun x => by
    simp [unitaryVecMul_apply, Matrix.vecMul_vecMul]

theorem symplecticGroupToCompact_apply (n : ℕ) (A : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (x : ℍ[ℝ] ⊗[ℝ] EuclideanSpace ℝ (Fin n)) :
    quaternionCoord n ((symplecticGroupToCompact n A).1 x) =
      quaternionCoord n x ᵥ* star (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  (quaternionCoord n).apply_symm_apply _

/-- `Sp(ℝⁿ)` of the orthogonal space is the compact symplectic group of `ℝⁿ`: a unitary
quaternionic matrix `A` acting by `x ↦ x Aᴴ` on `ℍ ⊗_ℝ ℝⁿ ≅ ℍⁿ` gives a group isomorphism
`symplecticGroup.obj n ≅ compactSymplecticGroup (EuclideanSpace ℝ (Fin n))`.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem bijective_symplecticGroupToCompact (n : ℕ) :
    Function.Bijective (symplecticGroupToCompact n) := by
  refine ⟨fun A B hAB => ?_, fun f => ?_⟩
  · have h : ∀ u : Fin n → ℍ[ℝ], u ᵥ* star (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) =
        u ᵥ* star (B : Matrix (Fin n) (Fin n) ℍ[ℝ]) := fun u => by
      have := congrArg (fun f : compactSymplecticGroup (EuclideanSpace ℝ (Fin n)) =>
        quaternionCoord n (f.1 ((quaternionCoord n).symm u))) hAB
      simpa only [symplecticGroupToCompact_apply, LinearEquiv.apply_symm_apply] using this
    have hs : star (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) = star (B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
      Matrix.toLinearMapRight'.injective (LinearMap.ext h)
    exact Subtype.ext (star_injective hs)
  · let g : (Fin n → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]] (Fin n → ℍ[ℝ]) :=
      (quaternionCoord n).symm.trans (f.1.trans (quaternionCoord n))
    let M := LinearMap.toMatrixRight' g.toLinearMap
    let N := LinearMap.toMatrixRight' g.symm.toLinearMap
    have hg : ∀ u, g u = u ᵥ* M := fun u =>
      (LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply g.toLinearMap) u).symm
    have hMN : M * N = 1 := by
      rw [← LinearMap.toMatrixRight'_comp, ← LinearMap.toMatrixRight'_id]
      congr 1
      exact LinearMap.ext fun u => g.symm_apply_apply u
    have hNM : N * M = 1 := by
      rw [← LinearMap.toMatrixRight'_comp, ← LinearMap.toMatrixRight'_id]
      congr 1
      exact LinearMap.ext fun u => g.apply_symm_apply u
    have hform : ∀ u w : Fin n → ℍ[ℝ], (u ᵥ* (M * Mᴴ)) ⬝ᵥ star w = u ⬝ᵥ star w := fun u w => by
      have := f.2 ((quaternionCoord n).symm u) ((quaternionCoord n).symm w)
      rw [quaternionicForm_eq_dotProduct, quaternionicForm_eq_dotProduct,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
      rw [← vecMul_dotProduct_star_vecMul, ← hg, ← hg]
      exact this
    have hMM : M * Mᴴ = 1 := by
      refine Matrix.ext fun i j => ?_
      have := hform (Pi.single i 1) (Pi.single j 1)
      simp only [Matrix.single_one_vecMul, Pi.star_single, star_one, dotProduct_single,
        mul_one] at this
      rw [Matrix.row_apply] at this
      rw [this, Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    have hMN' : Mᴴ = N := by
      calc Mᴴ = N * M * Mᴴ := by rw [hNM, Matrix.one_mul]
        _ = N := by rw [Matrix.mul_assoc, hMM, Matrix.mul_one]
    have hA : star M ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
      refine Unitary.mem_iff.2 ⟨?_, ?_⟩
      · rw [star_star, Matrix.star_eq_conjTranspose, hMM]
      · rw [star_star, Matrix.star_eq_conjTranspose, hMN', hNM]
    refine ⟨⟨star M, hA⟩, Subtype.ext <| LinearEquiv.ext fun x => ?_⟩
    apply (quaternionCoord n).injective
    rw [symplecticGroupToCompact_apply]
    change quaternionCoord n x ᵥ* star (star M) = _
    rw [star_star, ← hg]
    simp [g]

/-- Degenerate case: for `V = 0`, `Sp(V)` is the whole (trivial) automorphism group.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem compactSymplecticGroup_eq_top_of_subsingleton (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Subsingleton W] : compactSymplecticGroup W = ⊤ :=
  eq_top_iff.2 fun A _ x y => by rw [Subsingleton.elim (A x) x, Subsingleton.elim (A y) y]

/-- The summand embeddings are orthogonal: `i_Vᴴ i_W = 0`. -/
theorem inl_conjTranspose_mul_inr_quaternion (n m : ℕ) :
    ((IsometricEmbedding.inl n m).1.map (algebraMap ℝ ℍ[ℝ]))ᴴ *
      (IsometricEmbedding.inr n m).1.map (algebraMap ℝ ℍ[ℝ]) = 0 := by
  have h : (IsometricEmbedding.inl n m).1ᴴ * (IsometricEmbedding.inr n m).1 = 0 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [IsometricEmbedding.inl, IsometricEmbedding.inr, IsometricEmbedding.ofEmbedding,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    split_ifs with h1 h2 <;> try simp
    subst h1
    have h := congrArg Fin.val h2
    have hj := j.isLt
    simp at h
    omega
  rw [← Matrix.conjTranspose_map _ (fun _ => by simp [Quaternion.star_coe]), ← Matrix.map_mul, h,
    Matrix.map_zero _ (map_zero _)]

/-- Conjugation-extensions along orthogonal embeddings commute, over any star ring. -/
theorem commute_one_add_conj {R : Type*} [Ring R] [StarRing R] {ι κ μ : Type*} [Fintype ι]
    [Fintype κ] [Fintype μ] [DecidableEq μ] (L : Matrix μ ι R) (K : Matrix μ κ R)
    (hLK : Lᴴ * K = 0) (X : Matrix ι ι R) (Y : Matrix κ κ R) :
    Commute (1 + L * X * Lᴴ) (1 + K * Y * Kᴴ) := by
  have hKL : Kᴴ * L = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hLK
  have h1 : L * X * Lᴴ * (K * Y * Kᴴ) = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ K, hLK, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  have h2 : K * Y * Kᴴ * (L * X * Lᴴ) = 0 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ L, hKL, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
  show _ * _ = _ * _
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2, add_zero]
  abel

/-- `Sp` is symmetric: the images of `Sp(V)` and `Sp(W)` in `Sp(V ⊕ W)` commute. This is the
input to Proposition 2.3.5, by which `Sp` (with multiplication by direct sum) is ultra-commutative.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem isSymmetric_symplecticGroup : symplecticGroup.IsSymmetric := fun n m A B =>
  Subtype.ext (commute_one_add_conj _ _ (inl_conjTranspose_mul_inr_quaternion n m)
    (A.1 - 1) (B.1 - 1)).eq

/-- `Sp(ℝⁿ)` is isomorphic to the compact symplectic group of `ℝⁿ`.
Catalogue: ht-con-symplectic-group-compact-form. -/
theorem nonempty_symplecticGroup_obj_mulEquiv (n : ℕ) :
    Nonempty (symplecticGroup.obj n ≃* compactSymplecticGroup (EuclideanSpace ℝ (Fin n))) :=
  ⟨MulEquiv.ofBijective (symplecticGroupToCompact n) (bijective_symplecticGroupToCompact n)⟩

end SymplecticOrthogonalSpace

/-- The permutation action moves coordinate `σ⁻¹ i` to position `i`. -/
theorem coordinatePermutation_apply (m : ℕ) (σ : Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : coordinatePermutation m σ x i = x (σ⁻¹ i) := by
  rfl

/-- `σ` sends the `i`-th basis vector of `ℝ^m` to the `σ i`-th.
Catalogue: ht-not-reduced-permutation-representation. -/
theorem coordinatePermutation_single (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    coordinatePermutation m σ (EuclideanSpace.single i 1) = EuclideanSpace.single (σ i) 1 := by
  ext j
  simp [coordinatePermutation_apply, Equiv.symm_apply_eq]

/-- `ν₁ = 0`.
Catalogue: ht-not-reduced-permutation-representation. -/
theorem reducedPermutation_one : (reducedPermutation 1).toSubmodule = ⊥ := by
  ext x
  constructor
  · intro hx
    have hx' : ∑ i : Fin 1, x i = 0 := hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hx'
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    simpa using hx'
  · intro hx
    rw [(Submodule.mem_bot ℝ).1 hx]
    exact Submodule.zero_mem _

/-- `ν₂` is the line spanned by `e₀ - e₁`, so it is one-dimensional.
Catalogue: ht-not-reduced-permutation-representation. -/
theorem reducedPermutation_two_eq_span : (reducedPermutation 2).toSubmodule =
    ℝ ∙ (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx' : ∑ i : Fin 2, x i = 0 := hx
    rw [Fin.sum_univ_two] at hx'
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      linarith
  · rintro ⟨a, rfl⟩
    show ∑ i : Fin 2, (a • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) :
      EuclideanSpace ℝ (Fin 2)) i = 0
    simp [Fin.sum_univ_two]

/-- `Σ₂` acts on `ν₂` by the sign character.
Catalogue: ht-not-reduced-permutation-representation. -/
theorem reducedPermutation_two_sign (σ : Equiv.Perm (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ (reducedPermutation 2).toSubmodule) :
    coordinatePermutation 2 σ x = ((Equiv.Perm.sign σ : ℤ) : ℝ) • x := by
  have hx' : ∑ i : Fin 2, x i = 0 := hx
  rw [Fin.sum_univ_two] at hx'
  have key : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
  rcases key σ with rfl | rfl
  · simp
  · ext i
    fin_cases i <;> simp [coordinatePermutation_apply, Equiv.Perm.sign_swap'] <;> linarith

/-- Degenerate case: for the trivial action `V^G = V`, so `V^⊥ = 0`.
Catalogue: ht-not-notation-v-for-the-complement-of-the-fixed-subspace. -/
theorem fixedComplement_trivial {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    (fixedComplement (Representation.trivial 𝕜 G E) (fun _ _ _ => rfl)).toSubmodule = ⊥ := by
  show (Representation.trivial 𝕜 G E).invariantsᗮ = ⊥
  have : (Representation.trivial 𝕜 G E).invariants = ⊤ := by
    ext v
    simp [Representation.mem_invariants]
  rw [this, Submodule.top_orthogonal_eq_bot]

/-- `V = V^G ⊕ V^⊥` for a finite-dimensional representation by isometries.
Catalogue: ht-not-notation-v-for-the-complement-of-the-fixed-subspace. -/
theorem isCompl_invariants_fixedComplement {𝕜 G E : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (ρ : Representation 𝕜 G E) (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_𝕜 = ⟪x, y⟫_𝕜) :
    IsCompl ρ.invariants (fixedComplement ρ hρ).toSubmodule :=
  Submodule.isCompl_orthogonal _

/-- The permutation representation of `Σ_m` on `ℝ^m` is orthogonal. -/
theorem coordinatePermutation_inner (m : ℕ) (σ : Equiv.Perm (Fin m))
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪coordinatePermutation m σ x, coordinatePermutation m σ y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).inner_map_map x y

/-- For `ℝ^m` with `Σ_m` permuting coordinates, `(ℝ^m)^⊥ = ν_m`: the complement of the diagonal.
Catalogue: ht-not-notation-v-for-the-complement-of-the-fixed-subspace. -/
theorem fixedComplement_coordinatePermutation (m : ℕ) :
    (fixedComplement (coordinatePermutation m) (coordinatePermutation_inner m)).toSubmodule =
      (reducedPermutation m).toSubmodule := by
  ext v
  change v ∈ (coordinatePermutation m).invariantsᗮ ↔ ∑ i, v i = 0
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have hc : (WithLp.toLp 2 (fun _ : Fin m => (1 : ℝ)) : EuclideanSpace ℝ (Fin m)) ∈
        (coordinatePermutation m).invariants := by
      rw [Representation.mem_invariants]
      intro σ
      ext i
      rfl
    simpa [PiLp.inner_apply, RCLike.inner_apply] using h _ hc
  · intro h u hu
    rw [Representation.mem_invariants] at hu
    have hconst : ∀ i j, u i = u j := by
      intro i j
      have := congrArg (fun x : EuclideanSpace ℝ (Fin m) => x j) (hu (Equiv.swap i j))
      simpa [coordinatePermutation_apply, Equiv.swap_inv, Equiv.swap_apply_right] using this
    rw [PiLp.inner_apply]
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · simp
    · calc ∑ i, ⟪u i, v i⟫_ℝ = ∑ i, v i * u i₀ :=
            Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, hconst i i₀]
        _ = 0 := by rw [← Finset.sum_mul, h, zero_mul]

end ClassFunctionSanity
