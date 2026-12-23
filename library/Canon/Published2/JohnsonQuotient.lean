/-
The target of the Johnson homomorphism of a closed surface.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RepresentationTheory.Basic

/-!
# The quotient of the third exterior power by the symplectic module

Let `H` be a module with a symplectic basis `a₁, …, a_g, b₁, …, b_g`, as the first homology of a
closed oriented surface of genus `g`.  The element `ω = a₁ ∧ b₁ + ⋯ + a_g ∧ b_g` of `Λ²H` is
fixed by the symplectic group, and `h ↦ h ∧ ω` maps `H` to `Λ³H`.  The quotient `Λ³H / (ω ∧ H)` is
the target of the Johnson homomorphism of the surface, and the symplectic group acts on it.

## Main definitions

* `Published2.JohnsonQuotient.omega b`: the canonical element `ω` of `Λ²H`.
* `Published2.JohnsonQuotient.wedgeOmega b`: the map `h ↦ h ∧ ω` from `H` to `Λ³H`.
* `Published2.JohnsonQuotient.omegaWedge b`: its image, the submodule `ω ∧ H`.
* `Published2.JohnsonQuotient.TripleQuotient b`: the quotient of `Λ³H` by `ω ∧ H`.
* `Published2.JohnsonQuotient.tripleClass b`: the class of `u ∧ v ∧ w` in the quotient.
* `Published2.JohnsonQuotient.symplecticAction b`: the action of the symplectic group.
-/

open Module

noncomputable section

namespace Published2.JohnsonQuotient

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H] [Fintype ι]

/-- The **canonical element** `ω = ∑ aᵢ ∧ bᵢ` of the second exterior power of a module `H` with a
symplectic basis `(aᵢ, bᵢ)`.  The index `inl i` stands for `aᵢ` and `inr i` for `bᵢ`.

See more: putman-johnson-homomorphism-its p.13
Convention: a module over any commutative ring; the source has the first homology group of a closed surface. -/
def omega (b : Basis (ι ⊕ ι) R H) : ⋀[R]^2 H :=
  ∑ i, exteriorPower.ιMulti R 2 ![b (.inl i), b (.inr i)]

/-- The **standard embedding** `h ↦ h ∧ ω` of a module `H` with a symplectic basis into its third
exterior power.

See more: putman-johnson-homomorphism-its p.13 -/
def wedgeOmega (b : Basis (ι ⊕ ι) R H) : H →ₗ[R] ⋀[R]^3 H :=
  (LinearMap.mulRight R (omega b : ExteriorAlgebra R H) ∘ₗ ExteriorAlgebra.ι R).codRestrict _
    fun h => by
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ h) (omega b).2

/-- The submodule `ω ∧ H` of the third exterior power of `H`, the image of the standard embedding
of `H`.

See more: putman-johnson-homomorphism-its p.13
See more: hain-looijenga-mapping-class-groups p.22 -/
def omegaWedge (b : Basis (ι ⊕ ι) R H) : Submodule R (⋀[R]^3 H) :=
  LinearMap.range (wedgeOmega b)

/-- The quotient of the third exterior power of `H` by `ω ∧ H`, the target of the Johnson
homomorphism of a closed surface with first homology `H`.

See more: putman-johnson-homomorphism-its p.13
See more: hain-looijenga-mapping-class-groups p.22 -/
abbrev TripleQuotient (b : Basis (ι ⊕ ι) R H) : Type _ :=
  (⋀[R]^3 H) ⧸ omegaWedge b

/-- The class of the product `u ∧ v ∧ w` in the quotient of the third exterior power of `H` by
`ω ∧ H`, as an alternating map of `u`, `v` and `w`.

See more: putman-johnson-homomorphism-its p.13 -/
def tripleClass (b : Basis (ι ⊕ ι) R H) : H [⋀^Fin 3]→ₗ[R] TripleQuotient b :=
  (Submodule.mkQ _).compAlternatingMap (exteriorPower.ιMulti R 3)

/-- The map of exterior powers of a linear map is the restriction of the one of exterior
algebras. -/
private theorem coe_map {n : ℕ} (f : H →ₗ[R] H) (x : ⋀[R]^n H) :
    (exteriorPower.map n f x : ExteriorAlgebra R H) = ExteriorAlgebra.map f x := by
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext
    (f := (⋀[R]^n H).subtype ∘ₗ exteriorPower.map n f)
    (g := (ExteriorAlgebra.map f).toLinearMap ∘ₗ (⋀[R]^n H).subtype) ?_) x
  ext v
  simp [ExteriorAlgebra.map_apply_ιMulti]

/-- A symmetric combination of products of two vectors is zero in the exterior algebra. -/
private theorem sum_smul_ι_mul_ι_of_symm {κ : Type*} [Fintype κ] (e : κ → H) {N : Matrix κ κ R}
    (hN : N.transpose = N) :
    ∑ p : κ × κ, N p.1 p.2 • (ExteriorAlgebra.ι R (e p.1) * ExteriorAlgebra.ι R (e p.2)) = 0 := by
  classical
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp hs => hp ?_)
    (fun _ _ => Finset.mem_univ _) fun _ _ => Prod.swap_swap _
  · have h : N p.2 p.1 = N p.1 p.2 := congrFun (congrFun hN p.1) p.2
    rw [Prod.fst_swap, Prod.snd_swap, h, ← smul_add, ExteriorAlgebra.ι_add_mul_swap, smul_zero]
  · have h : p.2 = p.1 := congrArg Prod.fst hs
    rw [h, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- The sum of the products of the images of the symplectic pairs, in terms of the matrix of the
map. -/
private theorem sum_ι_toLin_mul_ι_toLin [DecidableEq ι] (b : Basis (ι ⊕ ι) R H)
    (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    ∑ i, ExteriorAlgebra.ι R (Matrix.toLin b b A (b (.inl i))) *
        ExteriorAlgebra.ι R (Matrix.toLin b b A (b (.inr i))) =
      ∑ p : (ι ⊕ ι) × (ι ⊕ ι),
        (A * (Matrix.fromBlocks 0 1 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) * A.transpose) p.1 p.2 •
          (ExteriorAlgebra.ι R (b p.1) * ExteriorAlgebra.ι R (b p.2)) := by
  have h (p : (ι ⊕ ι) × (ι ⊕ ι)) :
      (A * (Matrix.fromBlocks 0 1 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) * A.transpose) p.1 p.2 =
        ∑ i, A p.1 (.inl i) * A p.2 (.inr i) := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h' (j : ι ⊕ ι) : ExteriorAlgebra.ι R (Matrix.toLin b b A (b j)) =
      ∑ k, A k j • ExteriorAlgebra.ι R (b k) := by
    rw [Matrix.toLin_self, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  simp only [h, h', Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_mul_smul_comm _ _ _ _

/-- The symplectic group fixes the canonical element. -/
theorem map_toLin_omega [DecidableEq ι] (b : Basis (ι ⊕ ι) R H) (A : Matrix.symplecticGroup ι R) :
    exteriorPower.map 2 (Matrix.toLin b b A.1) (omega b) = omega b := by
  let K : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks 0 1 0 0
  have h (B : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
      (exteriorPower.map 2 (Matrix.toLin b b B) (omega b) : ExteriorAlgebra R H) =
        ∑ p : (ι ⊕ ι) × (ι ⊕ ι), (B * K * B.transpose) p.1 p.2 •
          (ExteriorAlgebra.ι R (b p.1) * ExteriorAlgebra.ι R (b p.2)) := by
    rw [← sum_ι_toLin_mul_ι_toLin, omega, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    simp
  have h₁ := h 1
  rw [Matrix.toLin_one, exteriorPower.map_id, LinearMap.id_apply] at h₁
  refine Subtype.ext ?_
  rw [h, h₁, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  refine sum_smul_ι_mul_ι_of_symm b (N := A.1 * K * A.1.transpose -
    1 * K * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R).transpose) ?_
  have hK : K.transpose = K + Matrix.J ι R := by
    simp [K, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
  have hA : A.1 * Matrix.J ι R * A.1.transpose = Matrix.J ι R := SymplecticGroup.mem_iff.1 A.2
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, one_mul, mul_one, hK, mul_add, add_mul, ← mul_assoc, hA]
  abel

/-- A symplectic map sends `h ∧ ω` to `A h ∧ ω`. -/
theorem map_toLin_wedgeOmega [DecidableEq ι] (b : Basis (ι ⊕ ι) R H)
    (A : Matrix.symplecticGroup ι R) (h : H) :
    exteriorPower.map 3 (Matrix.toLin b b A.1) (wedgeOmega b h) =
      wedgeOmega b (Matrix.toLin b b A.1 h) := by
  refine Subtype.ext ?_
  have hω := congrArg Subtype.val (map_toLin_omega b A)
  rw [coe_map] at hω ⊢
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι R h * (omega b : ExteriorAlgebra R H)) =
    ExteriorAlgebra.ι R _ * (omega b : ExteriorAlgebra R H)
  rw [map_mul, hω, ExteriorAlgebra.map_apply_ι]

/-- The **action of the symplectic group** on the quotient of the third exterior power of `H` by
`ω ∧ H`: a symplectic matrix `A`, read as a linear map of `H` in the symplectic basis `b`, sends the
class of `u ∧ v ∧ w` to the class of `A u ∧ A v ∧ A w`.

See more: hain-looijenga-mapping-class-groups p.22 -/
def symplecticAction [DecidableEq ι] (b : Basis (ι ⊕ ι) R H) :
    Representation R (Matrix.symplecticGroup ι R) (TripleQuotient b) where
  toFun A := Submodule.mapQ _ _ (exteriorPower.map 3 (Matrix.toLin b b A.1)) <| by
    rintro _ ⟨h, rfl⟩
    exact ⟨_, (map_toLin_wedgeOmega b A h).symm⟩
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp
  map_mul' A B := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    simp [Matrix.toLin_mul b b b, exteriorPower.map_comp]

end Published2.JohnsonQuotient
