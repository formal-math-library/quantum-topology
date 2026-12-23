import Canon.QuantumGroup.TriangularParts
import Canon.QuantumGroup.WeightLattice
import Canon.Lemmas.QuantumGroup.WeightRootDatum
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylParts
import Canon.Lemmas.QuantumGroup.TriangularDecomposition

/-!
# Tests for the triangular subalgebras

The family `Uq.triangularPart` is tested.

* Its three members are `Uq.negPart`, `Uq.cartanPart`, `Uq.posPart`, and each is the least
  subalgebra containing its generators (the `F_i`, the `K_λ`, the `E_i`).
* In every rank, for every field and every `q`: the three members generate the quantum group,
  two different members meet in the scalars only, and the multiplication map
  `U⁻ ⊗ U⁰ ⊗ U⁺ → U` is a linear isomorphism; `K_λ` lies in the member at `s` exactly when
  `s = 0` or `λ = 0`; the member at `0` is commutative with basis the `K_λ`.
* In rank one with `q_i² ≠ 1`: `E_i` lies in the member at `s` exactly when `s = 1`, and `F_i`
  exactly when `s = -1`.
* The setting of the source: over `ℚ(q)` with the `K_λ` indexed by the weight lattice of a
  realization; quantum `𝔰𝔩₂` over `ℚ(q)` with the weight lattice.
-/

namespace QuantumGroup.UqTriangularPartSanity

open scoped TensorProduct

open Uq

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The member at `-1` is the negative part `Uq.negPart`. -/
theorem triangularPart_neg_one : triangularPart k q R (-1) = negPart k q R :=
  rfl

/-- The member at `0` is the Cartan part `Uq.cartanPart`. -/
theorem triangularPart_zero : triangularPart k q R 0 = cartanPart k q R :=
  rfl

/-- The member at `1` is the positive part `Uq.posPart`. -/
theorem triangularPart_one : triangularPart k q R 1 = posPart k q R :=
  rfl

/-- `U⁻` is the least subalgebra of `U` that contains all the `F_i`. -/
theorem isLeast_triangularPart_neg_one :
    IsLeast {S : Subalgebra k (Uq k q R) | ∀ i, F k q R i ∈ S} (triangularPart k q R (-1)) :=
  ⟨fun i => Algebra.subset_adjoin ⟨i, rfl⟩,
    fun _ hS => Algebra.adjoin_le (Set.range_subset_iff.mpr hS)⟩

/-- `U⁰` is the least subalgebra of `U` that contains all the `K_λ`. -/
theorem isLeast_triangularPart_zero :
    IsLeast {S : Subalgebra k (Uq k q R) | ∀ μ, K k q R μ ∈ S} (triangularPart k q R 0) :=
  ⟨fun μ => Algebra.subset_adjoin ⟨μ, rfl⟩,
    fun _ hS => Algebra.adjoin_le (Set.range_subset_iff.mpr hS)⟩

/-- `U⁺` is the least subalgebra of `U` that contains all the `E_i`. -/
theorem isLeast_triangularPart_one :
    IsLeast {S : Subalgebra k (Uq k q R) | ∀ i, E k q R i ∈ S} (triangularPart k q R 1) :=
  ⟨fun i => Algebra.subset_adjoin ⟨i, rfl⟩,
    fun _ hS => Algebra.adjoin_le (Set.range_subset_iff.mpr hS)⟩

/-- The three triangular subalgebras together generate the quantum group. -/
theorem iSup_triangularPart : ⨆ s, triangularPart k q R s = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← adjoin_generators (k := k) (q := q) (R := R)]
  refine Algebra.adjoin_le ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact le_iSup (triangularPart k q R) 1 (Algebra.subset_adjoin ⟨i, rfl⟩)
  · exact le_iSup (triangularPart k q R) (-1) (Algebra.subset_adjoin ⟨i, rfl⟩)
  · exact le_iSup (triangularPart k q R) 0 (Algebra.subset_adjoin ⟨μ, rfl⟩)

/-- Two different triangular subalgebras meet in the scalars only. -/
theorem triangularPart_inf_triangularPart {s t : SignType} (h : s ≠ t) :
    triangularPart k q R s ⊓ triangularPart k q R t = ⊥ := by
  obtain ⟨h1, h2, h3⟩ := adjoin_inf_adjoin_eq_bot k q R
  cases s <;> cases t
  · exact absurd rfl h
  · exact inf_comm (a := cartanPart k q R) (b := negPart k q R) ▸ h1
  · exact h3
  · exact h1
  · exact absurd rfl h
  · exact h2
  · exact inf_comm (a := posPart k q R) (b := cartanPart k q R) ▸ h3
  · exact inf_comm (a := posPart k q R) (b := negPart k q R) ▸ h2
  · exact absurd rfl h

/-- The triangular decomposition: the multiplication map `U⁻ ⊗ U⁰ ⊗ U⁺ → U`,
`x ⊗ y ⊗ z ↦ x y z`, is a linear isomorphism. -/
theorem exists_linearEquiv_triangularPart :
    ∃ φ : (triangularPart k q R (-1) ⊗[k] triangularPart k q R 0) ⊗[k] triangularPart k q R 1
        ≃ₗ[k] Uq k q R,
      ∀ x y z, φ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = (x : Uq k q R) * y * z :=
  exists_triangular_equiv k q R

/-- `K_λ` lies in the triangular subalgebra of sign `s` exactly when `s = 0` or `λ = 0`. -/
theorem K_mem_triangularPart_iff (s : SignType) (μ : Λ) :
    K k q R μ ∈ triangularPart k q R s ↔ s = 0 ∨ μ = 0 := by
  cases s
  · exact ⟨fun _ => Or.inl rfl, fun _ => Algebra.subset_adjoin ⟨μ, rfl⟩⟩
  · refine ⟨fun hmem => Or.inr (by_contra fun hμ => K_notMem_adjoin_F k q R hμ hmem), ?_⟩
    rintro (h | rfl)
    · exact absurd h (by decide)
    · rw [K_zero]
      exact one_mem _
  · refine ⟨fun hmem => Or.inr (by_contra fun hμ => K_notMem_adjoin_E k q R hμ hmem), ?_⟩
    rintro (h | rfl)
    · exact absurd h (by decide)
    · rw [K_zero]
      exact one_mem _

/-- `U⁰` is commutative. -/
theorem mul_comm_of_mem_triangularPart_zero {x y : Uq k q R}
    (hx : x ∈ triangularPart k q R 0) (hy : y ∈ triangularPart k q R 0) : x * y = y * x := by
  have hc := Algebra.isMulCommutative_adjoin k (s := Set.range (K k q R)) (by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩
    exact K_comm μ ν)
  exact congrArg Subtype.val
    (hc.is_comm.comm (⟨x, hx⟩ : Algebra.adjoin k (Set.range (K k q R))) ⟨y, hy⟩)

/-- The `K_λ` are a basis of `U⁰`, which is thus the group algebra of the lattice. -/
theorem exists_basis_triangularPart_zero :
    ∃ b : Module.Basis Λ k (triangularPart k q R 0), ∀ μ, (b μ : Uq k q R) = K k q R μ := by
  have hcl : (Submonoid.closure (Set.range (K k q R)) : Set (Uq k q R)) =
      Set.range (K k q R) :=
    congrArg SetLike.coe (Submonoid.closure_eq
      { carrier := Set.range (K k q R)
        one_mem' := ⟨0, K_zero⟩
        mul_mem' := by
          rintro _ _ ⟨μ, rfl⟩ ⟨ν, rfl⟩
          exact ⟨μ + ν, (K_mul_K μ ν).symm⟩ })
  have hspan : Subalgebra.toSubmodule (triangularPart k q R 0) =
      Submodule.span k (Set.range (K k q R)) := by
    change Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (K k q R))) = _
    rw [Algebra.adjoin_eq_span, hcl]
  refine ⟨(Module.Basis.span (linearIndependent_K k q R)).map
    (LinearEquiv.ofEq _ _ hspan.symm), fun μ => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

end General

section RankOne

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- In rank one with `q_i² ≠ 1`, the generator `E_i` lies in the triangular subalgebra of sign
`s` exactly when `s = 1`. -/
theorem E_mem_triangularPart_iff (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) (s : SignType) :
    E k q R i ∈ triangularPart k q R s ↔ s = 1 := by
  have hv := Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq
  cases s
  · exact ⟨fun hmem => absurd hmem (Sl2Weyl.E_notMem_adjoin_K q R hv i),
      fun h => absurd h (by decide)⟩
  · exact ⟨fun hmem => absurd hmem (Sl2Weyl.E_notMem_adjoin_F q R hv i),
      fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => Algebra.subset_adjoin ⟨i, rfl⟩⟩

/-- In rank one with `q_i² ≠ 1`, the generator `F_i` lies in the triangular subalgebra of sign
`s` exactly when `s = -1`. -/
theorem F_mem_triangularPart_iff (hq : (q ^ C.d default) ^ 2 ≠ 1) (i : I) (s : SignType) :
    F k q R i ∈ triangularPart k q R s ↔ s = -1 := by
  have hv := Sl2Weyl.val_sub_val_inv_ne_zero_of_sq_ne_one _ hq
  cases s
  · exact ⟨fun hmem => absurd hmem (Sl2Weyl.F_notMem_adjoin_K q R hv i),
      fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => rfl, fun _ => Algebra.subset_adjoin ⟨i, rfl⟩⟩
  · exact ⟨fun hmem => absurd hmem (Sl2Weyl.F_notMem_adjoin_E q R hv i),
      fun h => absurd h (by decide)⟩

end RankOne

section Generic

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
noncomputable def qX : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The setting of the source: a realization of the Cartan matrix with weight lattice `P`, the
quantized enveloping algebra over `ℚ(q)` with generators `E_i`, `F_i` and `K_λ` for `λ` in `P`.
Then `U⁻`, `U⁰`, `U⁺` are the least subalgebras containing the `F_i`, the `K_λ` with `λ` in
`P`, the `E_i`; and for `λ ≠ 0` in `P` the element `K_λ` of `U⁰` lies neither in `U⁻` nor in
`U⁺`. -/
theorem triangularPart_ratFunc {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*}
    [AddCommGroup h] [Module ℂ h] (Rz : Realization C h) :
    IsLeast {S : Subalgebra (RatFunc ℚ) (Uq (RatFunc ℚ) qX Rz.rootDatum) |
        ∀ i, F (RatFunc ℚ) qX Rz.rootDatum i ∈ S}
      (triangularPart (RatFunc ℚ) qX Rz.rootDatum (-1)) ∧
    IsLeast {S : Subalgebra (RatFunc ℚ) (Uq (RatFunc ℚ) qX Rz.rootDatum) |
        ∀ γ : Rz.weightLattice, K (RatFunc ℚ) qX Rz.rootDatum γ ∈ S}
      (triangularPart (RatFunc ℚ) qX Rz.rootDatum 0) ∧
    IsLeast {S : Subalgebra (RatFunc ℚ) (Uq (RatFunc ℚ) qX Rz.rootDatum) |
        ∀ i, E (RatFunc ℚ) qX Rz.rootDatum i ∈ S}
      (triangularPart (RatFunc ℚ) qX Rz.rootDatum 1) ∧
    ∀ γ : Rz.weightLattice, γ ≠ 0 →
      K (RatFunc ℚ) qX Rz.rootDatum γ ∉ triangularPart (RatFunc ℚ) qX Rz.rootDatum (-1) ∧
        K (RatFunc ℚ) qX Rz.rootDatum γ ∉ triangularPart (RatFunc ℚ) qX Rz.rootDatum 1 :=
  ⟨isLeast_triangularPart_neg_one _ _ _, isLeast_triangularPart_zero _ _ _,
    isLeast_triangularPart_one _ _ _, fun γ hγ =>
    ⟨fun hmem => ((K_mem_triangularPart_iff _ _ _ (-1) γ).mp hmem).elim (by decide) hγ,
      fun hmem => ((K_mem_triangularPart_iff _ _ _ 1 γ).mp hmem).elim (by decide) hγ⟩⟩

/-- Over `ℚ(q)`, in type `A₁`, the square of `q ^ d` is not `1`. -/
theorem qX_pow_d_sq_ne_one : (qX ^ (CartanDatum.typeA 1).d default) ^ 2 ≠ 1 := by
  intro h
  have h1 : qX ^ (2 : ℤ) = 1 := by
    rw [← h]
    simp [CartanDatum.typeA, CartanDatum.ofSymm]
  exact absurd (ratFuncX_zpow_eq_one 2 h1) (by norm_num)

/-- Quantum `𝔰𝔩₂` over `ℚ(q)` with the `K_λ` indexed by the weight lattice: the generator `E`
lies in `U⁺` and in neither `U⁻` nor `U⁰`, the generator `F` lies in `U⁻` and in neither `U⁰`
nor `U⁺`, and `K_ω` for the fundamental weight `ω` lies in `U⁰` and in neither `U⁻` nor `U⁺`. -/
theorem triangularPart_sl2 (s : SignType) :
    (E (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∈
      triangularPart (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) s ↔
        s = 1) ∧
    (F (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) 0 ∈
      triangularPart (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) s ↔
        s = -1) ∧
    (K (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) (fun _ => 1) ∈
      triangularPart (RatFunc ℚ) qX (LatticeDatum.weightLattice (CartanDatum.typeA 1)) s ↔
        s = 0) := by
  refine ⟨E_mem_triangularPart_iff qX _ qX_pow_d_sq_ne_one 0 s,
    F_mem_triangularPart_iff qX _ qX_pow_d_sq_ne_one 0 s, ?_⟩
  rw [K_mem_triangularPart_iff]
  refine ⟨fun h => h.resolve_right fun h0 => ?_, Or.inl⟩
  exact one_ne_zero (congrFun h0 0)

end Generic

end QuantumGroup.UqTriangularPartSanity
