import Canon.RepresentationTheory.QuantumGroup.CrystalBase.Basic
import Canon.Lemmas.ComplementaryLemmas.QuantumGroup.TwoDimensionalLattice
import Canon.Lemmas.Crystal.CrystalBasisRootForm
import Canon.Lemmas.Crystal.TorusCrystal
import Canon.Lemmas.Crystal.TorusPlane
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

namespace QuantumGroup.CrystalBaseSanity

open QuantumGroup Polynomial IsDedekindDomain

/-- `q⁻¹ ∉ A`: it has a pole at `q = 0`. -/
theorem X_inv_not_mem : (RatFunc.X : RatFunc ℚ)⁻¹ ∉ crystalBaseRing ℚ := by
  rw [mem_crystalBaseRing_iff, map_inv₀, valuation_X_eq_neg_one, not_le]
  decide

/-- A nonzero constant is no multiple `q z` with `z ∈ A`: else `q⁻¹ = z / c ∈ A`. -/
theorem const_eq_X_mul {c : ℚ} {z : RatFunc ℚ} (hz : z ∈ crystalBaseRing ℚ)
    (h : RatFunc.C c = RatFunc.X * z) : c = 0 := by
  by_contra hc
  apply X_inv_not_mem
  have hC : (RatFunc.C c : RatFunc ℚ) ≠ 0 := by simpa using hc
  have hz0 : z ≠ 0 := fun h0 => hC (by rw [h, h0, mul_zero])
  have heq : (RatFunc.X : RatFunc ℚ)⁻¹ = z * (RatFunc.C c)⁻¹ := by
    rw [h, mul_inv, mul_left_comm, mul_inv_cancel₀ hz0, mul_one]
  rw [heq]
  refine mul_mem hz ?_
  rw [← map_inv₀, ← RatFunc.algebraMap_C]
  exact algebraMap_mem_crystalBaseRing _

/-- The lattice `L = ⊕_j A e_j` of `ℚ(q)ⁿ`. -/
def lattice (n : ℕ) : Submodule (crystalBaseRing ℚ) (Fin n → RatFunc ℚ) :=
  Submodule.span (crystalBaseRing ℚ) (Set.range (Pi.basisFun (RatFunc ℚ) (Fin n)))

/-- `x ∈ L` if and only if every coordinate of `x` lies in `A`. -/
theorem mem_lattice_iff {n : ℕ} (x : Fin n → RatFunc ℚ) :
    x ∈ lattice n ↔ ∀ j, x j ∈ crystalBaseRing ℚ := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro j
      rw [Pi.basisFun_apply]
      by_cases h : j = i
      · subst h; simp [one_mem]
      · simp [h, zero_mem]
    | zero => intro j; exact zero_mem _
    | add y z _ _ hy hz => intro j; exact add_mem (hy j) (hz j)
    | smul a y _ hy => intro j; exact mul_mem a.2 (hy j)
  · intro hx
    have : x = ∑ j, (⟨x j, hx j⟩ : crystalBaseRing ℚ) • Pi.basisFun (RatFunc ℚ) (Fin n) j := by
      ext i
      simp [Finset.sum_apply, Subring.smul_def, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The basis vector `e_j` as an element of `L`. -/
def vec {n : ℕ} (j : Fin n) : lattice n :=
  ⟨Pi.single j 1, Submodule.subset_span ⟨j, Pi.basisFun_apply _ _ _⟩⟩

/-- An element `y ∈ L` with `ȳ = 0` in `L / qL` has coordinates in `qA`. -/
theorem coord_of_mk_eq_zero {n : ℕ} (y : lattice n)
    (hy : (Submodule.Quotient.mk y : QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) = 0)
    (j : Fin n) : ∃ z ∈ crystalBaseRing ℚ, (y : Fin n → RatFunc ℚ) j = RatFunc.X * z := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hy
  obtain ⟨z, _, hz⟩ := hy
  refine ⟨(z : Fin n → RatFunc ℚ) j, (mem_lattice_iff _).mp z.2 j, ?_⟩
  rw [← hz]
  rfl

/-- The crystal `B = {ē₀, ē₁}` in `L / qL` of `ℚ(q)²`. -/
def crystal : Set (QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) :=
  {Submodule.Quotient.mk (vec 0), Submodule.Quotient.mk (vec 1)}

/-- In `L / qL` over `ℚ`: `c • ē_j` is the class of `c e_j`. -/
theorem smul_mk {n : ℕ} (c : ℚ) (x : lattice n) :
    letI := crystalReductionModule (lattice n)
    c • (Submodule.Quotient.mk x : QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) =
      Submodule.Quotient.mk (crystalBaseRingConst ℚ c • x) :=
  rfl

/-- `c ē_i = d ē_j` for `i ≠ j` only for `c = d = 0`: read in coordinates, by `const_eq_X_mul`.
The `ℚ`-structure of `L / qL` is the one through `A / qA = ℚ`: a reading of `L / qL` as the zero
space, or of the action as trivial, fails here. -/
theorem smul_mk_vec_eq {n : ℕ} (c d : ℚ) (i j : Fin n) (hij : i ≠ j)
    (h : (Submodule.Quotient.mk (crystalBaseRingConst ℚ c • vec i) :
      QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) =
      Submodule.Quotient.mk (crystalBaseRingConst ℚ d • vec j)) : c = 0 ∧ d = 0 := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub] at h
  obtain ⟨z, hz, hzi⟩ := coord_of_mk_eq_zero _ h i
  obtain ⟨w, hw, hwj⟩ := coord_of_mk_eq_zero _ h j
  refine ⟨const_eq_X_mul hz ?_, ?_⟩
  · rw [← hzi]
    simp [vec, Subring.smul_def, crystalBaseRingConst, hij.symm]
  · have := const_eq_X_mul (c := -d) hw (by
      rw [← hwj]
      simp [vec, Subring.smul_def, crystalBaseRingConst, hij])
    simpa using this

/-- `ē_j ≠ 0` in `L / qL`. -/
theorem mk_vec_ne_zero {n : ℕ} (j : Fin n) :
    (Submodule.Quotient.mk (vec j) : QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) ≠ 0 := by
  intro h
  obtain ⟨z, hz, hzj⟩ := coord_of_mk_eq_zero _ h j
  have := const_eq_X_mul (c := 1) hz (by rw [← hzj]; simp [vec])
  exact one_ne_zero this

/-- `ē_i ≠ ē_j` in `L / qL` for `i ≠ j`. -/
theorem mk_vec_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Submodule.Quotient.mk (vec i) : QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) ≠
      Submodule.Quotient.mk (vec j) := by
  intro h
  have h' : (Submodule.Quotient.mk (crystalBaseRingConst ℚ 1 • vec i) :
      QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) =
      Submodule.Quotient.mk (crystalBaseRingConst ℚ 1 • vec j) := by
    simpa using h
  exact one_ne_zero (smul_mk_vec_eq 1 1 i j hij h').1

/-- `c ē_j = d ē_j` in `L / qL` only for `c = d`. -/
theorem smul_mk_vec_same {n : ℕ} (c d : ℚ) (j : Fin n)
    (h : (Submodule.Quotient.mk (crystalBaseRingConst ℚ c • vec j) :
      QuotSMulTop (crystalBaseRingX ℚ) (lattice n)) =
      Submodule.Quotient.mk (crystalBaseRingConst ℚ d • vec j)) : c = d := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub] at h
  obtain ⟨z, hz, hzj⟩ := coord_of_mk_eq_zero _ h j
  have := const_eq_X_mul (c := c - d) hz (by
    rw [← hzj]
    simp [vec, Subring.smul_def, crystalBaseRingConst])
  exact sub_eq_zero.mp this

/-- The classes of `e₀` and `e₁` form a basis of `L / qL` over the constants: every element of
`A` is a constant plus a multiple of `q`. -/
theorem basis_crystal :
    letI := crystalReductionModule (lattice 2)
    LinearIndepOn ℚ id crystal ∧ Submodule.span ℚ crystal = ⊤ := by
  let _ := crystalReductionModule (lattice 2)
  have h0 := mk_vec_ne_zero (0 : Fin 2)
  refine ⟨linearIndepOn_id_pair h0 fun a ha => ?_, ?_⟩
  · rw [smul_mk] at ha
    have h' : (Submodule.Quotient.mk (crystalBaseRingConst ℚ a • vec 0) :
        QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) =
        Submodule.Quotient.mk (crystalBaseRingConst ℚ 1 • vec 1) := by
      rw [ha, map_one, one_smul]
    exact one_ne_zero (smul_mk_vec_eq a 1 0 1 (by decide) h').2
  · refine eq_top_iff.mpr fun b _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨c₀, g₀, hg₀⟩ := exists_const_add_X_mul
      ⟨(x : Fin 2 → RatFunc ℚ) 0, (mem_lattice_iff _).mp x.2 0⟩
    obtain ⟨c₁, g₁, hg₁⟩ := exists_const_add_X_mul
      ⟨(x : Fin 2 → RatFunc ℚ) 1, (mem_lattice_iff _).mp x.2 1⟩
    have hx : x = crystalBaseRingConst ℚ c₀ • vec 0 + crystalBaseRingConst ℚ c₁ • vec 1 +
        crystalBaseRingX ℚ • (g₀ • vec 0 + g₁ • vec 1) := by
      apply Subtype.ext
      ext j
      have e₀ := congrArg Subtype.val hg₀
      have e₁ := congrArg Subtype.val hg₁
      simp only [Subring.coe_add, Subring.coe_mul] at e₀ e₁
      fin_cases j <;> simp [vec, Subring.smul_def, e₀, e₁, mul_comm]
    have hq : (Submodule.Quotient.mk (crystalBaseRingX ℚ • (g₀ • vec 0 + g₁ • vec 1)) :
        QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    rw [hx, Submodule.Quotient.mk_add, hq, add_zero, Submodule.Quotient.mk_add,
      ← smul_mk, ← smul_mk]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

/-- `q` is no unit of `A`, so `qL ≠ L` for free `L ≠ 0`: a reading of `A` as all of `ℚ(q)` (which
would make every `L / qL` zero) fails here. -/
theorem crystalBaseRingX_not_isUnit : ¬ IsUnit (crystalBaseRingX ℚ) := by
  rintro ⟨u, hu⟩
  have h2 : (RatFunc.X : RatFunc ℚ) *
      (((u⁻¹ : (crystalBaseRing ℚ)ˣ) : crystalBaseRing ℚ) : RatFunc ℚ) = 1 := by
    have h1 := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at h1
    exact h1
  apply X_inv_not_mem
  rw [← eq_inv_of_mul_eq_one_right h2]
  exact SetLike.coe_mem _

/-- Over `ℚ`, `2 ē₀ ≠ ē₀` in `L / qL`: the constants act through `A / qA = ℚ`, not trivially. -/
theorem two_smul_mk_vec_ne :
    letI := crystalReductionModule (lattice 2)
    (2 : ℚ) • (Submodule.Quotient.mk (vec 0) : QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) ≠
      Submodule.Quotient.mk (vec 0) := by
  intro h
  rw [smul_mk] at h
  have h' : (Submodule.Quotient.mk (crystalBaseRingConst ℚ 2 • vec 0) :
      QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) =
      Submodule.Quotient.mk (crystalBaseRingConst ℚ 1 • vec 0) := by
    rw [h, map_one, one_smul]
  have := smul_mk_vec_same 2 1 0 h'
  norm_num at this

/-- `(1 + q)⁻¹ = c + q g` with `c ∈ ℚ`, `g ∈ A` forces `c = 1`, the value at `q = 0`:
`exists_const_add_X_mul` applied at `(1 + q)⁻¹`, and the constant it gives computed. -/
theorem const_of_one_add_X_inv :
    ∃ c : ℚ, ∃ g : crystalBaseRing ℚ, (c = 1 ∧
      (⟨(1 + RatFunc.X)⁻¹, by
        have h := div_mem_crystalBaseRing (1 : ℚ[X]) (1 + X) (by simp)
        simpa [RatFunc.algebraMap_X] using h⟩ : crystalBaseRing ℚ) =
        crystalBaseRingConst ℚ c + crystalBaseRingX ℚ * g) := by
  obtain ⟨c, g, hg⟩ := exists_const_add_X_mul (⟨(1 + RatFunc.X)⁻¹, by
    have h := div_mem_crystalBaseRing (1 : ℚ[X]) (1 + X) (by simp)
    simpa [RatFunc.algebraMap_X] using h⟩ : crystalBaseRing ℚ)
  refine ⟨c, g, ?_, hg⟩
  have hv := congrArg Subtype.val hg
  simp only [Subring.coe_add, Subring.coe_mul] at hv
  have h1 : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
      (by rw [add_comm]; simpa using (X_add_C_ne_zero (1 : ℚ)))
  have key : RatFunc.C (c - 1) = RatFunc.X * (-(1 + RatFunc.X)⁻¹ - (g : RatFunc ℚ)) := by
    have hc : (crystalBaseRingConst ℚ c : RatFunc ℚ) = RatFunc.C c := rfl
    have hX : (crystalBaseRingX ℚ : RatFunc ℚ) = RatFunc.X := rfl
    rw [hc, hX] at hv
    have hu : (1 + RatFunc.X) * (1 + RatFunc.X : RatFunc ℚ)⁻¹ = 1 := mul_inv_cancel₀ h1
    rw [map_sub, map_one]
    linear_combination (-1 : RatFunc ℚ) * hv + hu
  have hmem : -(1 + RatFunc.X : RatFunc ℚ)⁻¹ - (g : RatFunc ℚ) ∈ crystalBaseRing ℚ := by
    refine sub_mem (neg_mem ?_) g.2
    have h := div_mem_crystalBaseRing (1 : ℚ[X]) (1 + X) (by simp)
    simpa [RatFunc.algebraMap_X] using h
  exact sub_eq_zero.mp (const_eq_X_mul hmem key)

end QuantumGroup.CrystalBaseSanity

/-! ### Crystal lattices and the reduction at `q = 0`

A crystal lattice of a module over the quantum group is a free `A₀`-submodule `L` with
`ℚ(q) ⊗ L → M` bijective that is the sum of its parts in the weight spaces and stable under
Kashiwara's operators.

* The lattice of a crystal basis is a crystal lattice; so are the lattices `L(lam)` of the modules
  `V(lam)`, for every Cartan datum and every dominant weight.
* A crystal lattice spans the module, and its rank is the dimension of the module; the zero
  submodule and the whole of a nonzero module are no crystal lattices.
* On the two-dimensional module of quantum `𝔰𝔩₂`, the span of `u` and `q F u` is no crystal lattice:
  `f̃` does not preserve it.  On a plane with two weights, the span of `(1, 1)` and `(0, q)` is none:
  it is not the sum of its parts in the weight spaces.
* The ring `A₀` of the lattices is the ring `A` of `QuantumGroup.crystalBaseRing` for `k = ℚ`, and
  the reduction `L / qL` over `A` is a vector space over the constants, of dimension the rank of
  `L`. -/

namespace QuantumGroup.CrystalLatticeSanity

open QuantumGroup QuantumGroup.CrystalBaseSanity Polynomial TensorProduct

open scoped Pointwise

/-- The two rings of rational functions without pole at `q = 0` over `ℚ` are the same. -/
theorem mem_crystalBaseRing_iff_mem_regularAtZero (x : RatFunc ℚ) :
    x ∈ crystalBaseRing ℚ ↔ x ∈ Crystal.regularAtZero := by
  rw [mem_crystalBaseRing_iff_exists_div]
  refine ⟨?_, Crystal.exists_div_of_mem_regularAtZero⟩
  rintro ⟨p, r, hr, rfl⟩
  exact Crystal.div_mem_regularAtZero p hr

section VectorSpace

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The wording of the source for a lattice: an `A₀`-submodule `L` of a vector space over `ℚ(q)` is
the `A₀`-span of a basis exactly when it is free over `A₀` and the natural map `ℚ(q) ⊗ L → V` is
bijective. -/
theorem exists_basis_iff_free_and_bijective (L : Submodule Crystal.regularAtZero V) :
    (∃ S : Set V, LinearIndependent (RatFunc ℚ) (fun x : S => (x : V)) ∧
        Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S) ↔
      Module.Free Crystal.regularAtZero L ∧
        Function.Bijective (L.subtype.liftBaseChange (RatFunc ℚ)) := by
  constructor
  · rintro ⟨S, hS, hspan, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Module.Basis S (RatFunc ℚ) V, ∀ x, b x = x :=
      ⟨Module.Basis.mk hS (by rw [Subtype.range_coe, hspan]), fun x => by simp⟩
    have hli : LinearIndependent Crystal.regularAtZero (fun x : S => (x : V)) :=
      hS.restrict_scalars fun r s h => Subtype.ext (by simpa [Algebra.smul_def] using h)
    have hrange : Set.range (fun x : S => (x : V)) = S := Subtype.range_coe
    rw [← hrange]
    refine ⟨Module.Free.of_basis (Module.Basis.span hli), ?_⟩
    have key : (Submodule.span Crystal.regularAtZero
        (Set.range fun x : S => (x : V))).subtype.liftBaseChange (RatFunc ℚ) =
        ((Algebra.TensorProduct.basis (RatFunc ℚ) (Module.Basis.span hli)).equiv b
          (Equiv.refl S)).toLinearMap := by
      refine (Algebra.TensorProduct.basis (RatFunc ℚ) (Module.Basis.span hli)).ext fun i => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb,
        Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul,
        Submodule.subtype_apply, Module.Basis.span_apply]
    rw [key]
    exact LinearEquiv.bijective _
  · rintro ⟨hfree, hbij⟩
    obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := Crystal.regularAtZero) (M := L)
    let c : Module.Basis ι (RatFunc ℚ) V :=
      (Algebra.TensorProduct.basis (RatFunc ℚ) b).map (LinearEquiv.ofBijective _ hbij)
    have hc : ∀ i, c i = (b i : V) := fun i => by
      simp [c, Algebra.TensorProduct.basis_apply]
    have hrange : Set.range c = (fun x : L => (x : V)) '' Set.range b := by
      ext v
      simp [hc]
    refine ⟨Set.range c, c.linearIndependent.linearIndepOn_id, c.span_eq, ?_⟩
    rw [hrange]
    have h := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h.symm

end VectorSpace

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable {L : Submodule Crystal.regularAtZero M}

/-- The lattice of a crystal basis is a crystal lattice. -/
theorem isCrystalLattice_of_isCrystalBasis [Module ℚ M]
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : IsCrystalBasis R M L B) : IsCrystalLattice R M L :=
  ⟨h.lattice, h.weight_sum, h.stable_e, h.stable_f⟩

/-- The rank of a crystal lattice over `A₀` is the dimension of the module over `ℚ(q)`. -/
theorem finrank_eq_of_isCrystalLattice (h : IsCrystalLattice R M L) :
    Module.finrank Crystal.regularAtZero L = Module.finrank (RatFunc ℚ) M := by
  obtain ⟨hfree, hbij⟩ := (exists_basis_iff_free_and_bijective L).mp h.lattice
  rw [← Module.finrank_baseChange (R := RatFunc ℚ) (S := Crystal.regularAtZero) (M' := L)]
  exact (LinearEquiv.ofBijective _ hbij).finrank_eq

/-- A crystal lattice spans the module over `ℚ(q)`. -/
theorem span_eq_top_of_isCrystalLattice (h : IsCrystalLattice R M L) :
    Submodule.span (RatFunc ℚ) (L : Set M) = ⊤ := by
  obtain ⟨S, -, hS, hL⟩ := h.lattice
  refine top_le_iff.mp (hS ▸ Submodule.span_mono fun x hx => ?_)
  rw [hL]
  exact Submodule.subset_span hx

/-- The zero submodule is no crystal lattice of a nonzero module: it does not span. -/
theorem not_isCrystalLattice_bot [Nontrivial M] :
    ¬ IsCrystalLattice R M (⊥ : Submodule Crystal.regularAtZero M) := by
  intro h
  have h1 := span_eq_top_of_isCrystalLattice h
  rw [Submodule.bot_coe, Submodule.span_zero_singleton] at h1
  exact bot_ne_top h1

/-- A nonzero module is no crystal lattice of itself: it is not the `A₀`-span of a basis, since
`q⁻¹` times a member of the basis is not in that span. -/
theorem not_isCrystalLattice_top [Nontrivial M] :
    ¬ IsCrystalLattice R M (⊤ : Submodule Crystal.regularAtZero M) := by
  classical
  intro h
  obtain ⟨S, hS, hspan, hL⟩ := h.lattice
  obtain ⟨s, hs⟩ : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  let b : Module.Basis S (RatFunc ℚ) M := Module.Basis.mk hS (by rw [Subtype.range_coe, hspan])
  have hb : ∀ y (hy : y ∈ S),
      b.coord ⟨s, hs⟩ y = Finsupp.single (⟨y, hy⟩ : S) (1 : RatFunc ℚ) ⟨s, hs⟩ := fun y hy => by
    have h1 : b ⟨y, hy⟩ = y := by simp [b]
    rw [Module.Basis.coord_apply, ← Module.Basis.repr_self b ⟨y, hy⟩, h1]
  have key : ∀ x ∈ Submodule.span Crystal.regularAtZero S,
      b.coord ⟨s, hs⟩ x ∈ Crystal.regularAtZero := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => b.coord ⟨s, hs⟩ x ∈ Crystal.regularAtZero)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [hb y hy, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro a y _ hy
      rw [LinearMap.map_smul_of_tower]
      exact Crystal.regularAtZero.mul_mem a.2 hy
  have h1 := key ((RatFunc.X : RatFunc ℚ)⁻¹ • s) (hL ▸ Submodule.mem_top)
  rw [map_smul, hb s hs, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
  exact Crystal.inv_X_not_mem_regularAtZero h1

end Module

/-- The example of the source: for every Cartan datum, every weight lattice and every dominant
weight `lam`, the lattice `L(lam)` generated by the vectors `f̃_(i₁) ⋯ f̃_(i_l) u_lam` is a crystal
lattice of the integrable highest weight module `V(lam)`. -/
theorem isCrystalLattice_integrableModule {I : Type*} {C : CartanDatum I} {P : Type*}
    [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam) :
    IsCrystalLattice W.torusDatum (IntegrableModule W lam hlam)
      (IntegrableModule.crystalLattice W lam hlam) :=
  isCrystalLattice_of_isCrystalBasis (IntegrableModule.crystal_induction W lam hlam
    (motive := fun L B => IsCrystalBasis W.torusDatum (IntegrableModule W lam hlam) L B)
    ((IntegrableModule.RootForm.loopOutput C).isCrystalBasis_uqModule
      (IntegrableModule.labels W lam) W.torusDatum
      (IntegrableModule.eval_torus_root W lam hlam)))

/-- Kashiwara's operators must preserve the lattice.  On the two-dimensional module `V(lam)` of
quantum `𝔰𝔩₂`, `⟨h, lam⟩ = 1`, with the basis `u_lam`, `F u_lam`, the `A₀`-span of `u_lam` and
`q F u_lam` is no crystal lattice: it is the `A₀`-span of a basis of weight vectors and stable
under `ẽ`, but `f̃ u_lam = F u_lam` is not in it. -/
theorem not_isCrystalLattice_span_vector {I : Type*} [Unique I] {C : CartanDatum I} {P : Type*}
    [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)
    (h1 : W.coroot default lam = 1) :
    ¬ IsCrystalLattice (RootDatum.rootLattice C) (IntegrableModule W lam hlam)
      (Submodule.span Crystal.regularAtZero {IntegrableModule.vector W lam hlam,
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.theta C default •
          IntegrableModule.vector W lam hlam}) := by
  intro h
  exact ComplementaryLemmas.TwoDimensionalLattice.kashiwaraF_vector_notMem C
    (IntegrableModule.labels W lam)
    ((IntegrableModule.le_labels_iff W hlam default 1).mpr (by rw [h1, Nat.cast_one]))
    (h.stable_f default _ (Submodule.subset_span (Set.mem_insert _ _)))

/-- The lattice must be the sum of its parts in the weight spaces.  On the plane `ℚ(q)²` with the
torus `K_μ = diag(1, q ^ μ)` of a quantum group of rank zero, where there are no operators of
Kashiwara, the `A₀`-span of the two basis vectors is a crystal lattice. -/
theorem isCrystalLattice_torusPlane :
    IsCrystalLattice torusDatum TorusPlane TorusPlane.lattice := by
  have h := TorusPlane.isCrystalBasis_lattice 0
    (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum TorusPlane)
    (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum TorusPlane)
    (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) torusDatum TorusPlane)
    ⟨0, by rw [map_zero]; exact TorusPlane.vec_mem_weightSpace_zero 1⟩
    ⟨AddMonoidHom.id ℤ, TorusPlane.vec_mem_weightSpace_id 1⟩
    TorusPlane.lattice_le_iSup_weightSpace
  exact ⟨h.lattice, h.weight_sum, h.stable_e, h.stable_f⟩

/-- On the same plane the `A₀`-span of `(1, 1)` and `(0, q)` is the `A₀`-span of a basis, and there
is no operator of Kashiwara to respect, but it is no crystal lattice: its vectors `(a, b)` have
`a - b` in `q A₀`, so a weight vector in it has both coordinates in `q A₀`, and `(1, 1)` is no sum
of such vectors. -/
theorem not_isCrystalLattice_torusPlane_span :
    ¬ IsCrystalLattice torusDatum TorusPlane (Submodule.span Crystal.regularAtZero
      {TorusPlane.vec 1 1, TorusPlane.vec 0 RatFunc.X}) := by
  intro h
  have hsub : ∀ x ∈ Submodule.span Crystal.regularAtZero
      {TorusPlane.vec 1 1, TorusPlane.vec 0 RatFunc.X},
      ∃ a ∈ Crystal.regularAtZero, x 0 - x 1 = RatFunc.X * a := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      ∃ a ∈ Crystal.regularAtZero, x 0 - x 1 = RatFunc.X * a) ?_ ?_ ?_ ?_ hx
    · rintro _ (rfl | rfl)
      · exact ⟨0, zero_mem _, by
          rw [TorusPlane.vec_apply_zero, TorusPlane.vec_apply_one, sub_self, mul_zero]⟩
      · exact ⟨-1, neg_mem (one_mem _), by
          rw [TorusPlane.vec_apply_zero, TorusPlane.vec_apply_one]; ring⟩
    · exact ⟨0, zero_mem _, by rw [mul_zero]; exact sub_self _⟩
    · rintro x y _ _ ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      exact ⟨a + b, add_mem ha hb, by
        rw [TorusPlane.add_apply, TorusPlane.add_apply, mul_add, ← hx, ← hy]; ring⟩
    · rintro c x _ ⟨a, ha, hx⟩
      refine ⟨c * a, Crystal.regularAtZero.mul_mem c.2 ha, ?_⟩
      change (c : RatFunc ℚ) * x 0 - c * x 1 = _
      rw [← mul_sub, hx, mul_left_comm]
  have hmem : TorusPlane.vec 1 1 ∈ Submodule.span Crystal.regularAtZero
      {TorusPlane.vec 1 1, TorusPlane.vec 0 RatFunc.X} :=
    Submodule.subset_span (Set.mem_insert _ _)
  rw [h.weight_sum] at hmem
  have key : ∃ a ∈ Crystal.regularAtZero, TorusPlane.vec 1 1 0 = RatFunc.X * a := by
    refine Submodule.iSup_induction _ (motive := fun x : TorusPlane =>
      ∃ a ∈ Crystal.regularAtZero, x 0 = RatFunc.X * a) hmem ?_ ?_ ?_
    · rintro wt x ⟨hx, hxW⟩
      rcases TorusPlane.eq_zero_or_eq_zero_of_mem_weightSpace hxW with h0 | h0
      · exact ⟨0, zero_mem _, by rw [h0, mul_zero]⟩
      · obtain ⟨a, ha, e⟩ := hsub x hx
        exact ⟨a, ha, by rw [← e, h0, sub_zero]⟩
    · exact ⟨0, zero_mem _, by rw [mul_zero]; rfl⟩
    · rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      exact ⟨a + b, add_mem ha hb, by rw [TorusPlane.add_apply, hx, hy, mul_add]⟩
  obtain ⟨a, ha, e⟩ := key
  rw [TorusPlane.vec_apply_zero, ← map_one (algebraMap ℚ (RatFunc ℚ))] at e
  exact one_ne_zero (Crystal.rat_eq_zero_of_eq_X_mul ha e)

/-- The reduction `L / qL` of the lattice `L = A e₀ ⊕ A e₁`, with the structure of vector space
over `ℚ` given by the constants, has dimension `2`, the rank of `L`. -/
theorem finrank_crystalReductionModule :
    @Module.finrank ℚ _ _ _ (crystalReductionModule (Submodule.span (crystalBaseRing ℚ)
      (Set.range (Pi.basisFun (RatFunc ℚ) (Fin 2))))) = 2 := by
  let _ := crystalReductionModule (lattice 2)
  obtain ⟨hli, hspan⟩ := basis_crystal
  have hfin : crystal.Finite := (Set.finite_singleton _).insert _
  have hcard : crystal.ncard = 2 := Set.ncard_pair (mk_vec_ne (by decide))
  have key : Module.finrank ℚ (QuotSMulTop (crystalBaseRingX ℚ) (lattice 2)) = 2 := by
    rw [← finrank_top (R := ℚ), ← hspan]
    have : Fintype crystal := hfin.fintype
    rw [finrank_span_set_eq_card hli, ← Set.ncard_eq_toFinset_card', hcard]
  exact key

end QuantumGroup.CrystalLatticeSanity
