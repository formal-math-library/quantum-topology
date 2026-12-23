import Canon.Topology.ThreeManifold.HomologyCobordism.GraphGroup
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open scoped TensorProduct

namespace HomologyCobordism

/-- `ℤ^{2g}` with coordinates `inl i` (for `xᵢ`) and `inr i` (for `yᵢ`). -/
abbrev StdLattice (g : ℕ) : Type := Fin g ⊕ Fin g → ℤ

/-- The standard symplectic form `ω(a, b) = Σᵢ (a_{xᵢ} b_{yᵢ} - a_{yᵢ} b_{xᵢ})` on
`StdLattice g`. -/
def stdForm (g : ℕ) : StdLattice g →+ StdLattice g →+ ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun b => ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))) fun b c => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    fun a b => AddMonoidHom.ext fun c => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Pi.add_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- The standard `xᵢ`. -/
abbrev stdX (g : ℕ) (i : Fin g) : StdLattice g := Pi.single (.inl i) 1

/-- The standard `yᵢ`. -/
abbrev stdY (g : ℕ) (i : Fin g) : StdLattice g := Pi.single (.inr i) 1

/-- The `ZMod 2`-basis `1 ⊗ e_s` of `ZMod 2 ⊗[ℤ] StdLattice g`. -/
abbrev stdModTwoBasis (g : ℕ) : Module.Basis (Fin g ⊕ Fin g) (ZMod 2) (ZMod 2 ⊗[ℤ] StdLattice g) :=
  Algebra.TensorProduct.basis (ZMod 2) (Pi.basisFun ℤ (Fin g ⊕ Fin g))

/-- The standard basis `(x, y)` of `StdLattice g` is a symplectic basis of `stdForm g`. -/
theorem std_symplectic (g : ℕ) :
    LinearIndependent ℤ (Sum.elim (stdX g) (stdY g)) ∧
    Submodule.span ℤ (Set.range (Sum.elim (stdX g) (stdY g))) = ⊤ ∧
    ∀ i j, stdForm g (stdX g i) (stdX g j) = 0 ∧ stdForm g (stdY g i) (stdY g j) = 0 ∧
      stdForm g (stdX g i) (stdY g j) = if i = j then 1 else 0 := by
  have e : Sum.elim (stdX g) (stdY g) = ⇑(Pi.basisFun ℤ (Fin g ⊕ Fin g)) := by
    funext s; cases s <;> simp only [Sum.elim_inl, Sum.elim_inr, stdX, stdY, Pi.basisFun_apply]
  refine ⟨e ▸ (Pi.basisFun ℤ _).linearIndependent, e ▸ (Pi.basisFun ℤ _).span_eq, fun i j => ?_⟩
  simp only [stdForm, Finset.sum_sub_distrib, stdX, AddMonoidHom.mk'_apply, Pi.single_apply,
    Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    reduceCtorEq, Finset.sum_const_zero, sub_zero, stdY, Sum.inr.injEq, zero_sub, neg_zero,
    and_self]

/-- An exterior power `⋀ⁿ M` vanishes when `M` is spanned by fewer than `n` vectors. -/
theorem subsingleton_exteriorPower_of_card_lt {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] (n : ℕ) (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤)
    (hn : Fintype.card ι < n) : Subsingleton (⋀[R]^n M) := by
  have hbot : Submodule.span R
      (exteriorPower.ιMulti R n '' {a | Set.range a ⊆ Set.range v}) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, ha, rfl⟩
    choose σ hσ using fun k => ha (Set.mem_range_self k)
    obtain ⟨i, j, hij, h⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt σ (by rw [Fintype.card_fin]; exact hn)
    exact (exteriorPower.ιMulti R n).map_eq_zero_of_eq a (by rw [← hσ i, ← hσ j, h]) hij
  rw [exteriorPower.ιMulti_span_of_span (R := R) (n := n) (M := M) hv] at hbot
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ (⊥ : Submodule R (⋀[R]^n M)) := hbot ▸ Submodule.mem_top
  have hy : y ∈ (⊥ : Submodule R (⋀[R]^n M)) := hbot ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at hx hy
  rw [hx, hy]

/-- `H₂ = ℤ/2 ⊗ ℤ^{2g}` has `2^{2g}` elements. -/
theorem natCard_modTwo (g : ℕ) : Nat.card (ZMod 2 ⊗[ℤ] StdLattice g) = 2 ^ (g + g) := by
  rw [Nat.card_congr ((stdModTwoBasis g).repr.toEquiv.trans Finsupp.equivFunOnFinite),
    Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_sum, Fintype.card_fin]

/-- Disc (`H = 0`, not closed): `A_1(D²) = ℤ/2`, of order 2. -/
theorem degreeOneGraphGroup_disc : Nat.card (DegreeOneGraphGroup (StdLattice 0)) = 2 := by
  have := subsingleton_exteriorPower_of_card_lt (R := ℤ) 3 (Pi.basisFun ℤ (Fin 0 ⊕ Fin 0))
    (Pi.basisFun ℤ _).span_eq (by simp)
  have := subsingleton_exteriorPower_of_card_lt (R := ZMod 2) 2 (stdModTwoBasis 0)
    (stdModTwoBasis 0).span_eq (by simp)
  simp only [Nat.card_prod, Nat.card_unique, Nat.card_zmod]

/-- In `A_1(Σ)`, `Σ` not closed, the summands `∧²H₂ ⊕ H₂ ⊕ ℤ/2` are killed by 2. -/
theorem degreeOneGraphGroup_two_nsmul_snd (Λ : Type*) [AddCommGroup Λ]
    (a : DegreeOneGraphGroup Λ) : 2 • a.2 = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

/-- For `H = ℤ³` (`Σ` not closed), `A_1(Σ)` has an element of infinite order, the generator
`e₁ ∧ e₂ ∧ e₃` of `∧³H`. -/
theorem degreeOneGraphGroup_exists_infinite_order :
    ∃ a : DegreeOneGraphGroup (Fin 3 → ℤ), ¬ IsOfFinAddOrder a := by
  let b := Pi.basisFun ℤ (Fin 3)
  let s : Set.powersetCard (Fin 3) 3 := Set.powersetCard.ofCard (s := Finset.univ) (by simp)
  refine ⟨(exteriorPower.ιMulti_family ℤ 3 b s, 0, 0, 0), fun h => ?_⟩
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  have := congrArg
    (fun z : DegreeOneGraphGroup (Fin 3 → ℤ) => exteriorPower.ιMultiDual ℤ 3 b s z.1) h
  simp only [Prod.smul_mk, nsmul_zero, LinearMap.map_smul_of_tower,
    exteriorPower.ιMultiDual_apply_diag, Int.nsmul_eq_mul, mul_one, Prod.fst_zero, map_zero,
    Int.natCast_eq_zero] at this
  omega

/-- Sphere (`H = 0`, closed): `A_1(S²) = ℤ/2`, of order 2. -/
theorem closedDegreeOneGraphGroup_sphere :
    Nat.card (ClosedDegreeOneGraphGroup (StdLattice 0) (stdForm 0)) = 2 := by
  have := subsingleton_exteriorPower_of_card_lt (R := ℤ) 3 (Pi.basisFun ℤ (Fin 0 ⊕ Fin 0))
    (Pi.basisFun ℤ _).span_eq (by simp)
  have := subsingleton_exteriorPower_of_card_lt (R := ZMod 2) 2 (stdModTwoBasis 0)
    (stdModTwoBasis 0).span_eq (by simp)
  have : Subsingleton (⋀[ℤ]^3 (StdLattice 0) ⧸ symplecticWedgeSpan (StdLattice 0) (stdForm 0)) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.2 fun x _ => by
      rw [Subsingleton.elim x 0]; exact zero_mem _)
  have : Subsingleton (⋀[ZMod 2]^2 (ZMod 2 ⊗[ℤ] StdLattice 0) ⧸
      symplecticModTwoSpan (StdLattice 0) (stdForm 0)) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.2 fun x _ => by
      rw [Subsingleton.elim x 0]; exact zero_mem _)
  simp only [Nat.card_prod, Nat.card_unique, Nat.card_zmod]

/-- Torus (`H = ℤ²`, closed): `∧³H = 0` and `∧²H₂ = ℤ/2 · ω₂`, so `A_1(T²) = H₂ ⊕ ℤ/2` has
order 8. -/
theorem closedDegreeOneGraphGroup_torus :
    Nat.card (ClosedDegreeOneGraphGroup (StdLattice 1) (stdForm 1)) = 8 := by
  have := subsingleton_exteriorPower_of_card_lt (R := ℤ) 3 (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1))
    (Pi.basisFun ℤ _).span_eq (by simp)
  have : Subsingleton (⋀[ℤ]^3 (StdLattice 1) ⧸ symplecticWedgeSpan (StdLattice 1) (stdForm 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.2 fun x _ => by
      rw [Subsingleton.elim x 0]; exact zero_mem _)
  have hmem : exteriorPower.ιMulti (ZMod 2) 2
      ![stdModTwoBasis 1 (.inl 0), stdModTwoBasis 1 (.inr 0)]
      ∈ symplecticModTwoSpan (StdLattice 1) (stdForm 1) := by
    unfold symplecticModTwoSpan
    refine Submodule.subset_span ⟨1, stdX 1, stdY 1, (std_symplectic 1).1, (std_symplectic 1).2.1,
      (std_symplectic 1).2.2, ?_⟩
    simp only [Fin.isValue, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply,
      Finset.univ_unique, Fin.default_eq_zero, stdX, stdY, Finset.sum_singleton]
  have key : symplecticModTwoSpan (StdLattice 1) (stdForm 1) = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span (R := ZMod 2) (n := 2)
      (M := ZMod 2 ⊗[ℤ] StdLattice 1) (stdModTwoBasis 1).span_eq, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    choose σ hσ using fun k => ha (Set.mem_range_self k)
    obtain rfl : a = fun k => stdModTwoBasis 1 (σ k) := funext fun k => (hσ k).symm
    rcases h0 : σ 0 with i | i <;> rcases h1 : σ 1 with j | j <;>
      obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim j 0
    · rw [(exteriorPower.ιMulti (ZMod 2) 2).map_eq_zero_of_eq _ (i := 0) (j := 1)
        (by simp only [Fin.isValue, h0, h1, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply])
        (by decide)]
      exact zero_mem _
    · have e : (fun k => stdModTwoBasis 1 (σ k)) =
          ![stdModTwoBasis 1 (.inl 0), stdModTwoBasis 1 (.inr 0)] := by
        funext k; fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1,
            Algebra.TensorProduct.basis_apply, Pi.basisFun_apply, Nat.succ_eq_add_one,
            Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [e]; exact hmem
    · have e : (fun k => stdModTwoBasis 1 (σ k)) =
          ![stdModTwoBasis 1 (.inl 0), stdModTwoBasis 1 (.inr 0)] ∘ Equiv.swap 0 1 := by
        funext k; fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, h0, h1,
            Algebra.TensorProduct.basis_apply, Pi.basisFun_apply, Nat.succ_eq_add_one,
            Nat.reduceAdd, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [e, (exteriorPower.ιMulti (ZMod 2) 2).map_swap _ (by decide)]
      exact neg_mem hmem
    · rw [(exteriorPower.ιMulti (ZMod 2) 2).map_eq_zero_of_eq _ (i := 0) (j := 1)
        (by simp only [Fin.isValue, h0, h1, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply])
        (by decide)]
      exact zero_mem _
  have : Subsingleton (⋀[ZMod 2]^2 (ZMod 2 ⊗[ℤ] StdLattice 1) ⧸
      symplecticModTwoSpan (StdLattice 1) (stdForm 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr key
  simp only [Nat.card_prod, Nat.card_unique, natCard_modTwo, Nat.card_zmod]
  norm_num

/-- Genus 2: `x₁ ∧ y₁ ∧ x₂ = ω ∧ x₂` lies in `ω ∧ H`, so its class in `A_1(Σ₂)` is zero. -/
theorem symplecticWedgeSpan_genusTwo :
    exteriorPower.ιMulti ℤ 3 ![stdX 2 0, stdY 2 0, stdX 2 1] ∈
      symplecticWedgeSpan (StdLattice 2) (stdForm 2) := by
  have hz : ∑ i, exteriorPower.ιMulti ℤ 3 ![stdX 2 i, stdY 2 i, stdX 2 1] ∈
      symplecticWedgeSpan (StdLattice 2) (stdForm 2) := by
    unfold symplecticWedgeSpan
    exact Submodule.subset_span ⟨2, stdX 2, stdY 2, stdX 2 1, (std_symplectic 2).1,
      (std_symplectic 2).2.1, (std_symplectic 2).2.2, rfl⟩
  rwa [Fin.sum_univ_two, (exteriorPower.ιMulti ℤ 3).map_eq_zero_of_eq
    ![stdX 2 1, stdY 2 1, stdX 2 1] (i := 0) (j := 2) rfl (by decide), add_zero] at hz

/-- A `ℤ`-basis `(x, y)` of `StdLattice g'` indexed by `Fin g ⊕ Fin g` has `g = g'`: the rank
forces the genus. -/
theorem card_eq_of_symplectic {g g' : ℕ} (x y : Fin g → StdLattice g')
    (hli : LinearIndependent ℤ (Sum.elim x y))
    (hsp : Submodule.span ℤ (Set.range (Sum.elim x y)) = ⊤) : g = g' := by
  have := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)
  rw [Module.finrank_fintype_fun_eq_card] at this
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- `stdForm g` is antisymmetric. -/
theorem stdForm_swap (g : ℕ) (a b : StdLattice g) : stdForm g b a = -stdForm g a b := by
  simp only [stdForm, AddMonoidHom.mk'_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The `i`-th mod-2 minor `a ∧ b ↦ a_{xᵢ} b_{yᵢ} - a_{yᵢ} b_{xᵢ}` on `ZMod 2 ⊗[ℤ] StdLattice g`,
in the coordinates of `stdModTwoBasis g`. -/
def modTwoMinor (g : ℕ) (i : Fin g) :
    (ZMod 2 ⊗[ℤ] StdLattice g) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2 :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi (R := ZMod 2)
    (φ := fun _ : Fin 2 => ZMod 2) ![(stdModTwoBasis g).coord (.inl i),
      (stdModTwoBasis g).coord (.inr i)])

/-- On reductions of lattice vectors, the `i`-th mod-2 minor is the `i`-th term of `stdForm`
mod 2. -/
theorem modTwoMinor_tmul (g : ℕ) (i : Fin g) (a b : StdLattice g) :
    modTwoMinor g i ![(1 : ZMod 2) ⊗ₜ[ℤ] a, (1 : ZMod 2) ⊗ₜ[ℤ] b] =
      ((a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i) : ℤ) : ZMod 2) := by
  simp only [modTwoMinor, AlternatingMap.compLinearMap_apply]
  change Matrix.det (Matrix.of fun k l => _) = _
  rw [Matrix.det_fin_two]
  simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Module.Basis.coord_apply, Algebra.TensorProduct.basis_repr_tmul,
    algebraMap_int_eq, Int.coe_castRingHom, one_smul, Finsupp.mapRange_apply, Pi.basisFun_repr,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_sub, Int.cast_mul]

/-- Genus 2, exclusion: `(1 ⊗ x₁) ∧ (1 ⊗ y₁) ∉ (ω₂)`, so `(∧²H₂)/(ω₂) ≠ 0`. The parity
`a ∧ b ↦ ω(a, b) mod 2` sends `ω₂` of every symplectic basis to `g = 2 = 0` (the rank forces
`g = 2`) and the test element to `1`. -/
theorem symplecticModTwoSpan_genusTwo_not_mem :
    exteriorPower.ιMulti (ZMod 2) 2 ![(1 : ZMod 2) ⊗ₜ[ℤ] stdX 2 0, (1 : ZMod 2) ⊗ₜ[ℤ] stdY 2 0]
      ∉ symplecticModTwoSpan (StdLattice 2) (stdForm 2) := by
  set F := exteriorPower.alternatingMapLinearEquiv (modTwoMinor 2 0 + modTwoMinor 2 1)
  have hF : ∀ a b : StdLattice 2, F (exteriorPower.ιMulti (ZMod 2) 2
      ![(1 : ZMod 2) ⊗ₜ[ℤ] a, (1 : ZMod 2) ⊗ₜ[ℤ] b]) = (stdForm 2 a b : ZMod 2) := by
    intro a b
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.add_apply,
      modTwoMinor_tmul, modTwoMinor_tmul, ← Int.cast_add]
    simp only [Fin.isValue, Int.cast_add, Int.cast_sub, Int.cast_mul, stdForm,
      Finset.sum_sub_distrib, Fin.sum_univ_two, AddMonoidHom.mk'_apply]
    ring
  have hle : symplecticModTwoSpan (StdLattice 2) (stdForm 2) ≤ LinearMap.ker F := by
    unfold symplecticModTwoSpan
    rw [Submodule.span_le]
    rintro _ ⟨g, x, y, hli, hsp, hω, rfl⟩
    obtain rfl := card_eq_of_symplectic x y hli hsp
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, hF, (hω _ _).2.2, if_true]
    decide
  intro h
  have := hF (stdX 2 0) (stdY 2 0) ▸ LinearMap.mem_ker.mp (hle h)
  simp only [stdForm, Finset.sum_sub_distrib, Fin.sum_univ_two, Fin.isValue,
    AddMonoidHom.mk'_apply, Pi.single_eq_same, one_mul, ne_eq, Sum.inl.injEq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, add_zero, reduceCtorEq, sub_zero,
    Int.cast_one] at this

/-- The alternating form `e^{x₁} ∧ e^{y₁} ∧ e^{x₂}` (`k = 0`) or `e^{x₃} ∧ e^{y₃} ∧ e^{x₂}`
(`k = 2`) on `StdLattice 3`, a `3 × 3` minor in the coordinates `(x_{k+1}, y_{k+1}, x₂)`. -/
def wedgeMinor (k : Fin 3) : StdLattice 3 [⋀^Fin 3]→ₗ[ℤ] ℤ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi (R := ℤ) (φ := fun _ : Fin 3 => ℤ)
    ![LinearMap.proj (.inl k), LinearMap.proj (.inr k), LinearMap.proj (.inl 1)])

/-- The sum of the two minors is the contraction
`a ∧ b ∧ c ↦ ω(a, b) ℓ(c) - ω(a, c) ℓ(b) + ω(b, c) ℓ(a)` followed by the coordinate
`ℓ = ω(·, y₂)`, i.e. `ℓ(v) = v_{x₂}`. -/
theorem wedgeMinor_add_apply (a b c : StdLattice 3) :
    (wedgeMinor 0 + wedgeMinor 2) ![a, b, c] =
      stdForm 3 a b * stdForm 3 c (stdY 3 1) - stdForm 3 a c * stdForm 3 b (stdY 3 1) +
        stdForm 3 b c * stdForm 3 a (stdY 3 1) := by
  simp only [AlternatingMap.add_apply, wedgeMinor, AlternatingMap.compLinearMap_apply]
  change Matrix.det (Matrix.of fun k l => _) + Matrix.det (Matrix.of fun k l => _) = _
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Fin.isValue, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, Matrix.of_apply,
    Matrix.cons_val_zero, LinearMap.coe_proj, Function.eval, Matrix.cons_val_one, Matrix.cons_val,
    stdForm, Finset.sum_sub_distrib, Fin.sum_univ_three, AddMonoidHom.mk'_apply, ne_eq,
    Sum.inr.injEq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
    Pi.single_eq_same, mul_one, zero_add, Fin.reduceEq, add_zero, reduceCtorEq, sub_zero]
  ring

/-- For a symplectic basis `(x, y)` of `stdForm n`,
`Σᵢ (ω(xᵢ, h) ω(yᵢ, u) - ω(yᵢ, h) ω(xᵢ, u)) = ω(h, u)`: the expansion of `h` in the basis. -/
theorem sum_stdForm_symplectic {g n : ℕ} (x y : Fin g → StdLattice n)
    (hsp : Submodule.span ℤ (Set.range (Sum.elim x y)) = ⊤)
    (hω : ∀ i j, stdForm n (x i) (x j) = 0 ∧ stdForm n (y i) (y j) = 0 ∧
      stdForm n (x i) (y j) = if i = j then 1 else 0) (u h : StdLattice n) :
    ∑ i, (stdForm n (x i) h * stdForm n (y i) u - stdForm n (y i) h * stdForm n (x i) u) =
      stdForm n h u := by
  have hh : h ∈ Submodule.span ℤ (Set.range (Sum.elim x y)) := hsp ▸ Submodule.mem_top
  induction hh using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, rfl⟩ := hs
    cases s with
    | inl j =>
      have e : ∀ i, stdForm n (y i) (x j) = -(if j = i then 1 else 0) := fun i => by
        rw [stdForm_swap, (hω j i).2.2]
      simp only [Sum.elim_inl, (hω _ _).1, zero_mul, e, neg_mul, ite_mul, one_mul,
        sub_neg_eq_add, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | inr j =>
      simp only [Sum.elim_inr, (hω _ _).2.2, ite_mul, one_mul, zero_mul, (hω _ _).2.1, sub_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | zero =>
    simp only [map_zero, zero_mul, sub_self, Finset.sum_const_zero, AddMonoidHom.zero_apply]
  | add a b _ _ ha hb =>
    simp only [map_add, AddMonoidHom.add_apply, add_mul, ← ha, ← hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | smul r a _ ha =>
    simp only [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, ← ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Genus 3, exclusion: `x₁ ∧ x₂ ∧ y₁ ∉ ω ∧ H`, so `(∧³H)/(ω ∧ H) ≠ 0`. The contraction
`a ∧ b ∧ c ↦ ω(a, b) c - ω(a, c) b + ω(b, c) a`, read in the coordinate `x₂` and reduced mod 2,
sends `ω ∧ h` to `(g - 1) h_{x₂} = 2 h_{x₂} = 0` (the rank forces `g = 3`) and the test element
to `-1 ≠ 0`. -/
theorem symplecticWedgeSpan_genusThree_not_mem :
    exteriorPower.ιMulti ℤ 3 ![stdX 3 0, stdX 3 1, stdY 3 0] ∉
      symplecticWedgeSpan (StdLattice 3) (stdForm 3) := by
  set F := (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
    exteriorPower.alternatingMapLinearEquiv (wedgeMinor 0 + wedgeMinor 2)
  have hF : ∀ a b c : StdLattice 3, F (exteriorPower.ιMulti ℤ 3 ![a, b, c]) =
      (((wedgeMinor 0 + wedgeMinor 2) ![a, b, c] : ℤ) : ZMod 2) := by
    intro a b c
    rw [LinearMap.comp_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have hle : symplecticWedgeSpan (StdLattice 3) (stdForm 3) ≤ LinearMap.ker F := by
    unfold symplecticWedgeSpan
    rw [Submodule.span_le]
    rintro _ ⟨g, x, y, h, hli, hsp, hω, rfl⟩
    obtain rfl := card_eq_of_symplectic x y hli hsp
    have e : ∀ i, (wedgeMinor 0 + wedgeMinor 2) ![x i, y i, h] = stdForm 3 h (stdY 3 1) -
        (stdForm 3 (x i) h * stdForm 3 (y i) (stdY 3 1) -
          stdForm 3 (y i) h * stdForm 3 (x i) (stdY 3 1)) := by
      intro i
      rw [wedgeMinor_add_apply, (hω i i).2.2, if_pos rfl]
      ring
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    simp only [hF, e, ← Int.cast_sum, Finset.sum_sub_distrib,
      sum_stdForm_symplectic x y hsp hω, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [show (3 : ℕ) • stdForm 3 h (stdY 3 1) - stdForm 3 h (stdY 3 1) =
      2 * stdForm 3 h (stdY 3 1) by rw [nsmul_eq_mul]; push_cast; ring]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  intro hmem
  have := hF _ _ _ ▸ LinearMap.mem_ker.mp (hle hmem)
  rw [wedgeMinor_add_apply] at this
  simp only [stdForm, Finset.sum_sub_distrib, Fin.sum_univ_three, Fin.isValue,
    AddMonoidHom.mk'_apply, Pi.single_eq_same, one_mul, ne_eq, Sum.inl.injEq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, add_zero, Fin.reduceEq, reduceCtorEq,
    sub_zero, Sum.inr.injEq, zero_sub, neg_zero, mul_zero, zero_ne_one, zero_add, mul_one,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two] at this

end HomologyCobordism
