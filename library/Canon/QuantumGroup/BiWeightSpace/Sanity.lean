import Canon.QuantumGroup.BiWeightSpace
import Canon.Lemmas.ComplementaryLemmas.BiWeight.RankOne
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for the bi-weight spaces of the Hopf dual

* The assumption on the Cartan datum: the form is the only one with
  `(α_i | γ) = d i * ⟨γ, α_i^∨⟩`; every Cartan matrix of finite type has symmetrizers for which it
  is integral on the weight lattice; for `𝔰𝔩₂` these are the even ones; affine `𝔰𝔩₂` has none.
* The bi-weight spaces `Uq.biWeightSpace k q hC γ δ` are tested on the matrix coefficients of the
  vector representation of quantum `𝔰𝔩₂` (`Uq.vectorCoeff`), on the counit, and through their
  behaviour under the simple root vectors `E i`, `F i` and the elements `K (α_i)`.
-/

namespace QuantumGroup

namespace BiWeightSpaceSanity

open ComplementaryLemmas.BiWeight LatticeDatum

/-! ### The form on the weight lattice -/

section Form

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : HasIntegralForm C)

include hC in
theorem index_ne_zero : C.index ≠ 0 :=
  C.index_ne_zero hC.1

/-- The form is the quotient of the scaled form by the determinant of the Cartan matrix. -/
theorem index_mul_form (x y : I → ℤ) : C.index * hC.form x y = C.scaledWeightForm x y := by
  rw [HasIntegralForm.form, Int.divExact_eq_ediv, Int.mul_ediv_cancel' (hC.2 x y)]

/-- The form is symmetric. -/
theorem form_comm (x y : I → ℤ) : hC.form x y = hC.form y x :=
  mul_left_cancel₀ (index_ne_zero hC) (by
    rw [index_mul_form, index_mul_form, C.scaledWeightForm_comm])

/-- The form is additive in the first slot. -/
theorem form_add_left (x x' y : I → ℤ) :
    hC.form (x + x') y = hC.form x y + hC.form x' y :=
  mul_left_cancel₀ (index_ne_zero hC) (by
    rw [mul_add, index_mul_form, index_mul_form, index_mul_form, C.scaledWeightForm_add_left])

/-- The form is additive in the second slot. -/
theorem form_add_right (x y y' : I → ℤ) :
    hC.form x (y + y') = hC.form x y + hC.form x y' := by
  rw [form_comm, form_add_left, form_comm hC y, form_comm hC y']

/-- The form vanishes when its first slot is `0`. -/
theorem form_zero_left (γ : I → ℤ) : hC.form 0 γ = 0 := by
  simpa using form_add_left hC 0 0 γ

/-- The form vanishes when its second slot is `0`. -/
theorem form_zero_right (ν : I → ℤ) : hC.form ν 0 = 0 := by
  rw [form_comm, form_zero_left]

/-- The form of the source: `(α_i | γ) = d i * ⟨γ, α_i^∨⟩`. -/
theorem form_root_left (i : I) (γ : I → ℤ) :
    hC.form ((weightLattice C).root i) γ = (C.d i : ℤ) * γ i :=
  mul_left_cancel₀ (index_ne_zero hC) (by
    rw [index_mul_form]
    exact C.scaledWeightForm_simpleRoot_left i γ)

theorem form_root_right (i : I) (γ : I → ℤ) :
    hC.form γ ((weightLattice C).root i) = (C.d i : ℤ) * γ i := by
  rw [form_comm, form_root_left]

theorem form_sub_right (x y y' : I → ℤ) :
    hC.form x (y - y') = hC.form x y - hC.form x y' := by
  rw [eq_sub_iff_add_eq, ← form_add_right, sub_add_cancel]

/-- The form is invariant under the simple reflections. -/
theorem form_simpleReflection (i : I) (x y : I → ℤ) :
    hC.form (C.simpleReflection i x) (C.simpleReflection i y) = hC.form x y :=
  mul_left_cancel₀ (index_ne_zero hC) (by
    rw [index_mul_form, index_mul_form, C.scaledWeightForm_simpleReflection])

/-- The form is the only one that is additive in the first slot and has
`(α_i | γ) = d i * ⟨γ, α_i^∨⟩`. -/
theorem eq_form (γ : I → ℤ) (B : (I → ℤ) →+ ℤ)
    (hB : ∀ i, B ((weightLattice C).root i) = (C.d i : ℤ) * γ i) (x : I → ℤ) :
    B x = hC.form x γ := by
  let D : (I → ℤ) →+ ℤ := B - AddMonoidHom.mk' (hC.form · γ) fun x x' => form_add_left hC x x' γ
  have h1 (i : I) : D (C.simpleRoot i) = 0 :=
    sub_eq_zero.2 ((hB i).trans (form_root_left hC i γ).symm)
  have h2 : C.index • x = C.toWeight (C.cartan.adjugate.mulVec x) := by
    ext i
    have h := congrFun (Matrix.mulVec_mulVec x C.cartan C.cartan.adjugate) i
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    rw [CartanDatum.toWeight_apply]
    exact h.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have h3 : C.index * D x = 0 := by
    rw [← smul_eq_mul, ← map_zsmul, h2, CartanDatum.toWeight, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, h1, smul_zero]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (index_ne_zero hC))

/-- Every Cartan matrix of finite type has symmetrizers for which the form is integral on the weight
lattice, as the source assumes: multiply the given ones by the determinant of the matrix. -/
theorem exists_hasIntegralForm {C : CartanDatum I} (hC : C.IsFiniteType) :
    ∃ C' : CartanDatum I, C'.cartan = C.cartan ∧ HasIntegralForm C' := by
  have h0 : 0 < C.index.natAbs := Int.natAbs_pos.2 (C.index_ne_zero hC)
  let C' : CartanDatum I :=
    { C with
      d := fun i => C.index.natAbs * C.d i
      d_pos := fun i => mul_pos h0 (C.d_pos i)
      symm := fun i j => by
        push_cast
        rw [mul_assoc, C.symm i j, mul_assoc] }
  have hd (i : I) : (C'.d i : ℤ) = C.index.natAbs * C.d i := Nat.cast_mul _ _
  refine ⟨C', rfl, fun β hβ => ?_, fun x y => ?_⟩
  · have h1 : C'.rootNorm β = C.index.natAbs * C.rootNorm β := by
      rw [CartanDatum.rootNorm, CartanDatum.rootNorm, CartanDatum.form, CartanDatum.form,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hd, show C'.toWeight β = C.toWeight β from rfl]
        ring
    exact h1 ▸ mul_pos (Int.natCast_pos.2 h0) (hC β hβ)
  · have h1 : C'.scaledWeightForm x y = C.index.natAbs * C.scaledWeightForm x y := by
      rw [CartanDatum.scaledWeightForm_eq_sum, CartanDatum.scaledWeightForm_eq_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hd, show C'.cartan = C.cartan from rfl]
        ring
    exact h1 ▸ (Int.dvd_natAbs.2 dvd_rfl : C.index ∣ C.index.natAbs).mul_right _

end Form

/-- For `𝔰𝔩₂` the form is integral on the weight lattice exactly when the symmetrizer is even. -/
theorem hasIntegralForm_rankOneFin_iff (n : ℕ) :
    HasIntegralForm (CartanDatum.rankOneFin n) ↔ Even (n + 1) := by
  refine ⟨fun h => ?_, fun h => ⟨isFiniteType_rankOneFin n, index_dvd_rankOneFin h⟩⟩
  have h1 := h.2 (fun _ => 1) fun _ => 1
  rw [CartanDatum.index_rankOneFin, CartanDatum.scaledWeightForm_rankOneFin, mul_one, mul_one] at h1
  exact even_iff_two_dvd.2 (by exact_mod_cast h1)

/-- Affine `𝔰𝔩₂` is excluded, whatever its symmetrizers. -/
theorem not_hasIntegralForm_affineA1 (C : CartanDatum (Fin 2))
    (h : C.cartan = CartanDatum.affineA1.cartan) : ¬HasIntegralForm C := fun hC =>
  index_ne_zero hC (by rw [CartanDatum.index, h]; decide)

/-! ### The bi-weight spaces -/

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] (q : kˣ)
  {C : CartanDatum I} (hC : HasIntegralForm C)

/-- Membership in the bi-weight space, spelled out on elements: `f` lies in the Hopf dual and
`f (K ν * u * K μ) = q ^ ((ν | γ) + (μ | δ)) * f u` for all weights `ν`, `μ` and all `u`. -/
theorem mem_biWeightSpace_iff (γ δ : I → ℤ)
    (f : Module.Dual k (Uq k q (weightLattice C))) :
    f ∈ Uq.biWeightSpace k q hC γ δ ↔
      f ∈ Algebra.restrictedDual k (Uq k q (weightLattice C)) ∧
        ∀ (ν μ : I → ℤ) (u : Uq k q (weightLattice C)),
          f (Uq.K k q (weightLattice C) ν * u * Uq.K k q (weightLattice C) μ) =
            ((q ^ hC.form ν γ : kˣ) : k) * ((q ^ hC.form μ δ : kˣ) : k) * f u := by
  simp only [Uq.biWeightSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    LinearMap.ext_iff, Algebra.regularBimoduleAction_apply, smul_eq_mul, zpow_add,
    Units.val_mul, mul_assoc]

/-- The bi-weight spaces lie in the Hopf dual. -/
theorem biWeightSpace_le_restrictedDual (γ δ : I → ℤ) :
    Uq.biWeightSpace k q hC γ δ ≤ Algebra.restrictedDual k (Uq k q (weightLattice C)) :=
  inf_le_left

/-- The Hopf dual is stable under the regular bimodule action. -/
theorem regularBimoduleAction_mem_restrictedDual {A : Type*} [Ring A] [Algebra k A] (Y X : A)
    {f : Module.Dual k A} (hf : f ∈ Algebra.restrictedDual k A) :
    Algebra.regularBimoduleAction k Y X f ∈ Algebra.restrictedDual k A := by
  obtain ⟨J, hJ, hfin, h0⟩ := hf
  refine ⟨J, hJ, hfin, fun a ha => ?_⟩
  rw [Algebra.regularBimoduleAction_apply]
  exact h0 _ (J.mul_mem_left X (J.mul_mem_right Y ha))

/-- The source's form, `(α_i | γ) = d i * ⟨γ, α_i^∨⟩`, read on a bi-weight vector: left
multiplication by `K (α_i)` multiplies `f ∈ U°_{γ,δ}` by `q ^ (d i * γ i)`. -/
theorem apply_K_root_mul {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) (u : Uq k q (weightLattice C)) :
    f (Uq.K k q (weightLattice C) ((weightLattice C).root i) * u) =
      ((q ^ ((C.d i : ℤ) * γ i) : kˣ) : k) * f u := by
  have h := ((mem_biWeightSpace_iff k q hC γ δ f).1 hf).2 ((weightLattice C).root i) 0 u
  rwa [Uq.K_zero, mul_one, form_root_left hC, form_zero_left, zpow_zero, Units.val_one,
    mul_one] at h

/-- Right multiplication by `K (α_i)` multiplies `f ∈ U°_{γ,δ}` by `q ^ (d i * δ i)`. -/
theorem apply_mul_K_root {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) (u : Uq k q (weightLattice C)) :
    f (u * Uq.K k q (weightLattice C) ((weightLattice C).root i)) =
      ((q ^ ((C.d i : ℤ) * δ i) : kˣ) : k) * f u := by
  have h := ((mem_biWeightSpace_iff k q hC γ δ f).1 hf).2 0 ((weightLattice C).root i) u
  rwa [Uq.K_zero, one_mul, form_root_left hC, form_zero_left, zpow_zero, Units.val_one,
    one_mul] at h

/-- The form is invariant under the Weyl group, read on a bi-weight vector: `(s_i ν | γ)` is
`(ν | s_i γ)` for a simple reflection `s_i`, so `K (s_i ν)` multiplies `f ∈ U°_{γ,δ}` on the left
by `q ^ (ν | s_i γ)`. -/
theorem apply_K_simpleReflection_mul {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) (ν : I → ℤ) (u : Uq k q (weightLattice C)) :
    f (Uq.K k q (weightLattice C) (C.simpleReflection i ν) * u) =
      ((q ^ hC.form ν (C.simpleReflection i γ) : kˣ) : k) * f u := by
  have h := ((mem_biWeightSpace_iff k q hC γ δ f).1 hf).2 (C.simpleReflection i ν) 0 u
  have h1 : hC.form (C.simpleReflection i ν) γ = hC.form ν (C.simpleReflection i γ) := by
    rw [← form_simpleReflection hC i (C.simpleReflection i ν) γ, C.simpleReflection_involutive i]
  rwa [Uq.K_zero, mul_one, form_zero_left, zpow_zero, Units.val_one, mul_one, h1] at h

/-- The left action of `E i` raises the second weight by the simple root `α_i`:
`E i • U°_{γ,δ} ⊆ U°_{γ,δ+α_i}`, where `(E i • f) u = f (u * E i)`. -/
theorem regularBimoduleAction_E_mem {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) :
    Algebra.regularBimoduleAction k (Uq.E k q (weightLattice C) i) 1 f ∈
      Uq.biWeightSpace k q hC γ (δ + (weightLattice C).root i) := by
  rw [mem_biWeightSpace_iff] at hf ⊢
  refine ⟨regularBimoduleAction_mem_restrictedDual k _ _ hf.1, fun ν μ u => ?_⟩
  have h1 : Uq.K k q (weightLattice C) ν * u * Uq.K k q (weightLattice C) μ *
      Uq.E k q (weightLattice C) i = ((q ^ ((C.d i : ℤ) * μ i) : kˣ) : k) •
        (Uq.K k q (weightLattice C) ν * (u * Uq.E k q (weightLattice C) i) *
          Uq.K k q (weightLattice C) μ) := by
    rw [mul_assoc, Uq.K_mul_E, weightLattice_pairing]
    simp only [mul_smul_comm, mul_assoc]
  rw [Algebra.regularBimoduleAction_apply, Algebra.regularBimoduleAction_apply, one_mul, one_mul,
    h1, map_smul, hf.2, form_add_right, form_root_right, zpow_add, Units.val_mul, smul_eq_mul]
  ring

/-- The right action of `F i` raises the first weight by the simple root `α_i`:
`U°_{γ,δ} • F i ⊆ U°_{γ+α_i,δ}`, where `(f • F i) u = f (F i * u)`. -/
theorem regularBimoduleAction_F_mem {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) :
    Algebra.regularBimoduleAction k 1 (Uq.F k q (weightLattice C) i) f ∈
      Uq.biWeightSpace k q hC (γ + (weightLattice C).root i) δ := by
  rw [mem_biWeightSpace_iff] at hf ⊢
  refine ⟨regularBimoduleAction_mem_restrictedDual k _ _ hf.1, fun ν μ u => ?_⟩
  have h0 : ((q ^ ((C.d i : ℤ) * ν i) : kˣ) : k) • (Uq.K k q (weightLattice C) ν *
      Uq.F k q (weightLattice C) i) = Uq.F k q (weightLattice C) i *
        Uq.K k q (weightLattice C) ν := by
    rw [Uq.K_mul_F, weightLattice_pairing, smul_smul, ← Units.val_mul, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have h1 : Uq.F k q (weightLattice C) i * (Uq.K k q (weightLattice C) ν * u *
      Uq.K k q (weightLattice C) μ) = ((q ^ ((C.d i : ℤ) * ν i) : kˣ) : k) •
        (Uq.K k q (weightLattice C) ν * (Uq.F k q (weightLattice C) i * u) *
          Uq.K k q (weightLattice C) μ) := by
    rw [← mul_assoc, ← mul_assoc, ← h0]
    simp only [smul_mul_assoc, mul_assoc]
  rw [Algebra.regularBimoduleAction_apply, Algebra.regularBimoduleAction_apply, mul_one, mul_one,
    h1, map_smul, hf.2, form_add_right, form_root_right, zpow_add, Units.val_mul, smul_eq_mul]
  ring

/-- The left action of `F i` lowers the second weight by the simple root `α_i`:
`F i • U°_{γ,δ} ⊆ U°_{γ,δ-α_i}`, where `(F i • f) u = f (u * F i)`. -/
theorem regularBimoduleAction_F_left_mem {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) :
    Algebra.regularBimoduleAction k (Uq.F k q (weightLattice C) i) 1 f ∈
      Uq.biWeightSpace k q hC γ (δ - (weightLattice C).root i) := by
  rw [mem_biWeightSpace_iff] at hf ⊢
  refine ⟨regularBimoduleAction_mem_restrictedDual k _ _ hf.1, fun ν μ u => ?_⟩
  have h1 : Uq.K k q (weightLattice C) ν * u * Uq.K k q (weightLattice C) μ *
      Uq.F k q (weightLattice C) i = ((q ^ (-((C.d i : ℤ) * μ i)) : kˣ) : k) •
        (Uq.K k q (weightLattice C) ν * (u * Uq.F k q (weightLattice C) i) *
          Uq.K k q (weightLattice C) μ) := by
    rw [mul_assoc, Uq.K_mul_F, weightLattice_pairing]
    simp only [mul_smul_comm, mul_assoc]
  rw [Algebra.regularBimoduleAction_apply, Algebra.regularBimoduleAction_apply, one_mul, one_mul,
    h1, map_smul, hf.2, form_sub_right, form_root_right, sub_eq_add_neg, zpow_add, Units.val_mul,
    smul_eq_mul]
  ring

/-- The right action of `E i` lowers the first weight by the simple root `α_i`:
`U°_{γ,δ} • E i ⊆ U°_{γ-α_i,δ}`, where `(f • E i) u = f (E i * u)`. -/
theorem regularBimoduleAction_E_right_mem {γ δ : I → ℤ}
    {f : Module.Dual k (Uq k q (weightLattice C))} (hf : f ∈ Uq.biWeightSpace k q hC γ δ)
    (i : I) :
    Algebra.regularBimoduleAction k 1 (Uq.E k q (weightLattice C) i) f ∈
      Uq.biWeightSpace k q hC (γ - (weightLattice C).root i) δ := by
  rw [mem_biWeightSpace_iff] at hf ⊢
  refine ⟨regularBimoduleAction_mem_restrictedDual k _ _ hf.1, fun ν μ u => ?_⟩
  have h0 : ((q ^ (-((C.d i : ℤ) * ν i)) : kˣ) : k) • (Uq.K k q (weightLattice C) ν *
      Uq.E k q (weightLattice C) i) = Uq.E k q (weightLattice C) i *
        Uq.K k q (weightLattice C) ν := by
    rw [Uq.K_mul_E, weightLattice_pairing, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have h1 : Uq.E k q (weightLattice C) i * (Uq.K k q (weightLattice C) ν * u *
      Uq.K k q (weightLattice C) μ) = ((q ^ (-((C.d i : ℤ) * ν i)) : kˣ) : k) •
        (Uq.K k q (weightLattice C) ν * (Uq.E k q (weightLattice C) i * u) *
          Uq.K k q (weightLattice C) μ) := by
    rw [← mul_assoc, ← mul_assoc, ← h0]
    simp only [smul_mul_assoc, mul_assoc]
  rw [Algebra.regularBimoduleAction_apply, Algebra.regularBimoduleAction_apply, mul_one, mul_one,
    h1, map_smul, hf.2, form_sub_right, form_root_right, sub_eq_add_neg, zpow_add, Units.val_mul,
    smul_eq_mul]
  ring

/-- Bi-weight spaces of different pairs of weights meet in `0`, for a Cartan matrix of finite
type and `q` not a root of unity: the bi-weight of a nonzero vector is determined. -/
theorem biWeightSpace_inf_eq_bot (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1)
    {γ δ γ' δ' : I → ℤ} (h : (γ, δ) ≠ (γ', δ')) :
    Uq.biWeightSpace k q hC γ δ ⊓ Uq.biWeightSpace k q hC γ' δ' = ⊥ := by
  have key : ∀ (a b : ℤ) (x y : k), a ≠ b → x = ((q ^ a : kˣ) : k) * y →
      x = ((q ^ b : kˣ) : k) * y → y = 0 := by
    intro a b x y hab h1 h2
    by_contra hy
    have h3 : ((q ^ a : kˣ) : k) = ((q ^ b : kˣ) : k) :=
      mul_right_cancel₀ hy (h1.symm.trans h2)
    have h4 : q ^ (a - b) = 1 := by
      rw [zpow_sub, Units.ext h3, mul_inv_cancel]
    exact hq _ (sub_ne_zero.2 hab) h4
  have hd : ∀ i, (C.d i : ℤ) ≠ 0 := fun i => by exact_mod_cast (C.d_pos i).ne'
  refine (Submodule.eq_bot_iff _).2 fun f hf => LinearMap.ext fun u => ?_
  obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
  by_cases hγ : γ = γ'
  · have hδ : δ ≠ δ' := fun hδ => h (by rw [hγ, hδ])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hδ
    exact key _ _ _ _ (fun e => hi (mul_left_cancel₀ (hd i) e))
      (apply_mul_K_root k q hC hf1 i u) (apply_mul_K_root k q hC hf2 i u)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
    exact key _ _ _ _ (fun e => hi (mul_left_cancel₀ (hd i) e))
      (apply_K_root_mul k q hC hf1 i u) (apply_K_root_mul k q hC hf2 i u)

/-- The counit `ε` of the quantized enveloping algebra (`ε (E i) = ε (F i) = 0`, `ε (K ν) = 1`)
lies in the bi-weight space of the pair of weights `(0, 0)`, for every Cartan datum. -/
theorem counit_mem_biWeightSpace_zero_zero :
    (Uq.counit k q (weightLattice C)).toLinearMap ∈ Uq.biWeightSpace k q hC 0 0 := by
  rw [mem_biWeightSpace_iff]
  refine ⟨Algebra.comp_mem_restrictedDual (Uq.counit k q (weightLattice C)) LinearMap.id,
    fun ν μ u => ?_⟩
  simp [form_zero_right]

section RankOne

variable (m : ℕ) (h : HasIntegralForm (CartanDatum.rankOneFin (2 * m + 1)))
  (hq : (q : k) ^ (4 * (m + 1)) ≠ 1)

/-- For `𝔰𝔩₂` with the symmetrizer `2 (m + 1)` the form is `(x ω | y ω) = (m + 1) x y`. -/
theorem form_rankOneFin (x y : Fin 1 → ℤ) : h.form x y = ((m : ℤ) + 1) * (x 0 * y 0) :=
  (Int.divExact_eq_ediv _).trans (CartanDatum.scaledWeightForm_rankOneFin_ediv m x y)

/-- A real example. For quantum `𝔰𝔩₂` with symmetrizer `d = 2 (m + 1)` and `q ^ (2 d) ≠ 1`, the
matrix coefficient `c i j` of the vector representation lies in the bi-weight space of the
weights of the basis vectors `i` and `j` (`ω` for `0`, `-ω` for `1`). -/
theorem vectorCoeff_mem_biWeightSpace (i j : Fin 2) :
    Uq.vectorCoeff k q m hq i j ∈
      Uq.biWeightSpace k q h (Uq.vectorWeight i) (Uq.vectorWeight j) := by
  rw [mem_biWeightSpace_iff]
  refine ⟨Uq.vectorCoeff_mem_restrictedDual k q m hq i j, fun ν μ u => ?_⟩
  rw [mul_assoc, Uq.vectorCoeff_K_mul_mul_K, form_rankOneFin, form_rankOneFin, zpow_add,
    Units.val_mul]

/-- The off-diagonal matrix coefficient `c 0 1` lies in `U°_{ω,-ω}` and takes the value `1` at
`E`: the two weights of a bi-weight vector are not interchangeable. -/
theorem exists_mem_biWeightSpace_apply_E (hq : (q : k) ^ (4 * (m + 1)) ≠ 1) :
    ∃ f ∈ Uq.biWeightSpace k q h (fun _ => 1) (fun _ => -1), f (Uq.E k q _ 0) = 1 :=
  ⟨Uq.vectorCoeff k q m hq 0 1, vectorCoeff_mem_biWeightSpace k q m h hq 0 1,
    Uq.vectorCoeff_zero_one_E k q m hq 0⟩

/-- Something that fails: the matrix coefficient `c 0 0`, of bi-weight `(ω, ω)`, is not in the
bi-weight space of `(0, 0)` when `q ^ (m + 1) ≠ 1`, although it lies in the Hopf dual. -/
theorem vectorCoeff_notMem_biWeightSpace_zero_zero (hq' : (q : k) ^ (m + 1) ≠ 1) :
    Uq.vectorCoeff k q m hq 0 0 ∉ Uq.biWeightSpace k q h 0 0 := by
  intro h0
  have h1 := ((mem_biWeightSpace_iff k q _ 0 0 _).1 h0).2 (fun _ => 1) 0 1
  rw [mul_assoc, Uq.vectorCoeff_K_mul_mul_K, form_rankOneFin, form_rankOneFin,
    Uq.vectorCoeff_zero_zero_one] at h1
  apply hq'
  simpa [Uq.vectorWeight, ← zpow_natCast] using h1

end RankOne

/-- For quantum `𝔰𝔩₂`, with any symmetrizer `d` for which the form is integral and `q ^ (2 d) ≠ 1`,
the bi-weight space `U°_{ω,ω}` contains the first diagonal matrix coefficient of the vector
representation, whose value at `1` is `1`. -/
theorem exists_mem_biWeightSpace_apply_one (n : ℕ) (h : HasIntegralForm (CartanDatum.rankOneFin n))
    (hq : (q : k) ^ (2 * (n + 1)) ≠ 1) :
    ∃ f ∈ Uq.biWeightSpace k q h (fun _ => 1) (fun _ => 1), f 1 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := by
    obtain ⟨m, hm⟩ := (hasIntegralForm_rankOneFin_iff n).1 h
    exact ⟨m - 1, by omega⟩
  have hq : (q : k) ^ (4 * (m + 1)) ≠ 1 := by
    convert hq using 2
    ring
  exact ⟨Uq.vectorCoeff k q m hq 0 0, vectorCoeff_mem_biWeightSpace k q m h hq 0 0,
    Uq.vectorCoeff_zero_zero_one k q m hq⟩

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions, as a unit. -/
noncomputable def ratFuncX : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- No positive power of the indeterminate of `ℚ(q)` is `1`. -/
theorem ratFuncX_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    ((ratFuncX : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    rw [map_pow, map_one, RatFunc.algebraMap_X]
    exact h
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h1)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  exact hn h2

/-- The source's setting, the field `ℚ(q)` with `q` an indeterminate and quantum `𝔰𝔩₂` with the
symmetrizer `2`, for which `(ω | ω) = 1`: the bi-weight space `U°_{ω,ω}` contains a functional
with the value `1` at `1`. -/
theorem exists_mem_biWeightSpace_ratFunc :
    ∃ h : HasIntegralForm (CartanDatum.rankOneFin 1),
      ∃ f ∈ Uq.biWeightSpace (RatFunc ℚ) ratFuncX h (fun _ => 1) (fun _ => 1), f 1 = 1 :=
  ⟨(hasIntegralForm_rankOneFin_iff 1).2 even_two, exists_mem_biWeightSpace_apply_one (RatFunc ℚ)
    ratFuncX 1 _ (ratFuncX_pow_ne_one 4 (by norm_num))⟩

end BiWeightSpaceSanity

end QuantumGroup
