/-
Tests for the De Concini–Kac algebra with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.PresentedInjective
import Canon.Lemmas.QuantumGroup.DeConciniKacFormRep
import Canon.QuantumGroup.DeConciniKacSpecialization.Lattice
import Canon.QuantumGroup.SimplyConnectedSpecialization
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the De Concini–Kac algebra with the torus of a lattice

* The root lattice gives `deConciniKacSpecialization`, the algebra of the sources; the weight
  lattice in coordinates gives `simplyConnectedSpecialization`.
* The form: the elements `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` lie in the algebra over `k[q, q⁻¹]` that
  the `E_i`, the `F_i` and the `K_λ` generate.
* The reduction: every element is a class, the class of `q` is `ζ`, the kernel consists of the
  multiples of `q - ζ`, and the algebra is the tensor product of the form with `k` over `k[q, q⁻¹]`.
* The relations at `ζ` between the classes of the generators, which generate the algebra.  In finite
  type, if `ζ` is no root of unity, the algebra of the root lattice is the quantum group at `q = ζ`.
* In finite type, at good values of `ζ`, the `K_λ` are linearly independent.
* In type `A₁` a three-dimensional representation at every `ζ`, in which `F² ≠ 0`.
-/

noncomputable section

namespace QuantumGroup.LatticeSpecializationSanity

open Uq
open Uq.latticeSpecialization (mk)
open scoped TensorProduct

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (k : Type*) [Field k]
  (R : LatticeDatum C Λ) (ζ : kˣ)

/-! ### The root lattice and the weight lattice -/

/-- For the root lattice it is the De Concini–Kac algebra with the torus elements `K_i^{±1}`. -/
theorem exists_algEquiv_deConciniKacSpecialization :
    ∃ e : latticeSpecialization k (RootDatum.rootLattice C) ζ ≃ₐ[k]
        deConciniKacSpecialization k C ζ,
      (∀ i, e (latticeSpecialization.E k _ ζ i) = deConciniKacSpecialization.E k C ζ i) ∧
      (∀ i, e (latticeSpecialization.F k _ ζ i) = deConciniKacSpecialization.F k C ζ i) ∧
      ∀ μ, e (latticeSpecialization.K k _ ζ μ) = deConciniKacSpecialization.K k C ζ μ :=
  ⟨(AlgEquiv.refl : deConciniKacSpecialization k C ζ ≃ₐ[k] deConciniKacSpecialization k C ζ),
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- For the weight lattice, in the coordinates of the fundamental weights, it is the simply
connected De Concini–Kac algebra, where that is defined. -/
theorem exists_algEquiv_simplyConnectedSpecialization
    (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) :
    ∃ e : latticeSpecialization k C.weightDatum ζ ≃ₐ[k] simplyConnectedSpecialization k C ζ hζ,
      (∀ i, e (latticeSpecialization.E k _ ζ i) = simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i, e (latticeSpecialization.F k _ ζ i) = simplyConnectedSpecialization.F k C ζ hζ i) ∧
      ∀ x, e (latticeSpecialization.K k _ ζ x) = simplyConnectedSpecialization.K k C ζ hζ x :=
  ⟨(AlgEquiv.refl : simplyConnectedSpecialization k C ζ hζ ≃ₐ[k]
    simplyConnectedSpecialization k C ζ hζ), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### The form and its reduction -/

/-- The elements `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` lie in the algebra over `k[q, q⁻¹]` that the `E_i`,
the `F_i` and the `K_λ` generate. -/
theorem torusBracket_mem (i : I) :
    (((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
        ((genericParameter k ^ C.d i)⁻¹ : (RatFunc k)ˣ))⁻¹ •
      (Uq.K _ _ R (R.root i) - Uq.K _ _ R (-R.root i)) ∈ Uq.deConciniKacForm k k R := by
  have hE : Uq.E _ _ R i ∈ Uq.deConciniKacForm k k R := E_mem_deConciniKacFormBase k R i
  have hF : Uq.F _ _ R i ∈ Uq.deConciniKacForm k k R := F_mem_deConciniKacFormBase k R i
  rw [← Uq.E_mul_F_sub]
  exact sub_mem (mul_mem hE hF) (mul_mem hF hE)

/-- Every element is the class of an element of the form. -/
theorem mk_surjective : Function.Surjective (mk k R ζ) :=
  latticeSpecialization.mk_surjective

/-- The class of `q` is the scalar `ζ`. -/
theorem mk_parameter : mk k R ζ (deConciniKacParameter k R) =
    algebraMap k (latticeSpecialization k R ζ) (ζ : k) :=
  latticeSpecialization.mk_parameter

/-- The kernel of the reduction consists of the multiples of `q - ζ`. -/
theorem mk_eq_zero_iff (x : deConciniKacFormBase k R) :
    mk k R ζ x = 0 ↔ ∃ y, x = (deConciniKacParameter k R - algebraMap k _ (ζ : k)) * y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := latticeSpecialization.exists_eq_smul_of_mk_eq_zero h
    refine ⟨y, Subtype.ext (hy.trans ?_)⟩
    rw [MulMemClass.coe_mul, Algebra.smul_def, map_sub, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]
    rfl
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_sub, mk_parameter, AlgHom.commutes, sub_self, zero_mul]

/-- A map out of the form that sends `q` to `ζ` factors in exactly one way. -/
theorem existsUnique_lift {B : Type*} [Semiring B] [Algebra k B]
    (f : deConciniKacFormBase k R →ₐ[k] B)
    (hf : f (deConciniKacParameter k R) = algebraMap k B (ζ : k)) :
    ∃! g : latticeSpecialization k R ζ →ₐ[k] B, g.comp (mk k R ζ) = f := by
  have hrel : ∀ ⦃a b⦄, deConciniKacSpecializationRel k R ζ a b → f a = f b := by
    rintro a b ⟨rfl, rfl⟩
    rw [hf, AlgHom.commutes]
  refine ⟨RingQuot.liftAlgHom k ⟨f, hrel⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x, fun g hg => ?_⟩
  refine RingQuot.ringQuot_ext' k _ _ ?_
  exact hg.trans (AlgHom.ext fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x).symm)

/-- The inclusion of the Laurent polynomials in the form. -/
def scalar : laurentSubalgebra k k →ₐ[k] deConciniKacFormBase k R :=
  { algebraMap (laurentSubalgebra k k) (Uq.deConciniKacForm k k R) with commutes' := fun _ => rfl }

/-- The class of a Laurent polynomial is its value at `ζ`. -/
theorem mk_scalar (c : laurentSubalgebra k k) : mk k R ζ (scalar k R c) =
    algebraMap k (latticeSpecialization k R ζ) (deConciniKacSpecialization.evalAt k ζ c) := by
  suffices h : (mk k R ζ).comp (scalar k R) =
      (Algebra.ofId k _).comp (deConciniKacSpecialization.evalAt k ζ) from DFunLike.congr_fun h c
  let x : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let y : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  have hxy : x * y = 1 := Subtype.ext (Units.mul_inv (genericParameter k))
  have hx : (mk k R ζ).comp (scalar k R) x =
      (Algebra.ofId k _).comp (deConciniKacSpecialization.evalAt k ζ) x :=
    (mk_parameter k R ζ).trans
      (congrArg _ (adjoinUnitEval_unit (genericParameter k) RatFunc.transcendental_X ζ).symm)
  refine AlgHom.adjoin_ext fun z hz => ?_
  rcases hz with rfl | rfl
  · exact hx
  · refine (left_inv_eq_right_inv (a := (mk k R ζ).comp (scalar k R) x) ?_ ?_ :
      (mk k R ζ).comp (scalar k R) y =
        (Algebra.ofId k _).comp (deConciniKacSpecialization.evalAt k ζ) y)
    · rw [← map_mul, mul_comm, hxy, map_one]
    · rw [hx, ← map_mul, hxy, map_one]

/-- The algebra is `U_A ⊗_A k` for the form `U_A` over `A = k[q, q⁻¹]`, where `q` acts on `k` as
`ζ`. -/
theorem nonempty_algEquiv_tensorProduct :
    ∃ ev : laurentSubalgebra k k →ₐ[k] k, (∀ x, x.1 = RatFunc.X → ev x = ζ) ∧
      letI : Algebra (laurentSubalgebra k k) k := ev.toRingHom.toAlgebra
      ∃ e : (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k R) ≃ₐ[k]
          latticeSpecialization k R ζ,
        ∀ x : Uq.deConciniKacForm k k R, e (1 ⊗ₜ x) = mk k R ζ x := by
  let ev := deConciniKacSpecialization.evalAt k ζ
  have hev (x : laurentSubalgebra k k) (hx : x.1 = RatFunc.X) : ev x = ζ := by
    rw [show x = ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ from Subtype.ext hx]
    exact adjoinUnitEval_unit _ RatFunc.transcendental_X ζ
  refine ⟨ev, hev, ?_⟩
  let _ : Algebra (laurentSubalgebra k k) k := ev.toRingHom.toAlgebra
  let _ : Algebra (laurentSubalgebra k k) (latticeSpecialization k R ζ) :=
    ((algebraMap k _).comp ev.toRingHom).toAlgebra' fun c x => Algebra.commutes (ev c) x
  have : IsScalarTower (laurentSubalgebra k k) k (latticeSpecialization k R ζ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : Uq.deConciniKacForm k k R →ₐ[laurentSubalgebra k k] latticeSpecialization k R ζ :=
    { (mk k R ζ).toRingHom with commutes' := mk_scalar k R ζ }
  let Φ : (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k R) →ₐ[k]
      latticeSpecialization k R ζ :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) g fun a x => Algebra.commutes a (g x)
  have hs (c : laurentSubalgebra k k) : (1 : k) ⊗ₜ[laurentSubalgebra k k]
      (algebraMap _ (Uq.deConciniKacForm k k R) c) = ev c ⊗ₜ (1 : Uq.deConciniKacForm k k R) := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  let f : deConciniKacFormBase k R →ₐ[k] (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k R) :=
    { (Algebra.TensorProduct.includeRight : Uq.deConciniKacForm k k R →ₐ[laurentSubalgebra k k] _)
        |>.toRingHom with
      commutes' := fun r => (hs (algebraMap k _ r)).trans
        (congrArg (· ⊗ₜ (1 : Uq.deConciniKacForm k k R)) (ev.commutes r)) }
  obtain ⟨G, hG, -⟩ := existsUnique_lift k R ζ f
    ((hs ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩).trans
      (congrArg (· ⊗ₜ (1 : Uq.deConciniKacForm k k R)) (hev _ rfl)))
  have hG' (x) : G (mk k R ζ x) = f x := DFunLike.congr_fun hG x
  have hΦ (x : Uq.deConciniKacForm k k R) : Φ (1 ⊗ₜ x) = mk k R ζ x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 x).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨AlgEquiv.ofAlgHom Φ G ?_ ?_, hΦ⟩
  · refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := mk_surjective k R ζ y
    exact (congrArg Φ (hG' x)).trans (hΦ x)
  · refine AlgHom.ext fun y => ?_
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add]
    | tmul a x =>
      have e : a ⊗ₜ[laurentSubalgebra k k] x = a • ((1 : k) ⊗ₜ[laurentSubalgebra k k] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg G (hΦ x)).trans (hG' x))

/-! ### The relations at `ζ` -/

/-- `K_0 = 1` and `K_λ K_μ = K_(λ + μ)`. -/
theorem K_relations : latticeSpecialization.K k R ζ 0 = 1 ∧ ∀ x y,
    latticeSpecialization.K k R ζ x * latticeSpecialization.K k R ζ y =
      latticeSpecialization.K k R ζ (x + y) :=
  ⟨latticeSpecialization.K_zero, latticeSpecialization.K_mul_K⟩

/-- `K_λ E_i = ζ ^ (λ, α_i) E_i K_λ`. -/
theorem K_mul_E (x : Λ) (i : I) :
    latticeSpecialization.K k R ζ x * latticeSpecialization.E k R ζ i =
      ((ζ ^ R.pairing i x : kˣ) : k) •
        (latticeSpecialization.E k R ζ i * latticeSpecialization.K k R ζ x) :=
  latticeSpecialization.K_mul_E x i

/-- `K_λ F_i = ζ ^ (-(λ, α_i)) F_i K_λ`. -/
theorem K_mul_F (x : Λ) (i : I) :
    latticeSpecialization.K k R ζ x * latticeSpecialization.F k R ζ i =
      ((ζ ^ (-R.pairing i x) : kˣ) : k) •
        (latticeSpecialization.F k R ζ i * latticeSpecialization.K k R ζ x) :=
  latticeSpecialization.K_mul_F x i

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, where `K_i = K_(α_i)`. -/
theorem E_mul_F_sub (i : I) :
    latticeSpecialization.K k R ζ (R.root i) - latticeSpecialization.K k R ζ (-R.root i) =
      (((ζ ^ (C.d i : ℤ) : kˣ) : k) - ((ζ ^ (-C.d i : ℤ) : kˣ) : k)) •
        (latticeSpecialization.E k R ζ i * latticeSpecialization.F k R ζ i -
          latticeSpecialization.F k R ζ i * latticeSpecialization.E k R ζ i) := by
  let x : deConciniKacFormBase k R :=
    ⟨_, E_mem_deConciniKacFormBase k R i⟩ * ⟨_, F_mem_deConciniKacFormBase k R i⟩ -
      ⟨_, F_mem_deConciniKacFormBase k R i⟩ * ⟨_, E_mem_deConciniKacFormBase k R i⟩
  have hx : mk k R ζ x = latticeSpecialization.E k R ζ i * latticeSpecialization.F k R ζ i -
      latticeSpecialization.F k R ζ i * latticeSpecialization.E k R ζ i := by
    rw [map_sub, map_mul, map_mul]
    rfl
  have hmem (n : ℤ) : ((genericParameter k ^ n : (RatFunc k)ˣ) : RatFunc k) •
      (x : Uq (RatFunc k) (genericParameter k) R) ∈ deConciniKacFormBase k R :=
    (Uq.deConciniKacForm k k R).smul_mem x.2
      (⟨_, deConciniKacSpecialization.zpow_mem k n⟩ : laurentSubalgebra k k)
  have h0 := val_sub_val_inv_ne_zero (genericParameter k ^ C.d i)
    (pow_zpow_eq_one _ (genericParameter_zpow_eq_one k) (C.d_pos i).ne')
  have h : (⟨_, K_mem_deConciniKacFormBase k R (R.root i)⟩ : deConciniKacFormBase k R) -
      ⟨_, K_mem_deConciniKacFormBase k R (-R.root i)⟩ = ⟨_, hmem (C.d i)⟩ - ⟨_, hmem (-C.d i)⟩ := by
    refine Subtype.ext ?_
    change Uq.K _ _ R _ - Uq.K _ _ R _ = _ • (Uq.E _ _ R i * Uq.F _ _ R i -
      Uq.F _ _ R i * Uq.E _ _ R i) - _ • (Uq.E _ _ R i * Uq.F _ _ R i -
      Uq.F _ _ R i * Uq.E _ _ R i)
    rw [← sub_smul, Uq.E_mul_F_sub, zpow_neg, zpow_natCast, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hs (n : ℤ) : mk k R ζ ⟨_, hmem n⟩ = ((ζ ^ n : kˣ) : k) •
      (latticeSpecialization.E k R ζ i * latticeSpecialization.F k R ζ i -
        latticeSpecialization.F k R ζ i * latticeSpecialization.E k R ζ i) :=
    (latticeSpecialization.mk_eq_zpow_smul rfl).trans (congrArg _ hx)
  have h1 := congrArg (mk k R ζ) h
  rw [map_sub, map_sub, hs, hs, ← sub_smul] at h1
  exact h1

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_comm {i j : I} (h : i ≠ j) :
    latticeSpecialization.E k R ζ i * latticeSpecialization.F k R ζ j =
      latticeSpecialization.F k R ζ j * latticeSpecialization.E k R ζ i := by
  simp only [latticeSpecialization.E, latticeSpecialization.F, ← map_mul]
  exact congrArg _ (Subtype.ext (Uq.E_mul_F_comm h))

/-- The classes of the generators generate. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (latticeSpecialization.E k R ζ) ∪
      Set.range (latticeSpecialization.F k R ζ) ∪ Set.range (latticeSpecialization.K k R ζ)) = ⊤ :=
  latticeSpecialization.adjoin_eq_top

/-- **The quantum group with the parameter `ζ`.**  In finite type, if `ζ` is no root of unity, the
algebra of the root lattice is the quantum group with generators `E_i`, `F_i` and `K_i^{±1}` and the
usual relations, with `ζ` for `q`. -/
theorem exists_algEquiv_presented [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hζ : ∀ n : ℕ, n ≠ 0 → ζ ^ n ≠ 1) :
    ∃ e : Uq k ζ (RootDatum.rootLattice C) ≃ₐ[k]
        latticeSpecialization k (RootDatum.rootLattice C) ζ,
      (∀ i, e (Uq.E k ζ _ i) = latticeSpecialization.E k _ ζ i) ∧
      (∀ i, e (Uq.F k ζ _ i) = latticeSpecialization.F k _ ζ i) ∧
      ∀ μ, e (Uq.K k ζ _ μ) = latticeSpecialization.K k _ ζ μ := by
  have hz (i : I) := pow_zpow_eq_one ζ
    (fun n h => by_contra fun hn => hζ n.natAbs (Int.natAbs_ne_zero.mpr hn)
      (pow_natAbs_eq_one.mpr h)) (C.d_pos i).ne'
  have hg : IsGoodValue C ζ := ⟨fun i => val_sub_val_inv_ne_zero _ (hz i),
    fun i _ _ m _ => qFactorial_ne_zero _ (hz i) m⟩
  have hb := specHom_bijective hC hg fun i => ⟨(braid k ζ hC hζ i : _ →ₐ[k] _), braid_E hC hζ i⟩
  exact ⟨AlgEquiv.ofBijective (specHom hg) hb, specHom_E hg, specHom_F hg, specHom_K hg⟩

/-- In finite type, at good values of `ζ`, the `K_λ` are linearly independent if the simple roots
are so in the lattice: the torus part is the group algebra of the lattice. -/
theorem linearIndependent_K [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hζ : IsGoodValue C ζ) (hR : Function.Injective (rootSum R)) :
    LinearIndependent k (latticeSpecialization.K k R ζ) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨b, hb⟩ := latticeSpecialization.exists_basis_monomial (R := R) hC hζ hw hR
  have h := b.linearIndependent.comp (fun x : Λ => (0, x, 0))
    fun x y e => (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1
  rw [hb] at h
  convert h using 1
  funext x
  rw [Function.comp_apply, latticeSpecialization.monomial, specMonomial_torus hC hζ hw,
    latticeSpecialization.ofRootLattice_K, map_zero, latticeSpecialization.K_zero, one_mul, mul_one]

/-! ### Type `A₁` -/

/-- In type `A₁`, with the torus of the weight lattice, the algebra has at every `ζ` a
representation on a three-dimensional space with basis `u`, `F u`, `F² u`.  So `F² ≠ 0` also when
`ζ² = -1`, where `[2]` vanishes. -/
theorem exists_rep_typeA_one :
    ∃ φ : latticeSpecialization k (CartanDatum.typeA 1).weightDatum ζ →ₐ[k]
        Matrix (Fin 3) (Fin 3) k,
      φ (latticeSpecialization.E k _ ζ 0) =
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0] ∧
      φ (latticeSpecialization.F k _ ζ 0) = !![0, 0, 0; 1, 0, 0; 0, 1, 0] ∧
      ∀ x : Fin 1 → ℤ, φ (latticeSpecialization.K k _ ζ x) =
        Matrix.diagonal ![((ζ ^ x 0 : kˣ) : k), 1, ((ζ ^ (-x 0) : kˣ) : k)] := by
  obtain ⟨ψ, hψ, hE, hF, hK⟩ := exists_typeA_one_weightDatum_rep k ζ
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift k _ ζ ψ hψ
  exact ⟨φ, (DFunLike.congr_fun hφ _).trans hE, (DFunLike.congr_fun hφ _).trans hF,
    fun x => (DFunLike.congr_fun hφ _).trans (hK x)⟩

end QuantumGroup.LatticeSpecializationSanity

end
