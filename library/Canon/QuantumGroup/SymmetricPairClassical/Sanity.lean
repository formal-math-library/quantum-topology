/-
Tests for the classical limit of quantum symmetric pairs.
-/
import Canon.Lemmas.FurtherTheory.QuantumGroup.ClassicalSpecialisationProperties
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SerreEnvelopingSlTwo
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalForm
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Specialisation
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.SymmetricPair.Sanity
import Canon.QuantumGroup.SymmetricPairClassical
import Canon.Lemmas.FurtherTheory.ClassicalLimit.SpecialisationIso
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ClassicalFormLattice
import Canon.Lemmas.QuantumGroup.SymmetricPair.PositiveRoots
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreAutomorphism
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreGenerator

/-!
# Tests for the classical limit of quantum symmetric pairs

* The form `U_A`: it contains the generators and their products, the natural representation gives
  it a lower triangular element; the counit and that representation of `𝔰𝔩₂` take it to regular
  values, so `1 / (q - 1)` and `E / (q - 1)` are not in it; it is flat and spans over `ℂ(q)`.
* The specialisation `U_1`: `x ↦ x̄` is onto, evaluates the scalars at `1` and sends `K_i` to `1`;
  in finite type exactly one isomorphism with `U(𝔤)` takes the classes over the generators to them,
  and it is the only one with the source's values `e_i`, `f_i` and `ε_i h_i` on the classes of `E_i`,
  `F_i` and `(K_i; 0)_q`; `U_1` is `ℂ` for the empty datum, and for `𝔰𝔩₂` the class of `E` squares to
  a non-zero element.
* The elements over the generators: in the natural representation of rank one they become the
  matrices `e`, `f` and `h` at `q = 1`, for every symmetrizer; for `2` the one over `h` is
  `diag ((q + 1) / 2, -(q⁻¹ + q⁻²) / 2)`.
* In every type the kernel of `x ↦ x̄` is `(q - 1) U_A`; the maps that keep `U_A` pass to `U_1`,
  composition included, and the Chevalley involution gives `e ↔ f`, `h ↦ -h`; `U(𝔤)` maps onto
  `U_1`, in which the classes over the generators satisfy the relations of Chevalley; it is not `0`,
  the classes over the `h_i` are algebraically independent and those over the `e_i` and `f_i` are
  not zero.
* The generators satisfy the relations of Chevalley and of Serre, go to those of `U(𝔤)`, and for
  `A₁` form a basis and give `𝔰𝔩₂` of matrices; automorphisms of the diagram permute them.
* Involutions: there is at most one; for `X = ∅` in every type, and in rank one, it squares to the
  identity and is `Θ` on the Cartan subalgebra; for `𝔰𝔩₂` the identity for `X = I` and the Chevalley involution for `X = ∅`, not
  the other way round, nor `e ↦ -e`, `f ↦ -f`; for `({1}, reversal)` of `A₃` it sends `f_0` to
  `-s_2 [e_1, e_2]`, and for `s = (1, 1, -1)` it exists and squares to the identity; so it does for
  `({0, 2}, id)`, where it fixes `e_0` and `e_2`; a classical braid operator is unique, and `𝔰𝔩₂`
  has one.
-/

noncomputable section

namespace QuantumGroup.SymmetricPairClassicalSanity

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq

open Finsupp CartanDatum CartanMatrix

/-- The local ring `A` at `q = 1`. -/
abbrev A₁ : Subalgebra ℂ (RatFunc ℂ) := classicalRing

/-- The variable `q`. -/
abbrev qX : RatFunc ℂ := RatFunc.X

/-- The variable `q` as a unit. -/
abbrev q₁ : (RatFunc ℂ)ˣ := Units.mk0 qX RatFunc.X_ne_zero

/-- The quantum group over `ℂ(q)`. -/
abbrev U₁ {I : Type*} (C : CartanDatum I) := Uq (RatFunc ℂ) q₁ (RootDatum.rootLattice C)

/-- The generator `E_i`. -/
abbrev E₁ {I : Type*} (C : CartanDatum I) (i : I) : U₁ C :=
  Uq.E (RatFunc ℂ) q₁ (RootDatum.rootLattice C) i

/-- The generator `F_i`. -/
abbrev F₁ {I : Type*} (C : CartanDatum I) (i : I) : U₁ C :=
  Uq.F (RatFunc ℂ) q₁ (RootDatum.rootLattice C) i

/-- The element `K_μ`. -/
abbrev K₁ {I : Type*} (C : CartanDatum I) (μ : I →₀ ℤ) : U₁ C :=
  Uq.K (RatFunc ℂ) q₁ (RootDatum.rootLattice C) μ

/-! ### The form `U_A` -/

section Form

open Uq

variable {I : Type*} (C : CartanDatum I)

/-- The generators lie in `U_A`. -/
theorem generators_mem (i : I) :
    E₁ C i ∈ classicalForm C ∧ F₁ C i ∈ classicalForm C ∧ K₁ C (single i 1) ∈ classicalForm C ∧
      K₁ C (single i (-1)) ∈ classicalForm C ∧
        (qX ^ C.d i - 1)⁻¹ • (K₁ C (single i 1) - 1) ∈ classicalForm C :=
  ⟨E_mem_classicalForm i, F_mem_classicalForm i, K_mem_classicalForm _, K_mem_classicalForm _,
    smul_K_single_sub_one_mem_classicalForm i⟩

/-- The counit `E, F ↦ 0`, `K ↦ 1`. -/
def counit : U₁ C →ₐ[RatFunc ℂ] RatFunc ℂ :=
  lift (fun _ => 0) (fun _ => 0) (fun _ => 1) rfl (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [qSerre]) (by simp [qSerre])

/-- The counit of an element of `U_A` is regular at `1`. -/
theorem counit_mem {x : U₁ C} (hx : x ∈ classicalForm C) : counit C x ∈ A₁ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl | rfl | rfl | rfl | rfl⟩ := hx <;> simp [counit]
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ) (U₁ C), AlgHom.commutes]
    exact a.2
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- `1 / (q - 1)` is not regular at `1`. -/
theorem inv_X_sub_one_notMem : (qX - 1)⁻¹ ∉ A₁ := fun h => by
  have e : (⟨_, h⟩ : A₁) * (⟨qX - 1, sub_mem (by
      obtain ⟨a, ha, -⟩ := X_mem_classicalRing_one; simpa [ha] using a.2) (one_mem _)⟩ : A₁) = 1 :=
    Subtype.ext (inv_mul_cancel₀ X_sub_one_ne_zero)
  have e1 := congrArg (classicalEval) e
  obtain ⟨a, ha, ha1⟩ := X_mem_classicalRing_one
  rw [map_mul, map_one, show (⟨qX - 1, _⟩ : A₁) = a - 1 from Subtype.ext (by simp [ha]),
    map_sub, ha1, map_one, sub_self, mul_zero] at e1
  exact zero_ne_one e1

/-- `1 / (q - 1)` is not in `U_A`. -/
theorem inv_notMem : (qX - 1)⁻¹ • (1 : (U₁ C)) ∉ classicalForm C := fun h =>
  inv_X_sub_one_notMem (by simpa using counit_mem C h)

/-- The counit restricted to `U_A`. -/
def counitA : classicalForm C →+* A₁ where
  toFun x := ⟨counit C x, counit_mem C x.2⟩
  map_one' := Subtype.ext (map_one (counit C))
  map_mul' x y := Subtype.ext (map_mul (counit C) (x : (U₁ C)) y)
  map_zero' := Subtype.ext (map_zero (counit C))
  map_add' x y := Subtype.ext (map_add (counit C) (x : (U₁ C)) y)

/-- `U_A` is a flat `A`-form of `U_q(𝔤)`: it is flat over `A` and every element of `U_q(𝔤)` has a
multiple by a non-zero element of `A` in it. -/
theorem flat_and_spanning : Module.Flat A₁ (classicalForm C) ∧
    ∀ x : U₁ C, ∃ a : A₁, a ≠ 0 ∧ (a : RatFunc ℂ) • x ∈ classicalForm C :=
  ⟨flat_classicalForm, exists_smul_mem_classicalForm⟩

end Form

section WeylRep

open Uq

/-- The natural representation of `U_q(𝔰𝔩₂)`. -/
def natural : U₁ (typeA 1) →ₐ[RatFunc ℂ] Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Sl2Weyl.rootLatticeRep q₁ 1
    (by
      simp only [show (typeA 1).d default = 1 from rfl, pow_one, Units.val_inv_eq_inv_val,
        Units.val_mk0, ne_eq, sub_eq_zero]
      intro h
      refine X_pow_sub_one_ne_zero (d := 2) two_ne_zero ?_
      change qX ^ 2 - 1 = 0
      rw [sq]
      nth_rewrite 1 [h]
      rw [inv_mul_cancel₀ RatFunc.X_ne_zero, sub_self])

/-- `E` and `F` act by the standard matrices and `K` by `diag (q, q⁻¹)`. -/
theorem natural_generators :
    natural (E₁ (typeA 1) 0) = !![0, 1; 0, 0] ∧
      natural (F₁ (typeA 1) 0) = !![0, 0; 1, 0] ∧
        natural (K₁ (typeA 1) (single 0 1)) =
            !![qX, 0; 0, qX⁻¹] ∧
          natural (K₁ (typeA 1) (single 0 (-1))) =
            !![qX⁻¹, 0; 0, qX] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natural, Sl2Weyl.rootLatticeRep_E]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E, Sl2Weyl.up, qInt]
  · rw [natural, Sl2Weyl.rootLatticeRep_F]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F, Sl2Weyl.down, qInt]
  · rw [natural, show (single 0 1 : Fin 1 →₀ ℤ) =
      (RootDatum.rootLattice (typeA 1)).root default from rfl, Sl2Weyl.rootLatticeRep_K_root]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.K, typeA, ofSymm]
  · rw [natural, show (single 0 (-1) : Fin 1 →₀ ℤ) =
      -(RootDatum.rootLattice (typeA 1)).root default from single_neg _ _,
      Sl2Weyl.rootLatticeRep_K_neg_root]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.Kinv, typeA, ofSymm]

/-- The natural representation takes `U_A` to matrices regular at `1`. -/
theorem natural_mem {x : U₁ (typeA 1)} (hx : x ∈ classicalForm (typeA 1)) (a b : Fin 2) :
    natural x a b ∈ A₁ := by
  obtain ⟨y, hy, -⟩ := exists_zpow_classicalRing 1
  obtain ⟨z, hz, -⟩ := exists_zpow_classicalRing (-1)
  obtain ⟨g, hg, -⟩ := exists_zpow_sub_one_div (-1) (d := 1) one_ne_zero
  have hX : qX ∈ A₁ := by simpa [hy] using y.2
  have hX' : qX⁻¹ ∈ A₁ := by simpa [hz] using z.2
  have hg' : (qX - 1)⁻¹ * (qX⁻¹ - 1) ∈ A₁ := by
    simpa [hg, div_eq_inv_mul] using g.2
  obtain ⟨hE, hF, hK, hK'⟩ := natural_generators
  induction hx using Algebra.adjoin_induction generalizing a b with
  | mem x hx =>
    obtain ⟨i, hi⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [hE]; fin_cases a <;> fin_cases b <;> simp
    · rw [hF]; fin_cases a <;> fin_cases b <;> simp
    · rw [hK]; fin_cases a <;> fin_cases b <;> simp [hX, hX']
    · rw [hK']; fin_cases a <;> fin_cases b <;> simp [hX, hX']
    · rw [map_smul, map_sub, map_one, hK, show (typeA 1).d 0 = 1 from rfl, pow_one]
      fin_cases a <;> fin_cases b <;> simp [hg', inv_mul_cancel₀ X_sub_one_ne_zero]
  | algebraMap c =>
    rw [IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ) (U₁ (typeA 1)), AlgHom.commutes,
      Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact c.2
    · exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx a b) (hy a b)
  | mul x y _ _ hx hy =>
    rw [map_mul, Matrix.mul_apply]
    exact sum_mem fun c _ => mul_mem (hx a c) (hy c b)

/-- `E / (q - 1)` is not in `U_A`. -/
theorem E_div_notMem : (qX - 1)⁻¹ • E₁ (typeA 1) 0 ∉
    classicalForm (typeA 1) := fun h =>
  inv_X_sub_one_notMem (by
    simpa [natural_generators.1] using natural_mem h 0 1)

/-- `U_A` is not upper triangular in the natural representation. -/
theorem exists_lower_entry :
    ∃ x ∈ classicalForm (typeA 1), natural x 1 0 = 1 :=
  ⟨_, F_mem_classicalForm 0, by rw [natural_generators.2.1]; rfl⟩

end WeylRep

/-! ### Specialisations -/

section Specialisation

open Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- `x ↦ x̄` is onto `U_1` and sends every `K_i` and every `K_i⁻¹` to `1`. -/
theorem specialise_values :
    Function.Surjective (specialise C) ∧
      ∀ i, specialise C ⟨_, (generators_mem C i).2.2.1⟩ = 1 ∧
        specialise C ⟨_, (generators_mem C i).2.2.2.1⟩ = 1 :=
  ⟨fun t => (exists_one_tmul_eq C t).imp fun _ h => h.symm,
    fun i => ⟨map_K_eq_one specialise_algebraMap (single i 1),
      map_K_eq_one specialise_algebraMap (single i (-1))⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- `U_A` is the algebra over `A` of the source's generators, with `(K_i - 1) / (q - 1)`: dividing
by `q_i - 1` in its place gives the same algebra. -/
theorem classicalForm_eq_adjoin :
    classicalForm C = Algebra.adjoin A₁
      {x : U₁ C | ∃ i, x = E₁ C i ∨ x = F₁ C i ∨ x = K₁ C (single i 1) ∨
        x = K₁ C (single i (-1)) ∨ x = (qX - 1)⁻¹ • (K₁ C (single i 1) - 1)} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro x ⟨i, rfl | rfl | rfl | rfl | rfl⟩
    · exact Algebra.subset_adjoin ⟨i, .inl rfl⟩
    · exact Algebra.subset_adjoin ⟨i, .inr (.inl rfl)⟩
    · exact Algebra.subset_adjoin ⟨i, .inr (.inr (.inl rfl))⟩
    · exact Algebra.subset_adjoin ⟨i, .inr (.inr (.inr (.inl rfl)))⟩
    · obtain ⟨a, ha, -⟩ := exists_zpow_sub_one_div 1 (C.d_pos i).ne'
      rw [zpow_one] at ha
      have e : (qX ^ C.d i - 1)⁻¹ • (K₁ C (single i 1) - 1) =
          a • ((qX - 1)⁻¹ • (K₁ C (single i 1) - 1)) := by
        rw [Subalgebra.smul_def, smul_smul]
        congr 1
        rw [ha, div_mul_eq_mul_div, mul_inv_cancel₀ X_sub_one_ne_zero, one_div]
      rw [SetLike.mem_coe, e]
      refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) a
      exact ⟨i, .inr (.inr (.inr (.inr rfl)))⟩
  · rintro x ⟨i, rfl | rfl | rfl | rfl | rfl⟩
    · exact (generators_mem C i).1
    · exact (generators_mem C i).2.1
    · exact (generators_mem C i).2.2.1
    · exact (generators_mem C i).2.2.2.1
    · exact smul_K_sub_one_mem_classicalForm _

omit [Fintype I] [DecidableEq I] in
/-- `x ↦ x̄` is semilinear over evaluation at `1`, so it kills `(q - 1) U_A`. -/
theorem specialise_smul (a : A₁) (x : classicalForm C) :
    specialise C (a • x) = classicalEval a • specialise C x :=
  map_smul_of_classical specialise_algebraMap a x

omit [Fintype I] [DecidableEq I] in
/-- The class of `(K_i; 0)_q = (K_i - 1) / (q - 1)` is `ε_i` times the class over `h_i`. -/
theorem specialise_K_zero (i : I) :
    specialise C ⟨(qX - 1)⁻¹ • (K₁ C (single i 1) - 1), smul_K_sub_one_mem_classicalForm _⟩ =
      (C.d i : ℂ) • specialise C (classicalGenerator C (.H i)) := by
  have hd : (C.d i : RatFunc ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have e : (⟨(qX - 1)⁻¹ • (K₁ C (single i 1) - 1), smul_K_sub_one_mem_classicalForm _⟩ :
      classicalForm C) = algebraMap ℂ A₁ (C.d i : ℂ) • classicalGenerator C (.H i) :=
    Subtype.ext (by
      show _ = algebraMap ℂ (RatFunc ℂ) (C.d i : ℂ) •
        (((C.d i : RatFunc ℂ) * (qX - 1))⁻¹ • (K₁ C (single i 1) - 1))
      rw [smul_smul, map_natCast, mul_inv, mul_inv_cancel_left₀ hd])
  rw [e, specialise_smul, AlgHom.commutes]
  rfl

/-- In finite type exactly one isomorphism of `U_1` with `U(𝔤)` takes the classes over the `e_i`,
`f_i` and `h_i` to these generators. -/
theorem existsUnique_specialisation (hC : C.IsFiniteType) :
    ∃! φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
      ∀ i, φ (specialise C (classicalGenerator C (.E i))) = Enveloping.e C i ∧
        φ (specialise C (classicalGenerator C (.F i))) = Enveloping.f C i ∧
        φ (specialise C (classicalGenerator C (.H i))) = Enveloping.h C i := by
  obtain ⟨sp, hsp⟩ := exists_isQuotientSpecialisation (C := C) hC
  obtain ⟨φ, hφ⟩ := hsp.exists_algEquiv
  have h := fun x => (hφ _).trans (hsp.apply_classicalGenerator x)
  exact ⟨φ, fun i => ⟨h (.E i), h (.F i), h (.H i)⟩, fun ψ hψ => specialise_algEquiv_ext fun
    | .E i => (hψ i).1.trans (h (.E i)).symm
    | .F i => (hψ i).2.1.trans (h (.F i)).symm
    | .H i => (hψ i).2.2.trans (h (.H i)).symm⟩

/-- The source's form of the isomorphism: exactly one takes the classes of `E_i`, `F_i` and
`(K_i; 0)_q` to `e_i`, `f_i` and `ε_i h_i`. -/
theorem existsUnique_specialisation_K_zero (hC : C.IsFiniteType) :
    ∃! φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
      ∀ i, φ (specialise C ⟨E₁ C i, E_mem_classicalForm i⟩) = Enveloping.e C i ∧
        φ (specialise C ⟨F₁ C i, F_mem_classicalForm i⟩) = Enveloping.f C i ∧
        φ (specialise C ⟨(qX - 1)⁻¹ • (K₁ C (single i 1) - 1),
          smul_K_sub_one_mem_classicalForm _⟩) = (C.d i : ℂ) • Enveloping.h C i := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_specialisation (C := C) hC
  have key : ∀ ψ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping, ∀ i,
      ψ (specialise C ⟨(qX - 1)⁻¹ • (K₁ C (single i 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩) =
          (C.d i : ℂ) • ψ (specialise C (classicalGenerator C (.H i))) := fun ψ i => by
    rw [specialise_K_zero]
    exact ψ.toLinearEquiv.map_smul _ _
  refine ⟨φ, fun i => ⟨(hφ i).1, (hφ i).2.1, (key φ i).trans (by rw [(hφ i).2.2])⟩,
    fun ψ hψ => huniq ψ fun i => ⟨(hψ i).1, (hψ i).2.1, ?_⟩⟩
  exact ((IsUnit.mk0 _ (Nat.cast_ne_zero.2 (C.d_pos i).ne' : (C.d i : ℂ) ≠ 0)).smul_left_cancel).1
    ((key ψ i).symm.trans (hψ i).2.2)

/-- Evaluation at `q = 1` after the counit. -/
def counitEval (C : CartanDatum I) : classicalForm C →+* C.Enveloping :=
  ((algebraMap ℂ C.Enveloping).comp classicalEval.toRingHom).comp (counitA C)

omit [Fintype I] in
/-- It evaluates the scalars. -/
theorem counitEval_algebraMap (a : A₁) :
    counitEval C (algebraMap A₁ (classicalForm C) a) =
      algebraMap ℂ C.Enveloping (classicalEval a) := by
  have : counitA C (algebraMap A₁ (classicalForm C) a) = a := Subtype.ext (by
    show Uq.lift _ _ _ _ _ _ _ _ _ _ _ (algebraMap A₁ _ a) = _
    rw [IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ)
      (U₁ C), AlgHom.commutes]
    rfl)
  simp [counitEval, this]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- For the empty datum the Lie algebra is zero and its enveloping algebra is `ℂ`. -/
theorem typeA_zero_enveloping :
    ∃ ψ : (typeA 0).Enveloping →ₐ[ℂ] ℂ, ∀ u, algebraMap ℂ _ (ψ u) = u := by
  let L := Matrix.ToLieAlgebra ℂ (typeA 0).cartan
  let ψ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] ℂ :=
    UniversalEnvelopingAlgebra.lift ℂ (0 : L →ₗ⁅ℂ⁆ ℂ)
  have hzero : ∀ x : L, x = 0 := fun x => by
    have := serre_eq_top (typeA 0).cartan ⊥ finZeroElim finZeroElim finZeroElim
      (fun a ha b _ => by simp [(Submodule.mem_bot ℂ).1 ha])
    exact (Submodule.mem_bot ℂ).1 (this ▸ Submodule.mem_top)
  have e : (Algebra.ofId ℂ (UniversalEnvelopingAlgebra ℂ L)).comp ψ = AlgHom.id ℂ _ := by
    refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)
    rw [hzero x]
    exact (map_zero _).trans (map_zero _).symm
  exact ⟨ψ, fun u => DFunLike.congr_fun e u⟩

/-- For the empty datum evaluation at `q = 1` is the specialisation. -/
theorem counitEval_typeA_zero :
    IsQuotientSpecialisation (typeA 0) (counitEval (typeA 0)) := by
  obtain ⟨ψ, hψ⟩ := typeA_zero_enveloping
  refine ⟨fun u => ⟨algebraMap A₁ _ (algebraMap ℂ A₁ (ψ u)), ?_⟩, counitEval_algebraMap,
    finZeroElim, ?_⟩
  · rw [counitEval_algebraMap, AlgHom.commutes]
    exact hψ u
  · rintro ⟨x, hx⟩
    have hbot : classicalForm (typeA 0) = ⊥ := by
      refine le_antisymm (Algebra.adjoin_le ?_) bot_le
      rintro y ⟨i, -⟩
      exact i.elim0
    have hx' : x ∈ (⊥ : Subalgebra A₁ _) := hbot ▸ hx
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hx'
    rw [show (⟨algebraMap A₁ _ a, hx⟩ : classicalForm (typeA 0)) = algebraMap A₁ _ a from
      Subtype.ext rfl, counitEval_algebraMap]
    constructor
    · intro h0
      have h1 : classicalEval a = 0 := by
        have := congrArg ψ h0
        rwa [AlgHom.commutes, map_zero] at this
      obtain ⟨b, hb⟩ := exists_eq_sub_one_mul h1
      refine ⟨algebraMap A₁ _ b, finZeroElim, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [SubalgebraClass.coe_algebraMap, SubalgebraClass.coe_algebraMap,
        IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ), IsScalarTower.algebraMap_apply A₁
          (RatFunc ℂ) (U₁ (typeA 0)) b,
        Algebra.smul_def, ← map_mul]
      exact congrArg _ hb
    · rintro ⟨y, z, hyz⟩
      have hy : (y : U₁ (typeA 0)) ∈
          (⊥ : Subalgebra A₁ _) := hbot ▸ y.2
      obtain ⟨b, hb⟩ := Algebra.mem_bot.1 hy
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hyz
      obtain ⟨c, hc, hc1⟩ := X_mem_classicalRing_one
      have e : (algebraMap A₁ (classicalForm (typeA 0)) a) =
          algebraMap A₁ (classicalForm (typeA 0)) ((c - 1) * b) := Subtype.ext (by
        rw [hyz, ← hb, SubalgebraClass.coe_algebraMap,
          IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ)
            (U₁ (typeA 0)) b,
          IsScalarTower.algebraMap_apply A₁ (RatFunc ℂ)
            (U₁ (typeA 0)) ((c - 1) * b),
          Algebra.smul_def, ← map_mul]
        exact congrArg _ (by simp [← hc]))
      rw [← counitEval_algebraMap, e, counitEval_algebraMap]
      simp [hc1]

/-- The specialisation of the empty datum is `ℂ`. -/
theorem specialisation_typeA_zero :
    Nonempty (ClassicalSpecialisation (typeA 0) ≃ₐ[ℂ] ℂ) := by
  obtain ⟨φ, -⟩ := counitEval_typeA_zero.exists_algEquiv
  obtain ⟨ψ, hψ⟩ := typeA_zero_enveloping
  exact ⟨φ.trans (AlgEquiv.ofAlgHom ψ (Algebra.ofId ℂ _) (AlgHom.ext fun z => ψ.commutes z)
    (AlgHom.ext hψ))⟩

/-- In the natural representation `E_i`, `F_i` and `(K_i - 1) / (q - 1)` are `e`, `f` and a
diagonal matrix with the entries `1` and `-q⁻¹`, which is `h` at `q = 1`. -/
theorem natural_classicalGenerator :
    natural (classicalGenerator (typeA 1) (.E 0)).1 = !![0, 1; 0, 0] ∧
      natural (classicalGenerator (typeA 1) (.F 0)).1 = !![0, 0; 1, 0] ∧
        natural (classicalGenerator (typeA 1) (.H 0)).1 = !![1, 0; 0, -qX⁻¹] := by
  refine ⟨natural_generators.1, natural_generators.2.1, ?_⟩
  simp only [classicalGenerator, map_smul, map_sub, map_one, natural_generators.2.2.1,
    show (typeA 1).d 0 = 1 from rfl, Nat.cast_one, one_mul]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [inv_mul_cancel₀ X_sub_one_ne_zero]
  field_simp [RatFunc.X_ne_zero, X_sub_one_ne_zero]
  ring

/-- The natural representation of the quantum group of a Cartan datum of rank one, with any
symmetrizer. -/
def rankOneRep (C : CartanDatum (Fin 1)) :
    U₁ C →ₐ[RatFunc ℂ] Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Sl2Weyl.rootLatticeRep q₁ 1 (fun h => by
    have h1 : q₁ ^ (C.d default + C.d default) = 1 := by
      rw [pow_add, mul_eq_one_iff_eq_inv]
      exact Units.ext (sub_eq_zero.1 h)
    have h2 : (Polynomial.X : Polynomial ℂ) ^ (C.d default + C.d default) = 1 :=
      RatFunc.algebraMap_injective ℂ (by
        rw [map_pow, RatFunc.algebraMap_X, map_one]
        exact congrArg Units.val h1)
    have h3 := congrArg (Polynomial.eval 0) h2
    rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      zero_pow (Nat.add_pos_left (C.d_pos default) _).ne'] at h3
    exact zero_ne_one h3)

/-- In the natural representation of rank one, for every symmetrizer, the elements over `e` and `f`
are `e` and `f`, and the one over `h` is regular at `q = 1` and becomes `h` there. -/
theorem rankOneRep_classicalGenerator (C : CartanDatum (Fin 1)) :
    rankOneRep C (classicalGenerator C (.E 0)).1 = !![0, 1; 0, 0] ∧
      rankOneRep C (classicalGenerator C (.F 0)).1 = !![0, 0; 1, 0] ∧
        ∃ a b : A₁, rankOneRep C (classicalGenerator C (.H 0)).1 =
            !![(a : RatFunc ℂ), 0; 0, (b : RatFunc ℂ)] ∧
          classicalEval a = 1 ∧ classicalEval b = -1 := by
  have hd : (C.d 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos 0).ne'
  obtain ⟨a, ha, ha1⟩ := exists_geom_classicalRing (C.d 0)
  obtain ⟨b, hb, hb1⟩ := exists_geom_classicalRing (-C.d 0)
  refine ⟨?_, ?_, algebraMap ℂ A₁ (C.d 0 : ℂ)⁻¹ * a, algebraMap ℂ A₁ (C.d 0 : ℂ)⁻¹ * b,
    ?_, ?_, ?_⟩
  · rw [show (classicalGenerator C (.E 0)).1 = E₁ C 0 from rfl, rankOneRep,
      Sl2Weyl.rootLatticeRep_E]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.E, Sl2Weyl.up, qInt]
  · rw [show (classicalGenerator C (.F 0)).1 = F₁ C 0 from rfl, rankOneRep,
      Sl2Weyl.rootLatticeRep_F]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.F, Sl2Weyl.down, qInt]
  · have e : rankOneRep C (K₁ C (single 0 1)) = !![qX ^ C.d 0, 0; 0, (qX ^ C.d 0)⁻¹] := by
      rw [rankOneRep, show (single 0 1 : Fin 1 →₀ ℤ) = (RootDatum.rootLattice C).root default
        from rfl, Sl2Weyl.rootLatticeRep_K_root]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K]
    rw [show (classicalGenerator C (.H 0)).1 = ((C.d 0 : RatFunc ℂ) * (qX - 1))⁻¹ •
      (K₁ C (single 0 1) - 1) from rfl, map_smul, map_sub, map_one, e]
    have ha' : (a : RatFunc ℂ) = (qX - 1)⁻¹ * (qX ^ C.d 0 - 1) := by
      rw [← zpow_natCast, ← ha, inv_mul_cancel_left₀ X_sub_one_ne_zero]
    have hb' : (b : RatFunc ℂ) = (qX - 1)⁻¹ * ((qX ^ C.d 0)⁻¹ - 1) := by
      rw [← zpow_natCast, ← zpow_neg, ← hb, inv_mul_cancel_left₀ X_sub_one_ne_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha', hb'] <;> ring
  · rw [map_mul, AlgHom.commutes, ha1, Int.cast_natCast]
    exact inv_mul_cancel₀ hd
  · rw [map_mul, AlgHom.commutes, hb1, Int.cast_neg, Int.cast_natCast, mul_neg]
    exact congrArg Neg.neg (inv_mul_cancel₀ hd)

/-- For the symmetrizer `2` the element over `h` is half of `(K - 1) / (q - 1)`, which has the entries
`q + 1` and `-(q⁻¹ + q⁻²)` in the natural representation. -/
theorem rankOneRep_H_of_two (C : CartanDatum (Fin 1)) (h : C.d 0 = 2) :
    rankOneRep C (classicalGenerator C (.H 0)).1 =
      !![(qX + 1) / 2, 0; 0, -(qX⁻¹ + qX⁻¹ ^ 2) / 2] := by
  have e : rankOneRep C (K₁ C (single 0 1)) = !![qX ^ 2, 0; 0, (qX ^ 2)⁻¹] := by
    rw [rankOneRep, show (single 0 1 : Fin 1 →₀ ℤ) = (RootDatum.rootLattice C).root default
      from rfl, Sl2Weyl.rootLatticeRep_K_root]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K, h]
  rw [show (classicalGenerator C (.H 0)).1 = ((C.d 0 : RatFunc ℂ) * (qX - 1))⁻¹ •
    (K₁ C (single 0 1) - 1) from rfl, map_smul, map_sub, map_one, e, h]
  have hX := X_sub_one_ne_zero
  have hX' : (qX : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
    ring
  · field_simp
    ring

end Specialisation

/-! ### The specialisation in every type -/

section AllTypes

open Uq

variable {I : Type*} {C : CartanDatum I}

/-- The class of an element of `U_A` is zero exactly when it is a multiple of `q - 1` in `U_A`. -/
theorem specialise_eq_zero_iff (x : classicalForm C) :
    specialise C x = 0 ↔ ∃ y : classicalForm C, (x : U₁ C) = (qX - 1) • (y : U₁ C) :=
  FurtherTheory.QuantumGroup.specialise_eq_zero_iff

/-- A linear map that keeps `U_A` gives exactly one linear map on `U_1`, and the map of a
composite is the composite of the maps. -/
theorem specialisable_maps (f g : U₁ C →ₗ[RatFunc ℂ] U₁ C)
    (hf : ∀ x ∈ classicalForm C, f x ∈ classicalForm C)
    (hg : ∀ x ∈ classicalForm C, g x ∈ classicalForm C) :
    (∃! φ : ClassicalSpecialisation C →ₗ[ℂ] ClassicalSpecialisation C,
        ∀ x : classicalForm C, φ (specialise C x) = specialise C ⟨f x, hf _ x.2⟩) ∧
      ∀ φ ψ χ : ClassicalSpecialisation C →ₗ[ℂ] ClassicalSpecialisation C,
        (∀ x : classicalForm C, φ (specialise C x) = specialise C ⟨f x, hf _ x.2⟩) →
        (∀ x : classicalForm C, ψ (specialise C x) = specialise C ⟨g x, hg _ x.2⟩) →
        (∀ x : classicalForm C,
          χ (specialise C x) = specialise C ⟨f (g x), hf _ (hg _ x.2)⟩) →
          χ = φ.comp ψ := by
  refine ⟨FurtherTheory.QuantumGroup.existsUnique_induced f hf, fun φ ψ χ hφ hψ hχ => ?_⟩
  refine LinearMap.ext fun t => ?_
  obtain ⟨x, rfl⟩ := exists_one_tmul_eq C t
  exact (hχ x).trans ((congrArg φ (hψ x)).trans (hφ ⟨g x, hg _ x.2⟩)).symm

/-- The Chevalley involution of `U_q(𝔤)` keeps `U_A`, and on `U_1` it exchanges the classes over
`e_i` and `f_i` and changes the sign of the class over `h_i`. -/
theorem specialise_chevalley :
    ∃ h : ∀ x ∈ classicalForm C,
        chevalleyHom (RatFunc ℂ) q₁ (RootDatum.rootLattice C) x ∈ classicalForm C,
      ∀ i, specialise C ⟨_, h _ (classicalGenerator C (.E i)).2⟩ =
          specialise C (classicalGenerator C (.F i)) ∧
        specialise C ⟨_, h _ (classicalGenerator C (.F i)).2⟩ =
          specialise C (classicalGenerator C (.E i)) ∧
        specialise C ⟨_, h _ (classicalGenerator C (.H i)).2⟩ =
          -specialise C (classicalGenerator C (.H i)) := by
  refine ⟨fun _ => FurtherTheory.QuantumGroup.chevalleyHom_mem_classicalForm, fun i => ?_⟩
  refine ⟨congrArg (specialise C) (Subtype.ext (chevalleyHom_E i)),
    congrArg (specialise C) (Subtype.ext (chevalleyHom_F i)), ?_⟩
  have e : (⟨_, FurtherTheory.QuantumGroup.chevalleyHom_mem_classicalForm
      (classicalGenerator C (.H i)).2⟩ : classicalForm C) =
      -(⟨_, K_mem_classicalForm (-single i 1)⟩ * classicalGenerator C (.H i)) := Subtype.ext (by
    show chevalleyHom _ _ _ (((C.d i : RatFunc ℂ) * (qX - 1))⁻¹ • (K₁ C (single i 1) - 1)) =
      -(K₁ C (-single i 1) * (((C.d i : RatFunc ℂ) * (qX - 1))⁻¹ • (K₁ C (single i 1) - 1)))
    generalize ((C.d i : RatFunc ℂ) * (qX - 1))⁻¹ = r
    rw [map_smul, map_sub, map_one, chevalleyHom_K, mul_smul_comm, mul_sub, K_mul_K,
      neg_add_cancel, K_zero, mul_one, ← smul_neg, neg_sub])
  rw [e, (specialise C).map_neg, (specialise C).map_mul,
    FurtherTheory.QuantumGroup.specialise_K, one_mul]

/-- In every type exactly one algebra map from `U(𝔤)` to `U_1` takes the `e_i`, `f_i` and `h_i` to
the classes over them, and it is onto. -/
theorem existsUnique_from_enveloping [DecidableEq I] :
    ∃! φ : C.Enveloping →ₐ[ℂ] ClassicalSpecialisation C,
      (∀ i, φ (Enveloping.e C i) = specialise C (classicalGenerator C (.E i))) ∧
      (∀ i, φ (Enveloping.f C i) = specialise C (classicalGenerator C (.F i))) ∧
      (∀ i, φ (Enveloping.h C i) = specialise C (classicalGenerator C (.H i))) ∧
      Function.Surjective φ := by
  obtain ⟨φ, hφ, hs⟩ := FurtherTheory.QuantumGroup.exists_surjective_enveloping (C := C)
  refine ⟨φ, ⟨fun i => hφ (.E i), fun i => hφ (.F i), fun i => hφ (.H i), hs⟩,
    fun ψ ⟨hE, hF, hH, _⟩ => ?_⟩
  refine AlgHom.ext_of_adjoin_eq_top (Enveloping.adjoin_generators C) ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [(hE i).trans (hφ (.E i)).symm, (hF i).trans (hφ (.F i)).symm,
    (hH i).trans (hφ (.H i)).symm]

/-- In every type the classes over the generators satisfy the relations of Chevalley. -/
theorem specialise_relations [DecidableEq I] (i j : I) :
    specialise C (classicalGenerator C (.E i)) * specialise C (classicalGenerator C (.F j)) -
        specialise C (classicalGenerator C (.F j)) * specialise C (classicalGenerator C (.E i)) =
          (if i = j then specialise C (classicalGenerator C (.H i)) else 0) ∧
      specialise C (classicalGenerator C (.H i)) * specialise C (classicalGenerator C (.E j)) -
        specialise C (classicalGenerator C (.E j)) * specialise C (classicalGenerator C (.H i)) =
          (C.cartan i j : ℂ) • specialise C (classicalGenerator C (.E j)) ∧
      specialise C (classicalGenerator C (.H i)) * specialise C (classicalGenerator C (.F j)) -
        specialise C (classicalGenerator C (.F j)) * specialise C (classicalGenerator C (.H i)) =
          -(C.cartan i j : ℂ) • specialise C (classicalGenerator C (.F j)) ∧
      specialise C (classicalGenerator C (.H i)) * specialise C (classicalGenerator C (.H j)) =
        specialise C (classicalGenerator C (.H j)) *
          specialise C (classicalGenerator C (.H i)) := by
  obtain ⟨φ, ⟨hE, hF, hH, -⟩, -⟩ := existsUnique_from_enveloping (C := C)
  simp only [← hE, ← hF, ← hH, ← map_mul, ← map_sub, ← map_smul]
  refine ⟨?_, congrArg φ (Enveloping.lie_h_e C i j), congrArg φ (Enveloping.lie_h_f C i j),
    congrArg φ (Enveloping.commute_h_h C i j)⟩
  rw [Enveloping.lie_e_f]
  split_ifs
  exacts [rfl, map_zero φ]

/-- In every type `U_1` is not zero, the classes over the `h_i` are algebraically independent, and
those over `e_i` and `f_i` are not zero. -/
theorem specialisation_nonzero :
    (1 : ClassicalSpecialisation C) ≠ 0 ∧
      (∀ (n : ℕ) (v : Fin n → I), Function.Injective v → ∀ c : (Fin n →₀ ℕ) →₀ ℂ,
        (c.sum fun m r => r •
          (List.ofFn fun j => specialise C (classicalGenerator C (.H (v j))) ^ m j).prod) = 0 →
          c = 0) ∧
      ∀ i, specialise C (classicalGenerator C (.E i)) ≠ 0 ∧
        specialise C (classicalGenerator C (.F i)) ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := FurtherTheory.QuantumGroup.exists_torusFunctional (C := C) fun _ => 1
  refine ⟨fun h => ?_, fun n v hv c hc =>
    FurtherTheory.QuantumGroup.cartan_algebraicIndependent n v hv c hc, fun i => ?_⟩
  · have h1 := hψ []
    simp only [List.map_nil, List.prod_nil] at h1
    rw [h, ψ.map_zero] at h1
    exact zero_ne_one h1
  · have h := (specialise_relations (C := C) i i).1
    rw [if_pos rfl] at h
    have h0 : specialise C (classicalGenerator C (.H i)) ≠ 0 := fun h0 => by
      have h1 := hψ [i]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
      rw [h0, ψ.map_zero, Int.cast_one] at h1
      exact zero_ne_one h1
    refine ⟨fun e => h0 ?_, fun e => h0 ?_⟩ <;> rw [← h, e] <;> simp

/-- In every type `U_1` has at least two elements. -/
theorem specialisation_not_subsingleton : ¬ Subsingleton (ClassicalSpecialisation C) :=
  fun h => specialisation_nonzero.1 (h.elim _ _)

end AllTypes

/-! ### The generators and the involution -/

section Generators

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The generators satisfy the relations of Chevalley. -/
theorem serreGenerator_relations (i j : I) :
    ⁅C.serreGenerator (.E i), C.serreGenerator (.F j)⁆ =
        (if i = j then C.serreGenerator (.H i) else 0) ∧
      ⁅C.serreGenerator (.H i), C.serreGenerator (.E j)⁆ =
        C.cartan i j • C.serreGenerator (.E j) :=
  ⟨serre_lie_E_F C.cartan i j, serre_lie_H_E C.cartan i j⟩

/-- Their images in `U(𝔤)` are the Chevalley generators. -/
theorem ι_serreGenerator (i : I) :
    UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.E i)) = Enveloping.e C i ∧
      UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.F i)) = Enveloping.f C i ∧
        UniversalEnvelopingAlgebra.ι ℂ (C.serreGenerator (.H i)) = Enveloping.h C i :=
  ⟨rfl, rfl, rfl⟩

/-- They satisfy Serre's relations. -/
theorem serreGenerator_serre {i j : I} (hij : i ≠ j) :
    (fun z => ⁅C.serreGenerator (.E i), z⁆)^[(1 - C.cartan i j).toNat]
        (C.serreGenerator (.E j)) = 0 ∧
      (fun z => ⁅C.serreGenerator (.F i), z⁆)^[(1 - C.cartan i j).toNat]
        (C.serreGenerator (.F j)) = 0 :=
  ⟨(Module.End.pow_apply _ _ _).symm.trans (C.ad_pow_serreGenerator_E hij),
    (Module.End.pow_apply _ _ _).symm.trans (C.ad_pow_serreGenerator_F hij)⟩

/-- Every automorphism of the Dynkin diagram gives exactly one automorphism of `𝔤` that permutes
the generators, also when it does not preserve the symmetrizers. -/
theorem existsUnique_diagram_lieEquiv (σ : Equiv.Perm I) (hσ : C.IsDiagramAutomorphism σ) :
    ∃! θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ i, θ (C.serreGenerator (.E i)) = C.serreGenerator (.E (σ i))) ∧
        (∀ i, θ (C.serreGenerator (.F i)) = C.serreGenerator (.F (σ i))) ∧
          ∀ i, θ (C.serreGenerator (.H i)) = C.serreGenerator (.H (σ i)) :=
  C.existsUnique_lieEquiv_perm σ hσ.cartan_apply

end Generators

section Involution

variable {I : Type*} [DecidableEq I] {C : CartanDatum I}

/-- Two homomorphisms that agree on the generators are equal. -/
theorem generator_ext {φ ψ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : ∀ x, φ (C.serreGenerator x) = ψ (C.serreGenerator x)) : φ = ψ :=
  ReductiveDatum.lieAlgebra.serre_hom_ext ℂ C.cartan (fun i => h (.H i)) (fun i => h (.E i))
    fun i => h (.F i)

/-- The three maps composed in the involution exist for every automorphism of the diagram and
every non-zero character. -/
theorem exists_factors (τ : Equiv.Perm I) (hτ : C.IsDiagramAutomorphism τ) (s : I → ℂ)
    (hs : ∀ i, s i ≠ 0) :
    ∃ ω π a, C.IsChevalleyInvolution ω ∧ C.IsDiagramLift τ π ∧ C.IsCharacterAction s a := by
  obtain ⟨ω, hω⟩ := C.exists_lieHom_chevalley
  obtain ⟨π, hE, hF, hH⟩ := C.exists_lieHom_perm τ hτ.cartan_apply
  obtain ⟨a, ha⟩ := C.exists_lieHom_scale s hs
  exact ⟨ω, π, a, hω, fun i => ⟨hE i, hF i, hH i⟩, ha⟩

/-- An index has at most one classical braid operator. -/
theorem classicalOperator_unique {i : I}
    {T T' : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (hT : C.IsClassicalBraidOperator i T) (hU : C.IsClassicalBraidOperator i T') : T = T' := by
  have hE : ∀ j, T (C.serreGenerator (.E j)) = T' (C.serreGenerator (.E j)) := fun j => by
    rcases eq_or_ne i j with rfl | h
    · exact hT.1.trans hU.1.symm
    · exact (hT.2.2 j h).1.trans (hU.2.2 j h).1.symm
  have hF : ∀ j, T (C.serreGenerator (.F j)) = T' (C.serreGenerator (.F j)) := fun j => by
    rcases eq_or_ne i j with rfl | h
    · exact hT.2.1.trans hU.2.1.symm
    · exact (hT.2.2 j h).2.trans (hU.2.2 j h).2.symm
  refine generator_ext fun x => ?_
  rcases x with j | j | j
  · have h := (serreGenerator_relations C j j).1
    rw [if_pos rfl] at h
    rw [← h, LieHom.map_lie, LieHom.map_lie, hE, hF]
  · exact hE j
  · exact hF j

variable [Fintype I] {X : Set I} {τ : Equiv.Perm I} {s : I → ℂ}

/-- A pair and a character have at most one involution, in every type. -/
theorem involution_unique
    {θ θ' : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : C.IsSymmetricPairInvolution X τ s θ) (h' : C.IsSymmetricPairInvolution X τ s θ') :
    θ = θ' := by
  obtain ⟨hadm, -, ω, π, a, T, hω, hπ, ha, hT, hθ⟩ := h
  obtain ⟨-, -, ω', π', a', T', hω', hπ', ha', hT', hθ'⟩ := h'
  obtain rfl : ω = ω' := generator_ext fun x => by
    rcases x with i | i | i
    exacts [(hω i).2.2.trans (hω' i).2.2.symm, (hω i).1.trans (hω' i).1.symm,
      (hω i).2.1.trans (hω' i).2.1.symm]
  obtain rfl : π = π' := generator_ext fun x => by
    rcases x with i | i | i
    exacts [(hπ i).2.2.trans (hπ' i).2.2.symm, (hπ i).1.trans (hπ' i).1.symm,
      (hπ i).2.1.trans (hπ' i).2.1.symm]
  obtain rfl : a = a' := generator_ext fun x => by
    rcases x with i | i | i
    exacts [(ha i).2.2.trans (ha' i).2.2.symm, (ha i).1.trans (ha' i).1.symm,
      (ha i).2.1.trans (ha' i).2.1.symm]
  obtain ⟨w, hw⟩ := hadm.exists_isLongestWordIn
  refine LieEquiv.ext fun x => ?_
  rw [hθ w hw, hθ' w hw]
  refine congrArg a ?_
  have : ∀ u : List I, (∀ j ∈ u, j ∈ X) → ∀ y,
      u.foldr (fun j y => T j y) y = u.foldr (fun j y => T' j y) y := fun u hu y => by
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.foldr_cons, List.foldr_cons, ih fun j hj => hu j (List.mem_cons_of_mem _ hj),
        classicalOperator_unique (hT i (hu i List.mem_cons_self)) (hT' i (hu i List.mem_cons_self))]
  exact this w hw.1 _

/-- For `X = ∅`, in every type, the involution of a pair `(∅, τ)` squares to the identity, sends
`h_i` to `-h_(τ i)`, as `Θ α_i = -α_(τ i)`, and `f_i` to `-s_(τ i) e_(τ i)`. -/
theorem involution_values_empty
    {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (h : C.IsSymmetricPairInvolution ∅ τ s θ) :
    (∀ x, θ (θ x) = x) ∧ ∀ i,
      θ (C.serreGenerator (.H i)) = -C.serreGenerator (.H (τ i)) ∧
        θ (C.serreGenerator (.F i)) = -(s (τ i) • C.serreGenerator (.E (τ i))) := by
  obtain ⟨hadm, hs, ω, π, a, T, hω, hπ, ha, -, hθ⟩ := h
  have hx : ∀ x, θ x = a (π (ω x)) := hθ [] ((SymmetricPairSanity.isLongestWordIn_empty_iff []).2 rfl)
  have hτ : ∀ i, τ (τ i) = i := hadm.involutive
  have hst : ∀ i, s i = s (τ i) := SymmetricPairSanity.isTwistingCharacter_empty_apply hs
  have hsq : (a.comp (π.comp ω)).comp (a.comp (π.comp ω)) = LieHom.id := generator_ext fun x => by
    rcases x with i | i | i
    · simp [(hω _).2.2, (hπ _).2.2, (ha _).2.2, hτ]
    · simp [(hω _).1, (hω _).2.1, (hπ _).1, (hπ _).2.1, (ha _).1, (ha _).2.1, hτ, ← hst,
        hs.2.1 i, smul_smul]
    · simp [(hω _).1, (hω _).2.1, (hπ _).1, (hπ _).2.1, (ha _).1, (ha _).2.1, hτ, ← hst,
        hs.2.1 i, smul_smul]
  refine ⟨fun x => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [hx x, hx]
    exact LieHom.congr_fun hsq x
  · simp [hx, (hω i).2.2, (hπ i).2.2, (ha (τ i)).2.2]
  · simp [hx, (hω i).2.1, (hπ i).1, (ha (τ i)).1]

end Involution

section SlTwo

/-- The Lie algebra `𝔰𝔩₂` by Serre's presentation. -/
abbrev sl2 : Type := Matrix.ToLieAlgebra ℂ (typeA 1).cartan

/-- The generator `e`. -/
abbrev e₁ : sl2 := (typeA 1).serreGenerator (.E 0)

/-- The generator `f`. -/
abbrev f₁ : sl2 := (typeA 1).serreGenerator (.F 0)

/-- The generator `h`. -/
abbrev h₁ : sl2 := (typeA 1).serreGenerator (.H 0)

/-- A triple with the relations of `𝔰𝔩₂` in `𝔰𝔩₂` gives an endomorphism. -/
theorem exists_endo (H' E' F' : sl2) (hef : ⁅E', F'⁆ = H') (hhe : ⁅H', E'⁆ = (2 : ℤ) • E')
    (hhf : ⁅H', F'⁆ = -((2 : ℤ) • F')) :
    ∃ φ : sl2 →ₗ⁅ℂ⁆ sl2, φ h₁ = H' ∧ φ e₁ = E' ∧ φ f₁ = F' := by
  let g : Generators (Fin 1) → sl2 := fun x =>
    match x with
    | .H _ => H'
    | .E _ => E'
    | .F _ => F'
  let G : FreeLieAlgebra ℂ (Generators (Fin 1)) →ₗ⁅ℂ⁆ sl2 := FreeLieAlgebra.lift ℂ g
  have h2 : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => Gauge.cartanA_one_apply i j
  have hker : Relations.toIdeal ℂ (typeA 1).cartan ≤ G.ker := by
    rw [Relations.toIdeal, LieSubmodule.lieSpan_le]
    intro x hx
    rw [SetLike.mem_coe, LieHom.mem_ker]
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;> obtain ⟨⟨i, j⟩, rfl⟩ := hx <;>
      fin_cases i <;> fin_cases j
    all_goals simp [Relations.HH, Relations.EF, Relations.HE, Relations.HF, Relations.adE,
      Relations.adF, h2, G, g, hef, hhe, hhf, map_zsmul]
  let φ : sl2 →ₗ[ℂ] sl2 := Submodule.liftQ (Relations.toIdeal ℂ (typeA 1).cartan).toSubmodule
    (G : _ →ₗ[ℂ] sl2) fun x hx => LinearMap.mem_ker.mpr (LieHom.mem_ker.mp (hker hx))
  have hφ : ∀ x, φ (serreMk (typeA 1).cartan x) = G x := fun _ => rfl
  refine ⟨{ φ with map_lie' := fun {x y} => ?_ }, ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := serreMk_surjective (typeA 1).cartan x
    obtain ⟨b, rfl⟩ := serreMk_surjective (typeA 1).cartan y
    show φ ⁅_, _⁆ = ⁅φ _, φ _⁆
    rw [← serreMk_lie, hφ, hφ, hφ, LieHom.map_lie]
  all_goals exact (hφ _).trans (by simp [G, g])

/-- An endomorphism that squares to the identity on the generators is an involution. -/
theorem exists_involution (H' E' F' : sl2) (hef : ⁅E', F'⁆ = H')
    (hhe : ⁅H', E'⁆ = (2 : ℤ) • E') (hhf : ⁅H', F'⁆ = -((2 : ℤ) • F'))
    (hsq : ∀ φ : sl2 →ₗ⁅ℂ⁆ sl2, φ h₁ = H' → φ e₁ = E' → φ f₁ = F' →
      φ H' = h₁ ∧ φ E' = e₁ ∧ φ F' = f₁) :
    ∃ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, (∀ x, θ (θ x) = x) ∧ θ h₁ = H' ∧ θ e₁ = E' ∧ θ f₁ = F' := by
  obtain ⟨φ, hH, hE, hF⟩ := exists_endo H' E' F' hef hhe hhf
  obtain ⟨hH', hE', hF'⟩ := hsq φ hH hE hF
  have h : ∀ x, φ (φ x) = x := fun x => by
    let W : Submodule ℂ sl2 :=
      LinearMap.ker ((φ : sl2 →ₗ[ℂ] sl2) ∘ₗ (φ : sl2 →ₗ[ℂ] sl2) - LinearMap.id)
    have hW : ∀ y, y ∈ W ↔ φ (φ y) = y := fun y => by simp [W, sub_eq_zero]
    have := serre_eq_top (typeA 1).cartan W
      (fun i => by fin_cases i; exact (hW _).2 ((congrArg φ hH).trans hH'))
      (fun i => by fin_cases i; exact (hW _).2 ((congrArg φ hE).trans hE'))
      (fun i => by fin_cases i; exact (hW _).2 ((congrArg φ hF).trans hF'))
      (fun a ha b hb => (hW _).2 (by rw [φ.map_lie, φ.map_lie, (hW a).1 ha, (hW b).1 hb]))
    exact (hW x).1 (this ▸ Submodule.mem_top)
  exact ⟨{ φ with invFun := φ, left_inv := h, right_inv := h }, h, hH, hE, hF⟩

/-- The Chevalley involution of `𝔰𝔩₂`. -/
theorem exists_chevalley :
    ∃ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, (∀ x, θ (θ x) = x) ∧ θ h₁ = -h₁ ∧ θ e₁ = -f₁ ∧ θ f₁ = -e₁ := by
  have hEF : ⁅e₁, f₁⁆ = h₁ := (serre_lie_E_F (typeA 1).cartan 0 0).trans (if_pos rfl)
  have hHE : ⁅h₁, e₁⁆ = (2 : ℤ) • e₁ := serre_lie_H_E (typeA 1).cartan 0 0
  have hHF : ⁅h₁, f₁⁆ = -((2 : ℤ) • f₁) := serre_lie_H_F (typeA 1).cartan 0 0
  refine exists_involution _ _ _ ?_ ?_ ?_ fun φ hH hE hF => ?_
  · rw [neg_lie, lie_neg, neg_neg, ← lie_skew, hEF]
  · rw [neg_lie, lie_neg, neg_neg, hHF, smul_neg]
  · rw [neg_lie, lie_neg, neg_neg, hHE, smul_neg, neg_neg]
  · simp [hH, hE, hF]

/-- The inner involution `e ↦ -e`, `f ↦ -f` of `𝔰𝔩₂`. -/
theorem exists_inner :
    ∃ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, (∀ x, θ (θ x) = x) ∧ θ h₁ = h₁ ∧ θ e₁ = -e₁ ∧ θ f₁ = -f₁ := by
  have hEF : ⁅e₁, f₁⁆ = h₁ := (serre_lie_E_F (typeA 1).cartan 0 0).trans (if_pos rfl)
  have hHE : ⁅h₁, e₁⁆ = (2 : ℤ) • e₁ := serre_lie_H_E (typeA 1).cartan 0 0
  have hHF : ⁅h₁, f₁⁆ = -((2 : ℤ) • f₁) := serre_lie_H_F (typeA 1).cartan 0 0
  refine exists_involution _ _ _ ?_ ?_ ?_ fun φ hH hE hF => ?_
  · rw [neg_lie, lie_neg, neg_neg, hEF]
  · rw [lie_neg, hHE, smul_neg]
  · rw [lie_neg, hHF, smul_neg]
  · simp [hH, hE, hF]

/-- The generators of `𝔰𝔩₂` are different from their negatives. -/
theorem generators_ne_neg : e₁ ≠ -e₁ ∧ h₁ ≠ -h₁ ∧ f₁ ≠ -f₁ := by
  obtain ⟨φ, -, hH, hE, hF⟩ := Gauge.exists_serre_lift_sl2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := (congrArg φ h).trans (φ.map_neg _)
    change φ (serreE (CartanMatrix.A 1) 0) = -φ (serreE (CartanMatrix.A 1) 0) at h1
    rw [hE] at h1
    exact absurd (congrFun (congrFun h1 0) 1) (by norm_num [Gauge.sl2E])
  · have h1 := (congrArg φ h).trans (φ.map_neg _)
    change φ (serreH (CartanMatrix.A 1) 0) = -φ (serreH (CartanMatrix.A 1) 0) at h1
    rw [hH] at h1
    exact absurd (congrFun (congrFun h1 0) 0) (by norm_num [Gauge.sl2H])
  · have h1 := (congrArg φ h).trans (φ.map_neg _)
    change φ (serreF (CartanMatrix.A 1) 0) = -φ (serreF (CartanMatrix.A 1) 0) at h1
    rw [hF] at h1
    exact absurd (congrFun (congrFun h1 1) 0) (by norm_num [Gauge.sl2F])

/-- The three generators are a basis of `𝔰𝔩₂`. -/
theorem sl2_basis : Submodule.span ℂ {h₁, e₁, f₁} = ⊤ ∧
    ∀ a b c : ℂ, a • h₁ + b • e₁ + c • f₁ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨Gauge.serreA1_span_eq_top, fun a b c h => ?_⟩
  obtain ⟨φ, -, hH, hE, hF⟩ := Gauge.exists_serre_lift_sl2
  have h1 := congrArg φ h
  change φ (a • serreH (CartanMatrix.A 1) 0 + b • serreE (CartanMatrix.A 1) 0 +
    c • serreF (CartanMatrix.A 1) 0) = φ 0 at h1
  rw [map_add, map_add, map_smul, map_smul, map_smul, hH, hE, hF, map_zero] at h1
  have h00 := congrFun (congrFun h1 0) 0
  have h01 := congrFun (congrFun h1 0) 1
  have h10 := congrFun (congrFun h1 1) 0
  simp [Gauge.sl2H, Gauge.sl2E, Gauge.sl2F] at h00 h01 h10
  exact ⟨h00, h01, h10⟩

/-- The Lie algebra of `A₁` is `𝔰𝔩₂` of matrices, generator by generator. -/
theorem sl2_matrices :
    Module.finrank ℂ sl2 = 3 ∧ ∃ φ : sl2 ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ,
      (φ e₁ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] ∧
      (φ f₁ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] ∧
      (φ h₁ : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] :=
  ⟨finrank_serre_typeA_one.1, exists_lieEquiv_sl_two⟩

/-- The pair `(I, id)` of `A₁` is admissible. -/
theorem univ_admissible : (typeA 1).IsAdmissiblePair Set.univ 1 := by
  have hX : (Set.univ : Set (Fin 1)) = {0} :=
    (Set.eq_univ_of_forall fun i => Subsingleton.elim i 0).symm
  exact
    { isDiagramAutomorphism := SymmetricPairSanity.isDiagramAutomorphism_one
      involutive := fun _ => rfl
      apply_mem_iff := fun _ => Iff.rfl
      exists_isLongestWordIn := ⟨[0], hX ▸
        (SymmetricPairSanity.isLongestWordIn_singleton_iff 0 _).2 rfl⟩
      wordProd_single := fun w hw j _ => by
        obtain rfl := (SymmetricPairSanity.isLongestWordIn_singleton_iff 0 w).1 (hX ▸ hw)
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [rootLatticeReflection_single_self]
      even_corootSum := fun _ _ i hi _ => absurd trivial hi }

/-- `Θ = id` for `X = I` in rank one. -/
theorem satakeTheta_univ :
    (typeA 1).satakeTheta Set.univ 1 (single 0 1) = single 0 1 := by
  have hX : (Set.univ : Set (Fin 1)) = {0} :=
    (Set.eq_univ_of_forall fun i => Subsingleton.elim i 0).symm
  rw [SymmetricPairSanity.satakeTheta_single (w := [0])
    (hX ▸ (SymmetricPairSanity.isLongestWordIn_singleton_iff 0 _).2 rfl)]
  simp [rootLatticeReflection_single_self]

/-- For `𝔰𝔩₂` the condition on the Cartan subalgebra says `θ h = c • h` with `Θ α = c α`. -/
theorem cartan_condition_iff (θ : sl2 ≃ₗ⁅ℂ⁆ sl2) (X : Set (Fin 1)) (c : ℤ)
    (hc : (typeA 1).satakeTheta X 1 (single 0 1) = single 0 c) :
    (∀ i, ((typeA 1).d i : ℂ) • θ ((typeA 1).serreGenerator (.H i)) =
      ∑ j, (((typeA 1).satakeTheta X 1 (single i 1) j : ℂ) * ((typeA 1).d j : ℂ)) •
        (typeA 1).serreGenerator (.H j)) ↔ θ h₁ = (c : ℂ) • h₁ := by
  have hd : ((typeA 1).d 0 : ℂ) = 1 := by simp [typeA, ofSymm]
  simp [Fin.forall_fin_one, hc, hd]

/-- The Chevalley involution of `𝔰𝔩₂` is the classical braid operator at its index. -/
theorem exists_univ_operator :
    ∃ T : sl2 →ₗ⁅ℂ⁆ sl2, (typeA 1).IsClassicalBraidOperator 0 T := by
  obtain ⟨θ, -, -, hE, hF⟩ := exists_chevalley
  exact ⟨θ.toLieHom, hE, hF, fun j hj => absurd (Subsingleton.elim _ _) hj⟩

/-- For `X = I` the identity is the involution, and neither the inner involution nor the
Chevalley involution is. -/
theorem isSymmetricPairInvolution_univ :
    (typeA 1).IsSymmetricPairInvolution Set.univ 1 (fun _ => 1) LieEquiv.refl ∧
      ∀ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, θ e₁ = -e₁ ∨ θ h₁ = -h₁ →
        ¬ (typeA 1).IsSymmetricPairInvolution Set.univ 1 (fun _ => 1) θ := by
  obtain ⟨ω, hinv, hH, hE, hF⟩ := exists_chevalley
  have hX : (Set.univ : Set (Fin 1)) = {0} :=
    (Set.eq_univ_of_forall fun i => Subsingleton.elim i 0).symm
  have hid : (typeA 1).IsSymmetricPairInvolution Set.univ 1 (fun _ => 1) LieEquiv.refl := by
    refine ⟨univ_admissible, ⟨univ_admissible, fun _ => one_ne_zero,
        fun _ _ => rfl, fun i hi => absurd trivial hi⟩,
      ω.toLieHom, LieHom.id, LieHom.id, fun _ => ω.toLieHom,
      fun i => Subsingleton.elim 0 i ▸ ⟨hE, hF, hH⟩, fun i => by simp, fun i => by simp,
      fun j _ => Subsingleton.elim 0 j ▸ ⟨hE, hF, fun k hk => absurd (Subsingleton.elim _ _) hk⟩,
      fun w hw x => ?_⟩
    obtain rfl := (SymmetricPairSanity.isLongestWordIn_singleton_iff 0 w).1 (hX ▸ hw)
    simp [hinv]
  refine ⟨hid, fun θ hθ h => ?_⟩
  obtain rfl := involution_unique hid h
  rcases hθ with he | hh
  · exact generators_ne_neg.1 he
  · exact generators_ne_neg.2.1 hh

/-- For `X = ∅` the Chevalley involution is the involution, and neither the identity nor the
inner involution is. -/
theorem isSymmetricPairInvolution_split (θ : sl2 ≃ₗ⁅ℂ⁆ sl2) :
    (θ h₁ = -h₁ → θ e₁ = -f₁ → θ f₁ = -e₁ →
        (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ) ∧
      (θ h₁ = h₁ → ¬ (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ) := by
  have hsplit : ∀ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, θ h₁ = -h₁ → θ e₁ = -f₁ → θ f₁ = -e₁ →
      (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ := fun θ hH hE hF => by
    refine ⟨SymmetricPairSanity.isAdmissiblePair_empty
        SymmetricPairSanity.isDiagramAutomorphism_one (fun _ => rfl),
      SymmetricPairSanity.isTwistingCharacter_one SymmetricPairSanity.isDiagramAutomorphism_one
        (fun _ => rfl),
      θ.toLieHom, LieHom.id, LieHom.id, fun _ => LieHom.id,
      fun i => Subsingleton.elim 0 i ▸ ⟨hE, hF, hH⟩, fun i => by simp, fun i => by simp,
      fun j hj => absurd hj (Set.notMem_empty j), fun w hw x => ?_⟩
    obtain rfl := (SymmetricPairSanity.isLongestWordIn_empty_iff w).1 hw
    rfl
  refine ⟨hsplit θ, fun hh h => ?_⟩
  obtain ⟨θ', -, hH, hE, hF⟩ := exists_chevalley
  obtain rfl := involution_unique (hsplit θ' hH hE hF) h
  exact generators_ne_neg.2.1 (hh.symm.trans hH)

/-- The split pair of `𝔰𝔩₂`: the Chevalley involution is the involution of `(∅, id)`, with
`θ e = -f`; an inner involution is not. -/
theorem exists_split_example :
    (∃ θ, (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ ∧
        θ h₁ = -h₁ ∧ θ e₁ = -f₁ ∧ θ f₁ = -e₁) ∧
      ∃ θ : sl2 ≃ₗ⁅ℂ⁆ sl2, (∀ x, θ (θ x) = x) ∧
        ¬ (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ := by
  obtain ⟨θ, -, hH, hE, hF⟩ := exists_chevalley
  obtain ⟨θ', hinv', hH', -, -⟩ := exists_inner
  exact ⟨⟨θ, (isSymmetricPairInvolution_split θ).1 hH hE hF, hH, hE, hF⟩,
    ⟨θ', hinv', (isSymmetricPairInvolution_split θ').2 hH'⟩⟩

/-- In rank one the involutions of both pairs square to the identity, fix `e` and `f` for `X = I`,
and are `Θ` on the Cartan subalgebra, where the simple root corresponds to `d h`. -/
theorem involution_values_sl2 :
    (∀ θ, (typeA 1).IsSymmetricPairInvolution Set.univ 1 (fun _ => 1) θ →
      (∀ x, θ (θ x) = x) ∧ θ e₁ = e₁ ∧ θ f₁ = f₁ ∧
        ∀ i, ((typeA 1).d i : ℂ) • θ ((typeA 1).serreGenerator (.H i)) =
          ∑ j, (((typeA 1).satakeTheta Set.univ 1 (single i 1) j : ℂ) * ((typeA 1).d j : ℂ)) •
            (typeA 1).serreGenerator (.H j)) ∧
      ∀ θ, (typeA 1).IsSymmetricPairInvolution ∅ 1 (fun _ => 1) θ →
        (∀ x, θ (θ x) = x) ∧
          ∀ i, ((typeA 1).d i : ℂ) • θ ((typeA 1).serreGenerator (.H i)) =
            ∑ j, (((typeA 1).satakeTheta ∅ 1 (single i 1) j : ℂ) * ((typeA 1).d j : ℂ)) •
              (typeA 1).serreGenerator (.H j) := by
  refine ⟨fun θ h => ?_, fun θ h => ?_⟩
  · obtain rfl := involution_unique isSymmetricPairInvolution_univ.1 h
    exact ⟨fun _ => rfl, rfl, rfl,
      (cartan_condition_iff LieEquiv.refl _ 1 satakeTheta_univ).2 (by simp)⟩
  · obtain ⟨θ', hinv, hH, hE, hF⟩ := exists_chevalley
    obtain rfl := involution_unique ((isSymmetricPairInvolution_split θ').1 hH hE hF) h
    exact ⟨hinv, (cartan_condition_iff θ' _ (-1)
      ((SymmetricPairSanity.satakeTheta_empty 1 0).trans (single_neg 0 1).symm)).2 (by simp [hH])⟩

end SlTwo

section QuasiSplit

/-- The Lie algebra `𝔰𝔩₃` by Serre's presentation. -/
abbrev sl3 : Type := Matrix.ToLieAlgebra ℂ (typeA 2).cartan

/-- The exchange of the two nodes of `A₂`. -/
abbrev exchange : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The quasi-split pair `(∅, τ)` of `A₂`, `τ` exchanging the nodes, with the character `c` on both
nodes: it has an involution, which sends `f_0` to `-c e_1`, and so to `-e_1` for Kolb's `c = 1`
and to `-2 e_1` for `c = 2`. -/
theorem exists_quasiSplit_example (c : ℂ) (hc : c ≠ 0) :
    ∃ θ, (typeA 2).IsSymmetricPairInvolution ∅ exchange (fun _ => c) θ ∧
      θ ((typeA 2).serreGenerator (.F 0)) = -(c • (typeA 2).serreGenerator (.E 1)) := by
  have hne : ∀ i, exchange i ≠ i := by decide
  have hτ : ∀ i, exchange (exchange i) = i := fun i => Equiv.swap_apply_self 0 1 i
  have hw : (typeA 2).longestWordOf ∅ = [] :=
    (SymmetricPairSanity.longestWordOf_values (C := typeA 2) 0).1
  have hs : (typeA 2).IsTwistingCharacter ∅ exchange fun _ => c := by
    refine ⟨SymmetricPairSanity.isAdmissiblePair_empty SymmetricPairSanity.typeA_two_swap hτ,
      fun _ => hc,
      fun i hi => (hi.elim (Set.notMem_empty i) (hne i)).elim, fun i _ _ => ?_⟩
    rw [hw]; simp [corootSum]
  obtain ⟨ω, π, a, hω, hπ, ha⟩ :=
    exists_factors exchange SymmetricPairSanity.typeA_two_swap (fun _ => c) fun _ => hc
  let φ := a.comp (π.comp ω)
  have hsq : φ.comp φ = LieHom.id := generator_ext fun x => by
    rcases x with i | i | i <;>
      simp [φ, (hω _).1, (hω _).2.1, (hω _).2.2, (hπ _).1, (hπ _).2.1, (hπ _).2.2, (ha _).1,
        (ha _).2.1, (ha _).2.2, hτ, hc, smul_smul]
  have hinv : ∀ x, φ (φ x) = x := fun x => LieHom.congr_fun hsq x
  refine ⟨{ φ with invFun := φ, left_inv := hinv, right_inv := hinv },
    ⟨SymmetricPairSanity.isAdmissiblePair_empty SymmetricPairSanity.typeA_two_swap hτ, hs,
      ω, π, a, fun _ => LieHom.id, hω, hπ, ha, fun j hj => absurd hj (Set.notMem_empty j),
      fun w hw x => ?_⟩, ?_⟩
  · obtain rfl := (SymmetricPairSanity.isLongestWordIn_empty_iff w).1 hw
    rfl
  · change a (π (ω _)) = _
    simp [(hω 0).2.1, (hπ 0).1, (ha 1).1]

end QuasiSplit

/-- If `y` and `z` commute and `(ad x)²` kills both, then `[x, y]` and `[x, z]` commute. -/
theorem lie_lie_lie_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L] {x y z : L} (hyz : ⁅y, z⁆ = 0)
    (hy : ⁅x, ⁅x, y⁆⁆ = 0) (hz : ⁅x, ⁅x, z⁆⁆ = 0) : ⁅⁅x, y⁆, ⁅x, z⁆⁆ = 0 := by
  have h : ⁅x, ⁅x, ⁅y, z⁆⁆⁆ = 0 := by rw [hyz, lie_zero, lie_zero]
  rw [leibniz_lie x y z, lie_add, leibniz_lie x ⁅x, y⁆, leibniz_lie x y, hy, hz, zero_lie, lie_zero,
    zero_add, add_zero] at h
  exact (smul_eq_zero.1 ((two_smul ℂ _).trans h)).resolve_left two_ne_zero

/-- For `({1}, reversal)` of `A₃` and any twisting character `s` the involution sends `f_0` to
`-s_2 [e_1, e_2]`; for `(1, 1, -1)` this is `[e_1, e_2]`. -/
theorem typeA_three_involution_apply {s : Fin 3 → ℂ}
    {θ : Matrix.ToLieAlgebra ℂ (typeA 3).cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ (typeA 3).cartan}
    (h : (typeA 3).IsSymmetricPairInvolution {1} (Equiv.swap 0 2) s θ) :
    θ ((typeA 3).serreGenerator (.F 0)) =
      -(s 2 • ⁅(typeA 3).serreGenerator (.E 1), (typeA 3).serreGenerator (.E 2)⁆) := by
  obtain ⟨ω, π, a, T, hω, hπ, ha, hT, hθ⟩ := h.2.2
  have h1 : s 1 = 1 := h.2.1.2.2.1 1 (Or.inl rfl)
  simp [hθ [1] ((SymmetricPairSanity.isLongestWordIn_singleton_iff 1 _).2 rfl), (hω 0).2.1,
    (hπ 0).1, ((hT 1 rfl).2.2 2 (by decide)).1, show (typeA 3).cartan 1 2 = -1 by decide,
    LieHom.map_lie, (ha 1).1, (ha 2).1, h1]
  rw [← smul_neg, lie_skew]

/-- The pair `({1}, reversal)` of `A₃` with the character `(1, 1, -1)` has an involution, of square
one, sending `f_0` to `[e_1, e_2]` and `e_0` to `-[f_1, f_2]`. -/
theorem exists_typeA_three_example :
    ∃ θ, (typeA 3).IsSymmetricPairInvolution {1} (Equiv.swap 0 2) ![1, 1, -1] θ ∧
      (∀ x, θ (θ x) = x) ∧
      θ ((typeA 3).serreGenerator (.F 0)) =
        ⁅(typeA 3).serreGenerator (.E 1), (typeA 3).serreGenerator (.E 2)⁆ ∧
      θ ((typeA 3).serreGenerator (.E 0)) =
        -⁅(typeA 3).serreGenerator (.F 1), (typeA 3).serreGenerator (.F 2)⁆ := by
  let C := typeA 3
  let e := fun i => C.serreGenerator (.E i)
  let f := fun i => C.serreGenerator (.F i)
  let h := fun i => C.serreGenerator (.H i)
  have hc : ∀ i j, C.cartan i j = (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix _ _ ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have HE : ∀ i j, ⁅h i, e j⁆ = C.cartan i j • e j := fun i j => serre_lie_H_E C.cartan i j
  have HF : ∀ i j, ⁅h i, f j⁆ = -(C.cartan i j • f j) := fun i j => serre_lie_H_F C.cartan i j
  have HH : ∀ i j, ⁅h i, h j⁆ = 0 := fun i j => serre_lie_H_H C.cartan i j
  have EF : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0 := fun i j => serre_lie_E_F C.cartan i j
  have FE : ∀ i j, ⁅f j, e i⁆ = -(if i = j then h i else 0) := fun i j => by rw [← lie_skew, EF]
  have FH : ∀ i j, ⁅f j, h i⁆ = C.cartan i j • f j := fun i j => by rw [← lie_skew, HF, neg_neg]
  let A := fun a => ⁅e 1, e a⁆
  let B := fun a => ⁅f 1, f a⁆
  have hA : ∀ a, A a = ⁅e 1, e a⁆ := fun _ => rfl
  have hB : ∀ a, B a = ⁅f 1, f a⁆ := fun _ => rfl
  have eA : ∀ a, a ≠ 1 → ⁅e 1, A a⁆ = 0 ∧ ⁅A a, e a⁆ = 0 ∧ ⁅f 1, A a⁆ = e a := by
    intro a ha
    obtain ⟨h1a, ha1⟩ : C.cartan 1 a = -1 ∧ C.cartan a 1 = -1 := by
      fin_cases a <;> simp [hc] at ha ⊢
    refine ⟨serre_lie_E_E_E C.cartan h1a, ?_, ?_⟩
    · rw [hA, ← lie_skew, ← lie_skew (e 1) (e a), lie_neg, neg_neg]
      exact serre_lie_E_E_E C.cartan ha1
    · rw [hA, leibniz_lie, FE, FE, if_pos rfl, if_neg ha, neg_zero, lie_zero, add_zero,
        neg_lie, HE, h1a]
      simp
  have fB : ∀ a, a ≠ 1 → ⁅f 1, B a⁆ = 0 ∧ ⁅B a, f a⁆ = 0 ∧ ⁅e 1, B a⁆ = f a := by
    intro a ha
    obtain ⟨h1a, ha1⟩ : C.cartan 1 a = -1 ∧ C.cartan a 1 = -1 := by
      fin_cases a <;> simp [hc] at ha ⊢
    refine ⟨serre_lie_F_F_F C.cartan h1a, ?_, ?_⟩
    · rw [hB, ← lie_skew, ← lie_skew (f 1) (f a), lie_neg, neg_neg]
      exact serre_lie_F_F_F C.cartan ha1
    · rw [hB, leibniz_lie, EF, EF, if_pos rfl, if_neg ha.symm, lie_zero, add_zero, HF, h1a]
      simp
  have AB : ∀ a b, a ≠ 1 → b ≠ 1 → ⁅A a, B b⁆ = if a = b then -(h a + h 1) else 0 := by
    intro a b ha hb
    have h1 : ⁅e a, B b⁆ = ⁅f 1, if a = b then h a else 0⁆ := by
      rw [hB, leibniz_lie, EF, EF, if_neg ha, zero_lie, zero_add]
    rw [hA, lie_lie, (fB b hb).2.2, h1, EF]
    split_ifs with hab
    · subst hab
      obtain h1a : C.cartan a 1 = -1 := by fin_cases a <;> simp [hc] at ha ⊢
      rw [FH, h1a, lie_smul, EF]
      simp; abel
    · simp
  have AA : ∀ a b, a ≠ 1 → b ≠ 1 → a ≠ b → ⁅A a, A b⁆ = 0 ∧ ⁅B a, B b⁆ = 0 := by
    intro a b ha hb hab
    have h0 : C.cartan a b = 0 := by
      fin_cases a <;> fin_cases b <;> simp [hc] at ha hb hab ⊢
    exact ⟨lie_lie_lie_eq_zero (by
        have := ReductiveDatum.lieAlgebra.serre_ad_E ℂ C.cartan a b
        simp [h0] at this; exact this)
      (eA a ha).1 (eA b hb).1,
      lie_lie_lie_eq_zero (by
        have := ReductiveDatum.lieAlgebra.serre_ad_F ℂ C.cartan a b
        simp [h0] at this; exact this)
      (fB a ha).1 (fB b hb).1⟩
  let h' : Fin 3 → _ := ![h 0 + h 1, -h 1, h 2 + h 1]
  let e' : Fin 3 → _ := ![A 0, -f 1, A 2]
  let f' : Fin 3 → _ := ![-B 0, -e 1, -B 2]
  obtain ⟨eA0, eA0', fA0⟩ := eA 0 (by decide)
  obtain ⟨eA2, eA2', fA2⟩ := eA 2 (by decide)
  obtain ⟨fB0, fB0', eB0⟩ := fB 0 (by decide)
  obtain ⟨fB2, fB2', eB2⟩ := fB 2 (by decide)
  obtain ⟨A02, B02⟩ := AA 0 2 (by decide) (by decide) (by decide)
  obtain ⟨A20, B20⟩ := AA 2 0 (by decide) (by decide) (by decide)
  have hA' : ∀ i a, ⁅h i, A a⁆ = (C.cartan i 1 + C.cartan i a) • A a := fun i a => by
    rw [hA, leibniz_lie, HE, HE, smul_lie, lie_smul, add_smul]
  have hB' : ∀ i a, ⁅h i, B a⁆ = -((C.cartan i 1 + C.cartan i a) • B a) := fun i a => by
    rw [hB, leibniz_lie, HF, HF, neg_lie, lie_neg, smul_lie, lie_smul, add_smul, neg_add]
  obtain ⟨T, -, hTE, hTF⟩ := C.exists_lieHom_family h' e' f'
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h', HH])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [h', e', f', FE, AB, ← lie_skew (A _) (e 1), eA0, eA2, fB0, fB2])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', e', HF, hA', hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', f', HE, hB', hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [e', hc, pow_succ, ← lie_skew (A _) (f 1), fA0, fA2, eA0', eA2', FE, A02, A20])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [f', hc, pow_succ, ← lie_skew (B _) (e 1), eB0, eB2, fB0', fB2', EF, B02, B20])
  have hT : C.IsClassicalBraidOperator 1 T := by
    refine ⟨(hTE 1).trans rfl, (hTF 1).trans rfl, fun j hj => ?_⟩
    fin_cases j <;> first
      | exact absurd rfl hj
      | exact ⟨(hTE _).trans (by simp [e', hA, e, C, hc]),
          (hTF _).trans (by simp [f', hB, f, C, hc])⟩
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s : Fin 3 → ℂ := ![1, 1, -1]
  have hadm := SymmetricPairSanity.typeA_three_admissible.1
  have hw : C.longestWordOf {1} = [1] := (SymmetricPairSanity.isLongestWordIn_singleton_iff 1 _).1
    (C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn)
  have hs : C.IsTwistingCharacter {1} τ s := by
    refine ⟨hadm, fun i => ?_, fun i hi => ?_, fun i hi hiτ => ?_⟩
    · fin_cases i <;> simp [s]
    · fin_cases i <;> simp [s, τ] at hi ⊢
    · rw [hw, SymmetricPairSanity.corootSum_singleton]
      fin_cases i <;> simp [s, τ, hc] at hi hiτ ⊢
  obtain ⟨ω, π, a, hω, hπ, ha⟩ :=
    exists_factors (C := C) τ SymmetricPairSanity.typeA_three_rev s hs.2.1
  let φ := a.comp (T.comp (π.comp ω))
  have hφ : ∀ i, φ (e i) = (![-B 2, e 1, B 0] : Fin 3 → _) i ∧
      φ (f i) = (![A 2, f 1, -A 0] : Fin 3 → _) i := fun i => by
    have aA : ∀ b, a (A b) = (s 1 * s b) • A b := fun b => by
      simp [hA, e, (ha _).1, smul_smul, mul_comm]
    have aB : ∀ b, a (B b) = ((s 1)⁻¹ * (s b)⁻¹) • B b := fun b => by
      simp [hB, f, (ha _).2.1, smul_smul, mul_comm]
    fin_cases i <;>
      simp [φ, e, f, C, τ, (hω _).1, (hω _).2.1, (hπ _).1, (hπ _).2.1, hTE, hTF, e', f', aA, aB,
        (ha _).1, (ha _).2.1, s, show Equiv.swap (0 : Fin 3) 2 1 = 1 from rfl]
  have hsq : φ.comp φ = LieHom.id := by
    rw [hA] at fA0 fA2
    rw [hB] at eB0 eB2
    have hE : ∀ i, φ (φ (e i)) = e i := fun i => by
      fin_cases i <;> simp [(hφ _).1, (hφ _).2, hA, hB, fA2, -lie_lie]
      rw [← lie_skew, ← lie_skew (e 0) (e 1), lie_neg, neg_neg, fA0]
    have hF : ∀ i, φ (φ (f i)) = f i := fun i => by
      fin_cases i <;> simp [(hφ _).1, (hφ _).2, hA, hB, eB0, -lie_lie]
      rw [← lie_skew, ← lie_skew (f 2) (f 1), lie_neg, neg_neg, eB2]
    refine generator_ext fun x => ?_
    rcases x with i | i | i
    · change φ (φ (h i)) = h i
      rw [show h i = ⁅e i, f i⁆ by rw [EF, if_pos rfl], LieHom.map_lie, LieHom.map_lie, hE, hF]
    exacts [hE i, hF i]
  have hinv : ∀ x, φ (φ x) = x := fun x => LieHom.congr_fun hsq x
  refine ⟨{ φ with invFun := φ, left_inv := hinv, right_inv := hinv },
    ⟨hadm, hs, ω, π, a, fun _ => T, hω, hπ, ha, fun j hj => hj ▸ hT, fun w hw x => ?_⟩,
    hinv, (hφ 0).2, (hφ 0).1⟩
  obtain rfl := (SymmetricPairSanity.isLongestWordIn_singleton_iff 1 w).1 hw
  rfl

section Quaternionic

/-- Serre's relations for the root vector `[x, y]` of a chain `x`, `y`, `z` of three nodes. -/
theorem lie_chain {L : Type*} [LieRing L] [LieAlgebra ℂ L] {x y z : L} (hxz : ⁅x, z⁆ = 0)
    (hxy : ⁅x, ⁅x, y⁆⁆ = 0) (hyz : ⁅y, ⁅y, z⁆⁆ = 0) (hzy : ⁅z, ⁅z, y⁆⁆ = 0) :
    ⁅⁅x, y⁆, ⁅⁅x, y⁆, z⁆⁆ = 0 ∧ ⁅z, ⁅z, ⁅x, y⁆⁆⁆ = 0 := by
  have h1 : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ := by rw [lie_lie, hxz, lie_zero, sub_zero]
  have h2 : ⁅x, ⁅x, ⁅y, z⁆⁆⁆ = 0 := by
    rw [← h1, leibniz_lie, hxy, hxz, zero_lie, lie_zero, add_zero]
  have h3 : ⁅z, x⁆ = 0 := by rw [← lie_skew, hxz, neg_zero]
  exact ⟨h1 ▸ lie_lie_lie_eq_zero hyz hxy h2, by
    rw [leibniz_lie z x, h3, zero_lie, zero_add, leibniz_lie z x, h3, hzy, zero_lie, lie_zero,
      add_zero]⟩

/-- For `A₃` the classical braid operator at the first node exists. -/
theorem exists_braidOperator_typeA_three : ∃ T, (typeA 3).IsClassicalBraidOperator 0 T := by
  let C := typeA 3
  let e := fun i => C.serreGenerator (.E i)
  let f := fun i => C.serreGenerator (.F i)
  let h := fun i => C.serreGenerator (.H i)
  have hc : ∀ i j, C.cartan i j = (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix _ _ ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have HE : ∀ i j, ⁅h i, e j⁆ = C.cartan i j • e j := fun i j => serre_lie_H_E C.cartan i j
  have HF : ∀ i j, ⁅h i, f j⁆ = -(C.cartan i j • f j) := fun i j => serre_lie_H_F C.cartan i j
  have HH : ∀ i j, ⁅h i, h j⁆ = 0 := fun i j => serre_lie_H_H C.cartan i j
  have EF : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0 := fun i j => serre_lie_E_F C.cartan i j
  have FE : ∀ i j, ⁅f j, e i⁆ = -(if i = j then h i else 0) := fun i j => by rw [← lie_skew, EF]
  have e02 : ⁅e 0, e 2⁆ = 0 ∧ ⁅f 0, f 2⁆ = 0 := by
    have h1 := ReductiveDatum.lieAlgebra.serre_ad_E ℂ C.cartan 0 2
    have h2 := ReductiveDatum.lieAlgebra.serre_ad_F ℂ C.cartan 0 2
    simp [hc] at h1 h2
    exact ⟨h1, h2⟩
  have e20 : ⁅e 2, e 0⁆ = 0 ∧ ⁅f 2, f 0⁆ = 0 := by
    rw [← lie_skew, e02.1, ← lie_skew, e02.2, neg_zero]
    exact ⟨rfl, rfl⟩
  have se : ∀ {i j}, C.cartan i j = -1 → ⁅e i, ⁅e i, e j⁆⁆ = 0 := serre_lie_E_E_E C.cartan
  have sf : ∀ {i j}, C.cartan i j = -1 → ⁅f i, ⁅f i, f j⁆⁆ = 0 := serre_lie_F_F_F C.cartan
  let A := ⁅e 0, e 1⁆
  let B := ⁅f 0, f 1⁆
  have eA : ⁅e 0, A⁆ = 0 ∧ ⁅e 1, A⁆ = 0 ∧ ⁅f 0, A⁆ = e 1 ∧ ⁅f 1, A⁆ = -e 0 ∧ ⁅f 2, A⁆ = 0 := by
    refine ⟨se (by simp [hc]), ?_, ?_, ?_, ?_⟩
    · change ⁅e 1, ⁅e 0, e 1⁆⁆ = 0
      rw [← lie_skew (e 0) (e 1), lie_neg, se (by simp [hc]), neg_zero]
    · change ⁅f 0, ⁅e 0, e 1⁆⁆ = e 1
      rw [leibniz_lie, FE, FE]
      simp [HE, hc]
    · change ⁅f 1, ⁅e 0, e 1⁆⁆ = -e 0
      rw [leibniz_lie, FE, FE]
      simp [← lie_skew (e 0) (h 1), HE, hc]
    · change ⁅f 2, ⁅e 0, e 1⁆⁆ = 0
      rw [leibniz_lie, FE, FE]
      simp
  have fB : ⁅f 0, B⁆ = 0 ∧ ⁅f 1, B⁆ = 0 ∧ ⁅e 0, B⁆ = f 1 ∧ ⁅e 1, B⁆ = -f 0 ∧ ⁅e 2, B⁆ = 0 := by
    refine ⟨sf (by simp [hc]), ?_, ?_, ?_, ?_⟩
    · change ⁅f 1, ⁅f 0, f 1⁆⁆ = 0
      rw [← lie_skew (f 0) (f 1), lie_neg, sf (by simp [hc]), neg_zero]
    · change ⁅e 0, ⁅f 0, f 1⁆⁆ = f 1
      rw [leibniz_lie, EF, EF]
      simp [HF, hc]
    · change ⁅e 1, ⁅f 0, f 1⁆⁆ = -f 0
      rw [leibniz_lie, EF, EF]
      simp [← lie_skew (f 0) (h 1), HF, hc]
    · change ⁅e 2, ⁅f 0, f 1⁆⁆ = 0
      rw [leibniz_lie, EF, EF]
      simp
  obtain ⟨e0A, e1A, f0A, f1A, f2A⟩ := eA
  obtain ⟨f0B, f1B, e0B, e1B, e2B⟩ := fB
  have AB : ⁅A, B⁆ = -(h 0 + h 1) := by
    change ⁅⁅e 0, e 1⁆, B⁆ = _
    rw [lie_lie, e1B, e0B, lie_neg, EF, EF, if_pos rfl, if_pos rfl]
    abel
  have sA : ⁅A, ⁅A, e 2⁆⁆ = 0 ∧ ⁅e 2, ⁅e 2, A⁆⁆ = 0 :=
    lie_chain e02.1 e0A (se (by simp [hc])) (se (by simp [hc]))
  have sB : ⁅B, ⁅B, f 2⁆⁆ = 0 ∧ ⁅f 2, ⁅f 2, B⁆⁆ = 0 :=
    lie_chain e02.2 f0B (sf (by simp [hc])) (sf (by simp [hc]))
  have sB' : ⁅f 2, ⁅B, f 2⁆⁆ = 0 := by rw [← lie_skew B, lie_neg, sB.2, neg_zero]
  let h' : Fin 3 → _ := ![-h 0, h 0 + h 1, h 2]
  let e' : Fin 3 → _ := ![-f 0, A, e 2]
  let f' : Fin 3 → _ := ![-e 0, -B, f 2]
  have hA : ∀ i, ⁅h i, A⁆ = (C.cartan i 0 + C.cartan i 1) • A := fun i => by
    change ⁅h i, ⁅e 0, e 1⁆⁆ = _ • ⁅e 0, e 1⁆
    rw [leibniz_lie, HE, HE, smul_lie, lie_smul, add_smul]
  have hB : ∀ i, ⁅h i, B⁆ = -((C.cartan i 0 + C.cartan i 1) • B) := fun i => by
    change ⁅h i, ⁅f 0, f 1⁆⁆ = -(_ • ⁅f 0, f 1⁆)
    rw [leibniz_lie, HF, HF, neg_lie, lie_neg, smul_lie, lie_smul, add_smul, neg_add]
  obtain ⟨T, -, hTE, hTF⟩ := C.exists_lieHom_family h' e' f'
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h', HH])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [h', e', f', FE, EF, e02, e20, AB, f0B, e2B, ← lie_skew A (e 0), e0A,
          ← lie_skew A (f 2), f2A])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', e', HF, HE, hA, hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', f', HE, HF, hB, hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [e', hc, pow_succ, ← lie_skew A (f 0), f0A, ← lie_skew A (e 1), e1A, FE, EF, sA])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [f', hc, pow_succ, ← lie_skew B (e 0), e0B, ← lie_skew B (f 1), f1B, FE, EF, sB, sB'])
  refine ⟨T, (hTE 0).trans rfl, (hTF 0).trans rfl, fun j hj => ?_⟩
  fin_cases j <;> first
    | exact absurd rfl hj
    | exact ⟨(hTE _).trans (by simp [e', A, e, C, hc]), (hTF _).trans (by simp [f', B, f, C, hc])⟩

/-- The longest words of `{0, 2}` in `A₃` are the two orders of its letters. -/
theorem isLongestWordIn_typeA_three {w : List (Fin 3)} (hw : (typeA 3).IsLongestWordIn {0, 2} w) :
    w = [0, 2] ∨ w = [2, 0] := by
  have h02 : (typeA 3).IsLongestWordIn {0, 2} [0, 2] := by
    refine SymmetricPairSanity.isLongestWordIn_of_reverse_nonpos (by simp)
      (IsReducedWord.append_singleton _ (u := [0]) (isReducedWord_singleton _ 0) 2 ?_) fun j hj => ?_
    · simp [Finsupp.le_def, wordProd_cons, rootLatticeReflection_single, typeA, ofSymm,
        CartanMatrix.A, Fin.forall_fin_succ]
    · rcases hj with rfl | rfl <;>
        simp [Finsupp.le_def, wordProd_cons, rootLatticeReflection_single, typeA, ofSymm,
          CartanMatrix.A, Fin.forall_fin_succ]
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 (hw.length_eq h02)
  have hne : i ≠ j := fun h => (typeA 3).not_isReducedWord_of_adjacent [] i [] (h ▸ hw.2.1)
  have hi := hw.1 i (by simp)
  have hj := hw.1 j (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

/-- The pair `({0, 2}, id)` of `A₃`, which gives `𝔰𝔭₄` in `𝔰𝔩₄`, has an involution; it fixes `e_0`
and `e_2`, sends `e_1` to `-[f_2, [f_0, f_1]]` and squares to the identity. -/
theorem exists_typeA_three_quaternionic :
    ∃ θ, (typeA 3).IsSymmetricPairInvolution {0, 2} 1 (fun _ => 1) θ ∧ (∀ x, θ (θ x) = x) ∧
      θ ((typeA 3).serreGenerator (.E 0)) = (typeA 3).serreGenerator (.E 0) ∧
      θ ((typeA 3).serreGenerator (.E 2)) = (typeA 3).serreGenerator (.E 2) ∧
      θ ((typeA 3).serreGenerator (.E 1)) = -⁅(typeA 3).serreGenerator (.F 2),
        ⁅(typeA 3).serreGenerator (.F 0), (typeA 3).serreGenerator (.F 1)⁆⁆ := by
  obtain ⟨T, hT⟩ := exists_braidOperator_typeA_three
  obtain ⟨ω, hω⟩ := (typeA 3).exists_lieHom_chevalley
  obtain ⟨ρ, hρE, hρF, -⟩ :=
    (typeA 3).exists_lieHom_perm _ SymmetricPairSanity.typeA_three_rev.cartan_apply
  have hc : ∀ i j, (typeA 3).cartan i j =
      (!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix _ _ ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have EF : ∀ i j, ⁅(typeA 3).serreGenerator (.E i), (typeA 3).serreGenerator (.F j)⁆ =
      if i = j then (typeA 3).serreGenerator (.H i) else 0 := fun i j => serre_lie_E_F _ i j
  have HE : ∀ i j, ⁅(typeA 3).serreGenerator (.H i), (typeA 3).serreGenerator (.E j)⁆ =
      (typeA 3).cartan i j • (typeA 3).serreGenerator (.E j) := fun i j => serre_lie_H_E _ i j
  have HF : ∀ i j, ⁅(typeA 3).serreGenerator (.H i), (typeA 3).serreGenerator (.F j)⁆ =
      -((typeA 3).cartan i j • (typeA 3).serreGenerator (.F j)) := fun i j => serre_lie_H_F _ i j
  have h02 : ⁅(typeA 3).serreGenerator (.E 0), (typeA 3).serreGenerator (.E 2)⁆ = 0 ∧
      ⁅(typeA 3).serreGenerator (.F 0), (typeA 3).serreGenerator (.F 2)⁆ = 0 := by
    have h1 := ReductiveDatum.lieAlgebra.serre_ad_E ℂ (typeA 3).cartan 0 2
    have h2 := ReductiveDatum.lieAlgebra.serre_ad_F ℂ (typeA 3).cartan 0 2
    simp [hc] at h1 h2
    exact ⟨h1, h2⟩
  have ext : ∀ {φ ψ : Matrix.ToLieAlgebra ℂ (typeA 3).cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ (typeA 3).cartan},
      (∀ i, φ ((typeA 3).serreGenerator (.E i)) = ψ ((typeA 3).serreGenerator (.E i)) ∧
        φ ((typeA 3).serreGenerator (.F i)) = ψ ((typeA 3).serreGenerator (.F i))) → φ = ψ := by
    intro φ ψ h
    refine generator_ext fun x => ?_
    rcases x with i | i | i
    · rw [← (EF i i).trans (if_pos rfl), LieHom.map_lie, LieHom.map_lie, (h i).1, (h i).2]
    exacts [(h i).1, (h i).2]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → _, ∀ i, (typeA 3).serreGenerator (.E i) = e i := ⟨_, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → _, ∀ i, (typeA 3).serreGenerator (.F i) = f i := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → _, ∀ i, (typeA 3).serreGenerator (.H i) = h i := ⟨_, fun _ => rfl⟩
  simp only [he, hf, hh] at hρE hρF EF HE HF h02 ext ⊢
  have ωE : ∀ i, ω (e i) = -f i := fun i => by rw [← he, (hω i).1, hf]
  have ωF : ∀ i, ω (f i) = -e i := fun i => by rw [← hf, (hω i).2.1, he]
  have TE : ∀ i, T (e i) = (![-f 0, ⁅e 0, e 1⁆, e 2] : Fin 3 → _) i := fun i => by
    fin_cases i
    · exact (he 0 ▸ hT.1).trans (by simp [hf])
    · exact (he 1 ▸ (hT.2.2 1 (by decide)).1).trans (by simp [hc, he])
    · exact (he 2 ▸ (hT.2.2 2 (by decide)).1).trans (by simp [hc, he])
  have TF : ∀ i, T (f i) = (![-e 0, -⁅f 0, f 1⁆, f 2] : Fin 3 → _) i := fun i => by
    fin_cases i
    · exact (hf 0 ▸ hT.2.1).trans (by simp [he])
    · exact (hf 1 ▸ (hT.2.2 1 (by decide)).2).trans (by simp [hc, hf])
    · exact (hf 2 ▸ (hT.2.2 2 (by decide)).2).trans (by simp [hc, hf])
  obtain ⟨S, hS⟩ : ∃ S : Matrix.ToLieAlgebra ℂ (typeA 3).cartan →ₗ⁅ℂ⁆ _, ∀ x, S x = ρ (T (ρ x)) :=
    ⟨ρ.comp (T.comp ρ), fun _ => rfl⟩
  have hρ1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have SE : ∀ i, S (e i) = (![e 0, ⁅e 2, e 1⁆, -f 2] : Fin 3 → _) i := fun i => by
    fin_cases i <;> simp [hS, hρE, hρF, hρ1, TE]
  have SF : ∀ i, S (f i) = (![f 0, -⁅f 2, f 1⁆, -e 2] : Fin 3 → _) i := fun i => by
    fin_cases i <;> simp [hS, hρE, hρF, hρ1, TF]
  have hS' : (typeA 3).IsClassicalBraidOperator 2 S := by
    simp only [IsClassicalBraidOperator, he, hf]
    refine ⟨SE 2, SF 2, fun j hj => ?_⟩
    fin_cases j <;> first
      | exact absurd rfl hj
      | exact ⟨(SE _).trans (by simp [hc]), (SF _).trans (by simp [hc])⟩
  have TS : T.comp S = S.comp T := ext fun i => by
    have h1 : ⁅e 0, ⁅e 2, e 1⁆⁆ = ⁅e 2, ⁅e 0, e 1⁆⁆ := by
      rw [leibniz_lie, h02.1, zero_lie, zero_add]
    have h2 : ⁅f 0, ⁅f 2, f 1⁆⁆ = ⁅f 2, ⁅f 0, f 1⁆⁆ := by
      rw [leibniz_lie, h02.2, zero_lie, zero_add]
    fin_cases i <;> simp [SE, SF, TE, TF, h1, h2, -lie_lie, -lie_skew]
  have φE : ∀ i, T (S (ω (e i))) = (![e 0, -⁅f 2, ⁅f 0, f 1⁆⁆, e 2] : Fin 3 → _) i := fun i => by
    fin_cases i <;> simp [ωE, SF, TE, TF, -lie_lie, -lie_skew]
  have φF : ∀ i, T (S (ω (f i))) = (![f 0, -⁅e 2, ⁅e 0, e 1⁆⁆, f 2] : Fin 3 → _) i := fun i => by
    fin_cases i <;> simp [ωF, SE, TE, TF, -lie_lie, -lie_skew]
  have FE : ∀ i j, ⁅f j, e i⁆ = -(if i = j then h i else 0) := fun i j => by rw [← lie_skew, EF]
  have g1 : ⁅f 2, ⁅f 0, ⁅e 2, ⁅e 0, e 1⁆⁆⁆⁆ = e 1 := by
    have h1 : ∀ i, i ≠ 1 → ⁅f i, ⁅e i, e 1⁆⁆ = e 1 := fun i hi => by
      rw [leibniz_lie, FE, FE, if_pos rfl, if_neg hi.symm, neg_zero, lie_zero, add_zero, neg_lie, HE]
      fin_cases i <;> simp [hc] at hi ⊢
    rw [leibniz_lie (f 0), FE, if_neg (by decide), neg_zero, zero_lie, zero_add, h1 0 (by decide),
      h1 2 (by decide)]
  have g2 : ⁅e 2, ⁅e 0, ⁅f 2, ⁅f 0, f 1⁆⁆⁆⁆ = f 1 := by
    have h1 : ∀ i, i ≠ 1 → ⁅e i, ⁅f i, f 1⁆⁆ = f 1 := fun i hi => by
      rw [leibniz_lie, EF, EF, if_pos rfl, if_neg hi, lie_zero, add_zero, HF]
      fin_cases i <;> simp [hc] at hi ⊢
    rw [leibniz_lie (e 0), EF, if_neg (by decide), zero_lie, zero_add, h1 0 (by decide),
      h1 2 (by decide)]
  have hsq : (T.comp (S.comp ω)).comp (T.comp (S.comp ω)) = LieHom.id := ext fun i => by
    change T (S (ω (T (S (ω (e i)))))) = e i ∧ T (S (ω (T (S (ω (f i)))))) = f i
    rw [φE, φF]
    fin_cases i <;> simp [φE, φF, g1, g2, -lie_lie, -lie_skew]
  have hinv : ∀ x, T (S (ω (T (S (ω x))))) = x := fun x => LieHom.congr_fun hsq x
  have hadm := SymmetricPairSanity.typeA_three_kolb.1
  refine ⟨{ T.comp (S.comp ω) with
      invFun := T.comp (S.comp ω), left_inv := hinv, right_inv := hinv },
    ⟨hadm, ?_, ω, LieHom.id, LieHom.id, ![T, LieHom.id, S], hω, fun i => ⟨rfl, rfl, rfl⟩,
      fun i => ?_, fun j hj => ?_, fun w hw x => ?_⟩, hinv, φE 0, φE 2, φE 1⟩
  · exact ⟨hadm, fun _ => one_ne_zero, fun _ _ => rfl, fun i _ hi => absurd rfl hi⟩
  · simp
  · rcases hj with rfl | rfl
    exacts [hT, hS']
  · rcases isLongestWordIn_typeA_three hw with rfl | rfl
    exacts [rfl, LieHom.congr_fun TS (ω x)]

end Quaternionic

section NonSimplyLaced

/-- For `B₂` the classical braid operator at the short root exists. -/
theorem exists_braidOperator_typeB2 :
    ∃ T, typeB2.IsClassicalBraidOperator 0 T := by
  let C := typeB2
  let e := fun i => C.serreGenerator (.E i)
  let f := fun i => C.serreGenerator (.F i)
  let h := fun i => C.serreGenerator (.H i)
  have hc : ∀ i j, C.cartan i j = (!![2, -2; -1, 2] : Matrix _ _ ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have HE : ∀ i j, ⁅h i, e j⁆ = C.cartan i j • e j := fun i j => serre_lie_H_E C.cartan i j
  have HF : ∀ i j, ⁅h i, f j⁆ = -(C.cartan i j • f j) := fun i j => serre_lie_H_F C.cartan i j
  have HH : ∀ i j, ⁅h i, h j⁆ = 0 := fun i j => serre_lie_H_H C.cartan i j
  have EF : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0 := fun i j => serre_lie_E_F C.cartan i j
  have FE : ∀ i j, ⁅f j, e i⁆ = -(if i = j then h i else 0) := fun i j => by rw [← lie_skew, EF]
  let A₁ := ⁅e 0, e 1⁆
  let A₂ := ⁅e 0, A₁⁆
  let B₁ := ⁅f 0, f 1⁆
  let B₂ := ⁅f 0, B₁⁆
  have hA₁ : A₁ = ⁅e 0, e 1⁆ := rfl
  have hA₂ : A₂ = ⁅e 0, A₁⁆ := rfl
  have hB₁ : B₁ = ⁅f 0, f 1⁆ := rfl
  have hB₂ : B₂ = ⁅f 0, B₁⁆ := rfl
  have eA₂ : ⁅e 0, A₂⁆ = 0 := by
    have := ReductiveDatum.lieAlgebra.serre_ad_E ℂ C.cartan 0 1
    simp [hc, pow_succ] at this
    exact this
  have e1A : ⁅e 1, A₁⁆ = 0 := by
    have := ReductiveDatum.lieAlgebra.serre_ad_E ℂ C.cartan 1 0
    simp [hc, pow_succ] at this
    rw [hA₁, ← lie_skew (e 0) (e 1), lie_neg]
    exact neg_eq_zero.2 this
  have fB₂ : ⁅f 0, B₂⁆ = 0 := by
    have := ReductiveDatum.lieAlgebra.serre_ad_F ℂ C.cartan 0 1
    simp [hc, pow_succ] at this
    exact this
  have f1B : ⁅f 1, B₁⁆ = 0 := by
    have := ReductiveDatum.lieAlgebra.serre_ad_F ℂ C.cartan 1 0
    simp [hc, pow_succ] at this
    rw [hB₁, ← lie_skew (f 0) (f 1), lie_neg]
    exact neg_eq_zero.2 this
  have fA₁ : ⁅f 0, A₁⁆ = (2 : ℂ) • e 1 := by
    rw [hA₁, leibniz_lie, FE, FE, if_pos rfl, if_neg one_ne_zero, neg_zero, lie_zero, add_zero,
      neg_lie, HE, hc]
    simp; module
  have eB₁ : ⁅e 0, B₁⁆ = (2 : ℂ) • f 1 := by
    rw [hB₁, leibniz_lie, EF, EF, if_pos rfl, if_neg zero_ne_one, lie_zero, add_zero, HF, hc]
    simp; module
  have fA₂ : ⁅f 0, A₂⁆ = (2 : ℂ) • A₁ := by
    rw [hA₂, leibniz_lie, FE, if_pos rfl, neg_lie, fA₁, lie_smul, hA₁, leibniz_lie, HE, HE,
      smul_lie, lie_smul, hc, hc]
    simp
  have eB₂ : ⁅e 0, B₂⁆ = (2 : ℂ) • B₁ := by
    rw [hB₂, leibniz_lie, EF, if_pos rfl, eB₁, lie_smul, hB₁, leibniz_lie, HF, HF,
      neg_lie, lie_neg, smul_lie, lie_smul, hc, hc]
    simp
  have eA₁' : ⁅e 1, A₂⁆ = 0 := by
    rw [hA₂, leibniz_lie, e1A, lie_zero, add_zero, hA₁, ← lie_skew (e 1) (e 0), neg_lie,
      lie_self, neg_zero]
  have fB₁' : ⁅f 1, B₂⁆ = 0 := by
    rw [hB₂, leibniz_lie, f1B, lie_zero, add_zero, hB₁, ← lie_skew (f 1) (f 0), neg_lie,
      lie_self, neg_zero]
  have AA : ⁅A₂, A₁⁆ = 0 := by
    rw [← lie_skew, hA₁, lie_lie, eA₁', eA₂, lie_zero, lie_zero, sub_zero, neg_zero]
  have BB : ⁅B₂, B₁⁆ = 0 := by
    rw [← lie_skew, hB₁, lie_lie, fB₁', fB₂, lie_zero, lie_zero, sub_zero, neg_zero]
  have A₁B₁ : ⁅A₁, B₁⁆ = -h 0 - (2 : ℂ) • h 1 := by
    have : ⁅e 1, B₁⁆ = -f 0 := by
      rw [hB₁, leibniz_lie, EF, EF, if_neg one_ne_zero, if_pos rfl, zero_lie, zero_add,
        ← lie_skew, HF, hc]
      simp
    rw [hA₁, lie_lie, this, eB₁, lie_neg, lie_smul, EF, EF, if_pos rfl, if_pos rfl]
  have A₁B₂ : ⁅A₁, B₂⁆ = (2 : ℂ) • f 0 := by
    have : ⁅e 1, B₁⁆ = -f 0 := by
      rw [hB₁, leibniz_lie, EF, EF, if_neg one_ne_zero, if_pos rfl, zero_lie, zero_add,
        ← lie_skew, HF, hc]
      simp
    rw [hB₂, leibniz_lie, ← lie_skew A₁ (f 0), fA₁, A₁B₁, neg_lie, smul_lie, this, lie_sub,
      lie_neg, lie_smul, ← lie_skew (f 0) (h 0), ← lie_skew (f 0) (h 1), HF, HF, hc, hc]
    simp; module
  have A₂B₂ : ⁅A₂, B₂⁆ = (4 : ℂ) • (h 0 + h 1) := by
    rw [hA₂, lie_lie, A₁B₂, eB₂, lie_smul, lie_smul, EF, if_pos rfl, A₁B₁]
    module
  let h' : Fin 2 → _ := ![-h 0, h 0 + h 1]
  let e' : Fin 2 → _ := ![-f 0, (2 : ℂ)⁻¹ • A₂]
  let f' : Fin 2 → _ := ![-e 0, (2 : ℂ)⁻¹ • B₂]
  have hA' : ∀ i, ⁅h i, A₂⁆ = (2 * C.cartan i 0 + C.cartan i 1) • A₂ := fun i => by
    rw [hA₂, leibniz_lie, HE, hA₁, leibniz_lie (h i), HE, HE]
    simp only [smul_lie, lie_smul, lie_add]
    module
  have hB' : ∀ i, ⁅h i, B₂⁆ = -((2 * C.cartan i 0 + C.cartan i 1) • B₂) := fun i => by
    rw [hB₂, leibniz_lie, HF, hB₁, leibniz_lie (h i), HF, HF]
    simp only [smul_lie, lie_smul, lie_add, neg_lie, lie_neg]
    module
  obtain ⟨T, -, hTE, hTF⟩ := C.exists_lieHom_family h' e' f'
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h', HH])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [h', e', f', FE, fB₂, ← lie_skew A₂ (e 0), eA₂, A₂B₂, smul_smul]
      norm_num)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', e', HF, hA', hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [h', f', HE, hB', hc] <;> module)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [e', hc, pow_succ, ← lie_skew A₂ (f 0), fA₂, fA₁, AA, FE])
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [f', hc, pow_succ, ← lie_skew B₂ (e 0), eB₂, eB₁, BB, EF])
  refine ⟨T, (hTE 0).trans rfl, (hTF 0).trans rfl, fun j hj => ?_⟩
  fin_cases j <;> first
    | exact absurd rfl hj
    | exact ⟨(hTE _).trans (by simp [e', hA₂, hA₁, e, C, show typeB2.cartan 0 1 = -2 by decide]),
        (hTF _).trans (by simp [f', hB₂, hB₁, f, C, show typeB2.cartan 0 1 = -2 by decide])⟩

/-- `(ad f_0)² (ad e_0)² e_1 = 4 e_1` and symmetrically, in `B₂`. -/
theorem lieB2_lowering :
    ⁅typeB2.serreGenerator (.F 0), ⁅typeB2.serreGenerator (.F 0), ⁅typeB2.serreGenerator (.E 0),
        ⁅typeB2.serreGenerator (.E 0), typeB2.serreGenerator (.E 1)⁆⁆⁆⁆ =
        (4 : ℂ) • typeB2.serreGenerator (.E 1) ∧
      ⁅typeB2.serreGenerator (.E 0), ⁅typeB2.serreGenerator (.E 0),
        ⁅typeB2.serreGenerator (.F 0),
          ⁅typeB2.serreGenerator (.F 0), typeB2.serreGenerator (.F 1)⁆⁆⁆⁆ =
        (4 : ℂ) • typeB2.serreGenerator (.F 1) := by
  let e := fun i => typeB2.serreGenerator (.E i)
  let f := fun i => typeB2.serreGenerator (.F i)
  let h := fun i => typeB2.serreGenerator (.H i)
  have hc : ∀ i j, typeB2.cartan i j = (!![2, -2; -1, 2] : Matrix _ _ ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have HE : ∀ i j, ⁅h i, e j⁆ = typeB2.cartan i j • e j := fun i j =>
    serre_lie_H_E typeB2.cartan i j
  have HF : ∀ i j, ⁅h i, f j⁆ = -(typeB2.cartan i j • f j) := fun i j =>
    serre_lie_H_F typeB2.cartan i j
  have EF : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0 := fun i j =>
    serre_lie_E_F typeB2.cartan i j
  have FE : ∀ i j, ⁅f j, e i⁆ = -(if i = j then h i else 0) := fun i j => by
    rw [← lie_skew, EF]
  have h1 : ⁅f 0, ⁅e 0, e 1⁆⁆ = (2 : ℂ) • e 1 := by
    simp [leibniz_lie (f 0) (e 0), FE, HE, hc]; module
  have h2 : ⁅e 0, ⁅f 0, f 1⁆⁆ = (2 : ℂ) • f 1 := by
    simp [leibniz_lie (e 0) (f 0), EF, HF, hc]; module
  have a1 : ⁅h 0, ⁅e 0, e 1⁆⁆ = 0 := by simp [leibniz_lie (h 0) (e 0), HE, hc]
  have b1 : ⁅h 0, ⁅f 0, f 1⁆⁆ = 0 := by simp [leibniz_lie (h 0) (f 0), HF, hc]
  refine ⟨?_, ?_⟩
  · change ⁅f 0, ⁅f 0, ⁅e 0, ⁅e 0, e 1⁆⁆⁆⁆ = (4 : ℂ) • e 1
    rw [leibniz_lie (f 0) (e 0), FE, if_pos rfl, neg_lie, a1, neg_zero, zero_add, h1, lie_smul,
      lie_smul, h1, smul_smul]
    norm_num
  · change ⁅e 0, ⁅e 0, ⁅f 0, ⁅f 0, f 1⁆⁆⁆⁆ = (4 : ℂ) • f 1
    rw [leibniz_lie (e 0) (f 0), EF, if_pos rfl, b1, zero_add, h2, lie_smul, lie_smul, h2,
      smul_smul]
    norm_num

/-- For the pair `({short root}, id)` of `B₂` the involution exists and squares to one; it fixes
`h_0` and sends `f_1` to `-(1/2) [e_0, [e_0, e_1]]`, a divided power of `ad e_0`. -/
theorem typeB2_short_involution :
    ∃ θ, typeB2.IsSymmetricPairInvolution {0} 1 (fun _ => 1) θ ∧ (∀ x, θ (θ x) = x) ∧
      θ (typeB2.serreGenerator (.H 0)) = typeB2.serreGenerator (.H 0) ∧
      θ (typeB2.serreGenerator (.F 1)) = -((2 : ℂ)⁻¹ •
        ⁅typeB2.serreGenerator (.E 0),
          ⁅typeB2.serreGenerator (.E 0), typeB2.serreGenerator (.E 1)⁆⁆) := by
  obtain ⟨T, hT⟩ := exists_braidOperator_typeB2
  have h01 : typeB2.cartan 0 1 = -2 := by decide
  have hadm := SymmetricPairSanity.typeB2_admissible
  have hs : typeB2.IsTwistingCharacter {0} 1 fun _ => (1 : ℂ) :=
    ⟨hadm, fun _ => one_ne_zero, fun _ _ => rfl, fun i _ hi => absurd rfl hi⟩
  obtain ⟨ω, π, a, hω, hπ, ha⟩ :=
    exists_factors (C := typeB2) 1 SymmetricPairSanity.isDiagramAutomorphism_one (fun _ => 1)
      fun _ => one_ne_zero
  let φ := a.comp (T.comp (π.comp ω))
  have hE : ∀ i, φ (typeB2.serreGenerator (.E i)) =
      if i = 0 then typeB2.serreGenerator (.E i) else -((2 : ℂ)⁻¹ •
        ⁅typeB2.serreGenerator (.F 0),
          ⁅typeB2.serreGenerator (.F 0), typeB2.serreGenerator (.F 1)⁆⁆) := fun i => by
    fin_cases i <;>
      simp [φ, (hω _).1, (hπ _).2.1, hT.2.1, (hT.2.2 1 (by decide)).2, h01, (ha _).1,
        (ha _).2.1, LieHom.map_lie]
  have hF : ∀ i, φ (typeB2.serreGenerator (.F i)) =
      if i = 0 then typeB2.serreGenerator (.F i) else -((2 : ℂ)⁻¹ •
        ⁅typeB2.serreGenerator (.E 0),
          ⁅typeB2.serreGenerator (.E 0), typeB2.serreGenerator (.E 1)⁆⁆) := fun i => by
    fin_cases i <;>
      simp [φ, (hω _).2.1, (hπ _).1, hT.1, (hT.2.2 1 (by decide)).1, h01, (ha _).1,
        (ha _).2.1, LieHom.map_lie]
  have hr := fun i j => serreGenerator_relations typeB2 i j
  have hsq : φ.comp φ = LieHom.id := by
    have hE2 : ∀ i, φ (φ (typeB2.serreGenerator (.E i))) = typeB2.serreGenerator (.E i) :=
      fun i => by
        fin_cases i
        · simp [hE]
        · simp [hE, hF, LieHom.map_lie, smul_smul, lieB2_lowering.1]
          norm_num
    have hF2 : ∀ i, φ (φ (typeB2.serreGenerator (.F i))) = typeB2.serreGenerator (.F i) :=
      fun i => by
        fin_cases i
        · simp [hF]
        · simp [hE, hF, LieHom.map_lie, smul_smul, lieB2_lowering.2]
          norm_num
    refine generator_ext fun x => ?_
    rcases x with i | i | i
    · change φ (φ (typeB2.serreGenerator (.H i))) = _
      have := (hr i i).1
      rw [if_pos rfl] at this
      rw [← this, LieHom.map_lie, LieHom.map_lie, hE2, hF2]
      rfl
    exacts [hE2 i, hF2 i]
  have hinv : ∀ x, φ (φ x) = x := fun x => LieHom.congr_fun hsq x
  refine ⟨{ φ with invFun := φ, left_inv := hinv, right_inv := hinv },
    ⟨hadm, hs, ω, π, a, fun _ => T, hω, hπ, ha, fun j hj => hj ▸ hT, fun w hw x => ?_⟩,
    hinv, ?_, (hF 1).trans (by simp)⟩
  · obtain rfl := (SymmetricPairSanity.isLongestWordIn_singleton_iff 0 w).1 hw
    rfl
  · change φ (typeB2.serreGenerator (.H 0)) = _
    have := (hr 0 0).1
    rw [if_pos rfl] at this
    rw [← this, LieHom.map_lie, hE, hF, if_pos rfl, if_pos rfl]

end NonSimplyLaced

open scoped TensorProduct in
/-- For `𝔰𝔩₂` the class of `E` squares to a non-zero element, so `U_1` is neither `0` nor the
quotient by the augmentation. -/
theorem specialise_E_sq_ne_zero :
    Uq.specialise (typeA 1) (Uq.classicalGenerator (typeA 1) (.E 0)) ^ 2 ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_specialisation (isFiniteType_typeA 1)
  intro h
  apply Enveloping.e_sq_ne_zero_and_e_pow_three_ne.1
  have h' := congrArg φ h
  rw [map_pow, map_zero, (hφ 0).1] at h'
  exact h'

open scoped TensorProduct in
/-- For the long root of `B₂` the class of `(K - 1) / (q - 1)` is twice the class over `h`, which is
that of `(K - 1) / (q² - 1)`. -/
theorem specialise_H_typeB2 :
    Uq.specialise typeB2 ⟨(qX - 1)⁻¹ • (K₁ typeB2 (single 1 1) - 1),
        smul_K_sub_one_mem_classicalForm _⟩ =
          (2 : ℂ) • Uq.specialise typeB2 (Uq.classicalGenerator typeB2 (.H 1)) ∧
      Uq.specialise typeB2 (Uq.classicalGenerator typeB2 (.H 1)) =
        Uq.specialise typeB2 ⟨(qX ^ 2 - 1)⁻¹ • (K₁ typeB2 (single 1 1) - 1),
          smul_K_single_sub_one_mem_classicalForm 1⟩ :=
  ⟨specialise_K_zero 1, specialise_classicalGenerator_H 1⟩

end QuantumGroup.SymmetricPairClassicalSanity

end
