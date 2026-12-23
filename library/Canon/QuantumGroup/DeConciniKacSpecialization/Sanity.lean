/-
Tests for the specialisation of the De Concini–Kac form.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization
import Mathlib.Data.Complex.Basic
import Canon.QuantumGroup.DeConciniKacAlgebra
import Canon.Lemmas.QuantumGroup.DeConciniKac
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.RepresentationTheory.QuantumGroup.Forms

/-!
# Tests for the specialisation of the De Concini–Kac form

* The class of `v` is `ζ`, every element is a class, and a map out of the form that sends `v` to
  `ζ` factors in exactly one way through the specialisation.
* The classes of the generators generate and satisfy the defining relations with `ζ` for `v`;
  when `ζ_i² ≠ 1` the algebra presented by these relations maps onto the specialisation.
* The specialisation is not zero, `E` is not central in it for quantum `sl₂`, and specialisations
  at `ζ` and at `ζ⁻¹ ≠ ζ` are told apart by the class of `v`.
* It is the specialisation of the form of the other presentation of `U_q(𝔤)`, each of `E_i`,
  `F_i`, `K_i` and `K_i⁻¹` going to the element of the same name.
* At a primitive root of odd order prime to the `d_i` the `K_μ` are linearly independent, so
  `μ ↦ K_μ` is injective and no `K_i` has finite order; they are grouplike for the coproduct.
* In finite type, when `ζ_i² ≠ 1` and `[m]_{ζ_i}! ≠ 0` for `m ≤ -a_ij`, the ordered monomials in
  root vectors are a basis, for quantum `sl₂` the `F ^ a K ^ n E ^ c`; no power of `E_i` vanishes.
  At the roots of unity above the algebra is free of rank `l ^ dim 𝔤` over its `l`-centre.
* It has the counit and the antipode of `U_v`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, and, when `2 ≠ 0` and
  no `ζ_i` squares to `1`, exactly `2 ^ r` characters: the signs of the `K_i`, with `E_i, F_i ↦ 0`.
* For quantum `sl₃` the relation between `K_1` and `E_2` has the exponent `-1`.
-/

noncomputable section

namespace QuantumGroup.DeConciniKacSpecializationSanity

open Uq
open scoped TensorProduct
open Uq.deConciniKacSpecialization (mk scalar mk_scalar mk_smul zpow_mem evalAt_zpow)

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The class of `v` is the scalar `ζ`. -/
theorem mk_parameter :
    mk k C ζ (deConciniKacParameter k (RootDatum.rootLattice C)) =
      algebraMap k (deConciniKacSpecialization k C ζ) (ζ : k) :=
  deConciniKacSpecialization.mk_parameter k C ζ

/-- Every element is the class of an element of the form. -/
theorem mk_surjective : Function.Surjective (mk k C ζ) :=
  RingQuot.mkAlgHom_surjective k _

/-- A map out of the form that sends `v` to `ζ` factors in exactly one way. -/
theorem existsUnique_lift {B : Type*} [Semiring B] [Algebra k B]
    (f : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] B)
    (hf : f (deConciniKacParameter k (RootDatum.rootLattice C)) = algebraMap k B (ζ : k)) :
    ∃! g : deConciniKacSpecialization k C ζ →ₐ[k] B, g.comp (mk k C ζ) = f :=
  deConciniKacSpecialization.existsUnique_lift k C ζ f hf

/-- `K_0 = 1` and `K_μ K_ν = K_(μ + ν)`. -/
theorem K_relations :
    deConciniKacSpecialization.K k C ζ 0 = 1 ∧ ∀ μ ν, deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.K k C ζ ν = deConciniKacSpecialization.K k C ζ (μ + ν) :=
  deConciniKacSpecialization.K_relations k C ζ

/-- `K_μ E_i = ζ ^ (μ, α_i) E_i K_μ`. -/
theorem K_mul_E (μ : I →₀ ℤ) (i : I) :
    deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.E k C ζ i = ((ζ ^ (RootDatum.rootLattice C).pairing i μ : kˣ) : k) • (deConciniKacSpecialization.E k C ζ i * deConciniKacSpecialization.K k C ζ μ) :=
  deConciniKacSpecialization.K_mul_E k C ζ μ i

/-- `K_μ F_i = ζ ^ (-(μ, α_i)) F_i K_μ`. -/
theorem K_mul_F (μ : I →₀ ℤ) (i : I) :
    deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.F k C ζ i = ((ζ ^ (-(RootDatum.rootLattice C).pairing i μ) : kˣ) : k) • (deConciniKacSpecialization.F k C ζ i * deConciniKacSpecialization.K k C ζ μ) :=
  deConciniKacSpecialization.K_mul_F k C ζ μ i

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`. -/
theorem E_mul_F_sub (i : I) :
    deConciniKacSpecialization.K k C ζ ((RootDatum.rootLattice C).root i) - deConciniKacSpecialization.K k C ζ (-(RootDatum.rootLattice C).root i) =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
        (deConciniKacSpecialization.E k C ζ i * deConciniKacSpecialization.F k C ζ i - deConciniKacSpecialization.F k C ζ i * deConciniKacSpecialization.E k C ζ i) :=
  deConciniKacSpecialization.E_mul_F_sub k C ζ i

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem E_mul_F_comm {i j : I} (h : i ≠ j) :
    deConciniKacSpecialization.E k C ζ i * deConciniKacSpecialization.F k C ζ j = deConciniKacSpecialization.F k C ζ j * deConciniKacSpecialization.E k C ζ i := by
  simp only [deConciniKacSpecialization.E, deConciniKacSpecialization.F, ← map_mul]
  exact congrArg _ (Subtype.ext (Uq.E_mul_F_comm h))

/-- A quantum Serre element of the form goes to the one at `ζ`. -/
theorem mk_qSerre (d n : ℕ) (x y z : deConciniKacFormBase k (RootDatum.rootLattice C))
    (h : (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      QuantumGroup.qSerre (RatFunc k) (genericParameter k ^ d) n
        (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
    mk k C ζ z = qSerre k (ζ ^ d) n (mk k C ζ x) (mk k C ζ y) := by
  let V : (laurentSubalgebra k k)ˣ :=
    ⟨⟨_, zpow_mem k (d : ℤ)⟩, ⟨_, zpow_mem k (-(d : ℤ))⟩,
      Subtype.ext ((Units.val_mul (genericParameter k ^ (d : ℤ))
        (genericParameter k ^ (-(d : ℤ)))).symm.trans (by rw [← zpow_add, add_neg_cancel]; rfl)),
      Subtype.ext ((Units.val_mul (genericParameter k ^ (-(d : ℤ)))
        (genericParameter k ^ (d : ℤ))).symm.trans (by rw [← zpow_add, neg_add_cancel]; rfl))⟩
  have hV : Units.map ((laurentSubalgebra k k).val.toRingHom :
      laurentSubalgebra k k →* RatFunc k) V = genericParameter k ^ d :=
    Units.ext (by simp [V])
  have hVζ : Units.map ((deConciniKacSpecialization.evalAt k ζ).toRingHom : laurentSubalgebra k k →* k) V = ζ ^ d :=
    Units.ext (by simpa [V, zpow_natCast] using evalAt_zpow k ζ (d : ℤ))
  have e : z = ∑ l ∈ Finset.range (n + 1), scalar k C ((-1) ^ l * qBinomial V n l) *
      (x ^ (n - l) * y * x ^ l) := by
    refine Subtype.ext (h.trans ?_)
    simp only [QuantumGroup.qSerre, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def]
    congr 1
    have := map_qBinomial V ((laurentSubalgebra k k).val.toRingHom) n l
    rw [hV] at this
    rw [← this]
    change algebraMap (RatFunc k) (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) _ =
      algebraMap (RatFunc k) (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        (((-1) ^ l * qBinomial V n l : laurentSubalgebra k k) : RatFunc k)
    rfl
  rw [e, map_sum, qSerre]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, mk_scalar, ← Algebra.smul_def]
  simp only [map_mul, map_pow, map_neg, map_one]
  have := map_qBinomial V (deConciniKacSpecialization.evalAt k ζ).toRingHom n l
  rw [hVζ] at this
  rw [← this]
  rfl

/-- The quantum Serre relations hold at `ζ`. -/
theorem qSerre_E_F {i j : I} (h : i ≠ j) :
    qSerre k (ζ ^ C.d i) (C.serreExp i j) (deConciniKacSpecialization.E k C ζ i)
        (deConciniKacSpecialization.E k C ζ j) = 0 ∧
      qSerre k (ζ ^ C.d i) (C.serreExp i j) (deConciniKacSpecialization.F k C ζ i)
        (deConciniKacSpecialization.F k C ζ j) = 0 := by
  have hE := mk_qSerre k C ζ (C.d i) (C.serreExp i j)
    ⟨_, E_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i⟩ ⟨_, E_mem_deConciniKacFormBase k (RootDatum.rootLattice C) j⟩ 0
    ((ZeroMemClass.coe_zero _).trans (Uq.qSerre_E h).symm)
  have hF := mk_qSerre k C ζ (C.d i) (C.serreExp i j)
    ⟨_, F_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i⟩ ⟨_, F_mem_deConciniKacFormBase k (RootDatum.rootLattice C) j⟩ 0
    ((ZeroMemClass.coe_zero _).trans (Uq.qSerre_F h).symm)
  rw [map_zero] at hE hF
  exact ⟨hE.symm, hF.symm⟩

/-- The classes of the generators generate. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ) ∪ Set.range (deConciniKacSpecialization.F k C ζ) ∪ Set.range (deConciniKacSpecialization.K k C ζ)) = ⊤ :=
  deConciniKacSpecialization.adjoin_eq_top k C ζ

/-! ### The specialisation is not zero -/

/-- The trivial character of the form, with values in the Laurent polynomials. -/
def characterLaurent : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] laurentSubalgebra k k :=
  (((trivialHom (genericParameter k) (RootDatum.rootLattice C)).restrictScalars k).comp
    (deConciniKacFormBase k (RootDatum.rootLattice C)).val).codRestrict _ fun x =>
      trivialHom_mem_of_mem_adjoin k k (RootDatum.rootLattice C) ((Subalgebra.mem_restrictScalars k).mp x.2)

/-- A character of the specialisation. -/
theorem exists_character : ∃ χ : deConciniKacSpecialization k C ζ →ₐ[k] k,
    ∀ μ, χ (deConciniKacSpecialization.K k C ζ μ) = 1 := by
  have hp : characterLaurent k C (deConciniKacParameter k (RootDatum.rootLattice C)) =
      ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :=
    Subtype.ext ((trivialHom (genericParameter k) (RootDatum.rootLattice C)).commutes RatFunc.X)
  obtain ⟨χ, hχ, -⟩ := existsUnique_lift k C ζ ((deConciniKacSpecialization.evalAt k ζ).comp (characterLaurent k C))
    ((congrArg (deConciniKacSpecialization.evalAt k ζ) hp).trans (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ))
  refine ⟨χ, fun μ => (DFunLike.congr_fun hχ _).trans ?_⟩
  have e : characterLaurent k C ⟨_, K_mem_deConciniKacFormBase k (RootDatum.rootLattice C) μ⟩ = 1 :=
    Subtype.ext (trivialHom_K (genericParameter k) (RootDatum.rootLattice C) μ)
  exact (congrArg (deConciniKacSpecialization.evalAt k ζ) e).trans (map_one _)

/-- The specialisation is not the zero algebra, also at roots of unity. -/
theorem nontrivial : Nontrivial (deConciniKacSpecialization k C ζ) :=
  let ⟨χ, _⟩ := exists_character k C ζ
  χ.toRingHom.domain_nontrivial

/-- The class of `v` is not `ζ⁻¹` unless `ζ⁻¹ = ζ`. -/
theorem mk_parameter_ne (h : ζ⁻¹ ≠ ζ) :
    mk k C ζ (deConciniKacParameter k (RootDatum.rootLattice C)) ≠
      algebraMap k (deConciniKacSpecialization k C ζ) ((ζ⁻¹ : kˣ) : k) := by
  have := nontrivial k C ζ
  rw [mk_parameter]
  exact fun e => h (Units.ext ((algebraMap k _).injective e).symm)

/-! ### Quantum `sl₂` -/

/-- The lattice data of quantum `sl₂`. -/
abbrev sl2 : LatticeDatum (CartanDatum.typeA 1) (Fin 1 →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.typeA 1)

/-- Over the complex numbers at `v = 2` the class of `v` is `2`. -/
theorem complex_mk_parameter :
    mk ℂ (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (deConciniKacParameter ℂ sl2) =
      algebraMap ℂ (deConciniKacSpecialization ℂ (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero)) 2 :=
  mk_parameter ℂ (CartanDatum.typeA 1) _

/-- For quantum `sl₂` the class of `E` is not zero, at every `ζ`. -/
theorem sl2_E_ne_zero : deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ≠ 0 :=
  deConciniKacSpecialization.sl2_E_ne_zero k ζ

/-- For quantum `sl₂` and `ζ² ≠ 1` the class of `E` is not central, so the algebra is not
commutative. -/
theorem sl2_E_not_central (h : ζ ^ 2 ≠ 1) :
    deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1) *
        deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ≠
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 *
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1) :=
  deConciniKacSpecialization.sl2_E_not_central k ζ h

/-- Over the complex numbers at `v = 2` the classes of `E` and `F` are not zero and that of `K`
is not `1`. -/
theorem complex_sl2_generators :
    deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) 0 ≠ 0 ∧
      deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) 0 ≠ 0 ∧
      deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (Finsupp.single 0 1) ≠
        1 := by
  refine ⟨sl2_E_ne_zero ℂ _, fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hF, -⟩ :=
      deConciniKacSpecialization.exists_sl2_rep_shift ℂ (Units.mk0 (2 : ℂ) two_ne_zero)
    rw [h, map_zero] at hF
    simpa using congrFun (congrFun hF 1) 0
  · obtain ⟨g, -, hK⟩ :=
      deConciniKacSpecialization.exists_sl2_rep_shift ℂ (Units.mk0 (2 : ℂ) two_ne_zero)
    have h1 := hK 1
    rw [h, map_one] at h1
    have h2 := congrFun (congrFun h1 0) 0
    norm_num at h2

/-! ### The algebra presented at `ζ` maps onto the specialisation -/

/-- If `ζ_i² ≠ 1`, sending generators to the generators of the same name is a surjection from the
De Concini–Kac algebra presented at `ζ`. -/
theorem exists_surjective_of_presented
    (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    ∃ φ : DeConciniKacAlgebra C k ζ →ₐ[k]
        deConciniKacSpecialization k C ζ,
      Function.Surjective φ ∧ (∀ i, φ (DeConciniKacAlgebra.E C k ζ i) =
        deConciniKacSpecialization.E k C ζ i) ∧
      (∀ i, φ (DeConciniKacAlgebra.F C k ζ i) =
        deConciniKacSpecialization.F k C ζ i) ∧
      ∀ μ, φ (Uq.K k ζ (RootDatum.rootLattice C) μ) =
        deConciniKacSpecialization.K k C ζ μ := by
  let φ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] deConciniKacSpecialization k C ζ :=
    Uq.lift (deConciniKacSpecialization.E k C ζ) (deConciniKacSpecialization.F k C ζ)
      (deConciniKacSpecialization.K k C ζ) (K_relations k C ζ).1 (K_relations k C ζ).2
      (K_mul_E k C ζ) (K_mul_F k C ζ)
      (fun i => by rw [E_mul_F_sub, smul_smul, inv_mul_cancel₀ (hζ i), one_smul])
      (fun i j h => E_mul_F_comm k C ζ h) (fun i j h => (qSerre_E_F k C ζ h).1)
      (fun i j h => (qSerre_E_F k C ζ h).2)
  refine ⟨φ, AlgHom.range_eq_top φ |>.mp (eq_top_iff.mpr ?_),
    fun i => lift_E _ _ _ _ _ _ _ _ _ _ _ i, fun i => lift_F _ _ _ _ _ _ _ _ _ _ _ i,
    fun μ => lift_K _ _ _ _ _ _ _ _ _ _ _ μ⟩
  rw [← adjoin_eq_top k C ζ]
  refine Algebra.adjoin_le ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact ⟨_, lift_E _ _ _ _ _ _ _ _ _ _ _ i⟩
  · exact ⟨_, lift_F _ _ _ _ _ _ _ _ _ _ _ i⟩
  · exact ⟨_, lift_K _ _ _ _ _ _ _ _ _ _ _ μ⟩

/-! ### The specialisation of the other presentation -/

/-- The specialisation is that of the form of `U_q(𝔤)` presented by the letters `E_i`, `F_i`,
`K_i`, `K_i⁻¹`, each letter going to the generator of the same name. -/
theorem exists_algEquiv_specialize {J : Type} (C : CartanDatum J) :
    ∃ e : specialize k C.cartan C.d (QuantumGroup.deConciniKacForm k C.cartan C.d) ζ ≃ₐ[k]
        deConciniKacSpecialization k C ζ,
      ∀ i, e (RingQuot.mkAlgHom k _ ⟨UqAt.gen C.cartan C.d (ratParam k) (.E i),
          Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩) =
        deConciniKacSpecialization.E k C ζ i ∧
      e (RingQuot.mkAlgHom k _ ⟨UqAt.gen C.cartan C.d (ratParam k) (.F i),
          Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩) =
        deConciniKacSpecialization.F k C ζ i ∧
      e (RingQuot.mkAlgHom k _ ⟨UqAt.gen C.cartan C.d (ratParam k) (.K i),
          Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩) =
        deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ∧
      e (RingQuot.mkAlgHom k _ ⟨UqAt.gen C.cartan C.d (ratParam k) (.Kinv i),
          Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩) =
        deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1) := by
  obtain ⟨e, he⟩ := Uq.exists_algEquiv_uqAt C (genericParameter k) fun i =>
    val_sub_val_inv_ne_zero _ (pow_zpow_eq_one _ (genericParameter_zpow_eq_one k) (C.d_pos i).ne')
  have hB : ((QuantumGroup.deConciniKacForm k C.cartan C.d).map
      (e.toAlgHom.restrictScalars k)) = deConciniKacFormBase k (RootDatum.rootLattice C) := by
    let T := (QuantumGroup.deConciniKacForm k C.cartan C.d).map (e.toAlgHom.restrictScalars k)
    have hg : ∀ g, e (UqAt.gen C.cartan C.d (ratParam k) g) ∈ T := fun g =>
      ⟨_, Algebra.subset_adjoin (Or.inr ⟨g, rfl⟩), rfl⟩
    apply le_antisymm
    · refine (Algebra.adjoin_le ?_).trans' ((AlgHom.map_adjoin _ _).le)
      rintro _ ⟨x, hx | ⟨g, rfl⟩, rfl⟩
      · rcases hx with rfl | rfl
        · exact (e.commutes _).symm ▸ (deConciniKacParameter k (RootDatum.rootLattice C)).2
        · refine (e.commutes _).symm ▸ ?_
          exact (Subalgebra.mem_restrictScalars k).mpr ((Uq.deConciniKacForm k k (RootDatum.rootLattice C)).algebraMap_mem
            (⟨_, (genericParameter_and_inv_mem_laurentSubalgebra k k).2⟩ : laurentSubalgebra k k))
      · cases g with
        | E i => exact (he i).1.symm ▸ E_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i
        | F i => exact (he i).2.1.symm ▸ F_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i
        | K i => exact (he i).2.2.1.symm ▸ K_mem_deConciniKacFormBase k (RootDatum.rootLattice C) _
        | Kinv i => exact (he i).2.2.2.symm ▸ K_mem_deConciniKacFormBase k (RootDatum.rootLattice C) _
    · have hL : ∀ c ∈ laurentSubalgebra k k, algebraMap (RatFunc k) _ c ∈ T := by
        intro c hc
        induction hc using Algebra.adjoin_induction with
        | mem z hz =>
          rcases hz with rfl | rfl
          · exact ⟨_, Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _)), e.commutes _⟩
          · refine ⟨_, Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ rfl)), ?_⟩
            exact (e.commutes _).trans (by simp [genericParameter])
        | algebraMap r => exact T.algebraMap_mem r
        | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
        | mul a b _ _ ha hb => rw [map_mul]; exact T.mul_mem ha hb
      have hK : ∀ μ, Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ ∈ T := by
        intro μ
        have hμ : μ ∈ AddSubgroup.closure (Set.range fun i => Finsupp.single i (1 : ℤ)) := by
          rw [addSubgroup_closure_range_single_one]
          trivial
        suffices h : Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ ∈ T ∧
            Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (-μ) ∈ T from h.1
        induction hμ using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact ⟨(he i).2.2.1 ▸ hg _, (he i).2.2.2 ▸ hg _⟩
        | zero => simp [T.one_mem]
        | add x y _ _ hx hy =>
          rw [neg_add, ← Uq.K_mul_K, ← Uq.K_mul_K]
          exact ⟨T.mul_mem hx.1 hy.1, T.mul_mem hx.2 hy.2⟩
        | neg x _ hx => exact ⟨hx.2, by rw [neg_neg]; exact hx.1⟩
      intro x hx
      have hx' := (Subalgebra.mem_restrictScalars k).mp hx
      induction hx' using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
        · exact (he i).1 ▸ hg _
        · exact (he i).2.1 ▸ hg _
        · exact hK μ
      | algebraMap a => exact hL a a.2
      | add a b ha hb iha ihb =>
        exact T.add_mem (iha ((Subalgebra.mem_restrictScalars k).mpr ha))
          (ihb ((Subalgebra.mem_restrictScalars k).mpr hb))
      | mul a b ha hb iha ihb =>
        exact T.mul_mem (iha ((Subalgebra.mem_restrictScalars k).mpr ha))
          (ihb ((Subalgebra.mem_restrictScalars k).mpr hb))
  let φ : QuantumGroup.deConciniKacForm k C.cartan C.d ≃ₐ[k] deConciniKacFormBase k (RootDatum.rootLattice C) :=
    ((QuantumGroup.deConciniKacForm k C.cartan C.d).equivMapOfInjective
      (e.toAlgHom.restrictScalars k) e.injective).trans (Subalgebra.equivOfEq _ _ hB)
  have hφ : ∀ x, ((φ x : deConciniKacFormBase k (RootDatum.rootLattice C)) : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      e (x : Uvrat k C.cartan C.d) := fun _ => rfl
  have hφp : ∀ x : QuantumGroup.deConciniKacForm k C.cartan C.d,
      (x : Uvrat k C.cartan C.d) = algebraMap (RatFunc k) _ RatFunc.X →
      φ x = deConciniKacParameter k (RootDatum.rootLattice C) := fun x hx =>
    Subtype.ext ((hφ x).trans (hx ▸ e.commutes RatFunc.X))
  have hf : ∀ ⦃a b : QuantumGroup.deConciniKacForm k C.cartan C.d⦄,
      (a : Uvrat k C.cartan C.d) = algebraMap (RatFunc k) _ RatFunc.X ∧
        (b : Uvrat k C.cartan C.d) = algebraMap k _ (ζ : k) →
      (mk k C ζ).comp φ.toAlgHom a = (mk k C ζ).comp φ.toAlgHom b := by
    rintro a b ⟨ha, hb⟩
    have hb' : b = algebraMap k (QuantumGroup.deConciniKacForm k C.cartan C.d) (ζ : k) :=
      Subtype.ext hb
    rw [hb', AlgHom.commutes]
    change mk k C ζ (φ a) = _
    rw [hφp a ha, mk_parameter]
  let f : specialize k C.cartan C.d (QuantumGroup.deConciniKacForm k C.cartan C.d) ζ →ₐ[k]
      deConciniKacSpecialization k C ζ :=
    RingQuot.liftAlgHom k ⟨_, hf⟩
  have hπ : ((RingQuot.mkAlgHom k _).comp φ.symm.toAlgHom :
      deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] specialize k C.cartan C.d
        (QuantumGroup.deConciniKacForm k C.cartan C.d) ζ) (deConciniKacParameter k (RootDatum.rootLattice C)) =
      algebraMap k _ (ζ : k) := by
    refine (RingQuot.mkAlgHom_rel k (x := φ.symm (deConciniKacParameter k (RootDatum.rootLattice C)))
      (y := algebraMap k _ (ζ : k)) ⟨?_, rfl⟩).trans (AlgHom.commutes _ _)
    apply e.injective
    rw [← hφ, AlgEquiv.apply_symm_apply]
    exact (e.commutes RatFunc.X).symm
  obtain ⟨g, hg, -⟩ := existsUnique_lift k C ζ _ hπ
  have hfm : ∀ a, f (RingQuot.mkAlgHom k _ a) = mk k C ζ (φ a) := fun a =>
    RingQuot.liftAlgHom_mkAlgHom_apply k _ hf a
  have hgm : ∀ x, g (mk k C ζ x) = RingQuot.mkAlgHom k _ (φ.symm x) := fun x =>
    DFunLike.congr_fun hg x
  refine ⟨AlgEquiv.ofAlgHom f g (AlgHom.ext fun z => ?_) (AlgHom.ext fun z => ?_), fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := mk_surjective k C ζ z
    change f (g _) = _
    rw [hgm, hfm, AlgEquiv.apply_symm_apply]
    rfl
  · obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ z
    change g (f _) = _
    rw [hfm, hgm, AlgEquiv.symm_apply_apply]
    rfl
  · exact ⟨(hfm _).trans (congrArg _ (Subtype.ext ((hφ _).trans (he i).1))),
      (hfm _).trans (congrArg _ (Subtype.ext ((hφ _).trans (he i).2.1))),
      (hfm _).trans (congrArg _ (Subtype.ext ((hφ _).trans (he i).2.2.1))),
      (hfm _).trans (congrArg _ (Subtype.ext ((hφ _).trans (he i).2.2.2)))⟩

/-! ### The torus at a root of unity -/

section Torus

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

/-- The `K_μ` are linearly independent. -/
theorem linearIndependent_K :
    LinearIndependent k (deConciniKacSpecialization.K k C ζ) := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have h := (linearIndependent_specMonomial hC hgood hw).comp
    (fun μ : I →₀ ℤ => ((0 : Fin w.length → ℕ), μ, (0 : Fin w.length → ℕ)))
    fun μ ν e => (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1
  rw [show (specMonomial hC hgood hw ∘ fun μ : I →₀ ℤ => ((0 : Fin w.length → ℕ), μ,
    (0 : Fin w.length → ℕ))) = deConciniKacSpecialization.K k C ζ from
    funext fun μ => specMonomial_torus hC hgood hw μ] at h
  exact h

/-- `μ ↦ K_μ` is injective. -/
theorem K_injective : Function.Injective (deConciniKacSpecialization.K k C ζ) :=
  (linearIndependent_K hC hl hodd hd hζ).injective

/-- No `K_i` has finite order: `K_i ^ n ≠ 1` for `n ≠ 0`, also for `n = l`. -/
theorem K_pow_ne_one (i : I) {n : ℕ} (hn : n ≠ 0) :
    deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ^ n ≠ 1 := by
  have hpow : ∀ m : ℕ, deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ^ m =
      deConciniKacSpecialization.K k C ζ (Finsupp.single i (m : ℤ)) := fun m => by
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, Finsupp.single_zero, (K_relations k C ζ).1]
    | succ m ih =>
      rw [pow_succ, ih, (K_relations k C ζ).2, ← Finsupp.single_add]
      norm_num
  rw [hpow, ← (K_relations k C ζ).1]
  exact fun h => hn (by simpa using congrArg (fun μ => μ i) (K_injective hC hl hodd hd hζ h))

/-- The `K_μ` are grouplike, and `K_i` stands at the right of `E_i` in its coproduct. -/
theorem comulSpec_K_E (μ : I →₀ ℤ) (i : I) :
    let Δ := comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
    Δ (deConciniKacSpecialization.K k C ζ μ) =
        deConciniKacSpecialization.K k C ζ μ ⊗ₜ deConciniKacSpecialization.K k C ζ μ ∧
      Δ (deConciniKacSpecialization.E k C ζ i) =
        deConciniKacSpecialization.E k C ζ i ⊗ₜ
            deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) +
          1 ⊗ₜ deConciniKacSpecialization.E k C ζ i :=
  ⟨comulSpec_K hC _ μ, comulSpec_E hC _ i⟩

/-- The coproduct of `F_i` is `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem comulSpec_F (i : I) :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (deConciniKacSpecialization.F k C ζ i) =
      deConciniKacSpecialization.F k C ζ i ⊗ₜ 1 +
        deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1) ⊗ₜ
          deConciniKacSpecialization.F k C ζ i :=
  Uq.comulSpec_F hC _ i

end Torus

/-! ### The basis of ordered monomials -/

section Basis

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {ζ : kˣ} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
include hC hg

/-- **Poincaré–Birkhoff–Witt**: the ordered monomials in root vectors are a basis. -/
theorem exists_basis {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
        (deConciniKacSpecialization k C ζ), ∀ a μ c, b (a, μ, c) =
      chevalleySpec k C ζ (List.ofFn fun r =>
          deConciniKacSpecialization.posRootVector k C ζ w r ^ a r).prod *
        deConciniKacSpecialization.K k C ζ μ *
        (List.ofFn fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ c r).prod :=
  (exists_basis_specMonomial hC hg hw).imp fun _ h a μ c =>
    (congrFun h _).trans (specMonomial_eq_mul hC hg hw a c μ)

/-- No power of `E_i` or `F_i` vanishes, also at roots of unity: no divided powers are adjoined. -/
theorem E_pow_ne_zero (i : I) (n : ℕ) : deConciniKacSpecialization.E k C ζ i ^ n ≠ 0 ∧
    deConciniKacSpecialization.F k C ζ i ^ n ≠ 0 := by
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨u, hu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  have h := (linearIndependent_specMonomial hC hg hu).ne_zero (0, 0, Pi.single ⟨0, by simp⟩ n)
  have h' := (linearIndependent_specMonomial hC hg hu).ne_zero (Pi.single ⟨0, by simp⟩ n, 0, 0)
  rw [specMonomial_single_pos hC hg hu] at h
  rw [specMonomial_single_neg hC hg hu] at h'
  have e : deConciniKacSpecialization.posRootVector k C ζ (i :: u) ⟨0, by simp⟩ =
      deConciniKacSpecialization.E k C ζ i := by
    simp [deConciniKacSpecialization.posRootVector, rootVectorE]
  rw [e] at h h'
  rw [chevalleySpec_E] at h'
  exact ⟨h, h'⟩

/-- The coproduct on the generators, for all these `ζ`, roots of unity or not. -/
theorem comulSpec_generators (μ : I →₀ ℤ) (i : I) :
    comulSpec hC hg (deConciniKacSpecialization.K k C ζ μ) =
        deConciniKacSpecialization.K k C ζ μ ⊗ₜ deConciniKacSpecialization.K k C ζ μ ∧
      comulSpec hC hg (deConciniKacSpecialization.E k C ζ i) =
        deConciniKacSpecialization.E k C ζ i ⊗ₜ
            deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) +
          1 ⊗ₜ deConciniKacSpecialization.E k C ζ i ∧
      comulSpec hC hg (deConciniKacSpecialization.F k C ζ i) =
        deConciniKacSpecialization.F k C ζ i ⊗ₜ 1 +
          deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1) ⊗ₜ
            deConciniKacSpecialization.F k C ζ i :=
  ⟨comulSpec_K hC hg μ, comulSpec_E hC hg i, Uq.comulSpec_F hC hg i⟩

end Basis

/-- For quantum `sl₂` the `F ^ a K ^ n E ^ c` are a basis whenever `ζ² ≠ 1`, also at roots of unity. -/
theorem exists_basis_sl2 {k : Type*} [Field k] {ζ : kˣ} (hζ : ζ ^ 2 ≠ 1) :
    ∃ b : Module.Basis (ℕ × ℤ × ℕ) k (deConciniKacSpecialization k (CartanDatum.typeA 1) ζ),
      ∀ a n c, b (a, n, c) = deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ a *
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 n) *
        deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ^ c := by
  have hg : IsGoodValue (CartanDatum.typeA 1) ζ :=
    ⟨fun i h => hζ (by
      have h1 := Units.ext (sub_eq_zero.1 h)
      rw [show (CartanDatum.typeA 1).d i = 1 from rfl, pow_one] at h1
      rw [sq]
      nth_rw 1 [h1]
      exact inv_mul_cancel ζ), fun i j h => absurd (Subsingleton.elim i j) h⟩
  obtain ⟨b, hb⟩ := exists_basis (CartanDatum.isFiniteType_typeA 1) hg
    CartanDatum.isLongestWord_typeA_one
  refine ⟨b.reindex ((Equiv.funUnique (Fin 1) ℕ).prodCongr ((Equiv.prodCongr
    (Finsupp.uniqueEquiv (0 : Fin 1)) (Equiv.funUnique (Fin 1) ℕ)))), fun a n c => ?_⟩
  rw [Module.Basis.reindex_apply]
  refine (hb _ _ _).trans ?_
  have e : deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 1) ζ [0] 0 =
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 := by
    simp [deConciniKacSpecialization.posRootVector, rootVectorE]
  simp [List.ofFn_succ, e, chevalleySpec_E]

/-- For quantum `sl₂` no power of `E` or `F` vanishes when `ζ² ≠ 1`, also at roots of unity. -/
theorem sl2_E_pow_ne_zero {k : Type*} [Field k] {ζ : kˣ} (hζ : ζ ^ 2 ≠ 1) (n : ℕ) :
    deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ^ n ≠ 0 ∧
      deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ n ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_sl2 hζ
  have hE := b.ne_zero (0, 0, n)
  have hF := b.ne_zero (n, 0, 0)
  rw [hb, Finsupp.single_zero, (K_relations k _ ζ).1] at hE hF
  exact ⟨by simpa using hE, by simpa using hF⟩

section Center

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

/-- At a primitive root of unity of odd order `l` prime to the `d_i` the algebra is free of rank
`l ^ (2 N + r) = l ^ dim 𝔤` over the subalgebra generated by the `E_β ^ l`, `F_β ^ l` and
`K_i ^ {±l}`, which is central. -/
theorem exists_basis_lCenter {w : List I} (hw : C.IsLongestWord w) :
    deConciniKacSpecialization.lCenter k C ζ w l ≤
        Subalgebra.center k (deConciniKacSpecialization k C ζ) ∧
      Nonempty (Module.Basis ((Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l))
        (deConciniKacSpecialization.lCenter k C ζ w l) (deConciniKacSpecialization k C ζ)) :=
  have : NeZero l := ⟨by omega⟩
  ⟨lCenter_le_center hC hl hodd hd hζ w,
    (exists_basis_over_lCenter hC hl hodd hd hζ hw).nonempty⟩

end Center

/-! ### Counit, antipode and characters -/

/-- The counit takes the value `0` at the `E_i` and `F_i` and `1` at the `K_μ`. -/
theorem counitSpec_generators (i : I) (μ : I →₀ ℤ) :
    counitSpec k C ζ (deConciniKacSpecialization.E k C ζ i) = 0 ∧
      counitSpec k C ζ (deConciniKacSpecialization.F k C ζ i) = 0 ∧
      counitSpec k C ζ (deConciniKacSpecialization.K k C ζ μ) = 1 :=
  ⟨counitSpec_E i, counitSpec_F i, counitSpec_K μ⟩

open MulOpposite in
/-- The antipode: an antihomomorphism with `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` and
`S K_μ = K_{-μ}`. -/
theorem exists_antipode :
    ∃ S : deConciniKacSpecialization k C ζ →ₐ[k] (deConciniKacSpecialization k C ζ)ᵐᵒᵖ,
      (∀ i, S (deConciniKacSpecialization.E k C ζ i) =
        op (-(deConciniKacSpecialization.E k C ζ i *
          deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1)))) ∧
      (∀ i, S (deConciniKacSpecialization.F k C ζ i) =
        op (-(deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) *
          deConciniKacSpecialization.F k C ζ i))) ∧
      ∀ μ, S (deConciniKacSpecialization.K k C ζ μ) =
        op (deConciniKacSpecialization.K k C ζ (-μ)) :=
  deConciniKacSpecialization.exists_antipode k C ζ

/-- Every choice of signs at the `K_i` is taken by a character that kills the `E_i` and `F_i`;
in particular some character takes the value `-1` at every `K_i`. -/
theorem exists_signCharacter (ε : I → ℤˣ) :
    ∃ χ : deConciniKacSpecialization k C ζ →ₐ[k] k,
      (∀ i, χ (deConciniKacSpecialization.E k C ζ i) = 0) ∧
      (∀ i, χ (deConciniKacSpecialization.F k C ζ i) = 0) ∧
      ∀ i, χ (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) = ((ε i : ℤ) : k) :=
  deConciniKacSpecialization.exists_signCharacter k C ζ ε

/-- When `2 ≠ 0` and no `ζ_i` squares to `1`, every character kills the `E_i` and `F_i` and has
`K_i ↦ ±1`, and there are `2 ^ r` of them. -/
theorem characters [Fintype I] (hζ : ∀ i, (ζ ^ C.d i) ^ 2 ≠ 1) (h2 : (2 : k) ≠ 0) :
    (∀ (χ : deConciniKacSpecialization k C ζ →ₐ[k] k) (i : I),
      χ (deConciniKacSpecialization.E k C ζ i) = 0 ∧
      χ (deConciniKacSpecialization.F k C ζ i) = 0 ∧
      (χ (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) = 1 ∨
        χ (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) = -1)) ∧
    Nat.card (deConciniKacSpecialization k C ζ →ₐ[k] k) = 2 ^ Fintype.card I :=
  ⟨fun χ i => deConciniKacSpecialization.character_generators k C ζ χ i (hζ i),
    deConciniKacSpecialization.card_character hζ h2⟩

/-- For quantum `sl₃`: `K_1 E_2 = ζ⁻¹ E_2 K_1` and `K_1 E_1 = ζ² E_1 K_1`. -/
theorem sl3_K_mul_E :
    let U := CartanDatum.typeA 2
    deConciniKacSpecialization.K k U ζ (Finsupp.single 0 1) *
          deConciniKacSpecialization.E k U ζ 1 =
        ((ζ⁻¹ : kˣ) : k) • (deConciniKacSpecialization.E k U ζ 1 *
          deConciniKacSpecialization.K k U ζ (Finsupp.single 0 1)) ∧
      deConciniKacSpecialization.K k U ζ (Finsupp.single 0 1) *
          deConciniKacSpecialization.E k U ζ 0 =
        ((ζ ^ 2 : kˣ) : k) • (deConciniKacSpecialization.E k U ζ 0 *
          deConciniKacSpecialization.K k U ζ (Finsupp.single 0 1)) := by
  intro U
  have h : ∀ i, (RootDatum.rootLattice U).pairing i (Finsupp.single 0 1) =
      if i = 1 then -1 else 2 := by
    intro i
    fin_cases i <;>
      simp [U, RootDatum.rootLattice, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]
  constructor
  · rw [K_mul_E, h 1, if_pos rfl, zpow_neg_one]
  · rw [K_mul_E, h 0, if_neg (by decide)]
    norm_cast

end QuantumGroup.DeConciniKacSpecializationSanity

end
