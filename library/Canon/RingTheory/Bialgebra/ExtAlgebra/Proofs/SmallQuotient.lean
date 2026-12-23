/-
The small quantum group as a quotient of the specialised De Concini–Kac form.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul
import Canon.QuantumGroup.ReducedLusztigHopf
import Canon.Lemmas.Hopf.FinitePrimitive
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallDimension
import Canon.Lemmas.QuantumGroup.SpecialisationToRestricted

/-!
# The small quantum group as a quotient of `U_ζ`

`E_i ↦ E_i^(1)`, `F_i ↦ F_i^(1)`, `K_μ ↦ K_μ` maps `U_ζ` onto the small quantum group with
`K_i ^ l = 1`.  It respects coproduct and counit, and it maps `Z₀` to the scalars: by the shape
of the coproduct the image of a positive monomial is primitive by induction on the degree, and a
finite-dimensional subalgebra contains no nonzero primitive element.

## Main definitions

* `Uq.specToLusztig`: the map to Lusztig's quantum group with `K_i ^ l = 1`.
* `Uq.specToSmall`: the map onto the small quantum group.

## Main results

* `Uq.specToLusztig_lCenterHom`: on `Z₀` it is the evaluation at the identity.
* `Uq.specToSmall_surjective`, `Uq.counit_specToSmall`: it is onto and respects the counit.
* `Uq.specToSmall_lCenter_generators`: it kills the `E_β ^ l`, `ω(E_β) ^ l` and `K_i ^ l - 1`.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {l : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The powers `ζ ^ d i` are primitive of order `l`. -/
theorem isPrimitiveRoot_pow_d (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : ℂ) l)
    (i : I) : IsPrimitiveRoot (ζ ^ C.d i) l :=
  (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_of_coprime _ (hd i).symm

variable (hC : C.IsFiniteType)

variable (C ζ l) in
/-- **The map `U_ζ → U_ζ^L / (K_i ^ l - 1)`**, `E_i ↦ E_i^(1)`. -/
def specToLusztig : deConciniKacSpecialization ℂ C ζ →ₐ[ℂ]
    C.reducedLusztigQuantumGroup ℂ ζ l :=
  (C.toReduced ζ l).comp
    (exists_specialization_to_restrictedUq hC ζ).choose

include hC

omit [DecidableEq I] in
/-- The value at `E_i`. -/
theorem specToLusztig_E (i : I) :
    specToLusztig C ζ l hC (deConciniKacSpecialization.E ℂ C ζ i) =
      C.toReduced ζ l (RestrictedUq.E (RootDatum.rootLattice C) ℂ ζ i 1) :=
  congrArg (C.toReduced ζ l)
    ((exists_specialization_to_restrictedUq hC ζ).choose_spec.1 i)

omit [DecidableEq I] in
/-- The value at `F_i`. -/
theorem specToLusztig_F (i : I) :
    specToLusztig C ζ l hC (deConciniKacSpecialization.F ℂ C ζ i) =
      C.toReduced ζ l (RestrictedUq.F (RootDatum.rootLattice C) ℂ ζ i 1) :=
  congrArg (C.toReduced ζ l)
    ((exists_specialization_to_restrictedUq hC ζ).choose_spec.2.1 i)

omit [DecidableEq I] in
/-- The value at `K_μ`. -/
theorem specToLusztig_K (μ : I →₀ ℤ) :
    specToLusztig C ζ l hC (deConciniKacSpecialization.K ℂ C ζ μ) =
      C.toReduced ζ l (RestrictedUq.K (RootDatum.rootLattice C) ℂ ζ μ) :=
  congrArg (C.toReduced ζ l)
    ((exists_specialization_to_restrictedUq hC ζ).choose_spec.2.2 μ)

variable (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : ℂ) l)
include hl hodd hd hζ

omit [DecidableEq I] in
/-- **The image is the small quantum group.** -/
theorem range_specToLusztig :
    (specToLusztig C ζ l hC).range = C.reducedSmallQuantumGroup ℂ ζ l := by
  refine Eq.trans ?_ (congrArg (Subalgebra.map (C.toReduced ζ l))
    (C.smallQuantumGroup_eq_range_ofUq ζ (isPrimitiveRoot_pow_d hd hζ) hodd hl).symm)
  rw [RestrictedUq.range_ofUq, AlgHom.map_adjoin,
    ← Algebra.map_top, ← deConciniKacSpecialization.adjoin_eq_top ℂ C ζ,
    AlgHom.map_adjoin, Set.image_union, Set.image_union, Set.image_union, Set.image_union,
    ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp]
  congr 1
  congr 1
  · congr 1 <;> congr 1 <;> funext i
    · exact specToLusztig_E hC i
    · exact specToLusztig_F hC i
  · congr 1
    funext μ
    exact specToLusztig_K hC μ

/-- The map respects the coproduct. -/
theorem comul_specToLusztig (x : deConciniKacSpecialization ℂ C ζ) :
    Coalgebra.comul (R := ℂ) (specToLusztig C ζ l hC x) =
      Algebra.TensorProduct.map (specToLusztig C ζ l hC) (specToLusztig C ζ l hC)
        (comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) x) := by
  have h : (Bialgebra.comulAlgHom ℂ (C.reducedLusztigQuantumGroup ℂ ζ l)).comp
        (specToLusztig C ζ l hC) =
      (Algebra.TensorProduct.map (specToLusztig C ζ l hC)
        (specToLusztig C ζ l hC)).comp
        (comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)) := by
    refine AlgHom.ext_of_adjoin_eq_top
      (deConciniKacSpecialization.adjoin_eq_top ℂ C ζ) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · simp only [AlgHom.comp_apply, specToLusztig_E, comulSpec_E, map_add,
        Algebra.TensorProduct.map_tmul, map_one, specToLusztig_K, Bialgebra.comulAlgHom_apply]
      refine (CartanDatum.reducedLusztigQuantumGroup.comul_mk C ζ l _).trans ?_
      refine (congrArg _ (RestrictedUq.comul_E_one (RootDatum.rootLattice C) ℂ ζ i)).trans ?_
      refine (map_add (Algebra.TensorProduct.map (C.toReduced ζ l) (C.toReduced ζ l)) _ _).trans ?_
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
    · simp only [AlgHom.comp_apply, specToLusztig_F, comulSpec_F, map_add,
        Algebra.TensorProduct.map_tmul, map_one, specToLusztig_K, Bialgebra.comulAlgHom_apply]
      refine (CartanDatum.reducedLusztigQuantumGroup.comul_mk C ζ l _).trans ?_
      refine (congrArg _ (RestrictedUq.comul_F_one (RootDatum.rootLattice C) ℂ ζ i)).trans ?_
      refine (map_add (Algebra.TensorProduct.map (C.toReduced ζ l) (C.toReduced ζ l)) _ _).trans ?_
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
    · simp only [AlgHom.comp_apply, specToLusztig_K, comulSpec_K,
        Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply]
      refine (CartanDatum.reducedLusztigQuantumGroup.comul_mk C ζ l _).trans ?_
      exact congrArg _ (RestrictedUq.comul_K (RootDatum.rootLattice C) ℂ ζ μ)
  exact DFunLike.congr_fun h x

omit [DecidableEq I] hl hodd hd hζ in
/-- The map respects the counit. -/
theorem counit_specToLusztig (x : deConciniKacSpecialization ℂ C ζ) :
    Coalgebra.counit (R := ℂ) (specToLusztig C ζ l hC x) = counitSpec ℂ C ζ x := by
  have h : (Bialgebra.counitAlgHom ℂ (C.reducedLusztigQuantumGroup ℂ ζ l)).comp
      (specToLusztig C ζ l hC) = counitSpec ℂ C ζ := by
    refine AlgHom.ext_of_adjoin_eq_top
      (deConciniKacSpecialization.adjoin_eq_top ℂ C ζ) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;>
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, specToLusztig_E,
        specToLusztig_F, specToLusztig_K, counitSpec_E, counitSpec_F, counitSpec_K] <;>
      refine (CartanDatum.reducedLusztigQuantumGroup.counit_mk C ζ l _).trans ?_
    · exact (RestrictedUq.counit_E (RootDatum.rootLattice C) ℂ ζ i 1).trans (if_neg one_ne_zero)
    · exact (RestrictedUq.counit_F (RootDatum.rootLattice C) ℂ ζ i 1).trans (if_neg one_ne_zero)
    · exact RestrictedUq.counit_K ..
  exact DFunLike.congr_fun h x

variable {w : List I} (hw : C.IsLongestWord w)
include hw

/-- The map on a torus monomial of `Z₀`. -/
theorem specToLusztig_torus (μ : I →₀ ℤ) :
    specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw (single (0, μ, 0) 1)) = 1 := by
  rw [lCenterHom_apply, coe_lCenterEquiv_torus, specToLusztig_K, CartanDatum.toReduced_K_smul]

/-- An element with image `p ⊗ 1 + 1 ⊗ q` under the coproduct and counit zero vanishes. -/
theorem specToLusztig_eq_zero_of_comul_mem
    {x : deConciniKacSpecialization ℂ C ζ}
    (hε : counitSpec ℂ C ζ x = 0)
    (h : Coalgebra.comul (R := ℂ) (specToLusztig C ζ l hC x) ∈
      LinearMap.range ((TensorProduct.mk ℂ (C.reducedLusztigQuantumGroup ℂ ζ l)
          (C.reducedLusztigQuantumGroup ℂ ζ l)).flip 1) ⊔
        LinearMap.range ((TensorProduct.mk ℂ (C.reducedLusztigQuantumGroup ℂ ζ l)
          (C.reducedLusztigQuantumGroup ℂ ζ l)) 1)) :
    specToLusztig C ζ l hC x = 0 := by
  set y := specToLusztig C ζ l hC x
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩ := Submodule.mem_sup.1 h
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply] at hpq
  have hy : Coalgebra.counit (R := ℂ) y = 0 := by rw [counit_specToLusztig hC, hε]
  have h1 : (Coalgebra.counit (R := ℂ) p) • 1 + q = y := by
    have h := congrArg (TensorProduct.lid ℂ _)
      ((congrArg ((Coalgebra.counit (R := ℂ)).rTensor _) hpq).trans
        (Coalgebra.rTensor_counit_comul y))
    simpa using h
  have h2 : p + (Coalgebra.counit (R := ℂ) q) • 1 = y := by
    have h := congrArg (TensorProduct.rid ℂ _)
      ((congrArg ((Coalgebra.counit (R := ℂ)).lTensor _) hpq).trans
        (Coalgebra.lTensor_counit_comul y))
    simpa using h
  have h3 : Coalgebra.counit (R := ℂ) p + Coalgebra.counit (R := ℂ) q = 0 := by
    rw [← hy, ← h1, map_add, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
  have hfin : FiniteDimensional ℂ (C.reducedSmallQuantumGroup ℂ ζ l) :=
    (C.finrank_reducedSmallQuantumGroup_eq_pow ζ (isPrimitiveRoot_pow_d hd hζ) hodd hl
      (fun i j hij => by
        have := serreExp_le_of_coprime hC hl hodd hd hij
        have h1 := C.cartan_nonpos i j hij
        rw [CartanDatum.serreExp] at this
        omega) hC hw).1
  refine Bialgebra.eq_zero_of_primitive_of_mem (C.reducedSmallQuantumGroup ℂ ζ l)
    (range_specToLusztig hC hl hodd hd hζ ▸ ⟨x, rfl⟩) ?_
  rw [← hpq]
  generalize Coalgebra.counit (R := ℂ) p = a, Coalgebra.counit (R := ℂ) q = b at h1 h2 h3
  rw [eq_sub_iff_add_eq.mpr h2, eq_sub_iff_add_eq'.mpr h1, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    eq_neg_of_add_eq_zero_left h3]
  module

omit [DecidableEq I] hC hl hodd hd hζ in
/-- The degree of an exponent is nonnegative, and positive away from zero. -/
theorem degree_posWeight_pos (b : Fin w.length → ℕ) :
    0 ≤ Finsupp.degree (posWeight C w b) ∧
      (b ≠ 0 → 0 < Finsupp.degree (posWeight C w b)) := by
  have hpos : ∀ r, 0 < Finsupp.degree (C.wordRoot w r) := fun r => by
    have h0 := hw.1.wordRoot_nonneg C r
    obtain ⟨i, hi⟩ : ∃ i, C.wordRoot w r i ≠ 0 := by
      by_contra! hcon
      exact C.wordRoot_ne_zero w r (Finsupp.ext hcon)
    rw [Finsupp.degree_apply]
    exact Finset.sum_pos' (fun j _ => h0 j) ⟨i, Finsupp.mem_support_iff.2 hi,
      lt_of_le_of_ne (h0 i) (Ne.symm hi)⟩
  have e : Finsupp.degree (posWeight C w b) = ∑ r, b r • Finsupp.degree (C.wordRoot w r) := by
    show Finsupp.degree (∑ r, b r • C.wordRoot w r) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => map_nsmul _ _ _
  rw [e]
  refine ⟨Finset.sum_nonneg fun r _ => nsmul_nonneg (hpos r).le _, fun hb => ?_⟩
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hb
  exact Finset.sum_pos' (fun r _ => nsmul_nonneg (hpos r).le _)
    ⟨r, Finset.mem_univ r, nsmul_pos (hpos r) (fun h => hr (by simpa using h))⟩

/-- A family of monomials with triangular coproduct, the other factor sent to a scalar, is
sent to the scalars. -/
theorem specToLusztig_monomial_eq
    (m : (Fin w.length → ℕ) →
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
    (h0 : m 0 = 1) (haug : ∀ b ≠ 0, aug ℂ (Fin w.length) I (Fin w.length) (m b) = 0)
    (hΔ : ∀ b, lCenterComul hC hl hodd hd hζ hw (m b) ∈ Submodule.span ℂ
      {T | ∃ b₁ b₂, posWeight C w b₁ + posWeight C w b₂ = posWeight C w b ∧ ∃ μ ν,
        T = (single (0, μ, 0) 1 * m b₁) ⊗ₜ[ℂ] (single (0, ν, 0) 1 * m b₂)})
    (b : Fin w.length → ℕ) :
    specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw (m b)) = if b = 0 then 1 else 0 := by
  suffices key : ∀ n : ℕ, ∀ b : Fin w.length → ℕ,
      (Finsupp.degree (posWeight C w b)).toNat = n →
      specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw (m b)) =
        if b = 0 then 1 else 0 from key _ b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b hn
  rcases eq_or_ne b 0 with rfl | hb
  · rw [h0, map_one, map_one, if_pos rfl]
  rw [if_neg hb]
  refine specToLusztig_eq_zero_of_comul_mem hC hl hodd hd hζ hw ?_ ?_
  · rw [counitSpec_lCenterHom, haug b hb]
  rw [comul_specToLusztig hC hl hodd hd hζ, ← map_lCenterComul hC hl hodd hd hζ hw]
  have hmem := hΔ b
  generalize lCenterComul hC hl hodd hd hζ hw (m b) = T at hmem
  induction hmem using Submodule.span_induction with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add]; exact add_mem hu hv
  | smul c u _ hu => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hu
  | mem u hu =>
    obtain ⟨b₁, b₂, hsum, μ, ν, rfl⟩ := hu
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_mul, map_mul, map_mul,
      map_mul, specToLusztig_torus, specToLusztig_torus, one_mul, one_mul]
    rcases eq_or_ne b₁ 0 with rfl | h1
    · rw [h0, map_one (lCenterHom hC hl hodd hd hζ hw), map_one (specToLusztig C ζ l hC)]
      exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
    rcases eq_or_ne b₂ 0 with rfl | h2
    · rw [h0, map_one (lCenterHom hC hl hodd hd hζ hw), map_one (specToLusztig C ζ l hC)]
      exact Submodule.mem_sup_left
        (LinearMap.mem_range_self ((TensorProduct.mk ℂ _ _).flip 1) _)
    have hlt : (Finsupp.degree (posWeight C w b₁)).toNat < n := by
      have := (degree_posWeight_pos hw b₂).2 h2
      have := (degree_posWeight_pos hw b₁).1
      rw [← hn, ← hsum, map_add]
      omega
    rw [ih _ hlt b₁ rfl, if_neg h1, TensorProduct.zero_tmul]
    exact zero_mem _

/-- **On `Z₀` the map is the evaluation at the identity.** -/
theorem specToLusztig_lCenterHom
    (f : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw f) =
      algebraMap ℂ _ (aug ℂ (Fin w.length) I (Fin w.length) f) := by
  have hzero : ((0 : Fin w.length → ℕ), (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) = 0 := rfl
  have hpos : ∀ b, specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw (posMonomial ℂ w b)) =
      if b = 0 then 1 else 0 :=
    specToLusztig_monomial_eq hC hl hodd hd hζ hw (posMonomial ℂ w) posMonomial_zero
      (fun b hb => by rw [posMonomial, aug_single, if_neg fun h => hb h.2]) fun b => by
        refine Submodule.span_mono ?_ (lCenterComul_posMonomial_mem hC hl hodd hd hζ hw b)
        rintro _ ⟨b₁, b₂, h, rfl⟩
        exact ⟨b₁, b₂, h, 0, posWeight C w b₁, by
          rw [single_torus_mul_posMonomial, single_torus_mul_posMonomial]; rfl⟩
  have hneg : ∀ a, specToLusztig C ζ l hC (lCenterHom hC hl hodd hd hζ hw
      (single (a, (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) 1)) = if a = 0 then 1 else 0 :=
    specToLusztig_monomial_eq hC hl hodd hd hζ hw
      (fun a => single (a, (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) 1)
      (by rw [hzero, AddMonoidAlgebra.one_def])
      (fun a ha => by rw [aug_single, if_neg fun h => ha h.1]) fun a => by
        refine Submodule.span_mono ?_ (lCenterComul_negMonomial_mem hC hl hodd hd hζ hw a)
        rintro _ ⟨a₁, a₂, h, rfl⟩
        exact ⟨a₁, a₂, h, -posWeight C w a₂, 0, by simp [AddMonoidAlgebra.single_mul_single]⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single s c =>
    obtain ⟨a, μ, b⟩ := s
    have e : single (a, μ, b) c =
        c • (single (a, (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) (1 : ℂ) *
          single ((0 : Fin w.length → ℕ), μ, (0 : Fin w.length → ℕ)) 1 * posMonomial ℂ w b) := by
      simp [posMonomial, AddMonoidAlgebra.single_mul_single]
    rw [e, map_smul, map_smul, map_mul, map_mul, map_mul, map_mul, hneg, hpos,
      specToLusztig_torus, mul_one, map_smul, map_mul, map_mul, posMonomial, aug_single, aug_single,
      aug_single]
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb <;>
      simp [*, Algebra.algebraMap_eq_smul_one]

omit hw in
variable (C ζ l) in
/-- **The map onto the small quantum group with `K_i ^ l = 1`.** -/
def specToSmall : deConciniKacSpecialization ℂ C ζ →ₐ[ℂ]
    C.reducedSmallQuantumGroup ℂ ζ l :=
  (Subalgebra.equivOfEq _ _ (range_specToLusztig hC hl hodd hd hζ)).toAlgHom.comp
    (specToLusztig C ζ l hC).rangeRestrict

omit [DecidableEq I] hw in
/-- The map onto the small quantum group, in the reduced Lusztig algebra. -/
theorem coe_specToSmall (x : deConciniKacSpecialization ℂ C ζ) :
    (specToSmall C ζ l hC hl hodd hd hζ x : C.reducedLusztigQuantumGroup ℂ ζ l) =
      specToLusztig C ζ l hC x :=
  rfl

omit [DecidableEq I] hw in
/-- **It is onto.** -/
theorem specToSmall_surjective :
    Function.Surjective (specToSmall C ζ l hC hl hodd hd hζ) := by
  intro y
  obtain ⟨x, hx⟩ := (range_specToLusztig hC hl hodd hd hζ).ge y.2
  exact ⟨x, Subtype.ext hx⟩

omit [DecidableEq I] hw in
/-- **It respects the counit.** -/
theorem counit_specToSmall (x : deConciniKacSpecialization ℂ C ζ) :
    Coalgebra.counit (R := ℂ) (specToSmall C ζ l hC hl hodd hd hζ x) = counitSpec ℂ C ζ x := by
  rw [← counit_specToLusztig hC x]
  have : IsFractionRing ℂ ℂ := IsFractionRing.idem ℂ ℂ
  exact Subalgebra.algebraMap_counitOfFractionRing (K := ℂ) _ (fun _ => ⟨_, rfl⟩)
    (specToSmall C ζ l hC hl hodd hd hζ x)

/-- **It maps the generators of `Z₀` to the values of the counit.** -/
theorem specToSmall_lCenter_generators :
    (∀ r : Fin w.length, specToSmall C ζ l hC hl hodd hd hζ
        (deConciniKacSpecialization.posRootVector ℂ C ζ w r ^ l) = 0) ∧
      (∀ r : Fin w.length, specToSmall C ζ l hC hl hodd hd hζ
        (chevalleySpec ℂ C ζ (deConciniKacSpecialization.posRootVector ℂ C ζ w r) ^ l) = 0) ∧
      ∀ i, specToSmall C ζ l hC hl hodd hd hζ
        (deConciniKacSpecialization.K ℂ C ζ
          (Finsupp.single i (l : ℤ))) = 1 := by
  have hpos : ∀ r, lCenterHom hC hl hodd hd hζ hw (rootCoordinate ℂ w (.inl r)) =
      deConciniKacSpecialization.posRootVector ℂ C ζ w r ^ l :=
    fun r => coe_lCenterEquiv_pos hC hl hodd hd hζ hw r
  have hneg : ∀ r, lCenterHom hC hl hodd hd hζ hw (rootCoordinate ℂ w (.inr r)) =
      chevalleySpec ℂ C ζ (deConciniKacSpecialization.posRootVector ℂ C ζ w r) ^ l := fun r => by
    rw [← map_pow, ← hpos, ← lCenterHom_coordinateSwap, rootCoordinate, rootCoordinate,
      coordinateSwap_single, neg_zero]
  refine ⟨fun r => Subtype.ext ?_, fun r => Subtype.ext ?_, fun i => Subtype.ext ?_⟩
  · rw [coe_specToSmall, ← hpos, specToLusztig_lCenterHom, aug_rootCoordinate, map_zero]
    rfl
  · rw [coe_specToSmall, ← hneg, specToLusztig_lCenterHom, aug_rootCoordinate, map_zero]
    rfl
  · have e : (Finsupp.single i (l : ℤ)) = (l : ℤ) • Finsupp.single i (1 : ℤ) := by simp
    rw [coe_specToSmall, specToLusztig_K, e, CartanDatum.toReduced_K_smul]
    rfl

end Uq

end QuantumGroup
