/-
The generic Azumaya property of the De Concini–Kac algebra at a root of unity: proof.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization.Statements
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnectedBasis
import Canon.Lemmas.QuantumGroup.DCK.WeightLattice
import Canon.Lemmas.RingTheory.LeadingExponent.Azumaya
import Canon.Lemmas.RingTheory.LeadingExponent.Transport
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.Tilting.Linkage.Separation
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The De Concini–Kac algebra is generically Azumaya: proof

A weight is the family of its values on the simple coroots, so the algebra is the simply connected
one with the torus elements indexed by families of integers.  There the products of the monomials of
a longest word and the torus elements are a leading basis, and those with all exponents divisible by
`l` are a central lattice.  The classes at which the leading coefficients are symmetric have index
`l ^ (2 N)`, which is thus the rank over the centre, and one nonzero central element inverts to an
Azumaya algebra.  Its fibres are central simple over `ℂ`.
-/

noncomputable section

open scoped TensorProduct
open LeadingExponent

namespace QuantumGroup

namespace Uq

/-- The fibre at a maximal ideal of an algebra over a central subring with residue field `k`,
when it is central simple of dimension `n ^ 2`, is the matrix algebra of size `n`. -/
theorem nonempty_quotient_span_algEquiv_matrix {k A : Type*} [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] (m : Ideal (Subring.center A)) [m.IsMaximal]
    (hres : ∀ x : Subring.center A,
      ∃ (a : k) (ha : algebraMap k A a ∈ Subring.center A), x - ⟨_, ha⟩ ∈ m) (n : ℕ)
    (hAz : IsAzumaya (Subring.center A ⧸ m) ((Subring.center A ⧸ m) ⊗[Subring.center A] A))
    (hrank : Module.finrank (Subring.center A ⧸ m)
      ((Subring.center A ⧸ m) ⊗[Subring.center A] A) = n ^ 2) :
    Nonempty ((TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center A)))).ringCon.Quotient
      ≃ₐ[k] Matrix (Fin n) (Fin n) k) := by
  classical
  let _ := Ideal.Quotient.field m
  let ι : k →+* Subring.center A := (algebraMap k A).codRestrict _ fun a =>
    Subring.mem_center_iff.mpr fun y => (Algebra.commutes a y).symm
  let e : k ≃+* Subring.center A ⧸ m :=
    RingEquiv.ofBijective ((Ideal.Quotient.mk m).comp ι) ⟨RingHom.injective _, fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha, hxa⟩ := hres x
      exact ⟨a, (Ideal.Quotient.eq.mpr hxa).symm⟩⟩
  have : IsAlgClosed (Subring.center A ⧸ m) := ⟨fun p => by
    simpa [Polynomial.map_map] using
      (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom⟩
  have := Unicity.isSimpleRing_of_isAzumaya_field (Subring.center A ⧸ m)
    ((Subring.center A ⧸ m) ⊗[Subring.center A] A)
  have : Module.Finite (Subring.center A ⧸ m)
      ((Subring.center A ⧸ m) ⊗[Subring.center A] A) := hAz.toFinite
  obtain ⟨d, -, ⟨E⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed
    (Subring.center A ⧸ m) ((Subring.center A ⧸ m) ⊗[Subring.center A] A)
  obtain rfl : d = n := Nat.pow_left_injective two_ne_zero (by
    show d ^ 2 = n ^ 2
    rw [← hrank, E.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, mul_one, sq])
  let inc : A →+* (Subring.center A ⧸ m) ⊗[Subring.center A] A :=
    (Algebra.TensorProduct.includeRight (R := Subring.center A) (A := Subring.center A ⧸ m)
      (B := A)).toRingHom
  have hinc_surj : Function.Surjective inc := fun y => by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (TensorProduct.quotTensorEquivQuotSMul A m y)
    refine ⟨x, (TensorProduct.quotTensorEquivQuotSMul A m).injective ?_⟩
    rw [← hx]
    exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul m x
  let g : A →+* Matrix (Fin d) (Fin d) k :=
    e.symm.mapMatrix.toRingHom.comp (E.toRingEquiv.toRingHom.comp inc)
  have hscal : ∀ a, g (algebraMap k A a) = algebraMap k (Matrix (Fin d) (Fin d) k) a := by
    intro a
    have h1 : inc (algebraMap k A a) = algebraMap (Subring.center A ⧸ m)
        ((Subring.center A ⧸ m) ⊗[Subring.center A] A) (e a) :=
      (Algebra.TensorProduct.includeRight.commutes (ι a)).trans
        (IsScalarTower.algebraMap_apply (Subring.center A) (Subring.center A ⧸ m)
          ((Subring.center A ⧸ m) ⊗[Subring.center A] A) (ι a))
    show e.symm.mapMatrix (E (inc (algebraMap k A a))) = _
    rw [h1, E.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite e.symm]
  have hg_surj : Function.Surjective g :=
    e.symm.mapMatrix.surjective.comp (E.surjective.comp hinc_surj)
  set J := TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center A)))
  have hker : ∀ x, x ∈ J ↔ g x = 0 := by
    intro x
    constructor
    · intro hx
      suffices hle : J ≤ TwoSidedIdeal.ker g from (TwoSidedIdeal.mem_ker g).mp (hle hx)
      refine TwoSidedIdeal.span_le.mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      have h1 : inc (c : A) = 0 :=
        (Algebra.TensorProduct.includeRight.commutes c).trans (by
          rw [IsScalarTower.algebraMap_apply (Subring.center A) (Subring.center A ⧸ m)
              ((Subring.center A ⧸ m) ⊗[Subring.center A] A), Ideal.Quotient.algebraMap_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr hc, map_zero])
      simp [g, h1]
    · intro hx
      have h1 : inc x = 0 := E.injective (e.symm.mapMatrix.injective (hx.trans (by simp)))
      have h2 : x ∈ m • (⊤ : Submodule (Subring.center A) A) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
        exact (congrArg (TensorProduct.quotTensorEquivQuotSMul A m) h1).trans (map_zero _)
      refine Submodule.smul_induction_on h2 (fun c hc a _ => ?_) fun _ _ => J.add_mem
      exact J.mul_mem_right _ _ (TwoSidedIdeal.subset_span ⟨c, hc, rfl⟩)
  have hJ : J.ringCon = RingCon.ker g := RingCon.ext fun x y => by
    rw [RingCon.ker_apply, TwoSidedIdeal.rel_iff, hker, map_sub, sub_eq_zero]
  have hbij : Function.Bijective (J.ringCon.lift g hJ.le) :=
    RingCon.lift_bijective_iff.mpr ⟨hJ, hg_surj⟩
  exact ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ hbij) hscal⟩

/-- **The De Concini–Kac algebra is generically Azumaya of degree `l ^ N`**, proved.

Route: as in the source, the degree comes from three facts.  There are no zero divisors: De Concini
and Kac degenerate the algebra, here one compares leading exponents in the PBW basis
(`simplyConnectedSpecialization.isLeadingBasis_monomial`).  The algebra is finite over the `l`-th
powers (`simplyConnectedSpecialization.isCentralLattice_monomial`).  The elementary divisors of
De Concini and Procesi are the index of the radical of the commutation exponents
(`CartanDatum.IsLongestWord.index_weightRadical`).  Departures: the source compares the rank over
the centre with that of the degeneration and with its description of the centre; here the leading
exponents of the central elements give it directly, without a description of the centre, and with it
one central element off whose zeros the algebra is Azumaya
(`LeadingExponent.IsCentralLattice.exists_isAzumaya_tensor`).  The first two facts are proved for
the algebra whose torus elements are indexed by the values of the weights on the simple coroots, and
carried over (`nonempty_simplyConnectedSpecialization_algEquiv`).  The fibres are
`nonempty_quotient_span_algEquiv_matrix`. -/
theorem deConciniKacSpecialization_genericallyAzumaya_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (l : ℕ) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (ε : ℂˣ) (hε : IsPrimitiveRoot (ε : ℂ) l) :
    IsDomain (Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)) ∧
    ∃ z : Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε), z ≠ 0 ∧
      IsAzumaya (Localization (Submonoid.powers z))
        (Ring.CentralLocalization (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)
          (Submonoid.powers z)) ∧
      (∀ p : PrimeSpectrum (Localization (Submonoid.powers z)),
        Module.rankAtStalk
          (Ring.CentralLocalization (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)
            (Submonoid.powers z)) p = l ^ (2 * C.positiveRoots.ncard)) ∧
      Dense (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum (Subring.center
        (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)))) ∧
      ∀ m : Ideal (Subring.center (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε)),
        m.IsMaximal → z ∉ m →
        Nonempty ((TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center
          (latticeSpecialization ℂ (C.realWeightDatum hC.1) ε))))).ringCon.Quotient ≃ₐ[ℂ]
          Matrix (Fin (l ^ C.positiveRoots.ncard)) (Fin (l ^ C.positiveRoots.ncard)) ℂ) := by
  classical
  have : NeZero l := ⟨by omega⟩
  have hfin : C.IsFiniteType := hC.1
  have hε' (i n) (hn : 0 < n) (hni : n ≤ C.d i) : ε ^ (2 * n) ≠ 1 := fun h => by
    have h1 : l ∣ n := Nat.Coprime.dvd_of_dvd_mul_left hodd.coprime_two_right
      (hε.dvd_of_pow_eq_one _ (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]))
    have h2 : C.d i ≤ 3 := (Nat.le_of_dvd (by
      rcases hC.lacingNumber_eq_one_or_two_or_three with h | h | h <;> omega)
        (hC.d_dvd_lacingNumber i)).trans (by
          rcases hC.lacingNumber_eq_one_or_two_or_three with h | h | h <;> omega)
    have h3 := Nat.le_of_dvd hn h1
    have h4 : l = 3 := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have h5 : C.d i = 3 := by omega
    simpa [h4, h5] using hd i
  obtain ⟨w, hw⟩ := hfin.exists_isLongestWord
  have hgood := isGoodValue_of_isPrimitiveRoot hfin hl hodd hd hε
  obtain ⟨b, hb⟩ := simplyConnectedSpecialization.exists_basis_monomial hfin hgood hε'
    (rootSum_weightLattice_injective_of_det_ne_zero C hfin.det_cartan_pos.ne') hw
  obtain ⟨e⟩ := nonempty_simplyConnectedSpecialization_algEquiv hfin ε hε'
  have hlat := (simplyConnectedSpecialization.isCentralLattice_monomial hfin hgood hε' hl hodd hd hε
    hw b hb).map e
  have hlead := (simplyConnectedSpecialization.isLeadingBasis_monomial hfin hgood hε' hw b hb).map e
  have hR := dckClass_mem_weightRadical_iff (C := C) hε w
  have hcard : (Fintype.card ((Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) :
      ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN : w.length = C.positiveRoots.ncard := by
    rw [Set.ncard_def, ← CartanDatum.IsLongestWord.length_eq_encard_positiveRoots C hw,
      ENat.toNat_natCast]
  have hindex : ((C.weightRadical l w).map (CartanDatum.modReduce l w)).index =
      l ^ (2 * C.positiveRoots.ncard) := by
    rw [← hN, CartanDatum.IsLongestWord.index_weightRadical hodd hd hw]
  have : Module.Finite ℕ (I →₀ ℤ) := Module.Finite.iff_addMonoid_fg.mpr
    (AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance))
  have : AddMonoid.FG ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
    Module.Finite.iff_addMonoid_fg.mp inferInstance
  have := hlead.isDomain
  refine ⟨inferInstance, ?_⟩
  obtain ⟨z, hz, hS⟩ := hlat.exists_isAzumaya_tensor hlead hcard _ hR
  have : IsDomain (Localization (Submonoid.powers z)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  have hu : IsUnit (algebraMap _ (Localization (Submonoid.powers z)) z) :=
    IsLocalization.map_units _ (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z)
  refine ⟨z, hz, (hS _ hu).1, fun p => ?_, ?_, fun m hm hzm => ?_⟩
  · rw [Module.rankAtStalk_eq_finrank_tensorProduct,
      (TensorProduct.AlgebraTensorModule.cancelBaseChange _ (Localization (Submonoid.powers z))
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal) _).finrank_eq,
      (hS _ ?_).2, hindex]
    rw [IsScalarTower.algebraMap_apply _ (Localization (Submonoid.powers z))
      (Localization.AtPrime p.asIdeal)]
    exact hu.map _
  · exact (PrimeSpectrum.isOpen_basicOpen).dense ⟨⟨⊥, Ideal.isPrime_bot⟩, hz⟩
  · let _ := Ideal.Quotient.field m
    have hzu : IsUnit (algebraMap _ (Subring.center
        (latticeSpecialization ℂ (C.realWeightDatum hfin) ε) ⧸ m) z) :=
      IsUnit.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.mp hzm)
    refine nonempty_quotient_span_algEquiv_matrix m (hlat.exists_sub_algebraMap_mem m hm) _
      (hS _ hzu).1 ?_
    rw [(hS _ hzu).2, hindex, ← pow_mul, mul_comm]

end Uq

end QuantumGroup
