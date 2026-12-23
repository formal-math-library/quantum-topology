import Canon.Skein.Teichmuller.Positive.Lamination
import Mathlib.RingTheory.KrullDimension.Field

noncomputable section

namespace PositiveLaminationSanity

open Set CategoryTheory AlgebraicGeometry Topology

/-- The Laurent polynomial ring `ℚ[ℤⁿ]`. -/
abbrev Laurent (n : ℕ) : Type := AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

/-- The coordinate `x_j`. -/
abbrev coordX {n : ℕ} (j : Fin n) : Laurent n :=
  AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)


/-- `K(𝔾_mⁿ)` is the fraction field of `ℚ[ℤⁿ]` (Mathlib's affine instance, restated). -/
instance (n : ℕ) : IsFractionRing (Laurent n) (standardTorus n).functionField :=
  functionField_isFractionRing_of_affine (.of (Laurent n))

/-- The coefficients of `1 ∈ ℚ[ℤⁿ]` are non-negative. -/
theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) : 0 ≤ (1 : (Laurent n)).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The coefficients of `x_j` are non-negative. -/
theorem coeff_x_nonneg {n : ℕ} (j : Fin n) (m : Fin n →₀ ℤ) : 0 ≤ (coordX j).coeff m := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The coordinates of the identity chart of `𝔾_mⁿ` are the standard ones. -/
theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates = algebraMap (Laurent n) _ := by
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f; simp
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (key _)

/-- The tautological positive atlas on `𝔾_mⁿ`: one chart, the identity. -/
def tautAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ j := by
    rw [coordinates_refl]
    exact ⟨(coordX j), 1, by simp, one_ne_zero, coeff_x_nonneg j, coeff_one_nonneg n, by simp⟩
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

/-- Evaluation `ℚ[ℤⁿ] → ℚ` at `e = (1, …, 1)`, `x^m ↦ 1`. -/
def evalOne (n : ℕ) : (Laurent n) →+* ℚ := (AddMonoidAlgebra.lift ℚ ℚ (Fin n →₀ ℤ) 1).toRingHom

/-- A non-zero Laurent polynomial with non-negative coefficients is positive at `e`. -/
theorem evalOne_pos {n : ℕ} {a : (Laurent n)} (ha : a ≠ 0) (hc : ∀ m, 0 ≤ a.coeff m) :
    0 < evalOne n a := by
  have h : evalOne n a = ∑ m ∈ a.coeff.support, a.coeff m := by
    simp [evalOne, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  rw [h]
  have hne : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => ha (AddMonoidAlgebra.coeff_eq_zero.1 h0)
  exact Finset.sum_pos (fun m hm => lt_of_le_of_ne (hc m) (Finsupp.mem_support_iff.1 hm).symm) hne

/-- The point `e = (1, …, 1)` of `𝔾_mⁿ`, the prime `ker (evalOne n)`. -/
def onePrime (n : ℕ) : standardTorus n :=
  (⟨RingHom.ker (evalOne n), RingHom.ker_isPrime _⟩ : PrimeSpectrum (Laurent n))

/-- A Laurent polynomial outside the prime `p` is a unit of the stalk at `p`. -/
theorem isUnit_toStalk {n : ℕ} (p : PrimeSpectrum (Laurent n)) {a : (Laurent n)} (hp : a ∉ p.asIdeal) :
    IsUnit ((StructureSheaf.toStalk (Laurent n) p).hom a) := by
  have := IsLocalization.map_units ((Spec.structureSheaf (Laurent n)).presheaf.stalk p)
    (⟨a, hp⟩ : p.asIdeal.primeCompl)
  rwa [StructureSheaf.stalkAlgebra_map] at this

/-- A Laurent polynomial invertible at `z` has order zero at `z`. -/
theorem ord_algebraMap_eq_zero {n : ℕ} {a : (Laurent n)} {z : standardTorus n}
    (hz : z ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (Laurent n)))) :
    Scheme.ord (algebraMap (Laurent n) (standardTorus n).functionField a) z = 0 := by
  by_cases hc : Order.coheight z = 1
  swap
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hz (Ideal.zero_mem _)
  have hne : algebraMap (Laurent n) (standardTorus n).functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Laurent n) _)).2 ha0
  rw [Scheme.ord_eq_iff hc hne]
  have key : algebraMap (Laurent n) (standardTorus n).functionField a =
      algebraMap ((standardTorus n).presheaf.stalk z) (standardTorus n).functionField
        ((StructureSheaf.toStalk (Laurent n) z).hom a) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
    exact (StructureSheaf.toStalk_stalkSpecializes_apply _ a).symm
  have := krullDimLE_of_coheight_le hc.le
  rw [key, Scheme.ordHom]
  exact (Ring.ordFrac_of_isUnit (R := (standardTorus n).presheaf.stalk z)
    (K := (standardTorus n).functionField) (isUnit_toStalk z hz)).trans rfl

section General

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {n : ℕ} (A : PositiveAtlas X n)

omit [IsLocallyNoetherian X] in
/-- `1 ∈ Q₊(X)`. -/
theorem one_mem_positiveSemifield : (1 : X.functionField) ∈ A.positiveSemifield := fun _ =>
  ⟨1, 1, one_ne_zero, one_ne_zero, coeff_one_nonneg n, coeff_one_nonneg n, by simp⟩

/-- No function has non-zero order at a point whose closure contains the generic point: that
point is the generic point, of codimension `0`. -/
theorem ord_eq_zero_of_genericPoint_mem_closure (f : X.functionField) {z : X}
    (hz : genericPoint X ∈ closure ({z} : Set X)) : Scheme.ord f z = 0 := by
  have h1 : z ⤳ genericPoint X := specializes_iff_mem_closure.2 hz
  have h2 : genericPoint X ⤳ z := (genericPoint_spec X).specializes trivial
  have hzη : z = genericPoint X := (h1.antisymm h2).eq
  rw [hzη]
  apply Scheme.ord_eq_zero_of_coheight_neq_one
  intro h
  have h3 := ringKrullDim_stalk_eq_coheight (genericPoint X)
  rw [h, show ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 from
    ringKrullDim_eq_zero_of_field X.functionField] at h3
  norm_num at h3

/-- Degenerate case: `X` itself is a positive Zariski open subset of `X` (`X − X = ∅` lies in
the divisor of `1`). -/
theorem isPositiveOpen_top : A.IsPositiveOpen ⊤ :=
  ⟨_, ⟨1, one_mem_positiveSemifield A, rfl⟩, by simp⟩

/-- Non-instance: the empty open subset is not positive (the generic point lies in no positive
divisor). -/
theorem not_isPositiveOpen_bot : ¬ A.IsPositiveOpen ⊥ := by
  rintro ⟨D, ⟨f, -, rfl⟩, h⟩
  have hη : genericPoint X ∈ ((⊥ : X.Opens) : Set X)ᶜ := by simp
  obtain ⟨z, hz, hηz⟩ := mem_iUnion₂.1 (h hη)
  exact (Function.mem_support.1 hz) (ord_eq_zero_of_genericPoint_mem_closure f hηz)

/-- An open subset containing a positive Zariski open subset is positive. -/
theorem isPositiveOpen_mono {U V : X.Opens} (hU : A.IsPositiveOpen U) (hUV : U ≤ V) :
    A.IsPositiveOpen V := by
  obtain ⟨D, hD, h⟩ := hU
  exact ⟨D, hD, (compl_subset_compl.2 (show (U : Set X) ⊆ V from hUV)).trans h⟩

end General

/-- Every positive Zariski open subset of `𝔾_mⁿ` contains the positive point `e = (1, …, 1)`:
positive divisors avoid the positive real points. -/
theorem onePrime_mem_of_isPositiveOpen {n : ℕ} {U : (standardTorus n).Opens}
    (hU : (tautAtlas n).IsPositiveOpen U) : onePrime n ∈ U := by
  obtain ⟨D, ⟨f, hf, rfl⟩, h⟩ := hU
  by_contra hnot
  obtain ⟨z, hz, hez⟩ := mem_iUnion₂.1 (h hnot)
  apply Function.mem_support.1 hz
  obtain ⟨a, b, ha, hb, hac, hbc, -, hfab⟩ := hf ()
  rw [show (tautAtlas n).chart () = .refl _ from rfl, coordinates_refl] at hfab
  have hzs : z ⤳ onePrime n := specializes_iff_mem_closure.2 hez
  have hmem : ∀ c : (Laurent n), c ≠ 0 → (∀ m, 0 ≤ c.coeff m) →
      z ∈ (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum (Laurent n))) := fun c hc hcc =>
    hzs.mem_open (PrimeSpectrum.basicOpen c).isOpen (by
      show c ∉ RingHom.ker (evalOne n)
      rw [RingHom.mem_ker]
      exact (evalOne_pos hc hcc).ne')
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective (Laurent n) _)] at hfab
    exact ha hfab
  have hb0 : algebraMap (Laurent n) (standardTorus n).functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Laurent n) _)).2 hb
  have h1 := Scheme.ord_mul (x := z) hf0 hb0
  rw [hfab, ord_algebraMap_eq_zero (hmem a ha hac), ord_algebraMap_eq_zero (hmem b hb hbc)] at h1
  omega


end PositiveLaminationSanity
