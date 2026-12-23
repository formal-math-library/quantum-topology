/-
An ideal point of a curve of triangular representations on a side of the Newton polygon.
-/
import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Bridge.Proofs.CharacterVariety.NewtonSideLift
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.StandardForms.NewtonPolygon.EigenCurve
import Canon.Lemmas.StandardForms.NewtonPolygon.SidePlace

/-!
# The ideal point of a side

A side of the Newton polygon of a factor `A` of an A-polynomial gives a point at infinity of a
component `f = 0` of `A = 0` in the torus, and a point of a curve of triangular representations
over it.  Its values on the monomials in the two eigenvalues are those of the point below.

## Main results

* `StandardForms.NewtonPolygon.exists_curve_place_of_isNewtonSide`: the curve and the place.
* `StandardForms.NewtonPolygon.trace_zpow_mul_zpow`: the peripheral traces on such a curve.
* `StandardForms.NewtonPolygon.isIdealPoint_of_not_units`: the place is an ideal point.
-/

noncomputable section

open MvPolynomial
open scoped MatrixGroups

namespace StandardForms.NewtonPolygon

/-- A non-zero element has value one at a valuation subring exactly when it and its inverse lie in
the subring. -/
theorem valuation_eq_one_iff_mem {K : Type*} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ≠ 0) : O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ ((Valuation.pos_iff _).2 hx)]
  exact le_antisymm_iff

variable {G : Type*} [Group G]

/-- The upper left entry of a group element on a curve of representations. -/
abbrev eigenFunction (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) (g : G) :
    D.functionField :=
  (CharacterVariety.curveTautologicalRep D g).1 0 0

/-- At all points of a curve on which an element is upper triangular, so is the tautological
matrix of that element. -/
theorem curveTautologicalRep_one_zero
    (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) {g : G}
    (h : ∀ ρ ∈ D.carrier, (ρ g).1 1 0 = 0) :
    (CharacterVariety.curveTautologicalRep D g).1 1 0 = 0 :=
  Ideal.algebraMap_residueField_eq_zero.2 fun ρ hρ => h ρ hρ

/-- The upper left entry of an upper triangular element is not zero. -/
theorem eigenFunction_ne_zero (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) {g : G}
    (h : ∀ ρ ∈ D.carrier, (ρ g).1 1 0 = 0) : eigenFunction D g ≠ 0 :=
  SL2Triangular.apply_zero_zero_ne_zero (curveTautologicalRep_one_zero D h)

/-- On a curve on which `ℓ` and `μ` are upper triangular the trace of `ℓ ^ i * μ ^ j` is the
monomial of their upper left entries plus its inverse. -/
theorem trace_zpow_mul_zpow (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) {ℓ μ : G}
    (h : ∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) (i j : ℤ) :
    (CharacterVariety.curveTautologicalRep D (ℓ ^ i * μ ^ j)).1.trace =
      eigenFunction D ℓ ^ i * eigenFunction D μ ^ j +
        (eigenFunction D ℓ ^ i * eigenFunction D μ ^ j)⁻¹ := by
  obtain ⟨hl, hl'⟩ := SL2Triangular.zpow_apply
    (curveTautologicalRep_one_zero D fun r hr => (h r hr).1) i
  obtain ⟨hm, hm'⟩ := SL2Triangular.zpow_apply
    (curveTautologicalRep_one_zero D fun r hr => (h r hr).2) j
  have h0 := SL2Triangular.mul_apply_one_zero hl hm
  rw [map_mul, map_zpow, map_zpow, Matrix.trace_fin_two,
    ← inv_eq_of_mul_eq_one_right (SL2Triangular.apply_zero_zero_mul_apply_one_one h0),
    SL2Triangular.mul_apply_zero_zero _ hm, hl', hm']

/-- A place of a curve on which `ℓ` and `μ` are upper triangular at which their upper left
entries are not both units is an ideal point. -/
theorem isIdealPoint_of_not_units (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    {ℓ μ : G} (h : ∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0)
    (y : AlgebraicSet.Place ℂ D.functionField)
    (hne : ¬ (eigenFunction D ℓ ∈ y.ring ∧ (eigenFunction D ℓ)⁻¹ ∈ y.ring ∧
      eigenFunction D μ ∈ y.ring ∧ (eigenFunction D μ)⁻¹ ∈ y.ring)) :
    D.IsIdealPoint y := by
  have hinv : ∀ g : G, (∀ r ∈ D.carrier, (r g).1 1 0 = 0) →
      (eigenFunction D g)⁻¹ = (CharacterVariety.curveTautologicalRep D g).1 1 1 := fun g hg =>
    inv_eq_of_mul_eq_one_right (SL2Triangular.apply_zero_zero_mul_apply_one_one
      (curveTautologicalRep_one_zero D hg))
  by_contra hno
  have hmem : ∀ (g : G) (a b : Fin 2),
      (CharacterVariety.curveTautologicalRep D g).1 a b ∈ y.ring := fun g a b => by
    by_contra hg
    exact hno ⟨CharacterVariety.entryFunction g a b, hg⟩
  exact hne ⟨hmem ℓ 0 0, hinv ℓ (fun r hr => (h r hr).1) ▸ hmem ℓ 1 1, hmem μ 0 0,
    hinv μ (fun r hr => (h r hr).2) ▸ hmem μ 1 1⟩

/-- The images of the two coordinates of the plane in the function field of a curve over a
component are the upper left entries. -/
theorem map_eigenMap_X {g : MvPolynomial (Fin 2) ℂ} [(Ideal.span {g}).IsPrime] {ℓ μ : G}
    (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (hid : Ideal.span {g} = (AlgebraicSet.vanishingIdeal (CharacterVariety.coordinateRing G)
      D.carrier).comap (eigenMap ℓ μ).toRingHom) :
    Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom hid
        (algebraMap (MvPolynomial (Fin 2) ℂ) _ (X 0)) = eigenFunction D ℓ ∧
      Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom hid
        (algebraMap (MvPolynomial (Fin 2) ℂ) _ (X 1)) = eigenFunction D μ := by
  constructor
  · refine (Ideal.ResidueField.map_algebraMap _ _ _ _ _).trans ?_
    exact congrArg (algebraMap _ D.functionField) (aeval_X _ 0)
  · refine (Ideal.ResidueField.map_algebraMap _ _ _ _ _).trans ?_
    exact congrArg (algebraMap _ D.functionField) (aeval_X _ 1)

/-- A place of a component lifts to the curve of representations over it. -/
theorem exists_place_over {g : MvPolynomial (Fin 2) ℂ} [(Ideal.span {g}).IsPrime] {ℓ μ : G}
    (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (hid : Ideal.span {g} = (AlgebraicSet.vanishingIdeal (CharacterVariety.coordinateRing G)
      D.carrier).comap (eigenMap ℓ μ).toRingHom)
    (hfin : (Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom hid).Finite)
    (O₀ : ValuationSubring (Ideal.span {g}).ResidueField) [IsDiscreteValuationRing O₀]
    (hC : ∀ c : ℂ, algebraMap ℂ (Ideal.span {g}).ResidueField c ∈ O₀) :
    ∃ y : AlgebraicSet.Place ℂ D.functionField, ∀ z,
      Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom hid z ∈ y.ring ↔ z ∈ O₀ := by
  have hchar : CharZero (Ideal.span {g}).ResidueField :=
    charZero_of_injective_algebraMap (algebraMap ℂ (Ideal.span {g}).ResidueField).injective
  obtain ⟨O', hO', hcomap⟩ :=
    ValuationSubring.exists_isDiscreteValuationRing_comap_eq _ hfin O₀
  refine ⟨⟨O', fun c => ?_, hO'⟩, fun z => SetLike.ext_iff.1 hcomap z⟩
  have h := (SetLike.ext_iff.1 hcomap _).2 (hC c)
  rw [ValuationSubring.mem_comap] at h
  exact ((Ideal.ResidueField.mapₐ _ _ (eigenMap ℓ μ) hid).commutes c) ▸ h

/-- The preimage of a place over `ℂ` in the function field of a component at which a coordinate
is no unit is a discrete valuation ring. -/
theorem isDiscreteValuationRing_comap {f : MvPolynomial (Fin 2) ℂ} (hf : Irreducible f)
    [(Ideal.span {f}).IsPrime] {K : Type} [Field K] [Algebra ℂ K] (O : ValuationSubring K)
    (hC : ∀ c : ℂ, algebraMap ℂ K c ∈ O) (ι : (Ideal.span {f}).ResidueField →ₐ[ℂ] K)
    {z : (Ideal.span {f}).ResidueField} (hz : ι z ≠ 0) (hv : O.valuation (ι z) ≠ 1) :
    IsDiscreteValuationRing (O.comap ι.toRingHom) := by
  refine Canon.CharacterVariety.IsSmoothModelPoint.isDiscreteValuationRing
    (P := Ideal.span {f}) ⟨⟨inferInstance, inferInstance, ?_⟩, fun c => ?_, fun htop => hv ?_⟩
  · simp [ringKrullDim_quotient_span_singleton_of_prime hf.prime]
  · show ι (algebraMap ℂ _ c) ∈ O
    rw [ι.commutes]
    exact hC c
  · have hall : ∀ w, ι w ∈ O := fun w => (htop.symm ▸ trivial : w ∈ O.comap ι.toRingHom)
    exact (valuation_eq_one_iff_mem O hz).2 ⟨hall z, map_inv₀ ι z ▸ hall _⟩

/-- Two maps of a field to fields with valuation subrings of the same preimage give monomials the
same comparisons with one. -/
theorem valuation_monomial_iff {k K L : Type*} [Field k] [Field K] [Field L] (φ : k →+* K)
    (ψ : k →+* L) (O : ValuationSubring K) (O' : ValuationSubring L)
    (hmem : ∀ z, ψ z ∈ O' ↔ φ z ∈ O) {a b : k} {l m : K} {l' m' : L} (hl : φ a = l) (hm : φ b = m)
    (hl' : ψ a = l') (hm' : ψ b = m') (ha : l ≠ 0) (hb : m ≠ 0) (i j : ℤ) :
    (O'.valuation (l' ^ i * m' ^ j) ≤ 1 ↔ O.valuation (l ^ i * m ^ j) ≤ 1) ∧
      (O'.valuation (l' ^ i * m' ^ j) = 1 ↔ O.valuation (l ^ i * m ^ j) = 1) := by
  subst hl hm hl' hm'
  rw [← map_zpow₀, ← map_zpow₀, ← map_mul, ← map_zpow₀, ← map_zpow₀, ← map_mul]
  have hne : a ^ i * b ^ j ≠ 0 := mul_ne_zero
    (zpow_ne_zero _ fun h => ha (by rw [h, map_zero]))
    (zpow_ne_zero _ fun h => hb (by rw [h, map_zero]))
  rw [valuation_eq_one_iff_mem _ ((map_ne_zero ψ).2 hne),
    valuation_eq_one_iff_mem _ ((map_ne_zero φ).2 hne), ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ← map_inv₀ ψ, ← map_inv₀ φ]
  exact ⟨hmem _, and_congr (hmem _) (hmem _)⟩

/-- The polynomials vanishing on the image of a curve under the eigenvalues. -/
theorem vanishingIdeal_image_eigen {f : MvPolynomial (Fin 2) ℂ} {ℓ μ : G}
    (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G))
    (hid : Ideal.span {f} = (AlgebraicSet.vanishingIdeal (CharacterVariety.coordinateRing G)
      D.carrier).comap (eigenMap ℓ μ).toRingHom) :
    MvPolynomial.vanishingIdeal ℂ
        ((fun ρ => (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ)) '' D.carrier) = Ideal.span {f} := by
  rw [hid]
  ext p
  rw [Ideal.mem_comap]
  constructor
  · exact fun hp ρ hρ => (eigenMap_apply ℓ μ p ρ).trans (hp _ ⟨ρ, hρ, rfl⟩)
  · rintro hp _ ⟨ρ, hρ, rfl⟩
    exact (eigenMap_apply ℓ μ p ρ).symm.trans (hp ρ hρ)

/-- The coordinate function `i` of the plane on a component. -/
abbrev coordinate (f : MvPolynomial (Fin 2) ℂ) [(Ideal.span {f}).IsPrime] (i : Fin 2) :
    (Ideal.span {f}).ResidueField :=
  algebraMap (MvPolynomial (Fin 2) ℂ) _ (X i)

/-- A side of the Newton polygon of a complex polynomial gives a point of the smooth projective
model of one of its components, at infinity in the torus, at which the monomials of the side are
the largest ones, and only those. -/
theorem exists_component_place {F : MvPolynomial (Fin 2) ℂ} {u v : ℤ × ℤ}
    (h : F.IsNewtonSide u v) :
    ∃ (f : MvPolynomial (Fin 2) ℂ) (_ : (Ideal.span {f}).IsPrime)
      (O₀ : ValuationSubring (Ideal.span {f}).ResidueField),
      Irreducible f ∧ f ∣ F ∧ coordinate f 0 ≠ 0 ∧ coordinate f 1 ≠ 0 ∧
      IsDiscreteValuationRing O₀ ∧
      (∀ c : ℂ, algebraMap ℂ (Ideal.span {f}).ResidueField c ∈ O₀) ∧
      (∀ i j : ℤ, O₀.valuation (coordinate f 0 ^ i * coordinate f 1 ^ j) = 1 ↔
        i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
      ∀ e ∈ F.support, O₀.valuation (coordinate f 0 ^ ((e 0 : ℤ) - u.1) *
          coordinate f 1 ^ ((e 1 : ℤ) - u.2)) ≤ 1 ∧
        (O₀.valuation (coordinate f 0 ^ ((e 0 : ℤ) - u.1) *
            coordinate f 1 ^ ((e 1 : ℤ) - u.2)) = 1 →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) := by
  obtain ⟨K, _, _, O, l, m, hC, hl, hm, hzero, hunit, hmax⟩ := exists_place_of_isNewtonSide h
  have hnon : O.valuation l ≠ 1 ∨ O.valuation m ≠ 1 := by
    by_contra! h1
    have h2 := (hunit 1 0).1 (by simpa using h1.1)
    have h3 := (hunit 0 1).1 (by simpa using h1.2)
    exact h.1 (Prod.ext (by omega) (by omega))
  have hF0 : F ≠ 0 := fun h0 => by
    obtain ⟨e, he, -⟩ := exists_support_eq_of_isNewtonSide h
    simp [h0] at he
  obtain ⟨f, hf, hfF, hker⟩ := exists_irreducible_ker_aeval_eq hF0 (x := ![l, m]) hzero
    (hnon.elim (fun h1 => ⟨0, transcendental_of_valuation_ne_one O hC hl h1⟩)
      (fun h1 => ⟨1, transcendental_of_valuation_ne_one O hC hm h1⟩))
  have hfp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  let ι : (Ideal.span {f}).ResidueField →ₐ[ℂ] K :=
    Ideal.ResidueField.liftₐ _ (aeval ![l, m]) hker.ge fun z hz =>
      (isUnit_iff_ne_zero.2 fun h0 => hz (hker.le h0) : IsUnit (aeval ![l, m] z))
  have hι : ∀ z, ι (algebraMap _ _ z) = aeval ![l, m] z := fun z =>
    Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ z
  have hιl : ι (coordinate f 0) = l := (hι _).trans (aeval_X _ 0)
  have hιm : ι (coordinate f 1) = m := (hι _).trans (aeval_X _ 1)
  have hle := valuation_monomial_iff ι.toRingHom (RingHom.id _) O (O.comap ι.toRingHom)
    (fun z => Iff.rfl) hιl hιm rfl rfl hl hm
  refine ⟨f, hfp, O.comap ι.toRingHom, hf, hfF, fun h0 => hl (by rw [← hιl, h0, map_zero]),
    fun h0 => hm (by rw [← hιm, h0, map_zero]), ?_, fun c => ?_,
    fun i j => (hle i j).2.trans (hunit i j),
    fun e he => ⟨(hle _ _).1.2 (hmax e he).1, fun h1 => (hmax e he).2 ((hle _ _).2.1 h1)⟩⟩
  · rcases hnon with h1 | h1
    · exact isDiscreteValuationRing_comap hf O hC ι (z := coordinate f 0) (hιl ▸ hl) (hιl ▸ h1)
    · exact isDiscreteValuationRing_comap hf O hC ι (z := coordinate f 1) (hιm ▸ hm) (hιm ▸ h1)
  · show ι (algebraMap ℂ _ c) ∈ O
    rw [ι.commutes]
    exact hC c

/-- A side of the Newton polygon of a factor `A` of an A-polynomial of `(G, ℓ, μ)` gives an
irreducible factor `f` of `A`, a curve of representations upper triangular on `ℓ` and `μ` whose
image under the eigenvalues is dense in `f = 0`, and a place of it at which the units among the
monomials in the eigenvalues are those in the direction of the side and no monomial of `A` is
larger than that of an end of the side, only those on the side being as large. -/
theorem exists_curve_place_of_isNewtonSide [Group.FG G] {ℓ μ : G}
    {A B : MvPolynomial (Fin 2) ℤ} (hB : IsAPolynomial G ℓ μ B) (hAB : A ∣ B) {u v : ℤ × ℤ}
    (h : A.IsNewtonSide u v) :
    ∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing G)) (f : MvPolynomial (Fin 2) ℂ)
      (y : AlgebraicSet.Place ℂ D.functionField),
      (∀ ρ ∈ D.carrier, (ρ ℓ).1 1 0 = 0 ∧ (ρ μ).1 1 0 = 0) ∧ Irreducible f ∧
      f ∣ map (Int.castRingHom ℂ) A ∧
      MvPolynomial.vanishingIdeal ℂ
          ((fun ρ => (![(ρ ℓ).1 0 0, (ρ μ).1 0 0] : Fin 2 → ℂ)) '' D.carrier) = Ideal.span {f} ∧
      (∀ i j : ℤ, y.ring.valuation (eigenFunction D ℓ ^ i * eigenFunction D μ ^ j) = 1 ↔
        i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
      ∀ e ∈ A.support, y.ring.valuation (eigenFunction D ℓ ^ ((e 0 : ℤ) - u.1) *
          eigenFunction D μ ^ ((e 1 : ℤ) - u.2)) ≤ 1 ∧
        (y.ring.valuation (eigenFunction D ℓ ^ ((e 0 : ℤ) - u.1) *
            eigenFunction D μ ^ ((e 1 : ℤ) - u.2)) = 1 →
          (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ) ∈
            segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ))) := by
  set fA := map (Int.castRingHom ℂ) A with hfA
  have hsupp : fA.support = A.support :=
    MvPolynomial.support_map_of_injective _ (Int.cast_injective (α := ℂ))
  have hside : fA.IsNewtonSide u v := by
    simpa only [MvPolynomial.IsNewtonSide, MvPolynomial.newtonPolygon, hsupp] using h
  refine (exists_component_place hside).elim fun f h => h.elim fun hfp h => h.elim fun O₀ h => ?_
  obtain ⟨hf, hfA', hl, hm, hO₀, hC, hunit, hmax⟩ := id h
  refine (exists_curve_comap_eigenMap_eq hB hf
    (hfA'.trans (map_dvd (MvPolynomial.map (Int.castRingHom ℂ)) hAB))).elim fun D h =>
      h.elim fun hid h => ?_
  refine (exists_place_over D hid h.2 O₀ hC).elim fun y hy => ?_
  have htri := h.1
  have hκl := (map_eigenMap_X D hid).1
  have hκm := (map_eigenMap_X D hid).2
  have hle := valuation_monomial_iff (RingHom.id _)
    (Ideal.ResidueField.map _ _ (eigenMap ℓ μ).toRingHom hid) O₀ y.ring hy rfl rfl hκl hκm hl hm
  refine ⟨D, f, y, htri, hf, hfA', ?_, fun i j => (hle i j).2.trans (hunit i j), fun e he =>
    ⟨(hle _ _).1.2 (hmax e (hsupp.symm ▸ he)).1,
      fun h1 => (hmax e (hsupp.symm ▸ he)).2 ((hle _ _).2.1 h1)⟩⟩
  exact vanishingIdeal_image_eigen D hid

end StandardForms.NewtonPolygon
