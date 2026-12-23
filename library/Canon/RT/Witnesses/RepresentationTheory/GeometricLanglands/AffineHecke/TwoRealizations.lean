import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

noncomputable section

open CategoryTheory Limits MonoidalCategory Polynomial

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations

/-- The category of `ℚ[X]`-modules. -/
abbrev PolyMod : Type 1 := ModuleCat.{0} ℚ[X]

/-- Multiplication by `X`, a natural endomorphism of `𝟭 (ModuleCat ℚ[X])`. -/
def mulX : 𝟭 PolyMod ⟶ 𝟭 PolyMod := (X : ℚ[X]) • 𝟙 (𝟭 PolyMod)

/-- `ρ : ℚ → End(𝟭)`, `c ↦ c • X`. -/
def rhoX : ℚ →ₗ[ℚ] (𝟭 PolyMod ⟶ 𝟭 PolyMod) := LinearMap.toSpanSingleton ℚ _ mulX

/-- The free module `ℚ[X]`. -/
abbrev polyObj : PolyMod := ModuleCat.of ℚ[X] ℚ[X]

/-- `-1` is related to `0` in `ComplexShape.up ℤ`. -/
theorem rel_neg_one_zero : (ComplexShape.up ℤ).Rel (-1) 0 := by simp

/-- The Koszul complex `[ℚ[X] --X--> ℚ[X]]` in degrees `-1, 0`. -/
def koszulComplex : CochainComplex PolyMod ℤ :=
  HomologicalComplex.double (mulX.app polyObj) rel_neg_one_zero

/-- `K⁻¹ ≅ ℚ[X]`. -/
def isoNegOne : koszulComplex.X (-1) ≅ polyObj :=
  HomologicalComplex.doubleXIso₀ _ rel_neg_one_zero

/-- `K⁰ ≅ ℚ[X]`. -/
def isoZero : koszulComplex.X 0 ≅ polyObj :=
  HomologicalComplex.doubleXIso₁ _ rel_neg_one_zero (by decide)

/-- The contracting map `K⁰ → K⁻¹`, the identity of `ℚ[X]`, and zero elsewhere. -/
def contr (i j : ℤ) : koszulComplex.X i ⟶ koszulComplex.X j :=
  if h : i = 0 ∧ j = -1 then
    eqToHom (by rw [h.1]) ≫ isoZero.hom ≫ isoNegOne.inv ≫ eqToHom (by rw [h.2])
  else 0

/-- The differential `K⁻¹ → K⁰` is multiplication by `X`. -/
theorem koszul_d : koszulComplex.d (-1) 0 = isoNegOne.hom ≫ mulX.app polyObj ≫ isoZero.inv :=
  HomologicalComplex.double_d _ _ (by decide)

/-- The only non-zero differential starts in degree `-1`. -/
theorem koszul_d_eq_zero (a b : ℤ) (ha : a ≠ -1) : koszulComplex.d a b = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ _ _ _ ha

/-- `contr 0 (-1)` is the identity of `ℚ[X]`. -/
theorem contr_zero : contr 0 (-1) = isoZero.hom ≫ isoNegOne.inv := by
  rw [contr, dif_pos ⟨rfl, rfl⟩]
  simp

/-- `contr i j = 0` off degree `0`. -/
theorem contr_of_ne (i j : ℤ) (h : i ≠ 0) : contr i j = 0 :=
  dif_neg fun h' => h h'.1

/-- `contr i j ≫ contr j l = 0` (the contraction is square-zero). -/
theorem contr_comp_contr (i j l : ℤ) : contr i j ≫ contr j l = 0 := by
  by_cases h : i = 0 ∧ j = -1
  · obtain ⟨rfl, rfl⟩ := h
    rw [contr_of_ne (-1) l (by decide), Limits.comp_zero]
  · rw [contr, dif_neg h, Limits.zero_comp]

/-- `mulX` commutes with isomorphisms. -/
theorem iso_mulX {A B : PolyMod} (e : A ≅ B) : e.hom ≫ mulX.app B ≫ e.inv = mulX.app A := by
  have := mulX.naturality e.hom
  simp only [Functor.id_map, Functor.id_obj] at this
  rw [← Category.assoc, this, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The homotopy `ι_c : c·X ∼ 0` on the Koszul complex, `c · id : K⁰ → K⁻¹`. -/
def koszulHomotopy (c : ℚ) :
    Homotopy (CochainComplex.natEnd (rhoX c) koszulComplex) 0 where
  hom i j := c • contr i j
  zero i j hij := by
    rw [contr, dif_neg, smul_zero]
    rintro ⟨rfl, rfl⟩
    exact hij (by simp)
  comm i := by
    simp only [HomologicalComplex.zero_f_apply, add_zero, CochainComplex.natEnd, rhoX,
      LinearMap.toSpanSingleton_apply, NatTrans.app_smul]
    by_cases h0 : i = 0
    · subst h0
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        prevD_eq _ rel_neg_one_zero, koszul_d_eq_zero _ _ (by decide), Limits.zero_comp,
        zero_add, koszul_d, Linear.smul_comp, contr_zero]
      simp only [Category.assoc]
      rw [isoNegOne.inv_hom_id_assoc, iso_mulX]
    by_cases h1 : i = -1
    · subst h1
      rw [dNext_eq _ rel_neg_one_zero,
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp),
        contr_of_ne (-1) (-2) (by decide), smul_zero, Limits.zero_comp, add_zero, contr_zero,
        koszul_d, Linear.comp_smul]
      simp only [Category.assoc]
      rw [isoZero.inv_hom_id_assoc, iso_mulX]
    · exact (HomologicalComplex.isZero_double_X _ _ i h1 h0).eq_of_src _ _

/-- The Koszul complex `K(X) = [ℚ[X] --X--> ℚ[X]]` with its `K_ℚ`-action, `ℚ` acting on
`ModuleCat ℚ[X]` by `c ↦ c·X`: the free rank-one `K_V`-module (the Koszul resolution of
`ℚ = ℚ[X]/X`). -/
def koszulModule : KoszulModule rhoX where
  complex := koszulComplex
  ι := koszulHomotopy
  ι_add x y i j := add_smul x y _
  ι_smul c x i j := mul_smul c x _
  ι_comp_self x i j l := by
    change (x • contr i j) ≫ (x • contr j l) = 0
    rw [Linear.smul_comp, Linear.comp_smul, contr_comp_contr, smul_zero, smul_zero]

/-- The characters `Λ = X^*(𝔾_m) = ℤ` of the rank-one torus, monoidal under `+`. -/
abbrev TorusChars : Type := Discrete ℤ

/-- `O(λ, μ)` on `St' = pt` for the torus: the character `λ + μ`. -/
def torusLine (l m : ℤ) : TorusChars := ⟨l + m⟩

/-- The pullback of the `Ǧ = 𝔾_m`-representation `ν` to `St' = pt`: the character `ν`. -/
def torusRep (ν : ℤ) : TorusChars := ⟨ν⟩

/-- Convolution with `δ_λ` (the Wakimoto object `J_λ` and central `Z_λ` of the torus). -/
def torusShift (l : ℤ) : TorusChars ⥤ TorusChars := tensorLeft ⟨l⟩

end RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.TwoRealizations
