import Canon.Published3.KazhdanWenzl.Parameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleEven
import Canon.Lemmas.KazhdanWenzl.DihedralPlane

/-!
# Tests for the parameters of a braided category of orthogonal or symplectic type

The parameters are not zero, they are determined by the fourth root of unity `γ`, and `-γ` belongs
to the parameters `-q`, `-r`. The braided categories with the tensor product rules of the orthogonal
group of `N × N` matrices have parameters `q`, `q ^ (N - 1)`, those with the rules of the symplectic
group of `2N × 2N` matrices have parameters `q`, `-q ^ (2N + 1)`. In the representations of the
dihedral group of order six the parameters are `1`, `1` or `-1`, `-1`.
-/

namespace Published3.TubaWenzl.ParametersSanity

open CategoryTheory MonoidalCategory TensorCat _root_.TubaWenzl

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X Y Z : C} {q r q' r' γ : k}

/-- A fourth root of unity is not zero. -/
private theorem root_ne_zero (h : HasParameters X Y Z q r γ) : γ ≠ 0 := fun h0 => by
  simpa [h0] using h.1

/-- The parameters as eigenvalues of the braiding. -/
private theorem hasEigenvalues (h : HasParameters X Y Z q r γ) :
    HasEigenvalues X Y Z (γ⁻¹ * q) (γ⁻¹ * -q⁻¹) (γ⁻¹ * r⁻¹) := by
  have h0 := root_ne_zero h
  have key : ∀ {W : C} {a : k}, γ • rSymbol k X X W = a • LinearMap.id →
      rSymbol k X X W = (γ⁻¹ * a) • LinearMap.id := fun {W a} hW => by
    rw [mul_smul, ← hW, smul_smul, inv_mul_cancel₀ h0, one_smul]
  exact ⟨⟨h.2.1.1, key h.2.1.2⟩, ⟨h.2.2.1.1, key h.2.2.1.2⟩, h.2.2.2.1, key h.2.2.2.2⟩

/-- Eigenvalues of the braiding as parameters. -/
private theorem of_hasEigenvalues {a b c : k} (h : HasEigenvalues X Y Z a b c) (hγ : γ ^ 4 = 1)
    (ha : γ * a = q) (hb : γ * b = -q⁻¹) (hc : γ * c = r⁻¹) : HasParameters X Y Z q r γ := by
  subst ha
  refine ⟨hγ, ⟨h.1.1, ?_⟩, ⟨h.2.1.1, ?_⟩, h.2.2.1, ?_⟩
  · rw [h.1.2, smul_smul]
  · rw [h.2.1.2, smul_smul, hb]
  · rw [h.2.2.2, smul_smul, hc]

/-- Property. The parameters are not zero. -/
theorem ne_zero (h : HasParameters X Y Z q r γ) : q ≠ 0 ∧ r ≠ 0 := by
  have h0 := root_ne_zero h
  have key : ∀ {W : C} {a : k}, Nontrivial (W ⟶ X ⊗ X) → γ • rSymbol k X X W = a • LinearMap.id →
      a ≠ 0 := by
    rintro W a hW ha rfl
    obtain ⟨f, hf⟩ := exists_ne (0 : W ⟶ X ⊗ X)
    have h1 : γ • (f ≫ (β_ X X).hom) = 0 :=
      (LinearMap.congr_fun ha f).trans (by rw [zero_smul, LinearMap.zero_apply])
    refine hf ((cancel_mono (β_ X X).hom).1 ?_)
    rw [Limits.zero_comp]
    exact (smul_eq_zero.1 h1).resolve_left h0
  exact ⟨key h.2.1.1 h.2.1.2, fun hr => key h.2.2.2.1 h.2.2.2.2 (by rw [hr, inv_zero])⟩

/-- Property. The fourth root of unity determines the parameters. -/
theorem unique (h : HasParameters X Y Z q r γ) (h' : HasParameters X Y Z q' r' γ) :
    q = q' ∧ r = r' := by
  have h0 := inv_ne_zero (root_ne_zero h)
  obtain ⟨h1, -, h3⟩ := (hasEigenvalues h).unique (hasEigenvalues h')
  exact ⟨mul_left_cancel₀ h0 h1, inv_injective (mul_left_cancel₀ h0 h3)⟩

/-- Property. The root of unity `-γ` belongs to the parameters `-q`, `-r`. -/
theorem neg (h : HasParameters X Y Z q r γ) : HasParameters X Y Z (-q) (-r) (-γ) := by
  have h0 := root_ne_zero h
  exact of_hasEigenvalues (hasEigenvalues h) (by rw [neg_pow, h.1]; norm_num) (by field_simp)
    (by rw [inv_neg]; field_simp) (by rw [inv_neg]; field_simp)

/-- Property. Isomorphic objects have the same parameters. -/
theorem of_iso {X' Y' Z' : C} (h : HasParameters X Y Z q r γ) (e : X ≅ X') (f : Y ≅ Y')
    (g : Z ≅ Z') : HasParameters X' Y' Z' q r γ := by
  have h0 := root_ne_zero h
  exact of_hasEigenvalues ((hasEigenvalues h).of_iso e f g) h.1 (mul_inv_cancel_left₀ h0 _)
    (mul_inv_cancel_left₀ h0 _) (mul_inv_cancel_left₀ h0 _)

end General

section Classical

universe v u

/-- Example. Let `q` be `1`, `-1` or not a root of unity and `3 ≤ N`. There is a braided tensor
category with the Grothendieck ring of the orthogonal group of `N × N` matrices, its simple objects
labelled by Young diagrams, that has the parameters `q` and `q ^ (N - 1)`. -/
theorem exists_orthogonal {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ)
    (hq : (q : ℂ) = 1 ∨ (q : ℂ) = -1 ∨ ¬IsOfFinOrder (q : ℂ)) :
    ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ (GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory))
      (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling {μ | μ.colLen 0 + μ.colLen 1 ≤ N} X ∧
        HasParameters (X oneBox) (X twoRow) (X twoCol) (q : ℂ) (q ^ (N - 1)) 1 := by
  obtain ⟨𝒞, X, hX, -, h⟩ := exists_marked_orthogonal.{v, u} hN
    (fun t => isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t)) q hq
  exact ⟨𝒞, X, hX, of_hasEigenvalues h (one_pow 4) (one_mul _) (one_mul _) (by simp)⟩

/-- Example. Let `q` be `1`, `-1` or not a root of unity and `2 ≤ N`. There is a braided tensor
category with the Grothendieck ring of the symplectic group of `2N × 2N` matrices, its simple
objects labelled by Young diagrams, that has the parameters `q` and `-q ^ (2N + 1)`. -/
theorem exists_symplectic {N : ℕ} (hN : 2 ≤ N) (q : ℂˣ)
    (hq : (q : ℂ) = 1 ∨ (q : ℂ) = -1 ∨ ¬IsOfFinOrder (q : ℂ)) :
    ∃ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ (GrothendieckRing.simpleClasses
        (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory))
      (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling {μ | μ.colLen 0 ≤ N} X ∧
        HasParameters (X oneBox) (X twoRow) (X twoCol) (q : ℂ) (-q ^ (2 * N + 1)) 1 := by
  obtain ⟨𝒞, X, hX, -, h⟩ := exists_marked_symplectic.{v, u} hN q hq
  exact ⟨𝒞, X, hX, of_hasEigenvalues h (one_pow 4) (one_mul _) (one_mul _) (by simp)⟩

end Classical

section Dihedral

/-- The braiding of the plane representation of the dihedral group of order six. -/
private theorem hasEigenvalues_dihedralPlane :
    HasEigenvalues dihedralPlane dihedralPlane dihedralSign (1 : ℂ) (-1) 1 := by
  have key : ∀ {W : FDRep ℂ (DihedralGroup 3)},
      Module.finrank ℂ (W ⟶ dihedralPlane ⊗ dihedralPlane) = 1 →
        Nontrivial (W ⟶ dihedralPlane ⊗ dihedralPlane) := fun {W} h =>
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  refine ⟨⟨key finrank_plane_hom, ?_⟩, ⟨key finrank_sign_hom, ?_⟩, key finrank_unit_hom, ?_⟩
  · exact LinearMap.ext fun f => by simpa [rSymbol] using plane_hom_comp_braiding f
  · exact LinearMap.ext fun f => by simpa [rSymbol] using sign_hom_comp_braiding f
  · exact LinearMap.ext fun f => by simpa [rSymbol] using unit_hom_comp_braiding f

/-- Example. The tensor square of the plane representation `V` of the dihedral group of order six is
the sum of `V`, the determinant representation and the unit. The parameters are `1`, `1` for the
root of unity `1` and `-1`, `-1` for the root of unity `-1`, and there are no others. -/
theorem dihedralPlane_iff (q r γ : ℂ) :
    HasParameters dihedralPlane dihedralPlane dihedralSign q r γ ↔
      (γ = 1 ∨ γ = -1) ∧ q = γ ∧ r = γ := by
  constructor
  · intro h
    have h0 := root_ne_zero h
    obtain ⟨hq0, hr0⟩ := ne_zero h
    obtain ⟨h1, h2, h3⟩ := (hasEigenvalues h).unique hasEigenvalues_dihedralPlane
    have hq : q = γ := by field_simp at h1; exact h1
    subst hq
    have hr : r = q⁻¹ := by field_simp at h3 ⊢; rw [h3, mul_comm]
    have hqq : q * q = 1 := by field_simp at h2; linear_combination h2
    refine ⟨mul_self_eq_one_iff.1 hqq, rfl, ?_⟩
    rw [hr, inv_eq_of_mul_eq_one_left hqq]
  · rintro ⟨rfl | rfl, rfl, rfl⟩ <;>
      exact of_hasEigenvalues hasEigenvalues_dihedralPlane (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)

end Dihedral

end Published3.TubaWenzl.ParametersSanity
