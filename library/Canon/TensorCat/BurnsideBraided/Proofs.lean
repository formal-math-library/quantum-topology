import Canon.TensorCat.BurnsideBraided.Statements
import Canon.Lemmas.ModularData.PseudoUnitary
import Canon.Lemmas.TensorCat.BurnsidePremodular
import Canon.Lemmas.SphericalCover.Integral

/-!
# Invertible objects of braided categories of dimension `p ^ a * q ^ b`: proof

Proof of the statement of `Canon.TensorCat.BurnsideBraided.Statements`: an integral braided
fusion category `C` whose Frobenius–Perron dimension is a non-trivial product of two prime
powers has an invertible object other than the unit object.

The proof does not use the non-degeneracy of the braiding. It runs Burnside's argument for
finite groups on the fusion rule of the spherical cover of `C`, a pre-modular category whose
classes of simple objects are the classes of `C` taken twice, with the Drinfeld centre in the
part of the class algebra: the lifts on which the dimension of the cover is the
Frobenius–Perron dimension form a set of classes closed under fusion, one lift for each class
of `C`, and Burnside's theorem for the fusion subcategories of a pre-modular category finds
among them a class of dimension one other than the unit.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

set_option linter.unusedVariables false in
/-- An integral non-degenerate braided fusion category of Frobenius–Perron dimension
`p ^ a * q ^ b` has an invertible object other than the unit object.

Route: Departure from the published proof, none of whose citations is used: Corollary 9.14.3 (prime
power dimension), Proposition 8.14.6 (squared dimensions divide the dimension), Corollary 9.15.2 (a
symmetric subcategory), Deligne's Theorem 9.9.26 and Burnside's theorem for groups are replaced by
Burnside's character argument on the fusion rule itself, and the non-degeneracy hypothesis is not
used. The spherical cover of `C` is braided and pre-modular
(`TensorCat.SphericalCover.isPremodular_pivotalTwist`); its classes of simple objects are those of
`C` with a sign, with the Frobenius–Perron dimension `F` of the underlying class and opposite
dimensions on the two lifts (`TensorCat.SphericalCover.exists_equiv_simpleClass_prod_bool`); a
pre-modular category and its Drinfeld centre give centre data
(`TensorCat.IsRibbon.exists_isCenterData`), for which the squares of the dimensions are those of `F`
(`ModularData.IsCenterData.sq_eq_natCast_sq`, pseudo-unitarity through Ostrik's theorem on formal
codegrees); the lifts with dimension `F` are closed under fusion
(`ModularData.isFusionClosed_eq_natCast`), one over each class of `C`, and Burnside's theorem for
the fusion subcategories of a pre-modular category
(`TensorCat.IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed`: an induction over the fusion
subcategories, each a pre-modular category with the centre data of its own Drinfeld centre, by the
class equation, Lagrange's theorem and Burnside's step) gives a lift other than the unit with
`F = 1`; its underlying object is invertible by
`TensorCat.FrobeniusPerron.isInvertible_iff_FPdim_eq_one`. -/
theorem exists_isInvertible_not_iso_unit_of_isNondegenerate_proved
    (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (hC : IsIntegral k C) (hnd : IsNondegenerate k C)
    (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hab : 0 < a + b)
    (h : FPdimCat k C = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    ∃ X : C, IsInvertible X ∧ IsEmpty (X ≅ 𝟙_ C) := by
  classical
  obtain ⟨_, hint⟩ := hC
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hE : IsFusion k (SphericalCover C) := SphericalCover.isFusion k two_ne_zero
  have hfinE : Finite (SimpleClass (SphericalCover C)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (SphericalCover C)) := Fintype.ofFinite _
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hpre := SphericalCover.isPremodular_pivotalTwist (C := C) k
  have hR : IsRibbon (pivotalTwist (SphericalCover C) pivotalIso pivotalIso_naturality) := hpre.2
  obtain ⟨e, F, hFR, hFmul, hFone, hF0, hFdual, heunit, hsign, -⟩ :=
    SphericalCover.exists_equiv_simpleClass_prod_bool k (C := C) hint
  obtain ⟨J, _, _, M, dualJ, oneJ, S, dJ, Fm, g, hcd⟩ :=
    IsRibbon.exists_isCenterData k (C := SphericalCover C) hR
  have hsq := hcd.sq_eq_natCast_sq hFmul hFone hF0 hFdual
  have hP0 := ModularData.isFusionClosed_eq_natCast hcd.hd hcd.hd1 hcd.hddual hFmul hFone hF0
    hFdual hsq
  -- the two classes of the cover over one class of `C`: same `F`, opposite dimensions
  have hFe : ∀ y y' : SimpleClass (SphericalCover C), (e y).1 = (e y').1 → F y = F y' := by
    intro y y' hyy
    have h1 := hFR y
    rw [hyy, ← hFR y'] at h1
    exact_mod_cast h1
  have hF0k : ∀ y, (F y : k) ≠ 0 := fun y => Nat.cast_ne_zero.mpr (hF0 y)
  have hkey : ∀ a : SimpleClass C,
      (ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (e.symm (a, true)).out =
          F (e.symm (a, true)) ∧
        ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) (e.symm (a, false)).out ≠
          F (e.symm (a, false))) ∨
      (ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (e.symm (a, true)).out ≠
          F (e.symm (a, true)) ∧
        ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) (e.symm (a, false)).out =
          F (e.symm (a, false))) := by
    intro a
    have hFa : F (e.symm (a, false)) = F (e.symm (a, true)) :=
      hFe _ _ (by simp)
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (e.symm (a, true))) with h1 | h1
    · refine Or.inl ⟨h1, fun h0 => ?_⟩
      rw [hsign a, h1, hFa] at h0
      have h3 : (2 : k) * (F (e.symm (a, true)) : k) = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h2 h4
      · exact hF0k _ h4
    · refine Or.inr ⟨fun h0 => ?_, ?_⟩
      · rw [h1] at h0
        have h3 : (2 : k) * (F (e.symm (a, true)) : k) = 0 := by linear_combination -h0
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h2 h4
        · exact hF0k _ h4
      · rw [hsign a, h1, hFa, neg_neg]
  -- a class of `C` has exactly one lift on which the dimension is `F`
  have huniq : ∀ y y' : SimpleClass (SphericalCover C),
      ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y.out = F y →
      ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y'.out = F y' →
      (e y).1 = (e y').1 → y = y' := by
    intro y y' hy hy' hyy
    apply e.injective
    refine Prod.ext hyy ?_
    have hy1 : y = e.symm ((e y).1, (e y).2) := by simp
    have hy1' : y' = e.symm ((e y).1, (e y').2) := by rw [hyy]; simp
    rw [hy1] at hy
    rw [hy1'] at hy'
    rcases hkey (e y).1 with ⟨-, hf⟩ | ⟨ht, -⟩
    · cases hb : (e y).2 <;> cases hb' : (e y').2
      · rfl
      · rw [hb] at hy
        exact absurd hy hf
      · rw [hb'] at hy'
        exact absurd hy' hf
      · rfl
    · cases hb : (e y).2 <;> cases hb' : (e y').2
      · rfl
      · rw [hb'] at hy'
        exact absurd hy' ht
      · rw [hb] at hy
        exact absurd hy ht
      · rfl
  -- the sum of the squares of `F` over the lifts is the dimension of `C`
  have hD : ∑ y : SimpleClass (SphericalCover C) with
      ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y.out = F y, F y ^ 2 =
        p ^ a * q ^ b := by
    have h1 : ∑ y : SimpleClass (SphericalCover C) with
        ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) y.out = F y, F y ^ 2 =
          ∑ c : SimpleClass C, F (e.symm (c, true)) ^ 2 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_bool]
      have hFa : F (e.symm (c, false)) = F (e.symm (c, true)) := hFe _ _ (by simp)
      rcases hkey c with ⟨ht, hf⟩ | ⟨ht, hf⟩
      · rw [if_pos ht, if_neg hf, add_zero]
      · rw [if_neg ht, if_pos hf, zero_add, hFa]
    rw [h1]
    have h2 : ((∑ c : SimpleClass C, F (e.symm (c, true)) ^ 2 : ℕ) : ℝ) =
        ((p ^ a * q ^ b : ℕ) : ℝ) := by
      push_cast
      rw [← h, FPdimCat, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hFR, Equiv.apply_symm_apply]
    exact_mod_cast h2
  -- Burnside's theorem for the fusion subcategories of the cover
  obtain ⟨y, hy0, hy1, hFy⟩ := IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed k hR hP0 F
    (fun x hx => hx) hp hq hab hD
  refine ⟨(e y).1.out, ?_, ⟨fun i => hy1 ?_⟩⟩
  · rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, ← hFR, hFy, Nat.cast_one]
  · obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    have hcl : (e y).1 = (e (SimpleClass.unit k (SphericalCover C))).1 := by
      rw [heunit]
      exact SimpleClass.eq_of_nonempty_out_iso ⟨i ≪≫ eu.symm⟩
    exact huniq _ _ hy0 hP0.one_mem hcl

end TensorCat
