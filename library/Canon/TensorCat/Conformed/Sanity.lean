import Canon.Lemmas.Checks.TensorCat.NonsplitConformed
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.VecG.Conformed
import Canon.ReshetikhinTuraev.Invariant.Sanity
import Canon.TensorCat.Conformed

/-!
# Tests for the conformed categories of Crane, Kauffman and Yetter

The value `TensorCat.hopfValue` of the Hopf link labelled by `ω_C` and the conditions
`TensorCat.IsThreeConformed` and `TensorCat.IsFourConformed` are tested as follows.

* The values are those of the links of the source: for a pre-modular category whose simple
  objects have only scalar endomorphisms, `a₊`, `a₋`, `N` and `b` are the invariants of the
  unknots with framings `1`, `-1` and `0` and of the Hopf link with framings `0`, each component
  coloured by `ω_C`; these links are the closures of the braid words `σ₁`, `σ₁⁻¹`, the empty
  word on one strand, and `σ₁ σ₁`.  So the two conditions are the non-vanishing of these link
  invariants.
* The categories are those of the source: the simple objects of a pre-modular category have only
  scalar endomorphisms exactly when every object is a finite direct sum of objects that are simple
  in the sense of the source.  No simple object of a conformed category has dimension `0`.
* Real representations of the group of fourth roots of unity with the trivial twist are pre-modular
  with `a₊`, `a₋`, `b` and `N` not zero, but neither 3-conformed nor 4-conformed: the plane on which
  the group acts by multiplication is simple and has the endomorphism ring `ℂ`.
* Choices and defaults: the value `b` may be computed on any complete family of pairwise
  non-isomorphic simple objects, and neither it nor the two conditions depend on the choice of
  the duals; outside the pre-modular categories `b = 0` and no category is conformed.
* Modular categories over an algebraically closed field are 3-conformed and 4-conformed, with
  `N = b = a₊ a₋`; so is every pre-modular category with trivial Müger centre and `N ≠ 0`.
  Over an algebraically closed field of characteristic zero `a₊` and `a₋` vanish together.
* Finite-dimensional vector spaces: `a₊ = a₋ = b = N = 1`.
* Graded vector spaces of a finite abelian group `G` with an abelian 3-cocycle `(ω, c)`:
  `a_± = ∑_g c(g, g)^{±1}`, `b = ∑_{g,h} c(g, h) c(h, g)` and `N = |G|`.  The semion category is
  conformed, with `a₊ = 1 + i`, `a₋ = 1 - i` and `b = N = 2`.  The model of super vector spaces
  has `a₊ = a₋ = 0`, `b = 4` and `N = 2`: it is 4-conformed and not 3-conformed, and `b ≠ N`.
  Super vector spaces with the trivial twist, where the odd line has dimension `-1`, have
  `a₊ = a₋ = N = 2` and `b = 4`, while the entries of the S-matrix alone add up to `0`.
  With the trivial cocycle, `a₊ = a₋ = N = |G|` and `b = |G|²`; over the field with two elements
  the graded vector spaces of the group with two elements are pre-modular and neither
  3-conformed nor 4-conformed.
-/

namespace TensorCat

namespace ConformedSanity

open CategoryTheory MonoidalCategory Limits groupCohomology

universe w v u

/-! ### Notation for the choice of the duals

Lean does not print an instance argument.  The following abbreviations keep the structure of
right duals visible in the statements on the choice of the duals. -/

section Notation

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Linear k C]

/-- The value of the Hopf link formed with the duals of the right rigid structure `r`. -/
noncomputable def hopfValueWith (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) : k :=
  @hopfValue k _ C _ _ _ _ _ r θ

/-- Being 3-conformed with the duals of the right rigid structure `r`. -/
def IsThreeConformedWith (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  @IsThreeConformed k _ C _ _ _ _ _ r θ

/-- Being 4-conformed with the duals of the right rigid structure `r`. -/
def IsFourConformedWith (r : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  @IsFourConformed k _ C _ _ _ _ _ r θ

end Notation

/-! ### The values are those of the links of the source -/

section Links

open ReshetikhinTuraev ReshetikhinTuraev.braidClosureValue

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out] (θ : 𝟭 C ≅ 𝟭 C)

/-- The value `b` of a pre-modular category is the invariant of the Hopf link with framings
`0`, the closure of the braid word `σ₁ σ₁` on two strands, with both components coloured by
`ω_C = ∑_s dim(s) s`. -/
theorem hopfValue_eq_kirbySum (h : IsPremodular k θ) :
    hopfValue k θ = kirbySum k θ (fun a : SimpleClass C => a.out)
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] := by
  rw [h.hopfValue_eq_sum, kirbySum_hopf]
  rfl

/-- The dimension `N` of a pre-modular category is the invariant of the unknot with framing
`0`, the closure of the trivial braid on one strand, coloured by `ω_C`. -/
theorem premodularDim_eq_kirbySum (h : IsPremodular k θ) :
    premodularDim k θ =
      kirbySum k θ (fun a : SimpleClass C => a.out) ([] : List (Fin (1 - 1) × Bool)) := by
  rw [h.premodularDim_eq_sum, kirbySum_nil_one θ _ k h.2.1]
  exact Finset.sum_congr rfl fun a _ => sq _

/-- In a pre-modular category whose simple objects have only scalar endomorphisms, the values
`a₊` and `a₋` are the invariants of the unknots with framings `1` and `-1`, the closures of
the braid words `σ₁` and `σ₁⁻¹` on two strands, coloured by `ω_C`; and `N` is the invariant of
the unknot with framing `0`, the closure of the trivial braid on one strand. -/
theorem gaussSum_eq_kirbySum (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    gaussSum k θ 1 = kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), true)] ∧
      gaussSum k θ (-1) =
        kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), false)] ∧
      premodularDim k θ =
        kirbySum k θ (fun a : SimpleClass C => a.out) ([] : List (Fin (1 - 1) × Bool)) := by
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine ⟨?_, ?_, ?_⟩
  · rw [h.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype,
      kirbySum_pos_kink θ _ k h.2.1 IsTensor.unit_end fun a => hsplit a.out inferInstance]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Units.val_one, zpow_one]
    ring
  · rw [h.gaussSum_eq, gaussSumAux, finsum_eq_sum_of_fintype,
      kirbySum_neg_kink θ _ k h.2 IsTensor.unit_end fun a => hsplit a.out inferInstance]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  · exact premodularDim_eq_kirbySum k θ h

/-- A pre-modular category whose simple objects have only scalar endomorphisms is 3-conformed
exactly when the invariants of the unknots with framings `1` and `-1` coloured by `ω_C` are
both non-zero. -/
theorem isThreeConformed_iff_kirbySum (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsThreeConformed k θ ↔
      kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), true)] ≠ 0 ∧
        kirbySum k θ (fun a : SimpleClass C => a.out) [((0 : Fin (2 - 1)), false)] ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := gaussSum_eq_kirbySum k θ h hsplit
  rw [isThreeConformed_iff, ← h1, ← h2]
  exact (and_iff_right h).trans (and_iff_right hsplit)

/-- A pre-modular category whose simple objects have only scalar endomorphisms is 4-conformed
exactly when the invariants of the Hopf link with framings `0` and of the unknot with framing `0`,
coloured by `ω_C`, are both non-zero. -/
theorem isFourConformed_iff_kirbySum (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsFourConformed k θ ↔
      kirbySum k θ (fun a : SimpleClass C => a.out)
          [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] ≠ 0 ∧
        kirbySum k θ (fun a : SimpleClass C => a.out) ([] : List (Fin (1 - 1) × Bool)) ≠ 0 := by
  rw [isFourConformed_iff, ← hopfValue_eq_kirbySum k θ h, ← premodularDim_eq_kirbySum k θ h]
  exact (and_iff_right h).trans (and_iff_right hsplit)

end Links

/-! ### Choices and defaults -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The value of the Hopf link of a pre-modular category does not depend on the chosen
representatives of the classes of simple objects: it is the double sum
`∑_{i,j} dim(S_i) dim(S_j) Tr(c_{S_j,S_i} ∘ c_{S_i,S_j})` over any finite family `S` of simple
objects, pairwise non-isomorphic and containing an isomorphic copy of every simple object. -/
theorem hopfValue_representatives (h : IsPremodular k θ) {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    hopfValue k θ = ∑ i, ∑ j, ribbonScalarDim k θ (S i) * ribbonScalarDim k θ (S j) *
      endScalar k (sPairing θ (S i) (S j)) :=
  h.hopfValue_eq_sum_of_complete k S hinj hsurj

/-- An object of a semisimple category in the sense of the source: a direct sum of finitely many
objects whose endomorphisms are the scalars. -/
def IsSumOfSimpleObjects (X : C) : Prop :=
  ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, IsSimpleObject k (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- A simple object that is a direct sum of objects with only scalar endomorphisms has only scalar
endomorphisms. -/
theorem isSimpleObject_of_isSumOfSimpleObjects {X : C} [Simple X]
    (h : IsSumOfSimpleObjects k X) : IsSimpleObject k X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine id_nonzero X ?_
    rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← IsBilimit.total hb, Preadditive.sum_comp]
    simp only [Category.assoc, hcon, comp_zero, Finset.sum_const_zero]
  have := isIso_of_mono_of_nonzero hi
  exact bijective_algebraMap_end_of_iso (hS i) (asIso (b.ι i ≫ e.inv))

/-- The categories of the two definitions are the semisimple tortile categories of the source: in a
pre-modular category the simple objects have only scalar endomorphisms exactly when every object is
a direct sum of finitely many objects with only scalar endomorphisms. -/
theorem forall_isSimpleObject_iff_isSumOfSimpleObjects (h : IsPremodular k θ) :
    (∀ X : C, Simple X → IsSimpleObject k X) ↔ ∀ X : C, IsSumOfSimpleObjects k X := by
  have := h.1
  refine ⟨fun hE X => ?_, fun h' X _ => isSimpleObject_of_isSumOfSimpleObjects k (h' X)⟩
  obtain ⟨n, S, b, hS, hb, e⟩ := exists_bicone_simple k X
  exact ⟨n, S, b, fun i => hE (S i) (hS i), hb, e⟩

/-- No simple object of a 3-conformed or of a 4-conformed category has dimension `0`, as the source
assumes of its semisimple tortile categories. -/
theorem ribbonScalarDim_ne_zero_of_conformed (h : IsThreeConformed k θ ∨ IsFourConformed k θ)
    (X : C) [Simple X] : ribbonScalarDim k θ X ≠ 0 := by
  rcases h with h | h
  · exact h.1.ribbonScalarDim_ne_zero_of_isSimpleObject h.3.out X
  · exact h.1.ribbonScalarDim_ne_zero_of_isSimpleObject h.3.out X

/-- Over an algebraically closed field of characteristic zero the two Gauss sums of a
pre-modular category are exchanged by the complex conjugation of the cyclotomic numbers, so
they vanish together, and the category is 3-conformed as soon as `a₊` is not zero. -/
theorem isThreeConformed_iff_of_charZero [IsAlgClosed k] [CharZero k] :
    (IsPremodular k θ → (gaussSum k θ (-1) ≠ 0 ↔ gaussSum k θ 1 ≠ 0)) ∧
      (IsThreeConformed k θ ↔ IsPremodular k θ ∧ gaussSum k θ 1 ≠ 0) :=
  ⟨fun h => h.gaussSum_neg_ne_zero_iff k 1, TensorCat.isThreeConformed_iff_of_charZero k θ⟩

/-- Outside the pre-modular categories the value of the Hopf link is `0` and no category is
3-conformed or 4-conformed: so it is for every automorphism `θ` of the identity functor that
is not a ribbon structure, and for every category that is not a fusion category. -/
theorem not_conformed_of_not_isPremodular :
    (¬ IsPremodular k θ → hopfValue k θ = 0 ∧ ¬ IsThreeConformed k θ ∧ ¬ IsFourConformed k θ) ∧
      (¬ IsRibbon θ → hopfValue k θ = 0 ∧ ¬ IsThreeConformed k θ ∧ ¬ IsFourConformed k θ) ∧
      (¬ IsFusion k C → hopfValue k θ = 0 ∧ ¬ IsThreeConformed k θ ∧ ¬ IsFourConformed k θ) := by
  have key : ¬ IsPremodular k θ →
      hopfValue k θ = 0 ∧ ¬ IsThreeConformed k θ ∧ ¬ IsFourConformed k θ := fun h =>
    ⟨hopfValue_of_not_isPremodular h, fun h' => h h'.1, fun h' => h h'.1⟩
  exact ⟨key, fun h => key fun h' => h h'.2, fun h => key fun h' => h h'.1⟩

/-- A 3-conformed category is pre-modular with both Gauss sums invertible, so that the two
normalising factors of the source exist as soon as `a₊ a₋` has a square root `x`: with
`y = a₊ / x`, one has `x² = a₊ a₋`, `y² = a₊ / a₋` and `x ≠ 0`, `y ≠ 0`. -/
theorem exists_normalisation_of_isThreeConformed (h : IsThreeConformed k θ) (x : k)
    (hx : x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1)) :
    x ≠ 0 ∧ gaussSum k θ 1 / x ≠ 0 ∧
      (gaussSum k θ 1 / x) ^ 2 = gaussSum k θ 1 / gaussSum k θ (-1) := by
  obtain ⟨-, -, hp, hm⟩ := (isThreeConformed_iff k θ).1 h
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hx
    exact mul_ne_zero hp hm hx.symm
  refine ⟨hx0, div_ne_zero hp hx0, ?_⟩
  rw [div_pow, hx]
  field_simp

end General

/-! ### The choice of the duals -/

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [Field k] [Linear k C]

/-- The value of the Hopf link and the two conditions do not depend on the choice of the
duals: two structures of category with right duals on the same braided category give the same
value, and the category is conformed for the one exactly when it is for the other. -/
theorem conformed_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    hopfValueWith k r₁ θ = hopfValueWith k r₂ θ ∧
      (IsThreeConformedWith k r₁ θ ↔ IsThreeConformedWith k r₂ θ) ∧
      (IsFourConformedWith k r₁ θ ↔ IsFourConformedWith k r₂ θ) :=
  ⟨hopfValue_eq_of_rightRigid k r₁ r₂ θ, isThreeConformed_iff_of_rightRigid k r₁ r₂ θ,
    isFourConformed_iff_of_rightRigid k r₁ r₂ θ⟩

end Duals

/-! ### Modular categories -/

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A modular category over an algebraically closed field is 3-conformed and 4-conformed, and
its values satisfy `N = b = a₊ a₋`. -/
theorem conformed_of_isModular (h : IsModular k θ) :
    IsThreeConformed k θ ∧ IsFourConformed k θ ∧ hopfValue k θ = premodularDim k θ ∧
      gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ :=
  ⟨h.isThreeConformed k, h.isFourConformed k, h.hopfValue_eq_premodularDim k,
    h.gaussSum_mul_gaussSum k⟩

/-- A pre-modular category over an algebraically closed field with trivial Müger centre and
`N ≠ 0` is 3-conformed and 4-conformed, with `N = b = a₊ a₋`. -/
theorem conformed_of_hasTrivialMugerCenter (h : IsPremodular k θ) (hN : premodularDim k θ ≠ 0)
    (hZ : HasTrivialMugerCenter C) :
    IsThreeConformed k θ ∧ IsFourConformed k θ ∧ hopfValue k θ = premodularDim k θ ∧
      gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ := by
  have := h.1
  exact conformed_of_isModular k θ
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).2 ⟨hN, hZ⟩)

end Modular

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces with the trivial twist are 3-conformed and 4-conformed:
all four values `a₊`, `a₋`, `b` and `N` are `1`. -/
theorem conformed_vec :
    IsThreeConformed k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ∧
      IsFourConformed k (Iso.refl (𝟭 (FGModuleCat.{u} k))) ∧
      gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 = 1 ∧
      gaussSum k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (-1) = 1 ∧
      hopfValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 ∧
      premodularDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  have hp := fgModuleCat_isPremodular_refl k
  have h1 := fgModuleCat_gaussSum_refl k 1
  have h2 := fgModuleCat_gaussSum_refl k (-1)
  have h3 := fgModuleCat_hopfValue_refl k
  have h4 := fgModuleCat_premodularDim_refl k
  refine ⟨(isThreeConformed_iff k _).2 ⟨hp, Fact.out, ?_, ?_⟩, ⟨hp, ?_, ?_⟩, h1, h2, h3, h4⟩
  · rw [h1]; exact one_ne_zero
  · rw [h2]; exact one_ne_zero
  · rw [h3]; exact one_ne_zero
  · rw [h4]; exact one_ne_zero

end Vec

/-! ### Real representations -/

section Real

open Checks.NonsplitConformed

/-- The real representations of the group of fourth roots of unity, with the trivial twist, are a
pre-modular category whose values `a₊ = a₋ = N` and `b = N²` are not zero.  It is neither
3-conformed nor 4-conformed: the endomorphisms of the plane `ℂ`, on which the group acts by
multiplication, are not the real scalars. -/
theorem not_conformed_fdRep_real :
    IsPremodular ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) ∧
      gaussSum ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) 1 ≠ 0 ∧
      gaussSum ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) (-1) ≠ 0 ∧
      hopfValue ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) ≠ 0 ∧
      premodularDim ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) ≠ 0 ∧
      ¬ IsThreeConformed ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) ∧
      ¬ IsFourConformed ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) := by
  have hP := isPremodular_refl_of_symmetric ℝ isFusion_fdRep
  have hN := (premodularDim_refl_pos isFusion_fdRep).ne'
  refine ⟨hP, ?_, ?_, ?_, hN,
    fun h => not_isSimpleObject_rootPlane (h.3.out rootPlane simple_rootPlane),
    fun h => not_isSimpleObject_rootPlane (h.3.out rootPlane simple_rootPlane)⟩
  · rwa [gaussSum_refl isFusion_fdRep]
  · rwa [gaussSum_refl isFusion_fdRep]
  · rw [hP.hopfValue_eq, hopfValueAux, finsum_sMatrix_refl isFusion_fdRep]
    exact pow_ne_zero 2 hN

end Real

/-! ### Graded vector spaces -/

section GradedVectorSpaces

/-- For an abelian 3-cocycle `(ω, c)` on a finite abelian group `G`, the pre-modular category
`Vec_G^(ω,c)` with the twist `c(g, g)` has the value `b = ∑_{g,h} c(g, h) c(h, g)`, the sum of
the double braiding scalars, and the dimension `N = |G|`. -/
theorem hopfValue_vecG {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
    (ζ : mulAbelianCocycles₃ G kˣ) :
    IsPremodular k (VecG.twist ζ) ∧
      hopfValue k (VecG.twist ζ) = ∑ g : G, ∑ h : G, ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) ∧
      premodularDim k (VecG.twist ζ) = (Fintype.card G : k) :=
  ⟨VecG.isPremodular_twist ζ, VecG.hopfValue_twist ζ, by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]⟩

/-- The category `Vec_G^(ω,c)` is 3-conformed exactly when the two Gauss sums
`∑_g c(g, g)` and `∑_g c(g, g)⁻¹` of its quadratic function are not zero, and 4-conformed
exactly when `∑_{g,h} c(g, h) c(h, g)` and the order of `G` are not zero in `k`. -/
theorem isConformed_vecG_iff {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
    (ζ : mulAbelianCocycles₃ G kˣ) :
    (IsThreeConformed k (VecG.twist ζ) ↔
        ∑ g : G, ((ζ.1.2 g g : kˣ) : k) ≠ 0 ∧ ∑ g : G, ((ζ.1.2 g g : kˣ) : k)⁻¹ ≠ 0) ∧
      (IsFourConformed k (VecG.twist ζ) ↔
        ∑ g : G, ∑ h : G, ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) ≠ 0 ∧ (Fintype.card G : k) ≠ 0) :=
  ⟨VecG.isThreeConformed_twist_iff ζ, VecG.isFourConformed_twist_iff ζ⟩

/-- The semion: graded vector spaces of `ℤ/2` with the cyclic abelian 3-cocycle of `i`, whose
twists are `1` and `i` and whose double braidings are `1, 1, 1, -1`, are 3-conformed and
4-conformed, with `a₊ = 1 + i`, `a₋ = 1 - i` and `b = N = 2 = a₊ a₋`. -/
theorem conformed_vecG_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hζ : ζ = mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂) :
    IsThreeConformed ℂ (VecG.twist ζ) ∧ IsFourConformed ℂ (VecG.twist ζ) ∧
      gaussSum ℂ (VecG.twist ζ) 1 = 1 + Complex.I ∧
      gaussSum ℂ (VecG.twist ζ) (-1) = 1 - Complex.I ∧
      hopfValue ℂ (VecG.twist ζ) = 2 ∧ premodularDim ℂ (VecG.twist ζ) = 2 := by
  subst hζ
  have hp : gaussSum ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) 1 = 1 + Complex.I := by
    rw [VecG.gaussSum_twist_cyclic_two]
    simp
  have hm : gaussSum ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) (-1) = 1 - Complex.I := by
    rw [VecG.gaussSum_twist_cyclic_two]
    simp [sub_eq_add_neg]
  have hb : hopfValue ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) = 2 := by
    rw [VecG.hopfValue_twist_cyclic_two]
    simp only [Units.val_mk0, Complex.I_sq]
    norm_num
  have hN := VecG.premodularDim_twist_cyclic_two (k := ℂ)
    (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂
  refine ⟨(isThreeConformed_iff ℂ _).2 ⟨VecG.isPremodular_twist _, Fact.out, ?_, ?_⟩,
    ⟨VecG.isPremodular_twist _, ?_, ?_⟩, hp, hm, hb, hN⟩
  · rw [hp]
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  · rw [hm]
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  · rw [hb]
    exact two_ne_zero
  · rw [hN]
    exact two_ne_zero

/-- The model of super vector spaces, the graded vector spaces of `ℤ/2` over `ℂ` with trivial
associator and braiding `(-1)^(a b)`, has `a₊ = a₋ = 1 - 1 = 0`, `b = 4` and `N = 2`: it is
4-conformed and not 3-conformed, and `b ≠ N`. -/
theorem conformed_vecG_sVec :
    ¬ IsThreeConformed ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      IsFourConformed ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      gaussSum ℂ (VecG.twist (VecG.sVecCocycle ℂ)) 1 = 0 ∧
      gaussSum ℂ (VecG.twist (VecG.sVecCocycle ℂ)) (-1) = 0 ∧
      hopfValue ℂ (VecG.twist (VecG.sVecCocycle ℂ)) = 4 ∧
      premodularDim ℂ (VecG.twist (VecG.sVecCocycle ℂ)) = 2 :=
  ⟨VecG.not_isThreeConformed_twist_sVec ℂ, VecG.isFourConformed_twist_sVec ℂ two_ne_zero,
    VecG.gaussSum_twist_sVec ℂ 1, VecG.gaussSum_twist_sVec ℂ (-1), VecG.hopfValue_twist_sVec ℂ,
    VecG.premodularDim_twist_sVec ℂ⟩

/-- Super vector spaces with the trivial twist: the identity is another ribbon structure on the
model of super vector spaces, for which the odd line has dimension `-1`.  With it
`a₊ = a₋ = N = 2` and `b = 4`, each term `dim(s) dim(t) S_{s,t} = (dim(s) dim(t))²` being `1`,
whereas the entries of the S-matrix alone add up to `0`; the category is 3-conformed and
4-conformed. -/
theorem conformed_vecG_sVec_refl :
    IsThreeConformed ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) ∧
      IsFourConformed ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) ∧
      ribbonScalarDim ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))))
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
          (Multiplicative.ofAdd 1)).out = -1 ∧
      gaussSum ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) 1 = 2 ∧
      gaussSum ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) (-1) = 2 ∧
      hopfValue ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) = 4 ∧
      premodularDim ℂ
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))) = 2 := by
  have hsym := VecG.sVecCocycle_pairing (k := ℂ)
  have hc : ((Fintype.card (Multiplicative (ZMod 2)) : ℕ) : ℂ) = 2 := by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat]
  have hp := VecG.gaussSum_refl (VecG.sVecCocycle ℂ) hsym 1
  have hm := VecG.gaussSum_refl (VecG.sVecCocycle ℂ) hsym (-1)
  have hb := VecG.hopfValue_refl (VecG.sVecCocycle ℂ) hsym
  have hN := VecG.premodularDim_refl (VecG.sVecCocycle ℂ) hsym
  rw [hc] at hp hm hb hN
  have hpre := VecG.isPremodular_refl (VecG.sVecCocycle ℂ) hsym
  have hd : ribbonScalarDim ℂ
      (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))))
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
        (Multiplicative.ofAdd 1)).out = -1 := by
    rw [VecG.ribbonScalarDim_refl_out, VecG.sVecCocycle_braid]
    simp [VecG.zsign_one]
  refine ⟨(isThreeConformed_iff ℂ _).2 ⟨hpre, Fact.out, ?_, ?_⟩, ⟨hpre, ?_, ?_⟩, hd, hp, hm, ?_,
    hN⟩
  · rw [hp]; exact two_ne_zero
  · rw [hm]; exact two_ne_zero
  · rw [hb]; norm_num
  · rw [hN]; exact two_ne_zero
  · rw [hb]; norm_num

/-- With the trivial abelian 3-cocycle, the graded vector spaces of a finite abelian group `G`
have `a₊ = a₋ = N = |G|` and `b = |G|²`; they are 3-conformed, and 4-conformed, exactly when the
order of `G` is not zero in `k`. -/
theorem conformed_vecG_one (k : Type u) [Field k] (G : Type v) [CommGroup G] [Fintype G] :
    gaussSum k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) 1 = (Fintype.card G : k) ∧
      gaussSum k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) (-1) = (Fintype.card G : k) ∧
      hopfValue k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) = (Fintype.card G : k) ^ 2 ∧
      (IsThreeConformed k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) ↔
        (Fintype.card G : k) ≠ 0) ∧
      (IsFourConformed k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) ↔
        (Fintype.card G : k) ≠ 0) :=
  ⟨VecG.gaussSum_twist_one k G 1, VecG.gaussSum_twist_one k G (-1), VecG.hopfValue_twist_one k G,
    VecG.isThreeConformed_twist_one_iff k G, VecG.isFourConformed_twist_one_iff k G⟩

/-- Over the field with two elements, the graded vector spaces of the group with two elements
with the trivial abelian 3-cocycle are a pre-modular category that is neither 3-conformed nor
4-conformed: `a₊ = a₋ = N = 2 = 0` and `b = 4 = 0`. -/
theorem not_conformed_vecG_charTwo :
    IsPremodular (ZMod 2)
        (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsThreeConformed (ZMod 2)
        (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsFourConformed (ZMod 2)
        (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) := by
  have h0 : ((Fintype.card (Multiplicative (ZMod 2)) : ℕ) : ZMod 2) = 0 := by
    rw [Fintype.card_multiplicative, ZMod.card]
    rfl
  refine ⟨VecG.isPremodular_twist _, fun h => ?_, fun h => ?_⟩
  · exact (VecG.isThreeConformed_twist_one_iff (ZMod 2) (Multiplicative (ZMod 2))).1 h h0
  · exact (VecG.isFourConformed_twist_one_iff (ZMod 2) (Multiplicative (ZMod 2))).1 h h0

end GradedVectorSpaces

end ConformedSanity

end TensorCat
