import Canon.Lemmas.TensorCat.SymplecticLevel.InfiniteRank
import Canon.Lemmas.TensorCat.SymplecticLevel.InfiniteSqrt
import Canon.TensorCat.HigherCentralCharge.Statements

/-!
# The torsion of the super Witt group has infinite rank: proof

The completely anisotropic s-simple categories of finite order generate a subgroup of infinite
rank of the super Witt group.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

-- the field of algebraic numbers gets the `CharZero` instance with which the statements are read
attribute [local instance 1100] SubsemiringClass.instCharZero

section Torsion

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- Completely anisotropic s-simple categories generate an infinite-rank torsion subgroup of the
super Witt group.

Route: as in the published proof (Ng, Rowell, Wang, Zhang, Higher central charges and Witt groups,
§§6 and 7), signature characters separate infinitely many classes of order two, here of the even
parts of symplectic categories at equal rank and level `18 m + 3` with `36 m + 7` prime
(`TensorCat.SymplecticLevel.exists_selfReverse_family`, for the theorem on the groups `G_z`).  As
there, Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_eq_mod`) gives the primes.  Their
anisotropic representatives give slightly degenerate anisotropic categories equivalent to their
reverses (`TensorCat.SymplecticLevel.exists_anisotropic_selfReverse_family`).  The characters are
defined on the super Witt group and trivial on pointed categories
(`TensorCat.SymplecticLevel.exists_hom_superWittGroup_sqrtSign`), which stands for the proposition
on the intersection with the pointed classes.

Departure: the source splits the super Witt group by Proposition 5.18 of Davydov, Nikshych and
Ostrik and divides by the pointed classes and by the kernel of the map from the Witt group.  Here
each such category on which a character trivial on pointed categories is `-1` has an s-simple factor
of order two with the same property (`TensorCat.SuperSubcategory.exists_sSimple_factor`).  So these
factors generate an infinite group of exponent two
(`TensorCat.SymplecticLevel.exists_independent_of_involutions`), which contains an independent
sequence (`TensorCat.exists_independent_seq`). -/
theorem infiniteRank_closure_torsion_anisotropic_sSimple_proved :
    ∃ x : ℕ → SuperWittGroup.{0, 0} ℂ,
      (∀ i, x i ∈ Subgroup.closure
        {y | ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion ℂ D)
          (e : (SuperVec ℂ).1 ⥤ D) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ)
          (_ : e.Full) (_ : e.Faithful) (h : e.essImage = mugerCenter D),
          IsSlightlyDegenerate ℂ D ∧ IsCompletelyAnisotropic ℂ D ∧ IsSSimple ℂ e ∧
            IsOfFinOrder y ∧ superWittClass ℂ e h = y}) ∧
      (∀ i, x i ≠ 1) ∧
      ∀ (n : ℕ) (m : Fin n → ℤ), (List.ofFn fun i : Fin n => x i ^ m i).prod = 1 →
        ∀ i : Fin n, x i ^ m i = 1 := by
  obtain ⟨x, hx, hx1, hind⟩ := SymplecticLevel.exists_independent_of_involutions
    {y | ∃ (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion ℂ D)
      (e : (SuperVec ℂ).1 ⥤ D) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ)
      (_ : e.Full) (_ : e.Faithful) (h : e.essImage = mugerCenter D),
      IsSlightlyDegenerate ℂ D ∧ IsCompletelyAnisotropic ℂ D ∧ IsSSimple ℂ e ∧
        y ^ 2 = 1 ∧ superWittClass ℂ e h = y}
    (fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, _⟩ => h2)
    (fun χ hχ D hA hrev hD => by
      obtain ⟨E, _, _, _, _, _, _, f, _, _, _, _, _, h, hS, hAE, hs, h2, hE⟩ :=
        SuperSubcategory.exists_sSimple_factor χ hχ D.emb
          (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D) hA hrev hD
      exact ⟨_, ⟨E, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, f, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, h, hS, hAE, hs,
        h2, rfl⟩, hE⟩)
  refine ⟨x, fun i => Subgroup.closure_mono ?_ (hx i), hx1, hind⟩
  rintro y ⟨D, _, _, _, _, _, _, e, _, _, _, _, _, h, hS, hA, hs, h2, he⟩
  exact ⟨D, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, e, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, h, hS, hA, hs,
    isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h2⟩, he⟩

end Torsion

end TensorCat
