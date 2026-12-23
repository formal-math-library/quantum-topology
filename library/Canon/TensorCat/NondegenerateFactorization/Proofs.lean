/-
Proof of Müger's factorization theorem for braided fusion categories.
-/
import Canon.TensorCat.NondegenerateFactorization.Statements
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.Subcategory

/-!
# A non-degenerate fusion subcategory splits off its centralizer: proof

The theorem is assembled from three results about a braided fusion category `C` with split
simple objects and a fusion subcategory `K`:

* `TensorCat.isNondegenerate_fullSubcategory_iff_isUnit_det`: `K` is non-degenerate if and only
  if the matrix of the normalised loops coloured by the simple objects of `K`, computed in `C`
  with any two-sided duals, is invertible;
* `TensorCat.isDeligneProduct_tensor_centralizer_of_encircle`: in that case the tensor product
  exhibits `C` as the Deligne product of `K` and its centralizer, and the simple objects of `C`
  are the products of a simple object of `K` and a simple object of the centralizer;
* `TensorCat.isNondegenerate_iff_isNondegenerate_centralizer`: along this bijection the matrix
  `S̃` of `C` is the Kronecker product of those of `K` and of the centralizer.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- Let `K` be a non-degenerate fusion subcategory of a braided fusion category `C` over an
algebraically closed field of characteristic zero. Then the tensor product exhibits `C` as the
Deligne product of `K` and its centralizer, compatibly with the braidings, and `C` is
non-degenerate if and only if the centralizer of `K` is.

Route: the first step of the source, that a non-degenerate `K` meets its centralizer only in the
multiples of the unit object (from Theorem 3.4), is the first clause of
`Pivotal.exists_iso_tensor_of_isUnit_det_encircle`, two equal rows of the matrix `S̃` of `K`; Lemma
2.12, that the tensor product is then fully faithful on `K ⊠ K′`, is
`CategoryTheory.exists_homEquiv_tensor_of_objectProperty`; the two are assembled, with the
generation below, in `TensorCat.isDeligneProduct_tensor_centralizer_of_encircle`; that the functor
is braided is `TensorCat.isProdBraided_tensor_centralizer`. Departure: that `K` and `K′` generate
`C`, and clause (ii), are not obtained from the double centralizer theorem (Theorem 3.10 (ii) and
Corollary 3.11), whose proof rests on the non-vanishing of the dimensions. Generation is the second
clause of `Pivotal.exists_iso_tensor_of_isUnit_det_encircle`: by the Verlinde-type formula
`Pivotal.sum_normalized_encircle_mul_eq_zero` and the killing identity
`Pivotal.sum_smul_encircle_whiskerRight_comp_monodromy_of_finset`, if no simple constituent of
`Y ⊗ Z` with `Y` in `K` centralized `K`, a non-zero vector would be annihilated by the matrix `S̃`
of `K`. Clause (ii) is `TensorCat.isNondegenerate_iff_isNondegenerate_centralizer`: the matrix `S̃`
of `C` is the Kronecker product of those of `K` and `K′`. The passage between the notion of
non-degeneracy and the loops is `TensorCat.isNondegenerate_fullSubcategory_iff_isUnit_det`.
Algebraic closedness enters only through Schur's lemma, and the characteristic is not used. -/
theorem isDeligneProduct_tensor_centralizer_of_isNondegenerate_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (K : ObjectProperty C) [IsFusionSubcategory k K]
    (hK : IsNondegenerate k K.FullSubcategory) :
    (IsDeligneProduct k ((K.ι.prod (centralizer K).ι) ⋙ tensor C) ∧
        IsProdBraided ((K.ι.prod (centralizer K).ι) ⋙ tensor C)) ∧
      (IsNondegenerate k C ↔ IsNondegenerate k (centralizer K).FullSubcategory) := by
  classical
  have : IsThickMonoidal K := IsFusionSubcategory.isThickMonoidal k K
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  -- two-sided duals of the representatives of the simple classes, and the scalars of the loops
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  let Kf : Finset (SimpleClass C) := Finset.univ.filter fun a => K a.out
  have hKf : ∀ a, a ∈ Kf ↔ K a.out := fun a => by simp [Kf]
  obtain ⟨hT, φ, hφ⟩ := isDeligneProduct_tensor_centralizer_of_encircle k hsplit K Kf hKf X' m
    hm dR hdR ((isNondegenerate_fullSubcategory_iff_isUnit_det k K X' m hm dR hdR Kf hKf).mp hK)
  exact ⟨⟨hT, isProdBraided_tensor_centralizer K⟩,
    isNondegenerate_iff_isNondegenerate_centralizer k K hK φ hφ⟩

end TensorCat
