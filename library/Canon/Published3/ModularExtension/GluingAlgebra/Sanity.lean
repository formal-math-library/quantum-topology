import Canon.Lemmas.Links.TensorCategory.CanonicalAlgebra
import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.ModularExtension.Minimal.DiagonalAlgebra
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Published3.ModularExtension.GluingAlgebra

/-!
# Tests for the gluing algebra

Let `B` be a braided fusion category over `ℂ` and `F : B × B ⥤ P` a monoidal functor.

* For the Deligne product `B ⊠ B` the gluing algebras are the algebras isomorphic to `R 𝟙`, for any
  tensor product functor `B ⊠ B ⥤ B` and any right adjoint `R` of it.
* There is a gluing algebra for every functor `F` to a fusion category that is linear in each
  variable.
* For two braided full embeddings of `B` the gluing algebras are the algebras isomorphic to
  `⨁ ι x* ⊠ ι' x`. They are condensable in the product with one braiding reversed.
* The canonical algebra of `B ⊠ B` that the library defines as a coend is the gluing algebra.
* The gluing algebra lies in the image of `B × B`.
* Its Frobenius–Perron dimension is that of `B`, for every `F`. So it is not the unit object when
  `B` has more than one simple object.
* When `F` is fully faithful on pairs, the gluing algebra is connected: the multiples of the unit
  are the only morphisms from the unit object.
-/

namespace Published3.GluingAlgebraSanity

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.CanonicalAlgebra TensorProduct
open FurtherTheorems
open scoped Obj

universe v' v u' u u₁ u₂ u₃

section RightAdjoint

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B] {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q]
  [MonoidalCategory Q] {D : B × B ⥤ Q} [D.Monoidal]

/-- Characterisation. Let `D` exhibit the Deligne product `B ⊠ B`, let `t : B ⊠ B ⥤ B` be any tensor
product functor and `R` any right adjoint of `t`. The gluing algebras in `B ⊠ B` are the algebras
isomorphic to `R 𝟙`. -/
theorem isGluingAlgebra_iff_rightAdjoint (hD : IsDeligneProduct ℂ D) {t : Q ⥤ B} [t.Monoidal]
    {R : B ⥤ Q} [R.LaxMonoidal] (adj : t ⊣ R) [adj.IsMonoidal] (e : D ⋙ t ≅ tensor B)
    [NatTrans.IsMonoidal e.hom] {A : Q} [MonObj A] :
    IsGluingAlgebra D A ↔ ∃ i : R.obj (𝟙_ B) ≅ A, IsMonHom i.hom := by
  have := hD.isFusion
  have h := IsPairingAlgebra.rightAdjoint hD adj e
  rw [isGluingAlgebra_iff D hD.exists_homEquiv]
  exact ⟨IsPairingAlgebra.exists_iso hD.exists_homEquiv h, fun ⟨i, _⟩ =>
    @IsPairingAlgebra.of_iso B _ _ (reverseBraiding B) Q _ _ D _ _ _ _ _ h i _⟩

end RightAdjoint

/-- Existence. For every monoidal functor to a fusion category that is linear in each variable there
is a gluing algebra. -/
theorem exists_isGluingAlgebra {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] {P : Type u'} [Category.{v} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [IsFusion ℂ P] {F : B × B ⥤ P} [F.Monoidal]
    (hF : IsBilinear F ℂ) : ∃ (A : P) (_ : MonObj A), IsGluingAlgebra F A := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := P)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  let _ : Linear ℂ (DeligneProduct ℂ B B) := matCompletionLinear ℂ _
  have hD : IsDeligneProduct ℂ (DeligneProduct.box ℂ B B) :=
    DeligneProduct.isDeligneProduct_box ℂ B B
  have := hD.isFusion
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ B B)
  obtain ⟨t, _, e, R, _, adj, h1, h2, h3⟩ := IsPairingAlgebra.exists_tensor_adjunction hD
  obtain ⟨G, _, h4, h5, e', h6⟩ :=
    FurtherTheory.RTDefect.exists_monoidal_extension hD hF.isBilinear_pairs
  exact ⟨G.obj (R.obj (𝟙_ B)), inferInstance, inferInstance, _, _, _, _, _, _, _, t, _, e, R, _,
    adj, G, _, e', Iso.refl _, hD, h1, h2, h3, h4, h5, h6, inferInstanceAs (IsMonHom (𝟙 _))⟩

section Canonical

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₂} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P] [IsFusion ℂ P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ] [ι'.Full] [ι'.Faithful]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)]

/-- Example, and characterisation. For braided full embeddings of a braided fusion category `B` in
`N` and `N'`, the gluing algebras in the Deligne product of `N`, with the reversed braiding, and
`N'` are the algebras isomorphic to the canonical algebra `⨁ ι x* ⊠ ι' x`, the sum being over the
simple objects `x` of `B`. -/
theorem isGluingAlgebra_iff_canonicalAlgebra {A : P} [MonObj A] :
    IsGluingAlgebra (pairFunctor ι ι' T) A ↔ ∃ i : canonicalAlgebra ι ι' T ≅ A, IsMonHom i.hom := by
  let _ := CanonicalAlgebra.fintypeSimpleClass B
  have : (RevBraided.toRev ι).Linear ℂ := inferInstanceAs (ι.Linear ℂ)
  have : (RevBraided.toRev ι).Faithful := inferInstanceAs ι.Faithful
  have hF := RelativeProduct.exists_homEquiv_prod (RevBraided.toRev ι) ι' hT.out
  have h : IsGluingAlgebra (pairFunctor ι ι' T) (canonicalAlgebra ι ι' T) :=
    (isGluingAlgebra_iff _ hF _).2 (IsPairingAlgebra.coendObj (E := pairFunctor ι ι' T)
      (fun c : SimpleClass B => (c.out)ᘁ) (isBilinear_pairFunctor ι ι' hT.out)
      (isSplitSemisimple_out ℂ inferInstance)
      (fun g => RelativeProduct.mem_closure_of_isDeligneProduct (RevBraided.toRev ι) ι' hT.out g)
      fun {x x' y y'} a b h => by
        obtain ⟨e, he⟩ := hF x x' y y'
        exact (map_eq_zero_iff_of_tmul e he _ _).1 h)
  exact ⟨fun hA => IsPairingAlgebra.exists_iso hF ((isGluingAlgebra_iff _ hF _).1 h)
    ((isGluingAlgebra_iff _ hF _).1 hA), fun ⟨i, _⟩ => h.of_iso i⟩

/-- Property. The gluing algebra is condensable, that is, commutative, separable and connected, in
the Deligne product of `N`, with the reversed braiding, and `N'`. -/
theorem isCondensable [IsFusion ℂ N] [IsFusion ℂ N'] [BraidedCategory P] [MonoidalLinear ℂ P]
    [Fact (IsProdBraided T)] {A : P} [mA : MonObj A]
    (hA : IsGluingAlgebra (pairFunctor ι ι' T) A) : IsCondensable ℂ A := by
  obtain ⟨i, hi⟩ := (isGluingAlgebra_iff_canonicalAlgebra ι ι' T).1 hA
  have h1 : mA = MonObj.ofIso i := by
    refine MonObj.ext _ _ (?_ : mA.mul = (i.inv ⊗ₘ i.inv) ≫ MonObj.mul ≫ i.hom)
    rw [hi.mul_hom, tensorHom_comp_tensorHom_assoc, i.inv_hom_id, id_tensorHom_id, Category.id_comp]
  subst h1
  exact (canonicalAlgebra.isCondensable ι ι' T).monObjOfIso ℂ i

end Canonical

/-- Value. The canonical algebra of `B` in the Deligne product `B ⊠ B`, which the library defines as
the coend of the objects `x* ⊠ x`, is the gluing algebra. -/
theorem isGluingAlgebra_coend {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] {Q : Type u'} [Category.{v} Q]
    [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    {D : B × B ⥤ Q} [D.Monoidal] (L : Published.TensorCategory.CanonicalAlgebra ℂ D) :
    IsGluingAlgebra D L.X := by
  have hD := L.isDeligneProduct
  let _ := CanonicalAlgebra.fintypeSimpleClass B
  let _ : RigidCategory B := IsMultitensor.rigidCategory ℂ B
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := hD.isFusion
  have := hD.hasFiniteBiproducts
  have hs := isSplitSemisimple_out ℂ (C := B) inferInstance
  let _ := CanonicalAlgebra.monObj D (fun c : SimpleClass B => (c.out)ᘁ) hD.isBilinear hs
  obtain ⟨i, -⟩ := (Published.TensorCategory.CanonicalAlgebra.ofSimples
    (fun c : SimpleClass B => (c.out)ᘁ) hD hs).existsUnique_iso L
  let j : coendObj D (fun c : SimpleClass B => c.out) (fun c => (c.out)ᘁ) ≅ L.X :=
    (Mon.forget Q).mapIso i
  have h := (isGluingAlgebra_iff D hD.exists_homEquiv _).2 (IsPairingAlgebra.coendObj (E := D)
    (fun c : SimpleClass B => (c.out)ᘁ) hD.isBilinear hs
    (fun g => RelativeProduct.mem_closure_of_isDeligneProduct (𝟭 B) (𝟭 B) hD g)
    fun {x x' y y'} a b h => by
      obtain ⟨e, he⟩ := hD.exists_homEquiv x x' y y'
      exact (map_eq_zero_iff_of_tmul e he _ _).1 h)
  have : IsMonHom j.hom := inferInstanceAs (IsMonHom i.hom.hom)
  exact h.of_iso j

/-- Property. The gluing algebra lies in the image of `B × B`: an object with at most one morphism
from every value of `F` has at most one morphism from the gluing algebra. -/
theorem subsingleton_hom {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {P : Type u'} [Category.{v'} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] {F : B × B ⥤ P} [F.Monoidal] {A : P} [MonObj A]
    (hA : IsGluingAlgebra F A) {Z : P}
    (hZ : ∀ p, Subsingleton (F.obj p ⟶ Z)) : Subsingleton (A ⟶ Z) := by
  obtain ⟨-, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', i, hD, -, -, -, _, -⟩ := hA
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨s⟩⟩ := hD.exists_biproduct (R.obj (𝟙_ B))
  refine ⟨fun f g => ?_⟩
  rw [← cancel_epi i.hom, ← cancel_epi (G.map s.hom)]
  refine (isBilimitOfPreserves G hb).isColimit.hom_ext fun j => ?_
  rw [← cancel_epi (e'.inv.app (X j.as, Y j.as))]
  exact (hZ _).elim _ _

/-- Value. The Frobenius–Perron dimension of the gluing algebra is that of `B`. -/
theorem FPdim_eq {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion ℂ B] {P : Type u'} [Category.{v'} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] [IsFusion ℂ P] {F : B × B ⥤ P} [F.Monoidal] {A : P}
    [MonObj A] (hA : IsGluingAlgebra F A) : FPdim A = FPdimCat ℂ B := by
  classical
  obtain ⟨-, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', i, hD, _, _, _, _, _, _⟩ := hA
  let _ := CanonicalAlgebra.fintypeSimpleClass B
  let _ : RigidCategory B := IsMultitensor.rigidCategory ℂ B
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := hD.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Q)
  have := hD.hasFiniteBiproducts
  let _ := IsLocallyFinite.toAbelian ℂ Q
  let _ := IsLocallyFinite.toAbelian ℂ P
  have := preservesFiniteLimits_of_isSemisimple ℂ G
  have := preservesFiniteColimits_of_isSemisimple ℂ G
  rw [← FrobeniusPerron.FPdim_eq_of_iso i, FrobeniusPerron.FPdim_map_obj ℂ ℂ G]
  obtain ⟨j, -⟩ := IsPairingAlgebra.exists_iso_coendObj (E := D)
    (fun c : SimpleClass B => (c.out)ᘁ) hD.isBilinear (isSplitSemisimple_out ℂ inferInstance)
    (fun g => RelativeProduct.mem_closure_of_isDeligneProduct (𝟭 B) (𝟭 B) hD g)
    (fun f _ => IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite ℂ f)
    (IsPairingAlgebra.rightAdjoint hD adj e)
  let n := Fintype.equivFin (SimpleClass B)
  let S : Fin (Fintype.card (SimpleClass B)) → Q := fun i =>
    summand D (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ) (n.symm i)
  let φ : ⨁ S ≅ coendObj D (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ) :=
    biproduct.whiskerEquiv n.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso (φ ≪≫ j)]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [FPdimCat, finsum_eq_sum_of_fintype, ← n.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (hD.FPdim_map_prod _ _).trans (Eq.trans (congrArg (· * _) ?_) (sq _).symm)
  exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (n.symm i).out _

/-- Example. The unit object is not the gluing algebra when `B` has a simple object that is not
isomorphic to its unit object. -/
theorem not_isGluingAlgebra_unit {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {P : Type u'} [Category.{v'} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [IsFusion ℂ P] {F : B × B ⥤ P} [F.Monoidal]
    {x : B} [Simple x] (hx : IsEmpty (x ≅ 𝟙_ B)) : ¬ IsGluingAlgebra F (𝟙_ P) := by
  classical
  intro h
  have := h.1
  let _ := CanonicalAlgebra.fintypeSimpleClass B
  have : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
  have h1 (a : SimpleClass B) : 1 ≤ FPdim a.out ^ 2 :=
    one_le_pow₀ (FrobeniusPerron.one_le_FPdim ℂ a.out (Simple.not_isZero _))
  have h2 := FPdim_eq h
  have h3 : SimpleClass.mk x ≠ SimpleClass.mk (𝟙_ B) := fun h =>
    hx.false ((SimpleClass.mk_eq_mk_iff _ _).1 h).some
  have h4 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ {SimpleClass.mk x, SimpleClass.mk (𝟙_ B)})
    fun a _ _ => zero_le_one.trans (h1 a)
  rw [FrobeniusPerron.FPdim_unit ℂ, FPdimCat, finsum_eq_sum_of_fintype] at h2
  rw [Finset.sum_pair h3, ← h2] at h4
  linarith [h1 (SimpleClass.mk x), h1 (SimpleClass.mk (𝟙_ B))]

/-- Property. When `F` is fully faithful on pairs, the gluing algebra is connected: the morphisms
from the unit object to it are the multiples of its unit, and this is not zero. -/
theorem finrank_unit_hom {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {P : Type u'} [Category.{v} P]
    [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [IsFusion ℂ P] {F : B × B ⥤ P} [F.Monoidal]
    (hF : ∀ X X' Y Y' : B, ∃ e : ((X ⟶ X') ⊗[ℂ] (Y ⟶ Y')) ≃ₗ[ℂ] (F.obj (X, Y) ⟶ F.obj (X', Y')),
      ∀ f g, e (f ⊗ₜ g) = F.map (Prod.mkHom f g)) {A : P} [MonObj A] (hA : IsGluingAlgebra F A) :
    Module.finrank ℂ (𝟙_ P ⟶ A) = 1 := by
  have := hA.1
  have hB : Function.Bijective (algebraMap ℂ (End (𝟙_ B))) := IsFusion.unit_end
  obtain ⟨φ, h1, h2, -⟩ := (isGluingAlgebra_iff F hF A).1 hA
  have h3 (c : ℂ) : φ _ _ (c • (λ_ (𝟙_ B)).hom) = c • φ _ _ (λ_ (𝟙_ B)).hom := by
    have h4 := h1 (c • 𝟙 (𝟙_ B)) (𝟙 (𝟙_ B)) (λ_ (𝟙_ B)).hom
    obtain ⟨e, he⟩ := hF (𝟙_ B) (𝟙_ B) (𝟙_ B) (𝟙_ B)
    have h5 : (c • 𝟙 (𝟙_ B)) ⊗ₘ 𝟙 (𝟙_ B) = c • 𝟙 (𝟙_ B ⊗ 𝟙_ B) := by
      have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
      have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
      simp
    rw [← he, ← smul_tmul', map_smul, he, h5, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp] at h4
    exact h4.trans (congrArg (c • ·) ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)))
  refine finrank_eq_one_iff'.2 ⟨MonObj.one, fun h4 => ?_, fun g => ?_⟩
  · have h5 : φ _ _ (λ_ (𝟙_ B)).hom = 0 := by
      rw [← cancel_epi (Functor.LaxMonoidal.ε F), h2, h4, comp_zero]
    have h6 := (φ _ _).injective ((h3 0).trans ((zero_smul ℂ _).trans h5.symm))
    have h7 : 𝟙 (𝟙_ B) = 0 := by
      rw [← cancel_epi (λ_ (𝟙_ B)).hom, Category.comp_id, comp_zero, ← h6, zero_smul]
    exact one_ne_zero (hB.1 ((map_one _).trans (h7.trans (map_zero _).symm)))
  · obtain ⟨c, hc⟩ := hB.2 ((λ_ (𝟙_ B)).inv ≫ (φ _ _).symm (Functor.OplaxMonoidal.η F ≫ g))
    refine ⟨c, ?_⟩
    have h4 : (φ _ _).symm (Functor.OplaxMonoidal.η F ≫ g) = c • (λ_ (𝟙_ B)).hom := by
      rw [← cancel_epi (λ_ (𝟙_ B)).inv, ← hc, Linear.comp_smul, Iso.inv_hom_id]
      rfl
    have h5 : Functor.OplaxMonoidal.η F ≫ g = c • φ _ _ (λ_ (𝟙_ B)).hom := by
      rw [← h3, ← h4, Equiv.apply_symm_apply]
    rw [← cancel_epi (Functor.OplaxMonoidal.η F), h5, ← h2, Linear.comp_smul]
    simp

end Published3.GluingAlgebraSanity
