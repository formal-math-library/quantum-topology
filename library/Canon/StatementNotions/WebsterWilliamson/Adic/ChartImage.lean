import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Continuous
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialQuotients
import Canon.StatementNotions.WebsterWilliamson.Restriction

/-!
# Direct images from a chart to an affine scheme

Let an affine scheme with a smooth map to a quotient stack be a closed subscheme of an affine scheme
`M`. The sheaves on the stack have inverse images on the subscheme, and these have direct images on
`M`.

## Main definitions

* `WebsterWilliamson.QuotientStack.affineStack k B`: the spectrum of the algebra `B`, as a quotient
  stack.
* `WebsterWilliamson.QuotientStack.chartFibre F hx`: the part of a smooth scheme over the spectrum
  of `B` that lies over the spectrum of `B ⧸ I`, as a smooth scheme over a quotient stack.
* `WebsterWilliamson.Weil.chartImage F hx R`: the direct image on the spectrum of `B` of the inverse
  image on the spectrum of `B ⧸ I`, for Weil sheaves of `R`-modules.
* `WebsterWilliamson.Adic.chartImage F E hx`: the same for `ℓ`-adic systems.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

open LisseEtale

/-- The spectrum of an algebra, as the quotient by the trivial group. -/
def affineStack (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k B] : QuotientStack k :=
  WebsterWilliamson.spaceStack
    { obj A := B →ₐ[k] A
      map f := ↾f.hom.comp }

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B]

namespace LisseEtale

variable (I : Ideal B) (q : LisseEtale (affineStack k B) F)

/-- The map of functions from the spectrum of `B` to a scheme over it. -/
def ofAffine : B →ₐ[k] q.ring := q.point

/-- The equations for the part of a scheme over the spectrum of `B` that lies over the spectrum of
`B ⧸ I`. -/
def ideal : Ideal q.ring := I.map q.ofAffine

/-- The map of functions from the spectrum of `B ⧸ I` to the part of a scheme over it. -/
def overQuotient : B ⧸ I →ₐ[k] q.ring ⧸ q.ideal I :=
  Ideal.quotientMapₐ _ q.ofAffine Ideal.le_comap_map

variable {q} {p : LisseEtale (affineStack k B) F} (f : p ⟶ q)

theorem algHom_comp_ofAffine : f.algHom.comp q.ofAffine = p.ofAffine :=
  f.translation_smul.symm

theorem map_ideal : (q.ideal I).map f.algHom = p.ideal I := by
  rw [ideal, ideal, Ideal.map_mapₐ, algHom_comp_ofAffine]

end LisseEtale

variable {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

include hx in
theorem isSmooth_overQuotient (q : LisseEtale (affineStack k B) F) :
    IsSmooth (mapPoint (q.overQuotient I) x) := by
  intro D _ _ J hJ y f g h
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx D J hJ y (f.comp (q.overQuotient I)) g (by rwa [mapPoint_comp])
  let f' := f.comp (Ideal.Quotient.mkₐ k (q.ideal I))
  obtain ⟨f₁, _, h₄, _, (h₅ : f₁.comp q.ofAffine = f₀.comp π)⟩ :=
    q.isSmooth D J hJ (f₀.comp π :) f' ⟨⟩ (show f'.comp q.ofAffine = _ from
      (congrArg (AlgHom.comp · π) h₁).symm)
  have h₆ (a) (ha : a ∈ q.ideal I) : f₁ a = 0 := by
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker f₁)).2 (fun b hb ↦ ?_) ha
    exact congr($h₅ b).trans ((congrArg f₀ (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans
      (map_zero f₀))
  refine ⟨Ideal.Quotient.liftₐ _ f₁ h₆, g', Ideal.Quotient.algHom_ext _ h₄, h₂, ?_⟩
  rw [← h₃, ← mapPoint_comp]
  exact congrArg (g' • mapPoint · x) (Ideal.Quotient.algHom_ext _ h₅)

variable (F) in
/-- Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. The part of a smooth
scheme over the spectrum of `B` that lies over the spectrum of `B ⧸ I` is a smooth scheme over the
stack. -/
def chartFibre : LisseEtale (affineStack k B) F ⥤ LisseEtale S F where
  obj q := ⟨⟨.of k (q.ring ⧸ q.ideal I), (Ideal.Quotient.mkₐ k _).comp q.structureMap,
    mapPoint (q.overQuotient I) x⟩,
    .comp (.of_surjective _ Ideal.Quotient.mk_surjective) q.finiteType, isSmooth_overQuotient hx q⟩
  map f := .mk (Ideal.quotientMapₐ _ f.algHom (Ideal.map_le_iff_le_comap.1 (map_ideal I f).le))
    (AlgHom.ext fun c ↦ congrArg (Ideal.Quotient.mk _) congr($f.comp_structureMap c)) 1 (by
      refine (one_smul _ _).trans (Eq.trans ?_ (mapPoint_comp _ _ x))
      exact congrArg (mapPoint · x) (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun b ↦
        congrArg (Ideal.Quotient.mk _) congr($((algHom_comp_ofAffine f).symm) b))))
  map_id q := Hom.ext (Ideal.Quotient.algHom_ext _ rfl) rfl
  map_comp f g := Hom.ext (Ideal.Quotient.algHom_ext _ rfl)
    ((mul_one _).trans (map_one (mapGroup (S := S) _))).symm

theorem isEtale_chartFibre_map {p q : LisseEtale (affineStack k B) F} {f : p ⟶ q}
    (hf : IsEtale f) : IsEtale ((chartFibre F hx).map f) :=
  etale_quotientMap hf (map_ideal I f)

theorem isBaseChange_chartFibre_map {p q r s : LisseEtale (affineStack k B) F} {h' : s ⟶ p}
    {f' : s ⟶ q} {f : p ⟶ r} {h : q ⟶ r} (H : IsBaseChange h' f' f h) :
    IsBaseChange ((chartFibre F hx).map h') ((chartFibre F hx).map f') ((chartFibre F hx).map f)
      ((chartFibre F hx).map h) := by
  refine ⟨by rw [← Functor.map_comp, ← Functor.map_comp, H.1], fun C _ _ a b hab ↦ ?_⟩
  let π (p : LisseEtale (affineStack k B) F) := Ideal.Quotient.mkₐ k (p.ideal I)
  obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := H.2 C (AlgHom.comp a (π p)) (AlgHom.comp b (π q))
    (congrArg (AlgHom.comp · (π r)) hab)
  have h₀ (y : s.ring) (hy : y ∈ s.ideal I) : c y = 0 := by
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker c)).2 (fun z hz ↦ ?_)
      ((map_ideal I h').symm.le hy)
    refine congr($hc₁ z).trans ((congrArg a (Ideal.Quotient.eq_zero_iff_mem.2 hz)).trans ?_)
    exact map_zero a
  refine ⟨Ideal.Quotient.liftₐ _ c h₀, ⟨Ideal.Quotient.algHom_ext _ hc₁,
    Ideal.Quotient.algHom_ext _ hc₂⟩, fun d ⟨hd₁, hd₂⟩ ↦ Ideal.Quotient.algHom_ext _ ?_⟩
  exact hc _ ⟨congrArg (AlgHom.comp · (π p)) hd₁, congrArg (AlgHom.comp · (π q)) hd₂⟩

theorem coverPreserving_chartFibre : CoverPreserving (lisseEtaleTopology (affineStack k B) F)
    (lisseEtaleTopology S F) (chartFibre F hx) where
  cover_preserve {p R} hR P := by
    obtain ⟨q, f, hf, hf', Q, hQ⟩ := hR (P.comap (Ideal.Quotient.mk (p.ideal I)))
    have h : q.ideal I ≤ Q.asIdeal := by
      refine (map_ideal I f).symm.le.trans (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
      refine (congrArg (a ∈ ·.asIdeal) hQ).mpr (Ideal.mem_comap.2 ?_)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem _
    obtain ⟨Q', rfl⟩ := exists_comap_quotientMk_eq h
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ hf, isEtale_chartFibre_map hx hf', Q',
      PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective hQ⟩

instance : (chartFibre F hx).IsContinuous (lisseEtaleTopology (affineStack k B) F)
    (lisseEtaleTopology S F) :=
  isContinuous_of_isBaseChange (coverPreserving_chartFibre hx) (isBaseChange_chartFibre_map hx)

end QuotientStack

open QuotientStack LisseEtale

namespace Weil

variable {k : Type} [Field k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (R : Type) [CommRing R]

/-- The direct image on the spectrum of `B` of the inverse image on the spectrum of `B ⧸ I`, for
sheaves on the lisse-étale site. -/
abbrev sheafChartImage : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology (affineStack k B) F) (ModuleCat.{0} R) :=
  (chartFibre F hx).sheafPushforwardContinuous _ _ _

instance : (sheafChartImage F hx R).Additive where

/-- The functor commutes with the inverse image under an automorphism of `F`. -/
def chartImageConj (σ : F ≃ₐ[k] F) :
    sheafChartImage F hx R ⋙ (conj σ).sheafPushforwardContinuous _ _ _ ≅
      (conj σ).sheafPushforwardContinuous _ _ (lisseEtaleTopology S F) ⋙ sheafChartImage F hx R :=
  have := Functor.isContinuous_comp (conj σ) (chartFibre F hx)
    (lisseEtaleTopology (affineStack k B) F) (lisseEtaleTopology (affineStack k B) F)
      (lisseEtaleTopology S F)
  (conj σ).sheafPushforwardContinuousComp (chartFibre F hx) _ _ _ _ ≪≫
    ((chartFibre F hx).sheafPushforwardContinuousComp (conj σ) _ _ _ _).symm

/-- Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. The value of this
functor at a Weil sheaf on the stack is the direct image on the spectrum of `B` of the inverse image
under `x`. -/
def chartImage [Fintype k] [Algebra.IsAlgebraic k F] :
    WeilSystem S F R ⥤ WeilSystem (affineStack k B) F R :=
  mapSystem (sheafChartImage F hx R) (chartImageConj F hx R _)

end Weil

namespace Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. The value of this
functor at an `ℓ`-adic system on the stack is the direct image on the spectrum of `B` of the inverse
image under `x`. -/
def chartImage : ModuleSystem S F E ⥤ ModuleSystem (affineStack k B) F E :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Weil.chartImage F hx _)
    fun V m ↦ (Weil.sheafChartImage F hx _).nsmul_id_obj_eq_zero (V.property m)

instance : (chartImage F E hx).Additive where

end Adic

end WebsterWilliamson
