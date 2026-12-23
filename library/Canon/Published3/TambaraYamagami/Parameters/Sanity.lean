import Canon.Published3.TambaraYamagami.Parameters
import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.TambaraYamagami.FusionRing

/-!
# Tests of the parameters of a categorification of a Tambara–Yamagami fusion ring

Over an algebraically closed field:

* the category `TY(G, χ, τ)` is the category of a categorification with the parameters `(χ, τ)`;
* every categorification has parameters;
* two categorifications are equivalent exactly when their parameters are equal.

So the parameters classify the categorifications up to equivalence.
-/

namespace Published3.TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY FusionRing isFusion realization)

universe w x v u

attribute [local instance] isFusion

variable {k : Type w} [Field k] {G : Type x} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Example. The category `TY(G, χ, τ)` is the category of a categorification with the parameters
`(χ, τ)`. -/
theorem exists_categorification [IsAlgClosed k] (d : Datum k G) :
    ∃ 𝒞 : Categorification.{w, x, max w x, x + 1} k (FusionRing G),
      𝒞.carrier = (TY d).1 ∧ HasParameters 𝒞 d := by
  obtain ⟨i, hi, hs⟩ := (realization d).exists_ringEquiv (FusionRing G).basis (Iso.refl _)
    (_root_.TambaraYamagami.realization_generates d) (_root_.TambaraYamagami.FusionRing.repr_mul G)
    (_root_.TambaraYamagami.FusionRing.some_one G)
  let 𝒞 : Categorification.{w, x, max w x, x + 1} k (FusionRing G) :=
    { carrier := (TY d).1
      isMultifusion := (isFusion d).toIsMultifusion
      iso := i
      map_basis := hs }
  exact ⟨𝒞, rfl, 𝟭 (TY d).1, inferInstance, IsTensorFunctor.id k (TY d).1, inferInstance,
    fun s => (hi s).symm⟩

/-- Property. Every categorification has parameters. -/
theorem exists_hasParameters [IsAlgClosed k] (𝒞 : Categorification.{w, x, v, u} k (FusionRing G)) :
    ∃ d, HasParameters 𝒞 d := by
  have := 𝒞.isMultifusion
  have := IsLocallyFinite.hasFiniteBiproducts k 𝒞.carrier
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := 𝒞.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := 𝒞.carrier)
  obtain ⟨R, ε, hu, hg, hR⟩ := FSymbol.Realization.exists_of_ringEquiv (k := k)
    (FusionRing G).basis 𝒞.iso 𝒞.map_basis (_root_.TambaraYamagami.FusionRing.repr_mul G) (some 1)
    (_root_.TambaraYamagami.FusionRing.some_one G)
  obtain ⟨χ, τ, g, hsymm, hinj, hτ, -, hgauge, hunit⟩ :=
    _root_.TambaraYamagami.exists_gauge_eq_fSymbol R.fSymbol_supported R.fSymbol_pentagon
      R.fSymbol_isInverse
  let d : Datum k G :=
    { χ := χ
      symm := hsymm
      nondegenerate := fun a ha => hinj (MonoidHom.ext fun b => by rw [ha, map_one]; rfl)
      τ := τ
      tau_sq := by rw [mul_comm, hτ] }
  obtain ⟨F, hM, hA, hL, hE, hF⟩ := FSymbol.exists_monoidal_equivalence (realization d) (R.rescale g)
    ((_root_.TambaraYamagami.realization_fSymbol d).trans (hgauge.symm.trans (R.rescale_fSymbol g).symm))
    (_root_.TambaraYamagami.realization_isUnital d)
    (FSymbol.Realization.IsUnital.rescale R hu (hunit (R.fSymbol_normalized hu)))
    (_root_.TambaraYamagami.realization_generates d) hg
  exact ⟨d, F, hM, IsTensorFunctor.of_isEquivalence F, hE, fun s =>
    (GrothendieckRing.mk_eq_of_iso (hF s).some).trans (hR s)⟩

/-- Property. Equivalent categorifications have the same parameters. -/
theorem HasParameters.eq_of_isEquivalent {𝒞 𝒟 : Categorification.{w, x, v, u} k (FusionRing G)}
    {d d' : Datum k G} (h : HasParameters 𝒞 d) (h' : HasParameters 𝒟 d') (he : 𝒞.IsEquivalent 𝒟) :
    d' = d := by
  obtain ⟨F, _, hF, _, hi⟩ := h
  obtain ⟨F', _, hF', _, hi'⟩ := h'
  obtain ⟨K, _, _, hK, hKi⟩ := he
  let e := F'.asEquivalence
  let _ : e.functor.Monoidal := ‹F'.Monoidal›
  have : e.functor.Additive := hF'.additive
  have : e.functor.Linear k := hF'.linear
  let _ := e.inverseMonoidal
  have := hF.linear
  have := hK.linear
  have := 𝒟.isMultifusion
  have hiso (s : Option G) :
      Nonempty (((F ⋙ K) ⋙ e.inverse).obj (simpleObj d s) ≅ simpleObj d' s) := by
    have : Simple ((F ⋙ K).obj (simpleObj d s)) := simple_obj _ _
    have : Simple (F'.obj (simpleObj d' s)) := simple_obj _ _
    have hmk : GrothendieckRing.mk ((F ⋙ K).obj (simpleObj d s)) =
        GrothendieckRing.mk (F'.obj (simpleObj d' s)) := by
      rw [hi', Functor.comp_obj, ← GrothendieckRing.map_mk, hi]
      exact DFunLike.congr_fun hKi _
    obtain ⟨j⟩ := GrothendieckRing.nonempty_iso_of_mk_eq_of_simple (k := k) hmk
    exact ⟨e.inverse.mapIso j ≪≫ (e.unitIso.app _).symm⟩
  obtain ⟨hχ, hτ⟩ := _root_.TambaraYamagami.invariants_eq_of_realizations (realization d)
    (realization d') (_root_.TambaraYamagami.realization_isUnital d)
    (_root_.TambaraYamagami.realization_isUnital d') (χ := fun a b => d.χ a b)
    (χ' := fun a b => d'.χ a b) (by simp) (by simp) (_root_.TambaraYamagami.realization_fSymbol d)
    (_root_.TambaraYamagami.realization_fSymbol d') ((F ⋙ K) ⋙ e.inverse) id
    (fun a => hiso (some a)) (hiso none)
  obtain ⟨χ, _, _, τ, _⟩ := d
  obtain ⟨χ', _, _, τ', _⟩ := d'
  obtain rfl : χ' = χ := MonoidHom.ext fun a => MonoidHom.ext fun b => hχ a b
  obtain rfl : τ' = τ := hτ
  rfl

/-- Property. Categorifications with the same parameters are equivalent. -/
theorem HasParameters.isEquivalent {𝒞 𝒟 : Categorification.{w, x, v, u} k (FusionRing G)}
    {d : Datum k G} (h : HasParameters 𝒞 d) (h' : HasParameters 𝒟 d) : 𝒞.IsEquivalent 𝒟 := by
  obtain ⟨F, _, hF, _, hi⟩ := h
  obtain ⟨F', _, hF', _, hi'⟩ := h'
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := ‹F.Monoidal›
  have : e.functor.Additive := hF.additive
  have : e.functor.Linear k := hF.linear
  let _ := e.inverseMonoidal
  refine ⟨e.inverse ⋙ F', inferInstance, inferInstance,
    (IsTensorFunctor.of_isEquivalence e.inverse).comp hF', ?_⟩
  refine RingHom.coe_addMonoidHom_injective (AddMonoidHom.toIntLinearMap_injective ?_)
  refine (FusionRing G).basis.ext fun s => ?_
  change GrothendieckRing.map (e.inverse ⋙ F') (𝒞.iso _) = 𝒟.iso _
  rw [← hi, GrothendieckRing.map_mk, ← hi']
  exact GrothendieckRing.mk_eq_of_iso (F'.mapIso (e.unitIso.app _).symm)

end Published3.TambaraYamagami
