import Canon.Published2.CoherentPower

/-!
# Tests for homotopy coherent transformations out of a product with a simplicial set

* The value of a transformation at a vertex `(x, k)` is the value at `x` of the transformation that
  the map from `K` takes at `k`.
* The isomorphism is natural in the simplicial set, in the source diagram and in the target diagram.
-/

namespace Published2.CoherentPower.CoherentPowerSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat Simplicial

variable {D : Type} [SmallCategory D]

/-- Value.  The value of a transformation at a vertex `(x, k)` of `F(d) × K` is the value at `x` of
the transformation that its map from `K` takes at `k`. -/
theorem evalAt_pair {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (d : D) (x : F.obj d _⦋0⦌) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (tensorIso F G K).hom ≫
        coherentNat.evalAt d x =
      coherentNat.evalAt (F := F ⊗ (Functor.const D).obj K) d ⟨x, k⟩ :=
  (congrArg (fun f => lift (SSet.const k) (𝟙 _) ≫ f ≫ coherentNat.evalAt d x)
    (MonoidalClosed.uncurry_curry (A := K) _)).trans (lift_const_ofFamily_toParameter_evalAt d x k)

/-- Property.  The map `K × coherentNat (F × K) G ⟶ coherentNat F G` of the isomorphism classifies
the universal family out of `F × K`, with `K` among the parameters. -/
theorem universal_comap_uncurry (F G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (coherentNat.universal F G).comap (MonoidalClosed.uncurry (tensorIso F G K).hom) =
      toParameter (coherentNat.universal _ G) :=
  (congrArg (fun f => (coherentNat.universal F G).comap f)
    (MonoidalClosed.uncurry_curry (A := K) _)).trans (universal_comap_ofFamily _ _)

/-- Property.  The isomorphism is natural in the simplicial set. -/
theorem naturality_space (F G : D ⥤ SSet.{u}) {K L : SSet.{u}} (κ : L ⟶ K) :
    (tensorIso F G K).hom ≫ (MonoidalClosed.pre κ).app (coherentNat F G) =
      coherentNat.precomp (F ◁ (Functor.const D).map κ) G ≫ (tensorIso F G L).hom := by
  refine MonoidalClosed.uncurry_injective (coherentNat.hom_ext_universal ?_)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
    CoherentFamily.comap_comp, CoherentFamily.comap_comp, universal_comap_uncurry,
    universal_comap_uncurry]
  rfl

/-- Property.  The isomorphism is natural in the source diagram. -/
theorem naturality_source {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) (G : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (tensorIso F G K).hom ≫ (ihom K).map (coherentNat.precomp α G) =
      coherentNat.precomp (α ▷ (Functor.const D).obj K) G ≫ (tensorIso F' G K).hom := by
  refine MonoidalClosed.uncurry_injective (coherentNat.hom_ext_universal ?_)
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    CoherentFamily.comap_comp, CoherentFamily.comap_comp, universal_comap_uncurry,
    ← coherentNat.universal_precomp, ← CoherentFamily.precomp_comap, universal_comap_uncurry]
  rfl

/-- Property.  The isomorphism is natural in the target diagram. -/
theorem naturality_target (F : D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') (K : SSet.{u}) :
    (tensorIso F G K).hom ≫ (ihom K).map (coherentNat.postcomp F β) =
      coherentNat.postcomp _ β ≫ (tensorIso F G' K).hom := by
  refine MonoidalClosed.uncurry_injective (coherentNat.hom_ext_universal ?_)
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    CoherentFamily.comap_comp, CoherentFamily.comap_comp, universal_comap_uncurry]
  change ((coherentNat.universal F G).postcomp β).comap _ = _
  rw [← CoherentFamily.postcomp_comap, universal_comap_uncurry]
  rfl

end Published2.CoherentPower.CoherentPowerSanity
