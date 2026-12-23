import Canon.CobordismProgram.TangentialStructure
import Canon.Published2.StructuredBordism.Map

/-!
# Bordisms with a tangential structure and maps of spaces

A tangential structure `θ : X → Gr_d(ℝ^∞)` pulls back along a map `f : Y → X`, and a bordism with the
structure `θ ∘ f` has the structure `θ` too.

## Main definitions

* `Published2.StructuredBordism.baseChange θ f n k`: the map from the bordisms with a
  `θ ∘ f`-structure to those with a `θ`-structure.
-/

open CategoryTheory Bundle HigherBord CobordismProgram

namespace Published2.StructuredBordism

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X))

/-- The map from the bundle of `θ ∘ f` to the bundle of `θ` that is the identity on every fibre is a
bundle map. -/
private theorem isBundleMap_pullback :
    IsBundleMap (F := EuclideanSpace ℝ (Fin d)) (F' := EuclideanSpace ℝ (Fin d))
      (E := TangentialFibre (θ.comp f)) (E' := TangentialFibre θ) fun v => ⟨f v.proj, v.snd⟩ :=
  ⟨continuous_induced_rng.2 ((f.continuous.prodMap continuous_id).comp
    (continuous_induced_dom (f := TangentialFibre.incl))),
    fun y => ⟨f y, .refl ℝ (TangentialFibre θ (f y)), fun _ => rfl⟩⟩

/-- The map from the bordisms with a `θ ∘ f`-structure to the bordisms with a `θ`-structure, for a
tangential structure `θ` on `X` and a continuous map `f : Y → X`.  It is induced by the map of bundles
from the pullback `(θ ∘ f)^*γ_d` to `θ^*γ_d` that is the identity on every fibre.

See more: lurie-classification-tft-cobordism-hypothesis p.46 -/
noncomputable def baseChange (n k : ℕ) :
    PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp f)) n k ⟶
      PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) n k :=
  map (Φ := fun v => ⟨f v.proj, v.snd⟩) (isBundleMap_pullback θ f) n k

end Published2.StructuredBordism
