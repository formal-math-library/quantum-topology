/-
The vacuum of the Levin–Wen model with a gapped boundary.
-/
import Canon.Lemmas.TensorCat.FusionRules
import Canon.StringNet.GappedBoundary.Model

/-!
# The vacuum of the Levin–Wen model with a gapped boundary

The string-net configuration without strings has the unit object on every edge in the bulk, one
simple object of the module category on every edge of the boundary, and the unit constraints at the
vertices.

## Main definitions

* `Published3.boundaryVacuum k C L m`: this state, with the simple object `m` on the boundary.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat StringNet
open scoped TensorProduct

universe w v u v₂ u₂

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The unit constraint as the spin of a bulk vertex whose three edges carry an object `u` that is
identified with the unit object by `i`. -/
def unitSpin {u : C} (i : u ≅ 𝟙_ C) : ∀ split : Bool, bulkSpin k split u u u
  | true => i.hom ≫ (λ_ (𝟙_ C)).inv ≫ (i.inv ⊗ₘ i.inv)
  | false => (i.hom ⊗ₘ i.hom) ≫ (λ_ (𝟙_ C)).hom ≫ i.inv

/-- The unit constraint as the spin of a boundary vertex with the object `m` on its two boundary
edges, and on its bulk edge an object `u` that is identified with the unit object by `i`. -/
def unitBoundarySpin {u : C} (i : u ≅ 𝟙_ C) (m : M) : ∀ split : Bool, boundarySpin k split u m m
  | true => (λₗ[C] m).inv ≫ i.inv ⊵ₗ m
  | false => i.hom ⊵ₗ m ≫ (λₗ[C] m).hom

variable (C) {V W E : Type*} (L : SurfaceLattice V W E)

open Classical in
/-- The **vacuum of the Levin–Wen model with a gapped boundary**: the state in which every bulk edge
carries the unit object of `C`, every boundary edge the simple object `m` of the module category,
and every vertex the unit constraint.

See more: levin-wen-detecting-topological-order p.5; kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10
Convention: the simple object that represents the class of the unit object is identified with the unit object by an isomorphism; the state does not depend on it, since every edge has one end where it leaves a vertex and one where it comes in. With a boundary there is one such state for every `m`. -/
def boundaryVacuum [IsFusion k C] (m : SimpleClass M) : L.Space k C M :=
  ((⨂ₜ[k] _ : E, (Pi.single (SimpleClass.unit k C) 1 : SimpleClass C → k)) ⊗ₜ
      (⨂ₜ[k] _ : W, (Pi.single m 1 : SimpleClass M → k))) ⊗ₜ
    ((⨂ₜ[k] v, (Pi.single (fun _ => SimpleClass.unit k C)
        (unitSpin k (SimpleClass.nonempty_unit_out_iso k).some (L.split v)) : L.BulkSite k C v)) ⊗ₜ
      (⨂ₜ[k] w, (Pi.single (SimpleClass.unit k C, m, m)
        (unitBoundarySpin k (SimpleClass.nonempty_unit_out_iso k).some m.out
          (L.boundarySplit w)) : L.BoundarySite k C M w)))

end Published3
