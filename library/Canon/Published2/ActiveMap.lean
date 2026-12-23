/-
Active morphisms of tuples of finite ordinals.
-/
import Canon.InfinityCat.DeltaMonoidal

/-!
# Active morphisms

The active morphisms of the simplex category are those that preserve the two ends. Multisimplicial
objects are indexed by tuples of objects of the simplex category, and a morphism of tuples is active
if each of its components is.

## Main definition

* `Published2.IsActive f`: the morphism of tuples `f` is active.
-/

open CategoryTheory

namespace Published2

/-- The morphism `f` between families of objects of the simplex category is **active**: each of its
components `f i : [m i] → [n i]` preserves the ends, `f i 0 = 0` and `f i (m i) = n i`.

See more: gepner-haugseng-enriched p.19 ; gaitsgory-rozenblyum-vol1 p.480
Convention: the sources have one map, which is the case of a family with one member. -/
def IsActive {ι : Type*} {K L : ι → SimplexCategory} (f : K ⟶ L) : Prop :=
  ∀ i, InfinityCat.IsActiveMap (f i)

end Published2
