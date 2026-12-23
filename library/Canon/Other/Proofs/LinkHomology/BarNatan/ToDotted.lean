import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ToDotted
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# From cobordisms without dots to dotted cobordisms

The relations S, T and 4Tu follow from the relations of dotted cobordisms. So reading a
combination of cobordisms without dots as one of dotted cobordisms passes to the quotients and
gives a linear functor from `Cob³/l` to `Cob³•/l` that is the identity on objects.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {k : Type*} [CommRing k] {n : ℕ}

/-- A set of local relations holds in `Cob³•/l`: for each of them the combination got by gluing it
into any cobordism, of tangles with any number of ends, is zero there.



-/
def HoldsInDottedCob (R : Set (LocalPicture k)) : Prop :=
  ∀ r ∈ R, ∀ (m : ℕ) (S T : Smoothing m) (X : Cobordism S (T.addCircles (Fin r.1))),
    glueLocal X r.2 ∈ localSubmodule (dottedRelations k) S T

/-- The classes modulo S, T and 4Tu read modulo the relations of dotted cobordisms. -/
noncomputable def localToDotted (S T : Smoothing n) :
    LocalHom (localRelations k) S T →ₗ[k] LocalHom (dottedRelations k) S T :=
  Submodule.mapQ _ _ LinearMap.id (localSubmodule_localRelations_le S T)

@[simp] theorem localToDotted_localClass {S T : Smoothing n} (f : Cobordism S T) :
    localToDotted S T (localClass (localRelations k) f) = localClass (dottedRelations k) f :=
  rfl

/-- Reading among dotted cobordisms respects stacking. -/
theorem localToDotted_comp {S T U : Smoothing n} (x : LocalHom (localRelations k) S T)
    (y : LocalHom (localRelations k) T U) :
    localToDotted S U (localComp x y) = localComp (localToDotted S T x) (localToDotted T U y) := by
  have h : localToDotted S U ∘ₗ localComp x =
      localComp (localToDotted S T x) ∘ₗ localToDotted T U := by
    refine localHom_ext fun g => ?_
    have h' : localToDotted (k := k) S U ∘ₗ localComp.flip (localClass _ g) =
        localComp.flip (localClass _ g) ∘ₗ localToDotted S T :=
      localHom_ext fun f => by simp
    simpa using LinearMap.congr_fun h' x
  exact LinearMap.congr_fun h y

namespace UndottedCob

variable (k n)

/-- The functor `Cob³/l → Cob³•/l`: the identity on objects, sending a combination of cobordisms
without dots to the same combination among dotted cobordisms.



-/
noncomputable def toDotted : UndottedCob k n ⥤ DottedCob k n where
  obj X := ⟨X.smoothing⟩
  map f := localToDotted _ _ f.1
  map_id X := localToDotted_localClass (Cobordism.id X.smoothing)
  map_comp f g := localToDotted_comp f.1 g.1

noncomputable instance : (toDotted k n).Additive where
  map_add {X Y f g} := map_add (localToDotted X.smoothing Y.smoothing) f.1 g.1

noncomputable instance : Functor.Linear k (toDotted k n) where
  map_smul {X Y} f c := map_smul (localToDotted X.smoothing Y.smoothing) c f.1

variable {k n}

theorem toDotted_map_ofCobordism {X Y : UndottedCob k n}
    (f : Cobordism X.smoothing Y.smoothing) (hf : f.IsUndotted) :
    (toDotted k n).map (ofCobordism f hf) = DottedCob.ofCobordism f :=
  localToDotted_localClass f

end UndottedCob

end Canon.BarNatan
