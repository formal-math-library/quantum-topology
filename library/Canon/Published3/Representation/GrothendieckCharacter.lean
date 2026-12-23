/-
The character and the dimension on the Grothendieck ring of the representations of a group.
-/
import Canon.Lemmas.Links3.Representation.CharacterExact
import Canon.TensorCat.Grothendieck

/-!
# Virtual characters and virtual dimensions

The character of a representation, and its dimension, are additive in short exact sequences and
multiplicative on tensor products. So they extend to ring homomorphisms on the Grothendieck ring of
the finite-dimensional representations of a group, whose elements are the virtual representations.

## Main definitions

* `Published3.characterHom k G`: the class of a representation goes to its character.
* `Published3.virtualDimension x`: the dimension of a virtual representation `x`.
-/

universe u v

noncomputable section

namespace Published3

open CategoryTheory TensorCat

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

variable (k G) in
/-- The **character homomorphism** on the Grothendieck ring of the finite-dimensional
representations of `G` over `k`: the ring homomorphism to the functions from `G` to `k` that sends
the class of a representation `V` to its character, `g ↦ tr(g | V)`.

See more: lurie-ec3 p.3
Convention: the target is the ring of all functions on `G`, the source's that of the class functions; the values are class functions. `G` is any group or monoid and `k` any field, with a relation for every short exact sequence; the source has a finite `G` and `k = ℂ`, where these split. -/
def characterHom : GrothendieckRing (FDRep k G) →+* (G → k) :=
  have h (V : FDRep k G) : ((fromSkeleton _).obj (toSkeleton V)).character = V.character :=
    FDRep.char_iso (fromSkeletonToSkeletonIso V)
  GrothendieckRing.liftRingHom
    { toFun := fun X => ((fromSkeleton _).obj X).character
      map_one' := by
        rw [Skeleton.one_eq, h]
        exact funext fun _ => (LinearMap.trace_id k k).trans (by simp)
      map_mul' := fun X Y => by rw [Skeleton.mul_eq, h, FDRep.char_tensor]; rfl }
    fun S hS => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, h]
      exact FDRep.character_of_shortExact hS

/-- The **virtual dimension** of an element `x` of the Grothendieck ring of the finite-dimensional
representations of `G` over `k`: the value at `x` of the ring homomorphism to the integers, the
dimension homomorphism, that sends the class of a representation to its dimension.

See more: schwede-global-homotopy-theory p.669
See more: dgno-braided-fusion-i p.8
Convention: `G` is any group or monoid and `k` any field. -/
def virtualDimension (x : GrothendieckRing (FDRep k G)) : ℤ :=
  have h (V : FDRep k G) :
      Module.finrank k ((fromSkeleton (FDRep k G)).obj (toSkeleton V)) = Module.finrank k V :=
    (FDRep.isoToLinearEquiv (fromSkeletonToSkeletonIso V)).finrank_eq
  GrothendieckRing.liftRingHom
    { toFun := fun X => (Module.finrank k ((fromSkeleton (FDRep k G)).obj X) : ℤ)
      map_one' := by
        rw [Skeleton.one_eq, h]
        exact congrArg Nat.cast (Module.finrank_self k)
      map_mul' := fun X Y => by
        rw [Skeleton.mul_eq, h, ← Nat.cast_mul]
        exact congrArg Nat.cast Module.finrank_tensorProduct }
    (fun S hS => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, h]
      exact_mod_cast FDRep.finrank_of_shortExact hS) x

end Published3
