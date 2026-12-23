/-
The group law on Picard classes.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.TensorCat.Picard

/-!
# The Picard group of a braided semisimple category

* `TensorCat.PicardClasses.toSubgroup`: the bimodule categories of invertible module categories
  are a subgroup among the classes of invertible bimodule categories.
* `TensorCat.PicardClasses.group`: the classes of invertible module categories as a group under
  the relative product over `C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory FurtherTheory.PicardClosure

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The class of an invertible module category. -/
abbrev PicardClasses.mk (M : { M : SemisimpleModuleCat k C // M.IsInvertible }) :
    PicardClasses k C :=
  Quot.mk _ M

/-- The class of an invertible module category as that of its bimodule category. -/
def PicardClasses.toSubgroup : PicardClasses k C → picardSubgroup k C :=
  Quot.lift (fun M => ⟨(isUnit_bimodClassOf M.2).unit, M.1, M.2, rfl⟩) fun M N h =>
    Subtype.ext (Units.ext ((bimodClassOf_eq_iff M.1 N.1).2 h))

/-- The classes of invertible module categories are a subgroup of those of invertible bimodule
categories. -/
theorem PicardClasses.toSubgroup_bijective :
    Function.Bijective (toSubgroup (k := k) (C := C)) := by
  refine ⟨fun x y h => ?_, fun ⟨u, M, hM, hu⟩ => ⟨Quot.mk _ ⟨M, hM⟩, Subtype.ext (Units.ext hu)⟩⟩
  induction x using Quot.ind with | _ M => ?_
  induction y using Quot.ind with | _ N => ?_
  exact Quot.sound ((bimodClassOf_eq_iff M.1 N.1).1 (congrArg (fun u => u.1.1) h))

/-- The Picard group `Pic(C)`: the classes of invertible module categories with
`[M][N] = [M ⊠_C N]`, the identity being the class of `C`.

See more: egno-tensor-categories p.281
Convention: for every semisimple braided `C` over any field, as invertible module categories have products and these are invertible; there is only one group law sending the classes of factors to that of each product. -/
@[instance_reducible]
def PicardClasses.group : Group (PicardClasses k C) :=
  (Equiv.ofBijective _ toSubgroup_bijective).group

end TensorCat

end
