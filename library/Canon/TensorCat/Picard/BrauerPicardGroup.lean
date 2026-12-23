/-
The group law on Brauer–Picard classes.
-/
import Canon.Lemmas.TensorCat.Picard.Presentation

/-!
# The Brauer–Picard group

* `TensorCat.BrauerPicardClasses.group`: the classes of invertible bimodule categories over `C`
  as a group under the relative tensor product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory EquivClassCat

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

/-- A class of invertible bimodule categories as a unit among all the classes of bimodule
categories under the relative tensor product. -/
def BrauerPicardClasses.toUnit :
    BrauerPicardClasses k C → (Skeleton (EquivClassCat C C))ˣ :=
  Quot.lift (fun M => ((isInvertible_iff ⟨M.1⟩).1 M.2).unit) fun M N ⟨F, hF⟩ =>
    Units.ext (_root_.Quotient.sound ⟨asIso (homMk (M := ⟨M.1⟩) (N := ⟨N.1⟩) F hF)⟩)

/-- The classes of invertible bimodule categories are all the units. -/
theorem BrauerPicardClasses.toUnit_bijective :
    Function.Bijective (toUnit (k := k) (C := C)) := by
  refine ⟨fun x y h => ?_, fun u => ?_⟩
  · induction x using Quot.ind with | _ M => ?_
    induction y using Quot.ind with | _ N => ?_
    obtain ⟨e⟩ := _root_.Quotient.exact (congrArg Units.val h)
    exact Quot.sound ⟨rep e.hom, Class.rep_isEquivalence e.hom⟩
  · obtain ⟨M, hM⟩ : ∃ M, toSkeleton M = (u : Skeleton (EquivClassCat C C)) :=
      _root_.Quotient.exists_rep _
    exact ⟨Quot.mk _ ⟨M.as, (isInvertible_iff M).2 (hM ▸ u.isUnit)⟩, Units.ext hM⟩

/-- The Brauer–Picard group `BrPic(C)`: classes of invertible bimodule categories with
`[M] [N] = [M ⊠_C N]`, the identity being the class of `C`.

See more: egno-tensor-categories p.282
Convention: stated for every finite tensor category, the invertible bimodule categories being those of `BrauerPicardClasses`; there is only one law sending the classes of factors to the class of each product. -/
@[instance_reducible]
def BrauerPicardClasses.group : Group (BrauerPicardClasses k C) :=
  (Equiv.ofBijective _ toUnit_bijective).group

end TensorCat

end
