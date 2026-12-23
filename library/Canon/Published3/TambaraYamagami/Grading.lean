import Canon.Lemmas.Links3.TambaraYamagami.SimpleObject
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading
import Canon.TensorCat.FusionGrading

/-!
# The grading of the Tambara–Yamagami categories by the group of order two

The Tambara–Yamagami category `TY(A, χ, τ)` is an extension of a pointed category by the group of
order two: the invertible simple objects `a ∈ A` have the trivial degree, and the simple object `m`
has the other degree.

## Main definitions

* `Published3.TambaraYamagami.degree d`: the degrees of the simple objects of `TY d`.
* `Published3.TambaraYamagami.grading d`: the decomposition of `TY d` into the direct sums of the
  objects `a` and the direct sums of copies of `m`.
-/

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY isFusion)

universe u v

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

attribute [local instance] isFusion

open scoped Classical in
/-- The degrees of the simple objects of the Tambara–Yamagami category `TY(A, χ, τ)`, in the group
of order two: the object `m` has the non-trivial degree, and all other simple objects, that is the
objects `a ∈ A`, have the trivial degree.

See more: crs-orbifolds-reshetikhin-turaev p.93 -/
noncomputable def degree (d : Datum k A) : FusionGrading k (Multiplicative (ZMod 2)) (TY d).1 where
  deg x := if x = SimpleClass.mk (simpleObj d none) then Multiplicative.ofAdd 1 else 1
  deg_eq_mul X Y Z _ _ _ := fun ⟨r⟩ =>
    degree_mul d (fun x => if x = SimpleClass.mk (simpleObj d none) then _ else 1)
      (fun _ hx => if_neg hx) ((if_pos rfl).symm ▸ by decide) r.i fun h =>
        id_nonzero Z (by rw [← r.retract, h, Limits.zero_comp])

open scoped Classical in
/-- The grading of the Tambara–Yamagami category `TY(A, χ, τ)` by the group of order two: an object
is homogeneous of a degree when all its simple summands have this degree. So the component of the
trivial degree consists of the direct sums of objects `a ∈ A`, and the other component of the direct
sums of copies of `m`.

See more: crs-orbifolds-reshetikhin-turaev p.93 -/
noncomputable def grading (d : Datum k A) : Grading (Multiplicative (ZMod 2)) (TY d).1 :=
  Grading.ofSimpleClassDegree k (degree d).deg fun x y z h => by
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
    obtain ⟨f, hf⟩ := exists_ne (0 : z.out ⟶ x.out ⊗ y.out)
    have h' := degree_mul d (degree d).deg (fun _ hx => if_neg hx)
      ((congrArg₂ _ (if_pos rfl) (if_pos rfl)).trans (by decide)) f hf
    rwa [SimpleClass.mk_out, SimpleClass.mk_out, SimpleClass.mk_out] at h'

end Published3.TambaraYamagami
