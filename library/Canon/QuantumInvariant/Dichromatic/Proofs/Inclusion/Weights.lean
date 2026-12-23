/-
The image of the Kirby colour under a full inclusion of fusion categories.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.QuantumInvariant.Dichromatic

/-!
# The image of the Kirby colour under a full inclusion

A fully faithful linear functor into a semisimple category sends objects with scalar endomorphisms
to simple ones, one class to one class.  The image of the Kirby colour gives the class of the image
of a simple object `b` the dimension of `b` and every other class zero.

## Main definitions

* `HandleCalculus.mapClass`: the functor on classes of simple objects.

## Main results

* `HandleCalculus.imageKirbyColour_eq_sum`.
* `HandleCalculus.sum_prod_imageWeight_mul`: only colours in the image count.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open Canon (SimpleClass HasScalarEnd_o qdim)

namespace HandleCalculus

universe w v v' u u'

open Classical in
/-- A sum over colourings weighted by the image of weights along an injection is a sum over the
colourings in its source. -/
theorem sum_prod_imageWeight_mul {k S α β : Type*} [CommSemiring k] [Fintype S] [Fintype α]
    [Fintype β] (c : β → α) (d : β → k) (F : (S → α) → k) :
    ∑ j : S → α, (∏ s, ∑ b, if c b = j s then d b else 0) * F j =
      ∑ f : S → β, (∏ s, d (f s)) * F (c ∘ f) := by
  simp only [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_ite_zero, Finset.mem_univ, true_implies, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (c ∘ f) (fun j _ hj => if_neg fun h => hj (funext fun s => (h s).symm))
    fun h => absurd (Finset.mem_univ _) h]
  exact if_pos fun _ => rfl

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [Canon.IsSemisimpleCategory D]
  (F : C ⥤ D) [F.Linear k] [F.Full] [F.Faithful]

omit [Canon.IsSemisimpleCategory D] in
/-- The image of a simple object under a full inclusion has the scalars as endomorphisms. -/
theorem hasScalarEnd_obj_rep (b : SimpleClass C) : HasScalarEnd_o k (F.obj b.rep) :=
  ⟨by
    convert (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective.comp
      (HasScalarEnd_o.bijective_smul_id (k := k) (X := b.rep)) using 1
    funext c
    simp [Functor.FullyFaithful.homEquiv]⟩

include k in
/-- The image of a simple object under a full inclusion is simple. -/
theorem simple_obj_rep (b : SimpleClass C) : Simple (F.obj b.rep) :=
  haveI := hasScalarEnd_obj_rep k F b
  Canon.simple_of_hasScalarEnd k _

/-- The class of the image of a simple object. -/
def mapClass (b : SimpleClass C) : SimpleClass D :=
  haveI := simple_obj_rep k F b
  SimpleClass.mk (F.obj b.rep)

/-- The representative of the class of an image is isomorphic to the image. -/
theorem nonempty_rep_mapClass_iso (b : SimpleClass C) :
    Nonempty ((mapClass k F b).rep ≅ F.obj b.rep) :=
  haveI := simple_obj_rep k F b
  SimpleClass.rep_mk _

variable [∀ s : SimpleClass D, HasScalarEnd_o k s.rep]

open Classical in
/-- Morphisms from a simple object to an image: a line for its class, none otherwise. -/
theorem finrank_hom_obj_rep (a : SimpleClass D) (b : SimpleClass C) :
    Module.finrank k (a.rep ⟶ F.obj b.rep) = if mapClass k F b = a then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_rep_mapClass_iso k F b
  rw [(Linear.homCongr k (Iso.refl a.rep) e.symm).finrank_eq]
  split_ifs with h
  · subst h
    exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _))
      (HasScalarEnd_o.bijective_smul_id (k := k)
        (X := (mapClass k F b).rep))).finrank_eq).symm.trans (Module.finrank_self k)
  · have : Subsingleton (a.rep ⟶ (mapClass k F b).rep) := subsingleton_of_forall_eq 0 fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact h (SimpleClass.eq_of_iso (asIso f)).symm
    exact Module.finrank_zero_of_subsingleton

variable [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

open Classical in
/-- The image of the Kirby colour: the dimension of `b` on the class of its image. -/
theorem imageKirbyColour_eq_sum [Fintype (SimpleClass C)] (a : SimpleClass D) :
    Dichromatic.imageKirbyColour k F (TensorCat.otherSimpleClassEquiv a) =
      ∑ b : SimpleClass C,
        if mapClass k F b = a then PivotalCategoryB.scalarDim k b.rep else 0 := by
  rw [Dichromatic.imageKirbyColour, ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [TensorCat.out_otherSimpleClassEquiv, TensorCat.out_otherSimpleClassEquiv,
    finrank_hom_obj_rep k F a b]
  split_ifs <;> simp

end HandleCalculus

end
