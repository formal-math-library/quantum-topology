import Canon.Other.Proofs.Category.MultiadditiveTensor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLinear
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation
import Canon.Other.Proofs.LinkHomology.BarNatan.Grading

/-!
# The action of arc diagrams on dotted cobordisms

An arc diagram takes dotted cobordisms in the cylinders over its holes to a dotted cobordism,
multilinearly modulo the relations of dotted cobordisms. Degrees add up, so it also acts on the
graded categories, where the shifts add up.
-/

namespace Canon.ArcCode

open CategoryTheory BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (R : Type*) [CommRing R]

/-- The operation of an arc diagram on the categories `Cob³•/l`: smoothings are placed in its
holes, and combinations of dotted cobordisms in the cylinders over them, extended multilinearly.



-/
noncomputable def dottedFunctor : (∀ i, DottedCob R (k i)) ⥤ DottedCob R l where
  obj X := ⟨D.fillSmoothing fun i => (X i).smoothing⟩
  map f := D.fillLocal (dottedRelations R) f
  map_id _ := D.fillLocal_id
  map_comp f g := D.fillLocal_localComp f g

instance : (D.dottedFunctor R).IsMultiadditive :=
  ⟨fun f i g g' => (D.fillLocal (dottedRelations R)).map_update_add f i g g'⟩

variable {R}

/-- Filling adds degrees. -/
theorem dottedFunctor_map_mem_homogeneous {X Y : ∀ i, DottedCob R (k i)} (e : Fin d → ℤ)
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, f i ∈ DottedCob.homogeneous R (e i) (X i) (Y i)) :
    (D.dottedFunctor R).map (f : X ⟶ Y) ∈ DottedCob.homogeneous R (∑ i, e i) _ _ := by
  refine MultilinearMap.mem_of_forall_mem_span (D.fillLocal (dottedRelations R))
    (P := DottedCob.homogeneous R (∑ i, e i) _ _)
    (s := fun i => {x | ∃ g : Cobordism (X i).smoothing (Y i).smoothing,
      g.degree = e i ∧ DottedCob.ofCobordism g = x}) (fun z hz => ?_) hf
  choose g hg hgz using hz
  obtain rfl : (fun i => localClass (dottedRelations R) (g i)) = z := funext hgz
  rw [fillLocal_localClass]
  exact Submodule.subset_span ⟨D.fillCobordism g,
    (D.degree_fillCobordism g).trans (Finset.sum_congr rfl fun i _ => hg i), rfl⟩

/-- Filling morphisms of degree zero, the shifts counted, gives one. -/
theorem dottedFunctor_map_mem_shift {X Y : ∀ i, GradedDottedCob R (k i)} (f : X ⟶ Y) :
    (D.dottedFunctor R).map (fun i => (f i).1 :
        (fun i => (X i).toDottedCob) ⟶ fun i => (Y i).toDottedCob) ∈
      DottedCob.homogeneous R (∑ i, (X i).shift - ∑ i, (Y i).shift) _ _ := by
  rw [← Finset.sum_sub_distrib]
  exact D.dottedFunctor_map_mem_homogeneous _ _ fun i => (f i).2

variable (R)

/-- The operation of an arc diagram on the graded categories of dotted cobordisms: the shifts add
up, and morphisms of degree zero, the shifts counted, go to such morphisms.

-/
noncomputable def gradedDottedFunctor :
    (∀ i, GradedDottedCob R (k i)) ⥤ GradedDottedCob R l where
  obj X := ⟨(D.dottedFunctor R).obj fun i => (X i).toDottedCob, ∑ i, (X i).shift⟩
  map {X Y} f :=
    ⟨(D.dottedFunctor R).map (fun i => (f i).1 :
        (fun i => (X i).toDottedCob) ⟶ fun i => (Y i).toDottedCob),
      D.dottedFunctor_map_mem_shift f⟩
  map_id X := Subtype.ext ((D.dottedFunctor R).map_id fun i => (X i).toDottedCob)
  map_comp {X Y Z} f g := Subtype.ext ((D.dottedFunctor R).map_comp
    (fun i => (f i).1 : (fun i => (X i).toDottedCob) ⟶ fun i => (Y i).toDottedCob)
    (fun i => (g i).1 : (fun i => (Y i).toDottedCob) ⟶ fun i => (Z i).toDottedCob))

instance : (D.gradedDottedFunctor R).IsMultiadditive :=
  ⟨fun {X Y} f i g g' => Subtype.ext (by
    have h : ∀ a : X i ⟶ Y i, (fun j => ((Function.update f i a : X ⟶ Y) j).1) =
        Function.update (fun j => (f j).1) i a.1 := fun a => by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    show (D.dottedFunctor R).map _ = (D.dottedFunctor R).map _ + (D.dottedFunctor R).map _
    rw [h, h, h]
    exact Functor.IsMultiadditive.map_update_add (F := D.dottedFunctor R) _ _ _ _)⟩

end Canon.ArcCode
