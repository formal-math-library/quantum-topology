/-
The linear category of coloured ribbon diagrams over the square, after Cooke, Excision of skein
categories and factorisation homology, Definition 1.5.
-/
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Stacking
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The category of coloured ribbon diagrams over the square

The objects are the boundaries of diagrams. A morphism is a formal linear combination of
isomorphism classes of diagrams. Diagrams are composed by stacking, and the identity of a
boundary is the class of the diagrams of vertical ribbons over its points.

## Main definitions

* `RibbonGraphB.RibbonCat.stackClass`: the stack of two isomorphism classes of diagrams.
* `RibbonGraphB.RibbonCat.stackHom`: the composition of morphisms, as a bilinear map.
* `RibbonGraphB.RibbonCat.idHom`: the identity morphism of a boundary.
* `RibbonGraphB.RibbonCat`: the category of coloured ribbon diagrams. It is preadditive and
  linear.

Stacking is `RibbonGraphB.Diagram.IsStack`, and the diagrams of vertical ribbons are those with
`RibbonGraphB.Diagram.IsVertical`. Every two composable diagrams have a stack, stacks of
isomorphic diagrams are isomorphic, and stacking is associative and has the vertical ribbons as
units, all up to isomorphism; these facts are proved in the files that this one imports.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Morphisms -/

variable (k : Type w) [CommRing k]

/-- The morphisms between two objects of the category of coloured ribbon diagrams: the finite
linear combinations, with coefficients in `k`, of isomorphism classes of coloured ribbon
diagrams whose bottom is the source and whose top is the target. -/
abbrev RibbonCat.Hom (A B : Boundary C) : Type (max u v w) :=
  Quot (Diagram.Isomorphic (A := A) (B := B)) →₀ k

/-- The morphism given by one diagram: its isomorphism class with coefficient `1`. -/
def Diagram.toHom {A B : Boundary C} (F : Diagram A B) : RibbonCat.Hom k A B :=
  Finsupp.single (Quot.mk _ F) 1

/-! ### Stacking of isomorphism classes and of morphisms -/

namespace RibbonCat

variable {k} {A B D E : Boundary C}

/-- The stack of two isomorphism classes of diagrams: the class of a stack of a diagram of the
first class below a diagram of the second. -/
def stackClass (a : Quot (Diagram.Isomorphic (A := A) (B := B)))
    (b : Quot (Diagram.Isomorphic (A := B) (B := D))) :
    Quot (Diagram.Isomorphic (A := A) (B := D)) :=
  Quot.liftOn₂ a b
    (fun F G => Quot.mk _ (Classical.choose (F.exists_isStack G)))
    (fun F G G' h => Quot.sound (h.stack_right (Classical.choose_spec (F.exists_isStack G))
      (Classical.choose_spec (F.exists_isStack G'))))
    (fun F F' G h => Quot.sound (h.stack_left (Classical.choose_spec (F.exists_isStack G))
      (Classical.choose_spec (F'.exists_isStack G))))

/-- The stack of the classes of two diagrams is the class of every stack of the two. -/
theorem stackClass_mk {F : Diagram A B} {G : Diagram B D} {S : Diagram A D}
    (h : F.IsStack G S) :
    stackClass (Quot.mk _ F) (Quot.mk _ G) = Quot.mk Diagram.Isomorphic S :=
  Quot.sound ((Classical.choose_spec (F.exists_isStack G)).isomorphic h)

/-- Stacking of classes is associative. -/
theorem stackClass_assoc (a : Quot (Diagram.Isomorphic (A := A) (B := B)))
    (b : Quot (Diagram.Isomorphic (A := B) (B := D)))
    (c : Quot (Diagram.Isomorphic (A := D) (B := E))) :
    stackClass (stackClass a b) c = stackClass a (stackClass b c) := by
  obtain ⟨F, rfl⟩ := Quot.exists_rep a
  obtain ⟨G, rfl⟩ := Quot.exists_rep b
  obtain ⟨H, rfl⟩ := Quot.exists_rep c
  obtain ⟨S₁, h₁⟩ := F.exists_isStack G
  obtain ⟨T₁, h₂⟩ := S₁.exists_isStack H
  obtain ⟨S₂, h₃⟩ := G.exists_isStack H
  obtain ⟨T₂, h₄⟩ := F.exists_isStack S₂
  rw [stackClass_mk h₁, stackClass_mk h₂, stackClass_mk h₃, stackClass_mk h₄]
  exact Quot.sound (Diagram.isomorphic_of_isStack_assoc F G H S₁ T₁ S₂ T₂ h₁ h₂ h₃ h₄)

variable (k)

/-- The composition of morphisms of ribbon diagrams: the bilinear map that sends the classes of
two diagrams, with coefficient `1`, to their stack, with coefficient `1`. -/
def stackHom :
    RibbonCat.Hom k A B →ₗ[k] RibbonCat.Hom k B D →ₗ[k] RibbonCat.Hom k A D :=
  Finsupp.linearCombination k fun a => Finsupp.lmapDomain k k (stackClass a)

theorem stackHom_single (a : Quot (Diagram.Isomorphic (A := A) (B := B)))
    (b : Quot (Diagram.Isomorphic (A := B) (B := D))) (x y : k) :
    stackHom k (Finsupp.single a x) (Finsupp.single b y) =
      Finsupp.single (stackClass a b) (x * y) := by
  simp [stackHom, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The morphisms of two diagrams compose to the morphism of every stack of the two. -/
theorem stackHom_toHom {F : Diagram A B} {G : Diagram B D} {H : Diagram A D}
    (h : F.IsStack G H) : stackHom k (F.toHom k) (G.toHom k) = H.toHom k := by
  unfold Diagram.toHom
  rw [stackHom_single, stackClass_mk h, one_mul]

variable (A) in
/-- The identity morphism of a boundary: the morphism of a diagram of vertical ribbons over it.
All such diagrams are isomorphic, so they give the same morphism. -/
def idHom : RibbonCat.Hom k A A :=
  (Classical.choose A.exists_isVertical).toHom k

/-- The identity morphism of a boundary is the morphism of every diagram of vertical ribbons
over it. -/
theorem idHom_eq {E : Diagram A A} (h : E.IsVertical) : idHom k A = E.toHom k := by
  unfold idHom Diagram.toHom
  rw [Quot.sound ((Classical.choose_spec A.exists_isVertical).isomorphic h)]

/-- The identity morphism of the source is a left unit of the composition. -/
theorem stackHom_idHom_left (f : RibbonCat.Hom k A B) : stackHom k (idHom k A) f = f := by
  obtain ⟨E, hE⟩ := A.exists_isVertical
  rw [idHom_eq k hE]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg]
  | single q c =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    obtain ⟨S, hS⟩ := E.exists_isStack F
    unfold Diagram.toHom
    rw [stackHom_single, stackClass_mk hS, one_mul,
      Quot.sound (Diagram.isomorphic_of_cylinder_isStack E F S hE hS)]

/-- The identity morphism of the target is a right unit of the composition. -/
theorem stackHom_idHom_right (f : RibbonCat.Hom k A B) : stackHom k f (idHom k B) = f := by
  obtain ⟨E, hE⟩ := B.exists_isVertical
  rw [idHom_eq k hE]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg]
  | single q c =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    obtain ⟨S, hS⟩ := F.exists_isStack E
    unfold Diagram.toHom
    rw [stackHom_single, stackClass_mk hS, mul_one,
      Quot.sound (Diagram.isomorphic_of_isStack_cylinder F E S hE hS)]

/-- The composition of morphisms of ribbon diagrams is associative. -/
theorem stackHom_assoc (f : RibbonCat.Hom k A B) (g : RibbonCat.Hom k B D)
    (h : RibbonCat.Hom k D E) :
    stackHom k (stackHom k f g) h = stackHom k f (stackHom k g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | single a x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | single b y =>
      induction h using Finsupp.induction_linear with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | single c z =>
        rw [stackHom_single, stackHom_single, stackHom_single, stackHom_single,
          stackClass_assoc, mul_assoc]

end RibbonCat

/-! ### The category -/

/-- The category of `C`-coloured ribbon diagrams over the square `[0, 1]²`, with coefficients in
`k`. Its objects are the boundaries: the finite sets of framed points of the square, coloured by
objects of `C` and directed. The morphisms from `A` to `B` are the finite linear combinations,
with coefficients in `k`, of isomorphism classes of coloured ribbon diagrams with bottom `A` and
top `B`; an isotopy between two diagrams fixes the bottom and the top, and may slide a ribbon along
the base of its coupon and bend it away from the coupon. The identity of an object is the class of
the diagrams of vertical ribbons over its points, which have the colours, the framings and the
directions of the points. The composition is bilinear, and the composite of two diagrams is the
class of their stacks: the first retracted to the lower half of the cube and the second to the upper
half, with the ribbons that end on the common boundary merged.

See more: cooke-excision-skein-categories p.5
Convention: the composite `f ≫ g` is the composite written g ∘ f in the source, in which the diagrams of f lie below those of g; the surface is the square, and the colours need only form a monoidal category with right duals. -/
def RibbonCat (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Cat.{max u v w, u} where
  α := Boundary C
  str :=
    { Hom := fun A B => RibbonCat.Hom k A B
      id := fun A => RibbonCat.idHom k A
      comp := fun f g => RibbonCat.stackHom k f g
      id_comp := fun f => RibbonCat.stackHom_idHom_left k f
      comp_id := fun f => RibbonCat.stackHom_idHom_right k f
      assoc := fun f g h => RibbonCat.stackHom_assoc k f g h }

namespace RibbonCat

variable {k}

/-- The composition of the category is given by a bilinear map. -/
theorem exists_comp_eq (P Q R : RibbonCat k C) :
    ∃ c : RibbonCat.Hom k (C := C) P Q →ₗ[k] RibbonCat.Hom k (C := C) Q R →ₗ[k]
      RibbonCat.Hom k (C := C) P R, ∀ (f : P ⟶ Q) (g : Q ⟶ R), f ≫ g = c f g :=
  ⟨stackHom k, fun _ _ => rfl⟩

instance preadditive : Preadditive (RibbonCat k C) where
  homGroup _ _ := Finsupp.instAddCommGroup
  add_comp P Q R f f' g := by
    obtain ⟨c, hc⟩ := exists_comp_eq P Q R
    rw [hc, hc, hc]
    exact LinearMap.map_add₂ c f f' g
  comp_add P Q R f g g' := by
    obtain ⟨c, hc⟩ := exists_comp_eq P Q R
    rw [hc, hc, hc]
    exact (c f).map_add g g'

instance linear : Linear k (RibbonCat k C) where
  homModule _ _ := Finsupp.module _ k
  smul_comp P Q R r f g := by
    obtain ⟨c, hc⟩ := exists_comp_eq P Q R
    rw [hc, hc]
    exact LinearMap.map_smul₂ c r f g
  comp_smul P Q R f r g := by
    obtain ⟨c, hc⟩ := exists_comp_eq P Q R
    rw [hc, hc]
    exact (c f).map_smul r g

end RibbonCat

end RibbonGraphB

end
