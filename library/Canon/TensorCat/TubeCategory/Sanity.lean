import Canon.Lemmas.FurtherTheorems.AnnularNets.Category
import Canon.Lemmas.FurtherTheorems.AnnularNets.Closed
import Canon.Lemmas.StringNet.TubeAnnulus
import Canon.Lemmas.TensorCat.TubeLoopSum
import Canon.Lemmas.TensorCat.TubePointed
import Canon.Lemmas.TensorCat.TubeSemisimple
import Canon.Lemmas.TensorCat.TubeVecG
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the tube category

The tube category `TensorCat.TubeCat k C` of a spherical fusion category is the category
`TensorCat.CutNetCat k C` of cut nets, which is defined for every linear monoidal category.

* Cut nets: the morphisms between two families of points are the classes of the cut nets
  (`hom_induction`); cut nets compose by stacking (`mk_comp_mk`), the identity is the net of
  radial strands (`id_eq`), and a piece of a net may slide across the radius (`mk_slide`). Two
  neighbouring points fuse into one point coloured by the tensor product (`nonempty_fuseIso`)
  and a point whose colour has a dual may be carried around the circle (`nonempty_rotateIso`).
  The nets without a strand across the radius form a copy of `C` (`inclusion`), which is not
  all of the category (`not_full_inclusion`).
* The tube category of a spherical fusion category: its morphisms are the classes of the cut
  nets (`tube_hom_induction`), which compose by stacking (`tube_mk_comp_mk`), with the net of
  radial strands as identity (`tube_id_eq`), and in which a piece of a net may slide across
  the radius (`tube_mk_slide`). In the source's form the strand across the radius may be taken
  simple, the space of morphisms being the direct sum over the classes
  `a` of simple objects of the spaces of morphisms `a ⊗ V ⟶ W ⊗ a`
  (`nonempty_linearEquiv_hom_of_isFusion`), no slide relates two nets with the same simple
  strand (`mk_injective_of_isFusion`), and the endomorphisms of the empty family have one basis
  vector for every class of simple objects (`finrank_end_nil_of_isFusion`); the source's
  relations between families of points (`nonempty_iso_fuse`, Figure 13, and
  `nonempty_iso_rotate`, the relation `V ⊗ W ≃ W ⊗ V` of (6.1)).
* String nets on the annulus: the coloured graphs on the annulus that end at given coloured points
  of its two boundary circles, modulo the local relations of discs, form a category with stacking as
  composition, and it is equivalent to the tube category (`exists_equivalence_annularNets`). The
  equivalence cuts a net along a radius (`isEquivalence_cut`, `cut_annularNet`). The endomorphisms
  of the empty family are the string-net space of the open annulus
  (`nonempty_linearEquiv_end_nil_netSpace`).
* Values of the tube category of the vector spaces graded by a finite group: one loop for every
  element of the group (`finrank_end_nil_vecG`), the dimension of the space of morphisms
  between two families of points coloured by lines (`finrank_hom_vecG`) and, for the symmetric
  group on three letters, the centraliser of a transposition (`finrank_end_swap_vecG`), the
  order in which the points are read (`finrank_hom_three_points_vecG`), two points that are
  not conjugate (`finrank_hom_swap_cycle_vecG`) and two that are (`finrank_hom_swap_swap_vecG`);
  the dimension `|G|²` of the Drinfeld double (`sum_finrank_hom_vecG`).
* Values of cut nets in the pointed category of a finite group or monoid: the dimension of a
  space of morphisms (`finrank_hom_pointedSkel`), the centraliser of a transposition, the
  conjugacy of two transpositions, the dimension `|G|²` of the Drinfeld double, and the
  string-net space of the annulus (`nonempty_linearEquiv_end_nil_space_annulus`); in vector
  spaces, a loop coloured by a plane is twice the loop coloured by a line (`mk_loop_plane`).
-/

namespace TensorCat.TubeCatSanity

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous

section Structure

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Every morphism of the category of cut nets is a sum of classes of cut nets: a property of
morphisms that holds for zero, for the class of every cut net and for sums holds for all. -/
theorem hom_induction {L L' : List C} {p : (CutNetCat.obj k L ⟶ CutNetCat.obj k L') → Prop}
    (a : CutNetCat.obj k L ⟶ CutNetCat.obj k L') (zero : p 0)
    (mk : ∀ (X : C) (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X),
      p (CutNetCat.mk X f))
    (add : ∀ a b, p a → p b → p (a + b)) : p a :=
  Tube.Hom.induction_on k a zero mk add

/-- Cut nets compose by stacking: the strand `X` of the first net and the strand `Y` of the
second net cross the radius side by side, as `Y ⊗ X`. -/
theorem mk_comp_mk {L L' L'' : List C} (X Y : C)
    (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X)
    (g : Y ⊗ listObj (fun X : C => X) L' ⟶ listObj (fun X : C => X) L'' ⊗ Y) :
    (CutNetCat.mk X f : CutNetCat.obj k L ⟶ CutNetCat.obj k L') ≫ CutNetCat.mk Y g =
      CutNetCat.mk (Y ⊗ X)
        ((α_ Y X _).hom ≫ Y ◁ f ≫ (α_ Y _ X).inv ≫ g ▷ X ≫ (α_ _ Y X).hom) :=
  CutNetCat.mk_comp_mk X Y f g

/-- The identity of a family of points is the net of radial strands: no strand crosses the
radius. -/
theorem id_eq (L : List C) :
    𝟙 (CutNetCat.obj k L) = CutNetCat.mk (𝟙_ C) ((λ_ _).hom ≫ (ρ_ _).inv) :=
  CutNetCat.id_eq L

/-- A piece `φ` of a net may slide across the radius. -/
theorem mk_slide {L L' : List C} {X Y : C} (φ : X ⟶ Y)
    (f : Y ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    (CutNetCat.mk X (φ ▷ _ ≫ f) : CutNetCat.obj k L ⟶ CutNetCat.obj k L') =
      CutNetCat.mk Y (f ≫ _ ◁ φ) :=
  CutNetCat.mk_slide φ f

/-- The class of a cut net is linear in the net in the rectangle. -/
theorem mk_add_smul {L L' : List C} (X : C) (c : k)
    (f g : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    (CutNetCat.mk X (f + c • g) : CutNetCat.obj k L ⟶ CutNetCat.obj k L') =
      CutNetCat.mk X f + c • CutNetCat.mk X g := by
  change Tube.mk k X (f + c • g) = Tube.mk k X f + c • Tube.mk k X g
  rw [map_add, map_smul]

variable (k C) in
/-- The nets without a strand across the radius: the functor from `C` to the category of cut
nets that sends an object to the family of one point with that colour. -/
def inclusion : C ⥤ CutNetCat k C where
  obj X := CutNetCat.obj k [X]
  map f := CutNetCat.ofHom (k := k) (f ▷ 𝟙_ C)
  map_id X := by rw [id_whiskerRight]; exact CutNetCat.ofHom_id (k := k) [X]
  map_comp {X Y Z} f g := by
    rw [comp_whiskerRight]
    exact (CutNetCat.ofHom_comp (k := k) (L := [X]) (L' := [Y]) (L'' := [Z]) _ _).symm

theorem inclusion_obj (X : C) : (inclusion k C).obj X = CutNetCat.obj k [X] :=
  rfl

/-- Two neighbouring points coloured `V` and `W` are isomorphic, in the category of cut nets, to
one point coloured `V ⊗ W`. -/
theorem nonempty_fuseIso (V W : C) (L : List C) :
    Nonempty (CutNetCat.obj k (V :: W :: L) ≅ CutNetCat.obj k ((V ⊗ W) :: L)) :=
  ⟨CutNetCat.fuseIso V W L⟩

/-- A point whose colour has a dual may be carried once around the circle: the families
`[V, W]` and `[W, V]` are isomorphic in the category of cut nets. -/
theorem nonempty_rotateIso (V W W' : C) [ExactPairing W W'] :
    Nonempty (CutNetCat.obj k [V, W] ≅ CutNetCat.obj k [W, V]) :=
  ⟨CutNetCat.rotateIso V W W'⟩

end Structure

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Every morphism of the tube category of a spherical fusion category is a sum of classes of
cut nets: a property of morphisms that holds for zero, for the class of every cut net and for
sums holds for all. -/
theorem tube_hom_induction {L L' : List C} {p : (TubeCat.obj k L ⟶ TubeCat.obj k L') → Prop}
    (a : TubeCat.obj k L ⟶ TubeCat.obj k L') (zero : p 0)
    (mk : ∀ (X : C) (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X),
      p (TubeCat.mk X f))
    (add : ∀ a b, p a → p b → p (a + b)) : p a :=
  Tube.Hom.induction_on k a zero mk add

/-- In the tube category of a spherical fusion category cut nets compose by stacking: the
strand `X` of the first net and the strand `Y` of the second net cross the radius side by
side, as `Y ⊗ X`. -/
theorem tube_mk_comp_mk {L L' L'' : List C} (X Y : C)
    (f : X ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X)
    (g : Y ⊗ listObj (fun X : C => X) L' ⟶ listObj (fun X : C => X) L'' ⊗ Y) :
    (TubeCat.mk X f : TubeCat.obj k L ⟶ TubeCat.obj k L') ≫ TubeCat.mk Y g =
      TubeCat.mk (Y ⊗ X)
        ((α_ Y X _).hom ≫ Y ◁ f ≫ (α_ Y _ X).inv ≫ g ▷ X ≫ (α_ _ Y X).hom) :=
  CutNetCat.mk_comp_mk X Y f g

/-- In the tube category of a spherical fusion category the identity of a family of points is
the net of radial strands: no strand crosses the radius. -/
theorem tube_id_eq (L : List C) :
    𝟙 (TubeCat.obj k L) = TubeCat.mk (𝟙_ C) ((λ_ _).hom ≫ (ρ_ _).inv) :=
  CutNetCat.id_eq L

/-- In the tube category of a spherical fusion category the loops around the annulus compose
by nesting: the loop coloured `X` followed by the loop coloured `Y` is the loop coloured
`Y ⊗ X`. -/
theorem tube_loop_comp_loop (X Y : C) :
    (TubeCat.mk (L := []) (L' := []) X ((ρ_ X).hom ≫ (λ_ X).inv) :
        TubeCat.obj k ([] : List C) ⟶ TubeCat.obj k []) ≫
        TubeCat.mk (L := []) (L' := []) Y ((ρ_ Y).hom ≫ (λ_ Y).inv) =
      TubeCat.mk (L := []) (L' := []) (Y ⊗ X) ((ρ_ (Y ⊗ X)).hom ≫ (λ_ (Y ⊗ X)).inv) :=
  (CutNetCat.mk_comp_mk X Y _ _).trans (by
    change Tube.mk k _ _ = Tube.mk k _ _
    congr 1
    monoidal)

/-- In the tube category of a spherical fusion category the loops around the annulus coloured
by two isomorphic objects are the same morphism. -/
theorem tube_loop_eq_of_iso {X Y : C} (e : X ≅ Y) :
    (TubeCat.mk (L := []) (L' := []) X ((ρ_ X).hom ≫ (λ_ X).inv) :
        TubeCat.obj k ([] : List C) ⟶ TubeCat.obj k []) =
      TubeCat.mk (L := []) (L' := []) Y ((ρ_ Y).hom ≫ (λ_ Y).inv) :=
  Tube.mk_loop_of_iso k e

/-- In the tube category of a spherical fusion category a piece `φ` of a net may slide across
the radius. -/
theorem tube_mk_slide {L L' : List C} {X Y : C} (φ : X ⟶ Y)
    (f : Y ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ X) :
    (TubeCat.mk X (φ ▷ _ ≫ f) : TubeCat.obj k L ⟶ TubeCat.obj k L') =
      TubeCat.mk Y (f ≫ _ ◁ φ) :=
  CutNetCat.mk_slide φ f

open scoped Classical in
/-- In the tube category of a spherical fusion category the strand across the radius may be
taken simple, as in the source: the space of morphisms between two families of points is the
direct sum, over the classes `a` of simple objects, of the spaces of morphisms
`a ⊗ V ⟶ W ⊗ a` of `C`, where `V` and `W` are the tensor products of the two families; the
summand of `a` is sent to the classes of the cut nets with the strand `a`. -/
theorem nonempty_linearEquiv_hom_of_isFusion (L L' : List C) :
    ∃ e : (DirectSum (SimpleClass C) fun a => (a.out ⊗ listObj (fun X : C => X) L ⟶
        listObj (fun X : C => X) L' ⊗ a.out)) ≃ₗ[k] (TubeCat.obj k L ⟶ TubeCat.obj k L'),
      ∀ (a : SimpleClass C) (f : a.out ⊗ listObj (fun X : C => X) L ⟶
        listObj (fun X : C => X) L' ⊗ a.out),
        e (DirectSum.lof k (SimpleClass C) (fun a => (a.out ⊗ listObj (fun X : C => X) L ⟶
          listObj (fun X : C => X) L' ⊗ a.out)) a f) = TubeCat.mk a.out f :=
  ⟨Tube.fusionEquiv k _ _, fun a f => Tube.fusionEquiv_lof k _ _ a f⟩

/-- In the tube category of a spherical fusion category no slide relates two different cut
nets with the same simple strand across the radius. -/
theorem mk_injective_of_isFusion (L L' : List C) (a : SimpleClass C) :
    Function.Injective (fun f : a.out ⊗ listObj (fun X : C => X) L ⟶
      listObj (fun X : C => X) L' ⊗ a.out =>
        (TubeCat.mk a.out f : TubeCat.obj k L ⟶ TubeCat.obj k L')) := by
  classical
  intro f g h
  have h' : Tube.fusionEquiv k _ _ (DirectSum.lof k (SimpleClass C)
      (fun a => (a.out ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ a.out)) a f) =
      Tube.fusionEquiv k _ _ (DirectSum.lof k (SimpleClass C)
      (fun a => (a.out ⊗ listObj (fun X : C => X) L ⟶ listObj (fun X : C => X) L' ⊗ a.out)) a
        g) := by
    rw [Tube.fusionEquiv_lof, Tube.fusionEquiv_lof]
    exact h
  exact DirectSum.of_injective a ((Tube.fusionEquiv k _ _).injective h')

/-- In the tube category of a spherical fusion category the endomorphisms of the empty family
of points have one basis vector for every class of simple objects: the loops around the annulus
coloured by the simple objects. -/
theorem finrank_end_nil_of_isFusion :
    Module.finrank k (TubeCat.obj k ([] : List C) ⟶ TubeCat.obj k ([] : List C)) =
      Nat.card (SimpleClass C) :=
  Tube.finrank_hom_unit k

/-- Two neighbouring points coloured `V` and `W` are isomorphic, in the tube category of a
spherical fusion category, to one point coloured `V ⊗ W` (Figure 13 of the source). -/
theorem nonempty_iso_fuse (V W : C) (L : List C) :
    Nonempty (TubeCat.obj k (V :: W :: L) ≅ TubeCat.obj k ((V ⊗ W) :: L)) :=
  ⟨CutNetCat.fuseIso V W L⟩

/-- In the tube category of a spherical fusion category a point may be carried once around the
circle: the families `[V, W]` and `[W, V]` are isomorphic (the relation `V ⊗ W ≃ W ⊗ V` for
which the source introduces the category). -/
theorem nonempty_iso_rotate (V W : C) :
    Nonempty (TubeCat.obj k [V, W] ≅ TubeCat.obj k [W, V]) :=
  ⟨CutNetCat.rotateIso V W (Wᘁ)⟩

/-- Two neighbouring points anywhere in a family, coloured `V` and `W`, are isomorphic, in the
tube category of a spherical fusion category, to one point coloured `V ⊗ W`. -/
theorem nonempty_iso_fuse_append (L₁ : List C) (V W : C) (L₂ : List C) :
    Nonempty (TubeCat.obj k (L₁ ++ V :: W :: L₂) ≅ TubeCat.obj k (L₁ ++ (V ⊗ W) :: L₂)) :=
  ⟨CutNetCat.isoOfIso (appIso (fun X : C => X) L₁ (V :: W :: L₂) ≪≫
    whiskerLeftIso _ (α_ V W _).symm ≪≫ (appIso (fun X : C => X) L₁ ((V ⊗ W) :: L₂)).symm)⟩

/-- In the tube category of a spherical fusion category a family of points may be rotated
around the circle: the family `L` followed by the family `L'` is isomorphic to `L'` followed
by `L`. -/
theorem nonempty_iso_rotate_append (L L' : List C) :
    Nonempty (TubeCat.obj k (L ++ L') ≅ TubeCat.obj k (L' ++ L)) :=
  ⟨CutNetCat.isoOfIso (L' := [listObj (fun X : C => X) L, listObj (fun X : C => X) L'])
      (appIso (fun X : C => X) L L' ≪≫ whiskerLeftIso _ (ρ_ _).symm) ≪≫
    CutNetCat.rotateIso _ _ ((listObj (fun X : C => X) L')ᘁ) ≪≫
    CutNetCat.isoOfIso (L := [listObj (fun X : C => X) L', listObj (fun X : C => X) L])
      (whiskerLeftIso _ (ρ_ _) ≪≫ (appIso (fun X : C => X) L' L).symm)⟩

/-- In the tube category of the vector spaces graded by a finite group `G`, the endomorphisms
of the empty family of points form a space of dimension `|G|`: one loop around the annulus for
every element of the group. -/
theorem finrank_end_nil_vecG {G : Type u} [Group G] [Finite G] :
    Module.finrank k
      (TubeCat.obj k ([] : List (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) ⟶
        TubeCat.obj k []) = Nat.card G := by
  rw [finrank_end_nil_of_isFusion, ← Nat.card_congr (VecG.simpleClassEquiv k 1)]

/-- In the tube category of the vector spaces graded by a finite group `G`, the loops around
the annulus multiply as the elements of `G`: the loop coloured by the line of degree `g`
followed by the loop coloured by the line of degree `h` is the loop coloured by the line of
degree `h * g`. -/
theorem loop_comp_loop_vecG {G : Type u} [Group G] [Finite G] (g h : G) :
    (TubeCat.mk (L := []) (L' := []) (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
          ((ρ_ _).hom ≫ (λ_ _).inv) :
        TubeCat.obj k ([] : List (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) ⟶
          TubeCat.obj k []) ≫
        TubeCat.mk (L := []) (L' := []) (VecG.single k 1 h) ((ρ_ _).hom ≫ (λ_ _).inv) =
      TubeCat.mk (L := []) (L' := []) (VecG.single k 1 (h * g)) ((ρ_ _).hom ≫ (λ_ _).inv) := by
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ G kˣ)) h g
  rw [tube_loop_comp_loop, tube_loop_eq_of_iso t]

/-- In the tube category of the vector spaces graded by the symmetric group on three letters,
the loops around the annulus coloured by the lines of two transpositions do not commute: the
two composites are the loops of the two cycles of length three. -/
theorem loop_comp_loop_ne_vecG :
    (TubeCat.mk (L := []) (L' := [])
          (VecG.single k (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ)
            (Equiv.swap 0 1)) ((ρ_ _).hom ≫ (λ_ _).inv) :
        TubeCat.obj k ([] : List (VecG k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ))) ⟶ TubeCat.obj k []) ≫
        TubeCat.mk (L := []) (L' := []) (VecG.single k 1 (Equiv.swap 1 2))
          ((ρ_ _).hom ≫ (λ_ _).inv) ≠
      (TubeCat.mk (L := []) (L' := []) (VecG.single k 1 (Equiv.swap 1 2))
          ((ρ_ _).hom ≫ (λ_ _).inv) :
        TubeCat.obj k ([] : List (VecG k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ))) ⟶ TubeCat.obj k []) ≫
        TubeCat.mk (L := []) (L' := []) (VecG.single k 1 (Equiv.swap 0 1))
          ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [loop_comp_loop_vecG, loop_comp_loop_vecG]
  exact TubeCat.loop_ne_of_iso_single (Iso.refl _) (Iso.refl _) (by decide)

/-- In the tube category of the vector spaces graded by a finite group `G`, the dimension of the
space of morphisms between two families of points coloured by lines is the number of elements
`x` of `G` with `x * v = w * x`, where `v` and `w` are the products of the degrees of the two
families. -/
theorem finrank_hom_vecG {G : Type u} [Group G] [Fintype G] [DecidableEq G] (L L' : List G) :
    Module.finrank k
      (TubeCat.obj k (L.map (VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ))) ⟶
        TubeCat.obj k (L'.map (VecG.single k 1))) =
      Fintype.card {x : G // x * L.prod = L'.prod * x} :=
  TubeCat.finrank_hom_vecG L L'

/-- In the tube category of the vector spaces graded by the symmetric group on three letters,
the endomorphisms of a point coloured by the line of a transposition form a plane: the
centraliser of a transposition has two elements. -/
theorem finrank_end_swap_vecG :
    Module.finrank k
      (TubeCat.obj k [VecG.single k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) (Equiv.swap 0 1)] ⟶
        TubeCat.obj k [VecG.single k 1 (Equiv.swap 0 1)]) = 2 :=
  (TubeCat.finrank_hom_vecG (k := k) [Equiv.swap (0 : Fin 3) 1] [Equiv.swap 0 1]).trans (by
    rw [Fintype.card_subtype]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    decide)

/-- In the tube category of the vector spaces graded by the symmetric group on three letters,
three points coloured by the lines of `s`, `t` and `(s t)⁻¹`, in counterclockwise order, bound
a space of nets of dimension six: the product of the degrees is `1`. In the opposite order the
product is a cycle of length three. -/
theorem finrank_hom_three_points_vecG :
    Module.finrank k
      (TubeCat.obj k [VecG.single k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) (Equiv.swap 0 1),
          VecG.single k 1 (Equiv.swap 1 2),
          VecG.single k 1 (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹] ⟶ TubeCat.obj k []) = 6 :=
  (TubeCat.finrank_hom_vecG (k := k)
      [Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹] []).trans (by
    rw [Fintype.card_subtype]
    simp only [List.prod_cons, List.prod_nil, mul_one, one_mul]
    decide)

/-- In the tube category of the vector spaces graded by the symmetric group on three letters,
a point coloured by the line of a transposition and a point coloured by the line of a cycle of
length three bound no net but zero: the two degrees are not conjugate. -/
theorem finrank_hom_swap_cycle_vecG :
    Module.finrank k
      (TubeCat.obj k [VecG.single k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) (Equiv.swap 0 1)] ⟶
        TubeCat.obj k [VecG.single k 1 (Equiv.swap 0 1 * Equiv.swap 1 2)]) = 0 :=
  (TubeCat.finrank_hom_vecG (k := k)
      [Equiv.swap (0 : Fin 3) 1] [Equiv.swap 0 1 * Equiv.swap 1 2]).trans (by
    rw [Fintype.card_subtype]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    decide)

/-- In the tube category of the vector spaces graded by the symmetric group on three letters,
the points coloured by the lines of two different transpositions, between which the graded
vector spaces have no morphism but zero, bound a plane of nets: the two elements that conjugate
one transposition to the other. -/
theorem finrank_hom_swap_swap_vecG :
    Module.finrank k
      (TubeCat.obj k [VecG.single k
          (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) (Equiv.swap 0 1)] ⟶
        TubeCat.obj k [VecG.single k 1 (Equiv.swap 1 2)]) = 2 ∧
    Module.finrank k (VecG.single k
        (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) (Equiv.swap 0 1) ⟶
      VecG.single k 1 (Equiv.swap 1 2)) = 0 :=
  ⟨(TubeCat.finrank_hom_vecG (k := k) [Equiv.swap (0 : Fin 3) 1] [Equiv.swap 1 2]).trans (by
    rw [Fintype.card_subtype]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    decide),
  (VecG.finrank_single_hom_single _ _).trans (if_neg (by decide))⟩

/-- In the tube category of the vector spaces graded by a finite group `G`, the dimensions of
the spaces of morphisms between the points coloured by the lines of the elements of `G` add up
to `|G|²`, the dimension of the Drinfeld double of `G`. -/
theorem sum_finrank_hom_vecG {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    ∑ g : G, ∑ h : G, Module.finrank k
      (TubeCat.obj k [VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g] ⟶
        TubeCat.obj k [VecG.single k 1 h]) = Fintype.card G ^ 2 := by
  have key : ∀ g h : G, Module.finrank k
      (TubeCat.obj k [VecG.single k (1 : groupCohomology.mulCocycles₃ G kˣ) g] ⟶
        TubeCat.obj k [VecG.single k 1 h]) = (Finset.univ.filter fun x : G => x * g = h * x).card :=
    fun g h => (TubeCat.finrank_hom_vecG (k := k) [g] [h]).trans (by
      rw [Fintype.card_subtype]
      simp only [List.prod_cons, List.prod_nil, mul_one])
  simp_rw [key]
  have h : ∀ g : G, ∑ h : G, (Finset.univ.filter fun x : G => x * g = h * x).card =
      Fintype.card G := by
    intro g
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun p _ => p.2) (fun x _ => ⟨x * g * x⁻¹, x⟩) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro x _; simp
    · rintro ⟨h, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp [hp]
    · intro x _; rfl
  simp_rw [h]
  simp [sq]

end Fusion

section Annulus

open FurtherTheorems.AnnularNets BordismPresentation.StringNet BordismPresentation.StringNets

/-- **The tube category is the category of string nets on the annulus** of a spherical fusion
category. The objects of the latter are the finite families of coloured points of the circle off
its base point; its morphisms are the combinations of coloured graphs on the annulus that end at
such points, modulo the combinations that agree outside a disc and have values in it that add up to
zero; two nets are composed by stacking the annuli. The equivalence is linear and sends a family of
points to the list of its colours. -/
theorem exists_equivalence_annularNets (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] :
    ∃ (hC : IsUnitCentral C) (e : netCat k hC ≌ TubeCat k C), e.functor.Additive ∧
      e.functor.Linear k ∧ ∀ V : CirclePoints C, e.functor.obj V = TubeCat.obj k V.colours :=
  exists_equivalence_tubeCat k C

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Cutting along a radius is an equivalence from the string nets on the annulus to the cut nets,
for every linear pivotal category in which the endomorphisms of the unit object are central. -/
theorem isEquivalence_cut (hC : IsUnitCentral C) : (cutFunctor k hC).IsEquivalence :=
  isEquivalence_cutFunctor k hC

/-- **Cutting a net along a radius**: let one strand of the net `N`, coloured `X`, cross the radii
between the angles `a` and `b`, and let `c` be the value of `N` in the rest of the annulus, as a
morphism `X ⊗ V ⟶ W ⊗ X`. Then the functor sends `N` to the class of this morphism. -/
theorem cut_annularNet (hC : IsUnitCentral C) {V W : CirclePoints C} {a b : ℝ} {X : C}
    {c : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([(X, true)] ++
      (oppositeLine (downLine V.points) ++ [(X, false)])))} {N : Net V W} (hab : a < b)
    (hb : b < a + 1) (hVW : IsBase V W b) (H : IsCut N a b X c) :
    (cutFunctor k hC).map (X := V) (Y := W) (NetHom.mk k N) =
      CutNetCat.mk X (X ◁ eqToHom (lineObj_downLine V).symm ≫ cutHom k X X V W c ≫
        eqToHom (lineObj_downLine W) ▷ X) :=
  cutFunctor_map_mk k hC hab hb hVW H

/-- The endomorphisms of the empty family of points are the string-net space of the open annulus. -/
theorem nonempty_linearEquiv_end_nil_netSpace (hC : IsUnitCentral C) :
    Nonempty ((CutNetCat.obj k ([] : List C) ⟶ CutNetCat.obj k []) ≃ₗ[k]
      NetSpace k C orientation openAnnulus) :=
  ⟨(LinearEquiv.ofBijective _ (toTube_bijective (V := ∅) (W := ∅) k hC)).symm.trans
    (netSpaceEquiv k)⟩

end Annulus

section Values

variable {k : Type w} [Field k]

/-- In the pointed category of a finite monoid, the dimension of the space of morphisms between
two families of points of the category of cut nets is the number of labels `x` with
`x * v = w * x`, where `v` and `w` are the products of the labels of the two families. -/
theorem finrank_hom_pointedSkel {A : Type u} [Monoid A] [Fintype A] [DecidableEq A]
    (L L' : List (PointedSkel k A)) :
    Module.finrank k (CutNetCat.obj k L ⟶ CutNetCat.obj k L') =
      Fintype.card {x : A // x * (L.map PointedSkel.as).prod = (L'.map PointedSkel.as).prod * x} :=
  CutNetCat.finrank_hom_pointedSkel L L'

/-- In the pointed category of the symmetric group on three letters, the endomorphisms of a
point labelled by a transposition form a plane: the centraliser of a transposition has two
elements. -/
theorem finrank_end_swap :
    Module.finrank k
      (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))] ⟶
        CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))]) = 2 := by
  rw [CutNetCat.finrank_hom_pointedSkel, Fintype.card_subtype]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  decide

/-- In the pointed category of the symmetric group on three letters, the endomorphisms of the
empty family form a space of dimension six: one loop around the annulus for every element of
the group. -/
theorem finrank_end_nil :
    Module.finrank k
      (CutNetCat.obj k ([] : List (PointedSkel k (Equiv.Perm (Fin 3)))) ⟶
        CutNetCat.obj k []) = 6 := by
  rw [CutNetCat.finrank_hom_pointedSkel, Fintype.card_subtype]
  simp only [List.map_nil, List.prod_nil, mul_one, one_mul]
  decide

/-- Three points labelled `s`, `t` and `(s t)⁻¹` bound a net with no other point: the product of
the labels in counterclockwise order is `1`, and the space of such nets has dimension six. In
the opposite order the product is a cycle of length three. -/
theorem finrank_hom_three_points :
    Module.finrank k
      (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3))),
          ⟨Equiv.swap 1 2⟩, ⟨(Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹⟩] ⟶ CutNetCat.obj k []) = 6 := by
  rw [CutNetCat.finrank_hom_pointedSkel, Fintype.card_subtype]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
  decide

/-- Two points labelled by different transpositions of three letters are isomorphic in the
category of cut nets: the labels are conjugate. -/
theorem nonempty_iso_swap :
    Nonempty (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))] ≅
      CutNetCat.obj k [(⟨Equiv.swap 1 2⟩ : PointedSkel k (Equiv.Perm (Fin 3)))]) := by
  rw [CutNetCat.nonempty_iso_pointedSkel_iff, isConj_iff]
  exact ⟨Equiv.swap 0 2, by decide⟩

/-- A point labelled by a transposition and a point labelled by a cycle of length three are
not isomorphic in the category of cut nets. -/
theorem not_nonempty_iso_swap_cycle :
    ¬ Nonempty (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))] ≅
      CutNetCat.obj k
        [(⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩ : PointedSkel k (Equiv.Perm (Fin 3)))]) := by
  rw [CutNetCat.nonempty_iso_pointedSkel_iff, isConj_iff]
  decide

/-- In the category of cut nets of the pointed category of a finite group `G`, the dimensions of
the spaces of morphisms between the points labelled by the elements of `G` add up to `|G|²`,
the dimension of the Drinfeld double of `G`. -/
theorem sum_finrank_hom_pointedSkel {G : Type u} [Group G] [Fintype G] [DecidableEq G] :
    ∑ g : G, ∑ h : G, Module.finrank k
      (CutNetCat.obj k [(⟨g⟩ : PointedSkel k G)] ⟶ CutNetCat.obj k [(⟨h⟩ : PointedSkel k G)]) =
      Fintype.card G ^ 2 := by
  simp_rw [CutNetCat.finrank_hom_pointedSkel, Fintype.card_subtype]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h : ∀ g : G, ∑ h : G, (Finset.univ.filter fun x : G => x * g = h * x).card =
      Fintype.card G := by
    intro g
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun p _ => p.2) (fun x _ => ⟨x * g * x⁻¹, x⟩) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro x _; simp
    · rintro ⟨h, x⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp [hp]
    · intro x _; rfl
  simp_rw [h]
  simp [sq]

/-- In the pointed category of the monoid of the maps of a set of two elements to itself, the
nets from the point labelled by a constant map `c` to the empty family form a plane: the labels
`x` with `x ∘ c = x` are the two constant maps. There is only one label with `x = c ∘ x`. -/
theorem finrank_hom_const_nil :
    Module.finrank k
      (CutNetCat.obj k [(⟨fun _ => 0⟩ : PointedSkel k (Function.End (Fin 2)))] ⟶
        CutNetCat.obj k []) = 2 := by
  let _ : Fintype (Function.End (Fin 2)) := inferInstanceAs (Fintype (Fin 2 → Fin 2))
  let _ : DecidableEq (Function.End (Fin 2)) := inferInstanceAs (DecidableEq (Fin 2 → Fin 2))
  rw [CutNetCat.finrank_hom_pointedSkel, Fintype.card_subtype]
  simp only [List.map_cons, List.map_nil, List.prod_nil, one_mul]
  decide

/-- In the category of cut nets of the vector spaces over `ℚ`, the loop around the annulus
coloured by the plane `ℚ × ℚ` is twice the loop coloured by the line `ℚ`: a strand whose colour
is a direct sum is the sum of the strands coloured by the summands, because the inclusions and
the projections of the summands, which are not isomorphisms, slide across the radius. -/
theorem mk_loop_plane :
    (Tube.mk ℚ (ModuleCat.of ℚ (ℚ × ℚ)) ((ρ_ _).hom ≫ (λ_ _).inv) :
        CutNetCat.obj ℚ ([] : List (ModuleCat.{0} ℚ)) ⟶ CutNetCat.obj ℚ []) =
      (2 : ℚ) • Tube.mk ℚ (ModuleCat.of ℚ ℚ) ((ρ_ _).hom ≫ (λ_ _).inv) :=
  Tube.mk_loop_plane

/-- The category of cut nets of the pointed category of a finite monoid has no zero object: the
identity of a family of points is never zero, one of its endomorphisms being the net with no
strand across the radius. So the category of cut nets is not abelian, nor additive, before finite
direct sums and images of idempotents are adjoined to it. -/
theorem not_hasZeroObject {A : Type u} [Monoid A] [Finite A] :
    ¬ Limits.HasZeroObject (CutNetCat k (PointedSkel k A)) := by
  classical
  rintro ⟨Z, hZ⟩
  have := Fintype.ofFinite A
  obtain ⟨L, rfl⟩ : ∃ L : List (PointedSkel k A), CutNetCat.obj k L = Z := ⟨Z, rfl⟩
  have h0 : Module.finrank k (CutNetCat.obj k L ⟶ CutNetCat.obj k L) = 0 := by
    have : Subsingleton (CutNetCat.obj k L ⟶ CutNetCat.obj k L) := ⟨fun f g => hZ.eq_of_src f g⟩
    exact Module.finrank_zero_of_subsingleton
  rw [CutNetCat.finrank_hom_pointedSkel] at h0
  exact (Fintype.card_pos_iff.2 ⟨⟨1, by rw [one_mul, mul_one]⟩⟩).ne' h0

/-- The functor from the pointed category of the symmetric group on three letters to its tube
category is not full: two different transpositions are not related by a morphism of the
pointed category, and are isomorphic in the category of cut nets. -/
theorem not_full_inclusion :
    ¬ (inclusion k (PointedSkel k (Equiv.Perm (Fin 3)))).Full := by
  intro hfull
  obtain ⟨e⟩ := nonempty_iso_swap (k := k)
  obtain ⟨f, hf⟩ := (inclusion k (PointedSkel k (Equiv.Perm (Fin 3)))).map_surjective e.hom
  have h0 : f = 0 := PointedSkel.hom_ext (PointedSkel.val_eq_zero f
    (show (Equiv.swap (0 : Fin 3) 1) ≠ Equiv.swap 1 2 by decide))
  have he : e.hom = 0 := by
    rw [← hf, h0]
    change Tube.ofHom k ((0 : (⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3))) ⟶
      ⟨Equiv.swap 1 2⟩) ▷ 𝟙_ _) = 0
    rw [MonoidalPreadditive.zero_whiskerRight, Tube.ofHom]
    simp
  have hid : 𝟙 (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))]) = 0 := by
    rw [← e.hom_inv_id, he, Limits.zero_comp]
  have hsub : Subsingleton
      (CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))] ⟶
      CutNetCat.obj k [(⟨Equiv.swap 0 1⟩ : PointedSkel k (Equiv.Perm (Fin 3)))]) :=
    ⟨fun a b => by rw [← Category.comp_id a, ← Category.comp_id b, hid, Limits.comp_zero,
      Limits.comp_zero]⟩
  have h2 := finrank_end_swap (k := k)
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

/-- In the pointed category of a finite group, the endomorphisms of the empty family of points
of the category of cut nets form the string-net space of the annulus, the sphere without two points
with its cell decomposition by two edges. -/
theorem nonempty_linearEquiv_end_nil_space_annulus {A : Type u} [Group A] [Finite A]
    [PivotalCategoryB (PointedSkel k A)] :
    Nonempty ((CutNetCat.obj k ([] : List (PointedSkel k A)) ⟶ CutNetCat.obj k []) ≃ₗ[k]
      StringNet.space k (PointedSkel k A) CombinatorialMapB.bigonSphere
        StringNet.bigonSphereOrientation StringNet.bigonCutBase) :=
  StringNet.nonempty_linearEquiv_end_cutNetCat_nil_space_bigonSphere

end Values

end

end TensorCat.TubeCatSanity
