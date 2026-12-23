/-
Tests for the simplicial set of locally presentable linear categories.
-/
import Canon.PrTensor.Operad
import Canon.PrTensor.OperadCells
import Canon.PrTensor.OperadPairs
import Canon.PrTensor.OperadTriangles
import Canon.PrTensor.DeligneKelly
import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoherentTriangleFaces
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Inert
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.Tensor
import Canon.Lemmas.PrOperad.ThreeSimplices
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.VectProduct
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tests for `PrOp` and `PrOp.proj`

## Members of families

* the category of modules over an algebra is an object of `CategoryTheory.Pr k` (`moduleCat`,
  `vect`), so a member of a family; no member of a family is equivalent to the category of
  finite-dimensional vector spaces (`not_nonempty_equivalence_fgModuleCat`); every member has
  all small colimits.

## Morphisms of families

* identities and composites; a morphism is determined by its index map and its functor;
* a coordinate of the functor of a morphism depends only on the variables that are sent to it
  (`functor_obj_congr`), so that no morphism from one category to a family of two categories
  is a diagonal (`exists_forall_functor_obj_eq`);
* the morphisms from a family to one category over the map that sends every index to the
  index of the target are the functors of all the variables that are cocontinuous and linear
  in each variable (`isCocontinuousMultilinear_multi`, `existsUnique_multi_eq`); for no, one
  and two variables these are the objects, the cocontinuous linear functors and the functors
  of two variables that are cocontinuous and linear in each variable;
* examples: the tensor product of modules, the projections of a family to its members, the
  forgetful functor from modules over an algebra to vector spaces; the projection
  `(V, W) ↦ V` is not a morphism over the map that sends both indices to the index of the
  target (`not_exists_multi_eq_eval`);
* the morphisms from a family to one category over the map `ρ^i` are the composites of the
  projection to the `i`-th member with the morphisms from this member
  (`existsUnique_proj_comp_eq`), and a morphism of families is determined by its composites
  with the projections of its target (`hom_ext_proj`);
* the morphisms over the identity of the index set are the families of cocontinuous linear
  functors (`existsUnique_hom_of_forall_functor`).

## The simplicial set and its structure map

* vertices are families, edges are morphisms of families, and 2-simplices are composites up
  to a natural isomorphism (`exists_two_simplex_iff_comp`), one for each natural isomorphism
  (`nonempty_iso_equiv_two_simplex`); two morphisms are homotopic edges exactly when they are
  naturally isomorphic (`exists_two_simplex_iff`), and there are distinct homotopic edges
  (`exists_two_simplex_δ_ne`); the symmetry of the tensor product of modules is a 2-simplex
  (`exists_two_simplex_swap_tensorHom`);
* four 2-simplices are the faces of a 3-simplex exactly when the two composites of their natural
  isomorphisms agree (`exists_three_simplex_iff`);
* `PrOp k` is a quasicategory and its structure map is an inner fibration; the structure map
  sends a family with `n` members to `⟨n⟩`, a morphism to its index map, the projections to
  the maps `ρ^i` and the tensor product of modules to the map that sends both points to the
  point of `⟨1⟩`.

## The Deligne–Kelly product

* a functor of two variables that exhibits `P` as a Deligne–Kelly product of `A` and `B` gives
  a universal edge from `(A, B)` to `(P)`: every edge from `(A, B)` to a one-member family over
  the map that sends both indices to the index of the target is a composite of it with an edge
  from `(P)`, in a 2-simplex (`exists_two_simplex_of_isDeligneKellyProduct`), and two such
  edges from `(P)` are homotopic (`exists_two_simplex_edge_id_of_isDeligneKellyProduct`);
* over a field, the tensor product of vector spaces is such an edge
  (`exists_two_simplex_tensorHom`).
-/

namespace PrTensor

namespace OperadSanity

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

open PrOp PrOp.Fam

/-! ### Members of families -/

/-- The category of modules over an algebra `A` over a field `k`, as a locally presentable
`k`-linear category. -/
abbrev moduleCat (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] :
    Pr.{w, w, w+1} k where
  carrier := ModuleCat.{w} A
  isLocallyPresentable := isLocallyPresentable_moduleCat A

/-- The category of modules over a commutative ring `k`, as a locally presentable `k`-linear
category. -/
abbrev vect (k : Type w) [CommRing k] : Pr.{w, w, w+1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := isLocallyPresentable_moduleCat k

/-- Every member of a family has all small colimits. -/
theorem hasColimitsOfSize {k : Type w} [CommRing k] (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    HasColimitsOfSize.{w, w} (X.cat i) :=
  hasColimitsOfSize_carrier (X.2 i)

/-- No member of a family is equivalent to the category of finite-dimensional vector spaces,
which has no infinite coproducts. -/
theorem not_nonempty_equivalence_fgModuleCat (k : Type w) [Field k] (X : PrOp.Fam.{w} k)
    (i : Fin X.1) : ¬ Nonempty (X.cat i ≌ FGModuleCat.{w} k) := by
  rintro ⟨e⟩
  have := hasColimitsOfSize_carrier (X.2 i)
  have h : HasColimitsOfSize.{w, w} (FGModuleCat.{w} k) :=
    Adjunction.has_colimits_of_equivalence e.inverse
  exact PrTensorLemmas.not_hasCoproducts_fgModuleCat k inferInstance

variable {k : Type w} [CommRing k]

/-! ### Morphisms of families -/

/-- The identity of a family has the identity index map and the identity functor. -/
theorem id_index_functor (X : PrOp.Fam.{w} k) :
    Hom.index (𝟙 X) = some ∧ Hom.functor (𝟙 X) = 𝟭 X.total :=
  ⟨rfl, rfl⟩

/-- The index map of a composite is the composite of the index maps as maps of pointed sets,
and its functor is the composite of the functors. -/
theorem comp_index_functor {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∀ i, Hom.index (f ≫ g) i = (Hom.index f i).bind (Hom.index g)) ∧
      Hom.functor (f ≫ g) = Hom.functor f ⋙ Hom.functor g :=
  ⟨Hom.index_comp f g, rfl⟩

/-- A morphism of families is determined by its index map and its functor. -/
theorem hom_ext {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h₁ : Hom.index f = Hom.index g)
    (h₂ : Hom.functor f = Hom.functor g) : f = g :=
  Hom.ext' h₁ h₂

/-- The `j`-th coordinate of the value of a morphism of families depends only on the
variables whose index is sent to `j`. -/
theorem functor_obj_congr {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (j : Fin Y.1) (x x' : X.total)
    (h : ∀ i, Hom.index f i = some j → x i = x' i) :
    (Hom.functor f).obj x j = (Hom.functor f).obj x' j :=
  Hom.functor_obj_congr f j h

/-- There is no diagonal: a morphism from a one-member family to a family of two categories
has a constant coordinate. -/
theorem exists_forall_functor_obj_eq {C D E : Pr.{w, w, w+1} k}
    (f : Fam.single C ⟶ Fam.pair D E) :
    (∃ d : D.carrier, ∀ x, (Hom.functor f).obj x (0 : Fin 2) = d) ∨
      ∃ e : E.carrier, ∀ x, (Hom.functor f).obj x (1 : Fin 2) = e := by
  obtain ⟨c⟩ := nonempty_carrier C
  by_cases h : Hom.index f 0 = some (0 : Fin 2)
  · refine Or.inr ⟨(Hom.functor f).obj (fun _ => c) (1 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_eq_of_forall_ne f (1 : Fin 2) (fun i => ?_) _ _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h]
    exact fun h' => absurd (Option.some_injective _ h') (by decide)
  · refine Or.inl ⟨(Hom.functor f).obj (fun _ => c) (0 : Fin 2), fun x => ?_⟩
    refine Hom.functor_obj_eq_of_forall_ne f (0 : Fin 2) (fun i => ?_) _ _
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h

/-- The functor of all the variables of a morphism to a one-member family that sends every
index to the index of the target is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_multi {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k}
    (f : X ⟶ Fam.single D) (hf : ∀ i, Hom.index f i = some 0) :
    IsCocontinuousMultilinear k (Hom.multi f) :=
  Hom.isCocontinuousMultilinear_multi f hf

/-- Every functor of all the variables of a family that is cocontinuous and linear in each
variable is the functor of exactly one morphism to the one-member family of its target that
sends every index to the index of the target. -/
theorem existsUnique_multi_eq {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k}
    (G : X.total ⥤ D.carrier) (hG : IsCocontinuousMultilinear k G) :
    ∃! f : X ⟶ Fam.single D, (∀ i, Hom.index f i = some 0) ∧ Hom.multi f = G :=
  ⟨Hom.ofMulti G hG, ⟨fun _ => rfl, rfl⟩, fun _ hf => Hom.eq_of_multi_eq hf.1 (fun _ => rfl) hf.2⟩

/-- The morphisms from the empty family to a one-member family are the objects of its
member. -/
theorem existsUnique_toObj_eq {D : Pr.{w, w, w+1} k} (d : D.carrier) :
    ∃! f : Fam.empty k ⟶ Fam.single D, Hom.toObj f = d :=
  ⟨Hom.ofObj d, rfl, fun f hf => by rw [← Hom.ofObj_toObj f, hf]⟩

/-- The functor of a morphism between one-member families that sends the index to the index
is additive, linear and cocontinuous. -/
theorem additive_linear_preservesColimits_toFunctor {C D : Pr.{w, w, w+1} k}
    (f : Fam.single C ⟶ Fam.single D) (hf : Hom.index f 0 = some 0) :
    (Hom.toFunctor f).Additive ∧ (Hom.toFunctor f).Linear k ∧
      PreservesColimitsOfSize.{w, w} (Hom.toFunctor f) :=
  Hom.additive_linear_preservesColimits_toFunctor f hf

/-- Every additive, linear and cocontinuous functor is the functor of exactly one morphism
between the one-member families that sends the index to the index. -/
theorem existsUnique_toFunctor_eq {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    ∃! f : Fam.single C ⟶ Fam.single D, Hom.index f 0 = some 0 ∧ Hom.toFunctor f = F := by
  refine ⟨Hom.ofFunctor F hF, ⟨rfl, rfl⟩, fun f hf => ?_⟩
  obtain ⟨hf₁, rfl⟩ := hf
  exact (Hom.ofFunctor_toFunctor f hf₁).symm

/-- The functor of a morphism between one-member families that sends the index to the base
point is constant on objects. -/
theorem exists_toFunctor_obj_eq {C D : Pr.{w, w, w+1} k} (f : Fam.single C ⟶ Fam.single D)
    (hf : Hom.index f 0 = none) : ∃ d : D.carrier, ∀ c : C.carrier, (Hom.toFunctor f).obj c = d :=
  Hom.exists_toFunctor_eq_const f hf

/-- The functor of two variables of a morphism from a family of two categories to a
one-member family that sends both indices to the index of the target is additive, linear and
cocontinuous in each variable. -/
theorem additive_linear_preservesColimits_toBifunctor {A B D : Pr.{w, w, w+1} k}
    (f : Fam.pair A B ⟶ Fam.single D) (hf : ∀ i, Hom.index f i = some 0) :
    (∀ a, ((Hom.toBifunctor f).obj a).Additive ∧ ((Hom.toBifunctor f).obj a).Linear k ∧
        PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).obj a)) ∧
      ∀ b, ((Hom.toBifunctor f).flip.obj b).Additive ∧
        ((Hom.toBifunctor f).flip.obj b).Linear k ∧
          PreservesColimitsOfSize.{w, w} ((Hom.toBifunctor f).flip.obj b) :=
  Hom.additive_linear_preservesColimits_toBifunctor f hf

/-- Over a field, a morphism from a family of two categories to a one-member family that
sends both indices to the index of the target has a cocontinuous bilinear functor of two
variables. -/
theorem isCocontinuousBilinear_toBifunctor {K : Type w} [Field K] {A B D : Pr.{w, w, w+1} K}
    (f : Fam.pair A B ⟶ Fam.single D) (hf : ∀ i, Hom.index f i = some 0) :
    IsCocontinuousBilinear K (Hom.toBifunctor f) :=
  Hom.additive_linear_preservesColimits_toBifunctor f hf

/-- Over a field, every cocontinuous bilinear functor is, up to isomorphism, the functor of
two variables of a morphism from the family of its two sources to its target that sends both
indices to the index of the target. -/
theorem exists_toBifunctor_iso {K : Type w} [Field K] {A B D : Pr.{w, w, w+1} K}
    (T : A.carrier ⥤ B.carrier ⥤ D.carrier) (hT : IsCocontinuousBilinear K T) :
    ∃ f : Fam.pair A B ⟶ Fam.single D, (∀ i, Hom.index f i = some 0) ∧
      Nonempty (Hom.toBifunctor f ≅ T) :=
  ⟨Hom.ofBifunctor T hT.2 hT.1, fun _ => rfl, ⟨Hom.toBifunctorOfBifunctorIso T hT.2 hT.1⟩⟩

/-! ### Examples of morphisms -/

/-- The tensor product of modules over `k`, as a morphism from the family of two copies of
the category of modules to the category of modules. -/
noncomputable def tensorHom (k : Type w) [CommRing k] :
    Fam.pair (vect k) (vect k) ⟶ Fam.single (vect k) :=
  Hom.ofBifunctor (curriedTensor (ModuleCat.{w} k))
    (additive_linear_preservesColimits_curriedTensor_flip_obj k)
    (additive_linear_preservesColimits_curriedTensor_obj k)

/-- The morphism of the tensor product of modules sends both indices to the index of the
target, and its functor of two variables sends `(V, W)` to `V ⊗ W`. -/
theorem tensorHom_index_toBifunctor (V W : ModuleCat.{w} k) :
    (∀ i, Hom.index (tensorHom k) i = some 0) ∧
      ((Hom.toBifunctor (tensorHom k)).obj V).obj W = V ⊗ W :=
  ⟨fun _ => rfl, rfl⟩

/-- The functor of two variables of the morphism of the tensor product of modules is the
tensor product. -/
theorem nonempty_toBifunctor_tensorHom_iso :
    Nonempty (Hom.toBifunctor (tensorHom k) ≅ curriedTensor (ModuleCat.{w} k)) :=
  ⟨Hom.toBifunctorOfBifunctorIso _ _ _⟩

/-- For an algebra `A` over a field `K`, the functor that views an `A`-module as a vector
space over `K`, as a morphism from the category of `A`-modules to the category of vector
spaces. -/
noncomputable def forgetHom (K : Type w) [Field K] (A : Type w) [Ring A] [Algebra K A] :
    Fam.single (moduleCat K A) ⟶ Fam.single (vect K) :=
  Hom.ofFunctor (ModuleCat.restrictScalars.{w} (algebraMap K A))
    (additive_linear_preservesColimits_restrictScalars_algebraMap K A)

/-- The functor of the morphism `forgetHom K A` is the restriction of scalars to `K`. -/
theorem toFunctor_forgetHom (K : Type w) [Field K] (A : Type w) [Ring A] [Algebra K A] :
    Hom.toFunctor (forgetHom K A) = ModuleCat.restrictScalars.{w} (algebraMap K A) :=
  rfl

/-- The projection of a family to its `i`-th member has the evaluation at `i` as its functor
of all the variables; its index map sends `i` to the index of the target and the other
indices to the base point. -/
theorem multi_index_proj (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    Hom.multi (Hom.proj X i) = Pi.eval (fun j => X.cat j) i ∧
      ∀ j, Hom.index (Hom.proj X i) j = if j = i then some 0 else none :=
  ⟨rfl, Hom.index_proj X i⟩

/-- The projection `(V, W) ↦ V` of two copies of the category of modules over a nonzero ring
is not the functor of a morphism that sends both indices to the index of the target: it is
not additive in `W`. -/
theorem not_exists_multi_eq_eval [Nontrivial k] :
    ¬ ∃ f : Fam.pair (vect k) (vect k) ⟶ Fam.single (vect k), (∀ i, Hom.index f i = some 0) ∧
      Hom.multi f = Pi.eval (fun i => (Fam.pair (vect k) (vect k)).cat i) (0 : Fin 2) := by
  rintro ⟨f, hf, h⟩
  have hG := Hom.isCocontinuousMultilinear_multi f hf
  rw [h] at hG
  let x : (Fam.pair (vect k) (vect k)).total :=
    (pairFunctor (vect k) (vect k)).obj (ModuleCat.of k k, ModuleCat.of k k)
  have e : (PrTensor.single x (1 : Fin 2) ⋙
      Pi.eval (fun i => (Fam.pair (vect k) (vect k)).cat i) (0 : Fin 2) :
        ModuleCat.{w} k ⥤ ModuleCat.{w} k) =
          (Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k) :=
    single_comp_eval_of_ne x (by decide : (1 : Fin 2) ≠ 0)
  have h₁ : ((Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k)).Additive :=
    (congrArg (fun F : ModuleCat.{w} k ⥤ ModuleCat.{w} k => F.Additive) e).mp (hG 1 x).1
  have h₂ : 𝟙 (ModuleCat.of k k) = 0 :=
    ((Functor.const (ModuleCat.{w} k)).obj (ModuleCat.of k k)).map_zero (ModuleCat.of k k)
      (ModuleCat.of k k)
  exact one_ne_zero (congrArg (fun g => g.hom (1 : k)) h₂)

/-- The morphisms between two families of `n` categories whose index map is the identity are
the families of `n` additive, linear and cocontinuous functors. -/
theorem existsUnique_hom_of_forall_functor {n : ℕ} (C D : Fin n → Pr.{w, w, w+1} k)
    (F : ∀ i, (C i).carrier ⥤ (D i).carrier)
    (hF : ∀ i, (F i).Additive ∧ (F i).Linear k ∧ PreservesColimitsOfSize.{w, w} (F i)) :
    ∃! f : Fam.of C ⟶ Fam.of D, Hom.index f = some ∧ Hom.functor f = Functor.pi F := by
  obtain ⟨f, hf₁, hf₂⟩ := Hom.exists_functor_eq_pi C D F hF
  exact ⟨f, ⟨hf₁, hf₂⟩, fun g hg => Hom.ext' (hg.1.trans hf₁.symm) (hg.2.trans hf₂.symm)⟩

/-- Every morphism from a family `X` to a one-member family whose index map sends `i` to the
index of the target and the other indices to the base point is the composite of the projection
of `X` to its `i`-th member and exactly one morphism from the `i`-th member that sends the
index to the index. -/
theorem existsUnique_proj_comp_eq (X : PrOp.Fam.{w} k) (i : Fin X.1) {D : Pr.{w, w, w+1} k}
    (g : X ⟶ Fam.single D) (hg : ∀ j, Hom.index g j = if j = i then some 0 else none) :
    ∃! h : Fam.single (X.2 i) ⟶ Fam.single D, Hom.index h 0 = some 0 ∧ Hom.proj X i ≫ h = g :=
  Hom.existsUnique_proj_comp_eq X i g hg

/-- A morphism of families is determined by its composites with the projections of its target
to its members. -/
theorem hom_ext_proj {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y}
    (h : ∀ j, f ≫ Hom.proj Y j = g ≫ Hom.proj Y j) : f = g :=
  Hom.ext_proj h

/-! ### Isomorphisms of morphisms of families -/

/-- Two morphisms of families are isomorphic exactly when they have the same index map and
naturally isomorphic functors. -/
theorem nonempty_hom_iff {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) :
    Nonempty (f ⟶ g) ↔
      Hom.index f = Hom.index g ∧ Nonempty (Hom.functor f ≅ Hom.functor g) :=
  Fam.nonempty_hom_iff f g

/-! ### Vertices, edges and 2-simplices -/

/-- The vertices of `PrOp k` are the finite families of categories. -/
theorem bijective_vertex :
    Function.Bijective (vertex : PrOp.Fam.{w} k → (PrOp.{w} k) _⦋0⦌) :=
  ⟨vertex_injective, fun v => ⟨family v, vertex_family v⟩⟩

/-- Every edge of `PrOp k` is the edge of a morphism of families. -/
theorem exists_edge_eq (E : (PrOp.{w} k) _⦋1⦌) :
    ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), edge f = E :=
  ⟨_, _, hom E, edge_hom E⟩

/-- Distinct morphisms of families give distinct edges. -/
theorem injective_edge {X Y : PrOp.Fam.{w} k} :
    Function.Injective (edge : (X ⟶ Y) → (PrOp.{w} k) _⦋1⦌) :=
  edge_injective

/-- The edge of a morphism of families goes from the vertex of its source to the vertex of
its target, and the degenerate edge at the vertex of a family is the edge of the identity. -/
theorem δ_edge_σ_vertex {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (PrOp.{w} k).δ 1 (edge f) = vertex X ∧ (PrOp.{w} k).δ 0 (edge f) = vertex Y ∧
      (PrOp.{w} k).σ 0 (vertex X) = edge (𝟙 X) :=
  ⟨δ_one_edge f, δ_zero_edge f, σ_zero_vertex X⟩

/-- There is a 2-simplex of `PrOp k` whose edges from the vertex `0` to `1`, from `1` to `2`
and from `0` to `2` are the edges of `f`, `g` and `h` if and only if `h` has the index map of
the composite of `f` and `g` and a functor naturally isomorphic to the composite of their
functors. -/
theorem exists_two_simplex_iff_comp {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge f ∧ (PrOp.{w} k).δ 0 σ = edge g ∧
        (PrOp.{w} k).δ 1 σ = edge h) ↔
      Hom.index h = Hom.index (f ≫ g) ∧
        Nonempty (Hom.functor h ≅ Hom.functor f ⋙ Hom.functor g) :=
  PrOp.exists_two_simplex_iff_comp f g h

/-- The 2-simplices of `PrOp k` carry natural isomorphisms: if `h` has the index map of the
composite of `f` and `g`, the 2-simplices whose edges are the edges of `f`, `g` and `h` correspond
to the natural isomorphisms from the functor of `h` to the composite of the functors of `f` and
`g`. -/
theorem nonempty_iso_equiv_two_simplex {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) (hi : Hom.index h = Hom.index (f ≫ g)) :
    Nonempty ((Hom.functor h ≅ Hom.functor f ⋙ Hom.functor g) ≃
      {σ : (PrOp.{w} k) _⦋2⦌ // (PrOp.{w} k).δ 2 σ = edge f ∧ (PrOp.{w} k).δ 0 σ = edge g ∧
        (PrOp.{w} k).δ 1 σ = edge h}) := by
  have hi' : h.1.1 = (f ≫ g).1.1 := funext fun o => by
    cases o with
    | none => exact h.2.1.trans (f ≫ g).2.1.symm
    | some i => exact congrFun hi i
  refine ⟨Equiv.ofBijective (fun a => ⟨triangle f g (h := h) ⟨a, hi'⟩, δ_two_triangle f g _,
    δ_zero_triangle f g _, δ_one_triangle f g _⟩) ⟨fun a b hab => ?_, ?_⟩⟩
  · exact congrArg Subtype.val (triangle_injective f g (congrArg Subtype.val hab))
  · rintro ⟨σ, h2, h0, h1⟩
    obtain ⟨e, he, rfl⟩ := CoherentNerve.exists_eq_triangle f g σ h2 h0
    have h1' := (Equiv.symm_apply_eq _).1
      (edge_injective ((CoherentNerve.δ_one_triangle f g e he).symm.trans h1))
    have hA : (e : ComposableArrows (X ⟶ Z) 1).obj 0 = h :=
      congrArg (fun s : ComposableArrows (X ⟶ Z) 0 => s.obj 0) (h1'.trans (homEquiv'_eq h))
    have hB : (e : ComposableArrows (X ⟶ Z) 1).obj 1 = f ≫ g :=
      congrArg (fun s : ComposableArrows (X ⟶ Z) 0 => s.obj 0) (he.trans (homEquiv'_eq (f ≫ g)))
    obtain ⟨A, B, a, rfl⟩ := ComposableArrows.mk₁_surjective (C := X ⟶ Z) e
    obtain rfl : A = h := hA
    obtain rfl : B = f ≫ g := hB
    exact ⟨a.1, rfl⟩

/-- The 3-simplices of `PrOp k` carry an equation: the 2-simplices of four natural isomorphisms on
the vertices of a tetrahedron are the faces of a 3-simplex if and only if the two isomorphisms from
the functor of the long edge to the composite of the three short ones agree. -/
theorem exists_three_simplex_iff {X₀ X₁ X₂ X₃ : PrOp.Fam.{w} k} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂}
    {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃} (a : f₀₂ ⟶ f₀₁ ≫ f₁₂)
    (b : f₁₃ ⟶ f₁₂ ≫ f₂₃) (c : f₀₃ ⟶ f₀₂ ≫ f₂₃) (d : f₀₃ ⟶ f₀₁ ≫ f₁₃) :
    (∃ σ : (PrOp.{w} k) _⦋3⦌, (PrOp.{w} k).δ 3 σ = triangle f₀₁ f₁₂ a ∧
        (PrOp.{w} k).δ 0 σ = triangle f₁₂ f₂₃ b ∧ (PrOp.{w} k).δ 1 σ = triangle f₀₂ f₂₃ c ∧
          (PrOp.{w} k).δ 2 σ = triangle f₀₁ f₁₃ d) ↔
      ∀ x, c.1.hom.app x ≫ (Hom.functor f₂₃).map (a.1.hom.app x) =
        d.1.hom.app x ≫ b.1.hom.app ((Hom.functor f₀₁).obj x) :=
  PrOp.exists_three_simplex_iff a b c d

/-- Two morphisms of families are homotopic edges of `PrOp k` if and only if they have the
same index map and naturally isomorphic functors. -/
theorem exists_two_simplex_iff {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 0 σ = edge (𝟙 Y) ∧ (PrOp.{w} k).δ 1 σ = edge f ∧
        (PrOp.{w} k).δ 2 σ = edge g) ↔
      Hom.index f = Hom.index g ∧ Nonempty (Hom.functor f ≅ Hom.functor g) :=
  PrOp.exists_two_simplex_iff f g

/-- Over a nonzero ring there is a 2-simplex of `PrOp k` whose edge from the vertex `1` to
the vertex `2` is degenerate and whose two other edges are distinct: the edges of two
isomorphic and distinct modules, seen as morphisms from the empty family.  In the nerve of a
category there is no such simplex. -/
theorem exists_two_simplex_δ_ne [Nontrivial k] :
    ∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 1 σ ≠ (PrOp.{w} k).δ 2 σ ∧
      (PrOp.{w} k).δ 0 σ = (PrOp.{w} k).σ 0 ((PrOp.{w} k).δ 0 ((PrOp.{w} k).δ 0 σ)) := by
  let f : Fam.empty k ⟶ Fam.single (vect k) := Hom.ofObj (D := vect k) (shiftedSelf k)
  let g : Fam.empty k ⟶ Fam.single (vect k) := Hom.ofObj (D := vect k) (ModuleCat.of k k)
  obtain ⟨σ, h0, h1, h2⟩ := (PrOp.exists_two_simplex_iff f g).2
    ⟨rfl, (Hom.nonempty_functor_iso_iff f g).2 ⟨(Functor.const _).mapIso (shiftedSelfIso k)⟩⟩
  refine ⟨σ, ?_, ?_⟩
  · rw [h1, h2]
    intro h
    exact shiftedSelf_ne k (congrArg Hom.toObj (edge_injective h))
  · rw [h0, δ_zero_edge, σ_zero_vertex]

/-- The tensor product of modules is symmetric: there is a 2-simplex of `PrOp k` whose edges
are the exchange of the two copies of the category of modules, the tensor product and the
tensor product. -/
theorem exists_two_simplex_swap_tensorHom :
    ∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge (Hom.swap (vect k) (vect k)) ∧
      (PrOp.{w} k).δ 0 σ = edge (tensorHom k) ∧ (PrOp.{w} k).δ 1 σ = edge (tensorHom k) := by
  refine (PrOp.exists_two_simplex_iff_comp _ _ _).2 ⟨funext fun i => ?_, ?_⟩
  · fin_cases i <;> rfl
  · rw [← Hom.functor_comp]
    refine (Hom.nonempty_functor_iso_iff _ _).2 ⟨?_⟩
    refine NatIso.ofComponents
      (fun x => β_ (show ModuleCat.{w} k from x (0 : Fin 2))
        (show ModuleCat.{w} k from x (1 : Fin 2))) ?_
    intro x y f
    let x₀ : ModuleCat.{w} k := x (0 : Fin 2)
    let x₁ : ModuleCat.{w} k := x (1 : Fin 2)
    let y₀ : ModuleCat.{w} k := y (0 : Fin 2)
    let y₁ : ModuleCat.{w} k := y (1 : Fin 2)
    let f₀ : x₀ ⟶ y₀ := f (0 : Fin 2)
    let f₁ : x₁ ⟶ y₁ := f (1 : Fin 2)
    change (f₀ ▷ x₁ ≫ y₀ ◁ f₁) ≫ (β_ y₀ y₁).hom = (β_ x₀ x₁).hom ≫ (f₁ ▷ x₀ ≫ y₁ ◁ f₀)
    rw [Category.assoc, BraidedCategory.braiding_naturality_right,
      BraidedCategory.braiding_naturality_left_assoc, whisker_exchange]

/-- The simplicial set `PrOp k` is a quasicategory. -/
theorem quasicategory : SSet.Quasicategory (PrOp.{w} k) :=
  inferInstance

/-! ### The structure map -/

/-- The structure map sends the vertex of a family with `n` members to the pointed set
`⟨n⟩`. -/
theorem proj_app_vertex (X : PrOp.Fam.{w} k) :
    (proj k).app _ (vertex X) = InfinityCat.NFin.pt X.1 :=
  PrOp.proj_app_vertex (vertex X)

/-- The structure map sends the edge of a morphism of families to its index map. -/
theorem proj_app_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (proj k).app (op ⦋1⦌) (edge f) =
      ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of X.1) (X₁ := InfinityCat.FinPtd.of Y.1)
        (Hom.index f) :=
  PrOp.proj_app_edge f

/-- The structure map sends the simplex of a chain of composable morphisms of families to the
chain of their index maps. -/
theorem proj_app_ofNerve_app {d : ℕ} (x : ComposableArrows (PrOp.Fam.{w} k) d) :
    (proj k).app (op ⦋d⦌) ((CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋d⦌) x) =
      x ⋙ PrOp.Fam.indexFunctor k :=
  PrOp.proj_app_ofNerve_app x

/-- The structure map sends the edge of the projection of a family to its `i`-th member to
the edge `ρ^i` of the nerve of pointed finite sets. -/
theorem proj_app_edge_proj (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    (proj k).app (op ⦋1⦌) (edge (Hom.proj X i)) = (InfinityCat.NFin.rho X.1 i).edge := by
  rw [PrOp.proj_app_edge]
  exact congrArg (fun α => ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of X.1)
    (X₁ := InfinityCat.FinPtd.of 1) α) (funext (Hom.index_proj X i))

/-- The structure map sends the edge of the tensor product of modules to the edge of the map
from `⟨2⟩` to `⟨1⟩` that sends both points to the point. -/
theorem proj_app_edge_tensorHom :
    (proj k).app (op ⦋1⦌) (edge (tensorHom k)) = (InfinityCat.NFin.fold 2).edge :=
  PrOp.proj_app_edge (tensorHom k)

/-- The vertices of `PrOp k` over the pointed set `⟨1⟩` are the vertices of the families with
one member. -/
theorem proj_app_eq_pt_one_iff (v : (PrOp.{w} k) _⦋0⦌) :
    (proj k).app _ v = InfinityCat.NFin.pt 1 ↔
      ∃ C : Pr.{w, w, w+1} k, v = vertex (Fam.single C) :=
  ⟨exists_eq_vertex_single_of_proj_app_eq v, fun ⟨_, hC⟩ => hC ▸ PrOp.proj_app_vertex _⟩

/-- The structure map of `PrOp k` is an inner fibration. -/
theorem innerFibration_proj : SSet.InnerFibration (proj.{w} k) :=
  PrOp.innerFibration_proj

/-! ### The Deligne–Kelly product -/

/-- Let `T` exhibit `P` as a Deligne–Kelly product of `A` and `B`.  Every morphism `g` from
the family `(A, B)` to a one-member family that sends both indices to the index of the target
is a composite, in a 2-simplex of `PrOp K`, of the morphism of `T` and a morphism from `(P)`
that sends the index to the index. -/
theorem exists_two_simplex_of_isDeligneKellyProduct {K : Type w} [Field K]
    {A B P D : Pr.{w, w, w+1} K} (T : A.carrier ⥤ B.carrier ⥤ P.carrier)
    (hT : IsDeligneKellyProduct K T) (g : Fam.pair A B ⟶ Fam.single D)
    (hg : ∀ i, Hom.index g i = some 0) :
    ∃ h : Fam.single P ⟶ Fam.single D, Hom.index h 0 = some 0 ∧
      ∃ σ : (PrOp.{w} K) _⦋2⦌,
        (PrOp.{w} K).δ 2 σ = edge (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
          hT.isCocontinuousBilinear.1) ∧
        (PrOp.{w} K).δ 0 σ = edge h ∧ (PrOp.{w} K).δ 1 σ = edge g :=
  PrOp.exists_two_simplex_of_isDeligneKellyProduct T hT g hg

/-- Let `T` exhibit `P` as a Deligne–Kelly product of `A` and `B`, and let `g` be a morphism
from the family `(A, B)` to a one-member family that sends both indices to the index of the
target.  Two morphisms `h` and `h'` from `(P)` of which `g` is a composite with the morphism
of `T`, in 2-simplices `σ` and `σ'` of `PrOp K`, are homotopic edges. -/
theorem exists_two_simplex_edge_id_of_isDeligneKellyProduct {K : Type w} [Field K]
    {A B P D : Pr.{w, w, w+1} K} (T : A.carrier ⥤ B.carrier ⥤ P.carrier)
    (hT : IsDeligneKellyProduct K T) (g : Fam.pair A B ⟶ Fam.single D)
    (hg : ∀ i, Hom.index g i = some 0) (h h' : Fam.single P ⟶ Fam.single D)
    (σ σ' : (PrOp.{w} K) _⦋2⦌)
    (hσ : (PrOp.{w} K).δ 2 σ = edge (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1) ∧
      (PrOp.{w} K).δ 0 σ = edge h ∧ (PrOp.{w} K).δ 1 σ = edge g)
    (hσ' : (PrOp.{w} K).δ 2 σ' = edge (Hom.ofBifunctor T hT.isCocontinuousBilinear.2
        hT.isCocontinuousBilinear.1) ∧
      (PrOp.{w} K).δ 0 σ' = edge h' ∧ (PrOp.{w} K).δ 1 σ' = edge g) :
    ∃ τ : (PrOp.{w} K) _⦋2⦌, (PrOp.{w} K).δ 0 τ = edge (𝟙 (Fam.single D)) ∧
      (PrOp.{w} K).δ 1 τ = edge h ∧ (PrOp.{w} K).δ 2 τ = edge h' := by
  obtain ⟨hi, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp _ h g).1 ⟨σ, hσ⟩
  obtain ⟨hi', ⟨e'⟩⟩ := (PrOp.exists_two_simplex_iff_comp _ h' g).1 ⟨σ', hσ'⟩
  have hh : Hom.index h 0 = some 0 := ((congrFun hi 0).symm.trans (hg 0)).symm ▸ rfl
  have hh' : Hom.index h' 0 = some 0 := ((congrFun hi' 0).symm.trans (hg 0)).symm ▸ rfl
  refine (PrOp.exists_two_simplex_iff h h').2 ⟨funext fun i => ?_,
    PrOp.nonempty_functor_iso_of_isDeligneKellyProduct T hT h h' hh hh' ⟨e.symm ≪≫ e'⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hh, hh']

/-- Over a field `K`, the tensor product exhibits the category of vector spaces as a
Deligne–Kelly product of two copies of itself. -/
theorem isDeligneKellyProduct_curriedTensor (K : Type w) [Field K] :
    IsDeligneKellyProduct K (curriedTensor (ModuleCat.{w} K)) :=
  have := isLocallyPresentable_moduleCat K
  PrTensorLemmas.isDeligneKellyProduct_of_unit K _
    (isPrTensor_moduleCat K).isCocontinuousBilinear_curriedTensor
    (leftUnitorNatIso (ModuleCat.{w} K))

/-- Over a field `K`, every morphism from the family of two copies of the category of vector
spaces to a one-member family that sends both indices to the index of the target is a
composite, in a 2-simplex of `PrOp K`, of the morphism of the tensor product and a morphism
from the category of vector spaces. -/
theorem exists_two_simplex_tensorHom {K : Type w} [Field K] {D : Pr.{w, w, w+1} K}
    (g : Fam.pair (vect K) (vect K) ⟶ Fam.single D) (hg : ∀ i, Hom.index g i = some 0) :
    ∃ h : Fam.single (vect K) ⟶ Fam.single D, Hom.index h 0 = some 0 ∧
      ∃ σ : (PrOp.{w} K) _⦋2⦌, (PrOp.{w} K).δ 2 σ = edge (tensorHom K) ∧
        (PrOp.{w} K).δ 0 σ = edge h ∧ (PrOp.{w} K).δ 1 σ = edge g :=
  PrOp.exists_two_simplex_of_isDeligneKellyProduct (A := vect K) (B := vect K) (P := vect K)
    (curriedTensor (ModuleCat.{w} K)) (isDeligneKellyProduct_curriedTensor K) g hg

end OperadSanity

end PrTensor
