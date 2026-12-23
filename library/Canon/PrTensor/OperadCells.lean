/-
Families, morphisms of families and simplices of the simplicial set of locally presentable
linear categories, from categories, functors and natural isomorphisms.
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Data.Fin.VecNotation
import Canon.PrTensor.Operad

/-!
# Cells of the ∞-operad of locally presentable linear categories

The simplicial set `PrTensor.PrOp k` is the coherent nerve of the (2,1)-category
`PrTensor.PrOp.Fam k` of finite families of locally presentable `k`-linear categories.  This
file gives the families, the morphisms of families and the simplices of `PrOp k` that come
from categories, functors and natural isomorphisms, and reads them back.

## Main definitions

* `PrOp.Fam.of`, `PrOp.Fam.single`, `PrOp.Fam.pair`, `PrOp.Fam.triple`, `PrOp.Fam.empty`: the
  family of given categories.
* `PrOp.Fam.Hom.mk'`: the morphism of families with a given index map and given functors of
  several variables.
* `PrOp.Fam.Hom.ofMulti`, and its special cases `ofObj`, `ofFunctor`, `ofBifunctor`,
  `ofTrifunctor`: the morphism to a one-member family defined by a functor of several
  variables; `PrOp.Fam.Hom.multi`, `toObj`, `toFunctor`, `toBifunctor` read it back.
* `PrOp.Fam.Hom.reindex`, `PrOp.Fam.Hom.proj`: the morphisms that select and reorder the
  members of a family.
* `PrOp.Fam.Hom.homMk`, `PrOp.Fam.homEdge`: the isomorphism of morphisms of families defined
  by a natural isomorphism, and the edge of the mapping object that it gives.
* `PrOp.vertex`, `PrOp.edge`: vertices and edges of `PrOp k`; `PrOp.hom` reads the morphism
  of families of an edge back.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

/-! ### Families -/

/-- The family of the categories `C 0, …, C (n - 1)`. -/
abbrev of {n : ℕ} (C : Fin n → Pr.{w, w, w+1} k) : PrOp.Fam.{w} k :=
  ⟨n, C⟩

variable (k) in
/-- The empty family. -/
abbrev empty : PrOp.Fam.{w} k :=
  ⟨0, ![]⟩

/-- The family with the single member `C`. -/
abbrev single (C : Pr.{w, w, w+1} k) : PrOp.Fam.{w} k :=
  ⟨1, fun _ => C⟩

/-- The family of the two categories `A` and `B`, in this order. -/
abbrev pair (A B : Pr.{w, w, w+1} k) : PrOp.Fam.{w} k :=
  ⟨2, ![A, B]⟩

/-- The family of the three categories `A`, `B` and `C`, in this order. -/
abbrev triple (A B C : Pr.{w, w, w+1} k) : PrOp.Fam.{w} k :=
  ⟨3, ![A, B, C]⟩

/-! ### Morphisms of families from functors of several variables -/

/-- The morphism of families defined by a map `α` from the indices of `X` to the indices of
`Y` with a base point added and, for every index `j` of `Y`, a functor `G j` of the variables
`i` with `α i = j` that is cocontinuous and linear in each variable. -/
def Hom.mk' {X Y : PrOp.Fam.{w} k} (α : Fin X.1 → Option (Fin Y.1))
    (G : ∀ j : Fin Y.1, (∀ i : {i : Fin X.1 // α i = some j}, X.cat i.1) ⥤ Y.cat j)
    (hG : ∀ j, IsCocontinuousMultilinear k (G j)) : X ⟶ Y :=
  ⟨(fun o => o.bind α, Functor.pi' fun j => Pi.comap (fun i => X.cat i) Subtype.val ⋙ G j),
    rfl, fun j => ⟨G j, hG j, rfl⟩⟩

theorem ofMulti_mem {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (G : X.total ⥤ D.carrier)
    (hG : IsCocontinuousMultilinear k G) (j : Fin 1) :
    ∃ G' : (∀ i : {i : Fin X.1 // (some i).map (fun _ => (0 : Fin 1)) = some j}, X.cat i.1) ⥤
        D.carrier, IsCocontinuousMultilinear k G' ∧
      (Functor.pi' fun _ : Fin 1 => G) ⋙ Pi.eval _ j =
        Pi.comap (fun i => X.cat i) Subtype.val ⋙ G' := by
  have hj : ∀ i : Fin X.1, (some i).map (fun _ => (0 : Fin 1)) = some j := fun i =>
    congrArg some (Subsingleton.elim _ _)
  refine ⟨Pi.comap (fun i : {i : Fin X.1 // (some i).map (fun _ => (0 : Fin 1)) = some j} =>
    X.cat i.1) (fun i => ⟨i, hj i⟩) ⋙ G, ?_, rfl⟩
  rintro ⟨i, hi⟩ x
  rw [← Functor.assoc, single_comp_comap x (ι := fun i : Fin X.1 =>
    (⟨i, hj i⟩ : {i : Fin X.1 // (some i).map (fun _ => (0 : Fin 1)) = some j}))
    (fun a b hab => congrArg Subtype.val hab) i]
  exact hG i _

/-- The morphism from a family `X` to the family with the single member `D` defined by a
functor `G` of all the variables of `X` that is cocontinuous and linear in each variable.  Its
index map sends every index of `X` to the index of `D`. -/
def Hom.ofMulti {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (G : X.total ⥤ D.carrier)
    (hG : IsCocontinuousMultilinear k G) : X ⟶ single D :=
  ⟨(fun o => o.map fun _ => (0 : Fin 1), Functor.pi' fun _ : Fin 1 => G), rfl,
    ofMulti_mem G hG⟩

/-- The functor of all the variables of `X` that underlies a morphism from `X` to a family
with a single member `D`: the functor of the morphism, with values in the product of the
one-member family, followed by the projection to `D`. -/
def Hom.multi {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (f : X ⟶ single D) :
    X.total ⥤ D.carrier :=
  Hom.functor f ⋙ Pi.eval (fun _ : Fin 1 => D.carrier) 0

/-- The morphism from the empty family to the family with the single member `D` defined by
an object of `D`. -/
def Hom.ofObj {D : Pr.{w, w, w+1} k} (d : D.carrier) : empty k ⟶ single D :=
  Hom.ofMulti ((Functor.const (empty k).total).obj d) fun i => i.elim0

/-- The object of `D` that a morphism from the empty family to the family with the single
member `D` stands for. -/
def Hom.toObj {D : Pr.{w, w, w+1} k} (f : empty k ⟶ single D) : D.carrier :=
  (Hom.multi f).obj fun i => i.elim0

theorem isCocontinuousMultilinear_eval_comp {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    IsCocontinuousMultilinear k
      (Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙ F : (single C).total ⥤ D.carrier) := by
  intro i x
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨h₁, h₂, h₃⟩ := hF
  rw [← Functor.assoc, single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The morphism between one-member families defined by a functor that is additive,
`k`-linear and cocontinuous. -/
def Hom.ofFunctor {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) : single C ⟶ single D :=
  Hom.ofMulti (Pi.eval (fun i => (single C).cat i) (0 : Fin 1) ⋙ F)
    (isCocontinuousMultilinear_eval_comp F hF)

/-- The functor from `C` to `D` that underlies a morphism between the one-member families of
`C` and of `D`. -/
def Hom.toFunctor {C D : Pr.{w, w, w+1} k} (f : single C ⟶ single D) : C.carrier ⥤ D.carrier :=
  (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (single C).total) ⋙ Hom.multi f

/-- The functor of two variables `(a, b) ↦ T a b`, as a functor on the product of the family
of the two categories `A` and `B`. -/
def uncurry₂ {A B D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ D.carrier) :
    (pair A B).total ⥤ D.carrier :=
  Functor.prod'
    (Pi.eval (fun i => (pair A B).cat i) (0 : Fin 2) : (pair A B).total ⥤ A.carrier)
    (Pi.eval (fun i => (pair A B).cat i) (1 : Fin 2) : (pair A B).total ⥤ B.carrier) ⋙
      Functor.uncurry.obj T

theorem isCocontinuousMultilinear_uncurry₂ {A B D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (h₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (h₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a)) :
    IsCocontinuousMultilinear k (uncurry₂ T) := by
  refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
  fin_cases i
  · obtain ⟨h, h', h''⟩ := h₁ (x 1)
    exact ⟨T.flip.obj (x 1), h, h', h'', ⟨NatIso.ofComponents (fun a => Iso.refl _)
      fun f => bifunctor_map_fst T f (x 1)⟩⟩
  · obtain ⟨h, h', h''⟩ := h₂ (x 0)
    exact ⟨T.obj (x 0), h, h', h'', ⟨NatIso.ofComponents (fun a => Iso.refl _)
      fun f => bifunctor_map_snd T (x 0) f⟩⟩

/-- The morphism from the family of the two categories `A` and `B` to the family with the
single member `D` defined by a functor of two variables, in curried form, that is additive,
`k`-linear and cocontinuous in the first variable, for every object of `B`, and in the second
variable, for every object of `A`. -/
def Hom.ofBifunctor {A B D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (h₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (h₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a)) : pair A B ⟶ single D :=
  Hom.ofMulti (uncurry₂ T) (isCocontinuousMultilinear_uncurry₂ T h₁ h₂)

/-- The functor from the product of two categories `A` and `B` to the product of the family
of the two categories `A` and `B`, which sends `(a, b)` to the family `(a, b)`. -/
def pairFunctor (A B : Pr.{w, w, w+1} k) : A.carrier × B.carrier ⥤ (pair A B).total :=
  Functor.pi' fun i => match i with
    | 0 => CategoryTheory.Prod.fst A.carrier B.carrier
    | 1 => CategoryTheory.Prod.snd A.carrier B.carrier

/-- The functor of two variables, in curried form, that underlies a morphism from the family
of the two categories `A` and `B` to the family with the single member `D`. -/
def Hom.toBifunctor {A B D : Pr.{w, w, w+1} k} (f : pair A B ⟶ single D) :
    A.carrier ⥤ B.carrier ⥤ D.carrier :=
  Functor.curry.obj (pairFunctor A B ⋙ Hom.multi f)

/-- The functor of three variables `(a, b, c) ↦ T a b c`, as a functor on the product of the
family of the three categories `A`, `B` and `C`. -/
def uncurry₃ {A B C D : Pr.{w, w, w+1} k} (T : A.carrier ⥤ B.carrier ⥤ C.carrier ⥤ D.carrier) :
    (triple A B C).total ⥤ D.carrier :=
  Functor.prod' (Functor.prod'
    (Pi.eval (fun i => (triple A B C).cat i) (0 : Fin 3) : (triple A B C).total ⥤ A.carrier)
    (Pi.eval (fun i => (triple A B C).cat i) (1 : Fin 3) : (triple A B C).total ⥤ B.carrier))
    (Pi.eval (fun i => (triple A B C).cat i) (2 : Fin 3) : (triple A B C).total ⥤ C.carrier) ⋙
      Functor.uncurry.obj (Functor.uncurry.obj T)

theorem isCocontinuousMultilinear_uncurry₃ {A B C D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ C.carrier ⥤ D.carrier)
    (h₁ : ∀ b c, ((T.flip.obj b).flip.obj c).Additive ∧ ((T.flip.obj b).flip.obj c).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.flip.obj b).flip.obj c))
    (h₂ : ∀ a c, ((T.obj a).flip.obj c).Additive ∧ ((T.obj a).flip.obj c).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.obj a).flip.obj c))
    (h₃ : ∀ a b, ((T.obj a).obj b).Additive ∧ ((T.obj a).obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.obj a).obj b)) :
    IsCocontinuousMultilinear k (uncurry₃ T) := by
  refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
  fin_cases i
  · obtain ⟨h, h', h''⟩ := h₁ (x 1) (x 2)
    exact ⟨(T.flip.obj (x 1)).flip.obj (x 2), h, h', h'',
      ⟨NatIso.ofComponents (fun a => Iso.refl _) fun f => trifunctor_map_fst T f (x 1) (x 2)⟩⟩
  · obtain ⟨h, h', h''⟩ := h₂ (x 0) (x 2)
    exact ⟨(T.obj (x 0)).flip.obj (x 2), h, h', h'',
      ⟨NatIso.ofComponents (fun a => Iso.refl _) fun f => trifunctor_map_snd T (x 0) f (x 2)⟩⟩
  · obtain ⟨h, h', h''⟩ := h₃ (x 0) (x 1)
    exact ⟨(T.obj (x 0)).obj (x 1), h, h', h'',
      ⟨NatIso.ofComponents (fun a => Iso.refl _) fun f => trifunctor_map_thd T (x 0) (x 1) f⟩⟩

/-- The morphism from the family of the three categories `A`, `B` and `C` to the family with
the single member `D` defined by a functor of three variables, in curried form, that is
additive, `k`-linear and cocontinuous in each variable, the two others being fixed. -/
def Hom.ofTrifunctor {A B C D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ C.carrier ⥤ D.carrier)
    (h₁ : ∀ b c, ((T.flip.obj b).flip.obj c).Additive ∧ ((T.flip.obj b).flip.obj c).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.flip.obj b).flip.obj c))
    (h₂ : ∀ a c, ((T.obj a).flip.obj c).Additive ∧ ((T.obj a).flip.obj c).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.obj a).flip.obj c))
    (h₃ : ∀ a b, ((T.obj a).obj b).Additive ∧ ((T.obj a).obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} ((T.obj a).obj b)) : triple A B C ⟶ single D :=
  Hom.ofMulti (uncurry₃ T) (isCocontinuousMultilinear_uncurry₃ T h₁ h₂ h₃)

/-! ### Morphisms that select and reorder the members of a family -/

theorem reindex_mem (X : PrOp.Fam.{w} k) {n : ℕ} (ι : Fin n → Fin X.1)
    (hι : Function.Injective ι) (j : Fin n) :
    ∃ G : (∀ i : {i : Fin X.1 // Function.partialInv ι i = some j}, X.cat i.1) ⥤ X.cat (ι j),
      IsCocontinuousMultilinear k G ∧
        Pi.comap (fun i => X.cat i) ι ⋙ Pi.eval (fun j => X.cat (ι j)) j =
          Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
  have hj : Function.partialInv ι (ι j) = some j := Function.partialInv_left hι j
  refine ⟨Pi.eval (fun i : {i : Fin X.1 // Function.partialInv ι i = some j} => X.cat i.1)
    ⟨ι j, hj⟩, fun i x => ?_, rfl⟩
  obtain rfl : i = ⟨ι j, hj⟩ := Subtype.ext ((hι.isPartialInv _ _).1 i.2).symm
  rw [single_comp_eval_self]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The morphism that selects and reorders members of a family: for an injective map `ι` from
`{0, …, n - 1}` to the indices of `X`, the morphism from `X` to the family of the categories
`X (ι 0), …, X (ι (n - 1))` whose functor sends `(x_i)` to `(x_{ι j})`.  Its index map sends
`ι j` to `j` and the indices outside the range of `ι` to the base point. -/
noncomputable def Hom.reindex (X : PrOp.Fam.{w} k) {n : ℕ} (ι : Fin n → Fin X.1)
    (hι : Function.Injective ι) : X ⟶ of fun j => X.2 (ι j) :=
  ⟨(fun o => o.bind (Function.partialInv ι), Pi.comap (fun i => X.cat i) ι), rfl,
    reindex_mem X ι hι⟩

/-- The projection of a family to its `i`-th member: the morphism to the one-member family of
the `i`-th category whose functor sends `(x_j)` to `x_i`.  Its index map sends `i` to the
index of the one-member family and the other indices to the base point. -/
noncomputable def Hom.proj (X : PrOp.Fam.{w} k) (i : Fin X.1) : X ⟶ single (X.2 i) :=
  Hom.reindex X (fun _ : Fin 1 => i) fun _ _ _ => Subsingleton.elim _ _

/-! ### Isomorphisms of morphisms of families -/

/-- The isomorphism between two morphisms of families with the same index map defined by a
natural isomorphism between their functors. -/
def Hom.homMk {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h : f.1.1 = g.1.1)
    (e : Hom.functor f ≅ Hom.functor g) : f ⟶ g :=
  ⟨e, h⟩

/-- The natural isomorphism between the functors of two isomorphic morphisms of families. -/
def Hom.natIso {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) :
    Hom.functor f ≅ Hom.functor g :=
  a.1

/-- The edge of the simplicial set of morphisms from `X` to `Y` given by an isomorphism
between two morphisms of families. -/
def homEdge {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) :
    (SimplicialCategory.sHom X Y) _⦋1⦌ :=
  ComposableArrows.mk₁ a

end PrOp.Fam

namespace PrOp

/-! ### Vertices and edges -/

/-- The finite family of categories that a vertex of `PrOp k` stands for. -/
def family (S : (PrOp.{w} k) _⦋0⦌) : PrOp.Fam.{w} k :=
  S.obj ⟨⟨0⟩⟩

/-- The vertex of `PrOp k` given by a finite family of categories. -/
noncomputable def vertex (X : PrOp.Fam.{w} k) : (PrOp.{w} k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋0⦌) (nerveEquiv.symm X)

/-- The edge of `PrOp k` given by a morphism of families. -/
noncomputable def edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) : (PrOp.{w} k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The morphism of families that an edge of `PrOp k` stands for, from the family of its
origin to the family of its end. -/
noncomputable def hom (E : (PrOp.{w} k) _⦋1⦌) :
    family ((PrOp.{w} k).δ 1 E) ⟶ family ((PrOp.{w} k).δ 0 E) :=
  (CoherentNerve.underlying E).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

end PrOp

end PrTensor
