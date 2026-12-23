import Canon.Lemmas.StatementNotions.WebsterWilliamson.ActionGroupoid
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.RingTheory.RingHom.Etale

/-!
# Quotient stacks

Let a group `G` act on a space `X`, both given by their points with values in the algebras over a
ring `k`. The quotient stack `[X / G]` takes an algebra to the groupoid of the points of `X`. The
maps of this groupoid are given by the points of `G`.

## Main definitions

* `WebsterWilliamson.QuotientStack k`: the quotients of functors of sets by functors of groups.
* `WebsterWilliamson.QuotientStack.groupoid S`: the functor of the quotient groupoids.
* `WebsterWilliamson.QuotientStack.IsSmooth x`: the map from the spectrum of an algebra to the
  quotient stack that a point `x` gives is smooth.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

/-- The functor of the quotient groupoids of a natural action of groups `G A` on sets `X A`. The
objects of its value at `A` are the elements of `X A`, and the maps from `x` to `y` are the elements
`g` of `G A` with `g • x = y`. -/
def actionGroupoid {C : Type 1} [Category.{0} C] (G : C ⥤ GrpCat.{0}) (X : C ⥤ Type)
    [∀ A, MulAction (G.obj A) (X.obj A)] (map_smul : ∀ {A B : C} (f : A ⟶ B) (g : G.obj A)
      (x : X.obj A), X.map f (g • x) = G.map f g • X.map f x) : C ⥤ Grpd.{0, 0} where
  obj A := .of (ActionCategory (G.obj A) (X.obj A))
  map f :=
    { obj x := ⟨(), X.map f x.back⟩
      map g := ⟨G.map f g.1, (map_smul f _ _).symm.trans (congrArg (X.map f) g.2)⟩
      map_id _ := Subtype.ext (map_one (G.map f).hom)
      map_comp _ _ := Subtype.ext (map_mul (G.map f).hom _ _) }
  map_id _ := ActionCategory.functor_ext (fun _ ↦ congr($(X.map_id _) _))
    fun _ ↦ congr(($(G.map_id _)).hom _)
  map_comp f f' := ActionCategory.functor_ext (fun _ ↦ congr($(X.map_comp f f') _))
    fun _ ↦ congr(($(G.map_comp f f')).hom _)

/-- A quotient stack over a ring `k`: a functor from the commutative `k`-algebras to the groupoids,
with a presentation as the functor of the quotient groupoids of a natural action of groups on sets.

See more: webster-williamson-geometric-construction-colored p.14
See more: ben-zvi-sakellaridis-venkatesh-relative p.157
See more: ben-zvi-sakellaridis-venkatesh-relative p.152
Convention: the algebras are ordinary ones, not derived; the stack is given by the points of the group and of the space, which need not be an algebraic group and a scheme; the functor to groupoids is not sheafified, and its sheaves for the étale topology are those of the stack. -/
def QuotientStack (k : Type) [CommRing k] : Type 1 :=
  (S : CommAlgCat.{0} k ⥤ Grpd.{0, 0}) × (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) ×
    (X : CommAlgCat.{0} k ⥤ Type) ×
      {_a : ∀ A, MulAction (G.obj A) (X.obj A) // ∃ h, S = actionGroupoid G X h}

namespace QuotientStack

section Points

variable {k : Type} [CommRing k] (S : QuotientStack k)

/-- The group. -/
abbrev group : CommAlgCat.{0} k ⥤ GrpCat.{0} := S.2.1

/-- The space. -/
abbrev space : CommAlgCat.{0} k ⥤ Type := S.2.2.1

/-- The quotient stack of the given group, space and action. -/
def mk (group : CommAlgCat.{0} k ⥤ GrpCat.{0}) (space : CommAlgCat.{0} k ⥤ Type)
    (mulAction : ∀ A, MulAction (group.obj A) (space.obj A))
    (map_smul : ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (g : group.obj A) (x : space.obj A),
      space.map f (g • x) = group.map f g • space.map f x) : QuotientStack k :=
  ⟨_, group, space, mulAction, map_smul, rfl⟩

theorem space_map_smul {A B : CommAlgCat.{0} k} (f : A ⟶ B) (g : S.group.obj A)
    (x : S.space.obj A) :
    letI := S.2.2.2.1
    S.space.map f (g • x) = S.group.map f g • S.space.map f x :=
  S.2.2.2.2.1 f g x

section

variable (A : Type) [CommRing A] [Algebra k A]

/-- The points of the space with values in an algebra. -/
def Points : Type := S.space.obj (.of k A)

/-- The points of the group with values in an algebra. -/
def Group : Type := S.group.obj (.of k A)

instance : _root_.Group (S.Group A) := (S.group.obj (.of k A)).str

instance : MulAction (S.Group A) (S.Points A) := S.2.2.2.1 (.of k A)

end

variable {S} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C]

/-- The map of the points of the space that a map of algebras induces. -/
def mapPoint (f : A →ₐ[k] B) (x : S.Points A) : S.Points B :=
  S.space.map (CommAlgCat.ofHom f) x

/-- The map of the points of the group that a map of algebras induces. -/
def mapGroup (f : A →ₐ[k] B) : S.Group A →* S.Group B :=
  (S.group.map (CommAlgCat.ofHom f)).hom

@[simp]
theorem mapPoint_id (x : S.Points A) : mapPoint (AlgHom.id k A) x = x :=
  congr($(S.space.map_id (.of k A)) x)

theorem mapPoint_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : S.Points A) :
    mapPoint (g.comp f) x = mapPoint g (mapPoint f x) :=
  congr($(S.space.map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)) x)

@[simp]
theorem mapGroup_id (x : S.Group A) : mapGroup (AlgHom.id k A) x = x :=
  congr(($(S.group.map_id (.of k A))).hom x)

theorem mapGroup_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : S.Group A) :
    mapGroup (g.comp f) x = mapGroup g (mapGroup f x) :=
  congr(($(S.group.map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g))).hom x)

theorem mapPoint_smul (f : A →ₐ[k] B) (g : S.Group A) (x : S.Points A) :
    mapPoint f (g • x) = mapGroup f g • mapPoint f x :=
  S.space_map_smul _ _ _

variable (S) in
/-- The quotient stack, as a functor to groupoids: the objects of its value at an algebra `A` are
the points of the space with values in `A`, and the maps from `x` to `y` are the elements `g` of the
group with `g • x = y`.

See more: webster-williamson-geometric-construction-colored p.14
See more: ben-zvi-sakellaridis-venkatesh-relative p.152
See more: ben-zvi-sakellaridis-venkatesh-relative p.157
Convention: the functor is not sheafified; its sheaves for the étale topology are those of the stack. -/
def groupoid : CommAlgCat.{0} k ⥤ Grpd.{0, 0} :=
  letI := S.2.2.2.1
  actionGroupoid S.group S.space S.space_map_smul

/-- A point `x` with values in `A` is smooth over the quotient stack, if the map from the spectrum
of `A` to the quotient stack is formally smooth: it has the lifting property for the quotients by
ideals with square zero. -/
def IsSmooth (x : S.Points A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
    ∀ (y : S.Points B) (f : A →ₐ[k] B ⧸ I) (g : S.Group (B ⧸ I)),
      g • mapPoint f x = mapPoint (Ideal.Quotient.mkₐ k I) y →
        ∃ (f' : A →ₐ[k] B) (g' : S.Group B), (Ideal.Quotient.mkₐ k I).comp f' = f ∧
          mapGroup (Ideal.Quotient.mkₐ k I) g' = g ∧ g' • mapPoint f' x = y

/-- The image of a smooth point in an étale algebra is smooth. -/
theorem IsSmooth.mapPoint {x : S.Points A} (hx : IsSmooth x) (u : A →ₐ[k] B)
    (hu : u.toRingHom.FormallyEtale) : IsSmooth (mapPoint u x) := by
  intro D _ _ I hI y f g h
  rw [← mapPoint_comp] at h
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx D I hI y (f.comp u) g h
  let : Algebra A B := u.toRingHom.toAlgebra
  let : Algebra A D := f₀.toRingHom.toAlgebra
  have : Algebra.FormallyEtale A B := hu
  let fA : B →ₐ[A] D ⧸ I := ⟨f.toRingHom, fun a ↦ (congr($h₁ a)).symm⟩
  obtain ⟨f₁, h₄⟩ := (Algebra.FormallyEtale.comp_bijective (R := A) (A := B) I hI).2 fA
  have e (a : A) : f₁ (u a) = f₀ a := f₁.commutes a
  refine ⟨⟨f₁.toRingHom, fun c ↦ ?_⟩, g', ?_, h₂, ?_⟩
  · simp
  · ext b
    exact congr($h₄ b)
  · rw [← h₃, ← mapPoint_comp]
    exact congrArg (g' • QuotientStack.mapPoint · x) (AlgHom.ext e)

end Points

end QuotientStack

end WebsterWilliamson
