/-
Tests for the composition of equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Composition
import Canon.Published2.EquivariantFunctor.Examples

/-!
# Tests for `Published2.EquivariantFunctor.id` and `Published2.EquivariantFunctor.comp`

The unit laws and associativity of the composition; the composites of the equivariant functors of
two maps and of two characters.
-/

namespace Published2.EquivariantFunctorSanity

open CategoryTheory TensorCat EquivariantFunctor

universe w v v' v'' v''' u u' u'' u'''

section Composition

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] {E' : Type u'''} [Category.{v'''} E']
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}
  {T'' : CategoryGroupAction G E} {T''' : CategoryGroupAction G E'}

/-- Two equivariant functors with the same functor and the same isomorphisms are equal. -/
theorem mk_congr {F : C ⥤ D} {s s' : ∀ g, T.F g ⋙ F ≅ F ⋙ T'.F g} (h : s = s')
    (hs : IsEquivariant T T' F s) (hs' : IsEquivariant T T' F s') :
    (⟨F, s, hs⟩ : EquivariantFunctor T T') = ⟨F, s', hs'⟩ := by
  subst h
  rfl

/-- The composite of the identity functor and an equivariant functor is the latter. -/
theorem id_comp (F : EquivariantFunctor T T') : (EquivariantFunctor.id T).comp F = F :=
  mk_congr (F := F.functor) (funext fun g => Iso.ext (NatTrans.ext (funext fun X => by
    simp [EquivariantFunctor.id]))) _ _

/-- The composite of an equivariant functor and the identity functor is the former. -/
theorem comp_id (F : EquivariantFunctor T T') : F.comp (EquivariantFunctor.id T') = F :=
  mk_congr (F := F.functor) (funext fun g => Iso.ext (NatTrans.ext (funext fun X => by
    simp [EquivariantFunctor.id]))) _ _

/-- The composition of equivariant functors is associative. -/
theorem comp_assoc (F : EquivariantFunctor T T') (F' : EquivariantFunctor T' T'')
    (F'' : EquivariantFunctor T'' T''') : (F.comp F').comp F'' = F.comp (F'.comp F'') :=
  mk_congr (F := F.functor ⋙ F'.functor ⋙ F''.functor)
    (funext fun g => Iso.ext (NatTrans.ext (funext fun X => by
      simp [EquivariantFunctor.comp]))) _ _

/-- In a composite the first functor is applied first. -/
theorem comp_ofMap_obj {X : Type u} [MulAction G X] {f f' : X → X}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hf' : ∀ (g : G) (x : X), f' (g • x) = g • f' x)
    (x : X) : ((ofMap f hf).comp (ofMap f' hf')).functor.obj ⟨x⟩ = ⟨f' (f x)⟩ :=
  rfl

/-- The composite of the equivariant functors of two characters is that of their product. -/
theorem ofHom_comp {A : Type u} [CommGroup A] (c c' : G →* A) :
    (ofHom c).comp (ofHom c') = ofHom (c * c') :=
  mk_congr (F := 𝟭 (SingleObj A)) (funext fun g => Iso.ext (NatTrans.ext (funext fun X => by
    simp only [ofHom]
    simp
    exact mul_comm _ _))) _ _

end Composition

end Published2.EquivariantFunctorSanity
