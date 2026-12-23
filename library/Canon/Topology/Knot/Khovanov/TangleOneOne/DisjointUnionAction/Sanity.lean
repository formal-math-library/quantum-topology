/-
Tests of the monoidal category of circles and of its action on intervals with circles.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.Topology.Knot.Khovanov.TangleOneOne.DisjointUnionAction

/-!
# Tests of the disjoint union action

Values on objects and surfaces, and the components of the structural isomorphisms.
-/

namespace Khovanov.DisjointUnionActionSanity

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.MonoidalLeftAction

open BarNatan BarNatan.Cobordism IntervalCob

/-- The surface of a renaming puts a bottom circle and a top circle on one component exactly when
the renaming takes the one to the other. -/
theorem ofIso_joins {k : ℕ} {O P : Smoothing k} (a : O.Iso P) (l : O.Loop) (m : P.Loop) :
    (Cobordism.ofIso a).rel.r (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr m)) ↔ a.loop l = m := by
  change (Sum.inr (Sum.inl l) : Port O O) = Sum.inr (Sum.inl (a.loop.symm m)) ↔ _
  rw [Sum.inr.injEq, Sum.inl.injEq, Equiv.eq_symm_apply]

/-- Acting adds the circles, and the interval and its ends are those of the second object. -/
theorem action_objects (a : Cob3 0) (α : IntervalCob) :
    Fintype.card (a ⊙ₗ α).smoothing.Loop =
        Fintype.card (Cob3.smoothing a).Loop + Fintype.card α.smoothing.Loop ∧
      (a ⊙ₗ α).smoothing.pair = α.smoothing.pair :=
  ⟨Fintype.card_sum, rfl⟩

/-- The tensor product of `M` adds the circles and its unit has none. -/
theorem tensor_objects (a b : Cob3 0) :
    Fintype.card (Cob3.smoothing (a ⊗ b)).Loop =
        Fintype.card (Cob3.smoothing a).Loop + Fintype.card (Cob3.smoothing b).Loop ∧
      Fintype.card (Cob3.smoothing (𝟙_ (Cob3 0))).Loop = 0 :=
  ⟨Fintype.card_sum, rfl⟩

/-- Acting keeps all components without boundary. -/
theorem action_closed {a b : Cob3 0} {α β : IntervalCob} (f : a ⟶ b) (g : α ⟶ β) :
    (surface (f ⊙ₗₘ g)).closed = (Cob3.cob f).closed + (surface g).closed :=
  rfl

/-- Acting joins no component of the one surface to one of the other, and keeps the genera. -/
theorem action_components {a b : Cob3 0} {α β : IntervalCob} (f : a ⟶ b) (g : α ⟶ β)
    (l : (Cob3.smoothing a).Loop) (i : Fin 2) :
    ¬ (surface (f ⊙ₗₘ g)).rel.r (Sum.inr (Sum.inl (Sum.inl l))) (Sum.inl i) ∧
      (surface (f ⊙ₗₘ g)).genus (Sum.inr (Sum.inl (Sum.inl l))) =
        (Cob3.cob f).genus (Sum.inr (Sum.inl l)) ∧
      (surface (f ⊙ₗₘ g)).genus (Sum.inl i) = (surface g).genus (Sum.inl i) :=
  ⟨id, rfl, rfl⟩

/-- The tensor product of `M` does the same. -/
theorem tensor_components {a b a' b' : Cob3 0} (f : a ⟶ b) (g : a' ⟶ b')
    (l : (Cob3.smoothing a).Loop) (m : (Cob3.smoothing a').Loop) :
    ¬ (Cob3.cob (f ⊗ₘ g)).rel.r (Sum.inr (Sum.inl (Sum.inl l))) (Sum.inr (Sum.inl (Sum.inr m))) ∧
      (Cob3.cob (f ⊗ₘ g)).closed = (Cob3.cob f).closed + (Cob3.cob g).closed :=
  ⟨id, rfl⟩

/-- A cup acting on the saddle `T1` gives a disk and, apart from it, `T1`. -/
theorem cup_on_split :
    ¬ (surface (Cob3.homMk (Cobordism.elementary 1 0) ⊙ₗₘ
        homMk (α := ⟨interval⟩) (β := ⟨circleInterval⟩) saddleSplit)).rel.r
      (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1)))) (Sum.inl 0) ∧
    (surface (Cob3.homMk (Cobordism.elementary 1 0) ⊙ₗₘ
        homMk (α := ⟨interval⟩) (β := ⟨circleInterval⟩) saddleSplit)).rel.r
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1))))) (Sum.inl 0) :=
  ⟨id, trivial⟩

/-- The isomorphism `(a ⊔ b) ⊔ α ≅ a ⊔ (b ⊔ α)` carries each circle to itself. -/
theorem assoc_components (a b : Cob3 0) (α : IntervalCob)
    (l : ((a ⊗ b) ⊙ₗ α).smoothing.Loop) (m : (a ⊙ₗ b ⊙ₗ α).smoothing.Loop) :
    (surface (αₗ a b α).hom).rel.r (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr m)) ↔
      Equiv.sumAssoc _ _ _ l = m :=
  ofIso_joins (Smoothing.unionAssoc (Cob3.smoothing a) (Cob3.smoothing b) α.smoothing) l m

/-- The isomorphism `∅ ⊔ α ≅ α` carries each circle of `α` to itself. -/
theorem unit_components (α : IntervalCob) (l m : α.smoothing.Loop) :
    (surface (λₗ[Cob3 0] α).hom).rel.r (Sum.inr (Sum.inl (Sum.inr l))) (Sum.inr (Sum.inr m)) ↔
      l = m :=
  ofIso_joins (Smoothing.emptyUnion α.smoothing) (Sum.inr l) m

/-- The isomorphisms are products: of genus `0`, without components without boundary. -/
theorem assoc_product (a b : Cob3 0) (α : IntervalCob)
    (x : Port ((a ⊗ b) ⊙ₗ α).smoothing (a ⊙ₗ b ⊙ₗ α).smoothing) :
    (surface (αₗ a b α).hom).genus x = 0 ∧ (surface (αₗ a b α).hom).closed = 0 :=
  ⟨rfl, rfl⟩

/-- The associator of `M` carries each circle to itself. -/
theorem associator_components (a b c : Cob3 0) (l : (Cob3.smoothing ((a ⊗ b) ⊗ c)).Loop)
    (m : (Cob3.smoothing (a ⊗ b ⊗ c)).Loop) :
    (Cob3.cob (α_ a b c).hom).rel.r (Sum.inr (Sum.inl l)) (Sum.inr (Sum.inr m)) ↔
      Equiv.sumAssoc _ _ _ l = m :=
  ofIso_joins (Smoothing.unionAssoc (Cob3.smoothing a) (Cob3.smoothing b) (Cob3.smoothing c)) l m

end Khovanov.DisjointUnionActionSanity
