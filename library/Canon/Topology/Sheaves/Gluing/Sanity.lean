import Canon.Topology.Sheaves.Gluing
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Tests for `TopCat.Presheaf.IsSheafByGluing`

The condition is compared with Mathlib's sheaf conditions, checked on the sheaves of functions,
of continuous functions and on the structure sheaf of a commutative ring, and refuted for a
constant presheaf (two sections over the empty set) and for the presheaf of constant functions
on a discrete two-point space (two sections that do not glue).
-/

namespace TopCat.Presheaf.IsSheafByGluing

open CategoryTheory TopologicalSpace Opposite

universe w v u

section Concrete

variable {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]

/-- The condition is Mathlib's unique gluing condition, in which the open set is written as the
union of the family. -/
theorem iff_isSheafUniqueGluing {X : TopCat.{u}} (F : TopCat.Presheaf C X) :
    F.IsSheafByGluing ↔ F.IsSheafUniqueGluing := by
  constructor
  · intro h ι V a ha
    exact h (iSup V) ι V (le_iSup V) rfl a ha
  · intro h U ι V hV hU a ha
    subst hU
    exact h V a ha

/-- A presheaf of abelian groups, rings, modules or other structures is a sheaf exactly when its
underlying presheaf of sets is one. -/
theorem iff_comp_forget {X : TopCat.{u}} (F : TopCat.Presheaf C X) :
    F.IsSheafByGluing ↔ IsSheafByGluing (F ⋙ forget C) :=
  Iff.rfl

/-- For values in a category of algebraic structures (limits exist and the forgetful functor
preserves them and reflects isomorphisms) the condition is Mathlib's sheaf condition. -/
theorem iff_isSheaf_of_concrete [Limits.HasLimitsOfSize.{u, u} C]
    [(forget C).ReflectsIsomorphisms] [Limits.PreservesLimitsOfSize.{u, u} (forget C)]
    {X : TopCat.{u}} (F : TopCat.Presheaf C X) : F.IsSheafByGluing ↔ F.IsSheaf :=
  (iff_isSheafUniqueGluing F).trans (isSheaf_iff_isSheafUniqueGluing F).symm

/-- Two sections of a sheaf that agree on every member of an open cover are equal. -/
theorem eq_of_locally_eq {X : TopCat.{u}} {F : TopCat.Presheaf C X} (hF : F.IsSheafByGluing)
    (U : Opens X) (ι : Type u) (V : ι → Opens X) (hV : ∀ i, V i ≤ U) (hU : (⨆ i, V i) = U)
    (s t : ToType (F.obj (op U)))
    (h : ∀ i, F.map (homOfLE (hV i)).op s = F.map (homOfLE (hV i)).op t) : s = t := by
  obtain ⟨g, -, hg⟩ := hF U ι V hV hU (fun i => F.map (homOfLE (hV i)).op s) (fun i j => by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp,
      ← F.map_comp]
    rfl)
  exact (hg s fun _ => rfl).trans (hg t fun i => (h i).symm).symm

/-- A sheaf has exactly one section over the empty open set: the empty family covers it. -/
theorem existsUnique_section_bot {X : TopCat.{u}} {F : TopCat.Presheaf C X}
    (hF : F.IsSheafByGluing) : ∃! _s : ToType (F.obj (op (⊥ : Opens X))), True := by
  obtain ⟨s, -, hs⟩ := hF ⊥ PEmpty (fun i => i.elim) (fun i => i.elim)
    (by simp) (fun i => i.elim) (fun i => i.elim)
  exact ⟨s, True.intro, fun t _ => hs t fun i => i.elim⟩

end Concrete

/-- For presheaves of sets the condition is Mathlib's sheaf condition. -/
theorem iff_isSheaf {X : TopCat.{u}} (F : TopCat.Presheaf (Type v) X) :
    F.IsSheafByGluing ↔ F.IsSheaf :=
  (iff_isSheafUniqueGluing F).trans (isSheaf_iff_isSheafUniqueGluing_types F).symm

/-- A sheaf of sets glues compatible families indexed by a type of any universe. -/
theorem existsUnique_gluing_of_index {X : TopCat.{u}} {F : TopCat.Presheaf (Type v) X}
    (hF : F.IsSheafByGluing) {ι : Type w} (V : ι → Opens X) (a : ∀ i, F.obj (op (V i)))
    (ha : ∀ i j, F.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) =
      F.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j)) :
    ∃! s : F.obj (op (⨆ i, V i)), ∀ i, F.map (homOfLE (le_iSup V i)).op s = a i :=
  ((iff_isSheaf F).mp hF).isSheafUniqueGluing_types a ha

/-- All functions on the open sets of a space, with values in a family of sets, form a sheaf. -/
theorem presheafToTypes_isSheafByGluing (X : TopCat.{u}) (T : X → Type v) :
    (presheafToTypes X T).IsSheafByGluing :=
  (iff_isSheaf _).mpr (toTypes_isSheaf X T)

/-- The continuous functions on the open sets of a space, with values in a second space, form a
sheaf. -/
theorem presheafToTop_isSheafByGluing (X T : TopCat.{u}) :
    (presheafToTop X T).IsSheafByGluing :=
  (iff_isSheaf _).mpr (sheafToTop (X := X) T).property

/-- The structure sheaf of the spectrum of a commutative ring is a sheaf of rings. -/
theorem structureSheaf_isSheafByGluing (R : CommRingCat.{u}) :
    IsSheafByGluing (AlgebraicGeometry.Spec.structureSheaf R).obj :=
  (iff_isSheaf_of_concrete _).mpr (AlgebraicGeometry.Spec.structureSheaf R).property

/-- The constant presheaf with value a two-element set is not a sheaf, on any space: it has two
sections over the empty open set. -/
theorem not_const_bool (X : TopCat.{u}) :
    ¬ IsSheafByGluing ((Functor.const (Opens X)ᵒᵖ).obj Bool : TopCat.Presheaf Type X) := by
  intro h
  obtain ⟨s, -, hs⟩ := existsUnique_section_bot h
  exact Bool.false_ne_true ((hs false True.intro).trans (hs true True.intro).symm)

/-- Being constant with values in `Bool` is a property of functions on open sets that passes to
smaller open sets. -/
def constantPrelocal (X : TopCat.{u}) : PrelocalPredicate fun _ : X => Bool where
  pred {_} f := ∃ b, ∀ x, f x = b
  res {_ _} i _ h := h.imp fun _ hb x => hb (i x)

/-- The constant functions on the open sets of the discrete two-point space do not form a sheaf:
the constant functions `false` on `{false}` and `true` on `{true}` agree on the empty overlap,
but no constant function on the whole space restricts to both. -/
theorem not_constant_functions :
    ¬ IsSheafByGluing (subpresheafToTypes (constantPrelocal (TopCat.of Bool))) := by
  intro h
  obtain ⟨s, hs, -⟩ := h ⊤ Bool (fun b => ⟨{b}, isOpen_discrete _⟩) (fun _ => le_top)
    (by ext x; simp)
    (fun b => ⟨fun _ => b, b, fun _ => rfl⟩)
    (fun i j => by
      apply Subtype.ext
      funext x
      exact (x.2.1 : x.1 = i).symm.trans (x.2.2 : x.1 = j))
  obtain ⟨b, hb⟩ := s.2
  have h1 := congrArg (fun f => f.1 ⟨false, rfl⟩) (hs false)
  have h2 := congrArg (fun f => f.1 ⟨true, rfl⟩) (hs true)
  exact Bool.false_ne_true (h1.symm.trans ((hb _).trans ((hb _).symm.trans h2)))

end TopCat.Presheaf.IsSheafByGluing
