import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.Algebra.DirectSum.Basic

namespace CategoryTheory.Preadditive.Trace

open DirectSum

variable {C : Type*} [Category C] [Preadditive C] {A : Type*} [AddCommGroup A] [DecidableEq C]

/-- Families of additive maps `τ_X : End(X) →+ A`, one for each object `X`, correspond
bijectively to additive maps `τ : ⊕_X End(X) →+ A` via `DirectSum.toAddMonoid`. This is the
universal property of the direct sum, with uniqueness from `DirectSum.addHom_ext`. The source
uses the second form, a single additive map on the direct sum.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem toAddMonoid_bijective :
    Function.Bijective
      (DirectSum.toAddMonoid : (∀ X : C, (X ⟶ X) →+ A) → ((⨁ X : C, X ⟶ X) →+ A)) := by
  refine ⟨fun φ ψ h => ?_, fun τ => ⟨fun X => τ.comp (DirectSum.of (fun X : C => X ⟶ X) X), ?_⟩⟩
  · funext X
    ext f
    simpa only [DirectSum.toAddMonoid_of] using
      DFunLike.congr_fun h (DirectSum.of (fun X : C => X ⟶ X) X f)
  · exact DirectSum.addHom_ext fun X f => by
      simp only [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

/-- The map of `toAddMonoid_bijective` is Mathlib's `DFinsupp.liftAddHom`. This is the other
spelling of the universal property of the direct sum `⊕_X End(X)`, by which a family of additive
maps gives the single additive map used in the source.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem toAddMonoid_eq_liftAddHom (φ : ∀ X : C, (X ⟶ X) →+ A) :
    DirectSum.toAddMonoid φ = DFinsupp.liftAddHom φ :=
  rfl

/-- Under the bijection `DirectSum.toAddMonoid`, a family `φ` satisfies the trace relation in the
form of the field `comp_comm` (`φ X (f ≫ g) = φ Y (g ≫ f)`) exactly when the single additive map
on `⊕_X End(X)` satisfies the source's trace relation, read as
`τ (of X (f ≫ g)) = τ (of Y (g ≫ f))`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem comp_comm_iff_toAddMonoid (φ : ∀ X : C, (X ⟶ X) →+ A) :
    (∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), φ X (f ≫ g) = φ Y (g ≫ f)) ↔
      ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
        DirectSum.toAddMonoid φ (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
          DirectSum.toAddMonoid φ (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f)) := by
  simp only [DirectSum.toAddMonoid_of]

/-- For a trace `t`, the single additive map `⊕_X End(X) →+ A` satisfies the source's trace
relation, read as `τ (of X (f ≫ g)) = τ (of Y (g ≫ f))`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem toAddMonoid_comp_comm (t : Trace C A) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    DirectSum.toAddMonoid t.toFun (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
      DirectSum.toAddMonoid t.toFun (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f)) :=
  (comp_comm_iff_toAddMonoid t.toFun).1 t.comp_comm f g

/-- `Trace C A` is equivalent to the traces of the source. The map
`t ↦ DirectSum.toAddMonoid t.toFun` is a bijection from `Trace C A` onto the additive maps
`τ : ⊕_X End(X) →+ A` with `τ (of X (f ≫ g)) = τ (of Y (g ≫ f))` for all `f : X ⟶ Y` and
`g : Y ⟶ X`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem bijOn_toAddMonoid :
    Set.BijOn (fun t : Trace C A => DirectSum.toAddMonoid t.toFun) Set.univ
      {τ : (⨁ X : C, X ⟶ X) →+ A | ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
        τ (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
          τ (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f))} := by
  refine ⟨fun t _ => fun {X Y} f g => toAddMonoid_comp_comm t f g, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩ - ⟨ψ, hψ⟩ - h
    obtain rfl : φ = ψ := toAddMonoid_bijective.1 h
    rfl
  · intro τ hτ
    obtain ⟨φ, rfl⟩ := toAddMonoid_bijective.2 τ
    exact ⟨⟨φ, (comp_comm_iff_toAddMonoid φ).2 hτ⟩, Set.mem_univ _, rfl⟩

/-- Every trace in the sense of the source comes from exactly one `Trace C A`. If an additive map
`τ : ⊕_X End(X) →+ A` satisfies `τ (of X (f ≫ g)) = τ (of Y (g ≫ f))` for all `f : X ⟶ Y` and
`g : Y ⟶ X`, then `τ = DirectSum.toAddMonoid t.toFun` for one and only one trace `t`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 10.1. -/
theorem existsUnique_toAddMonoid_eq (τ : (⨁ X : C, X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
      τ (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
        τ (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f))) :
    ∃! t : Trace C A, DirectSum.toAddMonoid t.toFun = τ := by
  obtain ⟨t, -, rfl⟩ := bijOn_toAddMonoid.surjOn (fun {X Y} f g => hτ f g)
  exact ⟨t, rfl, fun s hs => bijOn_toAddMonoid.injOn (Set.mem_univ _) (Set.mem_univ _) hs⟩

end CategoryTheory.Preadditive.Trace
