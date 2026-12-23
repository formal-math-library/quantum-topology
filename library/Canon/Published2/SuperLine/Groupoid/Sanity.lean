/-
Tests for the groupoid of graded lines.
-/
import Canon.Lemmas.Links2.SuperLine.Basic
import Canon.Published2.SuperLine.Groupoid
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Tests for the groupoid of graded lines

* Over a field the graded lines are the graded vector spaces of dimension one.
* Two lines are isomorphic when they have the same degree and the modules are isomorphic.  Up to
  isomorphism they are the elements of the Picard group, in two degrees; over a field, and over the
  integers, there are two of them.
* The morphisms from a line to itself are the multiplications by the units of the ring.  Over the
  integers these are the two signs.
-/

namespace Published2.SuperLineGroupoidSanity

open CategoryTheory SuperLine

universe u

variable {R : Type u} [CommRing R]

/-- Two lines are isomorphic exactly when they have the same degree and the modules are
isomorphic. -/
theorem nonempty_iso_iff (L M : SuperLine R) :
    Nonempty (L ≅ M) ↔ L.degree = M.degree ∧ Nonempty (L.line ≃ₗ[R] M.line) :=
  SuperLine.nonempty_iso_iff L M

/-- Up to isomorphism the lines are the elements of the Picard group of the ring, in two degrees. -/
theorem nonempty_isoClass_equiv (R : Type u) [CommRing R] :
    Nonempty (Quotient (isIsomorphicSetoid (SuperLine R)) ≃ CommRing.Pic R × ZMod 2) := by
  refine ⟨.ofBijective (Quotient.lift (fun L => (CommRing.Pic.mk R L.line, L.degree))
    fun L M h => ?_) ⟨?_, fun ⟨a, d⟩ => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := (nonempty_iso_iff L M).1 h
    exact Prod.ext (CommRing.Pic.mk_eq_mk_iff.2 h₂) h₁
  · rintro ⟨L⟩ ⟨M⟩ h
    exact Quotient.sound ((nonempty_iso_iff L M).2
      ⟨congrArg Prod.snd h, CommRing.Pic.mk_eq_mk_iff.1 (congrArg Prod.fst h)⟩)
  · exact ⟨⟦⟨.of R a, inferInstanceAs (Module.Invertible R a), d⟩⟧,
      Prod.ext CommRing.Pic.mk_eq_self rfl⟩

/-- If the Picard group is trivial, as over a field or over the integers, there are two lines up to
isomorphism, the even one and the odd one. -/
theorem card_isoClass (R : Type u) [CommRing R] [Subsingleton (CommRing.Pic R)] :
    Nat.card (Quotient (isIsomorphicSetoid (SuperLine R))) = 2 := by
  obtain ⟨e⟩ := nonempty_isoClass_equiv R
  have : Unique (CommRing.Pic R) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Nat.card_congr (e.trans (Equiv.uniqueProd _ _)), Nat.card_zmod]

/-- Every morphism from a line to itself is the multiplication by exactly one unit of the ring. -/
theorem existsUnique_unit (L : SuperLine R) (f : L ⟶ L) :
    ∃! a : Rˣ, ∀ x : L.line, f.iso.hom.hom x = (a : R) • x :=
  SuperLine.existsUnique_unit L f

/-- Every unit of the ring gives a morphism from a line to itself. -/
theorem exists_hom (L : SuperLine R) (a : Rˣ) :
    ∃ f : L ⟶ L, ∀ x : L.line, f.iso.hom.hom x = (a : R) • x :=
  ⟨⟨rfl, (LinearEquiv.smulOfUnit a).toModuleIso⟩, fun _ => rfl⟩

/-- Over the integers a line has two automorphisms, the two signs. -/
theorem card_hom_int (L : SuperLine ℤ) : Nat.card (L ⟶ L) = 2 := by
  choose φ hφ hφ' using existsUnique_unit L
  have h : Function.Bijective φ := by
    refine ⟨fun f g h => Hom.ext (Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))),
      fun a => ?_⟩
    · exact (hφ f x).trans (h ▸ (hφ g x).symm)
    · obtain ⟨f, hf⟩ := exists_hom L a
      exact ⟨f, (hφ' f a hf).symm⟩
  rw [Nat.card_congr (.ofBijective φ h)]
  simp

/-- **Over a field** the graded lines are the graded vector spaces of dimension one. -/
theorem finrank_eq_one_iff {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (𝒱 : ZMod 2 → Submodule K V) (h : DirectSum.IsInternal 𝒱) :
    Module.finrank K V = 1 ↔
      ∃ L : SuperLine K, Nonempty (L.line ≃ₗ[K] V) ∧ ∀ i, 𝒱 i = if i = L.degree then ⊤ else ⊥ := by
  constructor
  · intro hV
    have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
    have : IsSimpleModule K V := isSimpleModule_iff_finrank_eq_one.2 hV
    obtain ⟨d, hd⟩ : ∃ d, 𝒱 d = ⊤ := by
      by_contra! hd
      exact top_ne_bot (h.submodule_iSup_eq_top.symm.trans
        (iSup_eq_bot.2 fun i => (eq_bot_or_eq_top (𝒱 i)).resolve_right (hd i)))
    refine ⟨⟨.of K K, inferInstanceAs (Module.Invertible K K), d⟩,
      ⟨LinearEquiv.ofFinrankEq K V (by rw [hV, Module.finrank_self])⟩, fun i => ?_⟩
    split_ifs with hi
    · exact hi ▸ hd
    · have hi' : Disjoint (𝒱 i) (𝒱 d) := h.submodule_iSupIndep.pairwiseDisjoint hi
      rwa [hd, disjoint_top] at hi'
  · rintro ⟨L, ⟨e⟩, -⟩
    rw [← e.finrank_eq, Module.Invertible.finrank_eq_one]

end Published2.SuperLineGroupoidSanity
