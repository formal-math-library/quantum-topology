import Canon.Lemmas.TensorCat.GradingDual
import Canon.TensorCat.GFusion
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# `G`-fusion categories

* `FurtherTheory.IsFusionGraded`: a graded pivotal category over a commutative ring is a
  `G`-fusion category.
* `FurtherTheory.IsFusionGraded.exists_representativeSet`: over a field it has a representative set
  in the sense of `TensorCat.Grading.IsRepresentativeSet`.
* `FurtherTheory.isGFusion_iff`: the additive ones are those of `TensorCat.Grading.IsGFusion`.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- A graded pivotal category over the commutative ring `k` is a `G`-fusion category: its tensor
product is bilinear, and there is a set `I` of homogeneous simple objects such that each degree has
finitely many members, at least one, the unit object is a member, there are no non-zero morphisms
between different members, and every object is the direct sum of a finite family of members.  Its
objects need not have direct sums.

See more: turaev-virelizier-3-dimensional-homotopy p.7
Convention: components are taken saturated (closed under isomorphisms, sums, kernels, cokernels): classes with the axioms of the source and such a set extend to these, with the same set; duals having inverse degree is a theorem, not asked; over the zero ring, left out by the source, all objects are zero. -/
structure IsFusionGraded (k : Type w) [CommRing k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] (γ : Grading G C) : Prop where
  /-- The tensor product is linear in each variable. -/
  linear : @MonoidalLinear k _ C _ _ _ _ γ.monoidalPreadditive
  /-- The category has a representative set `I` of simple objects, those whose endomorphisms are
  exactly the scalars. -/
  exists_simples : ∃ I : Set C,
    (∀ X ∈ I, (∃ g, γ.component g X) ∧ Function.Bijective (algebraMap k (End X))) ∧
    (∀ g, {X ∈ I | γ.component g X}.Finite ∧ {X ∈ I | γ.component g X}.Nonempty) ∧
    𝟙_ C ∈ I ∧
    (∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → ∀ f : X ⟶ Y, f = 0) ∧
    ∀ X : C, ∃ (m : ℕ) (Y : Fin m → C) (b : Bicone Y),
      (∀ a, Y a ∈ I) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C}

/-- Over a field a `G`-fusion category has a representative set of simple objects, numbered in each
degree. -/
theorem IsFusionGraded.exists_representativeSet (h : IsFusionGraded k γ) :
    ∃ (n : G → ℕ) (I : ∀ g, Fin (n g) → C), γ.IsRepresentativeSet k n I := by
  obtain ⟨I, hI, hfin, hunit, horth, hdec⟩ := h.exists_simples
  have : ∀ g, Finite {X ∈ I | γ.component g X} := fun g => (hfin g).1
  let e := fun g => Finite.equivFin {X ∈ I | γ.component g X}
  refine ⟨fun g => Nat.card {X ∈ I | γ.component g X}, fun g i => ((e g).symm i).1, fun g => ?_,
    ⟨e 1 ⟨𝟙_ C, hunit, γ.unit_mem⟩, ?_⟩, fun g i => ((e g).symm i).2.2,
    fun g i => (hI _ ((e g).symm i).2.1).2, ?_, fun X => ?_⟩
  · obtain ⟨X, hX⟩ := (hfin g).2
    exact Fin.pos (e g ⟨X, hX⟩)
  · rw [Equiv.symm_apply_apply]
  · rintro ⟨g, i⟩ ⟨g', j⟩ hpq f
    by_cases hg : g = g'
    · subst hg
      refine horth _ ((e g).symm i).2.1 _ ((e g).symm j).2.1 (fun hX => hpq ?_) f
      rw [(e g).symm.injective (Subtype.ext hX)]
    · exact γ.eq_zero_of_ne hg ((e g).symm i).2.2 ((e g').symm j).2.2 f
  · obtain ⟨m, Y, b, hY, hb, hX⟩ := hdec X
    have h : ∀ a, ∃ p : Σ g, Fin (Nat.card {X ∈ I | γ.component g X}),
        Y a = ((e p.1).symm p.2).1 := fun a => by
      obtain ⟨g, hg⟩ := (hI _ (hY a)).1
      exact ⟨⟨g, e g ⟨Y a, hY a, hg⟩⟩, by rw [Equiv.symm_apply_apply]⟩
    choose s hs using h
    obtain rfl : Y = fun a => ((e (s a).1).symm (s a).2).1 := funext hs
    exact ⟨m, s, b, hb, hX⟩

/-- A representative set, numbered in each degree, makes a graded pivotal category with a bilinear
tensor product a `G`-fusion category. -/
theorem isFusionGraded_of_isRepresentativeSet
    (hlin : @MonoidalLinear k _ C _ _ _ _ γ.monoidalPreadditive) {n : G → ℕ}
    {I : ∀ g, Fin (n g) → C} (hI : γ.IsRepresentativeSet k n I) : IsFusionGraded k γ := by
  refine ⟨hlin, Set.range fun p : Σ g, Fin (n g) => I p.1 p.2, ?_, fun g => ⟨?_, ?_⟩, ?_, ?_,
    fun X => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨⟨p.1, hI.mem p.1 p.2⟩, hI.end_scalar p.1 p.2⟩
  · refine (Set.finite_range (I g)).subset ?_
    rintro _ ⟨⟨⟨g', i⟩, rfl⟩, hg⟩
    obtain rfl : g' = g := by
      by_contra hne
      exact Grading.id_ne_zero_of_end_bijective (hI.end_scalar g' i)
        (γ.eq_zero_of_ne hne (hI.mem g' i) hg _)
    exact ⟨i, rfl⟩
  · exact ⟨_, ⟨⟨g, 0, hI.nonempty g⟩, rfl⟩, hI.mem g _⟩
  · obtain ⟨i, hi⟩ := hI.unit_mem
    exact ⟨⟨1, i⟩, hi⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne f
    exact hI.eq_zero p q (fun h => hne (h ▸ rfl)) f
  · obtain ⟨m, s, b, hb, hX⟩ := hI.exists_decomposition X
    exact ⟨m, _, b, fun a => ⟨s a, rfl⟩, hb, hX⟩

/-- The additive `G`-fusion categories are the `G`-fusion categories with finite direct sums. -/
theorem isGFusion_iff : γ.IsGFusion k ↔ HasFiniteBiproducts C ∧ IsFusionGraded k γ :=
  ⟨fun h => ⟨h.hasFiniteBiproducts, h.exists_representativeSet.elim fun _ ⟨_, hI⟩ =>
      isFusionGraded_of_isRepresentativeSet h.linear hI⟩,
    fun h => ⟨h.2.linear, γ.dual_mem, h.1, h.2.exists_representativeSet⟩⟩

/-- A `G`-fusion category with finite direct sums is an additive one. -/
theorem IsFusionGraded.isGFusion [HasFiniteBiproducts C] (h : IsFusionGraded k γ) :
    γ.IsGFusion k :=
  isGFusion_iff.2 ⟨‹_›, h⟩

/-- An additive `G`-fusion category is a `G`-fusion category. -/
theorem _root_.TensorCat.Grading.IsGFusion.isFusionGraded (h : γ.IsGFusion k) :
    IsFusionGraded k γ :=
  (isGFusion_iff.1 h).2

end FurtherTheory
