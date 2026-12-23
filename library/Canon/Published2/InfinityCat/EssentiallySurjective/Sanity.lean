import Canon.InfinityCat.EssentialImage
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Published2.InfinityCat.EssentiallySurjective
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for essentially surjective functors
-/

namespace Published2.InfinityCat.EssentiallySurjectiveSanity

universe u

open CategoryTheory SSet Simplicial Opposite _root_.InfinityCat

variable {C D : SSet.{u}}

/-- Every vertex of the target is isomorphic, in the homotopy category, to a value. -/
theorem iff_nonempty_iso (F : C ⟶ D) : IsEssentiallySurjective F ↔ ∀ d : D _⦋0⦌, ∃ c : C _⦋0⦌,
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D) (F.app _ c) ≅
      Truncated.HomotopyCategory.mk d) := by
  refine ⟨fun h d => ?_, fun h => ⟨fun d => ?_⟩⟩
  · obtain ⟨c, hc⟩ := h.mem_essImage (Truncated.HomotopyCategory.mk d)
    obtain ⟨c, rfl⟩ := Truncated.HomotopyCategory.mk_surjective c
    exact ⟨c, hc⟩
  · obtain ⟨d, rfl⟩ := Truncated.HomotopyCategory.mk_surjective d
    obtain ⟨c, hc⟩ := h d
    exact ⟨Truncated.HomotopyCategory.mk c, hc⟩

/-- In an infinity-category every object receives an invertible edge from a value. -/
theorem iff_exists_isInvertibleEdge [Quasicategory D] (F : C ⟶ D) :
    IsEssentiallySurjective F ↔
      ∀ d : D _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge (F.app _ c) d), IsInvertibleEdge e := by
  refine (iff_nonempty_iso F).trans (forall_congr' fun d => exists_congr fun c => ⟨?_, ?_⟩)
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ i.isIso_hom)⟩
  · rintro ⟨e, he⟩
    have := (isInvertibleEdge_iff_isIso_class e).1 he
    exact ⟨asIso (Truncated.HomotopyCategory.homMk e.toTruncated)⟩

/-- A functor of infinity-categories is essentially surjective exactly when its essential image
is everything. -/
theorem iff_essentialImage_eq_top [Quasicategory D] (F : C ⟶ D) :
    IsEssentiallySurjective F ↔ essentialImage F = ⊤ := by
  rw [iff_exists_isInvertibleEdge]
  refine ⟨fun h => top_le_iff.1 fun _ _ _ _ => h _, fun h d => ?_⟩
  exact (vertex_mem_fullSubcomplex_iff d).1 (h ▸ trivial : d ∈ (essentialImage F).obj (op ⦋0⦌))

/-- The homotopy category of the nerve of a category is that category. -/
noncomputable def hoNerve (A : Type u) [SmallCategory A] : hoFunctor.obj (nerve A) ≌ A :=
  Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (.of A))

/-- On nerves this is essential surjectivity of the functor. -/
theorem nerveMap_iff {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) :
    IsEssentiallySurjective (nerveMap F) ↔ F.EssSurj := by
  have h : (hoFunctor.map (nerveMap F)).toFunctor ⋙ (hoNerve B).functor =
      (hoNerve A).functor ⋙ F :=
    congrArg Cat.Hom.toFunctor (nerveFunctorCompHoFunctorIso.hom.naturality F.toCatHom)
  refine ⟨fun (_ : (hoFunctor.map (nerveMap F)).toFunctor.EssSurj) => ⟨fun b => ?_⟩, fun _ => ?_⟩
  · have : ((hoNerve A).functor ⋙ F).EssSurj := h ▸ inferInstance
    obtain ⟨a, i⟩ := this.mem_essImage b
    exact ⟨_, i⟩
  · have : ((hoFunctor.map (nerveMap F)).toFunctor ⋙ (hoNerve B).functor).EssSurj :=
      h ▸ inferInstance
    exact Functor.essSurj_of_comp_fully_faithful _ (hoNerve B).functor

/-- Equivalences of infinity-categories are essentially surjective. -/
theorem of_isEquivalence {F : C ⟶ D} (h : IsEquivalence F) : IsEssentiallySurjective F :=
  have := isEquivalence_hoFunctor_map h
  inferInstanceAs (hoFunctor.map F).toFunctor.EssSurj

/-- The object `0` of the category `0 ⟶ 1` is not enough: `0` maps to `1`, but not invertibly. -/
theorem not_zero_in_arrow :
    ¬ IsEssentiallySurjective (nerveMap (Functor.fromPUnit.{0} (0 : Fin 2))) := by
  rw [nerveMap_iff]
  intro h
  obtain ⟨_, ⟨i⟩⟩ := h.mem_essImage 1
  exact absurd (leOfHom i.inv : (1 : Fin 2) ≤ 0) (by decide)

/-- One of two isomorphic objects is enough. -/
theorem one_of_two_isomorphic :
    IsEssentiallySurjective (nerveMap (Functor.fromPUnit.{0} (Codiscrete.mk true))) :=
  (nerveMap_iff _).2 ⟨fun b => ⟨⟨⟨⟩⟩, ⟨Codiscrete.iso _ b⟩⟩⟩

/-- Two walking isomorphisms `0 ≅ 1` and `1 ≅ 2` with the object `1` in common, inside the category
with three isomorphic objects: the simplices that do not meet both `0` and `2`. -/
def twoIsos : (nerve (Codiscrete (Fin 3))).Subcomplex where
  obj _ := {x | ¬ ((∃ i, (x.obj i).as = 0) ∧ ∃ i, (x.obj i).as = 2)}
  map _ _ hx := fun ⟨⟨_, hi⟩, ⟨_, hj⟩⟩ => hx ⟨⟨_, hi⟩, ⟨_, hj⟩⟩

/-- An object of the two isomorphisms. -/
def vertex (i : Fin 3) : (twoIsos : SSet) _⦋0⦌ :=
  ⟨nerveEquiv.symm (Codiscrete.mk i), fun ⟨⟨_, (h : i = 0)⟩, ⟨_, (h' : i = 2)⟩⟩ =>
    absurd (h.symm.trans h') (by decide)⟩

/-- Two objects `i` and `j`, other than `0` and `2`, are isomorphic in the homotopy category. -/
theorem nonempty_iso_vertex {i j : Fin 3} (h : ¬ (i = 0 ∧ j = 2)) (h' : ¬ (j = 0 ∧ i = 2)) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (twoIsos : SSet)) (vertex i) ≅
      Truncated.HomotopyCategory.mk (vertex j)) := by
  let L : nerve (Codiscrete Bool) ⟶ twoIsos :=
    Subcomplex.lift (nerveMap (Codiscrete.functorOfFun fun b => cond b i j)) (by
      rintro n _ ⟨x, rfl⟩ ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      change cond (x.obj k).as i j = 0 at hk
      change cond (x.obj l).as i j = 2 at hl
      cases hk' : (x.obj k).as <;> cases hl' : (x.obj l).as <;> simp_all)
  let v (b : Bool) : hoFunctor.obj (nerve (Codiscrete Bool)) :=
    Truncated.HomotopyCategory.mk (nerveEquiv.symm (Codiscrete.mk b))
  have e : v true ≅ v false := (hoNerve (Codiscrete Bool)).functor.preimageIso (Codiscrete.iso _ _)
  have hL (b : Bool) : L.app (op ⦋0⦌) (nerveEquiv.symm (Codiscrete.mk b)) = vertex (cond b i j) :=
    Subtype.ext (ComposableArrows.ext₀ rfl)
  have hi := hL true
  have hj := hL false
  dsimp only [cond] at hi hj
  rw [← hi, ← hj]
  exact ⟨(hoFunctor.map L).toFunctor.mapIso e⟩

/-- Every object of the two isomorphisms is isomorphic to `0` in the homotopy category, -/
theorem zero_in_twoIsos : IsEssentiallySurjective (SSet.const (vertex 0) : Δ[0] ⟶ twoIsos) := by
  refine (iff_nonempty_iso _).2 fun d => ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, vertex i = d := ⟨(d.1.obj 0).as, Subtype.ext (ComposableArrows.ext₀ rfl)⟩
  obtain ⟨e⟩ := nonempty_iso_vertex (i := 0) (j := 1) (by decide) (by decide)
  fin_cases i
  · exact ⟨Iso.refl _⟩
  · exact ⟨e⟩
  · obtain ⟨e'⟩ := nonempty_iso_vertex (i := 1) (j := 2) (by decide) (by decide)
    exact ⟨e ≪≫ e'⟩

/-- although no edge joins `0` to `2`: outside infinity-categories the homotopy category has more
morphisms than edges. -/
theorem isEmpty_edge_zero_two : IsEmpty (Edge (vertex 0) (vertex 2)) := by
  refine ⟨fun e => e.edge.2 ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩⟩
  · exact congrArg (fun x : (twoIsos : SSet) _⦋0⦌ => (x.1.obj 0).as) e.src_eq
  · exact congrArg (fun x : (twoIsos : SSet) _⦋0⦌ => (x.1.obj 0).as) e.tgt_eq

end Published2.InfinityCat.EssentiallySurjectiveSanity
