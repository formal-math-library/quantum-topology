/-
Tests of the genera of a surface which need not be connected.
-/
import Canon.Published2.Bordism.Genera
import Canon.Published2.Bordism.Components.Sanity
import Canon.Lemmas.BordismPresentation.Generation.Surface.ClosedClasses
import Canon.Lemmas.FurtherTheory.Orbifold.UnitScalars

/-!
# Tests of the genera of a surface

Every two-dimensional bordism has one multiset of genera.  It is empty for the empty surface, has
one element for a connected surface, and the genera of a disjoint union are those of the summands.
Two closed surfaces are equivalent bordisms exactly if they have the same genera.
-/

namespace Published2.Bordism.GeneraSanity

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB

variable {M N P M' N' : BordismB.ClosedOrientedManifold 1}

/-- **Value.** If `g` assigns to the finitely many components of `W` their genera, then the values
of `g` are the genera of `W`. -/
theorem hasGenera_map (W : BordismB M N) [Fintype (ConnectedComponents W.carrier)]
    (g : ConnectedComponents W.carrier → ℕ) (hg : IsComponentGenus W g) :
    HasGenera W (Finset.univ.val.map g) := by
  classical
  refine ⟨g, hg, fun k => ?_⟩
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [eq_comm (a := k)]
  rfl

/-- **Property.** Every two-dimensional bordism has exactly one multiset of genera. -/
theorem existsUnique_hasGenera (W : BordismB M N) : ∃! s, HasGenera W s := by
  classical
  have := Fintype.ofFinite (ConnectedComponents W.carrier)
  refine ⟨_, hasGenera_map W (genus W) (ComponentsSanity.isComponentGenus_genus W), ?_⟩
  rintro s ⟨g, hg, hs⟩
  obtain ⟨g', hg', hs'⟩ := hasGenera_map W (genus W) (ComponentsSanity.isComponentGenus_genus W)
  obtain rfl := (ComponentsSanity.isComponentGenus_iff W g).1 hg
  obtain rfl := (ComponentsSanity.isComponentGenus_iff W g').1 hg'
  exact Multiset.ext.2 fun k => (hs k).trans (hs' k).symm

/-- **Property.** The genera depend on the surface alone and not on the way in which its boundary is
divided into two ends. -/
theorem hasGenera_of_homeomorph {W : BordismB M N} {W' : BordismB M' N'}
    (e : W.carrier ≃ₜ W'.carrier) {s : Multiset ℕ} (h : HasGenera W s) : HasGenera W' s := by
  obtain ⟨g, hg, hs⟩ := h
  refine ⟨g ∘ e.connectedComponentsEquiv.symm, fun c => ?_, fun k => (hs k).trans ?_⟩
  · obtain ⟨n, hn⟩ := hg (e.connectedComponentsEquiv.symm c)
    refine ⟨n, hn.of_homeomorph (e.sets ?_)⟩
    ext x
    exact Equiv.eq_symm_apply e.connectedComponentsEquiv
  · exact Nat.card_congr (e.connectedComponentsEquiv.subtypeEquiv fun c => by simp)

/-- **Value.** The genera of a disjoint union are the genera of the two summands. -/
theorem hasGenera_sum {W : BordismB M N} {W' : BordismB M' N'} {s s' : Multiset ℕ}
    (h : HasGenera W s) (h' : HasGenera W' s') : HasGenera (W.sum W') (s + s') := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hg', hs'⟩ := h'
  obtain rfl := (ComponentsSanity.isComponentGenus_iff W g).1 hg
  obtain rfl := (ComponentsSanity.isComponentGenus_iff W' g').1 hg'
  refine ⟨_, ComponentsSanity.isComponentGenus_genus (W.sum W'), fun k => ?_⟩
  rw [Multiset.count_add, hs, hs', ← Nat.card_sum]
  refine Nat.card_congr (Equiv.trans
    (Equiv.subtypeSum (p := fun v => Sum.elim (genus W) (genus W') v = k)).symm
    ((sumCompEquiv W W').subtypeEquiv ?_))
  · rintro (c | c) <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    · exact Eq.congr_left (genus_sum_inl W W' x).symm
    · exact Eq.congr_left (genus_sum_inr W W' x).symm

/-- **Value.** The composite of two bordisms along the empty manifold is their disjoint union, so
its genera are those of the two bordisms. -/
theorem hasGenera_glue [IsEmpty N.carrier] {W : BordismB M N} {W' : BordismB N P}
    {s s' : Multiset ℕ} (h : HasGenera W s) (h' : HasGenera W' s') :
    HasGenera (glue W W') (s + s') := by
  have hc : Continuous (Sum.elim (glueInl W W') (glueInr W W')) :=
    (continuous_glueInl W W').sumElim (continuous_glueInr W W')
  have hi : Function.Injective (Sum.elim (glueInl W W') (glueInr W W')) :=
    (injective_glueInl W W').sumElim (injective_glueInr W W') fun a b hab => by
      obtain ⟨y, -⟩ := (glueInl_eq_glueInr_iff W W' a b).1 hab
      exact isEmptyElim y
  have hs : Function.Surjective (Sum.elim (glueInl W W') (glueInr W W')) := by
    rw [← Set.range_eq_univ, Set.Sum.elim_range]
    exact range_glueInl_union_range_glueInr W W'
  let e : (W.sum W').carrier ≃ (glue W W').carrier := Equiv.ofBijective _ ⟨hi, hs⟩
  have he : Continuous e := hc
  exact hasGenera_of_homeomorph he.homeoOfEquivCompactToT2 (hasGenera_sum h h')

/-- **Value.** The empty surface has no genera. -/
theorem hasGenera_of_isEmpty (W : BordismB M N) [IsEmpty W.carrier] : HasGenera W 0 := by
  have : IsEmpty (ConnectedComponents W.carrier) :=
    (ConnectedComponents.surjective_coe).isEmpty
  exact ⟨_, ComponentsSanity.isComponentGenus_genus W, fun k => by simp⟩

/-- **Value.** A connected surface has one genus: it has the genera `{k}` for the genus `k` of its
one component. -/
theorem hasGenera_singleton_iff (W : BordismB M N) [ConnectedSpace W.carrier] (k : ℕ) :
    HasGenera W {k} ↔ IsComponentGenus W fun _ => k := by
  have := Fintype.ofFinite (ConnectedComponents W.carrier)
  obtain ⟨c₀⟩ : Nonempty (ConnectedComponents W.carrier) := inferInstance
  constructor
  · rintro ⟨g, hg, hs⟩
    have h1 := hs k
    rw [Multiset.count_singleton_self] at h1
    obtain ⟨c, hc⟩ : Nonempty {c // g c = k} := (Nat.card_pos_iff.1 (h1 ▸ one_pos)).1
    have e : g = fun _ => k := funext fun c' => by rw [Subsingleton.elim c' c, hc]
    exact e ▸ hg
  · intro h
    have h1 := hasGenera_map W _ h
    rwa [← Finset.singleton_eq_univ c₀] at h1

/-- The class of the closed surface with the genera of a list has a surface with these genera. -/
theorem exists_hasGenera_closedClass (l : List ℕ) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Hom.mk W = BordismPresentation.Generation.closedClass l ∧ HasGenera W l := by
  induction l with
  | nil =>
    have : IsEmpty (cylinder (BordismB.ClosedOrientedManifold.empty 1)).carrier :=
      inferInstanceAs (IsEmpty (unitInterval × Empty))
    exact ⟨cylinder _, rfl, hasGenera_of_isEmpty _⟩
  | cons h l ih =>
    obtain ⟨W, hW, hl⟩ := ih
    obtain ⟨V, hV⟩ := Hom.exists_rep (closedSurface h)
    have h1 : Fintype.card (ConnectedComponents V.carrier) = 1 := by
      rw [← Hom.compCount_mk, hV, compCount_closedSurface]
    have h2 : ∑ c, genus V c = h := by
      rw [← Hom.genusSum_mk, hV, genusSum_closedSurface]
    refine ⟨glue V W, ?_, hasGenera_glue (s := {h}) ?_ hl⟩
    · exact (Hom.mk_comp_mk V W).symm.trans (congrArg₂ _ hV hW)
    · obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 h1
      have hu : (Finset.univ : Finset (ConnectedComponents V.carrier)) = {c} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ c, fun d _ => hc d⟩
      rw [hu, Finset.sum_singleton] at h2
      have key := hasGenera_map V _ (ComponentsSanity.isComponentGenus_genus V)
      rwa [hu, Finset.singleton_val, Multiset.map_singleton, h2] at key

/-- The class of a list of genera does not depend on the order of the list. -/
theorem closedClass_eq_of_perm {l l' : List ℕ} (h : l.Perm l') :
    BordismPresentation.Generation.closedClass l =
      BordismPresentation.Generation.closedClass l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (closedSurface a ≫ ·) ih
  | swap a b l =>
    simp only [BordismPresentation.Generation.closedClass]
    rw [← Category.assoc, FurtherTheory.UnitScalars.comp_comm (closedSurface b), Category.assoc]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The closed surface `W` has the genera of a list whose class is the class of `W`. -/
theorem exists_mk_eq_closedClass
    (W : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    ∃ l : List ℕ, Hom.mk W = BordismPresentation.Generation.closedClass l ∧ HasGenera W l := by
  obtain ⟨l, hl⟩ := BordismPresentation.Generation.exists_eq_closedClass (Hom.mk W)
  obtain ⟨V, hV, hg⟩ := exists_hasGenera_closedClass l
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 (hV.trans hl.symm)
  exact ⟨l, hl, hasGenera_of_homeomorph ψ.toHomeomorph hg⟩

/-- **Property.** The genera classify the closed surfaces: two closed oriented surfaces, bordisms
from the empty manifold to itself, are equivalent exactly if they have the same genera. -/
theorem equiv_iff_hasGenera
    (W W' : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)) :
    W.Equiv W' ↔ ∃ s, HasGenera W s ∧ HasGenera W' s := by
  constructor
  · rintro ⟨ψ, -⟩
    obtain ⟨s, hs, -⟩ := existsUnique_hasGenera W
    exact ⟨s, hs, hasGenera_of_homeomorph ψ.toHomeomorph hs⟩
  · rintro ⟨s, hs, hs'⟩
    obtain ⟨l, hl, hg⟩ := exists_mk_eq_closedClass W
    obtain ⟨l', hl', hg'⟩ := exists_mk_eq_closedClass W'
    have e := (existsUnique_hasGenera W).unique hg hs
    have e' := (existsUnique_hasGenera W').unique hg' hs'
    refine Hom.mk_eq_mk_iff.1 (hl.trans ((closedClass_eq_of_perm ?_).trans hl'.symm))
    exact Multiset.coe_eq_coe.1 (e.trans e'.symm)

/-- **Non-example.** A closed surface with the genera `{0, 0}`, two spheres, is not equivalent to
one with the genera `{0}`, a sphere: a genus counts as often as it occurs. -/
theorem not_equiv_of_hasGenera
    {W W' : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    (h : HasGenera W {0, 0}) (h' : HasGenera W' {0}) : ¬ W.Equiv W' := by
  intro e
  obtain ⟨s, hs, hs'⟩ := (equiv_iff_hasGenera W W').1 e
  have := ((existsUnique_hasGenera W).unique h hs).trans
    ((existsUnique_hasGenera W').unique h' hs').symm
  exact absurd (congrArg Multiset.card this) (by decide)

/-- **Example.** Every multiset is the multiset of the genera of a closed surface. -/
theorem exists_hasGenera (s : Multiset ℕ) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      HasGenera W s := by
  obtain ⟨W, -, hW⟩ := exists_hasGenera_closedClass s.toList
  exact ⟨W, s.coe_toList ▸ hW⟩

end Published2.Bordism.GeneraSanity
