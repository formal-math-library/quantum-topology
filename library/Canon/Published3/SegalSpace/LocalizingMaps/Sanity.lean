import Canon.Lemmas.Links3.SegalSpace.DirectionProducts
import Canon.Published3.SegalSpace.LocalizingMaps

/-!
# Tests for the localising maps of complete `n`-fold Segal spaces

The maps are tested on the presheaves that they see as local. A simplicial set in one of the
directions is local if and only if it is a complete Segal object, and constant when another
direction comes before. For `n = 0` all the maps are isomorphisms.
-/

namespace Published3.SegalSpace

open CategoryTheory CategoryTheory.DiscretePresheaf Opposite Simplicial

/-- **Local simplicial sets**: a simplicial set `X`, in the `k`th of `n` directions, is local for
the localising maps if and only if

* its simplices compose uniquely,
* the maps to it from the nerve of the groupoid with two isomorphic objects are constant, and
* every operator `X_0 → X_a` is a bijection, unless `k` is the first direction. -/
theorem isLocal_inDirection_iff {n : ℕ} (k : Fin n) (X : SSet.{0}) :
    SimplicialPresheaf.IsLocal (localizingMaps n) (inDirection k X) ↔
      ((∀ (a b : ℕ) (p : X _⦋a⦌) (q : X _⦋b⦌),
        X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
          X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q →
        ∃! z : X _⦋a + b⦌, X.map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
          X.map (SimplexCategory.subinterval a b le_rfl).op z = q) ∧
        Function.Bijective fun v : Δ[0] ⟶ X =>
          SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v) ∧
      (0 < k.val → ∀ a : ℕ, Function.Bijective (X.map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op)) := by
  rw [← bijective_of_rezkLocalizingMaps_iff]
  constructor
  · refine fun h => ⟨bijective_of_directionProducts k X _ fun A B s hs => h.2 s (Or.inl hs),
      fun hk a => ?_⟩
    have key := (weakEquivalences_globularMap_iff k X (Function.update (fun _ => ⦋0⦌) k ⦋a⦌)).1
      (h.2 _ (Or.inr (MorphismProperty.ofHoms.mk _)))
      ⟨⟨0, by omega⟩, hk, by rw [Function.update_of_ne (Fin.ne_of_lt hk)]⟩
    rwa [Function.update_self] at key
  · rintro ⟨h₁, h₂⟩
    refine ⟨injectiveFibrations_disc _, ?_⟩
    rintro A B s (hs | ⟨⟨m⟩⟩)
    · exact weakEquivalences_of_directionProducts k X _ h₁ bijective_comp_of_rezkLocalizingMaps s hs
    · exact (weakEquivalences_globularMap_iff k _ m).2 fun ⟨i, hi, _⟩ =>
        h₂ (lt_of_le_of_lt (Nat.zero_le _) hi) (m k).len

/-- The nerve of a partial order, in the first direction, is local. -/
theorem isLocal_nerve {n : ℕ} (P : Type) [PartialOrder P] :
    SimplicialPresheaf.IsLocal (localizingMaps (n + 1))
      (inDirection 0 (relNerve fun x y : P => x ≤ y)) :=
  (isLocal_inDirection_iff 0 _).2 ⟨⟨relNerve_existsUnique_filler fun _ _ _ => le_trans,
    bijective_from_coherentIso_comp_relNerve fun _ _ => le_antisymm⟩, fun h => absurd h (by simp)⟩

/-- The nerve of the order `0 < 1`, in the second direction, is not local: the morphisms of the
second direction have to lie over identities of the first. -/
theorem not_isLocal_secondDirection : ¬ SimplicialPresheaf.IsLocal (localizingMaps 2)
    (inDirection 1 (relNerve fun i j : Fin 2 => i ≤ j)) := by
  intro h
  obtain ⟨v, hv⟩ := (((isLocal_inDirection_iff 1 _).1 h).2 Nat.one_pos 1).2
    ⟨(id : Fin 2 → Fin 2), fun _ _ hij => hij⟩
  exact absurd ((congrFun (congrArg Subtype.val hv) (0 : Fin 2)).symm.trans
    (congrFun (congrArg Subtype.val hv) (1 : Fin 2))) (by decide)

/-- The nerve of the groupoid with two objects and one isomorphism between them is not local,
although its simplices compose uniquely. -/
theorem not_isLocal_groupoid : ¬ SimplicialPresheaf.IsLocal (localizingMaps 1)
    (inDirection 0 (relNerve fun _ _ : Bool => True)) := fun h =>
  not_bijective_from_coherentIso_comp_relNerve_top ((isLocal_inDirection_iff 0 _).1 h).1.2

/-- The union of the edges `0 → 1` and `1 → 2` of a triangle is not local: the edges have no
composite. -/
theorem not_isLocal_edges : ¬ SimplicialPresheaf.IsLocal (localizingMaps 1)
    (inDirection 0 (relNerve stepRel)) := fun h =>
  not_relNerve_stepRel_filler (((isLocal_inDirection_iff 0 _).1 h).1.1 1 1)

/-- For `n = 0` all localising maps are isomorphisms. -/
theorem isIso_of_localizingMaps_zero {A B : HigherCat.NUpleSimplicialSpace.{0} 0} (s : A ⟶ B)
    (hs : localizingMaps 0 s) : IsIso s := by
  obtain hs | ⟨⟨m⟩⟩ := hs
  · exact ((MorphismProperty.iSup_iff _ _).1 hs).elim fun k => k.elim0
  · have : IsIso (Multisimplex.toGlobularize m) := (isIso_pi_iff _).2 fun k => k.elim0
    unfold Multisimplex.globularMap
    infer_instance

end Published3.SegalSpace
