import Canon.Published2.SegalGamma.PartialMap
import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.CategoryTheory.Category.PartialFun

/-!
# Tests of the partial map of a morphism of Segal's category

* Values.  The partial map sends `i` to `j` exactly when the morphism sends the element `i + 1` to
  the element `j + 1`.  A Segal morphism gives the partial map defined at one element only.
* Partial maps are morphisms.  Every partial map from `{1, …, m}` to `{1, …, k}` comes from exactly
  one morphism, identities and composites go to identities and composites.
* Mathlib.  The partial map is the one of Mathlib's functor from pointed types to partial functions.
-/

namespace Published2.SegalGamma.PartialMap.Tests

open CategoryTheory HigherCat

variable {m k l : ℕ}

/-- The partial map sends `i` to `j` exactly when the morphism sends `i + 1` to `j + 1`. -/
theorem mem_partialMap_iff (f : @Quiver.Hom SegalGamma _ m k) (i : Fin m) (j : Fin k) :
    j ∈ partialMap f i ↔ f.hom.toFun i.succ = j.succ := by
  constructor
  · rintro ⟨h, rfl⟩
    exact (Fin.succ_pred _ h).symm
  · intro h
    have h0 : f.hom.toFun i.succ ≠ 0 := h.trans_ne (Fin.succ_ne_zero j)
    exact ⟨h0, (Fin.pred_eq_iff_eq_succ h0).2 h⟩

/-- The identity morphism gives the identity map. -/
theorem partialMap_id : partialMap (CategoryStruct.id (obj := SegalGamma) m) = PFun.id (Fin m) :=
  PFun.ext fun i j => (mem_partialMap_iff _ i j).trans
    ((Fin.succ_inj (a := i) (b := j)).trans (eq_comm.trans Part.mem_some_iff.symm))

/-- Composites of morphisms give composites of partial maps. -/
theorem partialMap_comp (f : @Quiver.Hom SegalGamma _ m k) (g : @Quiver.Hom SegalGamma _ k l) :
    partialMap (f ≫ g) = (partialMap g).comp (partialMap f) := by
  refine PFun.ext fun i j => (mem_partialMap_iff _ i j).trans ?_
  refine Iff.trans ?_ Part.mem_bind_iff.symm
  rw [SegalGamma.comp_toFun]
  constructor
  · intro h
    have h0 : f.hom.toFun i.succ ≠ 0 := fun h0 => by
      rw [h0, show g.hom.toFun 0 = 0 from g.hom.map_point] at h
      exact Fin.succ_ne_zero j h.symm
    refine ⟨_, ⟨h0, rfl⟩, (mem_partialMap_iff g _ j).2 ?_⟩
    rw [← h]
    exact congrArg _ (Fin.succ_pred _ h0)
  · rintro ⟨a, ha, hj⟩
    rw [(mem_partialMap_iff f i a).1 ha, (mem_partialMap_iff g a j).1 hj]

/-- Every partial map from `{1, …, m}` to `{1, …, k}` comes from exactly one morphism. -/
theorem bijective_partialMap :
    Function.Bijective (partialMap : @Quiver.Hom SegalGamma _ m k → (Fin m →. Fin k)) := by
  classical
  constructor
  · intro f g h
    have key (i : Fin m) (j : Fin k) :
        f.hom.toFun i.succ = j.succ ↔ g.hom.toFun i.succ = j.succ := by
      rw [← mem_partialMap_iff, ← mem_partialMap_iff, h]
    refine SegalGamma.hom_ext fun x => ?_
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · exact f.hom.map_point.trans g.hom.map_point.symm
    rcases Fin.eq_zero_or_eq_succ (f.hom.toFun i.succ) with hf | ⟨j, hj⟩
    · rcases Fin.eq_zero_or_eq_succ (g.hom.toFun i.succ) with hg | ⟨j, hj⟩
      · exact hf.trans hg.symm
      · exact ((key i j).2 hj).trans hj.symm
    · exact hj.trans ((key i j).1 hj).symm
  · intro p
    refine ⟨SegalGamma.ofFun fun i => if h : (p i).Dom then ((p i).get h).succ else 0,
      PFun.ext fun i j => (mem_partialMap_iff _ i j).trans ?_⟩
    change (if h : (p i).Dom then ((p i).get h).succ else 0) = j.succ ↔ _
    by_cases h : (p i).Dom
    · rw [dif_pos h, Fin.succ_inj]
      exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
    · rw [dif_neg h]
      exact ⟨fun e => absurd e.symm (Fin.succ_ne_zero j), fun ⟨h', _⟩ => absurd h' h⟩

/-- The Segal morphism of `β` gives the partial map that is defined at `β` only. -/
theorem dom_partialMap_segalMorphism (β : Fin m) :
    (partialMap (SegalGamma.segalMorphism m β)).Dom = {β} := by
  ext i
  change (if i.succ.val = β.succ.val then (1 : Fin 2) else 0) ≠ 0 ↔ i = β
  have e : i = β ↔ i.succ.val = β.succ.val := by rw [← Fin.ext_iff, Fin.succ_inj]
  rw [e]
  split_ifs with h
  · exact iff_of_true (by decide) h
  · exact iff_of_false (not_not_intro rfl) h

/-- The partial map is the value of the functor from pointed types to partial functions. -/
theorem map_partialMap (f : @Quiver.Hom SegalGamma _ m k) (i : Fin m) :
    (partialMap f i).map (fun j => (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin (k + 1) // x ≠ 0})) =
      pointedToPartialFun.map f.hom ⟨i.succ, Fin.succ_ne_zero i⟩ :=
  Part.ext' Iff.rfl fun h _ => Subtype.ext (Fin.succ_pred _ h)

end Published2.SegalGamma.PartialMap.Tests
