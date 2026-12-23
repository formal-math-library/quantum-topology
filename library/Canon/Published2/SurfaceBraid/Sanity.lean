import Canon.Braid.ErasingStrand
import Canon.Published2.PureBraid.Brunnian
import Canon.Published2.SurfaceBraid

/-!
# Tests for pure braids in which one strand moves

The braid of a loop, what is left of it when points are forgotten, the case of a single point, and
the agreement with the homomorphism of the library for the last strand in the plane.
-/

namespace Published2.SurfaceBraid.Sanity

open Path

variable {ι X : Type*} [DecidableEq ι] [TopologicalSpace X] (x : TopCat.configurationSpace ι X)
  (i : ι)

/-- The braid of a loop: only the point `i` moves. -/
theorem pushStrand_mk (γ : Path (X := {p : X // ∀ j ≠ i, p ≠ x.1 j})
      ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩ ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩)
    (γ' : Path x x) (h : ∀ t, (γ' t).1 = Function.update x.1 i (γ t)) :
    pushStrand x i (Homotopic.Quotient.mk γ) = Homotopic.Quotient.mk γ' :=
  (FundamentalGroup.mapOfEq_apply _ _ _).trans
    (congrArg Homotopic.Quotient.mk (Path.ext (funext fun t => (Subtype.ext (h t)).symm)))

private theorem exists_path (g : FundamentalGroup {p : X // ∀ j ≠ i, p ≠ x.1 j}
      ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩) :
    ∃ (γ : Path (X := {p : X // ∀ j ≠ i, p ≠ x.1 j}) ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩
      ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩) (γ' : Path x x),
      g = Homotopic.Quotient.mk γ ∧ pushStrand x i g = Homotopic.Quotient.mk γ' ∧
        ∀ t, (γ' t).1 = Function.update x.1 i (γ t) := by
  obtain ⟨γ, rfl⟩ := Homotopic.Quotient.mk_surjective g
  exact ⟨γ, _, rfl, FundamentalGroup.mapOfEq_apply _ _ _, fun t => rfl⟩

/-- When the moving point is forgotten, a trivial braid remains. -/
theorem pullOut_pushStrand :
    (FundamentalGroup.map (PureBraid.pullOut i) x).comp (pushStrand x i) = 1 := by
  ext g
  obtain ⟨γ, γ', rfl, h, h'⟩ := exists_path x i g
  rw [MonoidHom.comp_apply, h]
  refine congrArg Homotopic.Quotient.mk
    (Path.ext (funext fun t => Subtype.ext (funext fun j => ?_)))
  exact (congrFun (h' t) j).trans (Function.update_of_ne j.2 _ _)

/-- The moving point itself describes the loop. -/
theorem map_eval_pushStrand (g : FundamentalGroup {p : X // ∀ j ≠ i, p ≠ x.1 j}
      ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩) (ev : C(TopCat.configurationSpace ι X, X))
    (hev : ∀ w, ev w = w.1 i) :
    FundamentalGroup.mapOfEq ev (hev x) (pushStrand x i g) =
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ g := by
  obtain ⟨γ, γ', rfl, h, h'⟩ := exists_path x i g
  rw [h]
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans
    (congrArg Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
  exact (hev _).trans ((congrFun (h' t) i).trans (Function.update_self _ _ _))

/-- In the plane, for the last of the points `1, …, m + 1`, this is the homomorphism of the library.
-/
theorem fibreHom_eq (m : ℕ)
    (γ : Path (Braid.ConfigPureBraidGroup.fibreBase m) (Braid.ConfigPureBraidGroup.fibreBase m))
    (γ' : Path (X := {p : ℂ // ∀ j ≠ Fin.last m, p ≠ (Braid.orderedBase (m + 1)).1 j})
      ⟨(Braid.orderedBase (m + 1)).1 (Fin.last m),
        fun _ hj h => hj ((Braid.orderedBase (m + 1)).2 h.symm)⟩
      ⟨(Braid.orderedBase (m + 1)).1 (Fin.last m),
        fun _ hj h => hj ((Braid.orderedBase (m + 1)).2 h.symm)⟩)
    (h : ∀ t, (γ' t : ℂ) = γ t) :
    Braid.ConfigPureBraidGroup.fibreHom m (.op (.fromPath (Homotopic.Quotient.mk γ))) =
      .op (pushStrand (Braid.orderedBase (m + 1)) (Fin.last m) (Homotopic.Quotient.mk γ')) := by
  refine congrArg MulOpposite.op ((FundamentalGroup.mapOfEq_apply _ _ _).trans
    (pushStrand_mk _ _ γ' _ fun t => ?_).symm)
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Function.update_self, h]
    exact Fin.snoc_last (α := fun _ => ℂ) (γ t).1 fun k => (Braid.orderedBase m).1 k
  | cast j =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    exact Fin.snoc_castSucc (α := fun _ => ℂ) (γ t).1 (fun k => (Braid.orderedBase m).1 k) j

/-- The pure braids with a single strand are the loops of the space. -/
theorem bijective_pushStrand [Subsingleton ι] : Function.Bijective (pushStrand x i) := by
  have hm (p : X) : ∀ j ≠ i, p ≠ x.1 j := fun j hj => absurd (Subsingleton.elim j i) hj
  let f : C(TopCat.configurationSpace ι X, {p : X // ∀ j ≠ i, p ≠ x.1 j}) :=
    ⟨fun w => ⟨w.1 i, hm _⟩, continuous_induced_rng.2
      ((continuous_apply i).comp (continuous_induced_dom (f := Subtype.val)))⟩
  refine ⟨Function.LeftInverse.injective (g := FundamentalGroup.map f x) fun g => ?_, fun g => ?_⟩
  · obtain ⟨γ, γ', rfl, h, h'⟩ := exists_path x i g
    rw [h]
    refine congrArg Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    exact (congrFun (h' t) i).trans (Function.update_self _ _ _)
  · obtain ⟨γ, rfl⟩ := Homotopic.Quotient.mk_surjective g
    refine ⟨FundamentalGroup.map f x (Homotopic.Quotient.mk γ), ?_⟩
    refine pushStrand_mk x i (γ.map f.continuous) γ fun t => funext fun j => ?_
    rw [Subsingleton.elim j i]
    exact (Function.update_self i _ x.1).symm

end Published2.SurfaceBraid.Sanity
