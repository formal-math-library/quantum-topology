import Canon.Bridge.Proofs.HigherBord.Comparison.Member
import Canon.Bridge.Proofs.HigherBord.Families.Topological
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Canon.TangleGeneral.Continuous.Proofs.Walled.Tangle

/-!
# Families of members as walled families

A family of members without heights in `e + n` directions over a simplex is a walled family of
`n`-bordisms with intervals in time, and a walled family with a grid of space gives such a family
of members.  The points and the tangent spaces correspond under the change of coordinates.

## Main definitions

* `TangleGeneral.Continuous.walledOf F`: the walled family of a family of members.
* `TangleGeneral.Continuous.joinGrid J T`: intervals of space and of time together.
* `TangleGeneral.Continuous.walledMember J T S`: the member with given moved parts.

## Main results

* `TangleGeneral.Continuous.fibre_total_walledOf`, `verticalTangent_walledOf`
* `TangleGeneral.Continuous.isMemberFamily_walledMember`
-/

open CategoryTheory Set Canon Canon.Bordism HigherBord

noncomputable section

namespace TangleGeneral.Continuous

variable {e n m : ℕ} {K : Fin (e + n) → ℕ} {b : SimplexCategory}

section OfParamFamily

variable (F : ParamFamily n (e + n) m K (TopologicalSimplex b.len))

/-- The walled family of a family of members. -/
def walledOf : BordismFamily n m (fun i ↦ K (Fin.natAdd e i)) b.len :=
  toWalled (ParamFamily.topologicalEquiv F)

/-- The intervals of space of a family of members. -/
abbrev spaceGridOf : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) b.len :=
  spaceGrid F.grid.toIntervalGrid

/-- The points of the parts of the walled family are the moved points of those of the members. -/
theorem fibre_part_walledOf (β : Fin m) (s : TopologicalSimplex b.len) :
    fibre ((walledOf F).part β) s = prependTimesEquiv e n '' (F.member s).part β := by
  ext q
  constructor
  · rintro ⟨⟨p, t⟩, hp, hpq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hpq
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p, s), hp, rfl⟩

/-- The points of the walled family are the moved points of the members. -/
theorem fibre_total_walledOf (s : TopologicalSimplex b.len) :
    fibre (walledOf F).total s = prependTimesEquiv e n '' (F.member s).union := by
  simp only [FamilyMember.union, image_iUnion, ← fibre_part_walledOf]
  ext q
  simp [fibre, BordismFamily.total]

/-- The walled family of members without heights is walled. -/
theorem isWalled_walledOf (h : ∀ s, ∀ p ∈ (F.member s).union, p.1 = 0) :
    IsWalled (spaceGridOf F) (walledOf F) :=
  isWalled_toWalled (ParamFamily.topologicalEquiv F) fun p hp ↦
    have ⟨β, hβ⟩ := mem_iUnion.1 hp
    h p.2 p.1 (mem_iUnion.2 ⟨β, hβ⟩)

/-- The tangent spaces of the walled family are the moved tangent spaces of the members. -/
theorem verticalTangent_walledOf (p : Canon.Bordism.Ambient (e + n))
    (s : TopologicalSimplex b.len) :
    verticalTangent (walledOf F).total (prependTimesEquiv e n p, s) =
      (Submodule.span ℝ (tangentConeAt ℝ (F.member s).union p)).map
        (prependTimesEquiv e n).toLinearMap := by
  change Submodule.span ℝ (tangentConeAt ℝ (fibre (walledOf F).total s) _) = _
  rw [fibre_total_walledOf, Submodule.map_span]
  exact congrArg _ (tangentConeAt_image (prependTimesEquiv e n).toContinuousLinearMap
    (prependTimesEquiv e n).symm.toContinuousLinearMap
    (prependTimesEquiv e n).symm_apply_apply _ _)

end OfParamFamily

/-- Intervals of space and of time together. -/
def joinGrid {l : ℕ} (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) l)
    (T : IntervalGrid (fun i : Fin n ↦ K (Fin.natAdd e i)) l) : IntervalGrid K l :=
  fun i ↦ Fin.addCases (motive := fun i ↦ IntervalFamily (K i) l) J T i

/-- The intervals of space of a joined grid. -/
@[simp]
theorem spaceGrid_joinGrid {l : ℕ} (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) l)
    (T : IntervalGrid (fun i : Fin n ↦ K (Fin.natAdd e i)) l) : spaceGrid (joinGrid J T) = J :=
  funext fun _ ↦ Fin.addCases_left _

/-- The intervals of time of a joined grid. -/
@[simp]
theorem timeGrid_joinGrid {l : ℕ} (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) l)
    (T : IntervalGrid (fun i : Fin n ↦ K (Fin.natAdd e i)) l) : timeGrid (joinGrid J T) = T :=
  funext fun _ ↦ Fin.addCases_right _

/-- Joining the intervals of space and of time of a grid gives it back. -/
theorem joinGrid_spaceGrid_timeGrid {l : ℕ} (I : IntervalGrid K l) :
    joinGrid (spaceGrid I) (timeGrid I) = I :=
  funext fun i ↦ Fin.addCases (fun _ ↦ Fin.addCases_left _) (fun _ ↦ Fin.addCases_right _) i

section Member

variable (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) b.len)
  (T : IntervalGrid (fun i : Fin n ↦ K (Fin.natAdd e i)) b.len)
  (S : Fin m → Set (Canon.Bordism.Ambient n)) (s : TopologicalSimplex b.len)

/-- The member with the intervals of two grids at a parameter whose moved parts are given sets. -/
def walledMember : FamilyMember (e + n) m K where
  lo i j := (joinGrid J T i).lo j s
  hi i j := (joinGrid J T i).hi j s
  part β := prependTimesEquiv e n ⁻¹' S β

/-- The points of a member with given moved parts. -/
theorem union_walledMember :
    (walledMember J T S s).union = prependTimesEquiv e n ⁻¹' ⋃ β, S β :=
  preimage_iUnion.symm

end Member

/-- The members of a walled family form a family without heights. -/
theorem isMemberFamily_walledMember (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) b.len)
    (τ : BordismFamily n m (fun i ↦ K (Fin.natAdd e i)) b.len) (hτ : IsWalled J τ) :
    (IsMemberFamily n fun s ↦ walledMember J τ.intervals (fun β ↦ fibre (τ.part β) s) s) ∧
      ∀ s, ∀ p ∈ (walledMember J τ.intervals (fun β ↦ fibre (τ.part β) s) s).union, p.1 = 0 := by
  have hw : IsWalled (spaceGrid (joinGrid J τ.intervals)) τ := by rwa [spaceGrid_joinGrid]
  have hI : τ.intervals = timeGrid (joinGrid J τ.intervals) := (timeGrid_joinGrid _ _).symm
  refine ⟨⟨ParamFamily.topologicalEquiv.symm (ofWalled _ τ hI hw), funext fun s ↦
    FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun p ↦ ?_)⟩, fun s p hp ↦ ?_⟩
  · exact mem_part_ofWalled_iff hw (hI := hI) (p := (p, s))
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact zero_ofWalled hw (hI := hI) (p, s) (mem_iUnion.2
      ⟨β, (mem_part_ofWalled_iff hw (hI := hI) (p := (p, s))).2 hβ⟩)

/-- Over a simplex the members of the walled family of a family are its members. -/
theorem walledMember_walledOf (F : ParamFamily n (e + n) m K (TopologicalSimplex b.len))
    (s : TopologicalSimplex b.len) :
    walledMember (spaceGridOf F) (walledOf F).intervals
      (fun β ↦ fibre ((walledOf F).part β) s) s = F.member s := by
  have hI : joinGrid (spaceGridOf F) (walledOf F).intervals = F.grid.toIntervalGrid :=
    joinGrid_spaceGrid_timeGrid _
  refine FamilyMember.ext ?_ ?_ (funext fun β ↦ ?_)
  · simp only [walledMember, hI]
    rfl
  · simp only [walledMember, hI]
    rfl
  · simp only [walledMember, fibre_part_walledOf]
    exact preimage_image_eq _ (prependTimesEquiv e n).injective

end TangleGeneral.Continuous
