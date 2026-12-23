import Canon.TangleGeneral.Labels.Proofs.Sides
import Canon.TangleGeneral.Labels.Proofs.StartSets

/-!
# The glued labels and their two sides

The paths to `v` on the sphere that start in one of the two closed hemispheres of `v` have
simplices forming one weakly contractible simplicial set. It is covered by the two hemispheres,
whose common part is exactly the paths starting on the equator. On each side the start moves along
the meridian to the pole, which identifies the side with the paths starting at that pole.

## Main definitions

* `TangleGeneral.Sides.hemisphere v`: the closed hemisphere around `v`.
* `TangleGeneral.Sides.sidesSpace v`, `side v s`, `middle v`: the glued labels and their parts.
* `TangleGeneral.Sides.partIso`: a part as the simplices of a space of paths.
* `TangleGeneral.Sides.toPole`: the start moved along the meridian to the pole.
* `TangleGeneral.Sides.baseVertex v`: the constant path.

## Main results

* `TangleGeneral.Sides.isWeakEquivalence_toUnit_sidesSpace`
* `TangleGeneral.Sides.isWeakEquivalence_toPole`
-/

open CategoryTheory HigherCat CobordismLow Metric unitInterval Simplicial Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Sides

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : sphere (0 : V) 1)

/-- The closed hemisphere around `v`. -/
def hemisphere : Set (sphere (0 : V) 1) := {x | 0 ≤ ⟪(v : V), (x : V)⟫}

/-- Two opposite hemispheres meet in the equator. -/
theorem hemisphere_inter : hemisphere v ∩ hemisphere (-v) = equator v :=
  Set.ext fun x => by simp [hemisphere, equator, le_antisymm_iff, and_comm]

/-- The hemisphere is off the opposite pole. -/
theorem hemisphere_subset : hemisphere v ⊆ offPole v := fun x hx h => by
  simp only [hemisphere, Set.mem_ofPred_eq, h, coe_neg_sphere, inner_neg_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at hx
  norm_num at hx

/-- The pole is in its hemisphere. -/
theorem singleton_subset_hemisphere : {v} ⊆ hemisphere v :=
  Set.singleton_subset_iff.2 real_inner_self_nonneg

/-- The meridians of a hemisphere do not pass through the origin. -/
theorem meridian_ne_zero (t : I) (x : hemisphere v) :
    (1 - (t : ℝ)) • (x.1 : V) + (t : ℝ) • ContinuousMap.const (hemisphere v) (v : V) x ≠ 0 := by
  intro h
  rw [ContinuousMap.const_apply] at h
  have h' := congrArg (fun y : V => ⟪(v : V), y⟫) h
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, inner_zero_right] at h'
  have hx : 0 ≤ ⟪(v : V), (x.1 : V)⟫ := x.2
  have ht : (t : ℝ) = 0 := by nlinarith [t.2.1, t.2.2, mul_nonneg (sub_nonneg.2 t.2.2) hx]
  rw [ht, sub_zero, one_smul, zero_smul, add_zero] at h
  exact ne_of_mem_sphere x.1.2 one_ne_zero h

/-- The meridians to the pole. -/
def meridianTrack : PathsTo.StartTrack (hemisphere v) :=
  segmentTrack (ContinuousMap.const _ (v : V)) (meridian_ne_zero v)

/-- The meridians end at the pole. -/
theorem meridianTrack_one (x : hemisphere v) : (meridianTrack v).1 (1, x) = v :=
  Subtype.ext (by
    rw [meridianTrack, segmentTrack_apply, ContinuousMap.const_apply, Set.Icc.coe_one, sub_self,
      zero_smul, zero_add, one_smul, norm_eq_of_mem_sphere, inv_one, one_smul])

/-- **The paths starting in a hemisphere are those starting at its pole** up to homotopy. -/
def poleEquiv (e : sphere (0 : V) 1) :
    ContinuousMap.HomotopyEquiv (PathsTo.StartsAt e {v}) (PathsTo.StartsAt e (hemisphere v)) :=
  PathsTo.startsAtHomotopyEquiv (singleton_subset_hemisphere v) (meridianTrack v)
    (fun t x => by
      have hx : 0 ≤ ⟪(v : V), (x.1 : V)⟫ := x.2
      change 0 ≤ ⟪(v : V), ((meridianTrack v).1 (t, x) : V)⟫
      rw [meridianTrack, segmentTrack_apply, ContinuousMap.const_apply, real_inner_smul_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere]
      have := t.2.1
      have := mul_nonneg (sub_nonneg.2 t.2.2) hx
      positivity)
    (fun x => meridianTrack_one v x)
    fun t x hx => Subtype.ext (by
      have hxv : x.1 = v := hx
      rw [meridianTrack, segmentTrack_apply, hxv, ContinuousMap.const_apply, ← add_smul,
        sub_add_cancel, one_smul, norm_eq_of_mem_sphere, inv_one, one_smul])

/-- The start moved along the meridian to the pole. -/
abbrev toPole (e : sphere (0 : V) 1) :
    C(PathsTo.StartsAt e (hemisphere v), PathsTo.StartsAt e {v}) :=
  (poleEquiv v e).invFun

/-- **Moving the start to the pole is a weak equivalence.** -/
theorem isWeakEquivalence_toPole (e : sphere (0 : V) 1) :
    HigherCat.IsWeakEquivalence (extSing.map (toPole v e)) :=
  isWeakEquivalence_extSing_map (poleEquiv v e).symm

/-- The paths starting in a hemisphere are those starting off the opposite pole. -/
theorem isWeakEquivalence_hemisphere (e : sphere (0 : V) 1) :
    HigherCat.IsWeakEquivalence
      (extSing.map (PathsTo.startsAtIncl (e := e) (hemisphere_subset v))) :=
  HigherCat.IsWeakEquivalence.of_comp_left
    (f := extSing.map (PathsTo.startsAtIncl (e := e) (singleton_subset_hemisphere v)))
    (isWeakEquivalence_extSing_map (poleEquiv v e)) (isWeakEquivalence_pole v)

/-- The simplices of paths to `v` that start in one of the two hemispheres of `v`. -/
abbrev sidesUnion : (extComplex (PathsTo v)).Subcomplex :=
  PathsTo.eitherStart v (hemisphere v) (hemisphere (-v))

/-- The glued labels. -/
abbrev sidesSpace : SSet.{0} :=
  (sidesUnion v : SSet.{0})

/-- A part of the glued labels: the paths starting in a set. -/
abbrev part (A : Set (sphere (0 : V) 1)) : (sidesSpace v).Subcomplex :=
  PathsTo.startPart v (hemisphere v) (hemisphere (-v)) A

/-- The side of a pole `s`: the paths starting in its hemisphere. -/
abbrev side (s : sphere (0 : V) 1) : (sidesSpace v).Subcomplex :=
  part v (hemisphere s)

/-- The common part of the two sides: the paths starting on the equator. -/
abbrev middle : (sidesSpace v).Subcomplex :=
  part v (equator v)

/-- The two sides cover the glued labels. -/
theorem side_sup : side v v ⊔ side v (-v) = ⊤ :=
  eq_top_iff.2 fun _ x _ => x.2

/-- The middle is in the side of `v`. -/
theorem middle_le_left : middle v ≤ side v v :=
  fun _ _ hx s => ((hemisphere_inter v).superset (hx s)).1

/-- The middle is in the side of `-v`. -/
theorem middle_le_right : middle v ≤ side v (-v) :=
  fun _ _ hx s => ((hemisphere_inter v).superset (hx s)).2

/-- The middle is the common part. -/
theorem inf_le_middle : side v v ⊓ side v (-v) ≤ middle v :=
  fun _ _ hx s => (hemisphere_inter v).subset ⟨hx.1 s, hx.2 s⟩

/-- **The glued labels are weakly contractible.** -/
theorem isWeakEquivalence_toUnit_sidesSpace :
    HigherCat.IsWeakEquivalence (toUnit (sidesSpace v)) :=
  PathsTo.isWeakEquivalence_toUnit_eitherStart (isOpen_offPole v) (isOpen_offPole (-v))
    (offPole_union v) (hemisphere_subset v) (hemisphere_subset (-v))
    (isWeakEquivalence_hemisphere v v) (isWeakEquivalence_hemisphere (-v) v) (hemisphere_inter v)
    (equator_subset v) (isWeakEquivalence_equator v)

/-- A part inside the union, as the simplices of a space of paths. -/
abbrev partIso {A : Set (sphere (0 : V) 1)} (h : PathsTo.startsIn v A ≤ sidesUnion v) :
    extComplex (PathsTo.StartsAt v A) ≅ (part v A : SSet.{0}) :=
  PathsTo.startPartIso v (hemisphere v) (hemisphere (-v)) h

/-- The equator is in the union. -/
theorem startsIn_equator_le : PathsTo.startsIn v (equator v) ≤ sidesUnion v :=
  fun _ _ hx => Or.inl fun s => ((hemisphere_inter v).superset (hx s)).1

/-- The constant path, a vertex of the side of `v`. -/
def baseVertex : (side v v : SSet.{0}) _⦋0⦌ :=
  (partIso v le_sup_left).hom.app (op ⦋0⦌)
    (ContinuousMap.const _ ⟨PathsTo.refl v, singleton_subset_hemisphere v rfl⟩)

end TangleGeneral.Sides
