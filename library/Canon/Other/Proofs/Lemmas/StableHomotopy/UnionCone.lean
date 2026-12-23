import Canon.Other.Proofs.Lemmas.StableHomotopy.HalfSmash
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionExact
import Mathlib.Topology.UrysohnsLemma

/-!
# Excision for half smash products of a union of two open sets

For open sets `U` and `V` with normal union, a partition of unity makes the cone of
`(U ∩ V)₊ ∧ Y → V₊ ∧ Y` based homotopy equivalent to the cone of `U₊ ∧ Y → (U ∪ V)₊ ∧ Y`: over the
points where the function subordinate to `U` is small the inverse stays in `V`, elsewhere it climbs
the cone to the vertex.

## Main results

* `Canon.StableHomotopy.UnionCone.stableEquivalences_excision`: the comparison of the two cones is
  a stable equivalence of suspension spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval

namespace UnionCone

variable {X : Type} [TopologicalSpace X] {Y : TopCat.{0}} (y₀ : Y) (U V : Set X)

/-- The inclusion of the intersection in the second set. -/
abbrev interToRight : C(↥(U ∩ V), ↥V) :=
  ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩

/-- The inclusion of the first set in the union. -/
abbrev leftToUnion : C(↥U, ↥(U ∪ V)) :=
  ⟨Set.inclusion Set.subset_union_left, continuous_inclusion _⟩

/-- The inclusion of the second set in the union. -/
abbrev rightToUnion : C(↥V, ↥(U ∪ V)) :=
  ⟨Set.inclusion Set.subset_union_right, continuous_inclusion _⟩

/-- The inclusion of the intersection in the first set. -/
abbrev interToLeft : C(↥(U ∩ V), ↥U) :=
  ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩

/-- The cone of the inclusion of the intersection in the second set. -/
abbrev interCone : TopCat.{0} :=
  coneSpace (HalfSmash.map y₀ (interToRight U V)) (HalfSmash.base _ y₀) (HalfSmash.base _ y₀)

/-- The vertex of the cone of the intersection. -/
abbrev interVertex : interCone y₀ U V :=
  coneBase (HalfSmash.map y₀ (interToRight U V)) (HalfSmash.base _ y₀) (HalfSmash.base _ y₀)

/-- The cone of the inclusion of the first set in the union. -/
abbrev unionCone : TopCat.{0} :=
  coneSpace (HalfSmash.map y₀ (leftToUnion U V)) (HalfSmash.base _ y₀) (HalfSmash.base _ y₀)

/-- The vertex of the cone of the union. -/
abbrev unionVertex : unionCone y₀ U V :=
  coneBase (HalfSmash.map y₀ (leftToUnion U V)) (HalfSmash.base _ y₀) (HalfSmash.base _ y₀)

/-- A point of the intersection and of the cylinder in the cone of the intersection. -/
def interLine : C((↥(U ∩ V) × Y) × I, interCone y₀ U V) :=
  (MappingCone.ofLine _ _ _).comp ((HalfSmash.mk _ y₀).prodMap (ContinuousMap.id I))

/-- A point of the second set in the cone of the intersection. -/
def interTarget : C(↥V × Y, interCone y₀ U V) :=
  (MappingCone.ofTarget _ _ _).comp (HalfSmash.mk _ y₀)

/-- A point of the first set and of the cylinder in the cone of the union. -/
def unionLine : C((↥U × Y) × I, unionCone y₀ U V) :=
  (MappingCone.ofLine _ _ _).comp ((HalfSmash.mk _ y₀).prodMap (ContinuousMap.id I))

/-- A point of the union in the cone of the union. -/
def unionTarget : C(↥(U ∪ V) × Y, unionCone y₀ U V) :=
  (MappingCone.ofTarget _ _ _).comp (HalfSmash.mk _ y₀)

theorem interLine_zero (p : ↥(U ∩ V) × Y) :
    interLine y₀ U V (p, 0) = interTarget y₀ U V (interToRight U V p.1, p.2) :=
  MappingCone.ofLine_zero _

theorem interLine_one (p : ↥(U ∩ V) × Y) : interLine y₀ U V (p, 1) = interVertex y₀ U V :=
  MappingCone.ofLine_one _

theorem interLine_base (x : ↥(U ∩ V)) (t : I) :
    interLine y₀ U V ((x, y₀), t) = interVertex y₀ U V :=
  (congrArg (fun c => MappingCone.ofLine _ _ _ (c, t)) (HalfSmash.mk_base x)).trans
    (MappingCone.ofLine_base t)

theorem interTarget_base (x : ↥V) : interTarget y₀ U V (x, y₀) = interVertex y₀ U V :=
  congrArg (MappingCone.ofTarget _ _ _) (HalfSmash.mk_base x)

theorem unionLine_zero (p : ↥U × Y) :
    unionLine y₀ U V (p, 0) = unionTarget y₀ U V (leftToUnion U V p.1, p.2) :=
  MappingCone.ofLine_zero _

theorem unionLine_one (p : ↥U × Y) : unionLine y₀ U V (p, 1) = unionVertex y₀ U V :=
  MappingCone.ofLine_one _

theorem unionLine_base (x : ↥U) (t : I) :
    unionLine y₀ U V ((x, y₀), t) = unionVertex y₀ U V :=
  (congrArg (fun c => MappingCone.ofLine _ _ _ (c, t)) (HalfSmash.mk_base x)).trans
    (MappingCone.ofLine_base t)

theorem unionTarget_base (x : ↥(U ∪ V)) : unionTarget y₀ U V (x, y₀) = unionVertex y₀ U V :=
  congrArg (MappingCone.ofTarget _ _ _) (HalfSmash.mk_base x)

/-- The comparison of the cone of the intersection with the cone of the union. -/
def excision : C(interCone y₀ U V, unionCone y₀ U V) :=
  MappingCone.desc ((MappingCone.ofTarget _ _ _).comp (HalfSmash.map y₀ (rightToUnion U V)))
    ((MappingCone.ofLine _ _ _).comp
      ((HalfSmash.map y₀ (interToLeft U V)).prodMap (ContinuousMap.id I)))
    (fun a => (MappingCone.ofLine_zero _).trans (congrArg (MappingCone.ofTarget _ _ _)
      (by induction a using HalfSmash.induction <;> rfl)))
    (fun _ => MappingCone.ofLine_one _) (fun t => MappingCone.ofLine_base t)

theorem excision_interVertex : excision y₀ U V (interVertex y₀ U V) = unionVertex y₀ U V :=
  rfl

/-- A continuous function on the union of `U` and `V` with values in the interval that is positive
only in `U` and less than one only in `V`. -/
structure Partition where
  /-- The function. -/
  φ : C(↥(U ∪ V), ℝ)
  nonneg : ∀ w, 0 ≤ φ w
  le_one : ∀ w, φ w ≤ 1
  mem_left : ∀ w, 0 < φ w → (w : X) ∈ U
  mem_right : ∀ w, φ w < 1 → (w : X) ∈ V

/-- A normal union of two open sets has a partition. -/
theorem nonempty_partition [NormalSpace ↥(U ∪ V)] (hU : IsOpen U) (hV : IsOpen V) :
    Nonempty (Partition U V) := by
  obtain ⟨f, h₀, h₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    (hU.preimage (continuous_subtype_val (p := (· ∈ U ∪ V)))).isClosed_compl
    (hV.preimage (continuous_subtype_val (p := (· ∈ U ∪ V)))).isClosed_compl
    (Set.disjoint_left.2 fun w hw hw' => w.2.elim hw hw')
  exact ⟨{ φ := f
           nonneg := fun w => (hf w).1
           le_one := fun w => (hf w).2
           mem_left := fun w hw => by_contra fun h => hw.ne' (h₀ h)
           mem_right := fun w hw => by_contra fun h => hw.ne (h₁ h) }⟩

variable {U V} (P : Partition U V)

/-- The height in the cone over a point: zero where the function is at most a third, one where it
is at least two thirds. -/
def height : C(↥(U ∪ V), I) :=
  ⟨fun w => Set.projIcc 0 1 zero_le_one (3 * P.φ w - 1),
    continuous_projIcc.comp ((continuous_const.mul (map_continuous P.φ)).sub continuous_const)⟩

theorem height_eq_zero {w : ↥(U ∪ V)} (h : P.φ w < 1 / 3) : height P w = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

theorem height_eq_one {w : ↥(U ∪ V)} (h : 2 / 3 < P.φ w) : height P w = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

/-- The inverse on the union: stay in `V`, climb, reach the vertex. -/
def descendValue (p : ↥(U ∪ V) × Y) : interCone y₀ U V :=
  if h₀ : 0 < P.φ p.1 then
    if h₁ : P.φ p.1 < 1 then
      interLine y₀ U V ((⟨p.1.1, P.mem_left _ h₀, P.mem_right _ h₁⟩, p.2), height P p.1)
    else interVertex y₀ U V
  else interTarget y₀ U V (⟨p.1.1, P.mem_right _ (lt_of_le_of_lt (not_lt.1 h₀) one_pos)⟩, p.2)

theorem descendValue_of_lt {p : ↥(U ∪ V) × Y} (h : P.φ p.1 < 1 / 3) :
    descendValue y₀ P p =
      interTarget y₀ U V (⟨p.1.1, P.mem_right _ (h.trans (by norm_num))⟩, p.2) := by
  unfold descendValue
  split_ifs with h₀ h₁
  · rw [height_eq_zero P h, interLine_zero]
    rfl
  · exact absurd (h.trans (by norm_num)) h₁
  · rfl

theorem descendValue_of_gt {p : ↥(U ∪ V) × Y} (h : 2 / 3 < P.φ p.1) :
    descendValue y₀ P p = interVertex y₀ U V := by
  unfold descendValue
  split_ifs with h₀ h₁
  · rw [height_eq_one P h, interLine_one]
  · rfl
  · exact absurd (lt_trans (by norm_num) h) h₀

theorem continuous_descendValue : Continuous (descendValue y₀ P) := by
  have hφ : Continuous fun p : ↥(U ∪ V) × Y => P.φ p.1 := (map_continuous P.φ).comp continuous_fst
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_or_ge (P.φ p.1) (1 / 3) with h | h
  · refine ContinuousOn.continuousAt ?_ ((isOpen_lt hφ continuous_const).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((interTarget y₀ U V).continuous.comp
      (f := fun q : {q : ↥(U ∪ V) × Y | P.φ q.1 < 1 / 3} =>
        ((⟨q.1.1.1, P.mem_right _ (q.2.trans (by norm_num))⟩ : ↥V), q.1.2)) ?_).congr
        fun q => (descendValue_of_lt y₀ P q.2).symm
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      _).prodMk (continuous_snd.comp continuous_subtype_val)
  rcases lt_or_ge (2 / 3) (P.φ p.1) with h' | h'
  · refine ContinuousOn.continuousAt ?_ ((isOpen_lt continuous_const hφ).mem_nhds h')
    exact continuousOn_const.congr fun q hq => descendValue_of_gt y₀ P hq
  · refine ContinuousOn.continuousAt (s := {q | 0 < P.φ q.1} ∩ {q | P.φ q.1 < 1}) ?_
      (((isOpen_lt continuous_const hφ).inter (isOpen_lt hφ continuous_const)).mem_nhds
        ⟨lt_of_lt_of_le (by norm_num) h, lt_of_le_of_lt h' (by norm_num)⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((interLine y₀ U V).continuous.comp
      (f := fun q : ↥({q : ↥(U ∪ V) × Y | 0 < P.φ q.1} ∩ {q | P.φ q.1 < 1}) =>
        (((⟨q.1.1.1, P.mem_left _ q.2.1, P.mem_right _ q.2.2⟩ : ↥(U ∩ V)), q.1.2),
          height P q.1.1)) ?_).congr
        fun q => ((dif_pos q.2.1).trans (dif_pos q.2.2)).symm
    exact (((continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)).prodMk
          ((map_continuous (height P)).comp (continuous_fst.comp continuous_subtype_val))

theorem descendValue_base (w : ↥(U ∪ V)) : descendValue y₀ P (w, y₀) = interVertex y₀ U V := by
  unfold descendValue
  split_ifs
  exacts [interLine_base .., rfl, interTarget_base ..]

/-- The inverse on a line over the first set: climb at least to the height of its point. -/
def descendLineValue (q : (↥U × Y) × I) : interCone y₀ U V :=
  if h : P.φ (leftToUnion U V q.1.1) < 1 then
    interLine y₀ U V
      ((⟨q.1.1.1, q.1.1.2, P.mem_right (leftToUnion U V q.1.1) h⟩, q.1.2),
        max (height P (leftToUnion U V q.1.1)) q.2)
  else interVertex y₀ U V

theorem descendLineValue_of_gt {q : (↥U × Y) × I} (h : 2 / 3 < P.φ (leftToUnion U V q.1.1)) :
    descendLineValue y₀ P q = interVertex y₀ U V := by
  unfold descendLineValue
  split_ifs
  · rw [height_eq_one P h, max_eq_left unitInterval.le_one', interLine_one]
  · rfl

theorem descendLineValue_of_lt {q : (↥U × Y) × I} (h : P.φ (leftToUnion U V q.1.1) < 1) :
    descendLineValue y₀ P q = interLine y₀ U V
      ((⟨q.1.1.1, q.1.1.2, P.mem_right (leftToUnion U V q.1.1) h⟩, q.1.2),
        max (height P (leftToUnion U V q.1.1)) q.2) :=
  dif_pos h

theorem continuous_descendLineValue : Continuous (descendLineValue y₀ P) := by
  have hφ : Continuous fun q : (↥U × Y) × I => P.φ (leftToUnion U V q.1.1) :=
    (map_continuous P.φ).comp ((map_continuous _).comp (continuous_fst.comp continuous_fst))
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge (2 / 3) (P.φ (leftToUnion U V q.1.1)) with h | h
  · refine ContinuousOn.continuousAt ?_ ((isOpen_lt continuous_const hφ).mem_nhds h)
    exact continuousOn_const.congr fun q hq => descendLineValue_of_gt y₀ P hq
  · refine ContinuousOn.continuousAt (s := {q | P.φ (leftToUnion U V q.1.1) < 1}) ?_
      ((isOpen_lt hφ continuous_const).mem_nhds (lt_of_le_of_lt h (by norm_num)))
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((interLine y₀ U V).continuous.comp
      (f := fun q : {q : (↥U × Y) × I | P.φ (leftToUnion U V q.1.1) < 1} =>
        (((⟨q.1.1.1.1, q.1.1.1.2, P.mem_right (leftToUnion U V q.1.1.1) q.2⟩ : ↥(U ∩ V)),
          q.1.1.2), max (height P (leftToUnion U V q.1.1.1)) q.1.2)) ?_).congr
        fun q => (descendLineValue_of_lt y₀ P q.2).symm
    have hx := continuous_fst.comp (continuous_fst.comp
      (continuous_subtype_val (p := fun q : (↥U × Y) × I => P.φ (leftToUnion U V q.1.1) < 1)))
    exact (((continuous_subtype_val.comp hx).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((((map_continuous (height P)).comp ((map_continuous _).comp hx))).max
          (continuous_snd.comp continuous_subtype_val))

theorem descendLineValue_zero (p : ↥U × Y) :
    descendLineValue y₀ P (p, 0) = descendValue y₀ P (leftToUnion U V p.1, p.2) := by
  unfold descendLineValue descendValue
  rcases (P.nonneg (leftToUnion U V p.1)).lt_or_eq with h₀ | h₀
  · rw [dif_pos h₀, max_eq_left (show (0 : I) ≤ _ from unitInterval.nonneg')]
    rfl
  · have h : P.φ (leftToUnion U V p.1) < 1 / 3 := by rw [← h₀]; norm_num
    rw [dif_pos (h.trans (by norm_num)), dif_neg h₀.not_lt,
      max_eq_left (show (0 : I) ≤ _ from unitInterval.nonneg'), height_eq_zero P h, interLine_zero]
    rfl

theorem descendLineValue_one (p : ↥U × Y) :
    descendLineValue y₀ P (p, 1) = interVertex y₀ U V := by
  unfold descendLineValue
  split_ifs
  · rw [max_eq_right unitInterval.le_one', interLine_one]
  · rfl

theorem descendLineValue_base (x : ↥U) (t : I) :
    descendLineValue y₀ P ((x, y₀), t) = interVertex y₀ U V := by
  unfold descendLineValue
  split_ifs
  exacts [interLine_base .., rfl]

/-- The inverse of the comparison given by a partition. -/
def descend : C(unionCone y₀ U V, interCone y₀ U V) :=
  MappingCone.desc
    (HalfSmash.lift ⟨descendValue y₀ P, continuous_descendValue y₀ P⟩ (interVertex y₀ U V)
      (descendValue_base y₀ P))
    (HalfSmash.liftProd ⟨descendLineValue y₀ P, continuous_descendLineValue y₀ P⟩
      (ContinuousMap.const I (interVertex y₀ U V)) (descendLineValue_base y₀ P))
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p => exact descendLineValue_zero y₀ P p
      | point => rfl)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p => exact descendLineValue_one y₀ P p
      | point => rfl) fun _ => rfl

theorem descend_unionVertex : descend y₀ P (unionVertex y₀ U V) = interVertex y₀ U V :=
  rfl

/-- The homotopy on the union: climb by a part of the height. -/
def riseValue (q : (↥(U ∪ V) × Y) × I) : unionCone y₀ U V :=
  if h : 0 < P.φ q.1.1 then
    unionLine y₀ U V ((⟨q.1.1.1, P.mem_left _ h⟩, q.1.2), q.2 * height P q.1.1)
  else unionTarget y₀ U V q.1

theorem riseValue_of_lt {q : (↥(U ∪ V) × Y) × I} (h : P.φ q.1.1 < 1 / 3) :
    riseValue y₀ P q = unionTarget y₀ U V q.1 := by
  unfold riseValue
  split_ifs
  · rw [height_eq_zero P h, mul_zero, unionLine_zero]
    rfl
  · rfl

theorem riseValue_of_pos {q : (↥(U ∪ V) × Y) × I} (h : 0 < P.φ q.1.1) :
    riseValue y₀ P q =
      unionLine y₀ U V ((⟨q.1.1.1, P.mem_left _ h⟩, q.1.2), q.2 * height P q.1.1) :=
  dif_pos h

theorem continuous_riseValue : Continuous (riseValue y₀ P) := by
  have hφ : Continuous fun q : (↥(U ∪ V) × Y) × I => P.φ q.1.1 :=
    (map_continuous P.φ).comp (continuous_fst.comp continuous_fst)
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge (P.φ q.1.1) (1 / 3) with h | h
  · refine ContinuousOn.continuousAt ?_ ((isOpen_lt hφ continuous_const).mem_nhds h)
    exact (((unionTarget y₀ U V).continuous.comp continuous_fst).continuousOn).congr
      fun q hq => riseValue_of_lt y₀ P hq
  · refine ContinuousOn.continuousAt (s := {q | 0 < P.φ q.1.1}) ?_
      ((isOpen_lt continuous_const hφ).mem_nhds (lt_of_lt_of_le (by norm_num) h))
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((unionLine y₀ U V).continuous.comp
      (f := fun q : {q : (↥(U ∪ V) × Y) × I | 0 < P.φ q.1.1} =>
        (((⟨q.1.1.1.1, P.mem_left _ q.2⟩ : ↥U), q.1.1.2), q.1.2 * height P q.1.1.1)) ?_).congr
        fun q => (riseValue_of_pos y₀ P q.2).symm
    have hx := continuous_fst.comp (continuous_fst.comp
      (continuous_subtype_val (p := fun q : (↥(U ∪ V) × Y) × I => 0 < P.φ q.1.1)))
    exact (((continuous_subtype_val.comp hx).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp continuous_subtype_val).mul ((map_continuous (height P)).comp hx))

theorem riseValue_base (w : ↥(U ∪ V)) (s : I) :
    riseValue y₀ P ((w, y₀), s) = unionVertex y₀ U V := by
  unfold riseValue
  split_ifs
  exacts [unionLine_base .., unionTarget_base ..]

theorem riseValue_zero (p : ↥(U ∪ V) × Y) : riseValue y₀ P (p, 0) = unionTarget y₀ U V p := by
  unfold riseValue
  split_ifs
  · rw [zero_mul, unionLine_zero]
    rfl
  · rfl

theorem riseValue_one (p : ↥(U ∪ V) × Y) :
    riseValue y₀ P (p, 1) = excision y₀ U V (descendValue y₀ P p) := by
  unfold riseValue descendValue
  split_ifs with h₀ h₁
  · rw [one_mul]
    rfl
  · rw [one_mul, height_eq_one P (lt_of_lt_of_le (by norm_num) (not_lt.1 h₁)), unionLine_one]
    rfl
  · rfl

/-- The homotopy of the composite on the cone of the union to the identity. -/
def rise : C(unionCone y₀ U V, C(I, unionCone y₀ U V)) :=
  MappingCone.desc
    (HalfSmash.lift (⟨riseValue y₀ P, continuous_riseValue y₀ P⟩ :
        C((↥(U ∪ V) × Y) × I, unionCone y₀ U V)).curry
      (ContinuousMap.const I (unionVertex y₀ U V))
      fun w => ContinuousMap.ext (riseValue_base y₀ P w))
    (HalfSmash.liftProd
      (⟨fun q => unionLine y₀ U V (q.1.1, max (q.2 * height P (leftToUnion U V q.1.1.1)) q.1.2),
          (unionLine y₀ U V).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.mul ((map_continuous (height P)).comp ((map_continuous _).comp
              (continuous_fst.comp (continuous_fst.comp continuous_fst))))).max
                (continuous_snd.comp continuous_fst)))⟩ :
        C(((↥U × Y) × I) × I, unionCone y₀ U V)).curry
      (ContinuousMap.const I (ContinuousMap.const I (unionVertex y₀ U V)))
      fun x t => ContinuousMap.ext fun _ => unionLine_base y₀ U V x _)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p =>
        refine ContinuousMap.ext fun s => ?_
        show unionLine y₀ U V (p, max _ 0) = riseValue y₀ P ((leftToUnion U V p.1, p.2), s)
        rw [max_eq_left (show (0 : I) ≤ _ from unitInterval.nonneg')]
        unfold riseValue
        split_ifs with h
        · rfl
        · rw [height_eq_zero P (lt_of_le_of_lt (not_lt.1 h) (by norm_num)), mul_zero,
            unionLine_zero]
      | point => rfl)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p =>
        refine ContinuousMap.ext fun s => ?_
        show unionLine y₀ U V (p, max _ 1) = unionVertex y₀ U V
        rw [max_eq_right unitInterval.le_one', unionLine_one]
      | point => rfl)
    fun _ => rfl

/-- The composite on the cone of the union is based homotopic to the identity. -/
theorem excision_comp_descend :
    ((excision y₀ U V).comp (descend y₀ P)).HomotopicRel (ContinuousMap.id _)
      {unionVertex y₀ U V} := by
  refine ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun q => rise y₀ P q.2 q.1
    continuous_toFun := Continuous.eval
      ((map_continuous (rise y₀ P)).comp continuous_snd) continuous_fst
    map_zero_left := fun c => ?_
    map_one_left := fun c => ?_
    prop' := fun t c hc => by
      rw [Set.mem_singleton_iff] at hc
      subst hc
      rfl }⟩
  · induction c using MappingCone.induction with
    | line a τ =>
      induction a using HalfSmash.induction with
      | pair p =>
        show unionLine y₀ U V (p, max (0 * _) τ) = unionLine y₀ U V (p, τ)
        rw [zero_mul, max_eq_right (show (0 : I) ≤ τ from unitInterval.nonneg')]
      | point => exact (MappingCone.ofLine_base τ).symm
    | target a =>
      induction a using HalfSmash.induction with
      | pair p => exact riseValue_zero y₀ P p
      | point => rfl
  · induction c using MappingCone.induction with
    | line a τ =>
      induction a using HalfSmash.induction with
      | pair p =>
        show unionLine y₀ U V (p, max (1 * _) τ) =
          excision y₀ U V (descendLineValue y₀ P (p, τ))
        unfold descendLineValue
        split_ifs with h
        · rw [one_mul]
          rfl
        · rw [one_mul, height_eq_one P (lt_of_lt_of_le (by norm_num) (not_lt.1 h)),
            max_eq_left unitInterval.le_one', unionLine_one]
          rfl
      | point => rfl
    | target a =>
      induction a using HalfSmash.induction with
      | pair p => exact riseValue_one y₀ P p
      | point => rfl

/-- The homotopy on the second set: climb by a part of the height. -/
def climbValue (q : (↥V × Y) × I) : interCone y₀ U V :=
  if h : 0 < P.φ (rightToUnion U V q.1.1) then
    interLine y₀ U V ((⟨q.1.1.1, P.mem_left (rightToUnion U V q.1.1) h, q.1.1.2⟩, q.1.2),
      q.2 * height P (rightToUnion U V q.1.1))
  else interTarget y₀ U V q.1

theorem climbValue_of_lt {q : (↥V × Y) × I} (h : P.φ (rightToUnion U V q.1.1) < 1 / 3) :
    climbValue y₀ P q = interTarget y₀ U V q.1 := by
  unfold climbValue
  split_ifs
  · rw [height_eq_zero P h, mul_zero, interLine_zero]
    rfl
  · rfl

theorem climbValue_of_pos {q : (↥V × Y) × I} (h : 0 < P.φ (rightToUnion U V q.1.1)) :
    climbValue y₀ P q = interLine y₀ U V
      ((⟨q.1.1.1, P.mem_left (rightToUnion U V q.1.1) h, q.1.1.2⟩, q.1.2),
        q.2 * height P (rightToUnion U V q.1.1)) :=
  dif_pos h

theorem continuous_climbValue : Continuous (climbValue y₀ P) := by
  have hφ : Continuous fun q : (↥V × Y) × I => P.φ (rightToUnion U V q.1.1) :=
    (map_continuous P.φ).comp ((map_continuous _).comp (continuous_fst.comp continuous_fst))
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge (P.φ (rightToUnion U V q.1.1)) (1 / 3) with h | h
  · refine ContinuousOn.continuousAt ?_ ((isOpen_lt hφ continuous_const).mem_nhds h)
    exact (((interTarget y₀ U V).continuous.comp continuous_fst).continuousOn).congr
      fun q hq => climbValue_of_lt y₀ P hq
  · refine ContinuousOn.continuousAt (s := {q | 0 < P.φ (rightToUnion U V q.1.1)}) ?_
      ((isOpen_lt continuous_const hφ).mem_nhds (lt_of_lt_of_le (by norm_num) h))
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((interLine y₀ U V).continuous.comp
      (f := fun q : {q : (↥V × Y) × I | 0 < P.φ (rightToUnion U V q.1.1)} =>
        (((⟨q.1.1.1.1, P.mem_left (rightToUnion U V q.1.1.1) q.2, q.1.1.1.2⟩ : ↥(U ∩ V)), q.1.1.2),
          q.1.2 * height P (rightToUnion U V q.1.1.1))) ?_).congr
        fun q => (climbValue_of_pos y₀ P q.2).symm
    have hx := continuous_fst.comp (continuous_fst.comp (continuous_subtype_val
      (p := fun q : (↥V × Y) × I => 0 < P.φ (rightToUnion U V q.1.1))))
    exact (((continuous_subtype_val.comp hx).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp continuous_subtype_val).mul
          ((map_continuous (height P)).comp ((map_continuous _).comp hx)))

theorem climbValue_base (x : ↥V) (s : I) :
    climbValue y₀ P ((x, y₀), s) = interVertex y₀ U V := by
  unfold climbValue
  split_ifs
  exacts [interLine_base .., interTarget_base ..]

theorem climbValue_zero (p : ↥V × Y) : climbValue y₀ P (p, 0) = interTarget y₀ U V p := by
  unfold climbValue
  split_ifs
  · rw [zero_mul, interLine_zero]
    rfl
  · rfl

theorem climbValue_one (p : ↥V × Y) :
    climbValue y₀ P (p, 1) = descend y₀ P (excision y₀ U V (interTarget y₀ U V p)) := by
  show _ = descendValue y₀ P (rightToUnion U V p.1, p.2)
  unfold climbValue descendValue
  split_ifs with h₀ h₁
  · rw [one_mul]
    rfl
  · rw [one_mul, height_eq_one P (lt_of_lt_of_le (by norm_num) (not_lt.1 h₁)), interLine_one]
  · rfl

/-- The homotopy of the composite on the cone of the intersection to the identity. -/
def climb : C(interCone y₀ U V, C(I, interCone y₀ U V)) :=
  MappingCone.desc
    (HalfSmash.lift (⟨climbValue y₀ P, continuous_climbValue y₀ P⟩ :
        C((↥V × Y) × I, interCone y₀ U V)).curry
      (ContinuousMap.const I (interVertex y₀ U V))
      fun x => ContinuousMap.ext (climbValue_base y₀ P x))
    (HalfSmash.liftProd
      (⟨fun q => interLine y₀ U V
          (q.1.1, max (q.2 * height P (leftToUnion U V (interToLeft U V q.1.1.1))) q.1.2),
          (interLine y₀ U V).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.mul ((map_continuous (height P)).comp ((map_continuous _).comp
              ((map_continuous _).comp (continuous_fst.comp
                (continuous_fst.comp continuous_fst)))))).max
                (continuous_snd.comp continuous_fst)))⟩ :
        C(((↥(U ∩ V) × Y) × I) × I, interCone y₀ U V)).curry
      (ContinuousMap.const I (ContinuousMap.const I (interVertex y₀ U V)))
      fun x t => ContinuousMap.ext fun _ => interLine_base y₀ U V x _)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p =>
        refine ContinuousMap.ext fun s => ?_
        show interLine y₀ U V (p, max _ 0) = climbValue y₀ P ((interToRight U V p.1, p.2), s)
        rw [max_eq_left (show (0 : I) ≤ _ from unitInterval.nonneg')]
        unfold climbValue
        split_ifs with h
        · rfl
        · change ¬0 < P.φ (leftToUnion U V (interToLeft U V p.1)) at h
          rw [height_eq_zero P (lt_of_le_of_lt (not_lt.1 h) (by norm_num)), mul_zero,
            interLine_zero]
      | point => rfl)
    (fun a => by
      induction a using HalfSmash.induction with
      | pair p =>
        refine ContinuousMap.ext fun s => ?_
        show interLine y₀ U V (p, max _ 1) = interVertex y₀ U V
        rw [max_eq_right unitInterval.le_one', interLine_one]
      | point => rfl)
    fun _ => rfl

/-- The composite on the cone of the intersection is based homotopic to the identity. -/
theorem descend_comp_excision :
    ((descend y₀ P).comp (excision y₀ U V)).HomotopicRel (ContinuousMap.id _)
      {interVertex y₀ U V} := by
  refine ContinuousMap.HomotopicRel.symm ⟨{
    toFun := fun q => climb y₀ P q.2 q.1
    continuous_toFun := Continuous.eval
      ((map_continuous (climb y₀ P)).comp continuous_snd) continuous_fst
    map_zero_left := fun c => ?_
    map_one_left := fun c => ?_
    prop' := fun t c hc => by
      rw [Set.mem_singleton_iff] at hc
      subst hc
      rfl }⟩
  · induction c using MappingCone.induction with
    | line a τ =>
      induction a using HalfSmash.induction with
      | pair p =>
        show interLine y₀ U V (p, max (0 * _) τ) = interLine y₀ U V (p, τ)
        rw [zero_mul, max_eq_right (show (0 : I) ≤ τ from unitInterval.nonneg')]
      | point => exact (MappingCone.ofLine_base τ).symm
    | target a =>
      induction a using HalfSmash.induction with
      | pair p => exact climbValue_zero y₀ P p
      | point => rfl
  · induction c using MappingCone.induction with
    | line a τ =>
      induction a using HalfSmash.induction with
      | pair p =>
        show interLine y₀ U V (p, max (1 * _) τ) =
          descendLineValue y₀ P ((interToLeft U V p.1, p.2), τ)
        unfold descendLineValue
        split_ifs with h
        · rw [one_mul]
          rfl
        · rw [one_mul, height_eq_one P (lt_of_lt_of_le (by norm_num) (not_lt.1 h)),
            max_eq_left unitInterval.le_one', interLine_one]
      | point => rfl
    | target a =>
      induction a using HalfSmash.induction with
      | pair p => exact climbValue_one y₀ P p
      | point => rfl

/-- The comparison of the two cones is a stable equivalence of suspension spectra. -/
theorem stableEquivalences_excision [NormalSpace ↥(U ∪ V)] (hU : IsOpen U) (hV : IsOpen V) :
    stableEquivalences (suspensionMap (excision y₀ U V) (excision_interVertex y₀ U V)) := by
  obtain ⟨P⟩ := nonempty_partition U V hU hV
  exact stableEquivalences_suspensionMap _ (descend y₀ P) _ (descend_unionVertex y₀ P)
    (descend_comp_excision y₀ P) (excision_comp_descend y₀ P)

end UnionCone

end StableHomotopy

end Canon

end
