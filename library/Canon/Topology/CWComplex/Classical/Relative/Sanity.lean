import Canon.Topology.CWComplex.Classical.Relative
import Canon.HT.Witnesses.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.CWComplex.Classical.Finite
import Canon.Aliases.SpaceC

open Metric Set Topology

universe u

noncomputable section

namespace RelativeSanity

variable {X : Type u} [TopologicalSpace X]

/-- In the Sierpiński space `Prop` the open point `True` is not closed. -/
theorem not_isClosed_singleton_true : ¬ IsClosed ({True} : Set Prop) := fun hc => by
  have h := hc.isOpen_compl.mem_nhds
    (show False ∈ ({True} : Set Prop)ᶜ from fun h => cast (mem_singleton_iff.1 h).symm trivial)
  rw [nhds_false, Filter.mem_top] at h
  exact (eq_univ_iff_forall.1 h True) (mem_singleton True)

/-- The point `False` of the Sierpiński space is closed. -/
theorem isClosed_singleton_false : IsClosed ({False} : Set Prop) := by
  have : ({False} : Set Prop)ᶜ = {True} := by
    ext p
    simp only [«Prop».compl_singleton, not_false_eq_true, mem_singleton_iff, eq_iff_iff, iff_true]
  rw [← isOpen_compl_iff, this]
  exact isOpen_singleton_true

/-- The Sierpiński space `Prop` as a Mathlib relative CW complex over its closed point `False`: one
`0`-cell, the open point `True`. Mathlib's weak-topology condition holds because `{True}` is not
closed. -/
@[instance_reducible]
def sierpinskiRelCW : RelCWComplex (univ : Set Prop) {False} where
  cell n := PLift (n = 0)
  map n _ := PartialEquiv.single 0 True
  source_eq n i := by
    obtain ⟨rfl⟩ := i
    ext x
    simp only [Matrix.zero_empty, PartialEquiv.single_source, Subsingleton.elim x 0,
      mem_singleton_iff, mem_ball, dist_self, zero_lt_one]
  continuousOn _ _ := continuousOn_const
  continuousOn_symm _ _ := continuousOn_const
  pairwiseDisjoint' := by
    rintro ⟨n, ⟨hn⟩⟩ - ⟨m, ⟨hm⟩⟩ - hne
    subst hn hm
    exact absurd rfl hne
  disjointBase' _ _ := by
    refine disjoint_singleton_right.2 ?_
    rintro ⟨x, -, hx⟩
    exact cast hx trivial
  mapsTo n i := by
    obtain ⟨rfl⟩ := i
    refine ⟨fun _ => ∅, ?_⟩
    rw [sphere_eq_empty_of_subsingleton one_ne_zero]
    exact mapsTo_empty _ _
  closed' B _ h := by
    have h1 := h.1 0 ⟨rfl⟩
    change IsClosed (B ∩ (PartialEquiv.single (0 : Fin 0 → ℝ) True) '' closedBall 0 1) at h1
    rw [show (PartialEquiv.single (0 : Fin 0 → ℝ) True) '' closedBall 0 1 = {True} from
      Set.Nonempty.image_const ⟨0, mem_closedBall_self zero_le_one⟩ True] at h1
    have hT : True ∉ B := fun hB =>
      not_isClosed_singleton_true (by rwa [inter_eq_right.2 (singleton_subset_iff.2 hB)] at h1)
    have hsub : B ⊆ {False} := fun p hp => by
      by_cases hp' : p
      · exact absurd (eq_true hp' ▸ hp) hT
      · exact eq_false hp'
    rw [← inter_eq_left.2 hsub]
    exact h.2
  isClosedBase := isClosed_singleton_false
  union' := by
    refine eq_univ_of_forall fun p => ?_
    by_cases hp : p
    · exact Or.inr (mem_iUnion₂.2 ⟨0, ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, (eq_true hp).symm⟩)
    · exact Or.inl (eq_false hp)

/-- The point, as a CW complex. -/
instance : CWSpace Unit := {}

/-- The point `Unit` as a subcomplex of itself (its `∞`-skeleton). -/
abbrev unitTop : RelCWComplex.Subcomplex (univ : Set Unit) :=
  RelCWComplex.skeleton (univ : Set Unit) ⊤

/-- Every cell of the point lies in `unitTop`. -/
theorem mem_unitTop_I (n : ℕ) (i : RelCWComplex.cell (univ : Set Unit) n) : i ∈ unitTop.I n := by
  simp only [RelCWComplex.skeletonLT_I, top_add, ENat.natCast_lt_top, ofPred_true, mem_univ]

/-- `X/X` is a point (here `X = Unit`). -/
instance : Subsingleton (unitTop : Set Unit).Cofiber := by
  have key : ∀ r : (unitTop : Set Unit).Cofiber, r = Set.Cofiber.pt _ := fun r => by
    induction r using Quot.ind with
    | mk a =>
      rcases a with x | ⟨⟩
      · refine Quot.sound ⟨x, ?_, rfl, rfl⟩
        change x ∈ (RelCWComplex.skeleton (univ : Set Unit) ⊤ : Set Unit)
        rw [RelCWComplex.skeleton_top]
        trivial
      · rfl
  exact ⟨fun p q => (key p).trans (key q).symm⟩

/-- Test (Davis–Kirk: adjoining `0`-cells is a disjoint union with a discrete set), case `A = ∅`:
a discrete space is obtained from `∅` by adjoining `0`-cells. Catches a dimension shift (cells of
dimension `n` indexed as `n + 1`). Catalogue: ht-def-adjoining-cells. -/
theorem isObtainedByAdjoiningCells_zero_of_discrete [DiscreteTopology X] :
    IsObtainedByAdjoiningCells 0 (univ : Set X) ∅ := by
  refine ⟨inferInstance, fun m hm => ?_,
    ⟨fun B _ _ _ => isClosed_discrete B, fun _ B _ _ _ => isClosed_discrete B⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact ⟨fun i => (i : PEmpty).elim⟩

/-- Characterisation, easiest instance: after adjoining `0`-cells to `D`, every set of new points is
closed (`C − D` is closed and discrete). Fails if cells of other dimensions are allowed (an open
`1`-cell is not closed) or without the colimit topology (the Sierpiński space). Catalogue:
ht-def-adjoining-cells. -/
theorem isClosed_of_subset_diff_of_isObtainedByAdjoiningCells_zero {C D : Set X}
    (h : IsObtainedByAdjoiningCells 0 C D) {B : Set X} (hB : B ⊆ C \ D) : IsClosed B := by
  obtain ⟨inst, hcell, hτ⟩ := h
  refine hτ.isClosed_of_isClosed_preimage B (hB.trans sdiff_subset) ?_ fun n i => ?_
  · rw [disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hB disjoint_sdiff_left)]
    exact isClosed_empty
  · rcases n with _ | n
    · exact Set.subsingleton_of_subsingleton.isClosed
    · exact ((hcell (n + 1) n.succ_ne_zero).false i).elim

/-- Non-instance: the Sierpiński space is not obtained from its closed point `False` by adjoining a
`0`-cell, although `sierpinskiRelCW` is a Mathlib relative CW structure of that shape. Catalogue:
ht-def-adjoining-cells. -/
theorem not_isObtainedByAdjoiningCells_sierpinski :
    ¬ IsObtainedByAdjoiningCells 0 (univ : Set Prop) {False} := fun h =>
  not_isClosed_singleton_true (isClosed_of_subset_diff_of_isObtainedByAdjoiningCells_zero h
    (singleton_subset_iff.2 ⟨mem_univ _, fun h => cast (mem_singleton_iff.1 h) trivial⟩))

/-- Agreement: in a Hausdorff space every Mathlib relative CW complex has the colimit topology, so
`(C, D)` is a relative CW complex of the sources. Both conditions are checked: the one on `C`
through Mathlib's weak topology of `C`, the skeleton-wise one through that of the subcomplex
`skeleton C n`. Catches the condition on the base `D` dropped.
Catalogue: ht-def-relative-cw-complex. -/
theorem colimitTopology_of_t2Space [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D] :
    RelCWComplex.ColimitTopology C where
  isClosed_of_isClosed_preimage B hBC hBD hB := (RelCWComplex.closed C B hBC).2 ⟨fun n i => by
    rw [RelCWComplex.closedCell, inter_comm, ← image_inter_preimage]
    exact (((isCompact_closedBall 0 1).of_isClosed_subset (hB n i) inter_subset_left
      ).image_of_continuousOn ((RelCWComplex.continuousOn n i).mono inter_subset_left)).isClosed,
    hBD⟩
  isClosed_of_isClosed_preimage_skeleton n B hBn hBD hB := by
    have hE : (RelCWComplex.skeleton C n : Set X) =
        D ∪ ⋃ (m : ℕ) (_ : m ≤ n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j := by
      simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT,
        ENat.lt_add_one_iff (ENat.natCast_ne_top n), Nat.cast_le]
    have hD : D ⊆ D ∪ ⋃ (m : ℕ) (_ : m < n) (j : RelCWComplex.cell C m),
        RelCWComplex.closedCell m j := subset_union_left
    rw [RelCWComplex.closed (RelCWComplex.skeleton C n : Set X) B (hE ▸ hBn)]
    refine ⟨fun m j => ?_, ?_⟩
    · rw [RelCWComplex.Subcomplex.closedCell_eq]
      have hm : m ≤ n := by
        have := j.2
        simp only [RelCWComplex.skeleton, RelCWComplex.skeletonLT_I, mem_ofPred_eq,
          ENat.lt_add_one_iff (ENat.natCast_ne_top n), Nat.cast_le] at this
        exact this
      rcases hm.lt_or_eq with hm | rfl
      · have hsub : RelCWComplex.closedCell m j.1 ⊆
            D ∪ ⋃ (m : ℕ) (_ : m < n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j :=
          subset_union_of_subset_right (subset_iUnion₂_of_subset m hm (subset_iUnion _ _)) _
        rw [← inter_eq_right.2 hsub, ← inter_assoc]
        exact hBD.inter RelCWComplex.isClosed_closedCell
      · rw [RelCWComplex.closedCell, inter_comm, ← image_inter_preimage]
        exact (((isCompact_closedBall 0 1).of_isClosed_subset (hB j.1) inter_subset_left
          ).image_of_continuousOn
            ((RelCWComplex.continuousOn m j.1).mono
              inter_subset_left)).isClosed
    · rw [← inter_eq_right.2 hD, ← inter_assoc]
      exact hBD.inter (RelCWComplex.isClosedBase C)

/-- Non-instance: the Mathlib relative CW structure `sierpinskiRelCW` on the Sierpiński space does
not have the colimit topology (it would make the open point `True` closed). Catches the colimit
condition replaced by Mathlib's condition (closed traces on the closed cells). Catalogue:
ht-def-relative-cw-complex. -/
theorem not_colimitTopology_sierpinskiRelCW :
    ¬ @RelCWComplex.ColimitTopology Prop _ univ {False} sierpinskiRelCW := fun h => by
  refine not_isClosed_singleton_true (h.isClosed_of_isClosed_preimage {True} (subset_univ _) ?_ ?_)
  · rw [singleton_inter_eq_empty.2 fun h => cast (mem_singleton_iff.1 h) trivial]
    exact isClosed_empty
  · intro n i
    obtain ⟨rfl⟩ := i
    exact Set.subsingleton_of_subsingleton.isClosed

/-- The explicit relative skeleton `Xⁿ⁻¹ = D ∪ ⋃ (m < n), ēᵐ` (so `X⁻¹ = D`). -/
abbrev skelLT (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) : Set X :=
  D ∪ ⋃ (m : ℕ) (_ : m < n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j

/-- The explicit relative skeleton `Xⁿ = D ∪ ⋃ (m ≤ n), ēᵐ`. -/
abbrev skelLE (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) : Set X :=
  D ∪ ⋃ (m : ℕ) (_ : m ≤ n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j

theorem skelLT_subset_skelLE (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :
    skelLT C n ⊆ skelLE C n :=
  union_subset_union_right _ fun x hx => by
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨m, hm, j, hj⟩ := hx
    exact ⟨m, hm.le, j, hj⟩

theorem closedCell_subset_skelLE {C D : Set X} [RelCWComplex C D] {n m : ℕ} (h : m ≤ n)
    (j : RelCWComplex.cell C m) : RelCWComplex.closedCell m j ⊆ skelLE C n :=
  subset_union_of_subset_right (subset_iUnion₂_of_subset m h (subset_iUnion _ j)) _

theorem closedCell_subset_skelLT {C D : Set X} [RelCWComplex C D] {n m : ℕ} (h : m < n)
    (j : RelCWComplex.cell C m) : RelCWComplex.closedCell m j ⊆ skelLT C n :=
  subset_union_of_subset_right (subset_iUnion₂_of_subset m h (subset_iUnion _ j)) _

/-- An open `n`-cell misses `Xⁿ⁻¹`. -/
theorem disjoint_openCell_skelLT {C D : Set X} [RelCWComplex C D] (n : ℕ)
    (i : RelCWComplex.cell C n) : Disjoint (RelCWComplex.openCell n i) (skelLT C n) := by
  refine disjoint_union_right.2 ⟨RelCWComplex.disjointBase n i, ?_⟩
  simp only [disjoint_iUnion_right]
  intro m hm j
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
  refine disjoint_union_right.2 ⟨?_, RelCWComplex.disjoint_openCell_of_ne fun h => by
    have := congrArg Sigma.fst h
    dsimp at this
    omega⟩
  obtain ⟨I, hI⟩ := RelCWComplex.cellFrontier_subset_finite_openCell m j
  refine Disjoint.mono_right hI (disjoint_union_right.2 ⟨RelCWComplex.disjointBase n i, ?_⟩)
  simp only [disjoint_iUnion_right]
  intro l hl j' _
  exact RelCWComplex.disjoint_openCell_of_ne fun h => by
    have := congrArg Sigma.fst h
    dsimp at this
    omega

/-- With the colimit topology every explicit skeleton `Xⁿ⁻¹` is closed (by the skeleton-wise
condition, inductively). -/
theorem isClosed_skelLT (C : Set X) {D : Set X} [RelCWComplex C D]
    [RelCWComplex.ColimitTopology C] (n : ℕ) : IsClosed (skelLT C n) := by
  induction n with
  | zero =>
    convert RelCWComplex.isClosedBase C
    simp only [skelLT, not_lt_zero, iUnion_of_empty, iUnion_empty, union_empty]
  | succ n ih =>
    have h : skelLT C (n + 1) = skelLE C n := by
      simp only [skelLT, skelLE, Nat.lt_succ_iff]
    rw [h]
    refine RelCWComplex.ColimitTopology.isClosed_of_isClosed_preimage_skeleton n _ subset_rfl
      ?_ fun i => ?_
    · rwa [inter_eq_right.2 (skelLT_subset_skelLE C n)]
    · have hsub : closedBall (0 : Fin n → ℝ) 1 ⊆ RelCWComplex.map n i ⁻¹' skelLE C n :=
        fun x hx => closedCell_subset_skelLE le_rfl i ⟨x, hx, rfl⟩
      rw [inter_eq_left.2 hsub]
      exact isClosed_closedBall

/-- The relative CW structure of `Xⁿ` over `Xⁿ⁻¹`, with the `n`-cells of `C` (Davis–Kirk (1)). -/
@[instance_reducible]
def skeletonRelCW (C : Set X) {D : Set X} [RelCWComplex C D] [RelCWComplex.ColimitTopology C]
    (n : ℕ) : RelCWComplex (skelLE C n) (skelLT C n) where
  cell m := PLift (m = n) × RelCWComplex.cell C m
  map m i := RelCWComplex.map m i.2
  source_eq m i := RelCWComplex.source_eq m i.2
  continuousOn m i := RelCWComplex.continuousOn m i.2
  continuousOn_symm m i := RelCWComplex.continuousOn_symm m i.2
  pairwiseDisjoint' := by
    rintro ⟨m, ⟨hm⟩, i⟩ - ⟨k, ⟨hk⟩, j⟩ - hne
    subst hm hk
    exact RelCWComplex.disjoint_openCell_of_ne fun h => hne (by
      obtain rfl := eq_of_heq (Sigma.mk.inj h).2
      rfl)
  disjointBase' m i := by
    obtain ⟨⟨rfl⟩, i⟩ := i
    exact disjoint_openCell_skelLT m i
  mapsTo m i := by
    obtain ⟨⟨rfl⟩, i⟩ := i
    obtain ⟨I, hI⟩ := RelCWComplex.mapsTo m i
    refine ⟨fun _ => ∅, hI.mono_right (union_subset (fun x hx => Or.inl (Or.inl hx)) ?_)⟩
    refine iUnion₂_subset fun k hk => iUnion₂_subset fun j _ => ?_
    exact subset_union_of_subset_left (closedCell_subset_skelLT hk j) _
  closed' A hA h := by
    refine RelCWComplex.ColimitTopology.isClosed_of_isClosed_preimage_skeleton n A hA h.2
      fun i => ?_
    have hc := (RelCWComplex.continuousOn n i).preimage_isClosed_of_isClosed isClosed_closedBall
      (h.1 n (⟨rfl⟩, i))
    have he : closedBall 0 1 ∩ RelCWComplex.map n i ⁻¹' A = closedBall 0 1 ∩
        RelCWComplex.map n i ⁻¹' (A ∩ RelCWComplex.map n i '' closedBall 0 1) := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2, x, hx.1, rfl⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
    rw [he]
    exact hc
  isClosedBase := isClosed_skelLT C n
  union' := by
    refine subset_antisymm (union_subset (skelLT_subset_skelLE C n) ?_) (union_subset ?_ ?_)
    · refine iUnion₂_subset fun m i => ?_
      obtain ⟨⟨rfl⟩, i⟩ := i
      exact closedCell_subset_skelLE le_rfl i
    · exact subset_union_of_subset_left subset_union_left _
    · refine iUnion₂_subset fun m hm => iUnion_subset fun j => ?_
      rcases hm.lt_or_eq with hm | rfl
      · exact subset_union_of_subset_left (closedCell_subset_skelLT hm j) _
      · exact fun x hx => Or.inr (mem_iUnion₂.2 ⟨m, (⟨rfl⟩, j), hx⟩)

/-- The structure `skeletonRelCW C n` of `Xⁿ` over `Xⁿ⁻¹` has the colimit topology. -/
theorem colimitTopology_skeletonRelCW (C : Set X) {D : Set X} [RelCWComplex C D]
    [RelCWComplex.ColimitTopology C] (n : ℕ) :
    @RelCWComplex.ColimitTopology X _ (skelLE C n) (skelLT C n) (skeletonRelCW C n) := by
  let := skeletonRelCW C n
  refine ⟨fun B hBC hBD hB => ?_, fun k B hBk hBD hB => ?_⟩
  · exact RelCWComplex.ColimitTopology.isClosed_of_isClosed_preimage_skeleton n B hBC hBD
      fun i => hB n (⟨rfl⟩, i)
  · by_cases hk : k = n
    · subst hk
      refine RelCWComplex.ColimitTopology.isClosed_of_isClosed_preimage_skeleton k B
        (hBk.trans (union_subset (skelLT_subset_skelLE C k) ?_)) ?_ fun i => hB (⟨rfl⟩, i)
      · refine iUnion₂_subset fun m _ => iUnion_subset fun j => ?_
        obtain ⟨⟨rfl⟩, j⟩ := j
        exact closedCell_subset_skelLE le_rfl j
      · convert hBD using 2
        refine (union_eq_left.2 (iUnion₂_subset fun m hm => iUnion_subset fun j => ?_)).symm
        exact absurd j.1.down hm.ne
    · convert hBD using 1
      refine (inter_eq_left.2 (hBk.trans (union_subset_union_right _ ?_))).symm
      refine iUnion₂_subset fun m hm => iUnion_subset fun j => ?_
      have hm' : m < k := by
        have := j.1.down
        omega
      exact subset_iUnion₂_of_subset m hm' (subset_iUnion _ j)

/-- Characterisation (Davis–Kirk, Definition 1.3(1)): in a relative CW complex, each explicit
relative skeleton `Xⁿ = D ∪ ⋃ (m ≤ n), ēᵐ` is obtained from `Xⁿ⁻¹ = D ∪ ⋃ (m < n), ēᵐ` by
adjoining `n`-cells.
Catalogue: ht-def-relative-cw-complex. -/
theorem isObtainedByAdjoiningCells_skeleton (C : Set X) {D : Set X} [RelCWComplex C D]
    [RelCWComplex.ColimitTopology C] (n : ℕ) :
    IsObtainedByAdjoiningCells n
      (D ∪ ⋃ (m : ℕ) (_ : m ≤ n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j)
      (D ∪ ⋃ (m : ℕ) (_ : m < n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j) :=
  ⟨skeletonRelCW C n, fun _ hm => ⟨fun i => hm i.1.down⟩, colimitTopology_skeletonRelCW C n⟩

/-- The reparametrisation `Dⁿ ≅ cube` is radial: each point `x` of the disk goes to a nonnegative
multiple of `x`. Catches the antipodal (or any non-radial) identification of the disk with the cube.
Catalogue: ht-def-characteristic-map. -/
theorem exists_nonneg_smul_diskCubeHomeomorph (n : ℕ) (x : EuclideanSpace.closedUnitDisk n) :
    ∃ c : ℝ, 0 ≤ c ∧ (EuclideanSpace.diskCubeHomeomorph n x : Fin n → ℝ) =
      c • EuclideanSpace.equiv (Fin n) ℝ x := by
  refine ⟨_, ?_, map_smul (EuclideanSpace.equiv (Fin n) ℝ) _ _⟩
  exact div_nonneg (gauge_nonneg _) (gauge_nonneg _)

/-- Agreement: the image of the characteristic map `Dⁿ → X` is the closed cell. Catches the
Euclidean disk put inside the cube without rescaling (the image would miss the corners). Catalogue:
ht-def-characteristic-map. -/
theorem range_characteristicMap {C D : Set X} [RelCWComplex C D] (n : ℕ)
    (i : RelCWComplex.cell C n) :
    range (RelCWComplex.characteristicMap n i) = RelCWComplex.closedCell n i := by
  unfold RelCWComplex.closedCell
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_image_of_mem _ (EuclideanSpace.diskCubeHomeomorph n x).2
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(EuclideanSpace.diskCubeHomeomorph n).symm ⟨z, hz⟩, ?_⟩
    change RelCWComplex.map n i ((EuclideanSpace.diskCubeHomeomorph n)
      ((EuclideanSpace.diskCubeHomeomorph n).symm ⟨z, hz⟩) : Fin n → ℝ) = _
    rw [Homeomorph.apply_symm_apply]

/-- The reparametrisation `Dⁿ ≅ cube` carries the open disk onto the open cube (hence the sphere
`Sⁿ⁻¹` onto the boundary of the cube). -/
theorem mem_ball_diskCubeHomeomorph_iff (n : ℕ) (x : EuclideanSpace.closedUnitDisk n) :
    (EuclideanSpace.diskCubeHomeomorph n x : Fin n → ℝ) ∈ ball 0 1 ↔
      (x : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by
  set e := EuclideanSpace.equiv (Fin n) ℝ
  have h₀ : e ⁻¹' closedBall 0 1 ∈ nhds 0 :=
    e.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact closedBall_mem_nhds 0 one_pos)
  have hb : Bornology.IsVonNBounded ℝ (e ⁻¹' closedBall 0 1) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ
      (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)).isBounded
  have hc : Convex ℝ (e ⁻¹' closedBall 0 1) := (convex_closedBall 0 1).linear_preimage e.toLinearMap
  set g := gaugeRescaleHomeomorph (closedBall 0 1) (e ⁻¹' closedBall 0 1) (convex_closedBall 0 1)
    (closedBall_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_closedBall ℝ _ 1) hc h₀ hb
  have hint : g '' interior (closedBall 0 1) = interior (e ⁻¹' closedBall 0 1) :=
    image_gaugeRescaleHomeomorph_interior _ _ _ _ _ _
  have hi : interior (e ⁻¹' closedBall 0 1) = e ⁻¹' ball 0 1 := by
    rw [← interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
    exact (e.toHomeomorph.preimage_interior _).symm
  rw [hi, interior_closedBall _ one_ne_zero] at hint
  change g x ∈ e ⁻¹' ball 0 1 ↔ _
  rw [← hint, g.injective.mem_set_image]

/-- Characterisation (Hatcher: `Φ` is a homeomorphism from the interior of `Dⁿ` onto `eⁿ`): the
characteristic map carries the open disk `Dⁿ − ∂Dⁿ` onto the open cell. Catalogue:
ht-def-characteristic-map. -/
theorem image_ball_characteristicMap {C D : Set X} [RelCWComplex C D] (n : ℕ)
    (i : RelCWComplex.cell C n) :
    RelCWComplex.characteristicMap n i '' {x | (x : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1} =
      RelCWComplex.openCell n i := by
  unfold RelCWComplex.openCell
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ ((mem_ball_diskCubeHomeomorph_iff n x).2 hx)
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ closedBall (0 : Fin n → ℝ) 1 := ball_subset_closedBall hz
    refine ⟨(EuclideanSpace.diskCubeHomeomorph n).symm ⟨z, hz'⟩,
      (mem_ball_diskCubeHomeomorph_iff n _).1 ?_, ?_⟩
    · rw [Homeomorph.apply_symm_apply]
      exact hz
    · change RelCWComplex.map n i ((EuclideanSpace.diskCubeHomeomorph n)
        ((EuclideanSpace.diskCubeHomeomorph n).symm ⟨z, hz'⟩) : Fin n → ℝ) = _
      rw [Homeomorph.apply_symm_apply]

/-- Degenerate case: the characteristic map of a `0`-cell is constant, at the point
`map 0 i 0` of the cell (`D⁰` is a point). Catalogue: ht-def-characteristic-map. -/
theorem characteristicMap_zero_apply {C D : Set X} [RelCWComplex C D]
    (i : RelCWComplex.cell C 0) (x : EuclideanSpace.closedUnitDisk 0) :
    RelCWComplex.characteristicMap 0 i x = RelCWComplex.map 0 i 0 :=
  congrArg (RelCWComplex.map 0 i) (Subsingleton.elim _ _)

open HT.Witnesses.Topology.CWComplex.Classical.Basic in
/-- At `n = 1` (Hatcher, Milnor–Stasheff: for `Sⁿ = e⁰ ∪ eⁿ` the characteristic map of the
`n`-cell is a quotient map `Dⁿ → Sⁿ` collapsing `∂Dⁿ` to the `0`-cell): for the circle
`S¹ = e⁰ ∪ e¹` (`circleCWSpace`), the characteristic map `D¹ → S¹` of the `1`-cell is a quotient
map and sends the sphere `S⁰ = ∂D¹` to the `0`-cell `1`. Catalogue: ht-def-characteristic-map. -/
theorem isQuotientMap_characteristicMap_circle :
    letI := circleCWSpace
    IsQuotientMap (RelCWComplex.characteristicMap (C := (univ : Set Circle)) 1
        (show circleCell 1 from ())) ∧
      ∀ x : EuclideanSpace.closedUnitDisk 1, (x : EuclideanSpace ℝ (Fin 1)) ∈ sphere 0 1 →
        RelCWComplex.characteristicMap (C := (univ : Set Circle)) 1
          (show circleCell 1 from ()) x = 1 := by
  let := circleCWSpace
  have hcpt : CompactSpace (EuclideanSpace.closedUnitDisk 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨IsQuotientMap.of_surjective_continuous ?_ (ContinuousMap.continuous _), fun x hx => ?_⟩
  · rw [← range_eq_univ, range_characteristicMap, eq_univ_iff_forall]
    intro y
    by_cases hy : y = 1
    · refine ⟨fun _ => 1, mem_closedBall_fin_one.2 (by norm_num), ?_⟩
      rw [hy]
      exact circleCellMap_of_abs_eq_one (by norm_num)
    · exact ⟨circleCellMap.symm y, ball_subset_closedBall (circleCellMap.map_target hy),
        circleCellMap.right_inv hy⟩
  · have hn : (x : EuclideanSpace ℝ (Fin 1)) ∉ ball 0 1 := by
      rw [mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.1 hx]
    have h1 := (mem_ball_diskCubeHomeomorph_iff 1 x).not.2 hn
    have h2 := mem_closedBall_fin_one.1 (EuclideanSpace.diskCubeHomeomorph 1 x).2
    rw [mem_ball_fin_one, not_lt] at h1
    exact circleCellMap_of_abs_eq_one (le_antisymm h2 h1)

/-- The `n`-skeleton is a subcomplex, namely `D` together with the closed cells of dimension
`≤ n`. Catalogue: ht-def-cw-subcomplex. -/
theorem exists_subcomplex_eq_skeleton [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
    (n : ℕ) : ∃ E : RelCWComplex.Subcomplex C, (E : Set X) =
      D ∪ ⋃ (m : ℕ) (_ : m ≤ n) (j : RelCWComplex.cell C m), RelCWComplex.closedCell m j :=
  ⟨RelCWComplex.skeleton C n, by
    simp only [RelCWComplex.skeleton, RelCWComplex.coe_skeletonLT,
      ENat.lt_add_one_iff (ENat.natCast_ne_top n), Nat.cast_le]⟩

/-- `(X, Xⁿ)` is a CW pair, with `Xⁿ`, a CW complex in its own right, having no cells of
dimension above `n`. Catalogue: ht-def-cw-pair-2. -/
theorem isEmpty_cell_skeleton {Y : Type u} [TopologicalSpace Y] [CWSpace Y] (n m : ℕ)
    (h : n < m) :
    IsEmpty (RelCWComplex.cell (RelCWComplex.skeleton (univ : Set Y) n : Set Y) m) := by
  rw [CWComplex.Subcomplex.cell_def, isEmpty_subtype]
  intro j hj
  simp only [RelCWComplex.skeleton, RelCWComplex.skeletonLT_I, mem_ofPred_eq] at hj
  norm_cast at hj
  omega

/-- Degenerate case `A = X` (here `X` a point): `X/X = ∗` carries a quotient CW structure, whose
only cell is the new `0`-cell. Catches the new `0`-cell omitted and the cells of `A` kept.
Catalogue: ht-con-cw-structure-on-a-cw-quotient-x-a. -/
theorem nonempty_quotientCWStructure_unit : Nonempty (QuotientCWStructure Unit unitTop) :=
  ⟨{ cwSpace := {}
     cellEquiv := fun n => by
       cases n with
       | zero =>
         change (univ : Set (unitTop : Set Unit).Cofiber) ≃ _
         exact { toFun := fun _ => .inr ⟨rfl⟩
                 invFun := fun _ => ⟨Set.Cofiber.pt _, trivial⟩
                 left_inv := fun _ => Subtype.ext (Subsingleton.elim _ _)
                 right_inv := fun
                   | .inl i => absurd (mem_unitTop_I 0 i.1) i.2
                   | .inr _ => rfl }
       | succ n =>
         change PEmpty ≃ _
         exact { toFun := PEmpty.elim
                 invFun := fun
                   | .inl i => (i.1 : PEmpty).elim
                   | .inr h => absurd h.down n.succ_ne_zero
                 left_inv := fun x => x.elim
                 right_inv := fun
                   | .inl i => (i.1 : PEmpty).elim
                   | .inr h => absurd h.down n.succ_ne_zero }
     map_inl := fun n i => absurd (mem_unitTop_I n i.1) i.2
     map_inr := Subsingleton.elim _ _ }⟩

/-- Characterisation: in a quotient CW structure on `X/A`, the closed cell coming from a cell `eᵅ`
of `X − A` is the image of the closed cell `ēᵅ` of `X` under `X → X/A`. Catches characteristic maps
required to agree only on the open disk. Catalogue: ht-con-cw-structure-on-a-cw-quotient-x-a. -/
theorem closedCell_quotientCWStructure {Y : Type u} [TopologicalSpace Y] [CWSpace Y]
    {A : RelCWComplex.Subcomplex (univ : Set Y)} (S : QuotientCWStructure Y A) (n : ℕ)
    (i : {i : RelCWComplex.cell (univ : Set Y) n // i ∉ A.I n}) :
    letI := S.cwSpace
    RelCWComplex.closedCell n ((S.cellEquiv n).symm (.inl i)) =
      Set.Cofiber.proj (A : Set Y) '' RelCWComplex.closedCell n i.1 := by
  unfold RelCWComplex.closedCell
  rw [image_image]
  exact image_congr (S.map_inl n i)

section IntervalQuotient

open Real HT.Witnesses.Topology.CWComplex.Classical.Basic

/-- The closed interval `D¹ = [-1, 1]`. -/
abbrev Interval : Type := Icc (-1 : ℝ) 1

/-- `-1 ≤ 1`, the bounds of `D¹`. -/
theorem neg_one_le_one' : (-1 : ℝ) ≤ 1 := by norm_num

/-- A point of the unit sphere of `ℝ¹` has `|x 0| = 1`. -/
theorem abs_eq_one_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    |x 0| = 1 := by
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact le_antisymm (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
    (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')

/-- The source of a `0`-dimensional point map is the ball of `ℝ⁰`. -/
theorem single_source_eq {Y : Type*} (y : Y) :
    (PartialEquiv.single (![] : Fin 0 → ℝ) y).source = ball 0 1 := by
  ext x
  simp only [PartialEquiv.single_source, Subsingleton.elim x ![], mem_singleton_iff,
    Subsingleton.elim (0 : Fin 0 → ℝ) ![], mem_ball, dist_self, zero_lt_one]

/-- The endpoint `1` (for `true`) or `-1` (for `false`) of `D¹`. -/
def intervalEnd (b : Bool) : Interval := projIcc (-1) 1 neg_one_le_one' (if b then 1 else -1)

theorem abs_intervalEnd (b : Bool) : |(intervalEnd b : ℝ)| = 1 := by
  cases b <;> simp only [intervalEnd, projIcc, Bool.false_eq_true, ↓reduceIte, neg_le_self_iff,
    zero_le_one, inf_of_le_right, max_self, min_self, sup_of_le_right, abs_neg, abs_one]

/-- The open `1`-cell of `D¹`: `x ↦ x₀`, clamped to `[-1, 1]` off the closed cube. -/
def intervalCellMap : PartialEquiv (Fin 1 → ℝ) Interval where
  toFun x := projIcc (-1) 1 neg_one_le_one' (x 0)
  invFun y := fun _ ↦ y.1
  source := ball 0 1
  target := {y | |y.1| < 1}
  map_source' x hx := by
    have h := mem_ball_fin_one.1 hx
    change |(projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ)| < 1
    rw [projIcc_of_mem _ (abs_le.1 h.le)]
    exact h
  map_target' y hy := mem_ball_fin_one.2 hy
  left_inv' x hx := by
    funext i
    rw [Fin.fin_one_eq_zero i, projIcc_of_mem _ (abs_le.1 (mem_ball_fin_one.1 hx).le)]
  right_inv' y _ := projIcc_val _ y

theorem intervalCellMap_val {x : Fin 1 → ℝ} (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (intervalCellMap x : ℝ) = x 0 := by
  change (projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ) = x 0
  rw [projIcc_of_mem _ (abs_le.1 (mem_closedBall_fin_one.1 hx))]

theorem continuous_intervalCellMap : Continuous intervalCellMap :=
  show Continuous fun x : Fin 1 → ℝ ↦ projIcc (-1) 1 neg_one_le_one' (x 0) from
    (continuous_projIcc (h := neg_one_le_one')).comp (continuous_apply 0)

/-- The cells of `D¹`: two `0`-cells `±1`, one `1`-cell. -/
def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `D¹ = e⁰ ∪ e⁰ ∪ e¹`. -/
def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) Interval
  | 0, b => PartialEquiv.single ![] (intervalEnd b)
  | 1, _ => intervalCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `D¹ = e⁰ ∪ e⁰ ∪ e¹` on `[-1, 1]`. -/
@[instance_reducible]
def intervalCWComplex : _root_.Topology.CWComplex (univ : Set Interval) :=
  _root_.Topology.CWComplex.mkFinite univ intervalCell intervalMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Bool)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => single_source_eq _
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => continuous_intervalCellMap.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => (continuous_pi fun _ ↦ continuous_subtype_val).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, hba⟩
        refine hne ?_
        change Bool at i j
        have h : intervalEnd j = intervalEnd i := hba
        cases i <;> cases j <;> first | rfl |
          (simp only [intervalEnd, projIcc, Bool.false_eq_true, ↓reduceIte, neg_le_self_iff,
            zero_le_one, inf_of_le_right, max_self, min_self, sup_of_le_right,
            Subtype.mk.injEq] at h; linarith)
      · change Bool at i
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalCellMap b = intervalEnd i at hba
        rw [hba, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · exact PEmpty.elim j
      · change Bool at j
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : |(intervalCellMap b : ℝ)| < 1 := intervalCellMap.map_source hb
        change intervalEnd j = intervalCellMap b at hab
        rw [← hab, abs_intervalEnd] at h
        exact lt_irrefl _ h
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by
        simp only [Matrix.zero_empty, sphere_eq_empty_of_subsingleton one_ne_zero, not_lt_zero,
          iUnion_of_empty, iUnion_empty, mapsTo_empty_iff]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show intervalCell 0 from decide (0 < x 0)), ![],
          mem_zero_closedBall, ?_⟩
        change intervalEnd _ = intervalCellMap x
        apply Subtype.ext
        rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
        rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h | h <;> norm_num [intervalEnd, projIcc, h]
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      exact ⟨1, (show intervalCell 1 from ()), fun _ ↦ y.1,
        mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), projIcc_val neg_one_le_one' y⟩)

/-- `D¹ = e⁰ ∪ e⁰ ∪ e¹` as a CW complex. -/
@[instance_reducible]
def intervalCWSpace : _root_.Topology.CWSpace Interval where
  toT2Space := inferInstance
  toCWComplex := intervalCWComplex

attribute [local instance] intervalCWSpace

/-- At `n = 1` (Hatcher, Milnor–Stasheff: the inclusion `Dⁿ ↪ Dⁿ` is a characteristic map
for the top cell of the standard CW structure on `Dⁿ`): for `D¹ = e⁰ ∪ e⁰ ∪ e¹`
(`intervalCWSpace`), the characteristic map of the `1`-cell is the inclusion `D¹ ↪ ℝ`. At `n = 1`
the Euclidean disk and the cube are the same set, so the radial rescaling is the identity.
Catches a non-radial or non-trivial rescaling of the disk (a reflection, a shrinking).
Catalogue: ht-def-characteristic-map. -/
theorem characteristicMap_interval_top (x : EuclideanSpace.closedUnitDisk 1) :
    letI := intervalCWSpace
    ((RelCWComplex.characteristicMap (C := (univ : Set Interval)) 1
        (show intervalCell 1 from ()) x : Interval) : ℝ) =
      (x : EuclideanSpace ℝ (Fin 1)) 0 := by
  let := intervalCWSpace
  have hs : (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹' closedBall 0 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext y
    rw [mem_preimage, mem_closedBall_fin_one, mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl
  change (intervalCellMap (EuclideanSpace.diskCubeHomeomorph 1 x : Fin 1 → ℝ) : ℝ) = _
  rw [intervalCellMap_val (EuclideanSpace.diskCubeHomeomorph 1 x).2]
  change (gaugeRescale (closedBall 0 1) (EuclideanSpace.equiv (Fin 1) ℝ ⁻¹' closedBall 0 1)
    (x : EuclideanSpace ℝ (Fin 1))) 0 = _
  rw [hs, gaugeRescale_self_apply (absorbent_nhds_zero (closedBall_mem_nhds 0 one_pos))
    (NormedSpace.isVonNBounded_closedBall ℝ _ 1)]

/-- The subcomplex `S⁰ = {±1}` of `D¹`: its `0`-skeleton. -/
abbrev intervalEnds : _root_.Topology.RelCWComplex.Subcomplex (univ : Set Interval) :=
  _root_.Topology.RelCWComplex.skeleton (univ : Set Interval) 0

/-- Every `0`-cell of `D¹` lies in `S⁰`. -/
theorem mem_intervalEnds_I_zero (i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) 0) :
    i ∈ intervalEnds.I 0 := by
  simp only [_root_.Topology.RelCWComplex.skeletonLT_I, CharP.cast_eq_zero, zero_add,
    Order.lt_one_iff, ofPred_true, mem_univ]

/-- `S⁰ ⊆ D¹` is `{±1}`. -/
theorem mem_intervalEnds {y : Interval} : y ∈ (intervalEnds : Set Interval) ↔ |y.1| = 1 := by
  simp only [_root_.Topology.RelCWComplex.coe_skeletonLT, empty_union, mem_iUnion]
  constructor
  · rintro ⟨m, hm, j, hj⟩
    obtain rfl : m = 0 := by
      have : (m : ℕ∞) < 1 := by simpa only [Order.lt_one_iff, Nat.cast_eq_zero, zero_add] using hm
      exact_mod_cast Order.lt_one_iff.1 this
    obtain ⟨x, -, rfl⟩ := hj
    exact abs_intervalEnd (j : Bool)
  · intro h
    refine ⟨0, by simp only [CharP.cast_eq_zero, zero_add, Order.lt_one_iff],
      (show intervalCell 0 from decide (0 < y.1)), ![], mem_zero_closedBall, Subtype.ext ?_⟩
    change (intervalEnd _ : ℝ) = y.1
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h <;> norm_num [intervalEnd, projIcc, h]

/-- The quotient `D¹/S⁰` (the cofiber of `S⁰ ↪ D¹`). -/
abbrev IntervalQuot : Type := (intervalEnds : Set Interval).Cofiber

/-- `D¹ → S¹`, `x ↦ -exp (π x i)`; it sends `±1` to `1`. -/
def toCircle (y : Interval) : Circle := -Circle.exp (π * y.1)

theorem toCircle_of_abs_eq_one {y : Interval} (hy : |y.1| = 1) : toCircle y = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * y.1) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hy with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The inverse of `toCircle` off `1`: `y ↦ arg (-y) / π`. -/
def circleInv (y : Circle) : Fin 1 → ℝ := fun _ ↦ Complex.arg (-(y : ℂ)) / π

theorem circleInv_mem_ball {y : Circle} (hy : y ≠ 1) : circleInv y ∈ ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball_fin_one, circleInv, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩

theorem toCircle_ne_one {y : Interval} (hy : |y.1| < 1) : toCircle y ≠ 1 := by
  rw [abs_lt] at hy
  intro h
  have h' : ((toCircle y : Circle) : ℂ) = 1 := by rw [h]; rfl
  rw [toCircle, Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
  have := congrArg Complex.arg h'
  rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
    Complex.arg_neg_one] at this
  nlinarith [pi_pos]

theorem circleInv_toCircle {y : Interval} (hy : |y.1| < 1) : circleInv (toCircle y) 0 = y.1 := by
  rw [abs_lt] at hy
  rw [circleInv, toCircle, Circle.coe_neg, neg_neg, Circle.coe_exp,
    arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp [pi_ne_zero]

theorem circleInv_mem_closedBall (y : Circle) :
    circleInv y ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_fin_one, circleInv, abs_div, abs_of_pos pi_pos, div_le_one pi_pos, abs_le]
  exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

theorem toCircle_circleInv (y : Circle) :
    toCircle (intervalCellMap (circleInv y)) = y := by
  apply Circle.ext
  rw [toCircle, intervalCellMap_val (circleInv_mem_closedBall y), circleInv, Circle.coe_neg,
    Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
  simpa only [Circle.coe_neg] using exp_arg_mul_I_circle (-y)

theorem continuous_toCircle : Continuous toCircle :=
  continuous_induced_rng.2
    (show Continuous fun y : Interval ↦ -Complex.exp (↑(π * y.1) * Complex.I) by fun_prop)

/-- `D¹/S⁰ → S¹`, induced by `toCircle`, which is `1` on `S⁰`. -/
def quotToCircle : IntervalQuot → Circle :=
  Quot.lift (Sum.elim toCircle fun _ ↦ 1) fun _ _ ⟨_, ha, hp, hq⟩ ↦ by
    subst hp hq
    exact toCircle_of_abs_eq_one (mem_intervalEnds.1 ha)

theorem continuous_quotToCircle : Continuous quotToCircle :=
  continuous_quot_lift _ (continuous_toCircle.sumElim continuous_const)

/-- `S⁰` goes to the basepoint of `D¹/S⁰`. -/
theorem proj_eq_pt {y : Interval} (hy : |y.1| = 1) :
    Set.Cofiber.proj (intervalEnds : Set Interval) y = Set.Cofiber.pt _ :=
  Quot.sound ⟨y, mem_intervalEnds.2 hy, rfl, rfl⟩

/-- Every point of `D¹/S⁰` is the basepoint or the image of a point of the open interval. -/
theorem eq_pt_or_eq_proj (q : IntervalQuot) : q = Set.Cofiber.pt _ ∨
    ∃ y : Interval, |y.1| < 1 ∧ q = Set.Cofiber.proj (intervalEnds : Set Interval) y := by
  induction q using Quot.ind with
  | mk a =>
    rcases a with y | ⟨⟩
    · rcases (abs_le.2 ⟨y.2.1, y.2.2⟩).lt_or_eq with h | h
      · exact Or.inr ⟨y, h, rfl⟩
      · exact Or.inl (proj_eq_pt h)
    · exact Or.inl rfl

theorem quotToCircle_injective : Function.Injective quotToCircle := by
  have hinj : ∀ {y y' : Interval}, |y.1| < 1 → |y'.1| < 1 → toCircle y = toCircle y' → y = y' :=
    fun {y y'} hy hy' h ↦ Subtype.ext <| by
      rw [← circleInv_toCircle hy, ← circleInv_toCircle hy', h]
  intro q q' h
  rcases eq_pt_or_eq_proj q with rfl | ⟨y, hy, rfl⟩ <;>
    rcases eq_pt_or_eq_proj q' with rfl | ⟨y', hy', rfl⟩
  · rfl
  · exact absurd h.symm (toCircle_ne_one hy')
  · exact absurd h (toCircle_ne_one hy)
  · exact congrArg _ (hinj hy hy' h)

/-- `D¹/S⁰` is Hausdorff: it injects continuously into `S¹`. -/
theorem t2Space_intervalQuot : T2Space IntervalQuot :=
  T2Space.of_injective_continuous quotToCircle_injective continuous_quotToCircle

theorem quotToCircle_proj_intervalCellMap {x : Fin 1 → ℝ}
    (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    quotToCircle (Set.Cofiber.proj _ (intervalCellMap x)) = -Circle.exp (π * x 0) := by
  change -Circle.exp (π * (intervalCellMap x : ℝ)) = _
  rw [intervalCellMap_val hx]

/-- The open `1`-cell of `D¹/S⁰`: the `1`-cell of `D¹` followed by `D¹ → D¹/S⁰`. -/
def quotCellMap : PartialEquiv (Fin 1 → ℝ) IntervalQuot where
  toFun x := Set.Cofiber.proj _ (intervalCellMap x)
  invFun q := circleInv (quotToCircle q)
  source := ball 0 1
  target := {q | quotToCircle q ≠ 1}
  map_source' x hx := by
    have h := intervalCellMap.map_source hx
    exact toCircle_ne_one h
  map_target' _ hq := circleInv_mem_ball hq
  left_inv' x hx := by
    have h := intervalCellMap.map_source hx
    change circleInv (toCircle (intervalCellMap x)) = x
    funext i
    rw [Fin.fin_one_eq_zero i, circleInv_toCircle h,
      intervalCellMap_val (ball_subset_closedBall hx)]
  right_inv' q _ := quotToCircle_injective <| by
    change toCircle (intervalCellMap (circleInv (quotToCircle q))) = _
    exact toCircle_circleInv _

/-- The cells of `D¹/S⁰`: those of `D¹ − S⁰` and, in dimension `0`, the new cell `S⁰/S⁰`. -/
abbrev quotCell (n : ℕ) : Type :=
  {i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) n // i ∉ intervalEnds.I n} ⊕
    PLift (n = 0)

/-- The characteristic maps of `D¹/S⁰ = e⁰ ∪ e¹`. -/
def quotMap : (n : ℕ) → quotCell n → PartialEquiv (Fin n → ℝ) IntervalQuot
  | 0, _ => PartialEquiv.single ![] (Set.Cofiber.pt _)
  | 1, _ => quotCellMap
  | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)

theorem isEmpty_quotCell_zero_inl
    (i : {i : _root_.Topology.RelCWComplex.cell (univ : Set Interval) 0 // i ∉ intervalEnds.I 0}) :
    False :=
  i.2 (mem_intervalEnds_I_zero i.1)

/-- The CW structure `S¹ = e⁰ ∪ e¹` on `D¹/S⁰`. -/
@[instance_reducible]
def quotCWComplex : _root_.Topology.CWComplex (univ : Set IntervalQuot) :=
  _root_.Topology.CWComplex.mkFinite univ quotCell quotMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact ⟨fun c ↦ c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)⟩⟩)
    (finite_cell := fun n ↦ by
      have : Finite (_root_.Topology.RelCWComplex.cell (univ : Set Interval) n) :=
        match n with
        | 0 => (inferInstance : Finite Bool)
        | 1 => (inferInstance : Finite Unit)
        | _ + 2 => (inferInstance : Finite PEmpty.{1})
      have : Finite (PLift (n = 0)) := Finite.of_subsingleton
      infer_instance)
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => single_source_eq _
      | 1, _ => rfl
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => ((Set.Cofiber.proj _).continuous.comp continuous_intervalCellMap).continuousOn
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro q hq
        have hq : quotToCircle q ≠ 1 := hq
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.comp (g := circleInv) ?_ continuous_quotToCircle.continuousAt
        refine continuousAt_pi.2 fun _ ↦ ?_
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) _
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hq, neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · rcases i with i | ⟨⟨⟩⟩
        · exact (isEmpty_quotCell_zero_inl i).elim
        rcases j with j | ⟨⟨⟩⟩
        · exact (isEmpty_quotCell_zero_inl j).elim
        exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : quotCellMap b = Set.Cofiber.pt _ := hba
        exact quotCellMap.map_source hb (by rw [h]; rfl)
      · exact j.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : quotCellMap b = Set.Cofiber.pt _ := hab.symm
        exact quotCellMap.map_source hb (by rw [h]; rfl)
      · rcases i with ⟨i, hi⟩ | ⟨h⟩
        · rcases j with ⟨j, hj⟩ | ⟨h⟩
          · change Unit at i j
            cases i; cases j
            exact (hne rfl).elim
          · exact absurd h.down (by omega)
        · exact absurd h.down (by omega)
      · exact j.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega)
      all_goals exact i.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by
        simp only [Matrix.zero_empty, sphere_eq_empty_of_subsingleton one_ne_zero, not_lt_zero,
          iUnion_of_empty, iUnion_empty, mapsTo_empty_iff]
      | 1, _ => by
        intro x hx
        have h1 := abs_eq_one_of_mem_sphere hx
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, .inr ⟨rfl⟩, ![], mem_zero_closedBall, ?_⟩
        change Set.Cofiber.pt _ = Set.Cofiber.proj _ (intervalCellMap x)
        rw [proj_eq_pt]
        rw [intervalCellMap_val (mem_closedBall_fin_one.2 h1.le)]
        exact h1
      | _ + 2, c => c.elim (fun i ↦ (i.1 : PEmpty).elim) fun h ↦ absurd h.down (by omega))
    (union' := by
      refine eq_univ_of_forall fun q ↦ ?_
      simp only [mem_iUnion, mem_image]
      induction q using Quot.ind with
      | mk a =>
        rcases a with y | ⟨⟩
        · refine ⟨1, .inl ⟨(), ?_⟩, fun _ ↦ y.1,
            mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), ?_⟩
          · show () ∉ intervalEnds.I 1
            simp only [_root_.Topology.RelCWComplex.skeletonLT_I, Nat.cast_one, zero_add,
              lt_self_iff_false, ofPred_false]
            exact id
          · change Set.Cofiber.proj _ (projIcc (-1) 1 neg_one_le_one' y.1) = _
            rw [projIcc_val neg_one_le_one' y]
            rfl
        · exact ⟨0, .inr ⟨rfl⟩, ![], mem_zero_closedBall, rfl⟩)

/-- `D¹/S⁰ = S¹ = e⁰ ∪ e¹` as a CW complex. -/
@[instance_reducible]
def quotCWSpace : _root_.Topology.CWSpace IntervalQuot where
  toT2Space := t2Space_intervalQuot
  toCWComplex := quotCWComplex

/-- The quotient CW structure on `D¹/S⁰` for the CW pair `(D¹, S⁰)`: its cells are the `1`-cell
of `D¹ − S⁰` and the new `0`-cell `S⁰/S⁰`. -/
def intervalQuotientCWStructure : QuotientCWStructure Interval intervalEnds where
  cwSpace := quotCWSpace
  cellEquiv _ := Equiv.refl _
  map_inl
    | 0, i, _, _ => (isEmpty_quotCell_zero_inl i).elim
    | 1, _, _, _ => rfl
    | _ + 2, i, _, _ => (i.1 : PEmpty).elim
  map_inr := rfl

/-- `D¹/S⁰` is compact, as a quotient of `D¹ ⊔ ∗`. -/
theorem compactSpace_intervalQuot : CompactSpace IntervalQuot :=
  Quot.compactSpace

/-- The case `n = 1` (Hatcher, p. 8: `Dⁿ/Sⁿ⁻¹` with its quotient CW structure is `Sⁿ = e⁰ ∪ eⁿ`):
for the CW pair `(D¹, S⁰)`, `D¹ = e⁰ ∪ e⁰ ∪ e¹`, the quotient CW structure on `D¹/S⁰` has one
`0`-cell, one `1`-cell and no others, and `D¹/S⁰` is homeomorphic to the circle by a
homeomorphism sending the new `0`-cell `S⁰/S⁰` to `1` and the characteristic map of the `1`-cell
to that of `S¹ = e⁰ ∪ e¹` (`circleCellMap`, `x ↦ -exp (π x i)`). Catches the new `0`-cell
omitted (the `0`-cells would be empty) and the cells of `A` kept (two more `0`-cells).
Catalogue: ht-con-cw-structure-on-a-cw-quotient-x-a. -/
theorem quotientCWStructure_interval_eq_circle :
    letI := intervalQuotientCWStructure.cwSpace
    Nat.card (RelCWComplex.cell (univ : Set IntervalQuot) 0) = 1 ∧
      Nat.card (RelCWComplex.cell (univ : Set IntervalQuot) 1) = 1 ∧
      (∀ n, 2 ≤ n → IsEmpty (RelCWComplex.cell (univ : Set IntervalQuot) n)) ∧
      ∃ h : IntervalQuot ≃ₜ Circle, h (Set.Cofiber.pt _) = 1 ∧
        ∀ (c : RelCWComplex.cell (univ : Set IntervalQuot) 1),
          ∀ x ∈ closedBall (0 : Fin 1 → ℝ) 1, h (RelCWComplex.map 1 c x) = circleCellMap x := by
  let := intervalQuotientCWStructure.cwSpace
  have hI1 : () ∉ intervalEnds.I 1 := by
    simp only [RelCWComplex.skeletonLT_I, Nat.cast_one, zero_add, lt_self_iff_false,
      ofPred_false]
    exact notMem_empty ()
  have hsurj : Function.Surjective quotToCircle := fun y =>
    ⟨Set.Cofiber.proj _ (intervalCellMap (circleInv y)), toCircle_circleInv y⟩
  have := compactSpace_intervalQuot
  refine ⟨Nat.card_eq_one_iff_exists.2 ⟨.inr ⟨rfl⟩, fun c => ?_⟩,
    Nat.card_eq_one_iff_exists.2 ⟨.inl ⟨(), hI1⟩, fun c => ?_⟩, fun n hn => ?_,
    continuous_quotToCircle.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨quotToCircle_injective, hsurj⟩), rfl, fun c x hx => ?_⟩
  · rcases (c : quotCell 0) with i | ⟨⟨⟩⟩
    · exact (isEmpty_quotCell_zero_inl i).elim
    · rfl
  · rcases (c : quotCell 1) with ⟨⟨⟩, _⟩ | ⟨h⟩
    · rfl
    · exact absurd h.down (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact ⟨fun c => (c : quotCell (k + 2)).elim (fun i => (i.1 : PEmpty).elim)
      fun h => absurd h.down (by omega)⟩
  · rcases (c : quotCell 1) with ⟨⟨⟩, _⟩ | ⟨h⟩
    · exact quotToCircle_proj_intervalCellMap hx
    · exact absurd h.down (by omega)

end IntervalQuotient

namespace DiskPair

/-- The open `n`-cell of `(Dⁿ, Sⁿ⁻¹)`: the identity of the open cube. -/
def diskChart (n : ℕ) : PartialEquiv (Fin n → ℝ) (Fin n → ℝ) where
  toFun := id
  invFun := id
  source := ball 0 1
  target := ball 0 1
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl

/-- The characteristic maps of `(Dⁿ, Sⁿ⁻¹)`: one cell, in dimension `n`. -/
def diskPairMap (n : ℕ) : (m : ℕ) → PLift (m = n) → PartialEquiv (Fin m → ℝ) (Fin n → ℝ)
  | _, ⟨rfl⟩ => diskChart n

/-- The relative CW complex `(Dⁿ, Sⁿ⁻¹)`: the cube `Dⁿ = closedBall 0 1 ⊆ ℝⁿ` (sup norm) over its
boundary sphere, with one `n`-cell, the identity. -/
@[instance_reducible]
def diskPairRelCW (n : ℕ) :
    RelCWComplex (closedBall (0 : Fin n → ℝ) 1) (sphere 0 1) :=
  RelCWComplex.mkFinite _ _ (fun m ↦ PLift (m = n)) (diskPairMap n)
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n + 1, fun m hm ↦
      ⟨fun h ↦ by have := h.down; omega⟩⟩)
    (finite_cell := fun m ↦ Finite.of_subsingleton)
    (source_eq := fun m i ↦ by obtain ⟨rfl⟩ := i; rfl)
    (continuousOn := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (continuousOn_symm := fun m i ↦ by obtain ⟨rfl⟩ := i; exact continuous_id.continuousOn)
    (pairwiseDisjoint' := by
      rintro ⟨m, ⟨hm⟩⟩ - ⟨k, ⟨hk⟩⟩ - hne
      subst hm hk
      exact absurd rfl hne)
    (disjointBase' := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hs
      exact (mem_ball.1 hx).ne (mem_sphere.1 hs))
    (mapsTo := fun m i ↦ by
      obtain ⟨rfl⟩ := i
      exact fun x hx ↦ Or.inl hx)
    (isClosedBase := isClosed_sphere)
    (union' := by
      refine subset_antisymm (union_subset sphere_subset_closedBall ?_) fun x hx ↦ Or.inr ?_
      · refine iUnion₂_subset fun m i ↦ ?_
        obtain ⟨rfl⟩ := i
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      · exact mem_iUnion₂.2 ⟨n, ⟨rfl⟩, x, hx, rfl⟩)

end DiskPair

/-- The pair `(D², S¹)`, with one `2`-cell attached along the identity of `S¹`, is a relative CW
complex in the sense of the sources: its Mathlib structure has the colimit topology. Non-degenerate:
the base `S¹` is non-empty and there is a genuine `2`-cell. (Davis–Kirk, Definition 1.3; May, §1(ii): `(Dⁿ, Sⁿ⁻¹)`, `n = 2`).
Catalogue: ht-def-relative-cw-complex. -/
theorem colimitTopology_diskPair_prepWitness :
    @RelCWComplex.ColimitTopology (Fin 2 → ℝ) _ (closedBall 0 1) (sphere 0 1)
      (DiskPair.diskPairRelCW 2) :=
  letI := DiskPair.diskPairRelCW 2
  colimitTopology_of_t2Space _

/-- Agreement (Hatcher p. 7; Milnor–Stasheff §6; May §1(iii)): a set `E` is the carrier of a
Mathlib subcomplex `RelCWComplex.Subcomplex C` iff it is closed and is the union of the base `D`
with some open cells of `C` (for `D = ∅`: a closed union of cells). Catches the closedness or the
union-of-cells condition dropped. Catalogue: ht-def-cw-subcomplex. -/
theorem exists_subcomplex_iff (C : Set X) {D : Set X} [RelCWComplex C D] (E : Set X) :
    (∃ A : RelCWComplex.Subcomplex C, (A : Set X) = E) ↔
      IsClosed E ∧ ∃ I : Π n, Set (RelCWComplex.cell C n),
        D ∪ ⋃ (n : ℕ) (j : I n), RelCWComplex.openCell n j.1 = E := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.closed, A.I, A.union⟩
  · rintro ⟨hE, I, hI⟩
    exact ⟨⟨E, I, hE, hI⟩, rfl⟩

/-- Agreement (Hatcher p. 7): a CW pair `(Y, A)`, in the library's form `[CWSpace Y]` with
`A : RelCWComplex.Subcomplex (univ : Set Y)`, is a cell complex `Y` with a closed subspace `A` that
is a union of cells of `Y`. Catalogue: ht-def-cw-pair-2. -/
theorem exists_subcomplex_univ_iff_of_cwSpace {Y : Type u} [TopologicalSpace Y] [CWSpace Y]
    (A : Set Y) :
    (∃ S : RelCWComplex.Subcomplex (univ : Set Y), (S : Set Y) = A) ↔
      IsClosed A ∧ ∃ I : Π n, Set (RelCWComplex.cell (univ : Set Y) n),
        ⋃ (n : ℕ) (j : I n), RelCWComplex.openCell n j.1 = A := by
  simp only [exists_subcomplex_iff, empty_union]

/-- In a CW pair `(Y, A)` the subcomplex `A` is itself a cell complex, whose `n`-cells are the
`n`-cells of `Y` lying in `A`. Catalogue: ht-def-cw-pair-2, ht-def-cw-subcomplex. -/
theorem cell_subcomplex_of_cwSpace {Y : Type u} [TopologicalSpace Y] [CWSpace Y]
    (A : RelCWComplex.Subcomplex (univ : Set Y)) (n : ℕ) :
    RelCWComplex.cell (A : Set Y) n = A.I n :=
  CWComplex.Subcomplex.cell_def A n

end RelativeSanity

namespace AliasAgreement.SpaceC
open Set Topology
open scoped MatrixGroups

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-cw-subcomplex. -/
theorem subcomplex_agreement {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]
    (A : Set X) :
    (∃ E : RelCWComplex.Subcomplex C, (E : Set X) = A) ↔
      IsClosed A ∧ ∃ I : Π n, Set (RelCWComplex.cell C n),
        ⋃ (n : ℕ) (j : I n), RelCWComplex.openCell (C := C) n j = A := by
  first
  | exact Aliases.SpaceC.subcomplex_agreement
      (C := C)
      (A := A)
  | exact Aliases.SpaceC.subcomplex_agreement
      (C := C)
      (A := A) ..
  | (apply Aliases.SpaceC.subcomplex_agreement <;> assumption)

end AliasAgreement.SpaceC
