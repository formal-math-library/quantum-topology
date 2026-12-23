/-
Model charts at the leaves of the trees, on the two-cells of the triangles.
-/
import Canon.Lemmas.HandleCalculus.Shadow.Defs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Germs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.CellTree
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Collar

/-!
# Model charts across the cell of a triangle

The normal plane of the two-cell of a triangle is cut by the rays `(1, 0)`, `(0, 1)`, `(-1, -1)`
into three sectors, one for each vertex; the rays lie in the three-cells of the edges.  A sector
is the collar of its vertex over the two columns at its sides.  In this chart a set that is a
product along the collars and meets each column in its axis is the normal plane.

## Main definitions and results

* `HandleCalculus.Shadow.sectorCoord`: the coordinates along the three rays.
* `HandleCalculus.Shadow.exists_chart_of_three_collars`.
* `HandleCalculus.Shadow.BlockDecomposition.isLocalModel_leaf`.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.Shadow

/-- The coordinates of the normal plane along the three rays, all nonnegative, one of them zero. -/
def sectorCoord (z : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![z 2 - min (min (z 2) (z 3)) 0, z 3 - min (min (z 2) (z 3)) 0, -min (min (z 2) (z 3)) 0]

/-- The coordinates are nonnegative and one of them is zero. -/
theorem sectorCoord_spec (z : Fin 4 → ℝ) :
    (∀ l, 0 ≤ sectorCoord z l) ∧ ∃ l, sectorCoord z l = 0 := by
  refine ⟨fun l => ?_, ?_⟩
  · fin_cases l <;> simp [sectorCoord]
  · simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    simp [sectorCoord, sub_eq_zero]
    grind

/-- A point is recovered from its coordinates along the rays. -/
theorem eq_sub_sectorCoord (z : Fin 4 → ℝ) :
    z 2 = sectorCoord z 0 - sectorCoord z 2 ∧ z 3 = sectorCoord z 1 - sectorCoord z 2 := by
  simp [sectorCoord]

/-- Nonnegative numbers, one of them zero, are the coordinates of a point. -/
theorem sectorCoord_eq {c : Fin 3 → ℝ} (hc : ∀ l, 0 ≤ c l) (h0 : ∃ l, c l = 0) {z : Fin 4 → ℝ}
    (h2 : z 2 = c 0 - c 2) (h3 : z 3 = c 1 - c 2) : sectorCoord z = c := by
  have := hc 0
  have := hc 1
  have := hc 2
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false] at h0
  simp at h0
  ext l
  fin_cases l <;> simp [sectorCoord, h2, h3] <;> grind

/-- The coordinates are piecewise affine. -/
theorem isPiecewiseAffineOn_sectorCoord (l : Fin 3) (S : Set (Fin 4 → ℝ)) :
    IsPiecewiseAffineOn (fun z => sectorCoord z l) S := by
  have hm : IsPiecewiseAffineOn (fun z : Fin 4 → ℝ => min (min (z 2) (z 3)) 0) S :=
    ((isPiecewiseAffineOn_coord 2).min (isPiecewiseAffineOn_coord 3)).min
      (isPiecewiseAffineOn_const 0 _)
  fin_cases l
  · exact isPiecewiseAffineOn_sub (isPiecewiseAffineOn_coord 2) hm
  · exact isPiecewiseAffineOn_sub (isPiecewiseAffineOn_coord 3) hm
  · exact (isPiecewiseAffineOn_sub (isPiecewiseAffineOn_const 0 _) hm).congr
      fun z _ => by simp [sectorCoord]

variable {E : Type*}

/-- The two columns at the sides of a sector, as one map of a box. -/
def sideColumns (κ κ' : (Fin 2 → ℝ) × ℝ → E) (y : Fin 3 → ℝ) : E :=
  if 0 ≤ y 2 then κ (![y 0, y 1], y 2) else κ' (![y 0, y 1], -y 2)

/-- The two columns agree at the middle. -/
theorem sideColumns_of_nonpos {κ κ' : (Fin 2 → ℝ) × ℝ → E} {χ : (Fin 2 → ℝ) → E}
    (h : ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ (z, 0) = χ z)
    (h' : ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ' (z, 0) = χ z) {y : Fin 3 → ℝ}
    (hy : ![y 0, y 1] ∈ Icc (-1 : Fin 2 → ℝ) 1) (h0 : y 2 ≤ 0) :
    sideColumns κ κ' y = κ' (![y 0, y 1], -y 2) := by
  rcases h0.lt_or_eq with h0 | h0
  · exact if_neg (not_le.2 h0)
  · rw [sideColumns, if_pos h0.ge, h0, neg_zero, h _ hy, h' _ hy]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two columns over one disc with nothing else in common fit to a piecewise-affine injective map
of the box into any set containing both. -/
theorem sideColumns_spec {κ κ' : (Fin 2 → ℝ) × ℝ → E} {χ : (Fin 2 → ℝ) → E} {S : Set E}
    (hκ : IsPiecewiseAffineOn κ columnBox) (hκ' : IsPiecewiseAffineOn κ' columnBox)
    (hm : MapsTo κ columnBox S) (hm' : MapsTo κ' columnBox S)
    (hbase : ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ (z, 0) = χ z)
    (hbase' : ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ' (z, 0) = χ z)
    (hi : InjOn κ columnBox) (hi' : InjOn κ' columnBox)
    (hmeet : ∀ p ∈ columnBox, ∀ q ∈ columnBox, κ p = κ' q → p.2 = 0 ∧ q.2 = 0 ∧ p.1 = q.1) :
    IsPiecewiseAffineOn (sideColumns κ κ') (Icc (-1) 1) ∧
      InjOn (sideColumns κ κ') (Icc (-1) 1) ∧ MapsTo (sideColumns κ κ') (Icc (-1) 1) S := by
  have hside : ∀ y ∈ Icc (-1 : Fin 3 → ℝ) 1, (![y 0, y 1] ∈ Icc (-1 : Fin 2 → ℝ) 1) ∧
      (0 ≤ y 2 → (![y 0, y 1], y 2) ∈ columnBox) ∧
      (y 2 ≤ 0 → (![y 0, y 1], -y 2) ∈ columnBox) := by
    intro y hy
    have h2 : ![y 0, y 1] ∈ Icc (-1 : Fin 2 → ℝ) 1 :=
      ⟨fun i => by fin_cases i <;> exact hy.1 _, fun i => by fin_cases i <;> exact hy.2 _⟩
    exact ⟨h2, fun h => ⟨h2, h, hy.2 2⟩, fun h => ⟨h2, neg_nonneg.2 h,
      by have : -1 ≤ y 2 := hy.1 2; linarith⟩⟩
  have hcases : ∀ y ∈ Icc (-1 : Fin 3 → ℝ) 1,
      (0 ≤ y 2 ∧ sideColumns κ κ' y = κ (![y 0, y 1], y 2)) ∨
        (y 2 ≤ 0 ∧ sideColumns κ κ' y = κ' (![y 0, y 1], -y 2)) := fun y hy =>
    (le_total 0 (y 2)).imp (fun h => ⟨h, if_pos h⟩)
      fun h => ⟨h, sideColumns_of_nonpos hbase hbase' (hside y hy).1 h⟩
  refine ⟨?_, ?_, ?_⟩
  · have hp : ∀ (l : Fin 3) T, IsPiecewiseAffineOn (fun y : Fin 3 → ℝ => y l) T := fun l T =>
      isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).toContinuousAffineMap T
    have hb : ∀ T, IsPiecewiseAffineOn (fun y : Fin 3 → ℝ => ![y 0, y 1]) T := fun T =>
      isPiecewiseAffineOn_pi fun l => by
        fin_cases l
        · exact hp 0 T
        · exact hp 1 T
    have hneg : ∀ T, IsPiecewiseAffineOn (fun y : Fin 3 → ℝ => -y 2) T := fun T =>
      (isPiecewiseAffineOn_const_mul (-1) (hp 2 T)).congr fun y _ => by simp
    have hsplit : Icc (-1 : Fin 3 → ℝ) 1 =
        (Icc (-1) 1 ∩ {y | 0 ≤ y 2}) ∪ (Icc (-1) 1 ∩ {y | y 2 ≤ 0}) := by
      ext y
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => (le_total 0 (y 2)).imp (And.intro h) (And.intro h),
        fun h => h.elim And.left And.left⟩
    have hc : Continuous fun y : Fin 3 → ℝ => y 2 := continuous_apply _
    rw [hsplit]
    refine IsPiecewiseAffineOn.union (isClosed_Icc.inter (isClosed_le continuous_const hc))
      (isClosed_Icc.inter (isClosed_le hc continuous_const)) ?_ ?_
    · exact (hκ.comp ((hb _).prodMk (hp 2 _)) fun y hy => (hside y hy.1).2.1 hy.2).congr
        fun y hy => if_pos hy.2
    · exact (hκ'.comp ((hb _).prodMk (hneg _)) fun y hy => (hside y hy.1).2.2 hy.2).congr
        fun y hy => sideColumns_of_nonpos hbase hbase' (hside y hy.1).1 hy.2
  · intro y hy y' hy' he
    suffices h : ![y 0, y 1] = ![y' 0, y' 1] ∧ y 2 = y' 2 by
      ext l
      fin_cases l
      · exact congrFun h.1 0
      · exact congrFun h.1 1
      · exact h.2
    rcases hcases y hy with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hcases y' hy' with ⟨h', e'⟩ | ⟨h', e'⟩ <;>
      rw [e, e'] at he
    · exact Prod.ext_iff.1 (hi ((hside y hy).2.1 h) ((hside y' hy').2.1 h') he)
    · obtain ⟨h1, h2, h3⟩ := hmeet _ ((hside y hy).2.1 h) _ ((hside y' hy').2.2 h') he
      exact ⟨h3, by linarith [show y 2 = 0 from h1, show -y' 2 = 0 from h2]⟩
    · obtain ⟨h1, h2, h3⟩ := hmeet _ ((hside y' hy').2.1 h') _ ((hside y hy).2.2 h) he.symm
      exact ⟨h3.symm, by linarith [show y' 2 = 0 from h1, show -y 2 = 0 from h2]⟩
    · exact (Prod.ext_iff.1 (hi' ((hside y hy).2.2 h) ((hside y' hy').2.2 h') he)).imp_right
        neg_inj.1
  · intro y hy
    rcases hcases y hy with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact hm ((hside y hy).2.1 h)
    · exact hm' ((hside y hy).2.2 h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the box and a depth are taken at some point of a sector. -/
theorem exists_eq_sector_coords (i : Fin 3) {ρ : ℝ} {p : Fin 3 → ℝ} {h : ℝ}
    (hp : ∀ l, |p l| ≤ ρ / 4) (hh : h ∈ Icc 0 (ρ / 4)) :
    ∃ z : Fin 4 → ℝ, (∀ l, |z l| ≤ ρ) ∧ sectorCoord z (i + 2) = 0 ∧
      ![z 0, z 1, sectorCoord z i - sectorCoord z (i + 1)] = p ∧
      min (sectorCoord z i) (sectorCoord z (i + 1)) = h := by
  set c : Fin 3 → ℝ := fun l =>
    if l = i then h + max (p 2) 0 else if l = i + 1 then h + max (-p 2) 0 else 0 with hc
  obtain ⟨n1, n2, n4⟩ :=
    (show ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 by decide) i
  have hci : c i = h + max (p 2) 0 := if_pos rfl
  have hci1 : c (i + 1) = h + max (-p 2) 0 := by simp only [hc, if_neg n1, if_true]
  have hci2 : c (i + 2) = 0 := by simp only [hc, if_neg n2, if_neg n4]
  have hp2 := abs_le.1 (hp 2)
  have hpi : max (p 2) 0 ≤ ρ / 4 ∧ max (-p 2) 0 ≤ ρ / 4 :=
    ⟨max_le hp2.2 (hh.1.trans hh.2), max_le (by linarith) (hh.1.trans hh.2)⟩
  have hcb : ∀ l, 0 ≤ c l ∧ c l ≤ ρ / 2 := fun l => by
    have := hh.1
    have := hh.2
    have := le_max_right (p 2) 0
    have := le_max_right (-p 2) 0
    simp only [hc]
    split_ifs <;> constructor <;> linarith [hpi.1, hpi.2]
  set z : Fin 4 → ℝ := ![p 0, p 1, c 0 - c 2, c 1 - c 2] with hz
  have hzc : sectorCoord z = c :=
    sectorCoord_eq (fun l => (hcb l).1) ⟨i + 2, hci2⟩ (by simp [hz]) (by simp [hz])
  refine ⟨z, fun l => abs_le.2 ?_, hzc ▸ hci2, ?_, ?_⟩
  · have := abs_le.1 (hp 0)
    have := abs_le.1 (hp 1)
    have := hcb 0
    have := hcb 1
    have := hcb 2
    have := hh.1
    have := hh.2
    fin_cases l <;> simp [hz] <;> grind
  · ext l
    fin_cases l
    · simp [hz]
    · simp [hz]
    · simp [hzc, hci, hci1]
  · simp only [hzc, hci, hci1]
    grind

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Three four-cells around a two-cell, a column in each common three-cell, and a set that is a
product along the collars and meets the columns in their axes: it is flat at the centre. -/
theorem exists_chart_of_three_collars {X W : Set E} {φ : Fin 3 → (Fin 4 → ℝ) → E}
    (hφ : ∀ i, IsPLEmbeddingOn (Icc (-1) 1) (φ i))
    (hmeet : ∀ i j, i ≠ j →
      φ i '' Icc (-1) 1 ∩ φ j '' Icc (-1) 1 ⊆ φ i '' openTop ∩ φ j '' openTop)
    {d : ℝ} (hd : 0 < d)
    (hX : ∀ i, ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ i p ∈ X ↔ φ i (Fin.snoc (Fin.init p) 1) ∈ X))
    {χ : (Fin 2 → ℝ) → E} {κ : Fin 3 → (Fin 2 → ℝ) × ℝ → E}
    (hκ : ∀ i, IsPiecewiseAffineOn (κ i) columnBox)
    (hκm : ∀ i, MapsTo (κ i) columnBox (φ i '' openTop) ∧
      MapsTo (κ (i + 1)) columnBox (φ i '' openTop))
    (hbase : ∀ i, ∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ i (z, 0) = χ z)
    (hκi : ∀ i j, ∀ p ∈ columnBox, ∀ q ∈ columnBox, κ i p = κ j q →
      (i = j ∧ p = q) ∨ (p.2 = 0 ∧ q.2 = 0 ∧ p.1 = q.1))
    (hκX : ∀ i, ∀ p ∈ columnBox, κ i p ∈ X ↔ p.1 = 0)
    (hW : (⋃ i, φ i '' Icc (-1) 1) ⊆ W) (hn : (⋃ i, φ i '' Icc (-1) 1) ∈ 𝓝[W] (χ 0)) :
    IsLocalModel X W disc (χ 0) := by
  classical
  set ρ := min d 1 / 4 with hρ
  have hρpos : 0 < ρ := by have := lt_min hd one_pos; positivity
  have hρd : 4 * ρ ≤ d := by have := min_le_left d 1; linarith
  have hρ1 : 4 * ρ ≤ 1 := by have := min_le_right d 1; linarith
  set K : Set (Fin 4 → ℝ) := Icc (-Function.const _ ρ) (Function.const _ ρ) with hK
  set base : (Fin 4 → ℝ) → Fin 2 → ℝ := fun z => ![z 0, z 1] with hbasedef
  have hbox : ∀ z ∈ K, base z ∈ Icc (-1 : Fin 2 → ℝ) 1 ∧
      ∀ l, sectorCoord z l ∈ Icc 0 (2 * ρ) := by
    intro z hz
    have h : ∀ i, -ρ ≤ z i ∧ z i ≤ ρ := fun i => ⟨hz.1 i, hz.2 i⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun l => ⟨(sectorCoord_spec z).1 l, ?_⟩⟩
    · fin_cases i <;> simp [hbasedef] <;> linarith [(h 0).1, (h 1).1]
    · fin_cases i <;> simp [hbasedef] <;> linarith [(h 0).2, (h 1).2]
    · have := h 2
      have := h 3
      fin_cases l <;> simp [sectorCoord] <;> grind
  have hcol : ∀ z ∈ K, ∀ l, (base z, sectorCoord z l) ∈ columnBox := fun z hz l =>
    ⟨(hbox z hz).1, ((hbox z hz).2 l).1, by linarith [((hbox z hz).2 l).2]⟩
  set J : Fin 3 → (Fin 3 → ℝ) → E := fun i => sideColumns (κ i) (κ (i + 1)) with hJ
  set cube3 := Icc (-1 : Fin 3 → ℝ) 1
  have hside : ∀ y ∈ cube3, (![y 0, y 1] ∈ Icc (-1 : Fin 2 → ℝ) 1) ∧
      (0 ≤ y 2 → (![y 0, y 1], y 2) ∈ columnBox) ∧
      (y 2 ≤ 0 → (![y 0, y 1], -y 2) ∈ columnBox) := by
    intro y hy
    have h2 : ![y 0, y 1] ∈ Icc (-1 : Fin 2 → ℝ) 1 :=
      ⟨fun i => by fin_cases i <;> exact hy.1 _, fun i => by fin_cases i <;> exact hy.2 _⟩
    exact ⟨h2, fun h => ⟨h2, h, hy.2 2⟩, fun h => ⟨h2, neg_nonneg.2 h,
      by have : -1 ≤ y 2 := hy.1 2; linarith⟩⟩
  have hJcases : ∀ i, ∀ y ∈ cube3, (0 ≤ y 2 ∧ J i y = κ i (![y 0, y 1], y 2)) ∨
      (y 2 ≤ 0 ∧ J i y = κ (i + 1) (![y 0, y 1], -y 2)) := fun i y hy =>
    (le_total 0 (y 2)).imp (fun h => ⟨h, if_pos h⟩)
      fun h => ⟨h, sideColumns_of_nonpos (hbase i) (hbase (i + 1)) (hside y hy).1 h⟩
  have hne1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hcols : ∀ i, IsPiecewiseAffineOn (J i) cube3 ∧ InjOn (J i) cube3 ∧
      MapsTo (J i) cube3 (φ i '' openTop) := fun i =>
    sideColumns_spec (hκ i) (hκ (i + 1)) (hκm i).1 (hκm i).2 (hbase i) (hbase (i + 1))
      (fun p hp q hq e => (hκi i i p hp q hq e).elim And.right
        fun h => Prod.ext h.2.2 (h.1.trans h.2.1.symm))
      (fun p hp q hq e => (hκi _ _ p hp q hq e).elim And.right
        fun h => Prod.ext h.2.2 (h.1.trans h.2.1.symm))
      fun p hp q hq e => (hκi i (i + 1) p hp q hq e).elim (fun h => absurd h.1 (hne1 i)) id
  have hJpa := fun i => (hcols i).1
  have hJi := fun i => (hcols i).2.1
  have hJm := fun i => (hcols i).2.2
  -- the point of the box and the depth in the sector `i`
  set pt : Fin 3 → (Fin 4 → ℝ) → Fin 3 → ℝ :=
    fun i z => ![z 0, z 1, sectorCoord z i - sectorCoord z (i + 1)] with hpt
  set depth : Fin 3 → (Fin 4 → ℝ) → ℝ :=
    fun i z => min (sectorCoord z i) (sectorCoord z (i + 1)) with hdepth
  set G : Fin 3 → (Fin 4 → ℝ) → E := fun i z => collar (φ i) (J i (pt i z)) (depth i z) with hG
  have hptmem : ∀ i, ∀ z ∈ K, pt i z ∈ cube3 := by
    intro i z hz
    obtain ⟨hb, hc⟩ := hbox z hz
    have h1 := hc i
    have h2 := hc (i + 1)
    refine ⟨fun l => ?_, fun l => ?_⟩ <;> fin_cases l <;>
      simp only [hpt, Pi.neg_apply, Pi.one_apply, Matrix.cons_val, Fin.mk_one, Fin.zero_eta,
        Fin.reduceFinMk]
    · exact hb.1 0
    · exact hb.1 1
    · linarith [h1.1, h2.2]
    · exact hb.2 0
    · exact hb.2 1
    · linarith [h1.2, h2.1]
  have hdepthmem : ∀ i, ∀ z ∈ K, depth i z ∈ Icc (0 : ℝ) 2 ∧ depth i z ≤ d := fun i z hz => by
    have h1 := (hbox z hz).2 i
    have h2 := (hbox z hz).2 (i + 1)
    have h3 : depth i z ≤ 2 * ρ := (min_le_left _ _).trans h1.2
    exact ⟨⟨le_min h1.1 h2.1, by linarith⟩, by linarith⟩
  -- on a ray all sectors agree
  have hnn : ∀ z l, 0 ≤ sectorCoord z l := fun z => (sectorCoord_spec z).1
  have htri : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide
  have hothers : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i ≠ i + 1 ∧ i + 2 ≠ i + 1 ∧ i ≠ i + 2 ∧
      i + 1 ≠ i + 2 := by decide
  have hray : ∀ i k, ∀ z ∈ K, sectorCoord z (i + 2) = 0 →
      (∀ l, l ≠ k → sectorCoord z l = 0) →
      depth i z = 0 ∧ G i z = κ k (base z, sectorCoord z k) := by
    intro i k z hz hsec hzero
    obtain ⟨n1, -, n3, -, n5, n6⟩ := hothers i
    have hd0 : depth i z = 0 := by
      rcases htri i k with rfl | rfl | rfl
      · simp only [hdepth, hzero _ n1, min_eq_right (hnn z k)]
      · simp only [hdepth, hzero _ n3, min_eq_left (hnn z (i + 1))]
      · simp only [hdepth, hzero _ n5, hzero _ n6, min_self]
    refine ⟨hd0, ?_⟩
    simp only [hG]
    rw [hd0, collar_zero (hφ i).1 (hJm i (hptmem i z hz))]
    have hp2 : ∀ l, pt l z 2 = sectorCoord z l - sectorCoord z (l + 1) := fun l => rfl
    have hpos : 0 ≤ pt i z 2 → J i (pt i z) = κ i (base z, pt i z 2) := fun h => if_pos h
    have hneg : pt i z 2 ≤ 0 → J i (pt i z) = κ (i + 1) (base z, -pt i z 2) := fun h =>
      sideColumns_of_nonpos (hbase i) (hbase (i + 1)) (hbox z hz).1 h
    rcases htri i k with rfl | rfl | rfl
    · have he : pt k z 2 = sectorCoord z k := by rw [hp2, hzero _ n1, sub_zero]
      rw [hpos (he ▸ hnn z k), he]
    · have he : pt i z 2 = -sectorCoord z (i + 1) := by rw [hp2, hzero _ n3, zero_sub]
      rw [hneg (he ▸ neg_nonpos.2 (hnn z _)), he, neg_neg]
    · have he : pt i z 2 = 0 := by rw [hp2, hzero _ n5, hzero _ n6, sub_zero]
      rw [hpos he.ge, he, hsec, hbase _ _ (hbox z hz).1, hbase _ _ (hbox z hz).1]
  set F : (Fin 4 → ℝ) → E := fun z =>
    if sectorCoord z 2 = 0 then G 0 z else if sectorCoord z 0 = 0 then G 1 z else G 2 z with hF
  have hpick : ∀ z, ∃ i, sectorCoord z (i + 2) = 0 ∧ F z = G i z := by
    intro z
    by_cases h2 : sectorCoord z 2 = 0
    · exact ⟨0, h2, by simp only [hF, if_pos h2]⟩
    by_cases h0 : sectorCoord z 0 = 0
    · exact ⟨1, h0, by simp only [hF, if_neg h2, if_pos h0]⟩
    refine ⟨2, ?_, by simp only [hF, if_neg h2, if_neg h0]⟩
    obtain ⟨l, hl⟩ := (sectorCoord_spec z).2
    fin_cases l
    · exact absurd hl h0
    · exact hl
    · exact absurd hl h2
  have hFG : ∀ z ∈ K, ∀ i, sectorCoord z (i + 2) = 0 → F z = G i z := by
    intro z hz i hi
    obtain ⟨j, hj, e⟩ := hpick z
    rcases eq_or_ne i j with rfl | hij
    · exact e
    have : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l ≠ k → l = i + 2 ∨ l = j + 2 := by decide
    obtain ⟨k, hk⟩ := this i j hij
    have hzero : ∀ l, l ≠ k → sectorCoord z l = 0 := fun l hl => by
      rcases hk l hl with rfl | rfl <;> assumption
    rw [e, (hray j k z hz hj hzero).2, (hray i k z hz hi hzero).2]
  have hFpa : IsPiecewiseAffineOn F K := by
    refine isPiecewiseAffineOn_of_finite_cover
      (s := fun i : Fin 3 => {z | sectorCoord z (i + 2) = 0})
      (fun i => isClosed_eq
        (continuousOn_univ.1 (isPiecewiseAffineOn_sectorCoord (i + 2) univ).1) continuous_const)
      (fun z _ => mem_iUnion.2 ((hpick z).imp fun i h => h.1)) fun i => ?_
    refine IsPiecewiseAffineOn.congr ?_ fun z hz => hFG z hz.1 i hz.2
    have hsub : K ∩ {z | sectorCoord z (i + 2) = 0} ⊆ K := inter_subset_left
    have hpt' : IsPiecewiseAffineOn (pt i) K := isPiecewiseAffineOn_pi fun l => by
      fin_cases l
      · exact isPiecewiseAffineOn_coord 0
      · exact isPiecewiseAffineOn_coord 1
      · exact isPiecewiseAffineOn_sub (isPiecewiseAffineOn_sectorCoord i K)
          (isPiecewiseAffineOn_sectorCoord (i + 1) K)
    exact (isPiecewiseAffineOn_collar (hφ i) ((hJpa i).comp hpt' (hptmem i))
      ((isPiecewiseAffineOn_sectorCoord i K).min (isPiecewiseAffineOn_sectorCoord (i + 1) K))
      (fun z hz => hJm i (hptmem i z hz)) fun z hz => (hdepthmem i z hz).1).mono hsub
  -- a point is determined by its base and its coordinates
  have hext : ∀ z w, base z = base w → sectorCoord z = sectorCoord w → z = w := by
    intro z w hb hc
    ext l
    fin_cases l
    · exact congrFun hb 0
    · exact congrFun hb 1
    · exact ((eq_sub_sectorCoord z).1.trans (by rw [hc])).trans (eq_sub_sectorCoord w).1.symm
    · exact ((eq_sub_sectorCoord z).2.trans (by rw [hc])).trans (eq_sub_sectorCoord w).2.symm
  have hFinj : InjOn F K := by
    intro z hz w hw he
    obtain ⟨i, hi, ez⟩ := hpick z
    obtain ⟨j, hj, ew⟩ := hpick w
    rw [ez, ew] at he
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨hJeq, hh⟩ := eq_of_collar_eq (hφ i).1 (hJm i (hptmem i z hz))
        (hJm i (hptmem i w hw)) (hdepthmem i z hz).1 (hdepthmem i w hw).1 he
      have hp := hJi i (hptmem i z hz) (hptmem i w hw) hJeq
      refine hext z w ?_ ?_
      · ext l
        fin_cases l
        · exact congrFun hp 0
        · exact congrFun hp 1
      · have hr : sectorCoord z i - sectorCoord z (i + 1) =
            sectorCoord w i - sectorCoord w (i + 1) := congrFun hp 2
        have hh' : min (sectorCoord z i) (sectorCoord z (i + 1)) =
            min (sectorCoord w i) (sectorCoord w (i + 1)) := hh
        have h1 : sectorCoord z i = sectorCoord w i ∧
            sectorCoord z (i + 1) = sectorCoord w (i + 1) := by
          simp only [min_def] at hh'
          constructor <;> split_ifs at hh' <;> linarith
        ext l
        rcases htri i l with rfl | rfl | rfl
        · exact h1.1
        · exact h1.2
        · rw [hi, hj]
    · simp only [hG] at he
      have hm := hmeet i j hij ⟨collar_mem_image (hφ i).1 (hJm i (hptmem i z hz))
        (hdepthmem i z hz).1, he ▸ collar_mem_image (hφ j).1 (hJm j (hptmem j w hw))
        (hdepthmem j w hw).1⟩
      have honray : ∀ a, ∀ v ∈ K, sectorCoord v (a + 2) = 0 → depth a v = 0 →
          ∃ k, ∀ l, l ≠ k → sectorCoord v l = 0 := by
        intro a v _ ha hda
        rcases min_choice (sectorCoord v a) (sectorCoord v (a + 1)) with hmin | hmin <;>
          rw [show depth a v = min (sectorCoord v a) (sectorCoord v (a + 1)) from rfl, hmin] at hda
        · refine ⟨a + 1, fun l hl => ?_⟩
          rcases htri a l with rfl | rfl | rfl
          · exact hda
          · exact absurd rfl hl
          · exact ha
        · refine ⟨a, fun l hl => ?_⟩
          rcases htri a l with rfl | rfl | rfl
          · exact absurd rfl hl
          · exact hda
          · exact ha
      obtain ⟨k, hk⟩ := honray i z hz hi (eq_zero_of_collar_mem (hφ i).1
        (hJm i (hptmem i z hz)) (hdepthmem i z hz).1 hm.1)
      obtain ⟨k', hk'⟩ := honray j w hw hj (eq_zero_of_collar_mem (hφ j).1
        (hJm j (hptmem j w hw)) (hdepthmem j w hw).1 (he ▸ hm.2))
      rw [show collar (φ i) (J i (pt i z)) (depth i z) = _ from (hray i k z hz hi hk).2,
        show collar (φ j) (J j (pt j w)) (depth j w) = _ from (hray j k' w hw hj hk').2] at he
      rcases hκi _ _ _ (hcol z hz k) _ (hcol w hw k') he with ⟨rfl, hh⟩ | ⟨h1, h2, h3⟩
      · refine hext z w (congrArg Prod.fst hh) (funext fun l => ?_)
        rcases eq_or_ne l k with rfl | hl
        · exact congrArg Prod.snd hh
        · rw [hk l hl, hk' l hl]
      · refine hext z w h3 (funext fun l => ?_)
        have hz0 : ∀ l, sectorCoord z l = 0 := fun l =>
          (eq_or_ne l k).elim (fun h => h ▸ h1) (hk l)
        have hw0 : ∀ l, sectorCoord w l = 0 := fun l =>
          (eq_or_ne l k').elim (fun h => h ▸ h2) (hk' l)
        rw [hz0, hw0]
  have hK0 : K ∈ 𝓝 (0 : Fin 4 → ℝ) := pi_Icc_mem_nhds
    (fun i => by simp [hρpos]) (fun i => by simp [hρpos])
  have hF0 : F 0 = χ 0 := by
    have hz : ∀ l, sectorCoord (0 : Fin 4 → ℝ) l = 0 := fun l => by
      fin_cases l <;> simp [sectorCoord]
    have hb : base 0 = 0 := by ext l; fin_cases l <;> rfl
    rw [hFG 0 (mem_of_mem_nhds hK0) 0 (hz _),
      (hray 0 0 0 (mem_of_mem_nhds hK0) (hz _) fun l _ => hz l).2, hz, hb,
      hbase 0 0 ⟨fun _ => by simp, fun _ => by simp⟩]
  have hFX : ∀ z ∈ K, F z ∈ X ↔ base z = 0 := by
    intro z hz
    obtain ⟨i, -, ez⟩ := hpick z
    rw [ez, collar_mem_iff (hφ i).1 (hX i) (hJm i (hptmem i z hz)) (hdepthmem i z hz).1
      (hdepthmem i z hz).2]
    rcases hJcases i _ (hptmem i z hz) with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact hκX i _ ((hside _ (hptmem i z hz)).2.1 h)
    · exact hκX (i + 1) _ ((hside _ (hptmem i z hz)).2.2 h)
  have hcover : F '' K ∈ 𝓝[⋃ i, φ i '' Icc (-1) 1] (χ 0) := by
    rw [nhdsWithin_iUnion, Filter.mem_iSup]
    intro i
    have hU : Metric.ball (0 : Fin 3 → ℝ) (ρ / 4) ⊆ cube3 := fun p hp => by
      rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hp
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt] at hp
      exact ⟨fun l => by simp; linarith [(hp l).1], fun l => by simp; linarith [(hp l).2]⟩
    have h0c : (0 : Fin 3 → ℝ) ∈ cube3 := hU (Metric.mem_ball_self (by positivity))
    have hJ0 : J i 0 = χ 0 := by
      simp only [hJ, sideColumns, Pi.zero_apply, le_refl, if_true]
      rw [show ![(0 : ℝ), 0] = 0 by ext l; fin_cases l <;> rfl,
        hbase i 0 ⟨fun _ => by simp, fun _ => by simp⟩]
    rw [← hJ0]
    filter_upwards [eventually_exists_collar_eq (hφ i) Metric.isOpen_ball ((hJpa i).1.mono hU)
      ((hJi i).mono hU) ((hJm i).mono_left hU) (Metric.mem_ball_self (by positivity : 0 < ρ / 4))
      (by positivity : 0 < ρ / 4)] with y ⟨p, hp, h, hh, he⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)] at hp
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero] at hp
    obtain ⟨z, hzb, hzi, hzp, hzh⟩ := exists_eq_sector_coords i (fun l => (hp l).le) hh
    have hzK : z ∈ K := ⟨fun l => (abs_le.1 (hzb l)).1, fun l => (abs_le.1 (hzb l)).2⟩
    refine ⟨z, hzK, ?_⟩
    rw [hFG z hzK i hzi, ← he]
    simp only [hG, hpt, hdepth, hzp, hzh]
  refine hF0 ▸ modelCone_disc.isLocalModel_image (isCompactPolyhedron_Icc _ _) hK0 hFpa hFinj
    ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, -, ez⟩ := hpick z
    exact ez ▸ hW (mem_iUnion.2
      ⟨i, collar_mem_image (hφ i).1 (hJm i (hptmem i z hz)) (hdepthmem i z hz).1⟩)
  · rw [hF0]
    exact nhdsWithin_le_of_mem hn hcover
  · have hσ0 : permCoord ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (0 : Fin 4 → ℝ) = 0 := by
      ext l; simp
    refine HasGerm.comap (isPLAut_permCoord ((Equiv.swap 0 2).trans (Equiv.swap 1 3)))
      (hσ0.symm ▸ hasGerm_plane) ?_
    filter_upwards [hK0] with z hz
    rw [mem_preimage, hFX z hz]
    simp [hbasedef, funext_iff, Fin.forall_fin_two, Equiv.swap_apply_def]

/-- Across the cell of a triangle a set which is a product along the collars of the three
four-cells and meets each column over the two-cell in its axis is a disc at the centre. -/
theorem BlockDecomposition.isLocalModel_leaf [DecidableEq E] {X W N : Set E}
    (B : BlockDecomposition W N) {φ : E → (Fin 4 → ℝ) → E}
    (hφ : ∀ v, {v} ∈ B.simplices → IsPLEmbeddingOn (Icc (-1) 1) (φ v) ∧
      φ v '' Icc (-1) 1 = B.cell {v} ∧
      ∀ s ∈ B.simplices, ({v} : Finset E) ⊂ s → B.cell s ⊆ φ v '' openTop)
    {d : ℝ} (hd : 0 < d)
    (hX : ∀ v, {v} ∈ B.simplices → ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ v p ∈ X ↔ φ v (Fin.snoc (Fin.init p) 1) ∈ X))
    {t : Finset E} (ht : t ∈ B.simplices) (ht3 : t.card = 3)
    {χ : (Fin 2 → ℝ) → E} (hχ : InjOn χ (Icc (-1) 1))
    {κ : Finset E → (Fin 2 → ℝ) × ℝ → E}
    (hκ : ∀ e ⊆ t, e.card = 2 → IsPiecewiseAffineOn (κ e) columnBox ∧ InjOn (κ e) columnBox ∧
      MapsTo (κ e) columnBox (B.cell e) ∧
      (∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, κ e (z, 0) = χ z) ∧
      (∀ p ∈ columnBox, 0 < p.2 → κ e p ∉ B.cell t) ∧
      ∀ p ∈ columnBox, κ e p ∈ X ↔ p.1 = 0)
    (hn : (⋃ x ∈ t, B.cell {x}) ∈ 𝓝[W] (χ 0)) : IsLocalModel X W disc (χ 0) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
  set vx : Fin 3 → E := ![a, b, c] with hvx
  have hinj : Injective vx := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd h hab
        | exact absurd h hac
        | exact absurd h hbc
        | exact absurd h.symm hab
        | exact absurd h.symm hac
        | exact absurd h.symm hbc
  have hmem : ∀ i, vx i ∈ ({a, b, c} : Finset E) := fun i => by fin_cases i <;> simp [hvx]
  set edge : Fin 3 → Finset E := fun i => {vx i, vx (i + 2)} with hedge
  have hadd : ∀ i : Fin 3, i ≠ i + 2 ∧ i + 1 + 2 = i ∧ i + 1 ≠ i := by decide
  have hesub : ∀ i, edge i ⊆ {a, b, c} := fun i x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hmem i
    · exact Finset.mem_singleton.1 hx ▸ hmem _
  have hecard : ∀ i, (edge i).card = 2 := fun i => Finset.card_pair (hinj.ne (hadd i).1)
  have hes : ∀ i, edge i ∈ B.simplices := fun i =>
    B.down_closed _ ht _ (hesub i) ⟨vx i, Finset.mem_insert_self _ _⟩
  have hvs : ∀ i, ({vx i} : Finset E) ∈ B.simplices := fun i =>
    B.down_closed _ ht _ (Finset.singleton_subset_iff.2 (hmem i)) (Finset.singleton_nonempty _)
  have hve : ∀ i, ∀ e ∈ B.simplices, vx i ∈ e → 1 < e.card →
      B.cell e ⊆ φ (vx i) '' openTop := fun i e he hi h1 =>
    (hφ _ (hvs i)).2.2 e he (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.singleton_subset_iff.2 hi, fun h => by simp [← h] at h1⟩)
  have hmeet : ∀ s ∈ B.simplices, ∀ s' ∈ B.simplices, ∀ u ∈ B.simplices, u = s ∪ s' →
      B.cell s ∩ B.cell s' ⊆ B.cell u := fun s hs s' hs' u hu he y hy => by
    have h := B.cell_inter s hs s' hs' (by convert hu using 1; subst he; ext; simp)
    rw [h] at hy
    subst he
    convert hy using 2
    ext; simp
  have hsub : (⋃ i, φ (vx i) '' Icc (-1) 1) = ⋃ x ∈ ({a, b, c} : Finset E), B.cell {x} := by
    have h : ∀ i, φ (vx i) '' Icc (-1) 1 = B.cell {vx i} := fun i => (hφ _ (hvs i)).2.1
    rw [show (fun i => φ (vx i) '' Icc (-1) 1) = fun i => B.cell {vx i} from funext h]
    ext y
    simp only [mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left, hvx]
    simp
  refine exists_chart_of_three_collars (φ := fun i => φ (vx i)) (fun i => (hφ _ (hvs i)).1)
    (fun i j hij => ?_) hd (fun i => hX _ (hvs i)) (κ := fun i => κ (edge i))
    (fun i => (hκ _ (hesub i) (hecard i)).1) (fun i => ⟨?_, ?_⟩)
    (fun i => (hκ _ (hesub i) (hecard i)).2.2.2.1) (fun i j p hp q hq he => ?_)
    (fun i => (hκ _ (hesub i) (hecard i)).2.2.2.2.2) ?_ (hsub.symm ▸ hn)
  · rw [(hφ _ (hvs i)).2.1, (hφ _ (hvs j)).2.1]
    have he : ({vx i, vx j} : Finset E) ∈ B.simplices := B.down_closed _ ht _
      (Finset.insert_subset_iff.2 ⟨hmem i, Finset.singleton_subset_iff.2 (hmem j)⟩)
      (Finset.insert_nonempty _ _)
    have hc : 1 < ({vx i, vx j} : Finset E).card := by rw [Finset.card_pair (hinj.ne hij)]; norm_num
    exact (hmeet _ (hvs i) _ (hvs j) _ he (by ext; simp)).trans (subset_inter
      (hve i _ he (by simp) hc) (hve j _ he (by simp) hc))
  · exact fun p hp => hve i _ (hes i) (Finset.mem_insert_self _ _)
      (by rw [hecard i]; norm_num) ((hκ _ (hesub i) (hecard i)).2.2.1 hp)
  · exact fun p hp => hve i _ (hes (i + 1))
      (by simp [hedge, (hadd i).2.1]) (by rw [hecard]; norm_num)
      ((hκ _ (hesub (i + 1)) (hecard _)).2.2.1 hp)
  · obtain ⟨-, hi₁, hi₂, hi₃, hi₄, -⟩ := hκ _ (hesub i) (hecard i)
    obtain ⟨-, -, hj₂, hj₃, hj₄, -⟩ := hκ _ (hesub j) (hecard j)
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl ⟨rfl, hi₁ hp hq he⟩
    · have htri : edge i ∪ edge j = {a, b, c} := by
        ext x
        fin_cases i <;> fin_cases j <;> simp [hedge, hvx] at hij ⊢ <;> tauto
      have hy := hmeet _ (hes i) _ (hes j) _ ht htri.symm ⟨hi₂ hp, he ▸ hj₂ hq⟩
      have hp0 : p.2 = 0 := le_antisymm (not_lt.1 fun h => hi₄ p hp h hy) hp.2.1
      have hq0 : q.2 = 0 := le_antisymm (not_lt.1 fun h => hj₄ q hq h (he ▸ hy)) hq.2.1
      rw [show p = (p.1, 0) from Prod.ext rfl hp0, hi₃ _ hp.1,
        show q = (q.1, 0) from Prod.ext rfl hq0, hj₃ _ hq.1] at he
      exact Or.inr ⟨hp0, hq0, hχ hp.1 hq.1 he⟩
  · rw [hsub]
    exact iUnion₂_subset fun x hx => ((subset_biUnion_of_mem (u := B.cell) (B.down_closed _ ht _
      (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _))).trans
        B.iUnion_cell.le).trans B.subset

end HandleCalculus.Shadow
