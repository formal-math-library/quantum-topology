import Canon.Lemmas.Tangle.Higher.BordStabilisation
import Canon.Lemmas.Tangle.Higher.ToBordPoint
import Canon.Lemmas.Tangle.Higher.TurnedPoint
import Canon.Lemmas.Tangle.Higher.TwoGaps
import Canon.Tangle.Higher.Point
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the map from framed tangles to framed bordisms

* An entry at a point of a tangle carries its squashed point, and distinct entries are disjoint.
* The empty tangles go to the tuples of empty bordisms.
* The framed point goes to the cube `0 × (-3, -1)^k` with its standard framing in the entry of
  the gap around `0`, and to nothing in the other entries.
* The map commutes with stabilisation.
* The transport that makes the framing depends on the path: once round the projective line it
  reverses the line.
* So the point framed by a loop of lines that makes half a turn goes to the same manifold as the
  framed point, with the opposite framing.
* For every tangle, the entry of a cell lies over exactly the points of the tangle in its gaps,
  squashed in the first coordinates.
* So the points `0` and `4` of the line, in two gaps, go to the point `0` in the entry of the
  first cell and to the point `4 / √17` in the entry of the second.
-/

namespace HigherTangle

namespace ToBordSanity

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat InfinityCat

variable {m k : ℕ} {K : Fin (m + k) → SimplexCategory} {l : ℕ}

/-- The tuple of a tangle at the level `K`. -/
noncomputable abbrev tuple (σ : TangSimplex 0 m k (fun i => (K i).len) l) :
    StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
      (DeltaN.numCells ((headIndex m k).obj K)) (fun j => ((tailIndex m k).obj K j).len) l :=
  ((Tang.toBord m k).app (op K)).app (op ⦋l⦌) σ

/-- The intervals of the bordisms are those of the last `k` directions. -/
theorem intervals (σ : TangSimplex 0 m k (fun i => (K i).len) l) (j : Fin k) :
    (tuple σ).1.1 j = σ.I (Fin.natAdd m j) :=
  rfl

/-- Every point of a tangle, squashed, lies under some entry. -/
theorem mem_support (σ : TangSimplex 0 m k (fun i => (K i).len) l)
    {x : Total 0 (m + k) l} (hx : x ∈ σ.M) :
    ∃ β, (squashTotal x).toInf ∈ GraphInf.support _ _ ((tuple σ).1.2 β) := by
  obtain ⟨c, hc, -⟩ := σ.existsUnique_piece hx
  refine ⟨DeltaN.cellEquiv _ c, _, σ.mem_graphInf_framedPiece.2 ⟨⟨x, hx⟩, 0, ?_, ?_, rfl⟩, ?_⟩
  · exact (congrArg (fun d => x ∈ σ.piece d)
      ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm_apply_apply c)).mpr hc
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rfl

/-- An empty tangle goes to the tuple of empty bordisms. -/
theorem tuple_empty (I : ∀ i, IntSimplex (K i).len l)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj K))) :
    (tuple (TangSimplex.empty 0 (k := fun i => (K i).len) I)).1.2 β = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨x, -⟩ := (TangSimplex.mem_graphInf_framedPiece _).1 hz
    exact x.2.elim

/-- For every tangle the manifold under the entry of a cell consists of the squashed points of the
tangle that lie strictly between the intervals of the cell. -/
theorem support_entry (σ : TangSimplex 0 m k (fun i => (K i).len) l)
    (β : Fin (DeltaN.numCells ((headIndex m k).obj K))) (p : TotalInf k l) :
    p ∈ GraphInf.support _ _ ((tuple σ).1.2 β) ↔ ∃ x ∈ σ.M,
      (∀ i : Fin m, (σ.I (Fin.castAdd k i)).InGap
        ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β i) x.2.2 (x.2.1 (Fin.castAdd k i))) ∧
      p = (squashTotal x).toInf := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, u, hx, -, rfl⟩ := σ.mem_graphInf_framedPiece.1 hz
    exact ⟨x.1, x.2, hx.2, rfl⟩
  · rintro ⟨x, hx, hg, rfl⟩
    refine ⟨_, σ.mem_graphInf_framedPiece.2 ⟨⟨x, hx⟩, 0, ⟨hx, hg⟩, ?_, rfl⟩, rfl⟩
    rw [map_zero]
    exact Submodule.zero_mem _

/-- The point of the line with the framing that makes half a turn goes to bordisms in which the
standard tangent vector has a negative frame; with the constant framing it is positive. -/
theorem tuple_turnedPoint {K : Fin (1 + 1) → SimplexCategory} {l : ℕ} :
    ∃ σ : TangSimplex 0 1 1 (fun i => (K i).len) l,
      σ.M = (TangSimplex.point 0 1 1 (fun i => (K i).len) l).M ∧ ∃ a : ℝ, 0 < a ∧
        ∀ β, ∀ z ∈ (tuple (m := 1) (k := 1) σ).1.2 β, z.2.snd 0 = -a * z.1.2.2 0 := by
  obtain ⟨a, ha, h⟩ := TangSimplex.exists_tangentFrame_turnedPoint (K := K) (l := l)
  refine ⟨TangSimplex.turnedPoint _ l, rfl, a, ha, fun β z hz => ?_⟩
  obtain ⟨x, u, -, hu, rfl⟩ := (TangSimplex.mem_graphInf_framedPiece _).1 hz
  have hu1 : u.1 = 0 := funext fun i => by
    have := (TangSimplex.mem_verticalSpace_point (m := 1) (k := 1) x.2 _).1 hu i
    rw [unsquashVec_castAdd] at this
    exact (mul_eq_zero.1 this).resolve_left (deriv_unsquash_ne_zero (squash_sq_lt_one _))
  have hvec : unsquashVec (squashTotal x.1).1 u =
      u.2 0 • ((0, Pi.single 1 1) : (Fin 0 → ℝ) × (Fin (1 + 1) → ℝ)) := by
    refine Prod.ext (Subsingleton.elim _ _) (funext fun j => ?_)
    induction j using Fin.addCases with
    | left i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [unsquashVec_castAdd, hu1]
      simp
    | right i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [unsquashVec_natAdd]
      simp
  change (TangSimplex.turnedPoint _ l).tangentFrame (m := 1) (k := 1) x
    (unsquashVec (squashTotal x.1).1 u) 0 = -a * u.2 0
  rw [hvec, map_smul, PiLp.smul_apply, h x, smul_eq_mul]
  ring

/-- The transport along the constant path of the framed point reads off the last coordinates. -/
theorem tangentFrame_point (x : (TangSimplex.point 0 m k (fun i => (K i).len) l).M)
    (v : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) (j : Fin k) :
    (TangSimplex.point 0 m k (fun i => (K i).len) l).tangentFrame x v j =
      v.2 (Fin.natAdd m j) :=
  TangSimplex.tangentFrame_point x v j

/-- The vertical tangent vectors of the framed point are those along `0 × ℝ^k`. -/
theorem mem_verticalSpace_point {x : Total 0 (m + k) l}
    (hx : x ∈ (TangSimplex.point 0 m k (fun i => (K i).len) l).M)
    (u : (Fin 0 → ℝ) × (Fin (m + k) → ℝ)) :
    u ∈ verticalSpace (TangSimplex.point 0 m k (fun i => (K i).len) l).M x ↔
      ∀ i : Fin m, u.2 (Fin.castAdd k i) = 0 :=
  TangSimplex.mem_verticalSpace_point hx u

/-- The framed point: the entry of a cell is `0` times the box of the last `k` directions, with
the standard framing `w ↦ w`, when all the coordinates of the cell are `0`, and empty otherwise.
The gap number `0` is the one around `0`. -/
theorem tuple_point (β : Fin (DeltaN.numCells ((headIndex m k).obj K)))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l) :
    z ∈ (tuple (TangSimplex.point 0 m k (fun i => (K i).len) l)).1.2 β ↔
      (∀ i, ((DeltaN.cellEquiv ((headIndex m k).obj K)).symm β i).val = 0) ∧
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily (fun j : Fin k => standardIntervals (K (Fin.natAdd m j)).len l) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) :=
  Tang.mem_toBord_point β z

/-- The generating point of `Tang 0 m k` goes to one nonempty bordism with the standard
framing. -/
theorem tuple_tangPoint
    (β : Fin (DeltaN.numCells ((headIndex m k).obj (cellIndex (m + k) m))))
    (z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0) :
    z ∈ (tuple (K := cellIndex (m + k) m) (Tang.point 0 m k)).1.2 β ↔
      z.1.1.1 = 0 ∧
      z.1.1.2 ∈ boxFamily
        (fun j : Fin k => standardIntervals (cellIndex (m + k) m (Fin.natAdd m j)).len 0) ∧
      z.1.2.1 = 0 ∧
      z.2 = TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 z.1.2.2) :=
  Tang.mem_toBord_tangPoint β z

/-- The map commutes with stabilisation. -/
theorem stabilisation_compatible (m k : ℕ) :
    Tang.stabilisationDelooped m k ≫ Functor.whiskerLeft (insertIndex m k).op (Tang.toBord (m + 1) k) =
      Tang.toBord m k ≫
        eqToHom (insertIndex_comp_underlyingEm m (PBordFrGamma k k)).symm :=
  Tang.stabilisation_comp_toBord m k

/-- **A tangle with a genuine second gap.**  The points `0` and `4` of the line, between the
intervals `[-3, -1]`, `[1, 3]`, `[5, 7]`: the entry of the first cell lies over one point, with
first coordinate `0`, and that of the second over one point, with first coordinate `4 / √17`, the
squashed image of `4`. -/
theorem support_twoGaps (c : ∀ i, Fin (oneIndex 2 (Fin.castAdd 0 i)).len) :
    ∃ p : TotalInf 0 0,
      GraphInf.support _ _ ((tuple (K := oneIndex 2) twoGaps).1.2 (DeltaN.cellEquiv _ c)) = {p} ∧
        p.1 0 = if (c 0).val = 0 then 0 else 4 / √17 := by
  have hc : (c 0 : ℕ) = 0 ∨ (c 0 : ℕ) = 1 := by
    have : (c 0 : ℕ) < 2 := (c 0).2
    omega
  let x₀ : Total 0 (1 + 0) 0 :=
    ((0 : Fin 0 → ℝ), (fun _ : Fin (1 + 0) => 4 * ((c 0 : ℕ) : ℝ)), ExtSimplex.vertex 0)
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s => Subsingleton.elim _ _
  have hpiece : twoGaps.piece c = {x₀} :=
    Eq.trans (Set.ext fun x => (⟨fun h => ⟨h, hs _⟩, fun h => h.1⟩ :
      x ∈ twoGaps.piece c ↔ x ∈ {x | x ∈ twoGaps.piece c ∧ x.2.2 = ExtSimplex.vertex 0})) (twoGaps_piece c)
  refine ⟨(squashTotal x₀).toInf, ?_, ?_⟩
  · have e : (DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2))).symm
        (DeltaN.cellEquiv ((headIndex 1 0).obj (oneIndex 2)) c) = c := Equiv.symm_apply_apply _ _
    ext p
    refine (support_entry (K := oneIndex 2) twoGaps _ p).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, hg, rfl⟩
      have h : x ∈ twoGaps.piece c :=
        (congrArg (fun d => x ∈ twoGaps.piece d) e).mp ⟨hx, hg⟩
      rw [hpiece] at h
      exact congrArg (fun y => (squashTotal y).toInf) (Set.mem_singleton_iff.1 h)
    · intro hp
      have h : x₀ ∈ twoGaps.piece c := hpiece.symm ▸ Set.mem_singleton x₀
      have h' := (congrArg (fun d => x₀ ∈ twoGaps.piece d) e).mpr h
      exact ⟨x₀, h'.1, h'.2, hp⟩
  · rcases hc with h | h <;>
      norm_num [Total.toInf, extendZero, squashTotal, squash, x₀, h]

/-- The unit vector at angle `π t` in the plane. -/
noncomputable def dir (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)]

/-- The orthogonal projection onto the line at angle `π t`. -/
noncomputable def halfTurn (t : unitInterval) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ℝ ∙ dir t).starProjection

/-- The unit vectors have norm one. -/
theorem norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [dir]

/-- A projection onto a line sends a unit vector to the cosine of the angle times the direction. -/
theorem halfTurn_dir (s : unitInterval) (t : ℝ) :
    halfTurn s (dir t) = Real.cos (Real.pi * (s - t)) • dir s := by
  rw [halfTurn, Submodule.starProjection_unit_singleton ℝ (norm_dir _)]
  congr 1
  rw [mul_sub, Real.cos_sub]
  simp [dir, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Half a turn of a line transports a vector to a negative multiple of itself, though the first
and the last line agree. -/
theorem transport_halfTurn :
    halfTurn 0 = halfTurn 1 ∧
      ∃ a : ℝ, 0 < a ∧ ProjectionPath.transport halfTurn (dir 0) = -(a • dir 0) := by
  have hd : Continuous fun t : ℝ => dir t :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hP : ∀ t, IsIdempotentElem (halfTurn t) := fun t =>
    Submodule.isIdempotentElem_starProjection _
  have heq : ∀ (t : unitInterval) (v : EuclideanSpace ℝ (Fin 2)),
      halfTurn t v = inner ℝ (dir (t : ℝ)) v • dir (t : ℝ) := fun t v =>
    Submodule.starProjection_unit_singleton ℝ (norm_dir _) v
  have hγ : Continuous halfTurn := continuous_clm_apply.2 fun v => by
    simp only [heq]
    exact ((hd.comp continuous_subtype_val).inner (𝕜 := ℝ) continuous_const).smul
      (hd.comp continuous_subtype_val)
  have h1 : dir 1 = -dir 0 := by
    ext i
    fin_cases i <;> simp [dir]
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · rw [heq, heq]
    simp [h1]
  set g := ProjectionPath.gap halfTurn with hg
  have hpos : 0 < g := ProjectionPath.gap_pos hγ
  have hgap : g ≤ 1 / 2 := by
    by_contra hlt
    let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 := ProjectionPath.norm_sub_lt_one hγ (s := 0) (t := h)
      (by simp [h]; linarith)
    have h3 : (halfTurn 0 - halfTurn h) (dir (0 : ℝ)) = dir 0 := by
      rw [sub_apply, halfTurn_dir, halfTurn_dir]
      simp [h, show Real.pi * (2 : ℝ)⁻¹ = Real.pi / 2 from by ring]
    have h4 := (halfTurn 0 - halfTurn h).le_opNorm (dir (0 : ℝ))
    rw [h3, norm_dir, mul_one] at h4
    linarith
  have key : ∀ i, ∃ a : ℝ, 0 < a ∧ ProjectionPath.step halfTurn i (dir 0) =
      a • dir (ProjectionPath.time (g / 2) i) := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      rw [ProjectionPath.time_zero]
      simp [ProjectionPath.step, halfTurn_dir]
    | succ i ih =>
      obtain ⟨a, ha, he⟩ := ih
      refine ⟨a * Real.cos (Real.pi * ((ProjectionPath.time (g / 2) (i + 1) : ℝ) -
        ProjectionPath.time (g / 2) i)), mul_pos ha (Real.cos_pos_of_mem_Ioo ?_), ?_⟩
      · have h : |(ProjectionPath.time (g / 2) (i + 1) : ℝ) - ProjectionPath.time (g / 2) i| ≤
            1 / 4 := by
          refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans ?_
          push_cast
          rw [abs_le]
          constructor <;> linarith
        rw [abs_le] at h
        constructor <;> nlinarith [Real.pi_pos]
      · change halfTurn _ (ProjectionPath.step halfTurn i (dir 0)) = _
        rw [he, map_smul, halfTurn_dir, smul_smul]
  obtain ⟨a, ha, he⟩ := key ⌈2 / g⌉₊
  refine ⟨a, ha, ?_⟩
  have htime : ProjectionPath.time (g / 2) ⌈2 / g⌉₊ = 1 := ProjectionPath.time_eq_one (by
    have := (div_le_iff₀ hpos).1 (Nat.le_ceil (2 / g))
    linarith)
  rw [ProjectionPath.transport, ← hg, he, htime]
  simp [h1]

end ToBordSanity

end HigherTangle
