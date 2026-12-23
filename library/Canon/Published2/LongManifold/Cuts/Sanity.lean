import Canon.CobordismProgram.StructuredFamily.Sanity
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Links2.LongManifold.FramedLine
import Canon.Lemmas.Links3.Bordism.LongCutChain
import Canon.Published2.LongManifold.Cuts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tests for long manifolds with cuts

The line can be cut at every height and is straight there. The parabola `t = u ^ 2` can be cut at
the heights other than `0` and is not straight at those that it attains. Families with `p + 1` cuts
are the chains in the poset of families with one cut, and the families of objects of the cobordism
category are families with one cut. A family of curves that bend shows the pullback to the vertices.
-/

namespace Published2.LongManifold.CutsSanity

open Bundle CobordismProgram HigherBord StructuredFamilySanity
open scoped ContDiff Manifold

noncomputable section

variable {l : ℕ}

/-- The framed line `{0} × ℝ`, for all parameters. -/
def line (l : ℕ) : Set (GraphInf (Fin 1 → ℝ) (R 1) 1 l) :=
  euclideanGraph l (LinearEquiv.refl ℝ (Fin 1 → ℝ))

/-- The parabola `t = u ^ 2` in the plane, for all parameters, with the framing by `du`. -/
def cup : Set (GraphInf (Fin 1 → ℝ) (R 1) 1 1) :=
  {z | ∃ u v : ℝ, z.1.1.1 = extendZero 1 (fun _ => u) ∧ graphTime z = u ^ 2 ∧
    z.1.2.1 = extendZero 1 (fun _ => v) ∧ z.1.2.2 0 = 2 * u * v ∧ z.2 = pt fun _ => v}

/-- A vector is tangent to the parabola when `dt = 2 u du`. -/
theorem mem_verticalSpace_turning {x : Total 1 1 1} (hx : x ∈ levelSet turning)
    (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace (levelSet turning) x ↔ v.2 0 = 2 * x.1 0 * v.1 0 := by
  have hloc : IsLocalEquation (Total.toAmbient '' levelSet turning) x.toAmbient
      (levelEquation turning) :=
    isLocalEquation_levelSet contDiff_turning _
      ⟨(0, (fun _ => 1), 0), by simp, by rw [fderiv_turning]; simp [coordU, StructuredFamilySanity.coordT]⟩
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker hloc ⟨x, hx, rfl⟩, LinearMap.mem_ker]
  change fderiv ℝ (levelEquation turning) x.toAmbient ((v.1, v.2, 0) : Ambient 1 1 1) = 0 ↔ _
  rw [fderiv_levelEquation contDiff_turning, fderiv_turning]
  constructor
  · intro h
    have := congrFun h 1
    simp [coordU, StructuredFamilySanity.coordT, Total.toAmbient] at this
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [coordU, StructuredFamilySanity.coordT, Total.toAmbient, h]

/-- The framed parabola is a family of long manifolds. -/
theorem isStructuredFamily_cup : IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ cup := by
  have hset : {x : Total 1 1 1 | x.2.1 0 = x.1 0 ^ 2} = levelSet turning := by
    ext x
    exact sub_eq_zero.symm
  have hM := isFamily_turning
  rw [hset] at hM
  refine .of_isFamily (M := levelSet turning) (f := fun q => pt q.1.2.1) hM ⟨?_, fun x => ?_⟩ ?_
  · exact (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  · let U : verticalSpace (levelSet turning) x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v => v.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(w, fun _ => 2 * x.1.1 0 * w 0),
          (mem_verticalSpace_turning x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (funext fun i => Subsingleton.elim 0 i ▸
          ((mem_verticalSpace_turning x.2 _).1 v.2).symm))
        right_inv := fun _ => rfl }
    exact ⟨PUnit.unit, U, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      have h1 : q.1.1.2.1 0 = q.1.1.1 0 ^ 2 := sub_eq_zero.1 q.2.1
      refine ⟨q.1.1.1 0, q.1.2.1 0, ?_, h1, ?_, (mem_verticalSpace_turning q.2.1 _).1 q.2.2, ?_⟩
      · exact congrArg (extendZero 1) (funext fun i => by rw [Subsingleton.elim i 0])
      · exact congrArg (extendZero 1) (funext fun i => by rw [Subsingleton.elim i 0])
      · exact congrArg pt (funext fun i => by rw [Subsingleton.elim i 0])
    · rintro ⟨u, v, h1, h2, h3, h4, h5⟩
      have hx : (((fun _ => u), z.1.1.2) : Total 1 1 1) ∈ levelSet turning := sub_eq_zero.2 h2
      refine ⟨⟨(((fun _ => u), z.1.1.2), ((fun _ => v), z.1.2.2)), hx,
        (mem_verticalSpace_turning hx _).2 h4⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h3.symm rfl)) h5.symm

/-- A manifold all of whose tangent vectors at the time `0` are horizontal is not transverse to the
time `0`. -/
theorem not_isTransverseAt_horizontal :
    ¬ IsTransverseAt {z : GraphInf ℝ (Trivial Unit ℝ) 1 0 | graphTime z = 0 ∧ z.1.2.2 0 = 0} 0 := by
  intro h
  obtain ⟨w, hw, -, hw0⟩ := h (((0, 0, ExtSimplex.vertex 0), (0, 0)), ⟨(), 0⟩) ⟨rfl, rfl⟩ rfl
  exact hw0 hw.2

/-- A level set of the time is not cylindrical at its time. -/
theorem not_isCylindricalAt_level :
    ¬ IsCylindricalAt {z : GraphInf ℝ (Trivial Unit ℝ) 1 0 | graphTime z = 0} 0 := by
  rintro ⟨ε, -, hpos, h⟩
  have hε := hpos (ExtSimplex.vertex 0)
  have h1 := h (((0, 0, ExtSimplex.vertex 0), (0, 0)), ⟨(), 0⟩) rfl
    (by simpa [graphTime, graphParam] using hε) (ε (ExtSimplex.vertex 0) / 2) (by
      simp only [graphTime, graphParam, Pi.zero_apply, zero_add, sub_zero]
      rw [abs_of_pos] <;> linarith)
  have h2 : (0 : ℝ) + ε (ExtSimplex.vertex 0) / 2 = 0 := h1
  linarith

/-- The line is transverse to every function of the parameter. -/
theorem isTransverseAt_line (a : ExtSimplex l → ℝ) : IsTransverseAt (line l) a := fun z hz _ =>
  ⟨((z.1.1, (0, fun _ => 1)), pt fun _ => 1), ⟨hz.1, rfl, rfl⟩, rfl, one_ne_zero⟩

/-- The parabola turns at the height `0`: it is transverse to the functions without zeros, in
particular to the negative ones, which are not attained. A function with one zero is excluded,
although its graph may cross the critical values of the family. -/
theorem isTransverseAt_cup_iff (a : ExtSimplex 1 → ℝ) :
    IsTransverseAt cup a ↔ ∀ s, a s ≠ 0 := by
  constructor
  · intro h s hs
    obtain ⟨w, ⟨u, v, h1, -, -, h4, -⟩, hw, hw0⟩ := h
      (((extendZero 1 fun _ => 0, (fun _ => 0), s), (extendZero 1 fun _ => 0, fun _ => 0)),
        pt fun _ => 0) ⟨0, 0, rfl, by simp [graphTime], rfl, by simp, rfl⟩ hs.symm
    have hu : u = 0 := by
      have : extendZero 1 (fun _ => u) = extendZero 1 fun _ => 0 :=
        h1.symm.trans (congrArg Prod.fst hw)
      exact congrFun (extendZero_injective 1 this) 0
    exact hw0 (by rw [h4, hu]; simp)
  · rintro h z ⟨u, v, h1, h2, h3, h4, h5⟩ hz
    have hu : u ≠ 0 := fun h0 => h (graphParam z) (by rw [← hz, h2, h0]; simp)
    exact ⟨((z.1.1, (extendZero 1 fun _ => 1, fun _ => 2 * u * 1)), pt fun _ => 1),
      ⟨u, 1, h1, h2, rfl, rfl, rfl⟩, rfl, by simpa using hu⟩

/-- Transversality is asked of each member: the height of the moving level `a(s) = s₁` is a
critical value of the member over the first vertex. -/
theorem not_isTransverseAt_cup_moving : ¬ IsTransverseAt cup fun s => s.1 1 := fun h =>
  (isTransverseAt_cup_iff _).1 h (ExtSimplex.vertex 0) (by simp [ExtSimplex.vertex])

/-- The line is a product near every function of the parameter. -/
theorem isCylindricalAt_line (a : ExtSimplex l → ℝ) : IsCylindricalAt (line l) a :=
  ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun _ hz _ _ _ => hz⟩

/-- The parabola is a product near no height that it attains, and near each family of heights
below it, where it is empty. -/
theorem isCylindricalAt_cup_iff {a : ExtSimplex 1 → ℝ} (ha : Continuous a) :
    IsCylindricalAt cup a ↔ ∀ s, a s < 0 := by
  constructor
  · rintro ⟨ε, -, hpos, h⟩ s
    by_contra! hs
    let u := √(a s)
    have hu : u ^ 2 = a s := Real.sq_sqrt hs
    have hmem : (((extendZero 1 fun _ => u, (fun _ => u ^ 2), s),
        (extendZero 1 fun _ => 0, fun _ => 0)), pt fun _ => 0) ∈ cup :=
      ⟨u, 0, rfl, rfl, rfl, by simp, rfl⟩
    obtain ⟨u', v', h1, h2, -⟩ := h _ hmem (by simpa [graphTime, graphParam, hu] using hpos s)
      (ε s / 2) (by
        have := hpos s
        simp only [graphTime, graphParam, hu, add_sub_cancel_left]
        rw [abs_of_pos] <;> linarith)
    have h1' : extendZero 1 (fun _ => u) = extendZero 1 fun _ => u' := h1
    have hu' : u = u' := congrFun (extendZero_injective 1 h1') 0
    have h3 : u ^ 2 + ε s / 2 = u' ^ 2 := h2
    rw [hu'] at h3
    linarith [hpos s]
  · refine fun h => ⟨fun s => -a s, ha.neg, fun s => neg_pos.2 (h s), ?_⟩
    rintro z ⟨u, v, -, h2, -⟩ hz
    have := (abs_lt.1 hz).2
    nlinarith [sq_nonneg u]

/-- A constant function of the parameter is smooth. -/
theorem isSmooth_const (c : ℝ) : ExtSimplex.IsSmooth fun _ : ExtSimplex l => c :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The line cut at increasing constant heights. -/
def lineCuts {p : ℕ} (l : ℕ) (c : Fin (p + 1) → ℝ) (hc : Monotone c) :
    LongCuts (Fin 1 → ℝ) (R 1) 1 p l where
  graph := line l
  isFamily := isStructuredFamily_euclidean _
  cut i _ := c i
  isSmooth_cut i := isSmooth_const (c i)
  monotone_cut _ _ h _ := hc h
  isOpen_cut_eq _ _ := isOpen_const
  isTransverseAt _ := isTransverseAt_line _

/-- The parabola cut at the heights `1` and `2`. -/
def cupCuts : LongCuts (Fin 1 → ℝ) (R 1) 1 1 1 where
  graph := cup
  isFamily := isStructuredFamily_cup
  cut i _ := ![1, 2] i
  isSmooth_cut _ := isSmooth_const _
  monotone_cut := by
    intro i j h s
    fin_cases i <;> fin_cases j <;> simp_all
  isOpen_cut_eq _ _ := isOpen_const
  isTransverseAt i := (isTransverseAt_cup_iff _).2 fun s => by fin_cases i <;> simp

/-- The cuts are regular values: the parabola has no cut at the height `0`. -/
theorem not_exists_cut_cup_zero :
    ¬ ∃ W : LongCuts (Fin 1 → ℝ) (R 1) 1 0 1, W.graph = cup ∧ W.cut 0 = 0 := by
  rintro ⟨W, hW, h0⟩
  have h := W.isTransverseAt 0
  rw [hW, h0] at h
  exact (isTransverseAt_cup_iff _).1 h (ExtSimplex.vertex 0) rfl

/-- Two cuts do not touch at a single parameter. -/
theorem not_exists_touching :
    ¬ ∃ W : LongCuts ℝ (Trivial Unit ℝ) 1 1 1, W.cut 0 = 0 ∧ W.cut 1 = fun s => s.1 1 ^ 2 := by
  rintro ⟨W, h0, h1⟩
  rcases W.cut_eq_or_lt (zero_le_one : (0 : Fin 2) ≤ 1) with h | h
  · have := congrFun h (ExtSimplex.vertex 1)
    simp [h0, h1, ExtSimplex.vertex] at this
  · have := h (ExtSimplex.vertex 0)
    simp [h0, h1, ExtSimplex.vertex] at this

/-- The cuts are in order. -/
theorem not_exists_decreasing :
    ¬ ∃ W : LongCuts (Fin 1 → ℝ) (R 1) 1 1 0, W.cut 0 = 1 ∧ W.cut 1 = 0 := by
  rintro ⟨W, h0, h1⟩
  have := W.monotone_cut (zero_le_one : (0 : Fin 2) ≤ 1) (ExtSimplex.vertex 0)
  rw [h0, h1] at this
  exact absurd this (not_le.2 one_pos)

/-- Below each continuous positive function of the parameter there is a smooth one. -/
theorem exists_isSmooth_lt {ε : ExtSimplex l → ℝ} (hε : Continuous ε) (hpos : ∀ s, 0 < ε s) :
    ∃ δ : ExtSimplex l → ℝ, ExtSimplex.IsSmooth δ ∧ ∀ s, 0 < δ s ∧ δ s < ε s := by
  let r : (Fin (l + 1) → ℝ) → ExtSimplex l := fun x =>
    ⟨fun i => x i + (1 - ∑ j, x j) / (l + 1), by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
      field_simp
      ring⟩
  have hr : Continuous r := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (I := 𝓘(ℝ, Fin (l + 1) → ℝ)) (t := fun x => Set.Ioo 0 (ε (r x))) (fun _ => convex_Ioo _ _)
    fun x => ⟨ε (r x) / 2, by
      filter_upwards [((hε.comp hr).tendsto x).eventually (lt_mem_nhds (half_lt_self (hpos (r x))))]
        with y hy using ⟨half_pos (hpos _), hy⟩⟩
  refine ⟨fun s => g s.1, ⟨g, g.contMDiff.contDiff, fun _ => rfl⟩, fun s => ?_⟩
  have hs : r s.1 = s := Subtype.ext (funext fun i => by
    change s.1 i + (1 - ∑ j, s.1 j) / (l + 1) = s.1 i
    rw [s.2]
    simp)
  simpa [hs] using hg s.1

/-- The structure of a straight family is constant near the cuts, and the family is a product near
each of them: the line with a framing that grows from the time `0` on, cut at the times `-1` and
`1`, is cylindrical at the first cut and not straight. -/
theorem exists_isCylindricalAt_not_isStraight :
    ∃ W : LongCuts ℝ (Trivial Unit ℝ) 1 1 0, IsCylindricalAt W.graph (W.cut 0) ∧ ¬ W.IsStraight := by
  let u : ℝ → ℝ := fun t => 1 + max 0 t
  have hu : ∀ t, 1 ≤ u t := fun t => by simp [u]
  refine ⟨⟨framedLine 0 0 u, isStructuredFamily_framedLine (0 : Fin 0 → ℝ) (by fun_prop)
    fun t => (zero_lt_one.trans_le (hu t)).ne', fun i _ => ![-1, 1] i, fun i => isSmooth_const _,
    ?_, fun _ _ => isOpen_const, fun i z hz _ => ?_⟩, ?_, fun h => ?_⟩
  · intro i j h s
    fin_cases i <;> fin_cases j <;> simp_all
  · exact ⟨((z.1.1, (0, fun _ => 1)), ⟨(), u (graphTime z) * 1⟩), ⟨hz.1, rfl, rfl⟩, rfl, one_ne_zero⟩
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z hz h1 c hc => ⟨hz.1, hz.2.1, ?_⟩⟩
    have h2 : graphTime z < 0 := by
      have := (abs_lt.1 h1).2
      change graphTime z - -1 < 1 at this
      linarith
    have h3 : graphTime z + c < 0 := by
      have := (abs_lt.1 hc).2
      change graphTime z + c - -1 < 1 at this
      linarith
    have h4 : u (graphTime z + c) = u (graphTime z) := by
      simp [u, max_eq_left h2.le, max_eq_left h3.le]
    change z.2 = ⟨(), u (graphTime z + c) * z.1.2.2 0⟩
    rw [h4]
    exact hz.2.2
  · obtain ⟨ε, -, hpos, h⟩ := h 1
    have hε := hpos (ExtSimplex.vertex 0)
    have h1 := h (((extendZero 0 0, fun _ => 1, ExtSimplex.vertex 0), (0, fun _ => 1)), ⟨(), u 1 * 1⟩)
      ⟨rfl, rfl, rfl⟩ (by simpa [graphTime, graphParam] using hε) (ε (ExtSimplex.vertex 0) / 2) (by
        change |1 + _ - (1 : ℝ)| < ε (ExtSimplex.vertex 0)
        rw [add_sub_cancel_left, abs_of_pos] <;> linarith)
    have h2 : u 1 * 1 = u (1 + ε (ExtSimplex.vertex 0) / 2) * 1 :=
      congrArg (fun e : TotalSpace ℝ (Trivial Unit ℝ) => e.2) h1.2.2
    have h3 : (0 : ℝ) ≤ 1 + ε (ExtSimplex.vertex 0) / 2 := by linarith
    simp only [u, mul_one, max_eq_right h3, max_eq_right zero_le_one] at h2
    linarith

/-- The parabola with its cuts is not straight, the line with its cuts is. -/
theorem isStraight_lineCuts {p : ℕ} (c : Fin (p + 1) → ℝ) (hc : Monotone c) :
    (lineCuts l c hc).IsStraight ∧ ¬ cupCuts.IsStraight :=
  ⟨fun _ => isCylindricalAt_line _, fun h => absurd
    ((isCylindricalAt_cup_iff continuous_const).1 (h 0) (ExtSimplex.vertex 0))
    (not_lt.2 zero_le_one)⟩

section General

variable {X : Type} {F : Type} {E : X → Type} {G : Set (GraphInf F E 1 l)} {a : ExtSimplex l → ℝ}

/-- The source's form of the condition: near the times `a` the family is a product with a line. -/
theorem isCylindricalAt_iff_exists_product :
    IsCylindricalAt G a ↔ ∃ C : Set (GraphInf F E 1 l), (∀ c, ∀ z ∈ C, graphTranslate c z ∈ C) ∧
      ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
        ∀ z, |graphTime z - a (graphParam z)| < ε (graphParam z) → (z ∈ G ↔ z ∈ C) := by
  have hadd : ∀ (b c : ℝ) (z : GraphInf F E 1 l),
      graphTranslate b (graphTranslate c z) = graphTranslate (c + b) z := fun b c z => by
    simp [graphTranslate, add_assoc]
  have hzero : ∀ z : GraphInf F E 1 l, graphTranslate 0 z = z := fun z => by
    simp [graphTranslate]
  constructor
  · rintro ⟨ε, hε, hpos, h⟩
    refine ⟨{z | graphTranslate (a (graphParam z) - graphTime z) z ∈ G}, fun c z hz => ?_,
      ε, hε, hpos, fun z hz => ⟨fun hzG => h z hzG hz _ (by simpa using hpos _), fun hzC => ?_⟩⟩
    · change graphTranslate (a (graphParam z) - (graphTime z + c)) (graphTranslate c z) ∈ G
      rw [hadd, show c + (a (graphParam z) - (graphTime z + c)) = a (graphParam z) - graphTime z
        by ring]
      exact hz
    · have := h _ hzC (by
        change |graphTime z + (a (graphParam z) - graphTime z) - a (graphParam z)| < _
        simpa using hpos _) (graphTime z - a (graphParam z)) (by
        change |graphTime z + (a (graphParam z) - graphTime z) + _ - a (graphParam z)| <
          ε (graphParam z)
        simpa using hz)
      rw [hadd] at this
      convert this using 1
      rw [show a (graphParam z) - graphTime z + (graphTime z - a (graphParam z)) = 0 by ring, hzero]
  · rintro ⟨C, hC, ε, hε, hpos, h⟩
    exact ⟨ε, hε, hpos, fun z hz hza c hc => (h (graphTranslate c z) hc).2 (hC c z ((h z hza).1 hz))⟩

/-- The margin of a cylindrical family can be taken smooth. -/
theorem isCylindricalAt_iff_isSmooth :
    IsCylindricalAt G a ↔ ∃ ε : ExtSimplex l → ℝ, ExtSimplex.IsSmooth ε ∧ (∀ s, 0 < ε s) ∧
      ∀ z ∈ G, |graphTime z - a (graphParam z)| < ε (graphParam z) →
        ∀ c : ℝ, |graphTime z + c - a (graphParam z)| < ε (graphParam z) →
          graphTranslate c z ∈ G := by
  constructor
  · rintro ⟨ε, hε, hpos, h⟩
    obtain ⟨δ, hδ, hδε⟩ := exists_isSmooth_lt hε hpos
    exact ⟨δ, hδ, fun s => (hδε s).1, fun z hz hza c hc =>
      h z hz (hza.trans (hδε _).2) c (hc.trans (hδε _).2)⟩
  · rintro ⟨ε, ⟨g, hg, hgε⟩, h⟩
    exact ⟨ε, (hg.continuous.comp continuous_subtype_val).congr hgε, h⟩

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {d p : ℕ}

/-- The order of the source's sheaf of posets: the same manifolds, with the first cut before the
second one and equal to it on an open set of parameters. -/
def Precedes (V W : LongCuts F E d 0 l) : Prop :=
  V.graph = W.graph ∧ V.cut 0 ≤ W.cut 0 ∧ IsOpen ((W.cut 0 - V.cut 0) ⁻¹' {0})

/-- Families with `p + 1` cuts are the chains of `p + 1` elements in the poset of families with one
cut, the `p`-simplices of its nerve. -/
theorem exists_reindex_iff (c : Fin (p + 1) → LongCuts F E d 0 l) :
    (∃! W : LongCuts F E d p l, ∀ i, W.reindex (OrderHom.const _ i) = c i) ↔
      ∀ i j, i ≤ j → Precedes (c i) (c j) := by
  have heq : ∀ a b : ExtSimplex l → ℝ, {s | a s = b s} = (a - b) ⁻¹' {0} := fun a b =>
    Set.ext fun s => sub_eq_zero.symm
  constructor
  · rintro ⟨W, hW, -⟩ i j hij
    rw [← hW i, ← hW j]
    exact ⟨rfl, W.monotone_cut hij, heq (W.cut j) (W.cut i) ▸ W.isOpen_cut_eq j i⟩
  · intro h
    refine ⟨⟨(c 0).graph, (c 0).isFamily, fun i => (c i).cut 0, fun i => (c i).isSmooth_cut 0,
      fun i j hij => (h i j hij).2.1, fun i j => ?_, fun i => ?_⟩, fun i => ?_, fun W hW => ?_⟩
    · rcases le_total i j with hij | hij
      · simp only [eq_comm (a := (c i).cut 0 _)]
        exact (heq _ _).symm ▸ (h i j hij).2.2
      · exact (heq _ _).symm ▸ (h j i hij).2.2
    · exact (h 0 i (Fin.zero_le i)).1 ▸ (c i).isTransverseAt 0
    · exact LongCuts.ext (h 0 i (Fin.zero_le i)).1 (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
    · exact LongCuts.ext (congrArg LongCuts.graph (hW 0) :)
        (funext fun i => congrFun (congrArg LongCuts.cut (hW i)) 0)

/-- The manifolds of an object of the cobordism category, times the line, are transverse to each
function of the parameter. -/
theorem isTransverseAt_cylinder (A : CobObj F E d l) (a : ExtSimplex l → ℝ) :
    IsTransverseAt A.cylinder a := by
  intro z hz _
  obtain ⟨U, -, hs, r, M, f, -, -, hG⟩ := A.isFamily (graphParam z)
  obtain ⟨q, rfl⟩ := hG.ge ⟨hz, hs⟩
  have hv : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace M q.1.1 := by
    have hγ : HasDerivAt (fun t : ℝ => q.1.1.toAmbient +
        t • ((0, (fun _ => 1), 0) : Ambient r 1 l)) (0, (fun _ => 1), 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0, (fun _ => 1), 0) : Ambient r 1 l)).const_add q.1.1.toAmbient
    refine mem_tangentSpace_of_hasDerivAt hγ (by simp) (.of_forall fun t => ?_)
    obtain ⟨q', hq'⟩ := hG.ge ⟨A.translate_mem t _ hz, hs⟩
    have h1 : q'.1.1.toInf = (extendZero r q.1.1.1, (fun i => q.1.1.2.1 i + t), q.1.1.2.2) :=
      congrArg (fun y => y.1.1) hq'
    have h2 : q'.1.1 = (q.1.1.1, (fun i => q.1.1.2.1 i + t), q.1.1.2.2) :=
      Total.toInf_injective h1
    exact ⟨_, h2 ▸ q'.2.1, by ext <;> simp [Total.toAmbient]⟩
  exact ⟨_, (hG.le ⟨⟨(q.1.1, (0, fun _ => 1)), q.2.1, hv⟩, rfl⟩).1, rfl, one_ne_zero⟩

/-- Each family of objects of the cobordism category is a straight family of long manifolds with
one cut. -/
theorem exists_isStraight_cylinder (A : CobObj F E d l) :
    ∃ W : LongCuts F E d 0 l, W.graph = A.cylinder ∧ W.cut 0 = A.time ∧ W.IsStraight :=
  ⟨⟨A.cylinder, A.isFamily, fun _ => A.time, fun _ => A.isSmooth_time, fun _ _ _ => le_rfl,
    fun _ _ => by simp, fun _ => isTransverseAt_cylinder A _⟩, rfl, rfl,
    fun _ => ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z hz _ c _ =>
      A.translate_mem c z hz⟩⟩

end General

/-- The curves `u = s₁ t ^ 2`, which bend as the parameter `s` moves from the first vertex to the
second, with the framing by `dt`. -/
def bend : Set (GraphInf (Fin 1 → ℝ) (R 1) 1 1) :=
  {z | z.1.1.1 = extendZero 1 (fun _ => (graphParam z).1 1 * graphTime z ^ 2) ∧
    z.1.2.1 = extendZero 1 (fun _ => 2 * (graphParam z).1 1 * graphTime z * z.1.2.2 0) ∧
    z.2 = pt z.1.2.2}

/-- The bending curves are a family of long manifolds. -/
theorem isStructuredFamily_bend : IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ bend := by
  refine .of_isFamily (f := fun q => pt q.1.2.2) isFamily_parabola ⟨?_, fun x => ?_⟩ ?_
  · exact (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  · let U : verticalSpace (levelSet parabola) x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v => v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨((fun _ => 2 * x.1.2.2.1 1 * x.1.2.1 0 * w 0), w),
          (mem_verticalSpace_parabola x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => Subsingleton.elim 0 i ▸
          ((mem_verticalSpace_parabola x.2 _).1 v.2).symm) rfl)
        right_inv := fun _ => rfl }
    exact ⟨PUnit.unit, U, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      have h1 : q.1.1.1 0 = q.1.1.2.2.1 1 * q.1.1.2.1 0 ^ 2 := sub_eq_zero.1 q.2.1
      have h2 := (mem_verticalSpace_parabola q.2.1 _).1 q.2.2
      exact ⟨congrArg (extendZero 1) (funext fun i => by rw [Subsingleton.elim i 0, h1]; rfl),
        congrArg (extendZero 1) (funext fun i => by rw [Subsingleton.elim i 0, h2]; rfl), rfl⟩
    · rintro ⟨h1, h2, h3⟩
      let x : Total 1 1 1 := (fun _ => (graphParam z).1 1 * graphTime z ^ 2, z.1.1.2)
      have hx : x ∈ levelSet parabola := sub_self _
      refine ⟨⟨(x, (fun _ => 2 * (graphParam z).1 1 * graphTime z * z.1.2.2 0, z.1.2.2)), hx,
        (mem_verticalSpace_parabola hx _).2 rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)) h3.symm

/-- The bending curves with a cut that moves from the height `0` to the height `1`. -/
def bendCuts : LongCuts (Fin 1 → ℝ) (R 1) 1 0 1 where
  graph := bend
  isFamily := isStructuredFamily_bend
  cut _ s := s.1 1
  isSmooth_cut _ := ⟨fun x => x 1, contDiff_apply ℝ ℝ 1, fun _ => rfl⟩
  monotone_cut _ _ _ _ := le_rfl
  isOpen_cut_eq _ _ := by simp
  isTransverseAt _ z hz _ := ⟨((z.1.1, (extendZero 1 fun _ => 2 * (graphParam z).1 1 *
    graphTime z * 1, fun _ => 1)), pt fun _ => 1), ⟨hz.1, rfl, rfl⟩, rfl, one_ne_zero⟩

/-- Pullback to a vertex takes the member there: the line cut at `0` over the first vertex, and
over the second one a parabola cut at `1`. -/
theorem spatial_vertices :
    (bendCuts.spatial fun _ : Fin 1 => (0 : Fin 2)).graph = line 0 ∧
      (bendCuts.spatial fun _ : Fin 1 => (0 : Fin 2)).cut 0 = 0 ∧
      (∃ z ∈ (bendCuts.spatial fun _ : Fin 1 => (1 : Fin 2)).graph,
        graphTime z = 2 ∧ z.1.1.1 0 = 4) ∧
      (bendCuts.spatial fun _ : Fin 1 => (1 : Fin 2)).cut 0 = 1 := by
  have h0 : ∀ s : ExtSimplex 0, (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1 = 0 :=
    fun s => by simp [ExtSimplex.map, ExtSimplex.pushforward]
  have h1 : ∀ s : ExtSimplex 0, (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1 = 1 :=
    fun s => by simpa [ExtSimplex.map, ExtSimplex.pushforward] using s.2
  have hz : extendZero 1 (fun _ => (0 : ℝ)) = 0 := funext fun i => by simp [extendZero]
  refine ⟨Set.ext fun z => ?_, funext h0, ⟨(((extendZero 1 fun _ => 4, (fun _ => 2),
    ExtSimplex.vertex 0), (extendZero 1 fun _ => 0, fun _ => 0)), pt fun _ => 0), ?_, rfl, rfl⟩,
    funext h1⟩
  · have hp : (graphParam (GraphInf.map (fun _ : Fin 1 => (0 : Fin 2)) z)).1 1 = 0 := h0 _
    change (_ = extendZero 1 _ ∧ _ = extendZero 1 _ ∧ _) ↔ _ = 0 ∧ _ = 0 ∧ _
    simp only [hp, zero_mul, mul_zero, hz]
    rfl
  · have hp : (graphParam (GraphInf.map (fun _ : Fin 1 => (1 : Fin 2))
        ((((extendZero 1 fun _ => 4, (fun _ => 2), ExtSimplex.vertex 0),
          (extendZero 1 fun _ => 0, fun _ => 0)), pt fun _ => 0) :
            GraphInf (Fin 1 → ℝ) (R 1) 1 0))).1 1 = 1 := h1 _
    change _ = extendZero 1 _ ∧ _ = extendZero 1 _ ∧ _
    simp only [hp]
    exact ⟨(congrArg _ (funext fun _ => by norm_num) :
        extendZero 1 (fun _ => (4 : ℝ)) = extendZero 1 fun _ => 1 * 2 ^ 2),
      (congrArg _ (funext fun _ => by norm_num) :
        extendZero 1 (fun _ => (0 : ℝ)) = extendZero 1 fun _ => 2 * 1 * 2 * 0), rfl⟩

/-- The member of a pullback over a vertex is cut where the given member is over the image of the
vertex. -/
theorem cut_spatial_vertex (W : LongCuts ℝ (Trivial Unit ℝ) 1 0 1) (f : Fin 2 → Fin 2) (j : Fin 2) :
    (W.spatial f).cut 0 (ExtSimplex.vertex j) = W.cut 0 (ExtSimplex.vertex (f j)) :=
  congrArg (W.cut 0) (ExtSimplex.map_vertex f j)

/-- Selection of all cuts changes nothing. -/
theorem reindex_id (W : LongCuts ℝ (Trivial Unit ℝ) 1 1 0) : W.reindex OrderHom.id = W :=
  rfl

/-- Selection of cuts may omit and repeat cuts. -/
theorem reindex_cupCuts (g : Fin 3 →o Fin 2) (hg : ⇑g = ![0, 1, 1]) (s : ExtSimplex 1) :
    (fun i => (cupCuts.reindex g).cut i s) = ![1, 2, 2] := by
  funext i
  change ![1, 2] (g i) = _
  rw [hg]
  fin_cases i <;> rfl

end

/-- The chains of `p + 1` long manifolds with one cut in `ℝ^q × ℝ` are the long manifolds with
`p + 1` cuts in `ℝ^q × ℝ`; here `q` may be infinite. -/
theorem exists_equiv_chains {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] (d p l : ℕ) (q : ℕ∞) :
    ∃ e : (Fin (p + 1) →o Published.CobordismCategory.LongCut F E d q l) ≃
        {W : LongCuts F E d p l // ∀ z ∈ W.graph, ∀ i : ℕ, q ≤ i → z.1.1.1 i = 0},
      ∀ c i, (e c).1.graph = (c i).graph ∧ (e c).1.cut i = (c i).cut :=
  exists_equiv_longCuts F E d p l q

end Published2.LongManifold.CutsSanity
