/-
Tests for unicorn paths.
-/
import Canon.Lemmas.Links2.ArcGraph.TwoLoops
import Canon.Published2.ArcGraph.Sanity
import Canon.Published2.ArcGraph.UnicornPath

/-!
# Tests for unicorn paths

* In the plane without `0` and `1` the half-line from `1` to infinity and the loop at `0` about `1`
  have one unicorn arc for each choice of ends, and the unicorn path has three arcs
  (`unicornArc_ray_loop`, `isUnicornPath_ray_loop`, `mem_unicornPaths_ray_loop`).
* The loop at `0` about `1` and the loop at `1` about `0` meet twice.  For two choices of ends both
  common points determine unicorn arcs, and the path begins with the unicorn arc that has the longer
  part on the first loop; for the other two choices only one of them does (`isUnicornPath_loops`,
  `isUnicornPath_loops_neg`).
* Arcs that are not in minimal position have no unicorn path (`not_isUnicornPath_lines`).
* There is at most one unicorn path, and the path from `b` to `a` is the reversed one
  (`IsUnicornPath.unique`, `IsUnicornPath.reverse`).
* Between two classes that can be made disjoint the path has no further arc
  (`eq_of_mem_unicornPaths`).
-/

namespace Published2.ArcGraph.UnicornPathSanity

open Set Teichmuller Topology

variable {S : Type*} [TopologicalSpace S]

/-- A common point of two arcs in minimal position determines a unicorn arc exactly when the arcs
have no other common point before it. -/
theorem isUnicornPoint_iff {a b : ℝ → S} (hab : AreArcsInMinimalPosition a b) {s t : ℝ} :
    IsUnicornPoint a b s t ↔ a s = b t ∧ ∀ s' ≤ s, ∀ t' ≤ t, a s' = b t' → a s' = a s := by
  refine (and_iff_right hab).trans <| and_congr_right fun h =>
    ⟨fun h' s' hs t' ht hst => ?_, fun h' => Subset.antisymm ?_ ?_⟩
  · exact h'.subset ⟨⟨s', hs, rfl⟩, t', ht, hst.symm⟩
  · rintro _ ⟨⟨s', hs, rfl⟩, t', ht, hst⟩
    exact h' s' hs t' ht hst.symm
  · rintro _ rfl
    exact ⟨⟨s, self_mem_Iic, rfl⟩, t, self_mem_Iic, h.symm⟩

/-! ### A half-line and a loop -/

theorem areArcsInMinimalPosition_ray_loop : AreArcsInMinimalPosition ray loop :=
  ⟨isEmbedding_ray, isEmbedding_loop, Sanity.inMinimalPosition_ray_loop⟩

/-- The common point of the half-line and the loop determines a unicorn arc. -/
theorem isUnicornPoint_ray_loop_iff {s t : ℝ} : IsUnicornPoint ray loop s t ↔ s = 0 ∧ t = 0 := by
  rw [isUnicornPoint_iff areArcsInMinimalPosition_ray_loop, ray_eq_loop_iff, and_iff_left_iff_imp]
  rintro ⟨rfl, -⟩ s' - t' - h
  rw [(ray_eq_loop_iff.1 h).1]

/-- The unicorn arc of the half-line and the loop is the segment from `1` to `2` and the upper half
of the loop, from `2` to `0`. -/
theorem unicornArc_ray_loop : unicornArc ray loop (0, 0) =
    {w : Surface.PointPush.twicePuncturedPlane |
      ((w : ℂ).im = 0 ∧ 1 < (w : ℂ).re ∧ (w : ℂ).re ≤ 2) ∨
        (‖(w : ℂ) - 1‖ = 1 ∧ 0 ≤ (w : ℂ).im)} := by
  have him (t : ℝ) : 0 ≤ (loop t : ℂ).im ↔ t ≤ 0 := by
    have h : (loop t : ℂ).im = -(2 * t) / Complex.normSq (1 + t * Complex.I) := by
      show (2 / (1 + (t : ℂ) * Complex.I)).im = _
      simp [Complex.div_im, neg_div]
    rw [h, le_div_iff₀ (Complex.normSq_pos.2 (one_add_mul_I_ne_zero t)), zero_mul]
    constructor <;> intro h <;> linarith
  ext w
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    have h := range_ray.subset (mem_range_self t)
    refine ⟨h.1, h.2, ?_⟩
    rw [re_ray]
    linarith [Real.exp_le_one_iff.2 ht]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨t, rfl⟩ := range_ray.superset ⟨h1, h2⟩
    rw [re_ray] at h3
    exact ⟨t, Real.exp_le_one_iff.1 (by linarith), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨range_loop.subset (mem_range_self t), (him t).2 ht⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := range_loop.superset h1
    exact ⟨t, (him t).1 h2, rfl⟩

/-- The unicorn path between the half-line and the loop. -/
theorem isUnicornPath_ray_loop :
    IsUnicornPath ray loop [range ray, ray '' Iic 0 ∪ loop '' Iic 0, range loop] :=
  ⟨areArcsInMinimalPosition_ray_loop, [(0, 0)],
    fun p => by simp [isUnicornPoint_ray_loop_iff, Prod.ext_iff], by simp, rfl⟩

/-- The unicorn path of classes between the half-line and the loop. -/
theorem mem_unicornPaths_ray_loop :
    [IsotopyClass.mk (range ray), IsotopyClass.mk (ray '' Iic 0 ∪ loop '' Iic 0),
      IsotopyClass.mk (range loop)] ∈
        unicornPaths (IsotopyClass.mk (range ray)) (IsotopyClass.mk (range loop)) :=
  ⟨ray, loop, rfl, rfl, _, isUnicornPath_ray_loop, rfl⟩

/-! ### Two loops -/

theorem sq_sqrt_three : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

theorem sqrt_three_pos : (0 : ℝ) < √3 := by positivity

theorem areArcsInMinimalPosition_loops : AreArcsInMinimalPosition loop otherLoop :=
  ⟨isEmbedding_loop, isEmbedding_otherLoop, inMinimalPosition_loop_otherLoop⟩

theorem areArcsInMinimalPosition_loops_neg :
    AreArcsInMinimalPosition loop fun t => otherLoop (-t) := by
  have hr : range (fun t => otherLoop (-t)) = range otherLoop := neg_surjective.range_comp otherLoop
  exact ⟨isEmbedding_loop, isEmbedding_otherLoop.comp (Homeomorph.neg ℝ).isEmbedding,
    hr ▸ inMinimalPosition_loop_otherLoop⟩

/-- Both common points of the two loops determine unicorn arcs. -/
theorem isUnicornPoint_loops_iff {s t : ℝ} :
    IsUnicornPoint loop otherLoop s t ↔ (s = √3 ∧ t = -√3) ∨ (s = -√3 ∧ t = √3) := by
  have h : IsUnicornPoint loop otherLoop s t ↔ t = -s ∧ s ^ 2 = √3 ^ 2 := by
    rw [isUnicornPoint_iff areArcsInMinimalPosition_loops, loop_eq_otherLoop_iff, sq_sqrt_three,
      and_iff_left_iff_imp]
    rintro ⟨rfl, -⟩ s' hs t' ht h'
    rw [(loop_eq_otherLoop_iff.1 h').1, neg_le_neg_iff] at ht
    rw [le_antisymm hs ht]
  rw [h, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- When the second loop is reversed, only one of the two common points determines a unicorn arc. -/
theorem isUnicornPoint_loops_neg_iff {s t : ℝ} :
    IsUnicornPoint loop (fun t => otherLoop (-t)) s t ↔ s = -√3 ∧ t = -√3 := by
  have h3 := sqrt_three_pos
  have hc {s t : ℝ} : loop s = otherLoop (-t) ↔ t = s ∧ (s = √3 ∨ s = -√3) := by
    rw [loop_eq_otherLoop_iff, neg_inj, ← sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt_three]
  rw [isUnicornPoint_iff areArcsInMinimalPosition_loops_neg, hc]
  constructor
  · rintro ⟨⟨rfl, rfl | rfl⟩, h⟩
    · have h1 := isEmbedding_loop.injective
        (h (-√3) (by linarith) (-√3) (by linarith) (hc.2 ⟨rfl, Or.inr rfl⟩))
      linarith
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨rfl, Or.inr rfl⟩, fun s hs t ht h => ?_⟩
    obtain ⟨-, rfl | rfl⟩ := hc.1 h
    · linarith
    · rfl

/-- The unicorn path between the two loops has four arcs, and the part of the first loop gets
shorter along it. -/
theorem isUnicornPath_loops : IsUnicornPath loop otherLoop
    [range loop, loop '' Iic √3 ∪ otherLoop '' Iic (-√3), loop '' Iic (-√3) ∪ otherLoop '' Iic √3,
      range otherLoop] :=
  ⟨areArcsInMinimalPosition_loops, [(√3, -√3), (-√3, √3)],
    fun p => by simp [isUnicornPoint_loops_iff, Prod.ext_iff], by simp, rfl⟩

/-- When the second loop is reversed, the unicorn path has three arcs. -/
theorem isUnicornPath_loops_neg : IsUnicornPath loop (fun t => otherLoop (-t))
    [range loop, loop '' Iic (-√3) ∪ (fun t => otherLoop (-t)) '' Iic (-√3),
      range fun t => otherLoop (-t)] :=
  ⟨areArcsInMinimalPosition_loops_neg, [(-√3, -√3)],
    fun p => by simp [isUnicornPoint_loops_neg_iff, Prod.ext_iff], by simp, rfl⟩

/-! ### Two lines -/

/-- The coordinate axes of the plane are not in minimal position and have no unicorn path. -/
theorem not_isUnicornPath_lines (c : List (Set ℂ)) :
    ¬ IsUnicornPath (fun t : ℝ => (t : ℂ)) (fun t : ℝ => t * Complex.I) c := by
  rintro ⟨⟨-, -, h⟩, -⟩
  refine Sanity.not_inMinimalPosition_lines ?_
  convert h using 1
  · ext z
    exact ⟨fun hz => ⟨z.re, Complex.ext rfl hz.symm⟩, fun ⟨t, ht⟩ => ht ▸ Complex.ofReal_im t⟩
  · ext z
    exact ⟨fun hz => ⟨z.im, Complex.ext (by simpa using hz.symm) (by simp)⟩,
      fun ⟨t, ht⟩ => ht ▸ (by simp)⟩

/-! ### Properties -/

/-- Minimal position does not depend on the order of the arcs. -/
theorem inMinimalPosition_symm {A B : Set S} (h : InMinimalPosition A B) :
    InMinimalPosition B A := by
  have key (c d : IsotopyClass S) : intersectionNumber c d ≤ intersectionNumber d c :=
    le_iInf fun A => le_iInf fun B => le_iInf fun h => iInf_le_of_le B <| iInf_le_of_le A <|
      iInf_le_of_le h.symm (by rw [inter_comm])
  rw [InMinimalPosition, inter_comm]
  exact ⟨h.1, h.2.trans (le_antisymm (key _ _) (key _ _))⟩

/-- There is at most one unicorn path between two arcs with chosen ends. -/
theorem IsUnicornPath.unique {a b : ℝ → S} {c c' : List (Set S)}
    (h : IsUnicornPath a b c) (h' : IsUnicornPath a b c') : c = c' := by
  obtain ⟨-, l, hl, ho, rfl⟩ := h
  obtain ⟨-, l', hl', ho', rfl⟩ := h'
  have : Std.Irrefl fun p q : ℝ × ℝ => q.1 < p.1 ∧ p.2 < q.2 := ⟨fun _ h => lt_irrefl _ h.1⟩
  have : Std.Antisymm fun p q : ℝ × ℝ => q.1 < p.1 ∧ p.2 < q.2 :=
    ⟨fun _ _ h h' => absurd h.1 h'.1.asymm⟩
  rw [ho.eq_of_mem_iff ho' fun p => (hl p).trans (hl' p).symm]

/-- The unicorn path from `b` to `a` is the unicorn path from `a` to `b` backwards. -/
theorem IsUnicornPath.reverse {a b : ℝ → S} {c : List (Set S)}
    (h : IsUnicornPath a b c) : IsUnicornPath b a c.reverse := by
  obtain ⟨hab, l, hl, ho, rfl⟩ := h
  have hba : AreArcsInMinimalPosition b a := ⟨hab.2.1, hab.1, inMinimalPosition_symm hab.2.2⟩
  refine ⟨hba, (l.map Prod.swap).reverse, fun p => ?_, ?_, ?_⟩
  · have h1 : p ∈ (l.map Prod.swap).reverse ↔ p.swap ∈ l := by
      rw [List.mem_reverse, List.mem_map]
      exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun h => ⟨_, h, rfl⟩⟩
    rw [h1, hl, isUnicornPoint_iff hab, isUnicornPoint_iff hba]
    constructor
    · exact fun h => ⟨h.1.symm, fun s hs t ht hst => hst.trans ((h.2 t ht s hs hst.symm).trans h.1)⟩
    · exact fun h => ⟨h.1.symm, fun s hs t ht hst => hst.trans ((h.2 t ht s hs hst.symm).trans h.1)⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact ho.imp fun h => ⟨h.2, h.1⟩
  · simp [unicornArc, union_comm, Function.comp_def]

/-- Between classes that can be made disjoint the unicorn path has no further arc. -/
theorem eq_of_mem_unicornPaths {c d : IsotopyClass S}
    (h : intersectionNumber c d = 0) {l : List (IsotopyClass S)} (hl : l ∈ unicornPaths c d) :
    l = [c, d] := by
  obtain ⟨a, b, rfl, rfl, q, ⟨⟨-, -, hm⟩, l, hl, -, rfl⟩, rfl⟩ := hl
  have h1 := encard_eq_zero.1 (hm.2.trans h)
  have h2 : l = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp =>
    eq_empty_iff_forall_notMem.1 h1 (a p.1) ⟨⟨_, rfl⟩, p.2, ((hl p).1 hp).2.1.symm⟩
  simp [h2]

end Published2.ArcGraph.UnicornPathSanity
