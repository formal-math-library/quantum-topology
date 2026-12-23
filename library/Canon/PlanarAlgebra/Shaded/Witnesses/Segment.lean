/-
The planar algebra of two vertices joined by two edges.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.FiniteDimension
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Sanity

/-!
# A subfactor planar algebra with loop parameter two

With one vertex on each side and two edges the graph planar algebra with equal weights has one
empty loop of each shading, so it is a subfactor planar algebra: the closure of `star x * x` is
the sum of the squared moduli of the values of `x`, and the two closures of a box are the sums of
its values on the loops that go out and come back the same way.
-/

noncomputable section

namespace ShadedPlanar

open BipartiteMultigraph BipartiteMultigraph.Sanity PlanarEmbedding DartWalk
open scoped ComplexConjugate

/-- The spaces: functions on the loops of two vertices joined by two edges. -/
abbrev SegmentSpace (c : Colour) : Type := (segment 2).Loop c → ℂ

/-- The graph planar algebra of two vertices joined by two edges, with equal weights. -/
def segmentOperations : Operations SegmentSpace :=
  (segment 2).planarAlgebra 1 fun _ => one_pos

theorem segment_eigen (v : Bool) :
    ∑ w, ((segment 2).adj v w : ℝ) * (1 : Bool → ℝ) w = 2 * (1 : Bool → ℝ) v :=
  isPerronFrobenius_segment.2.2 v

theorem segment_pos (v : Bool) : (0 : ℝ) < (1 : Bool → ℝ) v :=
  one_pos

/-- The darts of the segment with unit weights. -/
abbrev segmentDarts : DartGraph Bool (segment 2).Dart :=
  (segment 2).dartGraph segment_pos segment_eigen

/-- The embedding of loop functions in functions on lists. -/
abbrev segmentEmb (c : Colour) : SegmentSpace c →ₗ[ℂ] segmentDarts.Space c.1 :=
  (segment 2).embLoop segment_pos segment_eigen c

/-- With unit weights all extrema weigh one. -/
theorem segment_wtProd (l : List (segment 2).Dart) : segmentDarts.wtProd l = 1 := by
  show (l.map segmentDarts.wt).prod = 1
  refine List.prod_eq_one fun r hr => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hr
  simp [DartGraph.wt, BipartiteMultigraph.dartGraph]

/-- The empty loop of a shading is the only one. -/
theorem segment_point (s : Bool) (l : (segment 2).Loop (s, 0)) : l = point 2 s :=
  Subtype.ext (Prod.ext l.2.1 (List.eq_nil_of_length_eq_zero l.2.2.1))

theorem segment_empty (s : Bool) : segmentOperations.empty s (point 2 s) = 1 := rfl

theorem segment_smul_empty (s : Bool) (x : SegmentSpace (s, 0)) :
    x (point 2 s) • segmentOperations.empty s = x :=
  funext fun l => by
    rw [segment_point s l, Pi.smul_apply, segment_empty, smul_eq_mul, mul_one]

theorem segment_scalar (s : Bool) (x : SegmentSpace (s, 0)) :
    segmentOperations.scalar s x = x (point 2 s) := by
  have hu : ∃! c : ℂ, c • segmentOperations.empty s = x := ⟨_, segment_smul_empty s x,
    fun c hc => by rw [← hc, Pi.smul_apply, segment_empty, smul_eq_mul, mul_one]⟩
  rw [Operations.scalar, dif_pos hu]
  exact hu.unique hu.exists.choose_spec (segment_smul_empty s x)

open Classical in
/-- The value of a tangle is the value of its slices in the calculus. -/
theorem segment_act {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, SegmentSpace (X i)) :
    segmentEmb Y (segmentOperations.act T x) =
      segmentDarts.starCalculus.eval (fun i => segmentEmb (X i) (x i)) T.word
        (segmentDarts.starCalculus.unit Y.1) :=
  BipartiteMultigraph.embLoop_act segment_pos segment_eigen x T

open Classical in
/-- The right closure of a box: the sum over the walks that come back the same way. -/
theorem segment_rightTrace {n : ℕ} {s : Bool} (z : SegmentSpace (s, n)) :
    segmentOperations.rightTrace z =
      ∑ e ∈ walks Dart.src Dart.dst s n, segmentEmb (s, n) z s (e ++ revWalk Dart.rev e) := by
  let K := segmentDarts.starCalculus
  let y := segmentEmb (s, n) z
  have h := segment_act (Picture.closeRight s n) fun _ => z
  rw [Operations.rightTrace, segment_scalar]
  refine (embLoop_apply segment_pos segment_eigen _ (point 2 s)).symm.trans ?_
  show segmentEmb (s, 0) _ s [] = _
  rw [h]
  show K.eval (fun _ : Unit => y) (Slice.disc 0 () :: maxes 0 n) (K.unit s) s [] = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show K.contract 0 n (K.ins 0 y (K.unit s)) s [] = _
  rw [K.ins_unit (embLoop_mem segment_pos segment_eigen _ z)]
  refine (DartGraph.contract_append (G := segmentDarts) (b := n) y s (a := []) [] rfl).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [segment_wtProd]
  simp [y, BipartiteMultigraph.dartGraph]

open Classical in
/-- The left closure of a box: the same sum at the other end. -/
theorem segment_leftTrace {n : ℕ} {s : Bool} (z : SegmentSpace (s, n)) :
    segmentOperations.leftTrace z =
      ∑ f ∈ walks Dart.src Dart.dst (ShadedPlanar.shade s n) n,
        segmentEmb (s, n) z (endV Dart.dst (ShadedPlanar.shade s n) f)
          (revWalk Dart.rev f ++ f) := by
  let K := segmentDarts.starCalculus
  let y := segmentEmb (s, n) z
  let t := ShadedPlanar.shade s n
  have h := segment_act (Picture.closeLeft s n) fun _ => z
  rw [Operations.leftTrace, segment_scalar]
  refine (embLoop_apply segment_pos segment_eigen _ (point 2 t)).symm.trans ?_
  show segmentEmb (t, 0) _ t [] = _
  rw [h]
  show K.eval (fun _ : Unit => y) (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n))
    (K.unit t) t [] = _
  rw [SliceCalculus.eval_append, SliceCalculus.eval_cons, SliceCalculus.eval_append,
    SliceCalculus.eval_maxes, SliceCalculus.eval_maxes,
    K.eval_mins le_rfl (K.unit_mem t), PlanarEmbedding.shade_zero,
    K.ins_unit (K.idn_mem n)]
  refine (DartGraph.contract_append (G := segmentDarts) (b := n)
    (K.contract 0 n (K.ins n y (K.idn t n))) t (a := []) [] rfl).trans ?_
  have key : ∀ e f : List (segment 2).Dart, e ∈ walks Dart.src Dart.dst t n →
      f ∈ walks Dart.src Dart.dst t n →
      K.ins n y (K.idn t n) t (f ++ (revWalk Dart.rev f ++ e ++ revWalk Dart.rev e)) =
        if e = f then y (endV Dart.dst t f) (revWalk Dart.rev f ++ f) else 0 := by
    intro e f he hf
    rw [mem_walks] at he hf
    refine (DartGraph.ins_append (G := segmentDarts) (embLoop_mem segment_pos segment_eigen _ z)
      (K.idn t n) t _ hf.1 (show (revWalk Dart.rev f ++ e).length = 2 * n by
        simp [hf.1, he.1, two_mul])).trans ?_
    have hn := DartGraph.nest_append (G := segmentDarts) (s := t) (v := t) (a := f)
      (r := revWalk Dart.rev e) rfl hf.1 (by simp [he.1]) hf.2
    rw [segment_wtProd] at hn
    refine (congrArg (y (endV Dart.dst t f) (revWalk Dart.rev f ++ e) * ·) hn).trans ?_
    have hinj := Function.LeftInverse.injective
      (revWalk_revWalk (rev := Dart.rev (G := segment 2)) Dart.rev_rev)
    by_cases hef : e = f
    · subst hef
      simp [BipartiteMultigraph.dartGraph]
    · simp only [hef, if_false, BipartiteMultigraph.dartGraph, hinj.eq_iff]
      simp
  refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) (Finset.sum_congr rfl fun f hf => ?_)
    (b := ∑ e ∈ walks Dart.src Dart.dst t n, y (endV Dart.dst t e) (revWalk Dart.rev e ++ e))
  · rw [segment_wtProd, one_mul]
    simp only [List.nil_append, List.append_nil]
    refine (DartGraph.contract_append (G := segmentDarts) (b := n) (K.ins n y (K.idn t n)) t
      (a := []) (e ++ revWalk Dart.rev e) rfl).trans ?_
    refine (Finset.sum_congr rfl fun f hf => ?_).trans (Finset.sum_ite_eq _ e
      fun f => y (endV Dart.dst t f) (revWalk Dart.rev f ++ f)) |>.trans (if_pos he)
    rw [segment_wtProd, one_mul, List.nil_append, ← List.append_assoc (revWalk _ f)]
    exact key e f he hf
  · rfl

open Classical in
/-- Every dart changes the side, so a walk of length `n` from `s` ends at the other end of `n`
strings. -/
theorem segment_endV {s : Bool} {n : ℕ} {e : List (segment 2).Dart}
    (he : e ∈ walks Dart.src Dart.dst s n) : endV Dart.dst s e = ShadedPlanar.shade s n := by
  rw [mem_walks] at he
  have h := DartGraph.col_endV (G := segmentDarts) (v := s) he.2
  rw [he.1, ← sliceShade_eq] at h
  exact h

/-- The two traces agree. -/
theorem segment_spherical (s : Bool) (n : ℕ) (z : SegmentSpace (s, n)) :
    segmentOperations.leftTrace z = segmentOperations.rightTrace z := by
  classical
  rw [segment_leftTrace, segment_rightTrace]
  have hwalk : ∀ {a : Bool} {e : List (segment 2).Dart}, e ∈ walks Dart.src Dart.dst a n →
      revWalk Dart.rev e ∈ walks Dart.src Dart.dst (ShadedPlanar.shade a n) n := by
    intro a e he
    have hend := segment_endV he
    rw [mem_walks] at he ⊢
    have h := (isWalk_revWalk (rev := Dart.rev (G := segment 2)) Dart.src_rev
      (segmentDarts.tgt_rev) he.2).1
    exact ⟨by simp [he.1], hend ▸ h⟩
  have hss : ShadedPlanar.shade (ShadedPlanar.shade s n) n = s := by
    cases s <;> cases hn : n.bodd <;> simp [ShadedPlanar.shade, hn]
  refine Finset.sum_nbij' (revWalk Dart.rev) (revWalk Dart.rev)
    (fun e he => by simpa [hss] using hwalk he) (fun e he => hwalk he)
    (fun e _ => revWalk_revWalk Dart.rev_rev e) (fun e _ => revWalk_revWalk Dart.rev_rev e)
    fun e he => ?_
  rw [revWalk_revWalk Dart.rev_rev, segment_endV he, hss]

open Classical in
/-- The closure of `star x * x` is the sum of the squared moduli. -/
theorem segment_rightTrace_star_mul {n : ℕ} (x : SegmentSpace (false, n)) :
    segmentOperations.rightTrace (segmentOperations.mul (segmentOperations.star x) x) =
      ∑ e ∈ walks Dart.src Dart.dst false n,
        ∑ f ∈ walks Dart.src Dart.dst (endV Dart.dst false e) n,
          (Complex.normSq (segmentEmb (false, n) x false (revWalk Dart.rev f ++ revWalk Dart.rev e)) :
            ℂ) := by
  let K := segmentDarts.starCalculus
  let y := segmentEmb (false, n) x
  have hy : y ∈ segmentDarts.graded false (2 * n) := embLoop_mem segment_pos segment_eigen _ x
  rw [segment_rightTrace]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (mem_walks.1 he).1
  unfold Operations.mul
  rw [segment_act]
  show K.eval (fun b : Bool => segmentEmb (false, n) (bif b then x else segmentOperations.star x))
    (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) (K.unit false) false _ = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes]
  show K.contract n n (K.ins (2 * n) y (K.ins 0 (segmentEmb (false, n) (segmentOperations.star x))
    (K.unit false))) false _ = _
  have h1 : K.ins 0 (segmentEmb (false, n) (segmentOperations.star x)) (K.unit false) =
      segmentDarts.adj y :=
    (K.ins_unit (embLoop_mem segment_pos segment_eigen (false, n) _)).trans
      (embLoop_star segment_pos segment_eigen x)
  rw [h1]
  refine (DartGraph.contract_append (G := segmentDarts) (b := n) _ false (a := e) _ he').trans ?_
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [segment_wtProd, one_mul]
  have hf' := (mem_walks.1 hf).1
  have hr : (revWalk Dart.rev f ++ revWalk Dart.rev e).length = 2 * n := by
    simp [hf', he', two_mul]
  have hlen : (e ++ f).length = 2 * n := by simp [he', hf', two_mul]
  have hins := DartGraph.ins_append (G := segmentDarts) (t := false) hy
    (segmentDarts.adj y) false (a := e ++ f) (b := revWalk Dart.rev f ++ revWalk Dart.rev e) []
    hlen hr
  simp only [List.append_nil, List.append_assoc] at hins
  refine hins.trans ?_
  show _ = (Complex.normSq (y false (revWalk Dart.rev f ++ revWalk Dart.rev e)) : ℂ)
  rw [DartGraph.adj_apply]
  have hrev : revWalk segmentDarts.rev (e ++ f) = revWalk Dart.rev f ++ revWalk Dart.rev e :=
    revWalk_append _ e f
  rw [hrev]
  have hend : endV Dart.dst false (e ++ f) = false := by
    rw [endV_append, segment_endV hf, segment_endV he]
    cases hn : n.bodd <;> simp [ShadedPlanar.shade, hn]
  show y (endV Dart.dst false (e ++ f)) _ * conj (y false _) = _
  rw [hend]
  exact (Complex.mul_conj _).trans rfl

/-- Two vertices joined by two edges give a subfactor planar algebra with loop parameter `2`. -/
theorem segmentOperations_isSubfactor : IsSubfactor segmentOperations 2 := by
  classical
  obtain ⟨hP, hloop⟩ := (segment 2).isPlanarStarAlgebra_of_eigenvector segment_pos segment_eigen
  have hne : ∀ s, segmentOperations.empty s ≠ 0 := fun s h =>
    one_ne_zero ((segment_empty s).symm.trans (congrFun h (point 2 s)))
  have hpos : ∀ (n : ℕ) (x : SegmentSpace (false, n)), x ≠ 0 → ∃ r : ℝ, 0 < r ∧
      segmentOperations.rightTrace (segmentOperations.mul (segmentOperations.star x) x) =
        (r : ℂ) := by
    intro n x hx
    refine ⟨∑ e ∈ walks Dart.src Dart.dst false n,
      ∑ f ∈ walks Dart.src Dart.dst (endV Dart.dst false e) n,
        Complex.normSq (segmentEmb (false, n) x false
          (revWalk Dart.rev f ++ revWalk Dart.rev e)), ?_,
      (segment_rightTrace_star_mul x).trans (by push_cast; rfl)⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨v, l⟩, hL⟩ := l
    obtain rfl : v = false := hL.1
    obtain ⟨hw, -⟩ := isPath_iff.1 hL.2.2
    have hw' : IsWalk Dart.src Dart.dst false (revWalk Dart.rev l) := by
      have h := (isWalk_revWalk (rev := Dart.rev (G := segment 2)) Dart.src_rev
        segmentDarts.tgt_rev hw).1
      rwa [(isPath_iff.1 hL.2.2).2] at h
    obtain ⟨e, f, hef, he, hf⟩ := DartGraph.exists_split
      (show (revWalk Dart.rev l).length = n + n by
        rw [length_revWalk]; exact hL.2.1.trans (two_mul n))
    rw [hef, isWalk_append] at hw'
    obtain ⟨hwe, hwf⟩ := hw'
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      ⟨e, mem_walks.2 ⟨he, hwe⟩, Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
        ⟨f, mem_walks.2 ⟨hf, hwf⟩, Complex.normSq_pos.2 ?_⟩⟩
    rw [← revWalk_append, ← hef, revWalk_revWalk Dart.rev_rev,
      show segmentEmb (false, n) x false l = x ⟨(false, l), hL⟩ from
        embLoop_apply segment_pos segment_eigen x ⟨_, hL⟩]
    exact hl
  exact
    { toIsPlanarStarAlgebra := hP
      finiteDimensional := finiteDimensional_of_positive hP (hne false)
        (fun x => ⟨_, segment_smul_empty false x⟩) two_pos hloop hpos
      empty_ne_zero := hne
      exists_smul_empty := fun s x => ⟨_, segment_smul_empty s x⟩
      pos_delta := two_pos
      loop := hloop
      spherical := segment_spherical
      positive := hpos }

end ShadedPlanar

end
