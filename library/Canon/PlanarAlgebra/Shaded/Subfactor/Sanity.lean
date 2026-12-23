/-
Tests of subfactor planar algebras.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.DegenerateFlipModel
import Canon.Lemmas.PlanarAlgebra.Embedding.ShadedPositive
import Canon.Lemmas.PlanarAlgebra.Embedding.TwistedEdgeTraces
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PlanarAlgebra.Shaded.Witnesses.Pair
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tests of subfactor planar algebras
-/

namespace ShadedPlanar.Sanity

theorem scalar_isSubfactor : IsSubfactor scalarOperations 1 :=
  scalarOperations_isSubfactor

theorem scalar_not_isSubfactor_two :
    ¬ IsSubfactor (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) 2 := fun h => by
  have := h.loop (ι := Empty) (X := Empty.elim) (Y := (true, 0)) (Picture.empty true)
    ⟨[Slice.min 0, Slice.max 0], by decide, List.nodup_nil, nofun⟩ [] [] 0 rfl rfl nofun
  change (1 : ℂ) = ((2 : ℝ) : ℂ) * 1 at this
  norm_num at this

/-- Two-dimensional spaces of closed diagrams are not allowed. -/
theorem pair_not_isSubfactor : ¬ IsSubfactor pairOperations 1 := fun h => by
  obtain ⟨c, hc⟩ := h.exists_smul_empty false ![1, 0]
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  change c * 1 = 1 at h0
  change c * 1 = 0 at h1
  exact one_ne_zero (h0.symm.trans h1)

/-- The zero planar algebra is no subfactor planar algebra. -/
theorem not_isSubfactor_zero :
    ¬ IsSubfactor (⟨fun _ _ => PUnit.unit, fun x => x⟩ : Operations fun _ : Colour => PUnit) 1 :=
  fun h => h.empty_ne_zero false rfl

theorem scalar_mul (z z' : ℂ) : scalarOperations.mul (s := true) (n := 3) z z' = z * z' :=
  scalarOperations_mul true 3 z z'

theorem scalar_rightTrace (z : ℂ) : scalarOperations.rightTrace (s := false) (n := 2) z = z :=
  scalarOperations_rightTrace false 2 z

theorem scalar_leftTrace (z : ℂ) : scalarOperations.leftTrace (s := false) (n := 3) z = z :=
  scalarOperations_leftTrace false 3 z

theorem scalar_unit : scalarOperations.unit true 3 = 1 := rfl

theorem scalar_empty (s : Bool) : scalarOperations.empty s = 1 := rfl

/-- The first factor of a product is the upper disc, on the outgoing side. -/
theorem mul_word : (Picture.mul false 1).word =
    [Slice.disc 0 false, Slice.disc 2 true, Slice.max 1] := rfl

theorem mul_word_two : (Picture.mul false 2).word =
    [Slice.disc 0 false, Slice.disc 4 true, Slice.max 3, Slice.max 2] := rfl

theorem closeRight_word : (Picture.closeRight true 2).word =
    [Slice.disc 0 (), Slice.max 1, Slice.max 0] := rfl

theorem closeLeft_word : (Picture.closeLeft false 1).word =
    [Slice.min 0, Slice.disc 1 (), Slice.max 0, Slice.max 0] := rfl

theorem incl_word : (Picture.incl false 3).word = [Slice.disc 0 (), Slice.min 3] := rfl

theorem capCup_word : (Picture.capCup false 1).word =
    [Slice.min 0, Slice.min 1, Slice.min 3] := rfl

theorem unit_word : (Picture.unit true 2).word = [Slice.min 0, Slice.min 1] := rfl

variable {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

theorem scalar_smul_empty (h : IsSubfactor O δ) (s : Bool) (c : ℂ) :
    O.scalar s (c • O.empty s) = c := by
  have hu : ∃! d : ℂ, d • O.empty s = c • O.empty s :=
    ⟨c, rfl, fun d hd => smul_left_injective ℂ (h.empty_ne_zero s) hd⟩
  rw [Operations.scalar, dif_pos hu]
  exact hu.unique hu.exists.choose_spec rfl

omit [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] in
theorem act_congr_empty {X X' : Empty → Colour} {Y : Colour} (T : Picture X Y) (T' : Picture X' Y)
    (h : T.word = T'.word) (x : ∀ i, P (X i)) (x' : ∀ i, P (X' i)) :
    O.act T x = O.act T' x' := by
  obtain rfl : X = X' := funext nofun
  obtain rfl : T = T' := by cases T; cases T'; congr
  exact congrArg _ (funext nofun)

/-- The trace is not normalised: the closure of one through strand is a loop. -/
theorem rightTrace_unit_one (h : IsSubfactor O δ) (s : Bool) : O.rightTrace (O.unit s 1) = (δ : ℂ) := by
  rw [Operations.rightTrace, ← scalar_smul_empty h s (δ : ℂ)]
  congr 1
  let x : ∀ q : Σ _ : Unit, Empty, P (Empty.elim q.2) := fun q => q.2.elim
  let e : Empty ≃ Σ _ : Unit, Empty := ⟨Empty.elim, fun q => q.2, nofun, fun q => q.2.elim⟩
  have hg := h.act_glue (X := fun _ : Unit => (Empty.elim : Empty → Colour))
    (Picture.closeRight s 1) (fun _ => Picture.unit s 1) x
  rw [← h.act_relabel _ e x] at hg
  have hx : (fun i => x (e i)) = fun i : Empty => i.elim := funext fun i => i.elim
  have hl := h.loop (ι := Empty) (Picture.empty s)
    ⟨[Slice.min 0, Slice.max 0], by cases s <;> decide, List.nodup_nil, nofun⟩ [] [] 0 rfl rfl
      nofun
  refine Eq.trans ?_ hl
  refine Eq.trans (congrArg _ (funext fun _ => ?_)) (hg.symm.trans ?_)
  · exact congrArg _ (funext fun i => i.elim)
  · refine act_congr_empty _ _ ?_ _ _
    rfl

/-- Two edges with inverse weights give a planar ∗-algebra with lines as spaces without points,
loop value `17 / 4` and positive trace, whose closures around the two sides differ: it is not
spherical, hence no subfactor planar algebra. -/
theorem twisted_not_isSubfactor :
    ¬ IsSubfactor PlanarEmbedding.Twisted.operations (17 / 4) := fun h =>
  PlanarEmbedding.Twisted.leftTrace_ne_rightTrace (h.spherical _ _ _)

/-- The two closures of the box of the first edge. -/
theorem twisted_traces :
    PlanarEmbedding.Twisted.operations.rightTrace PlanarEmbedding.Twisted.edgeBox = 2 ∧
      PlanarEmbedding.Twisted.operations.leftTrace PlanarEmbedding.Twisted.edgeBox = 1 / 8 :=
  ⟨PlanarEmbedding.Twisted.rightTrace_edgeBox, PlanarEmbedding.Twisted.leftTrace_edgeBox⟩

/-- A spherical planar ∗-algebra with lines as spaces without points and loop value two, in which a
non-zero box has closure zero with its adjoint: positivity is strict. -/
theorem degenerate_not_isSubfactor :
    ¬ IsSubfactor PlanarEmbedding.DegenerateFlip.operations 2 := fun h => by
  obtain ⟨r, hr, he⟩ := h.positive 1 _ PlanarEmbedding.DegenerateFlip.nullBox_ne_zero
  refine (Complex.ofReal_ne_zero.2 hr.ne') (he.symm.trans ?_)
  rw [Operations.rightTrace, ← scalar_smul_empty h false 0, zero_smul]
  exact congrArg _ (Subtype.ext PlanarEmbedding.DegenerateFlip.eval_closeRight_star_mul_nullBox)

/-! ### Loop value two -/

theorem segment_isSubfactor : IsSubfactor segmentOperations 2 :=
  segmentOperations_isSubfactor

/-- The loop parameter is the value of a loop, not any other positive number. -/
theorem segment_not_isSubfactor_one : ¬ IsSubfactor segmentOperations 1 := fun h => by
  have h1 := rightTrace_unit_one h false
  have h2 := rightTrace_unit_one segmentOperations_isSubfactor false
  exact absurd (Complex.ofReal_injective (h1.symm.trans h2)) (by norm_num)

theorem segment_rightTrace_unit : segmentOperations.rightTrace (segmentOperations.unit false 1) = 2 :=
  (rightTrace_unit_one segmentOperations_isSubfactor false).trans (by norm_num)

/-- Positivity on the spaces with shaded distinguished interval follows from the definition. -/
theorem rightTrace_star_mul_pos_shaded (h : IsSubfactor O δ) {n : ℕ} (x : P (true, n))
    (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ) :=
  PlanarEmbedding.rightTrace_star_mul_pos_shaded h x hx

/-- The trace is a trace for the product. -/
theorem rightTrace_mul_comm (h : IsSubfactor O δ) {n : ℕ} (x y : P (false, n)) :
    O.rightTrace (O.mul x y) = O.rightTrace (O.mul y x) := by
  rw [PlanarEmbedding.trace_eq_closure h, PlanarEmbedding.trace_eq_closure h,
    PlanarEmbedding.boxEquiv_mul, PlanarEmbedding.boxEquiv_mul,
    PlanarEmbedding.SubfactorCalculus.EndBox.closure_mul_comm]

theorem mul_assoc (h : IsSubfactor O δ) {n : ℕ} (x y z : P (false, n)) :
    O.mul (O.mul x y) z = O.mul x (O.mul y z) :=
  (PlanarEmbedding.boxEquiv h n).injective (by simp [PlanarEmbedding.boxEquiv_mul, _root_.mul_assoc])

theorem unit_mul (h : IsSubfactor O δ) {n : ℕ} (x : P (false, n)) :
    O.mul (O.unit false n) x = x ∧ O.mul x (O.unit false n) = x :=
  ⟨(PlanarEmbedding.boxEquiv h n).injective
      (by simp [PlanarEmbedding.boxEquiv_mul, PlanarEmbedding.boxEquiv_unit]),
    (PlanarEmbedding.boxEquiv h n).injective
      (by simp [PlanarEmbedding.boxEquiv_mul, PlanarEmbedding.boxEquiv_unit])⟩

theorem star_mul (h : IsSubfactor O δ) {n : ℕ} (x y : P (false, n)) :
    O.star (O.mul x y) = O.mul (O.star y) (O.star x) :=
  (PlanarEmbedding.boxEquiv h n).injective
    (by simp [PlanarEmbedding.boxEquiv_mul, PlanarEmbedding.boxEquiv_star])

/-- Trace of an element with a strand added on its right. -/
theorem rightTrace_incl (h : IsSubfactor O δ) {n : ℕ} (x : P (false, n)) :
    O.rightTrace (O.incl x) = (δ : ℂ) * O.rightTrace x := by
  have hx : PlanarEmbedding.towerSingle (c := (false, n)) x ∈
      (PlanarEmbedding.subfactorCalculus h).gr false (n + n) := by
    rw [← two_mul]
    exact PlanarEmbedding.towerSingle_mem (c := (false, n)) x
  rw [PlanarEmbedding.trace_eq h, PlanarEmbedding.trace_eq h, PlanarEmbedding.towerSingle_incl h,
    PlanarEmbedding.SliceCalculus.contract_add _ n 1 0]
  simp only [zero_add, PlanarEmbedding.SliceCalculus.contract_succ,
    PlanarEmbedding.SliceCalculus.contract_zero]
  rw [PlanarEmbedding.SliceCalculus.cap_cup_self _ hx (by omega), map_smul, map_smul, smul_eq_mul]
  rfl

/-- The trace of `n` through strands is `δ ^ n`. -/
theorem rightTrace_unit (h : IsSubfactor O δ) (n : ℕ) :
    O.rightTrace (O.unit false n) = (δ : ℂ) ^ n := by
  induction n with
  | zero =>
    rw [PlanarEmbedding.trace_eq h, PlanarEmbedding.towerSingle_unit h, pow_zero]
    exact (PlanarEmbedding.subfactorCalculus h).coeff_unit false
  | succ n ih =>
    rw [pow_succ', ← ih, ← rightTrace_incl h]
    exact congrArg _ (PlanarEmbedding.towerSingle_injective (by
      rw [PlanarEmbedding.towerSingle_incl h, PlanarEmbedding.towerSingle_unit h,
        PlanarEmbedding.towerSingle_unit h, PlanarEmbedding.SliceCalculus.idn_succ]))

open PlanarEmbedding in
/-- The inclusion carries the unit to the unit. -/
theorem incl_unit (h : IsSubfactor O δ) (s : Bool) (n : ℕ) :
    O.incl (O.unit s n) = O.unit s (n + 1) :=
  towerSingle_injective (by
    rw [towerSingle_incl h, towerSingle_unit h, towerSingle_unit h, SliceCalculus.idn_succ])

open PlanarEmbedding in
/-- The through strands are a unit also when the distinguished interval is shaded. -/
theorem unit_mul_shading (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (x : P (s, n)) :
    O.mul (O.unit s n) x = x ∧ O.mul x (O.unit s n) = x := by
  have key : ∀ a b : P (s, n), towerSingle (O.mul a b) = (subfactorCalculus h).act n n
      (towerSingle (c := (s, n)) a) (towerSingle (c := (s, n)) b) := fun a b => by
    show _ = (starCalculus h.toIsPlanarStarAlgebra h.loop).act n n
      (towerSingle (c := (s, n)) a) (towerSingle (c := (s, n)) b)
    unfold Operations.mul
    rw [single_act_eq_towerWord h.toIsPlanarAlgebra, SliceCalculus.act_apply,
      (starCalculus h.toIsPlanarStarAlgebra h.loop).ins_zero_comm
        (towerSingle_mem (c := (s, n)) a) (towerSingle_mem (c := (s, n)) b) ⟨n, two_mul n⟩]
    simp only [Picture.mul, towerWord, List.foldl_cons, foldl_maxes, towerStep, cond_false,
      cond_true]
    rw [towerIns_unit]
    rfl
  have hx : towerSingle (c := (s, n)) x ∈ (subfactorCalculus h).gr s (n + n) := by
    rw [← two_mul]
    exact towerSingle_mem (c := (s, n)) x
  exact ⟨towerSingle_injective (by
      rw [key, towerSingle_unit h, SliceCalculus.idn_act _ hx]),
    towerSingle_injective (by
      rw [key, towerSingle_unit h, SliceCalculus.act_idn _ hx ⟨n, rfl⟩])⟩

open PlanarEmbedding in
/-- In either shading a further strand multiplies the trace by `δ`. -/
theorem rightTrace_incl_shading (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (x : P (s, n)) :
    O.rightTrace (O.incl x) = (δ : ℂ) * O.rightTrace x := by
  have hx : towerSingle (c := (s, n)) x ∈ (subfactorCalculus h).gr s (n + n) := by
    rw [← two_mul]
    exact towerSingle_mem (c := (s, n)) x
  rw [trace_eq h, trace_eq h, towerSingle_incl h, SliceCalculus.contract_add _ n 1 0]
  simp only [zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero]
  rw [SliceCalculus.cap_cup_self _ hx (by omega), map_smul, map_smul, smul_eq_mul]
  rfl

open PlanarEmbedding in
/-- The trace of `n` through strands is `δ ^ n` in either shading. -/
theorem rightTrace_unit_shading (h : IsSubfactor O δ) (s : Bool) (n : ℕ) :
    O.rightTrace (O.unit s n) = (δ : ℂ) ^ n := by
  induction n with
  | zero =>
    rw [trace_eq h, towerSingle_unit h, pow_zero]
    exact (subfactorCalculus h).coeff_unit s
  | succ n ih => rw [pow_succ', ← ih, ← rightTrace_incl_shading h, incl_unit h]

/-- In the planar algebra of two vertices joined by two edges two closed strands give four. -/
theorem graph_rightTrace_unit_two :
    Operations.rightTrace ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos)
      (Operations.unit ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos) false 2) = (4 : ℂ) :=
  (rightTrace_unit segmentOperations_isSubfactor 2).trans (by norm_num)

/-- On two vertices joined by two edges the product of boxes with one strand is the product of
two by two matrices, the first factor on the left. -/
theorem segment_mul (x y : SegmentSpace (false, 1)) (i j : Fin 2) :
    segmentOperations.mul x y (BipartiteMultigraph.Sanity.roundTrip i j) =
      x (BipartiteMultigraph.Sanity.roundTrip i 0) * y (BipartiteMultigraph.Sanity.roundTrip 0 j) +
        x (BipartiteMultigraph.Sanity.roundTrip i 1) *
          y (BipartiteMultigraph.Sanity.roundTrip 1 j) :=
  BipartiteMultigraph.Sanity.mul_apply x y i j

/-- The product of matrix units, the first factor on the left. -/
theorem matrix_mul_units :
    Operations.mul (⟨fun T x => ((discs T.word).map x).prod, fun x => x.conjTranspose⟩ :
      Operations fun _ : Colour => Matrix (Fin 2) (Fin 2) ℂ) (s := false) (n := 1) (Matrix.single 1 0 1) (Matrix.single 0 1 1) =
      Matrix.single 1 1 1 := by
  simp [Operations.mul, Picture.mul, maxes, discs, Slice.name?, List.range_succ,
    List.filterMap_cons]

/-- Multiplying the values in the discs is a subfactor planar algebra. -/
theorem isSubfactor_product :
    IsSubfactor (⟨fun T x => ((discs T.word).map x).prod, fun z => (starRingEnd ℂ) z⟩ :
      Operations fun _ : Colour => ℂ) 1 :=
  scalarOperations_isSubfactor

open BipartiteMultigraph in
/-- In the planar algebra of two vertices joined by two edges the square of two through strands
is nested: the first edge returns last. -/
theorem graph_unit_mul_unit_two :
    Operations.mul (s := false) (n := 2) ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos)
      (Operations.unit ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos) false 2)
      (Operations.unit ((⟨fun a b => if a = b then 0 else 2, fun _ _ => if_congr eq_comm rfl rfl, id,
        fun _ _ h e => h (if_pos e)⟩ : BipartiteMultigraph Bool).planarAlgebra 1 fun _ => one_pos) false 2)
      ⟨(false, [⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (1 : Fin 2)⟩, ⟨false, true, (1 : Fin 2)⟩,
        ⟨true, false, (0 : Fin 2)⟩]), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ = (1 : ℂ) := by
  refine (congrFun (unit_mul segmentOperations_isSubfactor
    (segmentOperations.unit false 2)).1 _).trans ?_
  simp [segmentOperations, BipartiteMultigraph.Sanity.segment, Operations.unit, Picture.unit, mins, List.range_succ, planarAlgebra, stateSum, sliceStep, Dart.rev]

section Spherical

open PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] (K : SliceCalculus W)

/-- The closure around the left, in the calculus of cups, caps and insertions. -/
private def closureLeft {s : Bool} (t : Bool) (n : ℕ) (y : W s) : W t :=
  K.contract 0 n (K.contract 0 n (K.ins n y (K.idn t n)))

/-- The element with its leftmost strand closed around the left. -/
private def capLeft {s : Bool} (u : Bool) (m : ℕ) (y : W s) : W u :=
  K.cap (m + m) (K.cap 0 (K.ins 1 y (K.cup 0 (K.unit u))))

private theorem capLeft_mem {s u : Bool} {m : ℕ} {y : W s}
    (hy : y ∈ K.gr s (m + 1 + (m + 1))) (hs : s = PlanarEmbedding.shade u 1) :
    capLeft K u m y ∈ K.gr u (m + m) := by
  refine K.cap_mem (K.cap_mem (m := m + m + 2) ?_ (Nat.zero_le _)) le_rfl
  have := K.ins_mem (m := 2) hs hy (K.cup_mem (p := 0) (K.unit_mem u) le_rfl) (by omega)
  convert this using 2
  omega

private theorem closureLeft_capLeft {s u t : Bool} {m : ℕ} {y : W s}
    (hy : y ∈ K.gr s (m + 1 + (m + 1))) (hs : s = PlanarEmbedding.shade u 1) (hu : u = PlanarEmbedding.shade t m) :
    closureLeft K t m (capLeft K u m y) = closureLeft K t (m + 1) y := by
  have hI := K.idn_mem (s := t) m
  have hu2 : K.cup 0 (K.unit u) ∈ K.gr u 2 := K.cup_mem (K.unit_mem u) le_rfl
  have hz : K.ins 1 y (K.cup 0 (K.unit u)) ∈ K.gr u (m + m + 2 + 2) := by
    convert K.ins_mem (m := 2) hs hy hu2 (by omega) using 2; omega
  have hs' : s = PlanarEmbedding.shade t (m + 1) := by rw [shade_succ, hs, hu, shade_succ, shade_zero]
  have hI1 : K.idn t (m + 1) ∈ K.gr t (m + 1 + (m + 1)) := K.idn_mem (m + 1)
  have hw : K.ins (m + 1) y (K.idn t (m + 1)) ∈
      K.gr t (m + 1 + (m + 1) + (m + 1 + (m + 1))) := K.ins_mem hs' hy hI1 (by omega)
  have hw' : K.cap m (K.ins (m + 1) y (K.idn t (m + 1))) ∈
      K.gr t (m + m + 2 + (m + m)) := by
    refine K.cap_mem ?_ (by omega)
    convert hw using 2; omega
  have e : K.ins m (capLeft K u m y) (K.idn t m) =
      K.cap (m + (m + m)) (K.cap m (K.ins (m + 1) y (K.idn t (m + 1)))) := by
    rw [capLeft, K.ins_cap hu (K.cap_mem hz (Nat.zero_le _)) hI (by omega) le_rfl,
      K.ins_cap hu hz hI (by omega) (Nat.zero_le _), Nat.add_zero,
      K.ins_ins hu hs hu2 hy hI (by omega) (by omega),
      K.ins_cup hu (K.unit_mem u) hI (by omega) le_rfl, K.unit_ins hu hI (by omega),
      Nat.add_zero]
    rfl
  rw [closureLeft, e, K.contract_cap_right (m := m + m) hw' (Nat.zero_le _) (by omega),
    closureLeft, K.contract_add m 1 0, K.contract_add m 1 0]
  simp only [Nat.zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero]

private theorem capLeft_cap {s u : Bool} {m : ℕ} {y : W s}
    (hy : y ∈ K.gr s (m + 2 + (m + 2))) (hs : s = PlanarEmbedding.shade u 1) :
    capLeft K u m (K.cap (m + 1) y) = K.cap m (capLeft K u (m + 1) y) := by
  have hu2 : K.cup 0 (K.unit u) ∈ K.gr u 2 := K.cup_mem (K.unit_mem u) le_rfl
  have hy' : y ∈ K.gr s (m + 1 + (m + 1) + 2) := by convert hy using 2; omega
  have hz : K.ins 1 y (K.cup 0 (K.unit u)) ∈ K.gr u (m + m + 2 + 4) := by
    convert K.ins_mem (m := 2) hs hy hu2 (by omega) using 2; omega
  have hw : K.cap 0 (K.ins 1 y (K.cup 0 (K.unit u))) ∈ K.gr u (m + m + 4) := by
    refine K.cap_mem ?_ (Nat.zero_le _)
    convert hz using 2
  rw [capLeft, capLeft, K.ins_cap hs hy' hu2 (by omega) (by omega),
    show 1 + (m + 1) = m + 2 by omega, K.cap_cap (m := m + m + 2) hz (Nat.zero_le _) (by omega),
    show m + 1 + (m + 1) = m + m + 2 by omega, K.cap_cap (m := m + m) hw (by omega) le_rfl]

/-- If the closures of every box with one strand agree, those of every box do. -/
private theorem closures_agree (hne : ∀ s (c : ℂ), c • K.unit s = 0 → c = 0)
    (hline : ∀ s, ∀ y ∈ K.gr s 0, ∃ c : ℂ, c • K.unit s = y)
    (h1 : ∀ y ∈ K.gr false 2, ∀ c : ℂ, K.cap 0 y = c • K.unit false →
      closureLeft K true 1 y = c • K.unit true) :
    ∀ (n : ℕ) (s t : Bool) (y : W s), y ∈ K.gr s (n + n) → s = PlanarEmbedding.shade t n → ∀ c : ℂ,
      K.contract 0 n y = c • K.unit s → closureLeft K t n y = c • K.unit t := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro s t y hy hs c hc
    obtain rfl : s = t := hs
    show K.ins 0 y (K.unit s) = _
    rwa [K.ins_unit hy]
  | one =>
    intro s t y hy hs c hc
    obtain rfl : s = !t := hs
    cases t
    · -- with the shading the other way round, rotate the box by half a turn
      have hy2 : y ∈ K.gr true 2 := hy
      have hu2 : K.cup 0 (K.unit false) ∈ K.gr false 2 := K.cup_mem (K.unit_mem _) le_rfl
      have hw : K.ins 1 y (K.cup 0 (K.unit false)) ∈ K.gr false 4 :=
        K.ins_mem (p := 1) (m := 2) rfl hy2 hu2 (by omega)
      set z := K.cap 2 (K.ins 1 y (K.cup 0 (K.unit false))) with hz
      have hzm : z ∈ K.gr false 2 := K.cap_mem hw le_rfl
      obtain ⟨d, hd⟩ := hline false (K.cap 0 z) (K.cap_mem hzm le_rfl)
      have hR : K.cap 0 z = closureLeft K false 1 y := by
        rw [hz, K.cap_cap (m := 0) hw le_rfl le_rfl]
        rfl
      have hv : K.cup 1 (K.cup 0 (K.unit true)) ∈ K.gr true 4 :=
        K.cup_mem (K.cup_mem (K.unit_mem _) le_rfl) (by omega)
      have hu2' : K.cup 0 (K.unit true) ∈ K.gr true 2 := K.cup_mem (K.unit_mem _) le_rfl
      have hw' : K.ins 2 y (K.cup 1 (K.cup 0 (K.unit true))) ∈ K.gr true 6 :=
        K.ins_mem (p := 2) (m := 4) rfl hy2 hv (by omega)
      have hL : closureLeft K true 1 z = K.cap 0 y := by
        show K.cap 0 (K.cap 0 (K.ins 1 z (K.cup 0 (K.unit true)))) = _
        rw [hz, K.ins_cap (s := true) (t := false) (p := 1) (m := 2) rfl hw hu2' (by omega) le_rfl,
          K.ins_ins (s := true) (t := false) (u := true) (p := 1) (q := 1) (m := 2) rfl rfl hu2 hy2 hu2' (by omega) (by omega),
          K.ins_cup (s := true) (t := false) (p := 1) (m := 2) rfl (K.unit_mem _) hu2' (by omega) le_rfl,
          K.unit_ins (s := true) (t := false) (p := 1) (m := 2) rfl hu2' (by omega),
          show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 1 + 2 from rfl, Nat.add_zero,
          K.cap_cap (p := 0) (q := 1) (m := 2) hw' (Nat.zero_le _) (by omega),
          K.cap_ins_left (s := true) (t := true) (q := 0) (m := 2) rfl hy2 hv le_rfl (Nat.zero_le _),
          K.cap_cup_succ hu2' (by omega), K.cup_eq_ins (K.unit_mem true) le_rfl,
          PlanarEmbedding.shade_zero,
          show K.ins 0 y (K.ins 0 (K.cup 0 (K.unit true)) (K.unit true)) =
            K.ins 2 (K.cup 0 (K.unit true)) (K.ins 0 y (K.unit true)) from
            K.ins_comm rfl rfl rfl hy2 hu2' (K.unit_mem _) le_rfl le_rfl,
          K.ins_unit hy2,
          show K.ins 2 (K.cup 0 (K.unit true)) y = K.cup 2 y from (K.cup_eq_ins hy2 le_rfl).symm, K.cap_cup_succ hy2 (p := 1) (by omega)]
      have := h1 z hzm d hd.symm
      rw [hL] at this
      have hcd : c = d := sub_eq_zero.1 (hne true _ (by rw [sub_smul, ← this]; exact sub_eq_zero.2 hc.symm))
      rw [← hR, ← hd, hcd]
    · exact h1 y hy c hc
  | more n ih0 ih1 =>
    intro s t y hy hs c hc
    set u := PlanarEmbedding.shade t (n + 1) with hu
    set t₁ := PlanarEmbedding.shade t 1 with ht₁
    have hsu : s = PlanarEmbedding.shade u 1 := by rw [hs, hu, shade_succ t (n + 1)]; rfl
    have hst₁ : s = PlanarEmbedding.shade t₁ (n + 1) := by
      rw [hs, ht₁, ← PlanarEmbedding.shade_add, Nat.add_comm 1 (n + 1)]
    have hut₁ : u = PlanarEmbedding.shade t₁ n := by rw [hu, ht₁, ← PlanarEmbedding.shade_add, Nat.add_comm 1 n]
    have ha : K.cap (n + 1) y ∈ K.gr s (n + 1 + (n + 1)) :=
      K.cap_mem (by convert hy using 2; omega) (by omega)
    have hb : capLeft K u (n + 1) y ∈ K.gr u (n + 1 + (n + 1)) := capLeft_mem K hy hsu
    have hLa := ih1 s t₁ _ ha hst₁ c (by
      rw [← hc, K.contract_add (n + 1) 1 0]
      simp only [Nat.zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero])
    rw [← closureLeft_capLeft K ha hsu hut₁] at hLa
    have hcc : capLeft K u n (K.cap (n + 1) y) ∈ K.gr u (n + n) := capLeft_mem K ha hsu
    obtain ⟨d, hd⟩ := hline u _ (K.contract_mem (b := n) (m := 0) (c := 0)
      (by convert hcc using 2; omega) le_rfl)
    have hcd : c = d := by
      have := ih0 u t₁ _ hcc hut₁ d hd.symm
      rw [hLa] at this
      exact sub_eq_zero.1 (hne t₁ _ (by rw [sub_smul, this, sub_self]))
    have hRb : K.contract 0 (n + 1) (capLeft K u (n + 1) y) = c • K.unit u := by
      rw [hcd, hd, capLeft_cap K hy hsu, K.contract_add n 1 0]
      simp only [Nat.zero_add, SliceCalculus.contract_succ, SliceCalculus.contract_zero]
    rw [← closureLeft_capLeft K hy hsu hu]
    exact ih1 u t _ hb hu c hRb

/-- Sphericality of every space follows from that of the boxes with one strand and unshaded
distinguished interval, as it is stated in the source. -/
theorem spherical_of_one_box {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsPlanarAlgebra O)
    (hloop : HasLoopValue O (δ : ℂ)) (hne : ∀ s, O.empty s ≠ 0)
    (hline : ∀ (s : Bool) (x : P (s, 0)), ∃ c : ℂ, c • O.empty s = x)
    (h1 : ∀ x : P (false, 1), O.leftTrace x = O.rightTrace x) (s : Bool) (n : ℕ) (x : P (s, n)) :
    O.leftTrace x = O.rightTrace x := by
  have hscalar : ∀ (s : Bool) (c : ℂ), O.scalar s (c • O.empty s) = c := fun s c => by
    have hu : ∃! d : ℂ, d • O.empty s = c • O.empty s :=
      ⟨c, rfl, fun d hd => smul_left_injective ℂ (hne s) hd⟩
    rw [Operations.scalar, dif_pos hu]
    exact hu.unique hu.exists.choose_spec rfl
  have hL : ∀ {s : Bool} {n : ℕ} (a : P (s, n)),
      towerSingle (O.act (Picture.closeLeft s n) fun _ => a) =
        closureLeft (sliceCalculus h hloop) (ShadedPlanar.shade s n) n
          (towerSingle (c := (s, n)) a) := fun {s n} a => by
    rw [single_act_eq_towerWord h]
    show (mins 0 n ++ Slice.disc n () :: (maxes 0 n ++ maxes 0 n)).foldl _ _ = _
    rw [List.foldl_append, List.foldl_cons, List.foldl_append, foldl_maxes, foldl_maxes]
    refine congrArg _ (congrArg _ ?_)
    exact congrArg (towerIns h n (towerSingle (c := (s, n)) a))
      (foldl_mins h (fun _ : Unit => a) n)
  have hunit : ∀ s, (sliceCalculus h hloop).unit s = towerSingle (c := (s, 0)) (O.empty s) :=
    fun _ => rfl
  obtain ⟨c, hc⟩ := hline s (O.act (Picture.closeRight s n) fun _ => x)
  obtain ⟨d, hd⟩ := hline (ShadedPlanar.shade s n) (O.act (Picture.closeLeft s n) fun _ => x)
  rw [Operations.leftTrace, Operations.rightTrace, ← hc, ← hd, hscalar, hscalar]
  have key := closures_agree (sliceCalculus h hloop)
    (fun s c hc => smul_left_injective ℂ (hne s)
      ((towerSingle_injective (c := (s, 0)) (by rw [map_smul, map_zero, ← hunit]; exact hc)).trans
        (zero_smul ℂ _).symm))
    (fun s y hy => by
      rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
      · exact ⟨0, zero_smul _ _⟩
      · obtain rfl : k = 0 := by omega
        obtain ⟨c, rfl⟩ := hline s a
        exact ⟨c, by rw [map_smul, hunit]⟩)
    (fun y hy c hc => by
      rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
      · have h0 : c • (sliceCalculus h hloop).unit false = 0 := by rw [← hc, map_zero]
        rw [hunit, ← map_smul, ← map_zero (towerSingle (c := (false, 0)))] at h0
        rw [show c = 0 from smul_left_injective ℂ (hne false)
          ((towerSingle_injective h0).trans (zero_smul ℂ _).symm), zero_smul]
        simp [closureLeft]
      · obtain rfl : k = 1 := by omega
        obtain ⟨e, he⟩ := hline true (O.act (Picture.closeLeft false 1) fun _ => a)
        have hc' : O.act (Picture.closeRight false 1) (fun _ => a) = c • O.empty false :=
          towerSingle_injective (c := (false, 0))
            (((towerSingle_closeRight h a).trans hc).trans (by rw [map_smul, hunit]))
        have := h1 a
        rw [Operations.leftTrace, Operations.rightTrace, hc', hscalar] at this
        replace this : e = c :=
          (hscalar true e).symm.trans ((congrArg (O.scalar true) he).trans this)
        exact (hL a).symm.trans ((congrArg (towerSingle (c := (true, 0))) he.symm).trans
          (by rw [this, map_smul]; rfl)))
    n s (ShadedPlanar.shade s n) (towerSingle (c := (s, n)) x)
    (by rw [← two_mul]; exact towerSingle_mem (c := (s, n)) x)
    (by simp [← sliceShade_eq, ShadedPlanar.shade]) c
    (by rw [hunit, ← map_smul, hc]; exact (towerSingle_closeRight h x).symm)
  rw [← hL, ← hd, hunit, ← map_smul] at key
  exact smul_left_injective ℂ (hne _) (towerSingle_injective key)

/-- The conditions (i)–(v) of the source with one loop value give the subfactor planar algebras:
sphericality need only be asked for one strand. -/
theorem isSubfactor_iff_one_box {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} :
    IsSubfactor O δ ↔ IsPlanarStarAlgebra O ∧ HasLoopValue O (δ : ℂ) ∧ 0 < δ ∧
      (∀ c, FiniteDimensional ℂ (P c)) ∧
      (∀ s, O.empty s ≠ 0 ∧ ∀ x : P (s, 0), ∃ c : ℂ, c • O.empty s = x) ∧
      (∀ x : P (false, 1), O.leftTrace x = O.rightTrace x) ∧
      ∀ (n : ℕ) (x : P (false, n)), x ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ) :=
  ⟨fun h => ⟨h.toIsPlanarStarAlgebra, h.loop, h.pos_delta, h.finiteDimensional,
      fun s => ⟨h.empty_ne_zero s, h.exists_smul_empty s⟩, fun x => h.spherical false 1 x,
      h.positive⟩,
    fun h => ⟨h.1, h.2.2.2.1, fun s => (h.2.2.2.2.1 s).1, fun s => (h.2.2.2.2.1 s).2, h.2.2.1,
      h.2.1, spherical_of_one_box h.1.toIsPlanarAlgebra h.2.1 (fun s => (h.2.2.2.2.1 s).1)
        (fun s => (h.2.2.2.2.1 s).2) h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

end Spherical

end ShadedPlanar.Sanity
