/-
Subfactor planar algebras of invariant functions on the loops of a double edge.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Ideal
import Canon.Lemmas.PlanarAlgebra.Embedding.SubAlgebra
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Canon.PlanarAlgebra.Shaded.Witnesses.Segment

/-!
# The charge models of loop parameter two

The darts of two vertices joined by two edges get charges in an abelian group, opposite darts
opposite charges.  The functions on the loops of total charge zero are closed under the operations
of tangles, so they form a subfactor planar algebra with loop parameter `2`: the fixed points of
the action of the dual group on the edges.  With charges modulo two the ideal of the Jones
projection is proper in depth two and everything in depth three; with integral charges it is
never everything.

## Main definitions

* `PlanarEmbedding.parityOperations`: charge modulo two, the fixed points of a flip of signs.
* `PlanarEmbedding.windingOperations`: integral charge, the fixed points of a circle.

## Main results

* `PlanarEmbedding.basicIdeal_parity_two_ne_top`, `basicIdeal_parity_three_eq_top`.
* `PlanarEmbedding.basicIdeal_winding_ne_top`.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar BipartiteMultigraph BipartiteMultigraph.Sanity DartWalk
open scoped ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A] (w : (segment 2).Dart → A) (hw : ∀ d, w d.rev = -w d)

/-- The functions which vanish on the loops of non-zero total charge. -/
def chargeSpace (c : Colour) : Submodule ℂ (SegmentSpace c) where
  carrier := {f | ∀ l : (segment 2).Loop c, f l ≠ 0 → (l.1.2.map w).sum = 0}
  add_mem' {f g} hf hg l hl := by
    by_cases h : f l = 0
    · exact hg l fun h' => hl (by simp [h, h'])
    · exact hf l h
  zero_mem' l hl := absurd rfl hl
  smul_mem' a f hf l hl := hf l fun h => hl (by simp [h])

include hw in
/-- Tangles preserve total charge zero. -/
theorem act_mem_chargeSpace {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, chargeSpace w (X i)) :
    segmentOperations.act T (fun i => (x i : SegmentSpace (X i))) ∈ chargeSpace w Y := by
  suffices H : ∀ (L : List (Slice ι)) (Ψ : (segment 2).Row → ℂ),
      (∀ r, Ψ r ≠ 0 → (r.2.map w).sum = 0) → ∀ r,
        L.foldl (fun Ψ g => sliceStep (1 : Bool → ℝ) (fun i => (x i : SegmentSpace (X i))) g Ψ) Ψ r
          ≠ 0 → (r.2.map w).sum = 0 by
    intro l hl
    refine H T.word _ (fun r hr => ?_) l.1 hl
    rcases r with ⟨v, l⟩
    cases l with
    | nil => simp
    | cons d l => simp at hr
  intro L
  induction L with
  | nil => exact fun Ψ h r hr => h r hr
  | cons g L ih =>
    intro Ψ h r hr
    refine ih _ (fun r' hr' => ?_) r hr
    obtain ⟨v, l⟩ := r'
    cases g with
    | min p =>
      unfold sliceStep at hr'
      generalize hd : List.drop p l = t at hr'
      rcases t with _ | ⟨d, _ | ⟨e, rest⟩⟩ <;> simp only [hd, ne_eq, not_true_eq_false] at hr'
      split_ifs at hr' with he
      · have h0 := h _ (right_ne_zero_of_mul hr')
        rw [List.map_append, List.sum_append] at h0
        show (l.map w).sum = 0
        rw [← List.take_append_drop p l, hd, he, List.map_append, List.sum_append, List.map_cons,
          List.map_cons, List.sum_cons, List.sum_cons, hw, add_neg_cancel_left]
        exact h0
      · exact absurd rfl hr'
    | max p =>
      obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr'
      have h0 := h _ (right_ne_zero_of_mul he)
      show (l.map w).sum = 0
      rw [← List.take_append_drop p l, List.map_append, List.sum_append]
      simpa [hw] using h0
    | disc p i =>
      have h1 := left_ne_zero_of_mul hr'
      unfold extend at h1
      split_ifs at h1 with hL
      · have h0 := h _ (right_ne_zero_of_mul hr')
        have h2 := (x i).2 ⟨_, hL⟩ h1
        rw [List.map_append, List.sum_append] at h0
        show (l.map w).sum = 0
        rw [← List.take_append_drop p l, List.map_append, List.sum_append,
          ← List.take_append_drop (2 * (X i).2) (l.drop p), List.drop_drop, List.map_append,
          List.sum_append]
        rw [h2, zero_add]
        exact h0
      · exact absurd rfl h1

include hw in
/-- The adjoint preserves total charge zero. -/
theorem star_mem_chargeSpace {c : Colour} :
    ∀ f ∈ chargeSpace w c, segmentOperations.star f ∈ chargeSpace w c := by
  intro f hf l hl
  have h0 : f l.reverse ≠ 0 := fun h0 => hl (by
    show conj (f l.reverse) = 0
    rw [h0, map_zero])
  have h := hf _ h0
  have e : ∀ L : List (segment 2).Dart, ((L.map Dart.rev).map w).sum = -(L.map w).sum := by
    intro L
    induction L with
    | nil => simp
    | cons d L ih => simp only [List.map_cons, List.sum_cons, ih, hw, neg_add]
  have h' : ((l.1.2.reverse.map Dart.rev).map w).sum = 0 := h
  rw [e, List.map_reverse, List.sum_reverse, neg_eq_zero] at h'
  exact h'

/-- The operations on the functions of total charge zero. -/
def chargeOperations : Operations fun c => chargeSpace w c :=
  restrictOperations segmentOperations (chargeSpace w) (act_mem_chargeSpace w hw)
    (star_mem_chargeSpace w hw)

/-- The functions of total charge zero are a subfactor planar algebra. -/
theorem chargeOperations_isSubfactor : IsSubfactor (chargeOperations w hw) 2 :=
  isSubfactor_restrictOperations segmentOperations_isSubfactor

/-- The unit is one at the walks followed by their reverses. -/
theorem segment_unit_apply {n : ℕ} {P B : List (segment 2).Dart} (hP : P.length = n)
    (hB : B.length = n) (hwP : IsWalk Dart.src Dart.dst false P) :
    segmentEmb (false, n) (segmentOperations.unit false n) false (P ++ B) =
      if B = revWalk Dart.rev P then 1 else 0 := by
  let K := segmentDarts.starCalculus
  rw [Operations.unit, segment_act]
  show K.eval _ (mins 0 n) (K.unit false) false _ = _
  rw [K.eval_mins le_rfl (K.unit_mem false), PlanarEmbedding.shade_zero,
    K.ins_unit (K.idn_mem n)]
  refine (DartGraph.nest_append (G := segmentDarts) (s := false) rfl hP hB hwP).trans ?_
  rw [segment_wtProd]
  rfl

/-- A sandwich of the Jones projection, read on loops. -/
theorem segment_sandwich_apply {m : ℕ} (a b : SegmentSpace (false, m + 1))
    {P B : List (segment 2).Dart} (hP : P.length = m + 2) (hB : B.length = m + 2) :
    segmentEmb (false, m + 2) (segmentOperations.mul (segmentOperations.mul
        (segmentOperations.incl a) (segmentOperations.jonesProjection m))
        (segmentOperations.incl b)) false (P ++ B) =
      2⁻¹ * ∑ e ∈ walks Dart.src Dart.dst (endV Dart.dst false P) m,
        segmentEmb (false, m + 1) a false (P ++ e) *
          segmentEmb (false, m + 1) b false (revWalk Dart.rev e ++ B) := by
  let K := segmentDarts.starCalculus.toSliceCalculus
  have hmem : ∀ (n : ℕ) (z : SegmentSpace (false, n)),
      segmentEmb (false, n) z ∈ K.gr false (n + n) := fun n z => by
    rw [← two_mul]; exact embLoop_mem segment_pos segment_eigen (false, n) z
  have hmul : ∀ (n : ℕ) (x y : SegmentSpace (false, n)),
      segmentEmb (false, n) (segmentOperations.mul x y) =
        K.act n n (segmentEmb (false, n) x) (segmentEmb (false, n) y) := by
    intro n x y
    rw [Operations.mul, segment_act, K.act_apply,
      K.ins_zero_comm (hmem n x) (hmem n y) ⟨n, rfl⟩]
    show K.eval _ (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n) _ = _
    rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_maxes, ← two_mul]
    show K.contract n n (K.ins (2 * n) (segmentEmb (false, n) y)
      (K.ins 0 (segmentEmb (false, n) x) (K.unit false))) = _
    rw [K.ins_unit (hmem n x)]
  have hincl : ∀ z : SegmentSpace (false, m + 1),
      segmentEmb (false, m + 2) (segmentOperations.incl z) =
        K.cup (m + 1) (segmentEmb (false, m + 1) z) := by
    intro z
    rw [Operations.incl, segment_act]
    show K.cup (m + 1) (K.ins 0 (segmentEmb (false, m + 1) z) (K.unit false)) = _
    rw [K.ins_unit (hmem _ z)]
  have hjones : segmentEmb (false, m + 2) (segmentOperations.jonesProjection m) =
      (2⁻¹ : ℂ) • K.doubleCup m := by
    rw [Operations.jonesProjection, map_smul, segment_act,
      segmentOperations.loopParameter_of_isSubfactor segmentOperations_isSubfactor,
      Complex.ofReal_ofNat]
    congr 1
    show K.eval _ (mins 0 m ++ [Slice.min m, Slice.min (m + 2)]) (K.unit false) = _
    rw [SliceCalculus.eval_append, K.eval_mins le_rfl (K.unit_mem false),
      PlanarEmbedding.shade_zero, K.ins_unit (K.idn_mem m)]
    show K.cup (m + 2) (K.cup m (K.idn false m)) = K.cup m (K.cup m (K.idn false m))
    have hI := K.idn_mem (s := false) m
    have hc := K.cup_mem hI (p := m) (by omega)
    have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
    rw [K.cup_eq_ins hc (p := m) (by omega), K.cup_eq_ins hI (p := m) (by omega),
      K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hI le_rfl (by omega),
      ← K.cup_eq_ins hI (by omega), K.cup_eq_ins hc (p := m + 2) (by omega), shade_add_two]
  have ha := hmem _ a
  have hb := hmem _ b
  have hca := K.cup_mem ha (p := m + 1) (by omega)
  have hcb := K.cup_mem hb (p := m + 1) (by omega)
  rw [hmul, hmul, hincl, hincl, hjones, map_smul, map_smul, LinearMap.smul_apply,
    K.act_assoc (r := m + 2) (by convert hca using 2; omega) (K.doubleCup_mem m)
      (by convert hcb using 2; omega), K.act_doubleCup ha hb, K.act_apply]
  show (2⁻¹ : ℂ) * K.contract (m + 2) m (K.ins 0 (segmentEmb (false, m + 1) a)
    (segmentEmb (false, m + 1) b)) false (P ++ B) = _
  congr 1
  refine (DartGraph.contract_append (G := segmentDarts) (b := m) _ false (a := P) B hP).trans ?_
  refine Finset.sum_congr rfl fun e he => ?_
  rw [segment_wtProd, one_mul]
  have he' := (mem_walks.1 he).1
  have hins := DartGraph.ins_append (G := segmentDarts) (t := false)
    (embLoop_mem segment_pos segment_eigen (false, m + 1) a)
    (segmentEmb (false, m + 1) b) false (a := []) (b := P ++ e) (revWalk Dart.rev e ++ B) rfl
    (by simp [hP, he']; omega)
  simp only [List.nil_append, List.append_assoc] at hins
  exact hins

include hw in
/-- A loop on which all sandwiches vanish but the unit does not keeps the ideal from being
everything. -/
theorem basicIdeal_ne_top {m : ℕ} {P : List (segment 2).Dart} (hP : P.length = m + 2)
    (hwP : IsWalk Dart.src Dart.dst false P)
    (hch : ∀ e ∈ walks Dart.src Dart.dst (endV Dart.dst false P) m,
      ((P ++ e).map w).sum ≠ 0) :
    (chargeOperations w hw).basicIdeal (m + 2) ≠ ⊤ := by
  intro htop
  let φ : chargeSpace w (false, m + 2) →ₗ[ℂ] ℂ :=
    { toFun := fun z => segmentEmb (false, m + 2) z.1 false (P ++ revWalk Dart.rev P)
      map_add' := fun z z' => by simp [map_add]
      map_smul' := fun r z => by simp [map_smul] }
  have hle : (chargeOperations w hw).basicIdeal (m + 2) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, y, rfl⟩
    show segmentEmb (false, m + 2) _ false (P ++ revWalk Dart.rev P) = 0
    rw [show ((((chargeOperations w hw).mul ((chargeOperations w hw).mul
        ((chargeOperations w hw).incl x) ((chargeOperations w hw).jonesProjection m))
        ((chargeOperations w hw).incl y) : chargeSpace w (false, m + 2))) :
          SegmentSpace (false, m + 2)) = segmentOperations.mul (segmentOperations.mul
        (segmentOperations.incl x.1) (segmentOperations.jonesProjection m))
        (segmentOperations.incl y.1) by
      have hc := Operations.loopParameter_of_isSubfactor _ (chargeOperations_isSubfactor w hw)
      simp only [chargeOperations] at hc
      simp only [chargeOperations, val_restrictOperations_mul]
      congr 2
      rw [Operations.jonesProjection, Operations.jonesProjection, hc,
        Operations.loopParameter_of_isSubfactor _ segmentOperations_isSubfactor]
      exact congrArg (((2 : ℝ) : ℂ)⁻¹ • ·)
        (congrArg (segmentOperations.act (Picture.capCup false m)) (funext nofun))]
    rw [segment_sandwich_apply x.1 y.1 hP (by simp [hP]),
      Finset.sum_eq_zero fun e he => ?_, mul_zero]
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    by_cases hL : (segment 2).IsLoop (false, m + 1) (false, P ++ e)
    · rw [show segmentEmb (false, m + 1) x.1 false (P ++ e) = x.1 ⟨_, hL⟩ from
        embLoop_apply segment_pos segment_eigen x.1 ⟨_, hL⟩] at h1
      exact hch e he (x.2 _ h1)
    · exact h1 (embLoop_eq_zero segment_pos segment_eigen x.1 hL)
  have h1 : φ ((chargeOperations w hw).unit false (m + 2)) = 1 := by
    show segmentEmb (false, m + 2) _ false (P ++ revWalk Dart.rev P) = 1
    rw [show (((chargeOperations w hw).unit false (m + 2) : chargeSpace w (false, m + 2)) :
        SegmentSpace (false, m + 2)) = segmentOperations.unit false (m + 2) from
      congrArg (segmentOperations.act (Picture.unit false (m + 2))) (funext nofun),
      segment_unit_apply hP (by simp [hP]) hwP, if_pos rfl]
  exact one_ne_zero (h1.symm.trans (hle (htop ▸ Submodule.mem_top)))

/-- The number of an edge, negated on the way back. -/
def winding (d : (segment 2).Dart) : ℤ :=
  if d.src then -(d.index : ℕ) else (d.index : ℕ)

/-- The number of an edge modulo two. -/
def parity (d : (segment 2).Dart) : ZMod 2 :=
  (d.index : ℕ)

theorem winding_rev (d : (segment 2).Dart) : winding d.rev = -winding d := by
  obtain ⟨a, b, i⟩ := d
  cases a <;> cases b <;> first | exact i.elim0 | simp [winding, Dart.rev]

theorem parity_rev (d : (segment 2).Dart) : parity d.rev = -parity d := by
  rw [ZMod.neg_eq_self_mod_two]
  rfl

/-- The planar algebra of the functions of even charge. -/
abbrev parityOperations : Operations fun c => chargeSpace parity c :=
  chargeOperations parity parity_rev

/-- The planar algebra of the functions of winding number zero. -/
abbrev windingOperations : Operations fun c => chargeSpace winding c :=
  chargeOperations winding winding_rev

/-- Functions of even charge: the ideal is proper in depth two. -/
theorem basicIdeal_parity_two_ne_top : parityOperations.basicIdeal 2 ≠ ⊤ :=
  basicIdeal_ne_top parity parity_rev (m := 0)
    (P := [⟨false, true, (0 : Fin 2)⟩, ⟨true, false, (1 : Fin 2)⟩]) rfl
    (by simp [IsWalk]) fun e he => by
      obtain rfl : e = [] := List.eq_nil_of_length_eq_zero (mem_walks.1 he).1
      simp [parity]

/-- The walk along the second edge and back along the first, again and again. -/
def zigzag : Bool → ℕ → List (segment 2).Dart
  | _, 0 => []
  | false, n + 1 => ⟨false, true, (1 : Fin 2)⟩ :: zigzag true n
  | true, n + 1 => ⟨true, false, (0 : Fin 2)⟩ :: zigzag false n

/-- Functions of winding number zero: the ideal is never everything. -/
theorem basicIdeal_winding_ne_top (k : ℕ) : windingOperations.basicIdeal k ≠ ⊤ := by
  obtain _ | _ | m := k
  · intro h
    exact (chargeOperations_isSubfactor winding winding_rev).empty_ne_zero false
      ((Submodule.mem_bot ℂ).1 (show _ ∈ windingOperations.basicIdeal 0 by
        rw [h]; exact Submodule.mem_top))
  · intro h
    have h0 : windingOperations.unit false 1 = 0 := (Submodule.mem_bot ℂ).1
      (show _ ∈ windingOperations.basicIdeal 1 by rw [h]; exact Submodule.mem_top)
    have h1 := segment_unit_apply (n := 1) (P := [⟨false, true, (0 : Fin 2)⟩])
      (B := [⟨true, false, (0 : Fin 2)⟩]) rfl rfl (by simp [IsWalk])
    have hv : ((windingOperations.unit false 1 : chargeSpace winding (false, 1)) :
        SegmentSpace (false, 1)) = segmentOperations.unit false 1 := by
      simp only [Operations.unit, chargeOperations, val_restrictOperations_act]
      exact congrArg _ (funext nofun)
    rw [← hv, h0] at h1
    simp [revWalk, Dart.rev] at h1
    exact h1 rfl
  · refine basicIdeal_ne_top winding winding_rev (P := zigzag false (m + 2)) ?_ ?_ fun e he => ?_
    all_goals
      have hz : ∀ n v, (zigzag v n).length = n ∧ IsWalk Dart.src Dart.dst v (zigzag v n) ∧
          endV Dart.dst v (zigzag v n) = ShadedPlanar.shade v n ∧
          ((n : ℤ) + if v then 0 else 1) / 2 = ((zigzag v n).map winding).sum := by
        intro n
        induction n with
        | zero => intro v; cases v <;> simp [zigzag, ShadedPlanar.shade]
        | succ n ih =>
          intro v
          obtain ⟨h1, h2, h3, h4⟩ := ih (!v)
          cases v
          all_goals simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
            if_false] at h1 h2 h3 h4
          all_goals simp [zigzag, winding, h1, h2, h3, ← h4, ShadedPlanar.shade, Nat.bodd_succ]
          all_goals omega
    · exact (hz _ _).1
    · exact (hz _ _).2.1
    · obtain ⟨he1, he2⟩ := mem_walks.1 he
      have hlow : ∀ (l : List (segment 2).Dart) (v : Bool), IsWalk Dart.src Dart.dst v l →
          -((l.length : ℤ) + if v then 1 else 0) ≤ 2 * (l.map winding).sum := by
        intro l
        induction l with
        | nil => intro v _; cases v <;> simp
        | cons d l ih =>
          intro v hd
          obtain ⟨a, b, i⟩ := d
          obtain ⟨rfl, hl⟩ := (isWalk_cons _ _ _).1 hd
          have h := ih b hl
          cases a <;> cases b <;> first
            | exact i.elim0
            | (simp only [if_true, Bool.false_eq_true, if_false] at h
               have hi : (i : ℕ) ≤ 1 := by
                 have : (i : ℕ) < 2 := i.isLt
                 omega
               simp [winding]
               omega)
      have h1 := hlow e _ he2
      rw [(hz _ _).2.2.1, he1] at h1
      have h4 := (hz (m + 2) false).2.2.2
      simp only [List.map_append, List.sum_append, ← h4, Bool.false_eq_true, if_false]
      push_cast
      split_ifs at h1 <;> omega

/-- The numbers of the edges along a list. -/
def indices (l : List (segment 2).Dart) : List ℕ :=
  l.map fun d => (d.index : ℕ)

/-- The first outer factor of the unit of depth three. -/
def leftFactor (p q : Fin 2) : chargeSpace parity (false, 2) :=
  ⟨fun l => match indices l.1.2 with
    | [i, j, k, e] => if i = p ∧ j = q ∧ (i + j + k + e) % 2 = 0 then 1 else 0
    | _ => 0, fun l hl => by
    dsimp only at hl
    split at hl
    case h_2 => exact absurd rfl hl
    case h_1 i j k e he =>
      split_ifs at hl with hc
      · have : (((i + j + k + e : ℕ)) : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hc.2.2)
        have hs : (l.1.2.map parity).sum = (((indices l.1.2).sum : ℕ) : ZMod 2) := by
          unfold parity
          simp [indices, Nat.cast_list_sum, List.map_map, Function.comp_def]
        rw [hs, he]
        simpa [add_assoc] using this
      · exact absurd rfl hl⟩

/-- The second outer factor of the unit of depth three. -/
def rightFactor (p q : Fin 2) : chargeSpace parity (false, 2) :=
  ⟨fun l => match indices l.1.2 with
    | [e, k, j, i] => if i = p ∧ j = q ∧ (e + k + j + i) % 2 = 0 then 1 else 0
    | _ => 0, fun l hl => by
    dsimp only at hl
    split at hl
    case h_2 => exact absurd rfl hl
    case h_1 i j k e he =>
      split_ifs at hl with hc
      · have : (((i + j + k + e : ℕ)) : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hc.2.2)
        have hs : (l.1.2.map parity).sum = (((indices l.1.2).sum : ℕ) : ZMod 2) := by
          unfold parity
          simp [indices, Nat.cast_list_sum, List.map_map, Function.comp_def]
        rw [hs, he]
        simpa [add_assoc] using this
      · exact absurd rfl hl⟩

/-- Functions of even charge: the unit of depth three is in the ideal. -/
theorem unit_mem_basicIdeal_parity_three :
    parityOperations.unit false 3 ∈ parityOperations.basicIdeal 3 := by
  have hsum : parityOperations.unit false 3 = ∑ p : Fin 2, ∑ q : Fin 2, (2 : ℂ) •
      parityOperations.mul (parityOperations.mul (parityOperations.incl (leftFactor p q))
        (parityOperations.jonesProjection 1)) (parityOperations.incl (rightFactor p q)) := by
    classical
    refine Subtype.ext (embLoop_injective segment_pos segment_eigen (false, 3) ?_)
    refine DartGraph.ext_loops (embLoop_mem segment_pos segment_eigen _ _)
      (embLoop_mem segment_pos segment_eigen _ _) fun v l hl => ?_
    obtain rfl : v = false := hl.col_eq
    obtain ⟨P, B, rfl, hP, hB⟩ := DartGraph.exists_split (p := 3) (q := 3)
      (show l.length = 3 + 3 from hl.length_eq)
    obtain ⟨hwP, hwB⟩ := (isWalk_append _ _ _).1 hl.isWalk
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [chargeOperations, val_restrictOperations_mul]
    refine (segment_unit_apply hP hB hwP).trans (Eq.symm ?_)
    have hjp : ((parityOperations.jonesProjection 1 : chargeSpace parity (false, 3)) :
        SegmentSpace (false, 3)) = segmentOperations.jonesProjection 1 := by
      have hc := Operations.loopParameter_of_isSubfactor _
        (chargeOperations_isSubfactor parity parity_rev)
      simp only [Operations.jonesProjection, Submodule.coe_smul,
        segmentOperations.loopParameter_of_isSubfactor segmentOperations_isSubfactor, hc]
      exact congrArg (((2 : ℝ) : ℂ)⁻¹ • ·)
        (congrArg (segmentOperations.act (Picture.capCup false 1)) (funext nofun))
    have key := fun p q => segment_sandwich_apply (m := 1) (leftFactor p q).1 (rightFactor p q).1
      hP hB
    refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_).trans ?_
      (b := ∑ p : Fin 2, ∑ q : Fin 2, ∑ e ∈ walks Dart.src Dart.dst (endV Dart.dst false P) 1,
        segmentEmb (false, 2) (leftFactor p q).1 false (P ++ e) *
          segmentEmb (false, 2) (rightFactor p q).1 false (revWalk Dart.rev e ++ B))
    · refine Eq.trans ?_ ((congrArg ((2 : ℂ) * ·) (key p q)).trans (by ring))
      rw [← hjp]
      rfl
    have dart : ∀ {d : (segment 2).Dart}, d.src = false → ∃ i : Fin 2, d = edge i := by
      rintro ⟨a, b, i⟩ rfl
      cases b
      · exact i.elim0
      · exact ⟨i, rfl⟩
    have dart' : ∀ {d : (segment 2).Dart}, d.src = true → ∃ i : Fin 2, d = (edge i).rev := by
      rintro ⟨a, b, i⟩ rfl
      cases b
      · exact ⟨i, rfl⟩
      · exact i.elim0
    match P, hP, B, hB, hwP, hwB, hl with
    | [d₀, d₁, d₂], _, [d₃, d₄, d₅], _, hwP, hwB, hl =>
      simp only [isWalk_cons] at hwP
      obtain ⟨h0, h1, h2, -⟩ := hwP
      obtain ⟨i₀, rfl⟩ := dart h0
      obtain ⟨i₁, rfl⟩ := dart' h1
      obtain ⟨i₂, rfl⟩ := dart h2
      simp only [isWalk_cons] at hwB
      obtain ⟨h3, h4, h5, -⟩ := hwB
      obtain ⟨i₃, rfl⟩ := dart' h3
      obtain ⟨i₄, rfl⟩ := dart h4
      obtain ⟨i₅, rfl⟩ := dart' h5
      have hend : endV Dart.dst false [edge i₀, (edge i₁).rev, edge i₂] = true := rfl
      have hwalks : ∀ f : List (segment 2).Dart → ℂ,
          ∑ e ∈ walks Dart.src Dart.dst true 1, f e = ∑ k : Fin 2, f [(edge k).rev] := fun f => by
        rw [sum_walks_succ]
        refine (sum_darts true
          (fun d => ∑ l ∈ walks Dart.src Dart.dst d.dst 0, f (d :: l))).trans ?_
        simp only [sum_walks_zero, ← Finset.univ_sigma_univ, Finset.sum_sigma, Fintype.sum_bool]
        have : IsEmpty (Fin ((segment 2).adj true true)) := Fin.isEmpty
        rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        rfl
      have hL : ∀ (f : SegmentSpace (false, 2)) (i j k e : Fin 2),
          segmentEmb (false, 2) f false [edge i, (edge j).rev, edge k, (edge e).rev] =
            f ⟨(false, [edge i, (edge j).rev, edge k, (edge e).rev]),
              rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := fun f i j k e =>
        embLoop_apply segment_pos segment_eigen f
          ⟨(false, [edge i, (edge j).rev, edge k, (edge e).rev]),
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hrev : ∀ k : Fin 2, revWalk Dart.rev [(edge k).rev] = [edge k] := fun k => rfl
      have hidx : ∀ k : Fin 2, ((edge k).index : ℕ) = k ∧ (((edge k).rev).index : ℕ) = k :=
        fun k => ⟨rfl, rfl⟩
      rw [hend]
      refine (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hwalks _).trans ?_
      simp only [hrev, List.cons_append, List.nil_append]
      simp only [hL, leftFactor, rightFactor, indices, List.map_cons, List.map_nil, hidx]
      have hiff : ([(edge i₃).rev, edge i₄, (edge i₅).rev] : List (segment 2).Dart) =
          revWalk Dart.rev [edge i₀, (edge i₁).rev, edge i₂] ↔
            i₃ = i₂ ∧ i₄ = i₁ ∧ i₅ = i₀ := by
        constructor
        · intro e
          have h := congrArg indices e
          simp only [indices, revWalk, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, Dart.rev_rev, hidx,
            List.cons.injEq, and_true] at h
          exact ⟨Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2⟩
        · rintro ⟨rfl, rfl, rfl⟩; rfl
      rw [if_congr hiff rfl rfl]
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases i₄ <;>
        fin_cases i₅ <;> simp [Fin.sum_univ_two]
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)

end PlanarEmbedding

end
