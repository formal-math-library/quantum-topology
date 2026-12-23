import Canon.Skein.Spider.CombinatorialA1

/-!
# Tests for the combinatorial `A₁` spider

The three kinds of operation of `Spider.combinatorialA1Spider` are computed on basis webs and on
concrete webs of two, four and six points: rotations, joins, and the stitches at every pair of
adjacent boundary points, with the factor `a` exactly when the stitch closes a loop. The stitch
is compared with the library's `Spider.CrossinglessMatching.capAt`, and the rotation and the join
with the operations of `a1Spider`.
-/

namespace Spider.CombinatorialA1Sanity

open Spider Spider.CrossinglessMatching

/-- The one strand `0↔1` on two points. -/
def strand : CrossinglessMatching 2 :=
  ⟨![1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔1, 2↔3` of four points. -/
def par4 : CrossinglessMatching 4 :=
  ⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The nested matching `0↔3, 1↔2` of four points. -/
def nest4 : CrossinglessMatching 4 :=
  ⟨![3, 2, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔1, 2↔5, 3↔4` of six points. -/
def m6 : CrossinglessMatching 6 :=
  ⟨![1, 0, 5, 4, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The nested matching `0↔5, 1↔4, 2↔3` of six points. -/
def nest6 : CrossinglessMatching 6 :=
  ⟨![5, 4, 3, 2, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔3, 1↔2, 4↔5` of six points. -/
def m6' : CrossinglessMatching 6 :=
  ⟨![3, 2, 1, 0, 5, 4], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔5, 1↔2, 3↔4` of six points. -/
def u6 : CrossinglessMatching 6 :=
  ⟨![5, 2, 1, 4, 3, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔1, 2↔3, 4↔5` of six points. -/
def par6 : CrossinglessMatching 6 :=
  ⟨![1, 0, 3, 2, 5, 4], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- The matching `0↔5, 1↔2, 3↔4, 6↔7` of eight points, which no rotation by fewer than eight
steps brings back. -/
def w8 : CrossinglessMatching 8 :=
  ⟨![5, 2, 1, 4, 3, 0, 7, 6], by intro i; fin_cases i <;> rfl, by decide, by decide +kernel⟩

/-- The matching `0↔7, 1↔6, 2↔3, 4↔5` of eight points. -/
def w8' : CrossinglessMatching 8 :=
  ⟨![7, 6, 3, 2, 5, 4, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide +kernel⟩

/-- The web space `W_0` is one-dimensional: its one basis web is the empty disc. -/
theorem finrank_webSpace_zero : Module.finrank ℚ (WebSpace ℚ 0) = 1 := by
  have : Nat.card (CrossinglessMatching 0) = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun _ _ => CrossinglessMatching.ext (funext fun i => i.elim0)⟩, ⟨rainbow 0⟩⟩
  exact (Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne).trans this

/-! ### Rotation -/

section Rotation

variable (R : Type*) [CommRing R] (a : R)

/-- The rotation by `r` steps turns a basis web by `r` steps and keeps its coefficient. -/
theorem rotation_single (n r : ℕ) (b : CrossinglessMatching n) (c : R) :
    (combinatorialA1Spider R a).1 n r (Finsupp.single b c) =
      Finsupp.single (turn^[r] b) c := by
  simp [combinatorialA1Spider, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The rotation by no step is the identity. -/
theorem rotation_zero (n : ℕ) : (combinatorialA1Spider R a).1 n 0 = LinearMap.id := by
  refine Finsupp.lhom_ext fun b c => ?_
  rw [rotation_single]; rfl

/-- Rotating by `r + s` steps is rotating by `s` steps and then by `r` steps. -/
theorem rotation_add (n r s : ℕ) :
    (combinatorialA1Spider R a).1 n (r + s) =
      (combinatorialA1Spider R a).1 n r ∘ₗ (combinatorialA1Spider R a).1 n s := by
  refine Finsupp.lhom_ext fun b c => ?_
  rw [LinearMap.comp_apply, rotation_single, rotation_single, rotation_single,
    Function.iterate_add_apply]

end Rotation

/-- After `r` rotation steps the point `i + r` is matched with the point `p + r`, where `p` was
the partner of `i`; the numbers are taken around the circle. -/
theorem partner_iterate_turn {n : ℕ} (m : CrossinglessMatching n) (r : ℕ) (i : Fin n) :
    (turn^[r] m).partner ((finRotate n)^[r] i) = (finRotate n)^[r] (m.partner i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    change finRotate n ((turn^[r] m).partner ((finRotate n).symm (finRotate n _))) = _
    rw [Equiv.symm_apply_apply, ih]

/-- Going `r` steps around a circle of `n + 1` points from the point `x` leads to the point
`(x + r) % (n + 1)`. -/
theorem val_iterate_finRotate (n r : ℕ) (x : Fin (n + 1)) :
    (((finRotate (n + 1))^[r] x : Fin (n + 1)) : ℕ) = (x + r) % (n + 1) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
    simp [Nat.add_assoc]

/-- A full turn of the `n` boundary points brings every basis web back. -/
theorem iterate_turn_self {n : ℕ} (m : CrossinglessMatching n) : turn^[n] m = m := by
  rcases n with _ | n
  · rfl
  have key (x : Fin (n + 1)) : (finRotate (n + 1))^[n + 1] x = x := by
    apply Fin.ext
    rw [val_iterate_finRotate, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  refine CrossinglessMatching.ext (funext fun i => ?_)
  have := partner_iterate_turn m (n + 1) i
  rwa [key, key] at this

/-- A full turn is the identity map of the web space. -/
theorem rotation_full_turn (R : Type*) [CommRing R] (a : R) (n : ℕ) :
    (combinatorialA1Spider R a).1 n n = LinearMap.id := by
  refine Finsupp.lhom_ext fun b c => ?_
  rw [rotation_single, iterate_turn_self]; rfl

/-- One rotation step moves every point to the next one: twice the nested web `0↔5, 1↔4, 2↔3`
goes to twice `0↔1, 2↔5, 3↔4` (`0↔5` becomes `1↔0`, `1↔4` becomes `2↔5`, `2↔3` becomes
`3↔4`). -/
theorem rotation_nest6 (a : ℚ) :
    (combinatorialA1Spider ℚ a).1 6 1 (Finsupp.single nest6 2) = Finsupp.single m6 2 := by
  rw [rotation_single]
  refine congrArg (fun m => Finsupp.single m (2 : ℚ))
    (CrossinglessMatching.ext (funext fun i => ?_))
  revert i; decide +kernel

/-- The web `0↔1, 2↔5, 3↔4` of six points is turned into `0↔3, 1↔2, 4↔5` by one step, into
`0↔5, 1↔4, 2↔3` by two steps and into itself by three steps. -/
theorem rotation_m6 (a : ℚ) :
    (combinatorialA1Spider ℚ a).1 6 1 (Finsupp.single m6 1) = Finsupp.single m6' 1 ∧
      (combinatorialA1Spider ℚ a).1 6 2 (Finsupp.single m6 1) = Finsupp.single nest6 1 ∧
      (combinatorialA1Spider ℚ a).1 6 3 (Finsupp.single m6 1) = Finsupp.single m6 1 := by
  rw [rotation_single, rotation_single, rotation_single]
  refine ⟨congrArg (fun m => Finsupp.single m (1 : ℚ))
    (CrossinglessMatching.ext (funext fun i => ?_)), congrArg (fun m => Finsupp.single m (1 : ℚ))
    (CrossinglessMatching.ext (funext fun i => ?_)), congrArg (fun m => Finsupp.single m (1 : ℚ))
    (CrossinglessMatching.ext (funext fun i => ?_))⟩ <;> revert i <;> decide +kernel

/-- One rotation step of the web `0↔5, 1↔2, 3↔4, 6↔7` of eight points gives
`1↔6, 2↔3, 4↔5, 7↔0`, and no turn by `1, …, 7` steps gives the web back. -/
theorem rotation_w8 (a : ℚ) :
    (combinatorialA1Spider ℚ a).1 8 1 (Finsupp.single w8 1) = Finsupp.single w8' 1 ∧
      ∀ r : Fin 8, (combinatorialA1Spider ℚ a).1 8 r (Finsupp.single w8 1) = Finsupp.single w8 1 →
        r = 0 := by
  refine ⟨?_, fun r h => ?_⟩
  · rw [rotation_single]
    exact congrArg (fun m => Finsupp.single m (1 : ℚ))
      (CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel))
  · rw [rotation_single] at h
    have h' := congrArg (fun m : CrossinglessMatching 8 => m.partner)
      (Finsupp.single_left_injective one_ne_zero h)
    clear h
    revert h' r
    decide +kernel

/-- The one-step turn is the library's `rotate`. -/
theorem turn_eq_rotate {n : ℕ} :
    (turn : CrossinglessMatching n → CrossinglessMatching n) = rotate :=
  rfl

/-- The rotation is the library's `rotateLin`. -/
theorem rotation_eq_rotateLin (R : Type*) [CommRing R] (a : R) (n r : ℕ) :
    (combinatorialA1Spider R a).1 n r = rotateLin R n r :=
  rfl

/-- The rotation of the spider `a1Spider`, which brings the last `t.length` points in front, is
the rotation by `t.length` steps, up to the identification of the index `(s * t).length` with
`(t * s).length`. -/
theorem rotation_eq_a1Spider_rotate (R : Type*) [CommRing R] (a : R) (s t : FreeMonoid Unit)
    (x : WebSpace R (s * t).length) :
    (a1Spider R a).rotate s t x =
      castLin R (by simp only [FreeMonoid.length_mul, add_comm])
        ((combinatorialA1Spider R a).1 (s * t).length t.length x) :=
  rfl

/-! ### Join -/

section Join

variable (R : Type*) [CommRing R] (a : R)

/-- The join of two basis webs is the basis web with the points of the first followed by the
points of the second, and the coefficients multiply. -/
theorem join_single (m k : ℕ) (b : CrossinglessMatching m) (b' : CrossinglessMatching k)
    (c c' : R) :
    (combinatorialA1Spider R a).2.1 m k (Finsupp.single b c) (Finsupp.single b' c') =
      Finsupp.single (b.juxtapose b') (c * c') := by
  simp [combinatorialA1Spider, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Two basis webs side by side are the library's `join` of them. -/
theorem juxtapose_eq_join {k l : ℕ} (b : CrossinglessMatching k) (b' : CrossinglessMatching l) :
    b.juxtapose b' = b.join b' :=
  rfl

/-- The join agrees with the join of the spider `a1Spider`, whose web spaces are indexed by the
words in one letter, up to the identification of the index `(s * t).length` with
`s.length + t.length`. -/
theorem join_eq_a1Spider_join (s t : FreeMonoid Unit) (x : WebSpace R s.length)
    (y : WebSpace R t.length) :
    (a1Spider R a).join s t x y =
      castLin R (FreeMonoid.length_mul s t).symm
        ((combinatorialA1Spider R a).2.1 s.length t.length x y) := by
  change (Finsupp.linearCombination R fun m₁ : CrossinglessMatching s.length =>
    Finsupp.linearCombination R fun m₂ : CrossinglessMatching t.length =>
      Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul s t).symm) (1 : R)) x y = _
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single b c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single b' c' =>
      rw [join_single, juxtapose_eq_join]
      simp [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]

end Join

/-- Twice the strand joined with three times the nested web of four points is six times the web
`0↔1, 2↔5, 3↔4`; joined in the other order they give six times `0↔3, 1↔2, 4↔5`. -/
theorem join_strand_nest4 (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.1 2 4 (Finsupp.single strand 2) (Finsupp.single nest4 3) =
        Finsupp.single m6 6 ∧
      (combinatorialA1Spider ℚ a).2.1 4 2 (Finsupp.single nest4 3) (Finsupp.single strand 2) =
        Finsupp.single m6' 6 := by
  rw [join_single, join_single]
  have h1 : strand.juxtapose nest4 = m6 :=
    CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel)
  have h2 : nest4.juxtapose strand = m6' :=
    CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel)
  rw [h1, h2]
  norm_num

/-- The join is bilinear: on sums of basis webs it gives all four joins. -/
theorem join_add_add (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.1 2 4 (Finsupp.single strand 1 + Finsupp.single strand 1)
        (Finsupp.single nest4 1 + Finsupp.single par4 1) =
      Finsupp.single (strand.juxtapose nest4) 2 + Finsupp.single (strand.juxtapose par4) 2 := by
  simp only [map_add, LinearMap.add_apply, join_single, mul_one]
  rw [← Finsupp.single_add, ← Finsupp.single_add]
  norm_num

/-! ### Stitch -/

section Stitch

variable (R : Type*) [CommRing R] (a : R)

/-- The two points `j`, `j + 1` stand in front after the turn `toFront` exactly when the web
matches them with each other: the loop test of the stitch is the test `partner j = j + 1`
(the sum in `Fin (n + 2)`, so that the point after the last one is `0`). -/
theorem toFront_partner_zero_eq_one_iff {n : ℕ} (b : CrossinglessMatching (n + 2))
    (j : Fin (n + 2)) : (b.toFront j).partner 0 = 1 ↔ b.partner j = j + 1 := by
  have h0 : (finRotate (n + 2))^[n + 2 - j] j = 0 := by
    apply Fin.ext
    rw [val_iterate_finRotate]
    have := j.isLt
    rw [show (j : ℕ) + (n + 2 - j) = n + 1 + 1 by omega]
    simp
  have h1 : (finRotate (n + 2))^[n + 2 - j] (j + 1) = 1 := by
    rw [← finRotate_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', h0,
      finRotate_apply, zero_add]
  have key := partner_iterate_turn b (n + 2 - j) j
  rw [h0] at key
  unfold toFront
  rw [key]
  exact ⟨fun h => (finRotate (n + 2)).injective.iterate _ (h.trans h1.symm),
    fun h => by rw [h, h1]⟩

/-- The stitch of a basis web whose points `j`, `j + 1` are matched with each other removes the
loop and multiplies by `a`. -/
theorem stitch_single_of_partner_eq (n : ℕ) (j : Fin (n + 2)) (b : CrossinglessMatching (n + 2))
    (h : b.partner j = j + 1) (c : R) :
    (combinatorialA1Spider R a).2.2 n j (Finsupp.single b c) =
      Finsupp.single (b.stitch j) (a * c) := by
  have h' := (toFront_partner_zero_eq_one_iff b j).2 h
  simp [combinatorialA1Spider, h', Finsupp.smul_single, mul_comm]

/-- The stitch of a basis web whose points `j`, `j + 1` are not matched with each other is a
basis web again, with the same coefficient. -/
theorem stitch_single_of_partner_ne (n : ℕ) (j : Fin (n + 2)) (b : CrossinglessMatching (n + 2))
    (h : b.partner j ≠ j + 1) (c : R) :
    (combinatorialA1Spider R a).2.2 n j (Finsupp.single b c) = Finsupp.single (b.stitch j) c := by
  have h' := (toFront_partner_zero_eq_one_iff b j).not.2 h
  simp [combinatorialA1Spider, h', Finsupp.smul_single]

/-- Stitching the one strand at either pair of adjacent points closes a loop: the result is `a`
times the empty web. -/
theorem stitch_strand (j : Fin 2) :
    (combinatorialA1Spider R a).2.2 0 j (Finsupp.single strand 1) =
      Finsupp.single (rainbow 0) a := by
  rw [stitch_single_of_partner_eq R a 0 j strand (by revert j; decide), mul_one]
  exact congrArg (fun m => Finsupp.single m a) (CrossinglessMatching.ext (funext fun i => i.elim0))

/-- The first stitch is the library's `capMatching`. -/
theorem stitchFirst_eq_capMatching {n : ℕ} (b : CrossinglessMatching (n + 2)) :
    b.stitchFirst = b.capMatching :=
  rfl

/-- At the pairs `j`, `j + 1` with `j ≤ n` the stitch is the library's `capAt`. -/
theorem stitch_eq_capAt (n : ℕ) (j : Fin (n + 2)) (hj : (j : ℕ) ≤ n) :
    (combinatorialA1Spider R a).2.2 n j = capAt R a n j := by
  refine Finsupp.lhom_ext fun b c => ?_
  have hmod : (j : ℕ) % (n + 1) = j := Nat.mod_eq_of_lt (by omega)
  by_cases h : (rotate^[n + 2 - (j : ℕ)] b).partner 0 = 1 <;>
    simp [combinatorialA1Spider, capAt, capFront, rotateLin, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.smul_single, stitch, toFront, hmod,
      stitchFirst_eq_capMatching, turn_eq_rotate, h]

/-- At the pair of the last point with the point `0` the library's `capAt` turns the result one
step further than the stitch, which numbers the remaining points from the point `1`. -/
theorem rotation_stitch_last_eq_capAt (n : ℕ) :
    (combinatorialA1Spider R a).1 n 1 ∘ₗ (combinatorialA1Spider R a).2.2 n (Fin.last (n + 1)) =
      capAt R a n (n + 1) := by
  refine Finsupp.lhom_ext fun b c => ?_
  have hfull (x : CrossinglessMatching n) : rotate^[n] x = x := iterate_turn_self x
  by_cases h : b.rotate.partner 0 = 1 <;>
    simp [combinatorialA1Spider, capAt, capFront, rotateLin, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.smul_single, stitch, toFront,
      stitchFirst_eq_capMatching, turn_eq_rotate, h, hfull]

/-- The stitch of the spider `a1Spider` along one letter, `stitchLin R a 1 m`, is the stitch at
the first two points, up to the identifications of the indices `1 + 1 + m` with `0 + 0 + m + 2`
and `0 + 0 + m` with `m`. -/
theorem stitchLin_one_eq_stitch (m : ℕ) :
    stitchLin R a 1 m =
      castLin R (by omega) ∘ₗ (combinatorialA1Spider R a).2.2 (0 + 0 + m) 0 ∘ₗ
        castLin R (by omega) := by
  rw [stitch_eq_capAt R a (0 + 0 + m) 0 (Nat.zero_le _)]
  rfl

end Stitch

/-- The strands of a web that do not end at the first two points stay away from them after the
first stitch as well: the end that `stitchEnd` finds for a point `i ≥ 2` is again `≥ 2`. -/
theorem two_le_stitchEnd {n : ℕ} (m : CrossinglessMatching (n + 2)) {i : Fin (n + 2)}
    (hi : 2 ≤ (i : ℕ)) : 2 ≤ (m.stitchEnd i : ℕ) := by
  have h0 := m.ne_self 0
  have h1 := m.ne_self 1
  have hi0 := m.involutive i
  have h10 := m.involutive 1
  have h00 := m.involutive 0
  unfold stitchEnd
  split_ifs with ha hb
  · rw [ha] at hi0
    by_contra hc
    have : m.partner 1 = 0 := by
      apply Fin.ext
      have := Fin.val_ne_of_ne h1
      simp only [Fin.val_zero, Fin.val_one] at this ⊢
      omega
    rw [this, hi0] at h10
    rw [h10] at hi
    simp at hi
  · rw [hb] at hi0
    by_contra hc
    have : m.partner 0 = 1 := by
      apply Fin.ext
      have := Fin.val_ne_of_ne h0
      simp only [Fin.val_zero, Fin.val_one] at this ⊢
      omega
    rw [this, hi0] at h00
    rw [h00] at hi
    simp at hi
  · have := Fin.val_ne_of_ne ha
    have := Fin.val_ne_of_ne hb
    simp only [Fin.val_zero, Fin.val_one] at *
    omega

/-- The basis webs left of `0↔1, 2↔5, 3↔4` by the stitches at its six pairs of adjacent points:
`0↔3, 1↔2` at the pairs `0, 1` and `1, 2`, and `0↔1, 2↔3` at the four others. -/
theorem stitch_m6_webs :
    m6.stitch 0 = nest4 ∧ m6.stitch 1 = nest4 ∧ m6.stitch 2 = par4 ∧ m6.stitch 3 = par4 ∧
      m6.stitch 4 = par4 ∧ m6.stitch 5 = par4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel)

/-- The six stitches of the web `0↔1, 2↔5, 3↔4`: the pairs `0, 1` and `3, 4` are matched, so
there the stitch closes a loop and the factor `a` appears; at the other four pairs two strands
are linked into one and there is no factor. -/
theorem stitch_m6 (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.2 4 0 (Finsupp.single m6 1) = Finsupp.single nest4 a ∧
      (combinatorialA1Spider ℚ a).2.2 4 1 (Finsupp.single m6 1) = Finsupp.single nest4 1 ∧
      (combinatorialA1Spider ℚ a).2.2 4 2 (Finsupp.single m6 1) = Finsupp.single par4 1 ∧
      (combinatorialA1Spider ℚ a).2.2 4 3 (Finsupp.single m6 1) = Finsupp.single par4 a ∧
      (combinatorialA1Spider ℚ a).2.2 4 4 (Finsupp.single m6 1) = Finsupp.single par4 1 ∧
      (combinatorialA1Spider ℚ a).2.2 4 5 (Finsupp.single m6 1) = Finsupp.single par4 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := stitch_m6_webs
  rw [stitch_single_of_partner_eq ℚ a 4 0 m6 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 4 1 m6 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 4 2 m6 (by decide +kernel),
    stitch_single_of_partner_eq ℚ a 4 3 m6 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 4 4 m6 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 4 5 m6 (by decide +kernel), h0, h1, h2, h3, h4, h5, mul_one]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stitch of the nested web `0↔5, 1↔4, 2↔3` at the pair of the last point `5` with the
point `0`, which the web matches: the loop is removed with the factor `a`, and the points
`1, 2, 3, 4` that are left carry `0↔3, 1↔2`. -/
theorem stitch_nest6_last (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.2 4 5 (Finsupp.single nest6 1) = Finsupp.single nest4 a := by
  rw [stitch_single_of_partner_eq ℚ a 4 5 nest6 (by decide +kernel), mul_one]
  exact congrArg (fun m => Finsupp.single m a)
    (CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel))

/-- The basis webs left of `0↔5, 1↔2, 3↔4, 6↔7` by the stitches at its eight pairs of adjacent
points. -/
theorem stitch_w8_webs :
    w8.stitch 0 = m6' ∧ w8.stitch 1 = m6' ∧ w8.stitch 2 = m6' ∧ w8.stitch 3 = m6' ∧
      w8.stitch 4 = m6' ∧ w8.stitch 5 = u6 ∧ w8.stitch 6 = u6 ∧ w8.stitch 7 = par6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel)

/-- The eight stitches of the web `0↔5, 1↔2, 3↔4, 6↔7`, which has no symmetry: the factor `a`
appears exactly at its matched pairs `1, 2`, `3, 4` and `6, 7`; at the pair `5, 6` the strands
`0↔5` and `6↔7` are linked into `0↔7`, and at the pair `7, 0` of the last point with the first
the strands `6↔7` and `0↔5` are linked into `5↔6`, the points `1, …, 6` left being numbered
`0, …, 5`. -/
theorem stitch_w8 (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.2 6 0 (Finsupp.single w8 1) = Finsupp.single m6' 1 ∧
      (combinatorialA1Spider ℚ a).2.2 6 1 (Finsupp.single w8 1) = Finsupp.single m6' a ∧
      (combinatorialA1Spider ℚ a).2.2 6 2 (Finsupp.single w8 1) = Finsupp.single m6' 1 ∧
      (combinatorialA1Spider ℚ a).2.2 6 3 (Finsupp.single w8 1) = Finsupp.single m6' a ∧
      (combinatorialA1Spider ℚ a).2.2 6 4 (Finsupp.single w8 1) = Finsupp.single m6' 1 ∧
      (combinatorialA1Spider ℚ a).2.2 6 5 (Finsupp.single w8 1) = Finsupp.single u6 1 ∧
      (combinatorialA1Spider ℚ a).2.2 6 6 (Finsupp.single w8 1) = Finsupp.single u6 a ∧
      (combinatorialA1Spider ℚ a).2.2 6 7 (Finsupp.single w8 1) = Finsupp.single par6 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := stitch_w8_webs
  rw [stitch_single_of_partner_ne ℚ a 6 0 w8 (by decide +kernel),
    stitch_single_of_partner_eq ℚ a 6 1 w8 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 6 2 w8 (by decide +kernel),
    stitch_single_of_partner_eq ℚ a 6 3 w8 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 6 4 w8 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 6 5 w8 (by decide +kernel),
    stitch_single_of_partner_eq ℚ a 6 6 w8 (by decide +kernel),
    stitch_single_of_partner_ne ℚ a 6 7 w8 (by decide +kernel),
    h0, h1, h2, h3, h4, h5, h6, h7, mul_one]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stitch is linear: on the web `0↔1, 2↔5, 3↔4` plus `0↔5, 1↔4, 2↔3` the stitch at the
first two points gives `a` times `0↔3, 1↔2` (a loop) plus `0↔1, 2↔3` (no loop). -/
theorem stitch_m6_add_nest6 (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.2 4 0 (Finsupp.single m6 1 + Finsupp.single nest6 1) =
      Finsupp.single nest4 a + Finsupp.single par4 1 := by
  rw [map_add, (stitch_m6 a).1, stitch_single_of_partner_ne ℚ a 4 0 nest6 (by decide +kernel)]
  exact congrArg (fun m => Finsupp.single nest4 a + Finsupp.single m (1 : ℚ))
    (CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel))

/-- The parameter matters: the spiders with parameters `2` and `3` stitch the web
`0↔1, 2↔5, 3↔4` differently at its first two points, and neither forgets the loop. -/
theorem stitch_m6_parameter :
    (combinatorialA1Spider ℚ 2).2.2 4 0 (Finsupp.single m6 1) ≠
        (combinatorialA1Spider ℚ 3).2.2 4 0 (Finsupp.single m6 1) ∧
      (combinatorialA1Spider ℚ 2).2.2 4 0 (Finsupp.single m6 1) ≠ Finsupp.single nest4 1 := by
  rw [(stitch_m6 2).1, (stitch_m6 3).1]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · have := Finsupp.single_injective nest4 h
      norm_num at this

/-- A closed loop is worth `a`: joining two strands and stitching twice, at the first two points
each time, gives `a * a` times the empty web. -/
theorem stitch_stitch_join_strand (a : ℚ) :
    (combinatorialA1Spider ℚ a).2.2 0 0 ((combinatorialA1Spider ℚ a).2.2 2 0
        ((combinatorialA1Spider ℚ a).2.1 2 2 (Finsupp.single strand 1) (Finsupp.single strand 1))) =
      Finsupp.single (rainbow 0) (a * a) := by
  rw [join_single, stitch_single_of_partner_eq ℚ a 2 0 _ (by decide +kernel)]
  have h : (strand.juxtapose strand).stitch 0 = strand :=
    CrossinglessMatching.ext (funext fun i => by revert i; decide +kernel)
  rw [h, stitch_single_of_partner_eq ℚ a 0 0 strand (by decide)]
  have h' : strand.stitch 0 = rainbow 0 := CrossinglessMatching.ext (funext fun i => i.elim0)
  rw [h', mul_one, mul_one]

end Spider.CombinatorialA1Sanity
