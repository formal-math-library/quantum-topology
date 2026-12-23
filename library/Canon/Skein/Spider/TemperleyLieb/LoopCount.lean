import Canon.Skein.Spider.TemperleyLieb

open Spider Spider.CrossinglessMatching

universe u

namespace Spider.LoopCount

variable (R : Type u) [CommRing R]

/-- `⟪D⟫ w`: the value of a web `w` in the linear spider `D`; at `D = a1Spider R δ` this is, up to
eta, the body `(a1Spider R δ).toSpiderData.compoundWeb (fun _ => PEmpty.elim) w` fixed for `a1Web`
(a notation only: this module declares no second). -/
local notation:max "⟪" D "⟫" =>
  SpiderData.compoundWeb (LinearSpiderData.toSpiderData D) (fun _ l => PEmpty.elim l)

/-- The closed loop `σ_{x,∅}(β_x)`: one strand `x`, its two ends stitched, in `Web ∅`.
Ours: the print uses closed loops (pp. 3–5) and gives no sentence that defines one.
Catalogue: none — support vocabulary. -/
def loop : SpiderTerm.Web (FreeMonoid Unit) 1 :=
  SpiderTerm.stitch (FreeMonoid.of ()) 1 (SpiderTerm.bare (FreeMonoid.of ()))

/-- `n` closed loops side by side (unnested; nested loops not covered): the empty web `β_∅` for
`n = 0`, and `loop ✶ loops n` after. One presentation of `n` loops, not every term with `n` loops.
Ours: a term family of this file; no sentence of the source defines it.
Catalogue: none — support vocabulary. -/
def loops : ℕ → SpiderTerm.Web (FreeMonoid Unit) 1
  | 0 => SpiderTerm.bare 1
  | n + 1 => SpiderTerm.join loop (loops n)

/-- Every crossingless matching of no points is the empty one. -/
theorem eq_rainbow_zero (m : CrossinglessMatching 0) : m = rainbow 0 :=
  CrossinglessMatching.ext (funext fun i => i.elim0)

/-- `castLin` on a basis web. -/
theorem castLin_single' {n n' : ℕ} (hn : n = n') (m : CrossinglessMatching n) :
    castLin R hn (Finsupp.single m 1) = Finsupp.single (m.cast hn) 1 := by
  rw [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `rotateLin` on a basis web. -/
theorem rotateLin_single' (n r : ℕ) (m : CrossinglessMatching n) :
    rotateLin R n r (Finsupp.single m 1) = Finsupp.single (rotate^[r] m) 1 := by
  rw [rotateLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `capFront` on a basis web: the capped web, times `δ` if the cap closes a loop. -/
theorem capFront_single' (δ : R) (k : ℕ) (m : CrossinglessMatching (k + 2)) :
    capFront R δ k (Finsupp.single m 1) =
      (if m.partner 0 = 1 then δ else 1) • Finsupp.single m.capMatching 1 := by
  rw [capFront, Finsupp.linearCombination_single, one_smul]

/-- On two points the strand at `0` ends at `1`. -/
theorem partner_zero_of_two (k : ℕ) (hk : k = 0) (m : CrossinglessMatching (k + 2)) :
    m.partner 0 = 1 := by
  subst hk
  have h := m.ne_self 0
  have hl := (m.partner 0).isLt
  rw [ne_eq, Fin.ext_iff] at h
  exact Fin.ext (by simp only [Fin.val_zero, Fin.val_one] at h ⊢; omega)

/-- Stitching the one strand of a basis web of two points closes a loop: `δ • ∅`. -/
theorem stitchLin_one_single (δ : R) (m : CrossinglessMatching (1 + 1 + 0)) :
    stitchLin R δ 1 0 (Finsupp.single m 1) =
      δ • (Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single', rotateLin_single',
    capFront_single']
  rw [if_pos (partner_zero_of_two _ rfl _), map_smul, map_smul, rotateLin_single',
    castLin_single']
  exact congrArg (fun m' : CrossinglessMatching 0 => δ • Finsupp.single m' (1 : R))
    (eq_rainbow_zero _)

/-- One closed loop is worth `δ`: `a1Web (σ_{x,∅} β_x) = δ • ∅`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2.1, p. 5 (unnumbered).
Catalogue: none — support vocabulary. -/
theorem a1Web_loop (δ : R) :
    ⟪a1Spider R δ⟫ loop = δ • (Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  have e : ⟪a1Spider R δ⟫ loop =
      stitchLin R δ 1 0 (castLin R (n := 1 + 1) (n' := 1 + 1 + 0) rfl
      (Finsupp.single ((rainbow 1).cast rfl) 1)) := rfl
  rw [e, castLin_single']
  exact stitchLin_one_single R δ _

/-- The empty web `β_∅` is the empty matching. -/
theorem a1Web_loops_zero (δ : R) :
    ⟪a1Spider R δ⟫ (loops 0) = (Finsupp.single (rainbow 0) 1 : WebSpace R 0) :=
  congrArg (fun m' : CrossinglessMatching 0 => Finsupp.single m' (1 : R)) (eq_rainbow_zero _)

/-- Joining two multiples of the empty web in `W(∅)` multiplies the scalars. -/
theorem join_smul_empty (δ c d : R) :
    (a1Spider R δ).join 1 1 (c • (show (a1Spider R δ).W 1 from Finsupp.single (rainbow 0) 1))
      (d • (show (a1Spider R δ).W 1 from Finsupp.single (rainbow 0) 1)) =
      (c * d) • (show (a1Spider R δ).W 1 from Finsupp.single (rainbow 0) 1) := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]
  congr 1
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  exact congrArg (fun m' : CrossinglessMatching 0 => Finsupp.single m' (1 : R))
    (eq_rainbow_zero _)

/-- The loop count of `loops n`: `n` closed loops side by side (unnested; nested loops not
covered) are worth `δ ^ n`: `⟪a1Spider R δ⟫ (loops n) = δ ^ n • ∅`, for every `n` and every loop
value `δ`. This is the loop count at this one term family only; it is not the law for arbitrary
terms with `n` loops.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2.1, p. 5 (unnumbered).
Catalogue: none — support vocabulary. -/
theorem a1Web_loops (δ : R) (n : ℕ) :
    ⟪a1Spider R δ⟫ (loops n) = δ ^ n • (Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; exact a1Web_loops_zero R δ
  | succ n ih =>
    have e : ⟪a1Spider R δ⟫ (loops (n + 1)) =
        (a1Spider R δ).join 1 1 (⟪a1Spider R δ⟫ loop) (⟪a1Spider R δ⟫ (loops n)) := rfl
    rw [e, pow_succ']
    exact (congrArg₂ ((a1Spider R δ).join 1 1 · ·) (a1Web_loop R δ) ih).trans
      (join_smul_empty R δ δ (δ ^ n))

/-- The partner map of a transported matching. -/
theorem partner_cast {n n' : ℕ} (h : n = n') (m : CrossinglessMatching n) (i : Fin n') :
    (m.cast h).partner i = Fin.cast h (m.partner (Fin.cast h.symm i)) := by
  subst h; rfl

/-- The partner map of a join on the right-hand points. -/
theorem join_partner_natAdd {a b : ℕ} (m₁ : CrossinglessMatching a)
    (m₂ : CrossinglessMatching b) (y : Fin b) :
    (m₁.join m₂).partner (Fin.natAdd a y) = Fin.natAdd a (m₂.partner y) := by
  simp only [join, Fin.addCases_right]

/-- A matching of no points joined on the left changes nothing. -/
theorem cast_join_empty {a k : ℕ} (m₁ : CrossinglessMatching a) (ha : a = 0)
    (h : a + k = k) (m : CrossinglessMatching k) : (m₁.join m).cast h = m := by
  subst ha
  ext i
  rw [partner_cast]
  have e : Fin.cast h.symm i = Fin.natAdd 0 i := Fin.ext (by simp only [Fin.val_cast,
    Fin.val_natAdd, zero_add])
  rw [e, join_partner_natAdd]
  simp only [Fin.val_cast, Fin.val_natAdd, zero_add]

/-- Joining the empty web on the left is the identity of `W(s)`. -/
theorem join_empty_left (δ : R) {s : FreeMonoid Unit} (x : WebSpace R s.length) :
    (a1Spider R δ).join 1 s (show (a1Spider R δ).W 1 from Finsupp.single (rainbow 0) 1) x =
      x := by
  have h : (a1Spider R δ).join 1 s (show (a1Spider R δ).W 1 from Finsupp.single (rainbow 0) 1) =
      castLin R (n := s.length) (n' := (1 * s).length) rfl := by
    refine Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_
    erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
      castLin_single']
    exact congrArg (fun m' : CrossinglessMatching s.length => Finsupp.single m' (1 : R))
      (cast_join_empty (rainbow 0) rfl _ m)
  exact (congrArg (fun f => f x) h).trans Finsupp.mapDomain_id

/-- The loop count on the left of any term: the `n` side-by-side loops of `loops n`, joined on
the LEFT of a term `w`, are worth `δ ^ n` times the value of `w`. Only the loops of `loops n` are
erased; loops inside `w` stay in `w`'s value, and a join on the right is not proved here.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2.1, p. 5 (unnumbered).
Catalogue: none — support vocabulary. -/
theorem a1Web_join_loops (δ : R) (n : ℕ) {s : FreeMonoid Unit}
    (w : SpiderTerm.Web (FreeMonoid Unit) s) :
    ⟪a1Spider R δ⟫ (SpiderTerm.join (loops n) w) =
      (δ ^ n • ⟪a1Spider R δ⟫ w : WebSpace R s.length) := by
  have e : ⟪a1Spider R δ⟫ (SpiderTerm.join (loops n) w) =
      (a1Spider R δ).join 1 s (⟪a1Spider R δ⟫ (loops n)) (⟪a1Spider R δ⟫ w) := rfl
  rw [e]
  refine (congrArg ((a1Spider R δ).join 1 s · (⟪a1Spider R δ⟫ w)) (a1Web_loops R δ n)).trans
    ?_
  exact (LinearMap.map_smul₂ _ _ _ _).trans (congrArg (δ ^ n • ·) (join_empty_left R δ _))

/-- A closed loop drawn around a closed web `w`: the strand `β_x` joined to `w`, turned so that
`w` lies between its two ends `x*` and `x`, and those two ends stitched: `σ_{x*,∅} ρ (β_x ✶ w)`.
Ours: one join, one rotation and one stitch, with no printed sentence behind it.
Catalogue: none — support vocabulary. -/
def around (w : SpiderTerm.Web (FreeMonoid Unit) 1) : SpiderTerm.Web (FreeMonoid Unit) 1 :=
  SpiderTerm.stitch (star (FreeMonoid.of ())) 1
    (SpiderTerm.rotate (FreeMonoid.of ()) (star (FreeMonoid.of ()) * 1)
      (show SpiderTerm.Web (FreeMonoid Unit) (FreeMonoid.of () * (star (FreeMonoid.of ()) * 1))
        from SpiderTerm.join (a := FreeMonoid.of () * star (FreeMonoid.of ())) (b := 1)
          (SpiderTerm.bare (FreeMonoid.of ())) w))

/-- `n` nested closed loops, each inside the next: the empty web `β_∅` for `n = 0`, and
`around (nest n)` after. One presentation of `n` nested loops, not every term with `n` loops.
Ours: a term family of this file; no sentence of the source defines it.
Catalogue: none — support vocabulary. -/
def nest : ℕ → SpiderTerm.Web (FreeMonoid Unit) 1
  | 0 => SpiderTerm.bare 1
  | n + 1 => around (nest n)

/-- Every vector of `W_0` is a multiple of the empty web. -/
theorem eq_smul_empty (x : WebSpace R 0) :
    x = x (rainbow 0) • (Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  ext m
  rw [eq_rainbow_zero m, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The rotation of the A1 spider on a basis web. -/
theorem rotate_single' (δ : R) (a b : FreeMonoid Unit)
    (m : CrossinglessMatching (a * b).length) :
    (a1Spider R δ).rotate a b (Finsupp.single m 1 : WebSpace R (a * b).length) =
      Finsupp.single ((rotate^[b.length] m).cast
        (by simp only [FreeMonoid.length_mul, add_comm])) 1 := by
  show castLin R _ (rotateLin R _ b.length (Finsupp.single m 1)) = _
  rw [rotateLin_single', castLin_single']

/-- The stitch of the A1 spider on a basis web. -/
theorem stitch_single' (δ : R) (a b : FreeMonoid Unit)
    (m : CrossinglessMatching (a * star a * b).length) :
    (a1Spider R δ).stitch a b (Finsupp.single m 1 : WebSpace R (a * star a * b).length) =
      stitchLin R δ a.length b.length (Finsupp.single (m.cast (by
        simp only [FreeMonoid.length_mul]
        exact congrArg (· + _) (congrArg _ FreeMonoid.length_reverse))) 1) := by
  show stitchLin R δ a.length b.length (castLin R _ (Finsupp.single m 1)) = _
  rw [castLin_single']

/-- Drawing a loop around a closed web, on any vector `v` of `W_0`, is the factor `δ`. -/
theorem around_lin (δ : R) (v : WebSpace R 0) :
    (a1Spider R δ).stitch (star (FreeMonoid.of ())) 1
      ((a1Spider R δ).rotate (FreeMonoid.of ()) (star (FreeMonoid.of ()) * 1)
        ((a1Spider R δ).join (FreeMonoid.of () * star (FreeMonoid.of ())) 1
          ((a1Spider R δ).bare (FreeMonoid.of ())) v)) = (δ • v : WebSpace R 0) := by
  rw [eq_smul_empty R v]
  erw [map_smul, map_smul, map_smul]
  rw [smul_comm δ]
  congr 1
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  erw [rotate_single', stitch_single']
  exact stitchLin_one_single R δ _

/-- A closed loop drawn around a closed web `w` is worth `δ` times `w`, for every closed web `w`
(the loop is erased and `w` stays). Only closed `w` are covered: `w` has no boundary points.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2.1, p. 5 (unnumbered).
Catalogue: none — support vocabulary. -/
theorem a1Web_around (δ : R) (w : SpiderTerm.Web (FreeMonoid Unit) 1) :
    ⟪a1Spider R δ⟫ (around w) = δ • ⟪a1Spider R δ⟫ w :=
  around_lin R δ _

/-- The loop count of `nest n`: `n` nested closed loops are worth `δ ^ n`:
`⟪a1Spider R δ⟫ (nest n) = δ ^ n • ∅`, for every `n` and every loop value `δ`. One nested term
family; not the law for arbitrary terms with `n` loops.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §2.1, p. 5 (unnumbered).
Catalogue: none — support vocabulary. -/
theorem a1Web_nest (δ : R) (n : ℕ) :
    ⟪a1Spider R δ⟫ (nest n) = δ ^ n • (Finsupp.single (rainbow 0) 1 : WebSpace R 0) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; exact a1Web_loops_zero R δ
  | succ n ih =>
    show ⟪a1Spider R δ⟫ (around (nest n)) = _
    rw [a1Web_around, ih]
    exact (smul_smul δ (δ ^ n) (Finsupp.single (rainbow 0) 1 : WebSpace R 0)).trans
      (by rw [pow_succ'])

end Spider.LoopCount
