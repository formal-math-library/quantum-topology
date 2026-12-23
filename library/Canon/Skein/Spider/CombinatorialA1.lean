import Canon.Skein.Spider.TemperleyLieb

/-!
# The combinatorial `A₁` spider

Kuperberg's combinatorial `A₁` spider with parameter `a`: the web spaces `W_n` of formal
combinations of the crossingless matchings of `n` points on the boundary circle of a disc,
together with their rotations, their joins and their stitches, where a closed loop that a stitch
produces is removed at the price of the factor `a`.

## Main definitions

* `Spider.CrossinglessMatching.turn b`: the basis web `b` turned by one step.
* `Spider.CrossinglessMatching.juxtapose b c`: the basis webs `b` and `c` side by side.
* `Spider.CrossinglessMatching.stitch b j`: the basis web that is left of the basis web `b` when an
  arc links its adjacent boundary points `j` and `j + 1` (a closed loop, if there is one, is
  discarded).
* `Spider.combinatorialA1Spider R a`: the rotations, the joins and the stitches of the web spaces
  `W_n = Spider.CrossinglessMatching.WebSpace R n`, as one triple.

## Implementation notes

The stitch at the first two boundary points is written down directly; the stitch at another pair
of adjacent points is obtained from it by turning the web until that pair stands in front and
turning the result back.
-/

namespace Spider

namespace CrossinglessMatching

variable {n : ℕ}

/-- The basis web `m` turned by one step: every boundary point moves to the next place, the last
one to the place `0`, and the strands move with their ends. -/
def turn (m : CrossinglessMatching n) : CrossinglessMatching n where
  partner i := finRotate n (m.partner ((finRotate n).symm i))
  involutive i := by
    change finRotate n (m.partner ((finRotate n).symm (finRotate n _))) = i
    rw [Equiv.symm_apply_apply, m.involutive, Equiv.apply_symm_apply]
  ne_self i h := m.ne_self _ ((Equiv.eq_symm_apply _).2 h)
  noncrossing i j h := by
    obtain ⟨x, rfl⟩ := (finRotate n).surjective i
    obtain ⟨y, rfl⟩ := (finRotate n).surjective j
    have h1 := m.noncrossing x y
    have h2 := m.noncrossing y (m.partner x)
    rw [m.involutive x] at h2
    rcases n with _ | n
    · exact x.elim0
    · have := (m.partner y).isLt
      have := (m.partner x).isLt
      simp only [Equiv.symm_apply_apply, Fin.lt_def, coe_finRotate, Fin.ext_iff,
        Fin.val_last] at h h1 h2
      split_ifs at h <;> omega

/-- The two basis webs side by side: the points of `m₁` come first and keep their strands, the
points of `m₂` follow with theirs, and no strand runs from one part to the other. -/
def juxtapose {k l : ℕ} (m₁ : CrossinglessMatching k) (m₂ : CrossinglessMatching l) :
    CrossinglessMatching (k + l) where
  partner := Fin.addCases (fun x => Fin.castAdd l (m₁.partner x))
    (fun y => Fin.natAdd k (m₂.partner y))
  involutive i := by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, m₁.involutive _, m₂.involutive _]
  ne_self i := by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, ne_eq, Fin.castAdd_inj, Fin.natAdd_inj,
        m₁.ne_self, m₂.ne_self, not_false_eq_true]
  noncrossing i j := by
    induction i using Fin.addCases with
    | left x =>
      induction j using Fin.addCases with
      | left y =>
        have := m₁.noncrossing x y
        simp only [Fin.lt_def] at this
        simp only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd]
        omega
      | right y =>
        have := (m₁.partner x).isLt
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd]
        omega
    | right x =>
      induction j using Fin.addCases with
      | left y =>
        have := y.isLt
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd]
        omega
      | right y =>
        have := m₂.noncrossing x y
        simp only [Fin.lt_def] at this
        simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd]
        omega

/-- The other end, once an arc links the boundary points `0` and `1`, of the strand of `m` that
starts at the point `i`: a strand that `m` leads to `0` goes on along the arc and along the
strand of `m` at `1`, and likewise with `0` and `1` exchanged. -/
def stitchEnd (m : CrossinglessMatching (n + 2)) (i : Fin (n + 2)) : Fin (n + 2) :=
  if m.partner i = 0 then m.partner 1 else if m.partner i = 1 then m.partner 0 else m.partner i

/-- The basis web that is left of `m` when an arc links its boundary points `0` and `1`: the
strands of `m` at `0` and at `1` become one strand through the arc, the other strands stay, and
the remaining points `2, 3, …` are numbered `0, 1, …` in their order. When `m` matches `0` with
`1`, the arc closes a loop, which is discarded here. -/
def stitchFirst (m : CrossinglessMatching (n + 2)) : CrossinglessMatching n :=
  let f : Fin n → Fin n := fun i => ⟨(m.stitchEnd (i.addNat 2) : ℕ) - 2, by
    have := i.isLt; have := (m.stitchEnd (i.addNat 2)).isLt; omega⟩
  have tri (X : Fin (n + 2)) : (m.partner X = 0 ∧ m.partner 0 = X) ∨
      (m.partner X = 1 ∧ m.partner 1 = X) ∨ (m.partner X ≠ 0 ∧ m.partner X ≠ 1) := by
    by_cases h0 : m.partner X = 0
    · exact Or.inl ⟨h0, h0 ▸ m.involutive X⟩
    by_cases h1 : m.partner X = 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ m.involutive X⟩)
    exact Or.inr (Or.inr ⟨h0, h1⟩)
  have sw (X Y : Fin (n + 2)) (h : m.partner X = Y) : m.partner Y = X := h ▸ m.involutive X
  have inv (i j : Fin n) (e : f i = j) : f j = i := by
    have := sw 1 (j.addNat 2); have := sw 0 (j.addNat 2); have := sw (i.addNat 2) (j.addNat 2)
    have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
    rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
      simp only [f, stitchEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one,
        ne_eq] at * <;>
      split_ifs at * <;> omega
  { partner := f
    involutive := fun i => inv i _ rfl
    ne_self := fun i e => by
      have := sw 1 (i.addNat 2); have := sw 0 (i.addNat 2); have := m.ne_self (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;>
        simp only [f, stitchEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one,
          ne_eq] at * <;>
        split_ifs at * <;> omega
    noncrossing := fun i j e => by
      have := m.noncrossing (i.addNat 2) (j.addNat 2); have := m.noncrossing 1 (j.addNat 2)
      have := m.noncrossing 0 (j.addNat 2); have := m.noncrossing 0 (i.addNat 2)
      have := m.noncrossing 1 (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
        simp only [f, stitchEnd, Fin.ext_iff, Fin.lt_def, Fin.val_addNat, Fin.val_zero,
          Fin.val_one, ne_eq] at * <;> split_ifs at * <;> omega }

/-- The basis web `m` of `n + 2` points turned until its adjacent boundary points `j` and
`j + 1` (the point after the last one being `0`) stand at the places `0` and `1`: each of the
`n + 2 - j` steps moves every point to the next place. -/
def toFront (m : CrossinglessMatching (n + 2)) (j : Fin (n + 2)) : CrossinglessMatching (n + 2) :=
  turn^[n + 2 - j] m

/-- The basis web that is left of `m` when an arc links its adjacent boundary points `j` and
`j + 1` (the point after the last one being `0`): the web is turned until these points stand in
front, the two front points are linked, and the result is turned back, so that the remaining
`n` points keep their order and are numbered from the first of them; this is `j` steps back,
and none when the pair is the last point with the point `0`. A closed loop, which appears when
`m` matches `j` with `j + 1`, is discarded here. -/
def stitch (m : CrossinglessMatching (n + 2)) (j : Fin (n + 2)) : CrossinglessMatching n :=
  turn^[j % (n + 1)] (m.toFront j).stitchFirst

end CrossinglessMatching

open CrossinglessMatching

/-- **The combinatorial `A₁` spider** with parameter `a`, over a commutative ring `R`: the web
spaces `W_n = WebSpace R n`, freely spanned by the crossingless matchings of `n` points on the
boundary circle of a disc (the basis webs; for `n = 0` the empty disc alone), with their three
kinds of operation, given as a triple.

* Rotation: for every `n` and `r` the linear map `W_n → W_n` that turns each basis web by `r`
  steps.
* Join: for every `m` and `k` the bilinear map `W_m × W_k → W_{m+k}` that sends two basis webs to
  the basis web with the points of the first followed by the points of the second.
* Stitch: for every `n` and every pair of adjacent boundary points `j`, `j + 1` of the `n + 2`
  points (`j : Fin (n + 2)`, the point after the last one being `0`) the linear map
  `W_{n+2} → W_n` that links the two points of a basis web by an arc; when this closes a loop,
  that is, when the web matches the two points with each other, the loop is removed and the
  result is multiplied by `a`.

The source takes `R` a field of characteristic `0`; the operations make sense over every
commutative ring.

See more: kuperberg-spiders p.2
See more: kuperberg-spiders p.3
Convention: rotation by one step renumbers the points `i ↦ i + 1`; after a stitch the `n` points left keep their order and are numbered from the first of them. -/
noncomputable def combinatorialA1Spider (R : Type*) [CommRing R] (a : R) :
    (∀ n : ℕ, ℕ → WebSpace R n →ₗ[R] WebSpace R n) ×
      (∀ m k : ℕ, WebSpace R m →ₗ[R] WebSpace R k →ₗ[R] WebSpace R (m + k)) ×
        (∀ n : ℕ, Fin (n + 2) → WebSpace R (n + 2) →ₗ[R] WebSpace R n) :=
  (fun n r => Finsupp.lmapDomain R R (turn (n := n))^[r],
    fun m k => Finsupp.linearCombination R fun b : CrossinglessMatching m =>
      Finsupp.lmapDomain R R fun c : CrossinglessMatching k => b.juxtapose c,
    fun n j => Finsupp.linearCombination R fun b : CrossinglessMatching (n + 2) =>
      (if (b.toFront j).partner 0 = 1 then a else 1) • Finsupp.single (b.stitch j) (1 : R))

end Spider
