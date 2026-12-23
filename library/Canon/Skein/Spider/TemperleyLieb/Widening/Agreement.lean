import Canon.Skein.Spider.TemperleyLieb
import Canon.Skein.Spider.TemperleyLieb.Sanity

namespace TemperleyLiebAgreement

open Spider Spider.CrossinglessMatching TemperleyLiebSanity

/-- `r` steps of the boundary rotation, read on values: point `i` goes to `(i + r) mod n`.
The module names this rotation `Spider.CrossinglessMatching.rotate`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem val_finRotate_iterate {n : ℕ} (r : ℕ) (i : Fin n) :
    (((finRotate n)^[r] i : Fin n) : ℕ) = ((i : ℕ) + r) % n := by
  rcases n with _ | k
  · exact i.elim0
  · induction r with
    | zero => rw [Function.iterate_zero, id, add_zero, Nat.mod_eq_of_lt i.isLt]
    | succ s ih =>
      rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Nat.mod_add_mod,
        Fin.val_one', Nat.add_mod_mod, add_assoc]

/-- One step of `Spider.CrossinglessMatching.rotate` sends the arc `{i, j}` to
`{i + 1, j + 1}` (mod `n`): the partner of `i + 1` after the step is one past the old partner.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem partner_rotate {n : ℕ} (m : Spider.CrossinglessMatching n) (i : Fin n) :
    (rotate m).partner (finRotate n i) = finRotate n (m.partner i) := by
  show finRotate n (m.partner ((finRotate n).symm (finRotate n i))) = _
  rw [Equiv.symm_apply_apply]

/-- `r` steps of `Spider.CrossinglessMatching.rotate` send the arc `{i, j}` to
`{i + r, j + r}` (mod `n`).
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem partner_rotate_iterate {n : ℕ} (r : ℕ) (m : Spider.CrossinglessMatching n) (i : Fin n) :
    (rotate^[r] m).partner ((finRotate n)^[r] i) = (finRotate n)^[r] (m.partner i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', partner_rotate, ih]

/-- `n` steps of the boundary rotation of `n` points are the identity.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem finRotate_iterate_self (n : ℕ) : (finRotate n)^[n] = id := by
  funext i
  apply Fin.ext
  rw [val_finRotate_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rfl

/-- `rotate^[n] = id`: `n` steps of `Spider.CrossinglessMatching.rotate` on matchings of `n`
points are the identity.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotate_iterate_self (n : ℕ) :
    (rotate (n := n))^[n] = id := by
  funext m
  ext i
  have h := partner_rotate_iterate n m i
  rw [finRotate_iterate_self] at h
  exact congrArg Fin.val h

/-- For `r ≤ n`, `n - r` steps of `Spider.CrossinglessMatching.rotate` undo `r` steps, on
either side.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotate_iterate_sub_comp {n r : ℕ} (hr : r ≤ n) :
    (rotate (n := n))^[r] ∘ rotate^[n - r] = id ∧ (rotate (n := n))^[n - r] ∘ rotate^[r] = id := by
  constructor
  · rw [← Function.iterate_add, Nat.add_sub_cancel' hr, rotate_iterate_self]
  · rw [← Function.iterate_add, Nat.sub_add_cancel hr, rotate_iterate_self]

variable (R : Type*) [CommRing R]

/-- The linear rotations compose by adding steps:
`rotateLin R n r ∘ₗ rotateLin R n s = rotateLin R n (r + s)`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_comp_rotateLin (n r s : ℕ) :
    rotateLin R n r ∘ₗ rotateLin R n s = rotateLin R n (r + s) := by
  rw [rotateLin, rotateLin, rotateLin, ← Finsupp.lmapDomain_comp, Function.iterate_add]

/-- `n` linear rotation steps on `W_n` are the identity.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_self (n : ℕ) : rotateLin R n n = LinearMap.id := by
  rw [rotateLin, rotate_iterate_self, Finsupp.lmapDomain_id]

/-- `rotateLin R n r ∘ₗ rotateLin R n (n − r) = id` for `r ≤ n`: the opposite direction of
`r` steps is `n − r` steps.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_comp_rotateLin_sub {n r : ℕ} (hr : r ≤ n) :
    rotateLin R n r ∘ₗ rotateLin R n (n - r) = LinearMap.id := by
  rw [rotateLin_comp_rotateLin, Nat.add_sub_cancel' hr, rotateLin_self]

/-- `rotateLin R n (n − r) ∘ₗ rotateLin R n r = id` for `r ≤ n`: `n − r` steps undo `r` steps.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_sub_comp_rotateLin {n r : ℕ} (hr : r ≤ n) :
    rotateLin R n (n - r) ∘ₗ rotateLin R n r = LinearMap.id := by
  rw [rotateLin_comp_rotateLin, Nat.sub_add_cancel hr, rotateLin_self]

/-- The first rotation of `capAt R δ N j`, by `N + 2 − j` steps, moves the pair of points
`j, j + 1` (mod `N + 2`, for `j ≤ N + 1`) to `0, 1`, where `capFront` joins them.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem finRotate_iterate_capAt {N j : ℕ} (hj : j ≤ N + 1) :
    (finRotate (N + 2))^[N + 2 - j] ⟨j, by omega⟩ = 0 ∧
      (finRotate (N + 2))^[N + 2 - j] ⟨(j + 1) % (N + 2), Nat.mod_lt _ (by omega)⟩ = 1 := by
  constructor
  · apply Fin.ext
    rw [val_finRotate_iterate, Fin.val_zero]
    have e : j + (N + 2 - j) = N + 2 := by omega
    rw [e, Nat.mod_self]
  · apply Fin.ext
    rw [val_finRotate_iterate, Fin.val_one, Nat.mod_add_mod]
    have e : j + 1 + (N + 2 - j) = 1 + (N + 2) := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `capAt R δ N j` joins the points `j` and `j + 1`: after its first rotation, the strand at
`0` is the strand that was at `j`, carried `N + 2 − j` steps.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem partner_rotate_iterate_capAt {N j : ℕ} (hj : j ≤ N + 1)
    (m : Spider.CrossinglessMatching (N + 2)) :
    (rotate^[N + 2 - j] m).partner 0 =
      (finRotate (N + 2))^[N + 2 - j] (m.partner ⟨j, by omega⟩) := by
  rw [← (finRotate_iterate_capAt hj).1, partner_rotate_iterate]

/-- A transported matching, read on points.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem partner_cast {n n' : ℕ} (h : n = n') (m : Spider.CrossinglessMatching n) (i : Fin n') :
    (m.cast h).partner i = Fin.cast h (m.partner (Fin.cast h.symm i)) := by
  subst h
  rfl

/-- Rotation commutes with transport along `n = n'`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotate_iterate_cast {n n' : ℕ} (h : n = n') (r : ℕ) (m : Spider.CrossinglessMatching n) :
    rotate^[r] (m.cast h) = (rotate^[r] m).cast h := by
  subst h
  rfl

/-- `|b|` steps carry the segment `a` to the end: rotating the juxtaposition `m₁ ✶ m₂` of
`a + b` points by `b` steps gives `m₂ ✶ m₁`. The points `0, …, a − 1` of `m₁` go to
`b, …, a + b − 1`, and the points `a, …, a + b − 1` of `m₂` go to `0, …, b − 1`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotate_iterate_join {a b : ℕ} (m₁ : Spider.CrossinglessMatching a)
    (m₂ : Spider.CrossinglessMatching b) :
    rotate^[b] (m₁.join m₂) = (m₂.join m₁).cast (Nat.add_comm b a) := by
  ext i
  obtain ⟨j, rfl⟩ := (finRotate (a + b)).surjective.iterate b i
  rw [partner_rotate_iterate, partner_cast]
  induction j using Fin.addCases with
  | left x =>
    have hx := x.isLt
    have hp := (m₁.partner x).isLt
    have e : Fin.cast (Nat.add_comm b a).symm ((finRotate (a + b))^[b] (Fin.castAdd b x)) =
        Fin.natAdd b x := by
      apply Fin.ext
      rw [Fin.val_cast, val_finRotate_iterate, Fin.val_castAdd, Fin.val_natAdd,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [e]
    simp only [join, Fin.addCases_left, Fin.addCases_right, Fin.val_cast,
      val_finRotate_iterate, Fin.val_castAdd, Fin.val_natAdd]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | right y =>
    have hy := y.isLt
    have hp := (m₂.partner y).isLt
    have e : Fin.cast (Nat.add_comm b a).symm ((finRotate (a + b))^[b] (Fin.natAdd a y)) =
        Fin.castAdd a y := by
      apply Fin.ext
      rw [Fin.val_cast, val_finRotate_iterate, Fin.val_castAdd, Fin.val_natAdd]
      have e' : a + y + b = y + (a + b) := by omega
      rw [e', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    simp only [join, Fin.addCases_left, Fin.addCases_right, Fin.val_cast,
      val_finRotate_iterate, Fin.val_castAdd, Fin.val_natAdd]
    have e' : a + (m₂.partner y : ℕ) + b = (m₂.partner y : ℕ) + (a + b) := by omega
    rw [e', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `rotateLin` by `|b|` steps carries the segment `a` to the end: on the basis web
`m₁ ✶ m₂` of `W_{a+b}` it gives `m₂ ✶ m₁`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_join {a b : ℕ} (m₁ : Spider.CrossinglessMatching a)
    (m₂ : Spider.CrossinglessMatching b) :
    rotateLin R (a + b) b (Finsupp.single (m₁.join m₂) 1) =
      Finsupp.single ((m₂.join m₁).cast (Nat.add_comm b a)) 1 := by
  rw [rotateLin_single, rotate_iterate_join]

/-- The direction of `a1Spider.rotate a b : W(a b) → W(b a)`: a basis web `m₁ ✶ m₂` with `m₁`
on the `|a|` points of `a` and `m₂` on the `|b|` points of `b` goes to `m₂ ✶ m₁`. The segment
`a` is carried to the end, following Kuperberg's convention for rotation.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem a1Spider_rotate_join (δ : R) (a b : FreeMonoid Unit)
    (m₁ : Spider.CrossinglessMatching a.length) (m₂ : Spider.CrossinglessMatching b.length)
    (h₁ : a.length + b.length = (a * b).length) (h₂ : b.length + a.length = (b * a).length) :
    (a1Spider R δ).rotate a b (Finsupp.single ((m₁.join m₂).cast h₁) 1) =
      (Finsupp.single ((m₂.join m₁).cast h₂) 1 : WebSpace R (b * a).length) := by
  rw [spider_rotate_single, rotate_iterate_cast, rotate_iterate_join, cast_cast', cast_cast']

/-- The test case on six points: `m6` is `{0,1}, {2,5}, {3,4}`, one step of `rotate` gives
`{1,2}, {0,3}, {4,5}`, and the opposite step (five steps) gives `{0,5}, {1,4}, {2,3}`.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotate_m6_values :
    m6.partner = ![1, 0, 5, 4, 3, 2] ∧ (rotate m6).partner = ![3, 2, 1, 0, 5, 4] ∧
      (rotate^[5] m6).partner = ![5, 4, 3, 2, 1, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

/-- On `W_6`, `rotateLin R 6 1` sends the basis web `m6` to its one-step rotation, and
`rotateLin R 6 5`, the opposite step, brings it back.
Catalogue: qt-def-spider-operations-join-rotation-stitch. -/
theorem rotateLin_m6 :
    rotateLin R 6 1 (Finsupp.single m6 1) = Finsupp.single (rotate m6) 1 ∧
      rotateLin R 6 5 (rotateLin R 6 1 (Finsupp.single m6 1)) = Finsupp.single m6 1 := by
  constructor
  · rw [rotateLin_single]
    rfl
  · rw [← LinearMap.comp_apply, rotateLin_sub_comp_rotateLin R (n := 6) (r := 1) (by omega)]
    rfl

end TemperleyLiebAgreement
