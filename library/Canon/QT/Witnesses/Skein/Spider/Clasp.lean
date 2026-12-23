import Canon.Skein.Spider.Clasp
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Module

open Spider

namespace QT.Witnesses.Skein.Spider.Clasp

section Linear

variable {S : Type*} [Monoid S] [StarMul S] {R : Type*} [CommRing R]
  (D : LinearSpiderData S R)

/-- Transport between web spaces of equal words is additive. -/
theorem cast_W_add {s s' : S} (h : (D.W s : Type _) = D.W s') (e : s = s') (u v : D.W s) :
    cast h (u + v) = (cast h u : D.W s') + cast h v := by
  subst e; rfl

/-- Transport between web spaces of equal words commutes with scalars. -/
theorem cast_W_smul {s s' : S} (h : (D.W s : Type _) = D.W s') (e : s = s') (r : R)
    (u : D.W s) : cast h (r • u) = r • (cast h u : D.W s') := by
  subst e; rfl

/-- Composition is additive in the first web. -/
theorem compose_add_left {a b c : S} (x x' : D.W (a * b)) (y : D.W (star b * c)) :
    D.compose (x + x') y = D.compose x y + D.compose x' y := by
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData,
    map_add, LinearMap.add_apply, cast_W_add, mul_assoc]

/-- Composition is additive in the second web. -/
theorem compose_add_right {a b c : S} (x : D.W (a * b)) (y y' : D.W (star b * c)) :
    D.compose x (y + y') = D.compose x y + D.compose x y' := by
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData,
    map_add, cast_W_add, mul_assoc]

/-- Composition is `R`-linear in the first web. -/
theorem compose_smul_left {a b c : S} (r : R) (x : D.W (a * b)) (y : D.W (star b * c)) :
    D.compose (r • x) y = r • D.compose x y := by
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData,
    map_smul, LinearMap.smul_apply, cast_W_smul, mul_assoc]

/-- Composition commutes with subtraction in the first web. -/
theorem compose_sub_left {a b c : S} (x x' : D.W (a * b)) (y : D.W (star b * c)) :
    D.compose (x - x') y = D.compose x y - D.compose x' y := by
  rw [sub_eq_add_neg, compose_add_left, ← neg_one_smul R x', compose_smul_left, neg_one_smul,
    ← sub_eq_add_neg]

/-- Composition is `R`-linear in the second web. -/
theorem compose_smul_right {a b c : S} (r : R) (x : D.W (a * b)) (y : D.W (star b * c)) :
    D.compose x (r • y) = r • D.compose x y := by
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData,
    map_smul, cast_W_smul, mul_assoc]

/-- Composition commutes with subtraction in the second web. -/
theorem compose_sub_right {a b c : S} (x : D.W (a * b)) (y y' : D.W (star b * c)) :
    D.compose x (y - y') = D.compose x y - D.compose x y' := by
  rw [sub_eq_add_neg, compose_add_right, ← neg_one_smul R y', compose_smul_right, neg_one_smul,
    ← sub_eq_add_neg]

end Linear

/-- A crossingless matching of `n` boundary points: a fixed-point-free involution with no two
chords interleaved (as `Spider.CrossinglessMatching`). -/
def IsMatching {n : ℕ} (p : Fin n → Fin n) : Prop :=
  Function.Involutive p ∧ (∀ i, p i ≠ i) ∧ ∀ i j, ¬ (i < j ∧ j < p i ∧ p i < p j)

/-- Crossingless matchings of `n` points. -/
abbrev Matching (n : ℕ) : Type := {p : Fin n → Fin n // IsMatching p}

namespace Matching

variable {n k : ℕ}

/-- The other end of the strand at a point. -/
def partner (m : Matching n) : Fin n → Fin n := m.1

/-- The partner map is an involution. -/
theorem involutive (m : Matching n) : Function.Involutive m.partner := m.2.1

/-- No point is its own partner. -/
theorem ne_self (m : Matching n) (i : Fin n) : m.partner i ≠ i := m.2.2.1 i

/-- No two chords interleave. -/
theorem noncrossing (m : Matching n) (i j : Fin n) :
    ¬ (i < j ∧ j < m.partner i ∧ m.partner i < m.partner j) := m.2.2.2 i j

/-- A matching transported along `n = n'`. -/
def cast {n' : ℕ} (h : n = n') (m : Matching n) : Matching n' := h ▸ m

/-- Rotation by one step: every point `i` moves to `i + 1` (mod `n`). -/
def rotate (m : Matching n) : Matching n :=
  ⟨finRotate n ∘ m.partner ∘ (finRotate n).symm, fun i => by
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [m.involutive, Equiv.apply_symm_apply],
  fun i h => m.ne_self _ ((Equiv.eq_symm_apply _).2 h), fun i j h => by
    obtain ⟨a, rfl⟩ := (finRotate n).surjective i
    obtain ⟨b, rfl⟩ := (finRotate n).surjective j
    have h1 := m.noncrossing a b
    have h2 := m.noncrossing b (m.partner a)
    rw [m.involutive a] at h2
    rcases n with _ | k
    · exact a.elim0
    · have := (m.partner b).isLt; have := (m.partner a).isLt
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.lt_def, coe_finRotate,
        Fin.ext_iff, Fin.val_last] at h h1 h2
      split_ifs at h <;> omega⟩

/-- Juxtaposition: `m₁` on the first `a` points, `m₂` on the last `b`. -/
def join {a b : ℕ} (m₁ : Matching a) (m₂ : Matching b) : Matching (a + b) :=
  ⟨Fin.addCases (fun x => Fin.castAdd b (m₁.partner x)) (fun y => Fin.natAdd a (m₂.partner y)),
  fun i => by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, m₁.involutive _, m₂.involutive _],
  fun i => by
    induction i using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right, ne_eq, Fin.castAdd_inj, Fin.natAdd_inj,
        m₁.ne_self, m₂.ne_self, not_false_eq_true],
  fun i j => by
    induction i using Fin.addCases with
    | left x => induction j using Fin.addCases with
      | left y => have := m₁.noncrossing x y; simp only [Fin.lt_def] at this
                  simp only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd]; omega
      | right y => have := (m₁.partner x).isLt
                   simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
                     Fin.val_castAdd, Fin.val_natAdd]; omega
    | right x => induction j using Fin.addCases with
      | left y => have := y.isLt
                  simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def,
                    Fin.val_castAdd, Fin.val_natAdd]; omega
      | right y => have := m₂.noncrossing x y; simp only [Fin.lt_def] at this
                   simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd]; omega⟩

/-- The bare strands `β`: the rainbow `i ↔ 2k − 1 − i` on `k + k` points. -/
def rainbow (k : ℕ) : Matching (k + k) :=
  ⟨Fin.rev, Fin.rev_rev,
  fun i h => by have := congrArg Fin.val h; simp only [Fin.val_rev] at this; omega,
  fun i j h => by simp only [Fin.lt_def, Fin.val_rev] at h; omega⟩

/-- Where the strand at `i` ends once points `0` and `1` are joined (for `i ≥ 2`). -/
def capEnd (m : Matching (k + 2)) (i : Fin (k + 2)) : Fin (k + 2) :=
  if m.partner i = 0 then m.partner 1 else if m.partner i = 1 then m.partner 0 else m.partner i

/-- The cap at the first two points: join `0` to `1` and delete them (a loop if `0 ↔ 1`). -/
def capFront (m : Matching (k + 2)) : Matching k :=
  let f : Fin k → Fin k := fun i => ⟨(m.capEnd (i.addNat 2) : ℕ) - 2, by
    have := i.isLt; have := (m.capEnd (i.addNat 2)).isLt; omega⟩
  have tri (X : Fin (k + 2)) : (m.partner X = 0 ∧ m.partner 0 = X) ∨
      (m.partner X = 1 ∧ m.partner 1 = X) ∨ (m.partner X ≠ 0 ∧ m.partner X ≠ 1) := by
    by_cases h0 : m.partner X = 0
    · exact Or.inl ⟨h0, h0 ▸ m.involutive X⟩
    by_cases h1 : m.partner X = 1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ m.involutive X⟩)
    exact Or.inr (Or.inr ⟨h0, h1⟩)
  have sw (X Y : Fin (k + 2)) (h : m.partner X = Y) : m.partner Y = X := h ▸ m.involutive X
  have inv (i j : Fin k) (e : f i = j) : f j = i := by
    have := sw 1 (j.addNat 2); have := sw 0 (j.addNat 2); have := sw (i.addNat 2) (j.addNat 2)
    have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
    rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
      simp only [f, capEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one, ne_eq] at * <;>
      split_ifs at * <;> omega
  ⟨f, fun i => inv i _ rfl, fun i e => by
      have := sw 1 (i.addNat 2); have := sw 0 (i.addNat 2); have := m.ne_self (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;>
        simp only [f, capEnd, Fin.ext_iff, Fin.val_addNat, Fin.val_zero, Fin.val_one,
          ne_eq] at * <;>
        split_ifs at * <;> omega,
    fun i j e => by
      have := m.noncrossing (i.addNat 2) (j.addNat 2); have := m.noncrossing 1 (j.addNat 2)
      have := m.noncrossing 0 (j.addNat 2); have := m.noncrossing 0 (i.addNat 2)
      have := m.noncrossing 1 (i.addNat 2)
      have := sw 1 0; have := sw 0 1; have := m.ne_self 0; have := m.ne_self 1
      rcases tri (i.addNat 2) with h | h | h <;> rcases tri (j.addNat 2) with h' | h' | h' <;>
        simp only [f, capEnd, Fin.ext_iff, Fin.lt_def, Fin.val_addNat, Fin.val_zero,
          Fin.val_one, ne_eq] at * <;> split_ifs at * <;> omega⟩

variable (R : Type*) [CommRing R]

/-- Being a crossingless matching is decidable. -/
instance (n : ℕ) : DecidablePred (IsMatching (n := n)) := fun p => by
  unfold IsMatching Function.Involutive; infer_instance

/-- The web space `W_n`: formal `R`-linear combinations of crossingless matchings of `n` points. -/
abbrev WebSpace (n : ℕ) : Type _ := Matching n →₀ R

/-- Rotation by `r` steps, linear on `W_n`. -/
noncomputable def rotateLin (n r : ℕ) : WebSpace R n →ₗ[R] WebSpace R n :=
  Finsupp.lmapDomain R R (rotate (n := n))^[r]

/-- Transport `W_n → W_{n'}` along `n = n'`. -/
noncomputable def castLin {n' : ℕ} (h : n = n') : WebSpace R n →ₗ[R] WebSpace R n' :=
  Finsupp.lmapDomain R R (cast h)

/-- The cap at points `0, 1` on `W_{k+2} → W_k`: a closed loop (`0 ↔ 1`) is the factor `δ`. -/
noncomputable def capLin (δ : R) (k : ℕ) : WebSpace R (k + 2) →ₗ[R] WebSpace R k :=
  Finsupp.linearCombination R fun m =>
    (if m.partner 0 = 1 then δ else 1) • Finsupp.single m.capFront (1 : R)

/-- The cap at points `j, j + 1` on `W_{N+2} → W_N`: rotate them to `0, 1`, cap, rotate back. -/
noncomputable def capAt (δ : R) (N j : ℕ) : WebSpace R (N + 2) →ₗ[R] WebSpace R N :=
  rotateLin R N j ∘ₗ capLin R δ N ∘ₗ rotateLin R (N + 2) (N + 2 - j)

/-- The stitch `W_{k+k+m} → W_m`: cap the innermost pair `k − 1, k`, then recurse. -/
noncomputable def stitchLin (δ : R) : (k m : ℕ) → WebSpace R (k + k + m) →ₗ[R] WebSpace R m
  | 0, _ => castLin R (by omega)
  | k + 1, m => stitchLin δ k m ∘ₗ capAt R δ (k + k + m) k ∘ₗ castLin R (by omega)

end Matching

open Matching

variable (R : Type*) [CommRing R]

/-- The combinatorial A1 spider with loop value `δ` (Kuperberg §2; the definitions of `a1Spider`
in `Canon.Skein.Spider.TemperleyLieb`): `W(s) = W_{|s|}` free on the crossingless matchings of
`|s|` points, `ρ_{a,b}` rotating `|b|` steps, `✶` juxtaposing, `σ_{a,b}` capping the innermost
pair `|a|` times, a closed loop being the factor `δ`. -/
noncomputable def a1 (δ : R) : LinearSpiderData (FreeMonoid Unit) R where
  W s := ModuleCat.of R (WebSpace R s.length)
  bare a := Finsupp.single ((rainbow a.length).cast (by
    rw [FreeMonoid.length_mul]; exact congrArg _ FreeMonoid.length_reverse.symm)) 1
  join a b := Finsupp.linearCombination R fun m₁ => Finsupp.linearCombination R fun m₂ =>
    Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1
  rotate a b := castLin R (by simp only [FreeMonoid.length_mul, add_comm]) ∘ₗ
    rotateLin R _ b.length
  stitch a b := stitchLin R δ a.length b.length ∘ₗ castLin R (by
    simp only [FreeMonoid.length_mul]
    exact congrArg (· + _) (congrArg _ FreeMonoid.length_reverse))

namespace Matching

variable {n k : ℕ}

/-- The number of closed loops (`0` or `1`) made by capping points `0, 1`. -/
def capLoops (m : Matching (k + 2)) : ℕ := if m.partner 0 = 1 then 1 else 0

/-- The cap at points `j, j + 1` on a basis web: the loops made and the capped matching. -/
def capAtM (N j : ℕ) (w : Matching (N + 2)) : ℕ × Matching N :=
  (capLoops (rotate^[N + 2 - j] w), rotate^[j] (rotate^[N + 2 - j] w).capFront)

/-- The stitch on a basis web: the loops made and the stitched matching. -/
def stitchM : (k m : ℕ) → Matching (k + k + m) → ℕ × Matching m
  | 0, _, w => (0, w.cast (by omega))
  | k + 1, m, w =>
    let p := capAtM (k + k + m) k (w.cast (by omega))
    ((stitchM k m p.2).1 + p.1, (stitchM k m p.2).2)

/-- `rotateLin` on a basis web. -/
theorem rotateLin_single (n r : ℕ) (m : Matching n) :
    rotateLin R n r (Finsupp.single m 1) = Finsupp.single (rotate^[r] m) 1 := by
  simp [rotateLin]

/-- `castLin` on a basis web. -/
theorem castLin_single {n' : ℕ} (hn : n = n') (m : Matching n) :
    castLin R hn (Finsupp.single m 1) = Finsupp.single (m.cast hn) 1 := by
  simp [castLin]

/-- `capLin` on a basis web: the capped web, times `δ` if the cap closes a loop. -/
theorem capLin_single (δ : R) (m : Matching (k + 2)) :
    capLin R δ k (Finsupp.single m 1) = δ ^ m.capLoops • Finsupp.single m.capFront 1 := by
  simp only [capLin, Finsupp.linearCombination_single, one_smul, capLoops]
  split_ifs <;> simp

/-- `capAt` on a basis web. -/
theorem capAt_single (δ : R) (N j : ℕ) (w : Matching (N + 2)) :
    capAt R δ N j (Finsupp.single w 1) =
      δ ^ (capAtM N j w).1 • Finsupp.single (capAtM N j w).2 1 := by
  simp only [capAt, LinearMap.comp_apply, rotateLin_single, capLin_single, map_smul, capAtM]

/-- `stitchLin` on a basis web: `δ` to the number of loops, times the stitched web. -/
theorem stitchLin_single (δ : R) (k m : ℕ) (w : Matching (k + k + m)) :
    stitchLin R δ k m (Finsupp.single w 1) =
      δ ^ (stitchM k m w).1 • Finsupp.single (stitchM k m w).2 1 := by
  induction k with
  | zero => simp [stitchLin, stitchM, castLin_single]
  | succ k ih =>
    simp only [stitchLin, stitchM, LinearMap.comp_apply, castLin_single, capAt_single, map_smul,
      ih, smul_smul, pow_add]
    rw [mul_comm]

end Matching

variable {R}

/-- The join of two basis webs is the basis web of their juxtaposition. -/
theorem a1_join_single (δ : R) (a b : FreeMonoid Unit) (m₁ : Matching a.length)
    (m₂ : Matching b.length) :
    (a1 R δ).join a b (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) =
      (Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1 :
        WebSpace R (a * b).length) := by
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- Transporting a basis web along an equality of strand words. -/
theorem a1_cast_single (δ : R) {s s' : FreeMonoid Unit}
    (h : ((a1 R δ).W s : Type _) = (a1 R δ).W s') (hs : s = s') (m : Matching s.length) :
    cast h (Finsupp.single m 1 : WebSpace R s.length) =
      (Finsupp.single (m.cast (congrArg _ hs)) 1 : WebSpace R s'.length) := by
  subst hs; rfl

/-- The spider rotation on a basis web. -/
theorem a1_rotate_single (δ : R) (a b : FreeMonoid Unit) (m : Matching (a * b).length) :
    (a1 R δ).rotate a b (Finsupp.single m 1) = (Finsupp.single ((rotate^[b.length] m).cast
      (by simp only [FreeMonoid.length_mul, add_comm])) 1 : WebSpace R (b * a).length) := by
  show castLin R _ (rotateLin R _ _ (Finsupp.single m 1)) = _
  rw [rotateLin_single, castLin_single]

/-- The spider stitch on a basis web. -/
theorem a1_stitch_single (δ : R) (a b : FreeMonoid Unit) (m : Matching (a * star a * b).length)
    (hn : (a * star a * b).length = a.length + a.length + b.length) :
    (a1 R δ).stitch a b (Finsupp.single m 1) =
      stitchLin R δ a.length b.length (Finsupp.single (m.cast hn) 1) := by
  show stitchLin R δ _ _ (castLin R _ (Finsupp.single m 1)) = _
  rw [castLin_single]

/-- Two transports compose. -/
theorem cast_cast' {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (m : Matching n) :
    (m.cast h).cast h' = m.cast (h.trans h') := by
  subst h h'; rfl

/-- The composite of two basis webs `x ∈ B(ab)`, `y ∈ B(b* c)`: juxtapose, rotate `|b b* c|`
steps, stitch `|b|` strands, rotate `|a|` steps back. -/
theorem a1_compose_single (δ : R) {a b c : FreeMonoid Unit} (x : Matching (a * b).length)
    (y : Matching (star b * c).length)
    (h₀ : (a * b).length + (star b * c).length = (a * (b * star b * c)).length)
    (h₁ : (a * (b * star b * c)).length = b.length + b.length + (c * a).length)
    (h₂ : (c * a).length = (a * c).length)
    (h₃ : (b * star b * (c * a)).length = b.length + b.length + (c * a).length)
    (M : Matching (b.length + b.length + (c * a).length))
    (hM : (rotate^[(b * star b * c).length] ((x.join y).cast h₀)).cast h₁ = M) :
    (a1 R δ).compose (Finsupp.single x 1 : WebSpace R _) (Finsupp.single y 1 : WebSpace R _) =
      castLin R h₂ (rotateLin R _ a.length (stitchLin R δ b.length (c * a).length
        (Finsupp.single M 1))) := by
  subst hM
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData]
  erw [a1_join_single, a1_cast_single _ _ (by simp only [mul_assoc])]
  simp only [a1_rotate_single]
  erw [a1_cast_single _ _ (by simp only [mul_assoc])]
  simp only [a1_stitch_single _ _ _ _ h₃, cast_cast']
  rfl

/-- Dualising a strand word keeps its length. -/
theorem length_star (b : FreeMonoid Unit) : (star b).length = b.length :=
  FreeMonoid.length_reverse

/-- The composite of two basis webs, computed: the number of closed loops and the matching. -/
def composeM {a b c : FreeMonoid Unit} (x : Matching (a * b).length)
    (y : Matching (star b * c).length) : ℕ × Matching (a * c).length :=
  let p := stitchM b.length (c * a).length
    ((rotate^[(b * star b * c).length] ((x.join y).cast (n' := (a * (b * star b * c)).length)
      (by simp only [FreeMonoid.length_mul, length_star]; omega))).cast
      (n' := b.length + b.length + (c * a).length)
      (by simp only [FreeMonoid.length_mul, length_star]; omega))
  (p.1, (rotate^[a.length] p.2).cast (by simp only [FreeMonoid.length_mul]; omega))

/-- The composite of two basis webs is `δ ^ n` times the basis web `Z` that `composeM`
computes. -/
theorem a1_compose_eq (δ : R) {a b c : FreeMonoid Unit} (x : Matching (a * b).length)
    (y : Matching (star b * c).length) (n : ℕ) (Z : Matching (a * c).length)
    (h : composeM x y = (n, Z)) :
    (a1 R δ).compose (Finsupp.single x 1 : WebSpace R _) (Finsupp.single y 1 : WebSpace R _) =
      (δ ^ n • Finsupp.single Z 1 : WebSpace R (a * c).length) := by
  rw [a1_compose_single δ x y (by simp only [FreeMonoid.length_mul, length_star]; omega)
    (by simp only [FreeMonoid.length_mul, length_star]; omega)
    (by simp only [FreeMonoid.length_mul]; omega)
    (by simp only [FreeMonoid.length_mul, length_star]) _ rfl, stitchLin_single, map_smul,
    map_smul, rotateLin_single, castLin_single]
  simp only [composeM, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Two strands. -/
abbrev s2 : FreeMonoid Unit := FreeMonoid.of () * FreeMonoid.of ()

/-- The identity matching of `W(s₂* s₂)`: the rainbow `0 ↔ 3, 1 ↔ 2`. -/
def idM : Matching 4 := rainbow 2

/-- The matching `0 ↔ 1, 2 ↔ 3` of `W(s₂* s₂)`: cup over cap. -/
def eM : Matching 4 := (rainbow 1).join (rainbow 1)

/-- The cup, the matching of two points. -/
def cupM : Matching 2 := rainbow 1

/-- The bare two-strand web `β` of `W(s₂* s₂)`. -/
noncomputable def betaW : (a1 ℚ 2).W (star s2 * s2) := Finsupp.single (α := Matching 4) idM 1

/-- The web `cup ∘ cap` of `W(s₂* s₂)`. -/
noncomputable def eW : (a1 ℚ 2).W (star s2 * s2) := Finsupp.single (α := Matching 4) eM 1

/-- The cup in `W(s₂* ∅)`. -/
noncomputable def cupL : (a1 ℚ 2).W (star s2 * 1) := Finsupp.single (α := Matching 2) cupM 1

/-- The cap in `W(∅* s₂)`. -/
noncomputable def capR : (a1 ℚ 2).W (star 1 * s2) := Finsupp.single (α := Matching 2) cupM 1

/-- The identity web of `W(s₂* s₂)` is the bare strand `β`. -/
theorem idWeb_s2 : (a1 ℚ 2).idWeb s2 = betaW := rfl

/-- `β ∘ β = β`. -/
theorem compose_beta_beta : (a1 ℚ 2).compose betaW betaW = betaW := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := s2) 2 idM idM 0 idM ?_).trans ?_
  · decide +kernel
  · rw [pow_zero, one_smul]; rfl

/-- `β ∘ e = e`, where `e = cup ∘ cap`. -/
theorem compose_beta_e : (a1 ℚ 2).compose betaW eW = eW := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := s2) 2 idM eM 0 eM ?_).trans ?_
  · decide +kernel
  · rw [pow_zero, one_smul]; rfl

/-- `e ∘ β = e`. -/
theorem compose_e_beta : (a1 ℚ 2).compose eW betaW = eW := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := s2) 2 eM idM 0 eM ?_).trans ?_
  · decide +kernel
  · rw [pow_zero, one_smul]; rfl

/-- `e ∘ e = δ e` at `δ = 2`: one closed loop. -/
theorem compose_e_e : (a1 ℚ 2).compose eW eW = (2 : ℚ) • eW := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := s2) 2 eM eM 1 eM ?_).trans ?_
  · decide +kernel
  · rfl

/-- The cup glued to the cap along no strands is `e = cup ∘ cap`. -/
theorem compose_cup_cap : (a1 ℚ 2).compose (b := 1) cupL capR = eW := by
  refine (a1_compose_eq (a := star s2) (b := 1) (c := s2) 2 cupM cupM 0 eM ?_).trans ?_
  · decide +kernel
  · rw [pow_zero, one_smul]; rfl

/-- `β ∘ cup = cup`. -/
theorem compose_beta_cup : (a1 ℚ 2).compose (c := 1) betaW cupL = cupL := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := 1) 2 idM cupM 0 cupM ?_).trans ?_
  · decide +kernel
  · rw [pow_zero, one_smul]; rfl

/-- `e ∘ cup = δ cup` at `δ = 2`: one closed loop. -/
theorem compose_e_cup : (a1 ℚ 2).compose (c := 1) eW cupL = (2 : ℚ) • cupL := by
  refine (a1_compose_eq (a := star s2) (b := s2) (c := 1) 2 eM cupM 1 cupM ?_).trans ?_
  · decide +kernel
  · rfl

/-- The only matching of two points is the cup. -/
theorem matching_two_eq (m : Matching 2) : m = cupM := by
  revert m; decide +kernel

/-- Three points have no matching. -/
instance : IsEmpty (Matching 3) := ⟨by decide +kernel⟩

/-- A strand word of length `< 2` is empty or a single strand. -/
theorem eq_one_or_of (t : FreeMonoid Unit) (ht : t.length < s2.length) :
    t = 1 ∨ t = FreeMonoid.of () := by
  have h2 : s2.length = 2 := rfl
  rcases Nat.lt_succ_iff_lt_or_eq.1 (h2 ▸ ht) with h | h
  · exact Or.inl (FreeMonoid.length_eq_zero.1 (Nat.lt_one_iff.1 h))
  · obtain ⟨⟨⟩, rfl⟩ := FreeMonoid.length_eq_one.1 h
    exact Or.inr rfl

/-- `β − ½ (cup ∘ cap)` kills every web of `W(s₂* ∅)`, which is spanned by the cup. -/
theorem compose_clasp_two (x : Matching 2 →₀ ℚ) :
    (a1 ℚ 2).compose (a := star s2) (b := s2) (c := 1) (betaW - (2 : ℚ)⁻¹ • eW) x = 0 := by
  have hx : x = x cupM • (Finsupp.single cupM 1 : Matching 2 →₀ ℚ) := by
    ext m
    rw [matching_two_eq m]
    simp
  rw [hx]
  erw [compose_smul_right]
  change x cupM • (a1 ℚ 2).compose (c := 1) (betaW - (2 : ℚ)⁻¹ • eW) cupL = 0
  rw [compose_sub_left, compose_smul_left, compose_beta_cup, compose_e_cup]
  module

/-- `β − ½ (cup ∘ cap)` kills `W(s₂* 1)`, which is `0`. -/
theorem compose_clasp_three (x : Matching 3 →₀ ℚ) :
    (a1 ℚ 2).compose (a := star s2) (b := s2) (c := FreeMonoid.of ())
      (betaW - (2 : ℚ)⁻¹ • eW) x = 0 := by
  rw [Subsingleton.elim x ((0 : ℚ) • x)]
  erw [compose_smul_right, zero_smul]

/-- The two-strand Jones–Wenzl idempotent `β − ½ (cup ∘ cap)` of the A1 spider at loop value `2`
over `ℚ`, as an internal clasp of the two-strand type `s₂ = 11` for the length weight: it is
idempotent, kills the cup (the only web through fewer strands; `W(s₂* ·)` of one strand is `0`),
and differs from the bare strand `β` by `−½ (cup ∘ cap)`, a web through the empty word.
Kuperberg, Spiders for rank 2 Lie algebras, p. 17 (internal clasps); eq. (2.2), p. 7 (A1). -/
noncomputable def jonesWenzlTwo : (a1 ℚ 2).InternalClasp FreeMonoid.length s2 where
  val := betaW - (2 : ℚ)⁻¹ • eW
  compose_self := by
    simp only [compose_sub_left, compose_sub_right, compose_smul_left, compose_smul_right,
      compose_beta_beta, compose_beta_e, compose_e_beta, compose_e_e]
    module
  compose_eq_zero t ht x := by
    rcases eq_one_or_of t ht with rfl | rfl
    · exact compose_clasp_two x
    · exact compose_clasp_three x
  sub_idWeb_mem := by
    have h : betaW - (2 : ℚ)⁻¹ • eW - (a1 ℚ 2).idWeb s2 =
        (-(2 : ℚ)⁻¹) • (a1 ℚ 2).compose (b := 1) cupL capR := by
      rw [idWeb_s2, compose_cup_cap]; module
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, cupL, capR, rfl⟩)

/-- The clasp is not zero: its coefficient on the bare strand `β` is `1`. -/
theorem jonesWenzlTwo_val_ne_zero : jonesWenzlTwo.val ≠ 0 := by
  intro h
  have h' : (Finsupp.single idM 1 - (2 : ℚ)⁻¹ • Finsupp.single eM 1 : Matching 4 →₀ ℚ) idM =
      (0 : Matching 4 →₀ ℚ) idM := congrArg (fun f : Matching 4 →₀ ℚ => f idM) h
  have hne : eM ≠ idM := by decide +kernel
  simp [hne] at h'

/-- The clasp is not the bare strand: it differs from `β` by `−½ (cup ∘ cap)`. -/
theorem jonesWenzlTwo_val_ne_idWeb : jonesWenzlTwo.val ≠ (a1 ℚ 2).idWeb s2 := by
  intro h
  have h' : (Finsupp.single idM 1 - (2 : ℚ)⁻¹ • Finsupp.single eM 1 : Matching 4 →₀ ℚ) eM =
      (Finsupp.single idM 1 : Matching 4 →₀ ℚ) eM :=
    congrArg (fun f : Matching 4 →₀ ℚ => f eM) h
  have hne : idM ≠ eM := by decide +kernel
  simp [hne] at h'

end QT.Witnesses.Skein.Spider.Clasp
