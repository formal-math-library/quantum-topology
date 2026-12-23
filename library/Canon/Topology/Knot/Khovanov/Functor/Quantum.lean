import Canon.Topology.Knot.Khovanov.TemperleyLieb.Category
import Canon.Topology.Knot.Tangle.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section

open Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Khovanov

/-- The tangle classes (`TangleClass`, qt-def-tangle) on skeleta with `k` bottom and `l` top ends.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-def-even-tangle. -/
abbrev Tangle.Rep (k l : ℕ) : Type :=
  Σ X : {X : TangleSkeleton // X.bottom = k ∧ X.top = l}, TangleClass X.1

/-- Two tangle classes differ by a relabelling of components: they have representatives with the
same oriented picture.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-def-even-tangle. -/
def Tangle.Relabel {k l : ℕ} (a b : Tangle.Rep k l) : Prop :=
  ∃ (T : _root_.Tangle a.1.1) (T' : _root_.Tangle b.1.1), Quot.mk _ T = a.2 ∧
    Quot.mk _ T' = b.2 ∧ T.orientedImage = T'.orientedImage

/-- The isotopy classes of oriented tangles with `k` bottom and `l` top ends: `TangleClass X`
(qt-def-tangle) over the skeleta `X` with `X.bottom = k`, `X.top = l`, up to relabelling.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-def-even-tangle. -/
def Tangle (k l : ℕ) : Type := Quot (@Tangle.Relabel k l)

/-- The class in `Tangle k l` of a tangle `T` whose skeleton has `k` bottom and `l` top ends.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-def-even-tangle. -/
def Tangle.mk {k l : ℕ} {X : TangleSkeleton} (hX : X.bottom = k ∧ X.top = l)
    (T : _root_.Tangle X) : Tangle k l :=
  Quot.mk _ ⟨⟨X, hX⟩, Quot.mk _ T⟩



/-- An `(m, n)`-tangle: `2m` top and `2n` bottom ends, a morphism `n → m` of even tangles.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-def-m-n-tangle. -/
abbrev EvenTangle (m n : ℕ) : Type := Tangle (2 * n) (2 * m)

/-- The picture of the vertical strands `{x j} × {0} × [0, h]`, the identity tangle.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def Tangle.vert {k : ℕ} (x : Fin k → ℝ) (h : ℝ) : Set ℝ³ :=
  ⋃ j, (fun z : ℝ => !₂[x j, 0, z]) '' Icc 0 h

/-- `T` is `A` with `B` to its right: the same height, the widths adding up, and the oriented
picture of `T` that of `A` with that of `B` moved right by the width of `A`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def Tangle.IsJuxt {X₁ X₂ X : TangleSkeleton} (A : _root_.Tangle X₁) (B : _root_.Tangle X₂)
    (T : _root_.Tangle X) : Prop :=
  A.height = T.height ∧ B.height = T.height ∧ T.width = A.width + B.width ∧
    T.orientedImage = A.orientedImage ∪ (fun q => (q.1 + !₂[A.width, 0, 0], q.2)) '' B.orientedImage

/-- The smooth step `β(t)`: `0` for `t ≤ 1 / 3`, `1` for `t ≥ 2 / 3`; it bends strands between
vertical ends. See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def Tangle.step (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

namespace Tangle

/-- A turning arc from `(x₀, 0, t₀)` to `(x₀ + d, 0, t₀)` at heights `t₀ + c s (1 - s)`, vertical
near its ends, pushed off the plane `y = 0` by `(s - 1/2) β(1 - β)` (a cup or a cap).
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def turn (x₀ d t₀ c s : ℝ) : ℝ³ :=
  !₂[x₀ + d * step s, (s - 1 / 2) * (step s * (1 - step s)), t₀ + c * (s * (1 - s))]

/-- A rising arc from `(x₀, 0, 0)` to `(x₀ + d, 0, 1)` at `y = ζ β(1 - β)`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def slant (x₀ d ζ s : ℝ) : ℝ³ := !₂[x₀ + d * step s, ζ * (step s * (1 - step s)), s]

/-- The skeleton of the cup: one arc, from the top point `0` to the top point `1`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def cupSkeleton : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm

/-- The skeleton of the cap: one arc, from the bottom point `1` to the bottom point `0`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def capSkeleton : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumComm _ _).trans <| finSumFinEquiv.trans (Equiv.emptySum _ _).symm

/-- The skeleton of a crossing: the arc `0` from the bottom point `0` to the top point `1`, the
arc `1` from the bottom point `1` to the top point `0`.
See more: Khovanov, A functor-valued invariant of tangles, §3.2 (Figure 21, p. 694).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def crossingSkeleton : TangleSkeleton where
  circles := 0
  arcs := 2
  top := 2
  bottom := 2
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm (Equiv.refl _))

/-- The tangle of the one arc `turn x₀ d t₀ c` (a cup or a cap) on a skeleton with no circle and
one arc, in the box of width `3` and height `1` with its ends at `x = 1, 2`: given `d ≠ 0`,
`c ≠ 0`, `x₀, x₀ + d ∈ [1, 2]`, interior heights in `(0, 1)` and the arc's ends where `X.ends`
puts them. See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def turnTangle (X : TangleSkeleton) (hX : X.circles = 0 ∧ X.arcs = 1 ∧ X.top ≤ 2 ∧ X.bottom ≤ 2)
    {x₀ d t₀ c : ℝ} (hd : d ≠ 0) (hc : c ≠ 0) (hx : 1 ≤ x₀ ∧ x₀ ≤ 2 ∧ 1 ≤ x₀ + d ∧ x₀ + d ≤ 2)
    (ht : ∀ s ∈ Ioo (0 : ℝ) 1, t₀ + c * (s * (1 - s)) ∈ Ioo (0 : ℝ) 1)
    (he : ∀ j b, turn x₀ d t₀ c (if b then 1 else 0) =
      Sum.elim (fun k : Fin X.top => !₂[((k : ℕ) : ℝ) + 1, 0, 1])
        (fun k : Fin X.bottom => !₂[((k : ℕ) : ℝ) + 1, 0, 0]) (X.ends (j, b))) :
    _root_.Tangle X :=
  have hβ : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ' : Differentiable ℝ step := hβ.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hβ0 : ∀ s, 0 ≤ step s := fun _ => Real.smoothTransition.nonneg _
  have hβ1 : ∀ s, step s ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have hsym : ∀ s, step (1 - s) = 1 - step s := fun s => by
    simp only [step, Real.smoothTransition]
    have h := Real.smoothTransition.pos_denom (3 * s - 1)
    rw [show 3 * (1 - s) - 1 = 1 - (3 * s - 1) by ring, sub_sub_cancel, add_comm,
      eq_sub_iff_add_eq, ← add_div, add_comm (expNegInvGlue (1 - _)), div_self h.ne']
  have hC : ContDiff ℝ ∞ (turn x₀ d t₀ c) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [turn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have hD : Differentiable ℝ (turn x₀ d t₀ c) :=
    hC.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  { width := 3
    height := 1
    width_pos := by norm_num
    height_pos := one_pos
    circ := fun i => (i.cast hX.1).elim0
    arc := fun _ => turn x₀ d t₀ c
    circ_contDiff := fun i => (i.cast hX.1).elim0
    arc_contDiff := fun _ => hC
    circ_deriv_ne_zero := fun i => (i.cast hX.1).elim0
    arc_deriv_ne_zero := fun _ s _ h => by
      have d1 := (PiLp.hasFDerivAt_apply 2 (turn x₀ d t₀ c s) 1).comp_hasDerivAt s
        (hD s).hasDerivAt
      have d2 := (PiLp.hasFDerivAt_apply 2 (turn x₀ d t₀ c s) 2).comp_hasDerivAt s
        (hD s).hasDerivAt
      rw [h, map_zero] at d1 d2
      have hg : Differentiable ℝ fun s => step s * (1 - step s) := hβ'.mul (hβ'.const_sub 1)
      have e1 : HasDerivAt (fun s => (s - 1 / 2) * (step s * (1 - step s)))
          (1 * (step s * (1 - step s)) + (s - 1 / 2) * deriv (fun s => step s * (1 - step s)) s)
          s := ((hasDerivAt_id' s).sub_const (1 / 2)).mul (hg s).hasDerivAt
      have e2 : HasDerivAt (fun s => t₀ + c * (s * (1 - s))) (c * (1 * (1 - s) + s * -1)) s :=
        (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)).const_mul c).const_add t₀
      have h1 := e1.unique d1
      have h2 := e2.unique d2
      obtain rfl : s = 1 / 2 := by
        have := (mul_eq_zero.1 h2).resolve_left hc; linarith
      have := hsym (1 / 2)
      norm_num at h1 this
      rcases h1 with h1 | h1 <;> linarith
    injective := by
      rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) h
      · exact (i.cast hX.1).elim0
      · exact (i.cast hX.1).elim0
      · exact (i'.cast hX.1).elim0
      obtain rfl : j = j' := Fin.ext (by have := j.isLt; have := j'.isLt; have := hX.2.1; omega)
      have hx' := congrArg (· 0) h
      have hy := congrArg (· 1) h
      have hz := congrArg (· 2) h
      simp only [Sum.elim_inr, turn, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hx' hy hz
      suffices s = s' by subst this; rfl
      have ht' : (s - s') * (1 - s - s') = 0 := by
        have := mul_left_cancel₀ hc (add_left_cancel hz); linarith
      rcases mul_eq_zero.1 ht' with h1 | h1
      · linarith
      obtain rfl : s' = 1 - s := by linarith
      rw [hsym] at hx' hy
      have hb : step s = 1 / 2 := by
        have := mul_left_cancel₀ hd (add_left_cancel hx'); linarith
      rw [hb] at hy
      linarith
    topX := fun k => (k : ℕ) + 1
    bottomX := fun k => (k : ℕ) + 1
    topX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    bottomX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    topX_mem := fun k => by
      have : ((k : ℕ) : ℝ) < 2 := by exact_mod_cast lt_of_lt_of_le k.isLt hX.2.2.1
      show (0 : ℝ) < (k : ℕ) + 1 ∧ ((k : ℕ) : ℝ) + 1 < 3
      exact ⟨by positivity, by linarith⟩
    bottomX_mem := fun k => by
      have : ((k : ℕ) : ℝ) < 2 := by exact_mod_cast lt_of_lt_of_le k.isLt hX.2.2.2
      show (0 : ℝ) < (k : ℕ) + 1 ∧ ((k : ℕ) : ℝ) + 1 < 3
      exact ⟨by positivity, by linarith⟩
    arc_end := he
    circ_mem := fun i => (i.cast hX.1).elim0
    arc_mem := fun _ s hs => by
      have hq : 0 ≤ step s * (1 - step s) := mul_nonneg (hβ0 s) (sub_nonneg.2 (hβ1 s))
      have hq' : step s * (1 - step s) ≤ 1 := by nlinarith [hβ0 s, hβ1 s]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ht s hs⟩ <;>
        simp only [turn, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 (hβ1 s)),
          mul_nonneg (sub_nonneg.2 hx.2.2.1) (hβ0 s)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hx.2.1) (sub_nonneg.2 (hβ1 s)),
          mul_nonneg (sub_nonneg.2 hx.2.2.2) (hβ0 s)]
      · nlinarith [mul_nonneg hq hs.1.le]
      · nlinarith [mul_nonneg hq (sub_nonneg.2 hs.2.le)] }

/-- The crossing of the rising arcs `slant 1 1 ζ` (bottom point `0` to top point `1`) and
`slant 2 (-1) (-ζ)` (bottom point `1` to top point `0`), in the box of width `3` and height `1`,
given `ζ ≠ 0`, `|ζ| ≤ 1`; the arc with `y < 0` is over.
See more: Khovanov, A functor-valued invariant of tangles, §3.2 (Figure 21, p. 694).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def slantTangle {ζ : ℝ} (hζ : ζ ≠ 0) (hζ' : |ζ| ≤ 1) : _root_.Tangle crossingSkeleton :=
  have hβ : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ0 : ∀ s, 0 ≤ step s := fun _ => Real.smoothTransition.nonneg _
  have hβ1 : ∀ s, step s ≤ 1 := fun _ => Real.smoothTransition.le_one _
  have h0 : step 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : step 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hC : ∀ x₀ d ζ, ContDiff ℝ ∞ (slant x₀ d ζ) := fun x₀ d ζ => contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [slant, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have hD : ∀ x₀ d ζ s, deriv (slant x₀ d ζ) s ≠ 0 := fun x₀ d ζ s h => by
    have d2 := (PiLp.hasFDerivAt_apply 2 (slant x₀ d ζ s) 2).comp_hasDerivAt s
      ((hC x₀ d ζ).differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero) s).hasDerivAt
    rw [h, map_zero] at d2
    exact one_ne_zero ((hasDerivAt_id s).unique d2)
  have hinj : ∀ (j j' : Fin 2) (s s' : ℝ), ![slant 1 1 ζ, slant 2 (-1) (-ζ)] j s =
      ![slant 1 1 ζ, slant 2 (-1) (-ζ)] j' s' → j = j' ∧ s = s' := fun j j' s s' h => by
    have hx := congrArg (· 0) h
    have hy := congrArg (· 1) h
    have hz := congrArg (· 2) h
    fin_cases j <;> fin_cases j' <;>
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Matrix.cons_val',
        slant, one_mul, neg_mul, Matrix.cons_val_fin_one, Matrix.cons_val_zero, add_right_inj,
        Matrix.cons_val_one, mul_eq_mul_left_iff, Matrix.cons_val, Fin.mk_one, neg_inj] at hx hy hz
    · exact ⟨rfl, hz⟩
    · rw [← hz, show step s = 1 / 2 by rw [← hz] at hx; linarith] at hy
      exact absurd (by linarith) hζ
    · rw [← hz, show step s = 1 / 2 by rw [← hz] at hx; linarith] at hy
      exact absurd (by linarith) hζ
    · exact ⟨rfl, hz⟩
  have hend : ∀ (j : Fin 2) (b : Bool), ![slant 1 1 ζ, slant 2 (-1) (-ζ)] j (if b then 1 else 0) =
      Sum.elim (fun k : Fin 2 => !₂[((k : ℕ) : ℝ) + 1, 0, 1])
        (fun k : Fin 2 => !₂[((k : ℕ) : ℝ) + 1, 0, 0])
        (if b then Sum.inl (Fin.rev j) else Sum.inr j) := fun j b => by
    fin_cases j <;> cases b <;> ext i <;> fin_cases i <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Bool.false_eq_true,
        ↓reduceIte, Matrix.cons_val', slant, h0, mul_zero, add_zero, sub_zero, mul_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Sum.elim_inr, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, CharP.cast_eq_zero, zero_add, Fin.mk_one, Matrix.cons_val_one,
        Fin.reduceFinMk, Matrix.cons_val, h1, sub_self, Fin.rev_zero, Fin.reduceLast, Sum.elim_inl,
        Nat.mod_succ, Nat.cast_one, Fin.reduceRev] <;>
      norm_num
  have hmem : ∀ (j : Fin 2), ∀ s ∈ Ioo (0 : ℝ) 1,
      ![slant 1 1 ζ, slant 2 (-1) (-ζ)] j s ∈ tangleBoxInterior 3 1 := fun j s hs => by
    have hq : 0 ≤ step s * (1 - step s) := mul_nonneg (hβ0 s) (sub_nonneg.2 (hβ1 s))
    have hq' : step s * (1 - step s) ≤ 1 / 4 := by nlinarith [sq_nonneg (step s - 1 / 2)]
    have hζq : |ζ * (step s * (1 - step s))| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hq]; nlinarith [abs_nonneg ζ]
    rw [abs_le] at hζq
    fin_cases j <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hs⟩ <;>
      simp only [slant, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.toLp_apply] <;> linarith [hβ0 s, hβ1 s]
  { width := 3
    height := 1
    width_pos := by norm_num
    height_pos := one_pos
    circ := fun i => i.elim0
    arc := ![slant 1 1 ζ, slant 2 (-1) (-ζ)]
    circ_contDiff := fun i => i.elim0
    arc_contDiff := fun i => by fin_cases i <;> exact hC _ _ _
    circ_deriv_ne_zero := fun i => i.elim0
    arc_deriv_ne_zero := fun i s _ => by fin_cases i <;> exact hD _ _ _ _
    injective := by
      rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨j', s', hs'⟩) h
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      obtain ⟨rfl, rfl⟩ := hinj j j' s s' h
      rfl
    topX := fun k => (k : ℕ) + 1
    bottomX := fun k => (k : ℕ) + 1
    topX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    bottomX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    topX_mem := fun k => by
      have : ((k : ℕ) : ℝ) < 2 := by exact_mod_cast k.isLt
      show (0 : ℝ) < (k : ℕ) + 1 ∧ ((k : ℕ) : ℝ) + 1 < 3
      exact ⟨by positivity, by linarith⟩
    bottomX_mem := fun k => by
      have : ((k : ℕ) : ℝ) < 2 := by exact_mod_cast k.isLt
      show (0 : ℝ) < (k : ℕ) + 1 ∧ ((k : ℕ) : ℝ) + 1 < 3
      exact ⟨by positivity, by linarith⟩
    arc_end := fun j b => by
      have e : crossingSkeleton.ends (j, b) = if b then Sum.inl (Fin.rev j) else Sum.inr j := by
        fin_cases j <;> cases b <;> rfl
      rw [e]
      exact hend j b
    circ_mem := fun i => i.elim0
    arc_mem := fun i s hs => hmem i s hs }

/-- The cup: one arc from the top end `(1, 0, 1)` down and back up to the top end `(2, 0, 1)`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def cup : _root_.Tangle cupSkeleton :=
  turnTangle cupSkeleton ⟨rfl, rfl, le_rfl, Nat.zero_le _⟩ (x₀ := 1) (d := 1) (t₀ := 1) (c := -2)
    one_ne_zero (by norm_num) (by norm_num)
    (fun s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩) fun j b => by
      have h0 : step 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h1 : step 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have e : cupSkeleton.ends (j, b) =
          (Sum.inl (if b then 1 else 0 : Fin 2) : Fin 2 ⊕ Fin 0) := by
        fin_cases j; cases b <;> rfl
      have hend : ∀ b : Bool, turn 1 1 1 (-2) (if b then 1 else 0) =
          Sum.elim (fun k : Fin 2 => !₂[((k : ℕ) : ℝ) + 1, 0, 1])
          (fun k : Fin 0 => !₂[((k : ℕ) : ℝ) + 1, 0, 0])
          (Sum.inl (if b then 1 else 0)) := fun b => by
        cases b <;> ext i <;> fin_cases i <;>
          simp only [turn, Bool.false_eq_true, ↓reduceIte, h0, mul_zero, add_zero, one_div,
            zero_sub, sub_zero, mul_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Sum.elim_inl, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add,
            Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, h1, sub_self,
            Nat.mod_succ, Nat.cast_one]
      rw [e]
      exact hend b

/-- The cap: one arc from the bottom end `(2, 0, 0)` up and back down to `(1, 0, 0)`.
See more: Khovanov, A functor-valued invariant of tangles, §1 (unnumbered, p. 666).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def cap : _root_.Tangle capSkeleton :=
  turnTangle capSkeleton ⟨rfl, rfl, Nat.zero_le _, le_rfl⟩ (x₀ := 2) (d := -1) (t₀ := 0) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩) fun j b => by
      have h0 : step 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h1 : step 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have e : capSkeleton.ends (j, b) =
          (Sum.inr (if b then 0 else 1 : Fin 2) : Fin 0 ⊕ Fin 2) := by
        fin_cases j; cases b <;> rfl
      have hend : ∀ b : Bool, turn 2 (-1) 0 2 (if b then 1 else 0) =
          Sum.elim (fun k : Fin 0 => !₂[((k : ℕ) : ℝ) + 1, 0, 1])
          (fun k : Fin 2 => !₂[((k : ℕ) : ℝ) + 1, 0, 0])
          (Sum.inr (if b then 0 else 1)) := fun b => by
        cases b <;> ext i <;> fin_cases i <;>
          simp only [turn, Bool.false_eq_true, ↓reduceIte, h0, mul_zero, add_zero, one_div,
            zero_sub, sub_zero, mul_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Sum.elim_inr, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one, Fin.mk_one,
            Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, h1, sub_self, Nat.zero_mod,
            CharP.cast_eq_zero, zero_add] <;>
          norm_num
      rw [e]
      exact hend b

/-- The positive crossing: the upward strand `(1, 0, 0) → (2, 0, 1)` over (`y < 0`, seen from
`y = -∞`) the upward strand `(2, 0, 0) → (1, 0, 1)`; `det(over, under velocity) > 0` in the
`(x, z)`-plane, as in `Khovanov.PlaneDiagram.crossingSign`.
The usual `+1`, by the right-hand rule; Khovanov 2000 §2.4 counts this picture in `y(D)`.
Figure 21 prints only the labels `x(D)`, `y(D)`: which of them it gives this crossing is not
signed here.
See more: Khovanov, A functor-valued invariant of tangles, §3.2 (Figure 21, p. 694).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def crossingPos : _root_.Tangle crossingSkeleton :=
  slantTangle (ζ := -1) (by norm_num) (by norm_num)

/-- The negative crossing: `crossingPos` with the strand `(2, 0, 0) → (1, 0, 1)` over.
The usual −1; Khovanov 2000 §2.4 counts this picture in x(D); Khovanov–Rozansky Fig. 45 and
sl(3) Fig. 8 name it positive.
See more: Khovanov, A functor-valued invariant of tangles, §3.2 (Figure 21, p. 694).
Catalogue: qt-con-reshetikhin-turaev-functor-for-tangles-coloured-by-v. -/
def crossingNeg : _root_.Tangle crossingSkeleton :=
  slantTangle (ζ := 1) (by norm_num) (by norm_num)

end Tangle

end Khovanov
