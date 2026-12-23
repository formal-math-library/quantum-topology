import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Data.Tree.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

open Function Set Real
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

structure TangleSkeleton where
  circles : ℕ
  arcs : ℕ
  top : ℕ
  bottom : ℕ
  ends : Fin arcs × Bool ≃ Fin top ⊕ Fin bottom

abbrev TangleSkeleton.Point (X : TangleSkeleton) : Type :=
  Fin X.circles × Circle ⊕ Fin X.arcs × unitInterval

def tangleBoxInterior (w h : ℝ) : Set ℝ³ :=
  {p | p 0 ∈ Ioo 0 w ∧ p 1 ∈ Ioo (-1) 1 ∧ p 2 ∈ Ioo 0 h}

structure Tangle (X : TangleSkeleton) where
  width : ℝ
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height
  circ : Fin X.circles → Circle → ℝ³
  arc : Fin X.arcs → ℝ → ℝ³
  circ_contDiff : ∀ i, ContDiff ℝ ∞ fun t => circ i (Circle.exp t)
  arc_contDiff : ∀ j, ContDiff ℝ ∞ (arc j)
  circ_deriv_ne_zero : ∀ i t, deriv (fun t => circ i (Circle.exp t)) t ≠ 0
  arc_deriv_ne_zero : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (arc j) s ≠ 0
  injective : Injective (Sum.elim (fun p : Fin X.circles × Circle => circ p.1 p.2)
    fun p : Fin X.arcs × unitInterval => arc p.1 p.2)
  topX : Fin X.top → ℝ
  bottomX : Fin X.bottom → ℝ
  topX_strictMono : StrictMono topX
  bottomX_strictMono : StrictMono bottomX
  topX_mem : ∀ k, topX k ∈ Ioo 0 width
  bottomX_mem : ∀ k, bottomX k ∈ Ioo 0 width
  arc_end : ∀ j (b : Bool), arc j (if b then 1 else 0) =
    Sum.elim (fun k => !₂[topX k, 0, height]) (fun k => !₂[bottomX k, 0, 0]) (X.ends (j, b))
  circ_mem : ∀ i z, circ i z ∈ tangleBoxInterior width height
  arc_mem : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, arc j s ∈ tangleBoxInterior width height

namespace Tangle

variable {X : TangleSkeleton}

def toFun (T : Tangle X) : X.Point → ℝ³ :=
  Sum.elim (fun p => T.circ p.1 p.2) fun p => T.arc p.1 p.2

def image (T : Tangle X) : Set ℝ³ := range T.toFun

noncomputable def unitTangent (f : ℝ → ℝ³) (s : ℝ) : ℝ³ × ℝ³ :=
  (f s, ‖deriv f s‖⁻¹ • deriv f s)

noncomputable def orientedImage (T : Tangle X) : Set (ℝ³ × ℝ³) :=
  (⋃ i, range (unitTangent fun t => T.circ i (Circle.exp t))) ∪
    ⋃ j, unitTangent (T.arc j) '' Icc 0 1

def FixedEndIsotopic (T T' : Tangle X) : Prop :=
  ∃ H : ℝ → Tangle X, H 0 = T ∧ H 1 = T' ∧ (∀ u, (H u).width = T.width ∧
      (H u).height = T.height ∧ (H u).topX = T.topX ∧ (H u).bottomX = T.bottomX) ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2

def Equivalent (T T' : Tangle X) : Prop :=
  ∃ H : ℝ → Tangle X, H 0 = T ∧ H 1 = T' ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2

def IsStack {X₁ X₂ : TangleSkeleton} (T₁ : Tangle X₁) (T₂ : Tangle X₂) (T : Tangle X) :
    Prop :=
  T₁.width = T.width ∧ T₂.width = T.width ∧ T.height = T₁.height + T₂.height ∧
    T.orientedImage =
      (fun q => (q.1 + !₂[0, 0, T₂.height], q.2)) '' T₁.orientedImage ∪ T₂.orientedImage

end Tangle

def TangleClass (X : TangleSkeleton) : Type := Quot (Tangle.Equivalent (X := X))

def TangleClass.IsProduct {X₁ X₂ X : TangleSkeleton} (a : TangleClass X₁)
    (b : TangleClass X₂) (c : TangleClass X) : Prop :=
  ∃ T₁ T₂ T, Quot.mk _ T₁ = a ∧ Quot.mk _ T₂ = b ∧ Quot.mk _ T = c ∧ T₁.IsStack T₂ T

structure FramedTangle (X : TangleSkeleton) extends Tangle X where
  circFrame : Fin X.circles → Circle → ℝ³
  arcFrame : Fin X.arcs → ℝ → ℝ³
  circFrame_contDiff : ∀ i, ContDiff ℝ ∞ fun t => circFrame i (Circle.exp t)
  arcFrame_contDiff : ∀ j, ContDiff ℝ ∞ (arcFrame j)
  circFrame_ne : ∀ i t (c : ℝ),
    circFrame i (Circle.exp t) ≠ c • deriv (fun t => circ i (Circle.exp t)) t
  arcFrame_ne : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
    arcFrame j s ≠ c • deriv (arc j) s
  arcFrame_end : ∀ j (b : Bool), arcFrame j (if b then 1 else 0) = !₂[0, 1, 0]

def FramedTangle.Isotopic {X : TangleSkeleton} (L L' : FramedTangle X) : Prop :=
  ∃ H : ℝ → FramedTangle X, H 0 = L ∧ H 1 = L' ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circFrame i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arcFrame j p.2

def FramedTangle.IsotopicRelBoundary {X : TangleSkeleton} (L L' : FramedTangle X) : Prop :=
  ∃ H : ℝ → FramedTangle X, H 0 = L ∧ H 1 = L' ∧
    (∀ u, (H u).topX = L.topX ∧ (H u).bottomX = L.bottomX) ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) ∧
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circFrame i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arcFrame j p.2

def Parenthesization (n : ℕ) : Type :=
  {t : Option (BinaryTree Unit) // t.elim 0 BinaryTree.numLeaves = n}

structure QTangle (X : TangleSkeleton) extends FramedTangle X where
  topParens : Parenthesization X.top
  bottomParens : Parenthesization X.bottom

def TangleSkeleton.withCircles (X : TangleSkeleton) (m : ℕ) : TangleSkeleton :=
  { X with circles := m }

namespace FramedTangle

variable {X : TangleSkeleton} {m : ℕ}

def IsDisconnectedCabling (L : FramedTangle X) (x : Fin X.circles) (n : ℕ)
    (L' : FramedTangle (X.withCircles m)) : Prop :=
  L'.width = L.width ∧ L'.height = L.height ∧ L'.topX = L.topX ∧ L'.bottomX = L.bottomX ∧
    L'.arc = L.arc ∧ L'.arcFrame = L.arcFrame ∧ ∃ ε : ℝ, 0 < ε ∧
      InjOn (fun p : Circle × ℝ => L.circ x p.1 + (p.2 / ‖L.circFrame x p.1‖) • L.circFrame x p.1)
        {p | p.2 ∈ Icc 0 ((n - 1 : ℝ) * ε)} ∧
      Disjoint
        ((fun p : Circle × ℝ => L.circ x p.1 + (p.2 / ‖L.circFrame x p.1‖) • L.circFrame x p.1) ''
          {p | p.2 ∈ Icc 0 ((n - 1 : ℝ) * ε)})
        ((⋃ (j) (_ : j ≠ x), range (L.circ j)) ∪ ⋃ j, L.arc j '' Icc 0 1) ∧
      ∃ e : Fin m ≃ {i // i ≠ x} ⊕ Fin n,
      ∀ i, (∀ j, e i = .inl j → L'.circ i = L.circ j.1 ∧ L'.circFrame i = L.circFrame j.1) ∧
        ∀ k : Fin n, e i = .inr k → L'.circFrame i = L.circFrame x ∧ ∀ z,
          L'.circ i z = L.circ x z + ((k.val : ℝ) * ε / ‖L.circFrame x z‖) • L.circFrame x z

def IsDisconnectedArcCabling {Y : TangleSkeleton} (L : FramedTangle X) (x : Fin X.arcs)
    (n : ℕ) (L' : FramedTangle Y) : Prop :=
  (X.ends (x, false)).isLeft ≠ (X.ends (x, true)).isLeft ∧
    L'.width = L.width ∧ L'.height = L.height ∧
    ∃ ε δ : ℝ, 0 < ε ∧ δ ∈ Ioo 0 (1 / 2) ∧ ∃ u : ℝ → ℝ³, ContDiff ℝ ∞ u ∧
      u 0 = !₂[1, 0, 0] ∧ u 1 = !₂[1, 0, 0] ∧
      (∀ s ∈ Icc δ (1 - δ), u s = ‖L.arcFrame x s‖⁻¹ • L.arcFrame x s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        u s = a • !₂[1, 0, 0] + b • L.arcFrame x s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, u s ≠ c • deriv (L.arc x) s) ∧
      (∀ s ∈ Icc (0 : ℝ) δ ∪ Icc (1 - δ) 1, Matrix.det (Matrix.of ![WithLp.ofLp (!₂[1, 0, 0] : ℝ³),
        WithLp.ofLp (L.arcFrame x s), WithLp.ofLp (deriv (L.arc x) s)]) ≠ 0) ∧
      InjOn (fun p : ℝ × ℝ => L.arc x p.1 + p.2 • u p.1)
        {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 ((n - 1 : ℝ) * ε)} ∧
      Disjoint
        ((fun p : ℝ × ℝ => L.arc x p.1 + p.2 • u p.1) ''
          {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 ((n - 1 : ℝ) * ε)})
        ((⋃ i, range (L.circ i)) ∪ ⋃ (j) (_ : j ≠ x), L.arc j '' Icc 0 1) ∧
      ∃ (ec : Fin Y.circles ≃ Fin X.circles) (ea : Fin Y.arcs ≃ {j // j ≠ x} ⊕ Fin n),
        (∀ i, L'.circ i = L.circ (ec i) ∧ L'.circFrame i = L.circFrame (ec i)) ∧
        ∀ i, (∀ j, ea i = .inl j → L'.arc i = L.arc j.1 ∧ L'.arcFrame i = L.arcFrame j.1) ∧
          ∀ k : Fin n, ea i = .inr k → L'.arcFrame i = L.arcFrame x ∧
            ∀ s, L'.arc i s = L.arc x s + ((k.val : ℝ) * ε) • u s

def IsConnectedCabling (L : FramedTangle X) (x : Fin X.circles) (n : ℕ)
    (L' : FramedTangle (X.withCircles m)) : Prop :=
  0 < n ∧ L'.width = L.width ∧ L'.height = L.height ∧ L'.topX = L.topX ∧
    L'.bottomX = L.bottomX ∧ L'.arc = L.arc ∧ L'.arcFrame = L.arcFrame ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ w : Circle → ℝ³,
      ContDiff ℝ ∞ (fun t => w (Circle.exp t)) ∧ (∀ t, 0 < Matrix.det (Matrix.of
        ![WithLp.ofLp (deriv (fun t => L.circ x (Circle.exp t)) t),
          WithLp.ofLp (L.circFrame x (Circle.exp t)), WithLp.ofLp (w (Circle.exp t))])) ∧
      InjOn (fun p : Circle × ℂ => L.circ x p.1 + p.2.re • L.circFrame x p.1 + p.2.im • w p.1)
        {p | ‖p.2‖ ≤ ε} ∧
      Disjoint
        ((fun p : Circle × ℂ => L.circ x p.1 + p.2.re • L.circFrame x p.1 + p.2.im • w p.1) ''
          {p | ‖p.2‖ ≤ ε})
        ((⋃ (j) (_ : j ≠ x), range (L.circ j)) ∪ ⋃ j, L.arc j '' Icc 0 1) ∧
      ∃ e : Fin m ≃ {i // i ≠ x} ⊕ Unit, ∀ i,
        (∀ j, e i = .inl j → L'.circ i = L.circ j.1 ∧ L'.circFrame i = L.circFrame j.1) ∧
        (e i = .inr () → ∀ s : ℝ,
          L'.circFrame i (Circle.exp s) = L.circFrame x (Circle.exp (n * s)) ∧
          L'.circ i (Circle.exp s) = L.circ x (Circle.exp (n * s)) +
            ε • (cos s • L.circFrame x (Circle.exp (n * s)) + sin s • w (Circle.exp (n * s))))

end FramedTangle

def BinaryTree.replaceLeaf {α : Type*} : BinaryTree α → ℕ → BinaryTree α → BinaryTree α
  | .nil, p, t => if p = 0 then t else .nil
  | .node a l r, p, t =>
    if p < l.numLeaves then .node a (l.replaceLeaf p t) r
    else .node a l (r.replaceLeaf (p - l.numLeaves) t)

def QTangle.IsDisconnectedArcCabling {X Y : TangleSkeleton} (Q : QTangle X) (x : Fin X.arcs)
    (n : ℕ) (Q' : QTangle Y) : Prop :=
  Q.toFramedTangle.IsDisconnectedArcCabling x n Q'.toFramedTangle ∧
    ∃ t : BinaryTree Unit, t.numLeaves = n ∧ ∀ b,
      (∀ p, X.ends (x, b) = .inl p →
        Q'.topParens.1 = Q.topParens.1.map (·.replaceLeaf p.val t)) ∧
      ∀ p, X.ends (x, b) = .inr p →
        Q'.bottomParens.1 = Q.bottomParens.1.map (·.replaceLeaf p.val t)

def TangleSkeleton.twist (n : ℕ) : TangleSkeleton where
  circles := 0
  arcs := n
  top := n
  bottom := n
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans <|
    (Equiv.sumComm _ _).trans <| Equiv.sumCongr (finRotate n) (Equiv.refl _)

noncomputable def FramedTangle.twistArc (n : ℕ) (k : Fin n) (s : ℝ) : ℝ³ :=
  !₂[k.val + 1 + (if k.val + 1 < n then (1 : ℝ) else 1 - n) * s,
    (if k.val + 1 < n then (0 : ℝ) else 1) * (s * (1 - s)), s]

noncomputable def FramedTangle.twist (n : ℕ) : FramedTangle (TangleSkeleton.twist n) :=
  have hc : ∀ k, ContDiff ℝ ∞ (twistArc n k) := fun k => by
    show ContDiff ℝ ∞ fun s => twistArc n k s
    simp only [twistArc]
    split_ifs <;> exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have hd : ∀ k, Differentiable ℝ (twistArc n k) := fun k =>
    (hc k).differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  { width := n + 1
    height := 1
    width_pos := by positivity
    height_pos := one_pos
    circ := fun i => i.elim0
    arc := twistArc n
    circ_contDiff := fun i => i.elim0
    arc_contDiff := hc
    circ_deriv_ne_zero := fun i => i.elim0
    arc_deriv_ne_zero := fun k s _ h => by
      have d := (PiLp.hasFDerivAt_apply 2 (twistArc n k s) 2).comp_hasDerivAt s
        (hd k s).hasDerivAt
      rw [h, map_zero] at d
      exact one_ne_zero ((hasDerivAt_id s).unique d)
    injective := by
      rintro (⟨i, _⟩ | ⟨k, s, hs⟩) (⟨i', _⟩ | ⟨k', s', hs'⟩) h
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      simp only [Sum.elim_inr] at h
      have hz : s = s' := by
        simpa only [Fin.isValue, twistArc, ite_mul, one_mul, zero_mul, Matrix.cons_val] using
          congrArg (· 2) h
      subst hz
      have hx := congrArg (· 0) h
      have hy := congrArg (· 1) h
      simp only [twistArc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
      suffices k = k' by subst this; rfl
      apply Fin.ext
      have : k.val < n := k.isLt; have : k'.val < n := k'.isLt
      have hk0 : (0 : ℝ) ≤ k.val := by positivity
      have hk0' : (0 : ℝ) ≤ k'.val := by positivity
      by_cases h₁ : k.val + 1 < n <;> by_cases h₂ : k'.val + 1 < n <;>
        simp only [h₁, h₂, ↓reduceIte] at hx hy
      · exact_mod_cast (by linarith : (k.val : ℝ) = k'.val)
      · have e : (k'.val : ℝ) + 1 = n := by exact_mod_cast (by omega : k'.val + 1 = n)
        rcases mul_eq_zero.1 (by linarith : s * (1 - s) = 0) with h0 | h0
        · have : k.val = k'.val := by
            exact_mod_cast (by rw [h0] at hx; linarith : (k.val : ℝ) = k'.val)
          omega
        · rw [show s = 1 by linarith] at hx; linarith
      · have e : (k.val : ℝ) + 1 = n := by exact_mod_cast (by omega : k.val + 1 = n)
        rcases mul_eq_zero.1 (by linarith : s * (1 - s) = 0) with h0 | h0
        · have : k.val = k'.val := by
            exact_mod_cast (by rw [h0] at hx; linarith : (k.val : ℝ) = k'.val)
          omega
        · rw [show s = 1 by linarith] at hx; linarith
      · omega
    topX := fun k => k.val + 1
    bottomX := fun k => k.val + 1
    topX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    bottomX_strictMono := fun a b h => by
      simpa only [add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
    topX_mem := fun k => by
      have : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      show (0 : ℝ) < k.val + 1 ∧ (k.val : ℝ) + 1 < n + 1
      exact ⟨by positivity, by linarith⟩
    bottomX_mem := fun k => by
      have : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      show (0 : ℝ) < k.val + 1 ∧ (k.val : ℝ) + 1 < n + 1
      exact ⟨by positivity, by linarith⟩
    arc_end := fun k b => by
      cases n with
      | zero => exact k.elim0
      | succ m =>
        change Fin (m + 1) at k
        cases b
        · simp only [twistArc, Order.lt_add_one_iff, Order.add_one_le_iff, Nat.cast_add,
            Nat.cast_one, sub_add_cancel_right, Bool.false_eq_true, ↓reduceIte, mul_zero,
            add_zero, sub_zero, mul_one, TangleSkeleton.twist]
          rfl
        · show twistArc (m + 1) k 1 = !₂[((finRotate (m + 1) k : ℕ) : ℝ) + 1, 0, 1]
          rw [coe_finRotate]
          by_cases hk : k = Fin.last m
          · subst hk
            simp only [twistArc, Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.cast_add,
              Nat.cast_one, sub_add_cancel_right, mul_one, add_neg_cancel_comm, sub_self, mul_zero,
              Nat.succ_eq_add_one, CharP.cast_eq_zero, zero_add]
          · have := Fin.val_lt_last hk
            simp only [twistArc, if_pos (show k.val + 1 < m + 1 by omega), if_neg hk]
            push_cast; ring_nf
    circ_mem := fun i => i.elim0
    arc_mem := fun k s hs => by
      obtain ⟨h0, h1⟩ := hs
      have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have hk0 : (0 : ℝ) ≤ k.val := by positivity
      simp only [tangleBoxInterior, twistArc, Set.mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      split_ifs with h
      · have : (k.val : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k.val + 2 ≤ n)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h0, h1⟩ <;> nlinarith
      · have : (k.val : ℝ) + 1 = n := by exact_mod_cast (by omega : k.val + 1 = n)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h0, h1⟩ <;>
          nlinarith [mul_pos h0 (sub_pos.2 h1), mul_nonneg hk0 h0.le,
            mul_nonneg hk0 (sub_pos.2 h1).le]
    circFrame := fun i => i.elim0
    arcFrame := fun _ _ => !₂[0, 1, 0]
    circFrame_contDiff := fun i => i.elim0
    arcFrame_contDiff := fun _ => contDiff_const
    circFrame_ne := fun i => i.elim0
    arcFrame_ne := fun k s _ c h => by
      have d := (PiLp.hasFDerivAt_apply 2 (twistArc n k s) 2).comp_hasDerivAt s
        (hd k s).hasDerivAt
      have d2 : deriv (twistArc n k) s 2 = 1 := ((hasDerivAt_id s).unique d).symm
      have h2 : (0 : ℝ) = c * deriv (twistArc n k) s 2 := by
        simpa only [Fin.isValue, zero_eq_mul, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] using
          congrArg (· 2) h
      have h1 : (1 : ℝ) = c * deriv (twistArc n k) s 1 := by
        simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
          smul_eq_mul] using congrArg (· 1) h
      rw [d2, mul_one] at h2; rw [← h2, zero_mul] at h1; exact one_ne_zero h1
    arcFrame_end := fun _ _ => rfl }

def TangleSkeleton.beadOnWire : TangleSkeleton := (TangleSkeleton.twist 1).withCircles 1

noncomputable def FramedTangle.beadOnWire : FramedTangle TangleSkeleton.beadOnWire where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ _ z := !₂[1 + (z : ℂ).re / 2, 2 * (z : ℂ).im / 5, 1 / 2 + 3 * (z : ℂ).im / 10]
  arc _ s := !₂[1, 0, s]
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  circ_deriv_ne_zero _ t h := by
    have hc : ContDiff ℝ ∞ fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d0 := (PiLp.hasFDerivAt_apply 2 _ (0 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d1 := (PiLp.hasFDerivAt_apply 2 _ (1 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    rw [h, map_zero] at d0 d1
    have e0 := (((hasDerivAt_cos t).div_const 2).const_add 1).unique d0
    have e1 := (((hasDerivAt_sin t).const_mul 2).div_const 5).unique d1
    nlinarith [sin_sq_add_cos_sq t]
  arc_deriv_ne_zero _ s _ h := by
    have hc : ContDiff ℝ ∞ fun s : ℝ => !₂[(1 : ℝ), 0, s] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    have d := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt s
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) s).hasDerivAt
    rw [h, map_zero] at d
    exact one_ne_zero ((hasDerivAt_id s).unique d)
  injective := by
    rintro (⟨i, z⟩ | ⟨j, s, hs⟩) (⟨i', z'⟩ | ⟨j', s', hs'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      have h0 := congrArg (· 0) h <;> have h1 := congrArg (· 1) h <;>
      have h2 := congrArg (· 2) h <;>
      simp only [Fin.isValue, one_div, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_right_inj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj', add_eq_left,
        div_eq_zero_iff, or_false, left_eq_add] at h0 h1 h2
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      have hz : z = z' := Circle.ext (Complex.ext (by linarith) (by linarith))
      rw [hz]
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z.coe_ne_zero
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z'.coe_ne_zero
    · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
      subst h2; rfl
  topX _ := 1
  bottomX _ := 1
  topX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  bottomX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  topX_mem _ := ⟨one_pos, one_lt_two⟩
  bottomX_mem _ := ⟨one_pos, one_lt_two⟩
  arc_end j b := by cases b <;> rfl
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    simp only [tangleBoxInterior, mem_setOf_eq, mem_Ioo, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hi.1, hi.2]
  arc_mem _ s hs := by
    simp only [tangleBoxInterior, mem_setOf_eq, mem_Ioo, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨⟨one_pos, one_lt_two⟩, ⟨neg_one_lt_zero, one_pos⟩, hs⟩
  circFrame _ _ := !₂[0, 0, 1]
  arcFrame _ _ := !₂[0, 1, 0]
  circFrame_contDiff _ := contDiff_const
  arcFrame_contDiff _ := contDiff_const
  circFrame_ne _ t c h := by
    have hc : ContDiff ℝ ∞ fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d1 := (PiLp.hasFDerivAt_apply 2 _ (1 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d2 := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have e1 : deriv (fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10]) t 1 =
        2 * cos t / 5 := ((((hasDerivAt_sin t).const_mul 2).div_const 5).unique d1).symm
    have e2 : deriv (fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10]) t 2 =
        3 * cos t / 10 :=
      (((((hasDerivAt_sin t).const_mul 3).div_const 10).const_add (1 / 2)).unique d2).symm
    have h1 :
        (0 : ℝ) = c * deriv (fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10]) t 1 := by
      simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
        smul_eq_mul] using congrArg (· 1) h
    have h2 :
        (1 : ℝ) = c * deriv (fun t => !₂[1 + cos t / 2, 2 * sin t / 5, 1 / 2 + 3 * sin t / 10]) t 2 := by
      simpa only [Fin.isValue, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] using
        congrArg (· 2) h
    rw [e1] at h1; rw [e2] at h2; linarith
  arcFrame_ne _ s _ c h := by
    have hc : ContDiff ℝ ∞ fun s : ℝ => !₂[(1 : ℝ), 0, s] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    have d := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt s
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) s).hasDerivAt
    have d2 : deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 2 = 1 :=
      ((hasDerivAt_id s).unique d).symm
    have h2 : (0 : ℝ) = c * deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 2 := by
      simpa only [Fin.isValue, zero_eq_mul, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] using
        congrArg (· 2) h
    have h1 : (1 : ℝ) = c * deriv (fun s : ℝ => !₂[(1 : ℝ), 0, s]) s 1 := by
      simpa only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
        smul_eq_mul] using congrArg (· 1) h
    rw [d2, mul_one] at h2; rw [← h2, zero_mul] at h1; exact one_ne_zero h1
  arcFrame_end _ _ := rfl

