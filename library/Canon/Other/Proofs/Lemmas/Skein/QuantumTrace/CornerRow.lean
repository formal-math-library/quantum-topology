import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerMatrix
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The face functional on a row of ends

Fix a side of an ideal triangle and read a tangle over the triangle as a tangle in a biangle
whose top row carries, lowest first, the ends on the other two sides. A value of the biangle is a
function of the signs of that row. The face functional puts under the sum the product, lowest end
first, of the values of the arcs between each end and the row, taken from any `RowWeights`; the
corner matrices in the torus of the triangle are the weights of the quantum trace.

It turns the local operators of the biangle model on the row into the corresponding changes of the
ends: a minimum is a small arc on one side, a maximum is the contraction with the weight of one,
and a crossing exchanges the heights of two ends.
-/

noncomputable section

namespace Canon.QuantumTrace

open BasedQuantumTorus Finset VertexModel

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- Values in an algebra `A` for the arcs that join the ends on the two upper sides of a triangle
to the row of the third: `mat e t` for the end `e`, its side and sign, and the sign `t` on the row.
Two parallel arcs keep the form of a minimum both ways, and exchanging the elevations of an arc
from each side is undone by a crossing on the row. -/
structure RowWeights (A : Type*) [Ring A] [Algebra R A] where
  /-- The value of the arc from an end to a sign on the row. -/
  mat : Bool × ℤˣ → ℤˣ → A
  sum_cupWeight_right : ∀ (b : Bool) (p q : ℤˣ),
    ∑ t, ∑ u, cupWeight ω t u • (mat (b, p) t * mat (b, q) u) = cupWeight ω p q • (1 : A)
  sum_cupWeight_left : ∀ (b : Bool) (t u : ℤˣ),
    ∑ p, ∑ q, cupWeight ω p q • (mat (b, p) t * mat (b, q) u) = cupWeight ω t u • (1 : A)
  mul_exchange : ∀ x y t u : ℤˣ, mat (true, x) t * mat (false, y) u =
    ∑ a, ∑ c, crossWeight ω true a c t u • (mat (false, y) a * mat (true, x) c)

variable {ω} {A : Type*} [Ring A] [Algebra R A] (W : RowWeights ω A)

/-- The sum, over the signs of the row, of a function of them times the product of the values of
the ends, lowest first. -/
def rowValue : List (Bool × ℤˣ) → (State R ℤˣ →ₗ[R] A)
  | [] => (LinearMap.proj ([] : List ℤˣ)).smulRight 1
  | e :: E => ∑ t, LinearMap.mulLeft R (W.mat e t) ∘ₗ
      rowValue E ∘ₗ LinearMap.funLeft R R (List.cons t)

/-- The value of the empty row is the value at the empty word. -/
@[simp] theorem rowValue_nil (f : State R ℤˣ) : rowValue W [] f = f [] • 1 := rfl

/-- The value of a row, one end at a time. -/
theorem rowValue_cons (e : Bool × ℤˣ) (E : List (Bool × ℤˣ)) (f : State R ℤˣ) :
    rowValue W (e :: E) f = ∑ t, W.mat e t * rowValue W E fun v => f (t :: v) := by
  simp only [rowValue, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rfl

/-- Scalars come out of a row. -/
theorem rowValue_mul_left (E : List (Bool × ℤˣ)) (c : R) (f : State R ℤˣ) :
    (rowValue W E fun v => c * f v) = c • rowValue W E f :=
  (rowValue W E).map_smul c f

/-- A row depends only on the values at words of its length. -/
theorem rowValue_congr {E : List (Bool × ℤˣ)} {f g : State R ℤˣ} (h : AgreeAt E.length f g) :
    rowValue W E f = rowValue W E g := by
  induction E generalizing f g with
  | nil => rw [rowValue_nil, rowValue_nil, h [] rfl]
  | cons e E ih =>
    rw [rowValue_cons, rowValue_cons]
    exact sum_congr rfl fun t _ => congrArg _ (ih fun v hv => h _ (by simp [hv]))

/-- A function that splits over a row gives the product of the two values. -/
theorem rowValue_append {X Y : List (Bool × ℤˣ)} {f g h : State R ℤˣ}
    (H : ∀ v w : List ℤˣ, v.length = X.length → w.length = Y.length → f (v ++ w) = g v * h w) :
    rowValue W (X ++ Y) f = rowValue W X g * rowValue W Y h := by
  induction X generalizing f g with
  | nil =>
    rw [rowValue_nil, smul_mul_assoc, one_mul, List.nil_append, ← rowValue_mul_left]
    exact rowValue_congr W fun w hw => H [] w rfl hw
  | cons e X ih =>
    rw [List.cons_append, rowValue_cons, rowValue_cons, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_assoc, ih fun v w hv hw => H (t :: v) w (by simp [hv]) hw]

/-- Two ends on one side carry the form of a maximum from their signs to the row. -/
theorem RowWeights.sum_capWeight_left (b : Bool) (t u : ℤˣ) :
    ∑ p, ∑ q, capWeight ω p q • (W.mat (b, p) t * W.mat (b, q) u) =
      capWeight ω t u • (1 : A) := by
  simp only [capWeight_eq_mul_cupWeight, mul_smul, ← smul_sum, W.sum_cupWeight_left]

/-- A small arc of two ends on one side is a minimum on the row. -/
theorem rowValue_shiftN_cup (X E : List (Bool × ℤˣ)) (b : Bool) (p q : ℤˣ) (f : State R ℤˣ) :
    rowValue W (X ++ (b, p) :: (b, q) :: E)
        (shiftN X.length ((biangleModel ω).genOp .cup) f) =
      cupWeight ω p q • rowValue W (X ++ E) f := by
  induction X generalizing f with
  | nil =>
    simp only [List.nil_append, List.length_nil, shiftN_zero, rowValue_cons, genOp_cup_cons,
      biangleModel, rowValue_mul_left, mul_smul_comm, mul_sum]
    simp only [← smul_mul_assoc, ← mul_assoc, ← sum_mul]
    simp only [smul_mul_assoc]
    rw [W.sum_cupWeight_right, smul_mul_assoc, one_mul]
  | cons e X ih =>
    simp only [List.cons_append, List.length_cons, rowValue_cons, shiftN_succ, shift_cons, ih,
      smul_sum, mul_smul_comm]

/-- Contracting two ends on one side with the weight of a maximum is a maximum on the row. -/
theorem rowValue_shiftN_cap (X E : List (Bool × ℤˣ)) (b : Bool) (f : State R ℤˣ) :
    rowValue W (X ++ E) (shiftN X.length ((biangleModel ω).genOp .cap) f) =
      ∑ p, ∑ q, capWeight ω p q • rowValue W (X ++ (b, p) :: (b, q) :: E) f := by
  induction X generalizing f with
  | nil =>
    have hsum : (fun v => ∑ t, ∑ u, capWeight ω t u * f (t :: u :: v) : State R ℤˣ) =
        ∑ t, ∑ u, capWeight ω t u • fun v => f (t :: u :: v) := by
      funext v
      simp
    have key : ∀ (w : ℤˣ → ℤˣ → R) (Y : ℤˣ → ℤˣ → A),
        ∑ p, ∑ q, w p q • (∑ t, W.mat (b, p) t *
            ∑ u, W.mat (b, q) u * Y t u) =
          ∑ t, ∑ u, (∑ p, ∑ q, w p q • (W.mat (b, p) t * W.mat (b, q) u)) *
            Y t u := fun w Y => by
      simp [mul_add, add_mul, smul_add, mul_assoc]
      abel
    simp only [List.nil_append, List.length_nil, shiftN_zero, rowValue_cons, key,
      W.sum_capWeight_left, smul_mul_assoc, one_mul]
    change rowValue W E (fun v => ∑ t, ∑ u, capWeight ω t u * f (t :: u :: v)) = _
    rw [hsum]
    simp only [map_sum, map_smul]
  | cons e X ih =>
    simp only [List.cons_append, List.length_cons, rowValue_cons, shiftN_succ, shift_cons, ih,
      smul_sum, mul_smul_comm, mul_sum]
    conv_rhs => enter [2, p]; rw [sum_comm]
    exact sum_comm

/-- Exchanging the heights of an end flagged `true` and one flagged `false` above it is a
crossing on the row. -/
theorem rowValue_exchange (X E : List (Bool × ℤˣ)) (x y : ℤˣ) (f : State R ℤˣ) :
    rowValue W (X ++ (true, x) :: (false, y) :: E) f =
      rowValue W (X ++ (false, y) :: (true, x) :: E)
        (shiftN X.length ((biangleModel ω).genOp (.crossing true)) f) := by
  induction X generalizing f with
  | nil =>
    have hsum : ∀ a c : ℤˣ,
        (fun v => ∑ p, ∑ q, crossWeight ω true a c p q * f (p :: q :: v) : State R ℤˣ) =
          ∑ p, ∑ q, crossWeight ω true a c p q • fun v => f (p :: q :: v) := fun a c => by
      funext v
      simp
    simp only [List.nil_append, List.length_nil, shiftN_zero, rowValue_cons, genOp_crossing_cons,
      biangleModel, LinearMap.coe_mk, AddHom.coe_mk, hsum, map_sum, map_smul]
    simp only [mul_sum, ← mul_assoc, W.mul_exchange]
    simp [add_mul, mul_assoc]
    abel
  | cons e X ih =>
    simp only [List.cons_append, List.length_cons, rowValue_cons, shiftN_succ, shift_cons, ih]

/-- Exchanging the heights the other way is the other crossing. -/
theorem rowValue_exchange' (X E : List (Bool × ℤˣ)) (x y : ℤˣ) (f : State R ℤˣ) :
    rowValue W (X ++ (false, y) :: (true, x) :: E) f =
      rowValue W (X ++ (true, x) :: (false, y) :: E)
        (shiftN X.length ((biangleModel ω).genOp (.crossing false)) f) := by
  induction X generalizing f with
  | nil =>
    rw [rowValue_exchange W [] E]
    refine rowValue_congr W ?_
    rintro (_ | ⟨a, _ | ⟨c, v⟩⟩) hv <;> simp at hv
    simp only [List.length_nil, shiftN_zero, genOp_crossing_cons]
    exact (congrFun (congrFun ((biangleModel_isRegular ω).crossingPair false
      fun a b => f (a :: b :: v)) a) c).symm
  | cons e X ih =>
    simp only [List.cons_append, List.length_cons, rowValue_cons, shiftN_succ, shift_cons, ih]

/-- Neighbouring ends on the two sides, the one flagged `true` lower, joined by a minimum on the
row. -/
theorem rowValue_cup_pair (p q : ℤˣ) :
    rowValue W [(true, p), (false, q)] ((biangleModel ω).genOp .cup fun _ => 1) =
      ∑ a, ∑ b, cupWeight ω a b • (W.mat (true, p) a * W.mat (false, q) b) := by
  simp [rowValue_cons, biangleModel]

variable (ω) (n : Fin 3)

/-- The side of an end of the row: `n + 2` when the flag holds, otherwise `n + 1`. -/
def endSide (b : Bool) : Fin 3 := if b then n + 2 else n + 1

/-- The corner matrix from an end on the side `endSide n e.1` with sign `e.2` to the sign `t` on
the row of the side `n`. -/
def endMatrix (e : Bool × ℤˣ) (t : ℤˣ) : BasedQuantumTorus ω faceMatrix :=
  if e.1 then cornerMatrix ω (n + 2) t e.2 else cornerMatrix ω n e.2 t

/-- The corner matrices are weights for the row of the side `n`, with values in the torus of the
triangle. -/
def cornerWeights : RowWeights ω (BasedQuantumTorus ω faceMatrix) where
  mat := endMatrix ω n
  sum_cupWeight_right b p q := by
    cases b
    exacts [sum_cupWeight_cornerMatrix_right ω n p q,
      sum_cupWeight_cornerMatrix_left ω (n + 2) p q]
  sum_cupWeight_left b t u := by
    cases b
    exacts [sum_cupWeight_cornerMatrix_left ω n t u,
      sum_cupWeight_cornerMatrix_right ω (n + 2) t u]
  mul_exchange x y t u := cornerMatrix_mul_cornerMatrix ω n t u x y

/-- The weight of an end is its corner matrix. -/
@[simp] theorem cornerWeights_mat (e : Bool × ℤˣ) (t : ℤˣ) :
    (cornerWeights ω n).mat e t = endMatrix ω n e t := rfl

/-- Neighbouring ends on the two sides, the one on side `n + 2` lower, joined by a minimum on the
row give the arc at the corner opposite to the side `n`. -/
theorem rowValue_turn (p q : ℤˣ) :
    rowValue (cornerWeights ω n) [(true, p), (false, q)]
        ((biangleModel ω).genOp .cup fun _ => 1) =
      cornerMatrix ω (n + 1) p q := by
  have h := sum_cupWeight_cornerMatrix_turn ω (n + 2) p q
  rw [(by decide : ∀ m : Fin 3, m + 2 + 1 = m) n, (by decide : ∀ m : Fin 3, m + 2 + 2 = m + 1) n]
    at h
  rw [← h, rowValue_cup_pair]
  rfl

/-- The exponents given by the ends of the row on their sides. -/
def rowExponent (E : List (Bool × ℤˣ)) : Fin 3 → ℤ :=
  (E.map fun e => Pi.single (endSide n e.1) (e.2 : ℤ)).sum

/-- The value of a row whose function is supported on words with signs summing to `σ` is a
multiple of one monomial: the exponent at each side is the sum of the signs there. -/
theorem rowValue_mem_span_monomial (E : List (Bool × ℤˣ)) {f : State R ℤˣ} {σ : ℤ}
    (hf : ∀ v : List ℤˣ, v.length = E.length → f v ≠ 0 → (v.map Units.val).sum = σ) :
    rowValue (cornerWeights ω n) E f ∈
      Submodule.span R {monomial ω faceMatrix (rowExponent n E + Pi.single n σ)} := by
  induction E generalizing f σ with
  | nil =>
    rw [rowValue_nil]
    by_cases h : f [] = 0
    · simp [h]
    · rw [← hf [] rfl h]
      refine Submodule.mem_span_singleton.2 ⟨f [], ?_⟩
      simp [rowExponent]
  | cons e E ih =>
    rw [rowValue_cons]
    refine Submodule.sum_mem _ fun t _ => ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (ih (σ := σ - t) fun v hv hne => by
      have := hf (t :: v) (by simp [hv]) hne
      simp only [List.map_cons, List.sum_cons] at this
      omega)
    rw [← hc, mul_smul_comm]
    refine Submodule.smul_mem _ c ?_
    have hexp : (Pi.single (endSide n e.1) (e.2 : ℤ) + Pi.single n (t : ℤ) : Fin 3 → ℤ) +
        (rowExponent n E + Pi.single n (σ - t)) =
          rowExponent n (e :: E) + Pi.single n σ := by
      simp [rowExponent, Pi.single_sub]
      abel
    obtain ⟨_ | _, p⟩ := e <;>
      simp only [cornerWeights_mat, endMatrix, cornerMatrix, Bool.false_eq_true, if_false,
        if_true] <;> split_ifs <;>
      first
      | simp
      | (rw [monomial_mul_monomial]
         refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
         rw [one_smul, ← hexp]
         congr 2
         simp [cornerExponent_eq_single_add, endSide, (by decide : ∀ m : Fin 3, m + 2 + 1 = m) n,
           add_comm])

end Canon.QuantumTrace
