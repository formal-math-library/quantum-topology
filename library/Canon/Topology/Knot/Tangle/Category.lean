import Canon.Topology.Knot.Braid.Group
import Canon.Topology.Knot.Tangle.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set
open scoped ContDiff

namespace TangleSkeleton

/-- The sign of the `k`-th lower end point: `1` when its arc starts there, else `-1`.

Convention: (j, true) is the final end of the arc j, its point at parameter 1 in Tangle.arc_end, and (j, false) is its initial end, at parameter 0; so a lower end point has sign 1 exactly when its arc starts there, that is, when the arc is oriented upward near that point. -/
def bottomSign (X : TangleSkeleton) (k : Fin X.bottom) : ℤˣ :=
  if (X.ends.symm (.inr k)).2 then -1 else 1

/-- The sign of the `k`-th upper end point: `1` when its arc arrives there, else `-1`.

Convention: (j, true) is the final end of the arc j, its point at parameter 1 in Tangle.arc_end, and (j, false) is its initial end, at parameter 0; so an upper end point has sign 1 exactly when its arc arrives there, that is, when the arc is oriented upward near that point. -/
def topSign (X : TangleSkeleton) (k : Fin X.top) : ℤˣ := if (X.ends.symm (.inl k)).2 then 1 else -1

end TangleSkeleton
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
namespace Tangle
variable {X : TangleSkeleton}

noncomputable def velocity (T : Tangle X) : X.Point → ℝ³
  | .inl (i, z) => deriv (fun t => T.circ i (z * Circle.exp t)) 0
  | .inr (j, s) => deriv (T.arc j) s

def projection (T : Tangle X) (p : X.Point) : ℝ × ℝ := (T.toFun p 0, T.toFun p 2)

def IsGeneric (T : Tangle X) : Prop :=
  (∀ p, (T.velocity p 0, T.velocity p 2) ≠ 0) ∧
  (∀ p q r, T.projection p = T.projection q → T.projection p = T.projection r →
    p = q ∨ p = r ∨ q = r) ∧
  ∀ p q, p ≠ q → T.projection p = T.projection q →
    T.velocity p 0 * T.velocity q 2 - T.velocity p 2 * T.velocity q 0 ≠ 0

/-- The plane diagram of a tangle `T`: the projection of `T` to the `(x, z)`-plane together with
the crossing data, the set of the points of `T` that have the smaller coordinate `y` of two
points of `T` over one point of the plane.

See more: standard textbooks
Convention: defined for every tangle: the source's plane diagram when the projection is generic (`T.IsGeneric`), the same pair as a default otherwise. The picture is kept with its parametrisation, the projection on the skeleton; the crossing data are the points with the smaller `y` over the double points. -/
def planeDiagram (T : Tangle X) : (X.Point → ℝ × ℝ) × Set X.Point :=
  (T.projection, {p | ∃ q, q ≠ p ∧ T.projection q = T.projection p ∧ T.toFun p 1 < T.toFun q 1})

def IsTensor {X₁ X₂ : TangleSkeleton} (T₁ : Tangle X₁) (T₂ : Tangle X₂) (T : Tangle X) : Prop :=
  T₁.height = T.height ∧ T₂.height = T.height ∧ T.width = T₁.width + T₂.width ∧ T.orientedImage =
    T₁.orientedImage ∪ (fun q => (q.1 + !₂[T₁.width, 0, 0], q.2)) '' T₂.orientedImage

end Tangle

def TangleClass.IsTensor {X₁ X₂ X : TangleSkeleton} (a : TangleClass X₁) (b : TangleClass X₂)
    (c : TangleClass X) : Prop :=
  ∃ T₁ T₂ T, Quot.mk _ T₁ = a ∧ Quot.mk _ T₂ = b ∧ Quot.mk _ T = c ∧ T₁.IsTensor T₂ T

/-- An object of the category of oriented tangles: a word of signs of even length. It records how
the arcs of a tangle meet one of its two faces, from left to right: `1` stands for an arc that goes
up there and `-1` for one that goes down (`TangleSkeleton.bottomSign`, `TangleSkeleton.topSign`).

See more: standard textbooks
See more: khovanov-functor-valued-tangles p.27
Convention: only words of even length, as on the cited pages, whose tangles have an even number of end points on each face. Words of every length are the objects of the category of framed tangles (`TangleB.IsFramedTangleCategory`).
-/
structure OrientedTangleObj : Type where
  /-- The signs of the end points, from left to right. -/
  signs : List ℤˣ
  /-- The number of end points is even. -/
  even_length : Even signs.length

/-- The arcs of the tangle `T` are vertical near their end points: for some `ε > 0` the velocity
of each arc has no component in the directions of `x` and `y` on the first and on the last piece
of length `ε` of its parameter interval, so that these pieces are vertical segments.

The source asks that near the end points the arcs be perpendicular to the boundary planes, so
that tangles can be stacked; here near is a neighbourhood of each end point. Every tangle whose
arcs are perpendicular to the faces at their end points is joined to one that is vertical near
them by a smooth family of such tangles with the same box and the same end points
(`Tangle.exists_straightening`). -/
def Tangle.VerticalNearEnds {X : TangleSkeleton} (T : Tangle X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
    deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0

def Tangle.VerticalEquivalent {X : TangleSkeleton} (T T' : Tangle X) : Prop :=
  ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ ContDiff ℝ ∞ g ∧
    (∀ z, 0 < deriv g z) ∧ ∃ S : Tangle X,
      (∀ p, S.toFun p = !₂[f (T.toFun p 0), T.toFun p 1, g (T.toFun p 2)]) ∧
        ∃ H : ℝ → Tangle X, H 0 = S ∧ H 1 = T' ∧ (∀ u, (H u).width = S.width ∧
            (H u).height = S.height ∧ (H u).topX = S.topX ∧ (H u).bottomX = S.bottomX ∧
              (H u).VerticalNearEnds) ∧
          (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
          ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2

/-- The morphisms from `s` to `t` in the category of oriented tangles: the isotopy classes of the
oriented tangles with the signs `s` at the lower and the signs `t` at the upper end points. The end
points of a tangle lie at `1, 2, …` on each face and its arcs are vertical near them.

See more: standard textbooks
See more: khovanov-functor-valued-tangles p.27
-/
def OrientedTangleHom (s t : OrientedTangleObj) : Type :=
  Quot fun p q : {p : Σ X : TangleSkeleton, Tangle X //
      List.ofFn p.1.bottomSign = s.1 ∧ List.ofFn p.1.topSign = t.1 ∧
        p.2.bottomX = (fun k => (k.val : ℝ) + 1) ∧ p.2.topX = (fun k => (k.val : ℝ) + 1) ∧
          p.2.VerticalNearEnds} =>
    ∃ T : Tangle q.1.1, T.orientedImage = p.1.2.orientedImage ∧ T.VerticalEquivalent q.1.2

/-- `h` is the composite of `f` and `g` in the category of oriented tangles: the class of a tangle
that is made of a tangle of the class `g` on top of one of the class `f`.

See more: standard textbooks
See more: khovanov-functor-valued-tangles p.27
-/
def OrientedTangleHom.IsComp {s t u : OrientedTangleObj} (f : OrientedTangleHom s t)
    (g : OrientedTangleHom t u) (h : OrientedTangleHom s u) : Prop :=
  ∃ F G H, Quot.mk _ F = f ∧ Quot.mk _ G = g ∧ Quot.mk _ H = h ∧ G.1.2.IsStack F.1.2 H.1.2

def TangleSkeleton.signedEnds (n : ℕ) (u : Fin n → Bool) : Fin n × Bool ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 = u p.1 then .inl p.1 else .inr p.1
  invFun := Sum.elim (fun k => (k, u k)) fun k => (k, !u k)
  left_inv := by
    rintro ⟨k, b⟩; cases b <;> cases h : u k <;>
      simp only [h, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Sum.elim_inl,
        Sum.elim_inr, Bool.not_true, Bool.not_false]
  right_inv := by
    rintro (k | k) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Bool.not_eq_eq_eq_not, Bool.eq_not_self, ↓reduceIte]

def TangleSkeleton.signedStrands (s : List ℤˣ) : TangleSkeleton where
  circles := 0
  arcs := s.length
  top := s.length
  bottom := s.length
  ends := TangleSkeleton.signedEnds s.length fun k => decide (s.get k = 1)

noncomputable def Tangle.signedStrands (s : List ℤˣ) (h : ℝ) (hh : 0 < h) :
    Tangle (TangleSkeleton.signedStrands s) :=
  have hc : ∀ k : Fin s.length, ContDiff ℝ ∞
      (fun t : ℝ => !₂[(k.val : ℝ) + 1, 0, if s.get k = 1 then h * t else h * (1 - t)]) :=
    fun k => contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> first | fun_prop | (split_ifs <;> fun_prop)
  { width := s.length + 1
    height := h
    width_pos := by positivity
    height_pos := hh
    circ := fun i => i.elim0
    arc := fun k t => !₂[(k.val : ℝ) + 1, 0, if s.get k = 1 then h * t else h * (1 - t)]
    circ_contDiff := fun i => i.elim0
    arc_contDiff := hc
    circ_deriv_ne_zero := fun i => i.elim0
    arc_deriv_ne_zero := fun k t _ hd => by
      have d := (PiLp.hasFDerivAt_apply 2 (!₂[(k.val : ℝ) + 1, 0,
        if s.get k = 1 then h * t else h * (1 - t)]) 2).comp_hasDerivAt t
        (((hc k).differentiable (by decide)) t).hasDerivAt
      rw [hd, map_zero] at d
      simp only [Function.comp_def, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at d
      split_ifs at d
      · have e := ((hasDerivAt_id' t).const_mul h).unique d
        rw [mul_one] at e
        exact hh.ne' e
      · have e := (((hasDerivAt_id' t).const_sub 1).const_mul h).unique d
        rw [mul_neg_one, neg_eq_zero] at e
        exact hh.ne' e
    injective := by
      rintro (⟨i, _⟩ | ⟨k, a, ha⟩) (⟨i', _⟩ | ⟨k', a', ha'⟩) e
      · exact i.elim0
      · exact i.elim0
      · exact i'.elim0
      have e0 := congrArg (· 0) e
      simp only [Sum.elim_inr, PiLp.toLp_apply, Matrix.cons_val_zero, add_left_inj,
        Nat.cast_inj] at e0
      obtain rfl : k = k' := Fin.ext e0
      have e2 := congrArg (· 2) e
      simp only [Sum.elim_inr, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at e2
      obtain rfl : a = a' := by
        split_ifs at e2
        · exact mul_left_cancel₀ hh.ne' e2
        · linarith [mul_left_cancel₀ hh.ne' e2]
      rfl
    topX := fun k => k.val + 1
    bottomX := fun k => k.val + 1
    topX_strictMono := fun _ _ hab => (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
    bottomX_strictMono := fun _ _ hab => (add_lt_add_iff_right 1).2 (Nat.cast_lt.2 hab)
    topX_mem := fun k => ⟨by positivity, by
      have : (k.val : ℝ) + 1 ≤ s.length := by exact_mod_cast k.isLt
      linarith⟩
    bottomX_mem := fun k => ⟨by positivity, by
      have : (k.val : ℝ) + 1 ≤ s.length := by exact_mod_cast k.isLt
      linarith⟩
    arc_end := fun k b => by
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      show !₂[(k.val : ℝ) + 1, 0, if s.get k = 1 then h * (if b then 1 else 0)
          else h * (1 - if b then 1 else 0)] =
        Sum.elim (fun k : Fin s.length => !₂[(k.val : ℝ) + 1, 0, h])
          (fun k : Fin s.length => !₂[(k.val : ℝ) + 1, 0, 0])
          (if b = decide (s.get k = 1) then .inl k else .inr k)
      rcases Int.units_eq_one_or (s.get k) with hk | hk <;> rw [hk] <;> cases b <;>
        simp only [hne, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, sub_zero, sub_self,
          mul_zero, mul_one, decide_true, decide_false] <;>
        rfl
    circ_mem := fun i => i.elim0
    arc_mem := fun k t ht => by
      have : (k.val : ℝ) + 1 ≤ s.length := by exact_mod_cast k.isLt
      obtain ⟨ht0, ht1⟩ := ht
      refine ⟨⟨by simp only [Matrix.cons_val_zero]; positivity, by
        simp only [Matrix.cons_val_zero]; linarith⟩,
        by simp only [Matrix.cons_val_one]; exact ⟨neg_one_lt_zero, zero_lt_one⟩,
        ?_⟩
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      split_ifs
      · exact ⟨by positivity, by nlinarith⟩
      · exact ⟨mul_pos hh (by linarith), by nlinarith⟩ }

/-- The identity of `s` in the category of oriented tangles: the class of the vertical strands
with the signs `s`.

See more: standard textbooks
-/
noncomputable def OrientedTangleHom.id (s : OrientedTangleObj) : OrientedTangleHom s s :=
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  Quot.mk _ ⟨⟨_, Tangle.signedStrands s.1 1 one_pos⟩, by
    refine (congrArg List.ofFn (funext fun k => ?_)).trans (List.ofFn_get s.1)
    show (if (!decide (s.1.get k = 1)) = true then -1 else 1) = s.1.get k
    rcases Int.units_eq_one_or (s.1.get k) with hk | hk <;> rw [hk] <;>
      simp only [hne, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte], by
    refine (congrArg List.ofFn (funext fun k => ?_)).trans (List.ofFn_get s.1)
    show (if decide (s.1.get k = 1) = true then 1 else -1) = s.1.get k
    rcases Int.units_eq_one_or (s.1.get k) with hk | hk <;> rw [hk] <;>
      simp only [hne, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte], rfl, rfl, by
    refine ⟨1, one_pos, fun k u _ => ?_⟩
    have hv : ∀ (g : ℝ → ℝ) (e : ℝ), HasDerivAt g e u →
        HasDerivAt (fun t : ℝ => !₂[(k.val : ℝ) + 1, 0, g t]) !₂[0, 0, e] u := by
      intro g e hg
      have h1 : (fun t : ℝ => !₂[(k.val : ℝ) + 1, 0, g t]) =
          fun t => !₂[(k.val : ℝ) + 1, 0, 0] + g t • !₂[0, 0, 1] := by
        funext t; ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
      have h2 : (!₂[0, 0, e] : ℝ³) = e • !₂[0, 0, 1] := by
        ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.smul_apply,
          smul_eq_mul, mul_zero, mul_one]
      rw [h1, h2]
      exact (hg.smul_const _).const_add _
    show deriv (fun t : ℝ => !₂[(k.val : ℝ) + 1, 0,
        if s.1.get k = 1 then 1 * t else 1 * (1 - t)]) u 0 = 0 ∧ deriv (fun t : ℝ =>
        !₂[(k.val : ℝ) + 1, 0, if s.1.get k = 1 then 1 * t else 1 * (1 - t)]) u 1 = 0
    split_ifs
    · rw [(hv (fun t => 1 * t) _ ((hasDerivAt_id' u).const_mul 1)).deriv]
      exact ⟨rfl, rfl⟩
    · rw [(hv (fun t => 1 * (1 - t)) _ (((hasDerivAt_id' u).const_sub 1).const_mul 1)).deriv]
      exact ⟨rfl, rfl⟩⟩

/-- The five kinds of elementary tangle: the vertical strand `id`, the crossings `pos` and `neg`,
the cap `max` and the cup `min`. Without orientation these are the elementary tangles. An
oriented elementary tangle is a kind together with a direction `rev : Bool` of its arcs
(`TangleGenerator.orientedArcs`): `(id, false)` and `(id, true)` are the upward and the downward
strand, the crossings `pos` and `neg` are crossings of upward strands for either value of `rev`, and
`(max, rev)` and `(min, rev)` are the two caps and the two cups.

See more: standard textbooks
-/
inductive TangleGenerator
  | id | pos | neg | max | min
  deriving DecidableEq

namespace TangleGenerator

/-- The number of end points of an elementary tangle on the bottom face.

See more: standard textbooks
-/
def bottom : TangleGenerator → ℕ
  | id => 1 | pos => 2 | neg => 2 | max => 2 | min => 0

/-- The number of end points of an elementary tangle on the top face.

See more: standard textbooks
-/
def top : TangleGenerator → ℕ
  | id => 1 | pos => 2 | neg => 2 | max => 0 | min => 2

/-- The width of the box of an elementary tangle in horizontal juxtaposition: one unit for each
column of end points. -/
def width (g : TangleGenerator) : ℝ := (Max.max g.bottom g.top : ℕ)

open Real in
/-- Model arcs of the elementary tangles in the box of height `1`, with the `k`-th end point of
a face at `x = k + 1 / 2`. The arcs of `id`, `pos` and `neg` go up, those of `max` and `min` go
from left to right.

Convention: the picture is the projection to the `(x, z)`-plane with `x` to the right and `z`
upward, seen from the side of negative `y`, so that of two points over one point of the picture
the one with the smaller `y` is over, as in `Tangle.planeDiagram`. Hence in `pos` the strand from
the left bottom end point, which stays at `y = 0`, passes over the other, which is pushed to
positive `y`; in `neg` it is pushed to positive `y` itself and passes under. -/
noncomputable def arcs : TangleGenerator → List (ℝ → ℝ³)
  | id => [fun s => !₂[1 / 2, 0, s]]
  | pos => [fun s => !₂[1 / 2 + smoothTransition (2 * s - 1 / 2), 0, s],
      fun s => !₂[3 / 2 - smoothTransition (2 * s - 1 / 2),
        smoothTransition (2 * s - 1 / 2) * (1 - smoothTransition (2 * s - 1 / 2)), s]]
  | neg => [fun s => !₂[1 / 2 + smoothTransition (2 * s - 1 / 2),
        smoothTransition (2 * s - 1 / 2) * (1 - smoothTransition (2 * s - 1 / 2)), s],
      fun s => !₂[3 / 2 - smoothTransition (2 * s - 1 / 2), 0, s]]
  | max => [fun s => !₂[1 / 2 + smoothTransition (2 * s - 1 / 2), 0, 2 * s * (1 - s)]]
  | min => [fun s => !₂[1 / 2 + smoothTransition (2 * s - 1 / 2), 0, 1 - 2 * s * (1 - s)]]

/-- The model arcs of the oriented elementary tangle given by `g` and the direction `rev`: the
upward and the downward strand, the two crossings of upward strands and the caps and the cups of
both directions. The arcs of a strand, a cap or a cup are traversed backwards when `rev` holds;
those of a crossing always run upward, as no other oriented crossing is elementary. -/
noncomputable def orientedArcs (g : TangleGenerator) (rev : Bool) : List (ℝ → ℝ³) :=
  if rev = true ∧ g ≠ pos ∧ g ≠ neg then g.arcs.map fun f s => f (1 - s) else g.arcs

/-- The unit tangent vectors along the horizontal juxtaposition, from left to right, of the
model tangles of a word of elementary tangles with directions. -/
noncomputable def tensorImage : List (TangleGenerator × Bool) → Set (ℝ³ × ℝ³)
  | [] => ∅
  | g :: w => (⋃ f ∈ g.1.orientedArcs g.2, Tangle.unitTangent f '' Icc 0 1) ∪
      (fun q => (q.1 + !₂[g.1.width, 0, 0], q.2)) '' tensorImage w

def padded (g : TangleGenerator) (i k : ℕ) : List (TangleGenerator × Bool) :=
  List.replicate i (id, false) ++ (g, false) :: List.replicate k (id, false)

noncomputable def khovanovTangle : TangleGenerator → ℕ → ℕ → Set ℝ³
  | max, i, n => (· + !₂[1 / 2, 0, 0]) '' (Prod.fst '' tensorImage (max.padded (i - 1) 0)) ∪
      ⋃ j : Fin (2 * n - i - 1), (fun s : ℝ =>
        !₂[((i + 2 + j.val : ℕ) : ℝ) - 2 * Real.smoothTransition (2 * s - 1 / 2), 0, s]) '' Icc 0 1
  | min, i, n => (· + !₂[1 / 2, 0, 0]) '' (Prod.fst '' tensorImage (min.padded (i - 1) 0)) ∪
      ⋃ j : Fin (2 * n - i - 1), (fun s : ℝ =>
        !₂[((i + j.val : ℕ) : ℝ) + 2 * Real.smoothTransition (2 * s - 1 / 2), 0, s]) '' Icc 0 1
  | g, i, n => (· + !₂[1 / 2, 0, 0]) '' (Prod.fst '' tensorImage (g.padded (i - 1) (2 * n - i - 1)))

def idPow (k : ℕ) : List TangleGenerator := List.replicate k id

def bottomSigns : TangleGenerator × Bool → List ℤˣ
  | (id, rev) => [if rev then -1 else 1]
  | (pos, _) | (neg, _) => [1, 1]
  | (max, rev) => if rev then [-1, 1] else [1, -1]
  | (min, _) => []

def topSigns : TangleGenerator × Bool → List ℤˣ
  | (id, rev) => [if rev then -1 else 1]
  | (pos, _) | (neg, _) => [1, 1]
  | (max, _) => []
  | (min, rev) => if rev then [1, -1] else [-1, 1]

def idWord (e : List ℤˣ) : List (TangleGenerator × Bool) := e.map fun u => (id, decide (u ≠ 1))

end TangleGenerator

/-- `T` is the model of the simple tangle of the word `w`: its box has height `1` and the sum of
the widths of the letters, and its oriented image is the juxtaposition of their model arcs. The
notion up to equivalence of tangles is `Tangle.IsSimple`. -/
def Tangle.IsSimpleModel {X : TangleSkeleton} (w : List (TangleGenerator × Bool)) (T : Tangle X) :
    Prop :=
  T.height = 1 ∧ (w ≠ [] → T.width = (w.map fun g => g.1.width).sum) ∧
    T.orientedImage = TangleGenerator.tensorImage w

/-- The tangle `T` is carried onto the box of `T'` by a rescaling `(x, y, z) ↦ (f x, y, g z)`, with
`f` and `g` smooth of positive derivative, and then joined to `T'` by a smooth family of tangles with
fixed end points. The equivalence of tangles is the equivalence relation that this relation
generates. -/
def Tangle.RescaledIsotopic {X : TangleSkeleton} (T T' : Tangle X) : Prop :=
  ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
    f 0 = 0 ∧ f T.width = T'.width ∧ g 0 = 0 ∧ g T.height = T'.height ∧ ∃ S : Tangle X,
      (∀ p, S.toFun p = !₂[f (T.toFun p 0), T.toFun p 1, g (T.toFun p 2)]) ∧ S.FixedEndIsotopic T'

/-- A tangle is simple, with word `w`, when it is equivalent to the horizontal juxtaposition of
the elementary tangles of `w`: each elementary tangle is regarded up to equivalence. -/
def Tangle.IsSimple {X : TangleSkeleton} (w : List (TangleGenerator × Bool)) (T : Tangle X) :
    Prop :=
  ∃ T' : Tangle X, Relation.EqvGen Tangle.RescaledIsotopic T T' ∧ T'.IsSimpleModel w

/-- A class of tangles up to equivalence is simple, with word `w`, when it is the class of the
horizontal juxtaposition of the elementary tangles of `w`. For `oriented = true` the arcs run as
those of the elementary tangles with the directions of their letters; for `oriented = false` the
directions of the letters and of the arcs do not matter.

See more: standard textbooks
Convention: a crossing letter is a crossing of upward strands whatever its direction `rev`, as in `TangleGenerator.orientedArcs`. For the empty word the class is that of an empty box of height `1` and any width. The tangles of the class are parametrised, and without orientation only the directions of their arcs are forgotten.
-/
def TangleClass.IsSimple {X : TangleSkeleton} (oriented : Bool) (w : List (TangleGenerator × Bool))
    (c : Quot (Tangle.RescaledIsotopic (X := X))) : Prop :=
  ∃ T : Tangle X, Quot.mk _ T = c ∧ T.height = 1 ∧
    (w ≠ [] → T.width = (w.map fun g => g.1.width).sum) ∧
    if oriented then T.orientedImage = TangleGenerator.tensorImage w
    else T.image = Prod.fst '' TangleGenerator.tensorImage w

open TangleGenerator in
/-- One **Turaev move** between two products of simple tangles, without orientation. A product is a
list of simple tangles, the top one first, and a simple tangle is a list of elementary tangles from
left to right. By a theorem of Turaev two such products are isotopic tangles exactly when a finite
chain of these moves and of their inverses joins them.

The moves `t0` to `t5'` are the moves (T0) to (T5') of the source. The source computes with
tangles, for which `(S₁ ⊗ id) · (id ⊗ S₂)` is `S₁ ⊗ S₂`. As lists of simple tangles these are
different, and the move `level` relates them. When `S₂` is empty, this move removes a row of
vertical strands from below `S₁`.

See more: standard textbooks
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.32
Convention: a move may be made on consecutive factors, between further vertical strands; the move `level` is not in the list of the source, which leaves it to the notation for products; the empty list, which does not show how many strands it has, takes part in no move. -/
inductive TuraevMove : List (List TangleGenerator) → List (List TangleGenerator) → Prop
  /-- Two simple tangles side by side, one higher than the other, exchange their heights. -/
  | t0 (S₁ S₂ : List TangleGenerator) :
      TuraevMove [S₁ ++ idPow (S₂.map top).sum, idPow (S₁.map bottom).sum ++ S₂]
        [idPow (S₁.map top).sum ++ S₂, S₁ ++ idPow (S₂.map bottom).sum]
  /-- Two simple tangles side by side, one higher than the other, are put at one height. -/
  | level (S₁ S₂ : List TangleGenerator) :
      TuraevMove [S₁ ++ idPow (S₂.map top).sum, idPow (S₁.map bottom).sum ++ S₂] [S₁ ++ S₂]
  /-- A curl is removed. -/
  | t1 : TuraevMove [[id, max], [pos, id], [id, min]] [[id]]
  /-- The other curl is removed. -/
  | t1' : TuraevMove [[id, max], [neg, id], [id, min]] [[id]]
  /-- Two opposite crossings of the same strands cancel. -/
  | t2 : TuraevMove [[pos], [neg]] [[id, id]]
  /-- Two opposite crossings of the same strands cancel, in the other order. -/
  | t2' : TuraevMove [[neg], [pos]] [[id, id]]
  /-- A strand moves across the crossing of two others. -/
  | t3 : TuraevMove [[pos, id], [id, pos], [pos, id]] [[id, pos], [pos, id], [id, pos]]
  /-- A maximum and the minimum on its right leg straighten. -/
  | t4 : TuraevMove [[max, id], [id, min]] [[id]]
  /-- A maximum and the minimum on its left leg straighten. -/
  | t4' : TuraevMove [[id, max], [min, id]] [[id]]
  /-- A crossing under one leg of a maximum moves under the other leg. -/
  | t5 : TuraevMove [[id, max], [pos, id]] [[max, id], [id, neg]]
  /-- The opposite crossing under one leg of a maximum moves under the other leg. -/
  | t5' : TuraevMove [[id, max], [neg, id]] [[max, id], [id, pos]]
  /-- A move is made on consecutive simple tangles of a product, between vertical strands. -/
  | pad (a b : ℕ) (u v : List (List TangleGenerator)) {w w' : List (List TangleGenerator)} :
      TuraevMove w w' → TuraevMove (u ++ w.map (fun s => idPow a ++ s ++ idPow b) ++ v)
        (u ++ w'.map (fun s => idPow a ++ s ++ idPow b) ++ v)

open TangleGenerator in
/-- One **oriented Turaev move** between two products of simple tangles with orientation. The
letters of the simple tangles are the oriented elementary tangles, each a kind and a direction, as
in `TangleGenerator`. By a theorem of Turaev two such products are isotopic oriented tangles exactly
when a finite chain of these moves and of their inverses joins them.

The moves `t0` to `t6'` are the moves (T0) to (T6') of the source. Two more moves relate different
lists for one and the same tangle: `level` puts two simple tangles side by side at one height, as in
`TuraevMove`, and so also removes rows of vertical strands; `rev` exchanges the two letters of a
crossing of upward strands.

See more: standard textbooks
See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.32
Convention: a move may be made on consecutive factors, between further vertical strands; the moves `level` and `rev` are not in the list of the source, which leaves the first to the notation for products and has one letter for each crossing; the empty list takes part in no move. -/
inductive OrientedTuraevMove :
    List (List (TangleGenerator × Bool)) → List (List (TangleGenerator × Bool)) → Prop
  /-- Two simple tangles side by side, one higher than the other, exchange their heights. -/
  | t0 (S₁ S₂ : List (TangleGenerator × Bool)) :
      OrientedTuraevMove
        [S₁ ++ idWord (S₂.flatMap topSigns), idWord (S₁.flatMap bottomSigns) ++ S₂]
        [idWord (S₁.flatMap topSigns) ++ S₂, S₁ ++ idWord (S₂.flatMap bottomSigns)]
  /-- Two simple tangles side by side, one higher than the other, are put at one height. -/
  | level (S₁ S₂ : List (TangleGenerator × Bool)) :
      OrientedTuraevMove
        [S₁ ++ idWord (S₂.flatMap topSigns), idWord (S₁.flatMap bottomSigns) ++ S₂] [S₁ ++ S₂]
  /-- The two letters of a crossing of upward strands stand for the same elementary tangle. -/
  | rev (g : TangleGenerator) (hg : g = pos ∨ g = neg) :
      OrientedTuraevMove [[(g, true)]] [[(g, false)]]
  /-- A curl of an upward strand is removed. -/
  | t1 : OrientedTuraevMove [[(id, false), (max, false)], [(pos, false), (id, true)],
      [(id, false), (min, true)]] [[(id, false)]]
  /-- The other curl of an upward strand is removed. -/
  | t1' : OrientedTuraevMove [[(id, false), (max, false)], [(neg, false), (id, true)],
      [(id, false), (min, true)]] [[(id, false)]]
  /-- Two opposite crossings of the same upward strands cancel. -/
  | t2 : OrientedTuraevMove [[(pos, false)], [(neg, false)]] [[(id, false), (id, false)]]
  /-- Two opposite crossings of the same upward strands cancel, in the other order. -/
  | t2' : OrientedTuraevMove [[(neg, false)], [(pos, false)]] [[(id, false), (id, false)]]
  /-- An upward strand moves across the crossing of two others. -/
  | t3 : OrientedTuraevMove
      [[(pos, false), (id, false)], [(id, false), (pos, false)], [(pos, false), (id, false)]]
      [[(id, false), (pos, false)], [(pos, false), (id, false)], [(id, false), (pos, false)]]
  /-- A maximum and the minimum on its right leg straighten, to a strand of either direction. -/
  | t4 (rev : Bool) : OrientedTuraevMove [[(max, rev), (id, rev)], [(id, rev), (min, rev)]]
      [[(id, rev)]]
  /-- A maximum and the minimum on its left leg straighten, to a strand of either direction. -/
  | t4' (rev : Bool) : OrientedTuraevMove [[(id, rev), (max, !rev)], [(min, !rev), (id, rev)]]
      [[(id, rev)]]
  /-- Two opposite crossings of an upward and a downward strand cancel: each of them is a crossing
  of upward strands with a maximum and a minimum. -/
  | t5 : OrientedTuraevMove
      [[(max, true), (id, false), (id, true)], [(id, true), (neg, false), (id, true)],
        [(id, true), (id, false), (min, true)], [(id, true), (id, false), (max, false)],
        [(id, true), (pos, false), (id, true)], [(min, false), (id, false), (id, true)]]
      [[(id, false), (id, true)]]
  /-- The two crossings of the move `t5` cancel in the other order. -/
  | t5' : OrientedTuraevMove
      [[(id, true), (id, false), (max, false)], [(id, true), (pos, false), (id, true)],
        [(min, false), (id, false), (id, true)], [(max, true), (id, false), (id, true)],
        [(id, true), (neg, false), (id, true)], [(id, true), (id, false), (min, true)]]
      [[(id, true), (id, false)]]
  /-- A crossing of two downward strands is a crossing of upward strands turned to the left, and the
  same crossing turned to the right. -/
  | t6 : OrientedTuraevMove
      [[(max, true), (id, true), (id, true)],
        [(id, true), (max, true), (id, false), (id, true), (id, true)],
        [(id, true), (id, true), (pos, false), (id, true), (id, true)],
        [(id, true), (id, true), (id, false), (min, true), (id, true)],
        [(id, true), (id, true), (min, true)]]
      [[(id, true), (id, true), (max, false)],
        [(id, true), (id, true), (id, false), (max, false), (id, true)],
        [(id, true), (id, true), (pos, false), (id, true), (id, true)],
        [(id, true), (min, false), (id, false), (id, true), (id, true)],
        [(min, false), (id, true), (id, true)]]
  /-- The move `t6` for the opposite crossing. -/
  | t6' : OrientedTuraevMove
      [[(max, true), (id, true), (id, true)],
        [(id, true), (max, true), (id, false), (id, true), (id, true)],
        [(id, true), (id, true), (neg, false), (id, true), (id, true)],
        [(id, true), (id, true), (id, false), (min, true), (id, true)],
        [(id, true), (id, true), (min, true)]]
      [[(id, true), (id, true), (max, false)],
        [(id, true), (id, true), (id, false), (max, false), (id, true)],
        [(id, true), (id, true), (neg, false), (id, true), (id, true)],
        [(id, true), (min, false), (id, false), (id, true), (id, true)],
        [(min, false), (id, true), (id, true)]]
  /-- A move is made on consecutive simple tangles of a product, between vertical strands. -/
  | pad (a b : List ℤˣ) (u v : List (List (TangleGenerator × Bool)))
      {w w' : List (List (TangleGenerator × Bool))} :
      OrientedTuraevMove w w' → OrientedTuraevMove
        (u ++ w.map (fun s => idWord a ++ s ++ idWord b) ++ v)
        (u ++ w'.map (fun s => idWord a ++ s ++ idWord b) ++ v)

namespace BraidGroup

def addStrand (n : ℕ) : BraidGroup (n + 1) →* BraidGroup (n + 2) :=
  PresentedGroup.toGroup (f := fun i : Fin n => sigma (n := n + 2) i.castSucc) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have hw : ∀ (a b : Fin n) (m : ℕ), (CoxeterSystem.alternatingWord a b m).map Fin.castSucc =
        CoxeterSystem.alternatingWord a.castSucc b.castSucc m := by
      intro a b m
      induction m generalizing a b with
      | zero => rfl
      | succ m ih => simp only [CoxeterSystem.alternatingWord_succ, List.map_concat, ih]
    have hM : ∀ a b : Fin n,
        CoxeterMatrix.A (n + 1) a.castSucc b.castSucc = CoxeterMatrix.A n a b := by
      intro a b
      show (if _ then 1 else _) = (if _ then 1 else _)
      simp only [Fin.castSucc_inj, Fin.val_castSucc]
    have key : ∀ a b : Fin n, (CoxeterSystem.braidWord (CoxeterMatrix.A n) a b).map
        (fun x => sigma (n := n + 2) x.castSucc) =
        (CoxeterSystem.braidWord (CoxeterMatrix.A (n + 1)) a.castSucc b.castSucc).map sigma := by
      intro a b
      rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM, ← hw, List.map_map]; rfl
    have rel := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (n + 2 - 1)).braidRelationsSet)
      ⟨(i.castSucc, j.castSucc), rfl⟩
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      map_list_prod, List.map_map] at rel ⊢
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    erw [key i j, key j i]
    exact rel

inductive MarkovMove : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop
  | conj {n : ℕ} (a b : BraidGroup n) : MarkovMove ⟨n, b⟩ ⟨n, a * b * a⁻¹⟩
  | stab {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
      MarkovMove ⟨n + 1, b⟩ ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩
  | destab {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
      MarkovMove ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩ ⟨n + 1, b⟩

end BraidGroup
