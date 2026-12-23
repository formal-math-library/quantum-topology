/-
Framed functions on bordisms, after Lurie, On the classification of topological field theories,
§3.4.
-/
import Canon.Geometry.Manifold.Bordism.FramedFunction
import Canon.Tangle.Higher.Framing

/-!
# Framed functions on embedded bordisms

The bordisms of a smooth family (`HigherBord.PBordSimplex`) are manifolds embedded in `ℝ^r` times a
box.  They are composed in the direction of the last of the box coordinates, their *height*.  This
file has the framed functions of Igusa on these bordisms: functions that take the ends of a bordism
to the ends of an interval, whose critical points are nondegenerate or birth-death points, with a
framing of the negative directions at them.  Framed functions on an abstract manifold are
`Manifold.FramedFunction`.  They are used in local coordinates, so that no manifold structure on
the members of a family is needed.

## Main definitions

* `Published5.FramedFunctionOn m S`: the functions on the embedded `m`-manifold `S` that are, in
  local coordinates, framed functions on `ℝ^m`.
* `Published5.BordFramedFunction σ s`: the framed functions on the member over `s` of the family `σ`
  of bordisms.
* `Published5.IsCut σ s f`: the function can be cut wherever the member can.
* `Published5.BordFramedFunction.IsTypical c`: the function is `c`-typical, that is, its
  nondegenerate critical points have index at most `c` and its birth-death points index less than
  `c`.
* `Published5.IsFramedFamily F`: the framed functions `F s` on the members of a family of bordisms
  are a smooth family with compatible framings.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

section Embedded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {S : Set V}

/-- In the local coordinates `φ` at the point `b` of the subset `S` of `V` the function `f` is the
framed function `G` on `ℝ^m`, and the vectors `v i` are its framing at `b`: the map `φ` is a smooth
embedding of `ℝ^m` that takes the origin to `b`, its image is `S` near `b`, and its differential at
the origin takes the framing vectors of `G` there to the vectors `v i`. -/
def IsFramedCoordinateSystem (f : S → ℝ) (b : S) (v : ℕ → V) (φ : EuclideanSpace ℝ (Fin m) → V)
    (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ φ ∧ φ 0 = b ∧ (∀ᶠ u in 𝓝 (b : V), u ∈ S ↔ u ∈ range φ) ∧
    (∀ x (h : φ x ∈ S), f ⟨φ x, h⟩ = G.toFun x) ∧ v = fun i => fderiv ℝ φ 0 (G.framingVector 0 i)

/-- A **framed function** on the `m`-manifold `S`, embedded in the normed space `V`: a generalised
Morse function `toFun` with a framing of its negative directions.  At every critical point `b` of
index `j` there are vectors `frame b 0, …, frame b (j - 1)` that are tangent to `S`, orthogonal to
each other for the Hessian of the function, and of square `-2`.  All other vectors are zero.

See more: eliashberg-mishachev-framed-functions p.2
Convention: the framing vectors are normalised by the Hessian, as in Lurie's definition, and not by a metric; at a birth-death point they frame the negative directions alone: the source's further vector there, the direction in which the cubic term increases, is given by the function. -/
structure FramedFunctionOn (m : ℕ) (S : Set V) where
  /-- The function. -/
  toFun : S → ℝ
  /-- The `i`-th framing vector at the point `b`. -/
  frame (b : S) (i : ℕ) : V
  exists_framedFunction (b : S) : ∃ (φ : EuclideanSpace ℝ (Fin m) → V)
    (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))),
    IsFramedCoordinateSystem toFun b (frame b) φ G

/-- The framed function `F` on `S` is of the class `K` of framed functions on `ℝ^m`: near every
point it is, in suitable local coordinates, a framed function of the class. -/
def FramedFunctionOn.IsOfClass
    (K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))))
    (F : FramedFunctionOn m S) : Prop :=
  ∀ b, ∃ φ, ∃ G ∈ K, IsFramedCoordinateSystem F.toFun b (F.frame b) φ G

/-- The vector `w` is the positive cubic direction of the function `f` on `ℝ^m` at the origin, a
birth-death point of index `j`: in local coordinates in which `f` has the birth-death normal form,
`w` is the last coordinate vector. -/
def IsCubicDirection (f : EuclideanSpace ℝ (Fin m) → ℝ) (j : ℕ)
    (w : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (n : ℕ) (e : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin m)))
    (ψ : PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞),
    0 ∈ ψ.source ∧ ψ 0 = 0 ∧ j ≤ n ∧
      (∀ y ∈ ψ.source, f y = f 0 + birthDeathNormalForm n j (e.repr (ψ y))) ∧
        fderiv ℝ ψ 0 w = e (Fin.last n)

variable {T : Type*} {S : T → Set V}

/-- The `i`-th framing vectors of the framed functions `F t` on the members `S t` of a family, as a
function on the total space of the family. -/
def framingField (F : ∀ t, FramedFunctionOn m (S t)) (i : ℕ)
    (p : {p : T × V // p.2 ∈ S p.1}) : V :=
  (F p.1.1).frame ⟨p.1.2, p.2⟩ i

/-- The framings of the framed functions `F t` on the members `S t` of a family are compatible.

* The `i`-th framing vector is continuous in `t` and the point together, along the critical points
  at which it is not zero.
* At a birth-death point of index `j` the additional vector of the nearby critical points of index
  `j + 1` tends, up to positive factors, to the direction in which the cubic term increases. -/
def HasCompatibleFrames [TopologicalSpace T] (F : ∀ t, FramedFunctionOn m (S t)) : Prop :=
  (∀ i, ContinuousOn (framingField F i) {p | framingField F i p ≠ 0}) ∧
  ∀ t (b : S t), ∃ φ G, IsFramedCoordinateSystem (F t).toFun b ((F t).frame b) φ G ∧
    ∀ j, IsBirthDeathPoint (𝓡 m) G.toFun 0 j → ∃ (w : EuclideanSpace ℝ (Fin m)) (c : _ → ℝ),
      IsCubicDirection G.toFun j w ∧ (∀ p, 0 < c p) ∧
        Tendsto (fun p => c p • framingField F j p) (𝓝[{p | framingField F j p ≠ 0}] ⟨(t, b), b.2⟩)
          (𝓝 (fderiv ℝ φ 0 w))

end Embedded

/-- The height of a point of `ℝ^r × ℝ^(d+1)`: the last of its box coordinates. -/
abbrev height {r d : ℕ} (v : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) : ℝ := v (Sum.inr (Fin.last d))

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l} {s : ExtSimplex l}

/-- The lower end in the direction `i` of the bordism `B` that is the member over `s` of the family
`σ`: the right end point of the first interval. -/
def lowerEnd (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l) (i : Fin (d + 1)) : ℝ :=
  (σ.I i).b 0 s

/-- The upper end in the direction `i` of the bordism `B` that is the member over `s` of the family
`σ`: the left end point of the last interval. -/
def upperEnd (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l) (i : Fin (d + 1)) : ℝ :=
  (σ.I i).a (Fin.last (k i)) s

/-- A **framed function** on the bordism `B`, the member over `s` of the smooth family `σ` of
`m`-dimensional bordisms.  In every direction `i` it lies between its ends `lowerEnd σ s i` and
`upperEnd σ s i`; beyond them the member has open collars.  In a direction with a single interval
nothing lies between the ends.  Bordisms are composed in the direction of the last box coordinate,
the height.

* The function is in `Fun(B)`: its fibres over the levels of the two ends are the slices of `B`
  there, and `B` goes to the values between these levels; on the sides of `B`, the ends in the other
  directions, it is the height; and it has no critical points on the boundary of `B`, nor in the
  collars.
* It is a generalised Morse function, and at every critical point `b` of index `j` there are
  vectors `frame b 0, …, frame b (j - 1)` that are tangent to `B`, orthogonal to each other for the
  Hessian of the function, and of square `-2`.  All other vectors are zero.

See more: lurie-classification-tft-cobordism-hypothesis p.72
See more: standard textbooks
Convention: the bordism is a member of a smooth family of embedded bordisms; its ends are slices at two levels `t₀ < t₁`, and the function takes it to `[t₀, t₁]` in place of `[0, 1]`; the function is given on the bordism with open collars, where it has no critical points. -/
structure BordFramedFunction (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l) extends
    FramedFunctionOn m (fibre σ.M s) where
  lt_iff_lt (b : fibre σ.M s) (t : ℝ)
    (ht : t = lowerEnd σ s (Fin.last d) ∨ t = upperEnd σ s (Fin.last d)) :
    (toFun b < t ↔ height b.1 < t) ∧ (t < toFun b ↔ t < height b.1)
  eq_height (b : fibre σ.M s) (i : Fin d)
    (hb : b.1 (Sum.inr i.castSucc) = lowerEnd σ s i.castSucc ∨
      b.1 (Sum.inr i.castSucc) = upperEnd σ s i.castSucc) : toFun b = height b.1
  exists_isRegularPoint (b : fibre σ.M s) (i : Fin (d + 1))
    (hb : b.1 (Sum.inr i) ≤ lowerEnd σ s i ∨ upperEnd σ s i ≤ b.1 (Sum.inr i)) :
    ∃ φ G, IsFramedCoordinateSystem toFun b (frame b) φ G ∧
      IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun (0 : EuclideanSpace ℝ (Fin m))

/-- The function `f` on the member over `s` of the family `σ` is **cut** wherever the member may be
cut: over the intervals of every direction it is the height, and what lies below or above a level
there goes to the values below or above this level. -/
def IsCut (σ : PBordSimplex r m (d + 1) k l) (s : ExtSimplex l) (f : fibre σ.M s → ℝ) : Prop :=
  (∀ (b : fibre σ.M s) (j : Fin (k (Fin.last d) + 1)),
    ∀ t ∈ Icc ((σ.I (Fin.last d)).a j s) ((σ.I (Fin.last d)).b j s),
      (f b < t ↔ height b.1 < t) ∧ (t < f b ↔ t < height b.1)) ∧
  ∀ (b : fibre σ.M s) (i : Fin d) (j : Fin (k i.castSucc + 1)),
    b.1 (Sum.inr i.castSucc) ∈ Icc ((σ.I i.castSucc).a j s) ((σ.I i.castSucc).b j s) →
      f b = height b.1

/-- The framed function `F` is `c`-**typical**: its nondegenerate critical points have index at most
`c`, and its birth-death points have index less than `c`.  For `c < 0` it has no critical points,
and for `c ≥ m` nothing is asked.

See more: lurie-classification-tft-cobordism-hypothesis p.73
See more: standard textbooks -/
def BordFramedFunction.IsTypical (c : ℤ) (F : BordFramedFunction σ s) : Prop :=
  F.IsOfClass {G | G.IsKTypical c}

/-- The framed functions `F s` on the members of a smooth family of bordisms are a **smooth family
of framed functions**.

* Near every point of the total space the function is the restriction of a smooth function of the
  point and the parameter.
* The framing vectors are continuous in the parameter and the point together, and at a birth-death
  point the additional vector of the nearby critical points tends to the direction in which the
  cubic term increases.

See more: eliashberg-mishachev-framed-functions p.4
Convention: the foliation is that of the total space of the family by its members; the framing vectors are normalised by the Hessian, as in Lurie's definition, and not by a metric, so that at a birth-death point only their directions converge. -/
def IsFramedFamily (F : ∀ s, BordFramedFunction σ s) : Prop :=
  (∀ p : {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) // p.2 ∈ fibre σ.M p.1},
    ∃ g : (Fin (l + 1) → ℝ) × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ q in 𝓝 p, (F q.1.1).toFun ⟨q.1.2, q.2⟩ = g (q.1.1.1, q.1.2)) ∧
  HasCompatibleFrames fun s => (F s).toFramedFunctionOn

end Published5
