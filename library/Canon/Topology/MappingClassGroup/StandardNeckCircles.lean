/-
The circles about the gluing points of the surfaces made of chains of tori, as framed spheres, and
the discs at the two ends, after Juhász, Defining and classifying TQFTs via surgery, Section 5.1.
-/
import Canon.Topology.MappingClassGroup.StandardSurface
import Canon.Manifold.FramedSphere
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Topology.TorusChain.NeckCircle

/-!
# The neck circles of `Σ_g`

For `0 ≤ j ≤ g` a circle of radius `1/2` in angles goes round a point of the chain: for `j = 0`
round the first end, for `j = g` round the last end, and otherwise round the neck after torus
number `j`.  Thickened, it is a framed `1`-sphere.  The two ends also get closed discs.

The x-axis of the source is the direction along the chain, so the side of smaller x of the
circle number `j` is the one with the first `j` tori.

## Main definitions

* `StandardSurface.neckCircle g j`: the framed circle number `j`.
* `StandardSurface.firstDisc g`, `StandardSurface.lastDisc g`: the discs at the two ends.
-/

open Set Real Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface

/-- The angles of the point of the thickened circle number `j` at `x` and height `t`.  With
`ρ± = 1/2 ± arctan t / 16` it is `(π + ρ₊ x₀, ρ₊ x₁)`, counterclockwise about the first end, if
`j = 0 < g`, and `(ρ₋ x₀, -ρ₋ x₁)`, clockwise about `(1, 1)`, otherwise. -/
def neckAngles (g : ℕ) (j : Fin (g + 1)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ × ℝ :=
  if 0 < g ∧ j.val = 0 then
    (π + (1 / 2 + arctan t / 16) * x 0, (1 / 2 + arctan t / 16) * x 1)
  else ((1 / 2 - arctan t / 16) * x 0, -((1 / 2 - arctan t / 16) * x 1))

/-- The piece in which circle number `j` lies: torus number `j - 1` counted from `0`, and the
first piece for `j = 0` or `g = 0`. -/
def neckPiece : (g : ℕ) → Fin (g + 1) → Fin (chainLength g)
  | 0, _ => ⟨0, Nat.two_pos⟩
  | g + 1, j => ⟨j.val - 1, by
    show j.val - 1 < g + 1
    omega⟩

/-- `neckAngles` is one of the annulus maps of `TorusChain.NeckCircle`. -/
theorem neckAngles_eq_tube (g : ℕ) (j : Fin (g + 1)) :
    ∃ c s : ℝ, s ^ 2 = 1 ∧ neckAngles g j = TorusChain.NeckCircle.tube c s ∧
      (0 < g ∧ j.val = 0 → c = π) ∧ (¬(0 < g ∧ j.val = 0) → c = 0) := by
  by_cases h : 0 < g ∧ j.val = 0
  · refine ⟨π, 1, one_pow 2, ?_, fun _ => rfl, fun h' => absurd h h'⟩
    funext x t
    rw [neckAngles, if_pos h]
    simp [TorusChain.NeckCircle.tube, TorusChain.NeckCircle.radius]
  · refine ⟨0, -1, by norm_num, ?_, fun h' => absurd h' h, fun _ => rfl⟩
    funext x t
    rw [neckAngles, if_neg h]
    simp [TorusChain.NeckCircle.tube, TorusChain.NeckCircle.radius, sub_eq_add_neg, neg_div]

/-- The thickened circle lies in the region of its piece. -/
theorem neckAngles_mem (g : ℕ) (j : Fin (g + 1)) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (t : ℝ) :
    (Circle.exp (neckAngles g j x t).1, Circle.exp (neckAngles g j x t).2) ∈
      chainRegion g (neckPiece g j) := by
  obtain ⟨c, s, hs, he, hc, hc'⟩ := neckAngles_eq_tube g j
  have hr := TorusChain.NeckCircle.sq_add_sq_tube hs hx t
  have hm := TorusChain.NeckCircle.radius_mem hs t
  rw [mem_Ioo] at hm
  rw [he]
  simp only [TorusChain.NeckCircle.tube]
  have hlt : (TorusChain.NeckCircle.radius s t * x 0) ^ 2 +
      (s * (TorusChain.NeckCircle.radius s t * x 1)) ^ 2 < 1 := by
    rw [hr]; nlinarith
  cases g with
  | zero =>
    rw [hc' (fun h => lt_irrefl 0 h.1), zero_add]
    simp only [chainRegion, neckPiece, ↓reduceIte, mem_ofPred_eq]
    rw [(TorusChain.NeckCircle.dist_near_one hlt).1]
    exact hlt
  | succ g =>
    by_cases h : j.val = 0
    · rw [hc ⟨g.succ_pos, h⟩]
      obtain ⟨-, h2⟩ := TorusChain.NeckCircle.dist_near_negOne hlt
      refine ⟨fun _ => by linarith, fun h0 => ?_⟩
      simp [neckPiece, h] at h0
    · rw [hc' (fun h' => h h'.2), zero_add]
      obtain ⟨h1, h2⟩ := TorusChain.NeckCircle.dist_near_one hlt
      refine ⟨fun _ => ?_, fun _ => by linarith⟩
      rw [h1, hr]
      nlinarith

/-- The point of `Σ_g` on the thickened circle number `j` at `x` and height `t`. -/
def neckPoint (g : ℕ) (j : Fin (g + 1))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 1)) :
    ChainSpace g :=
  Quot.mk _ ⟨(neckPiece g j, (Circle.exp (neckAngles g j p.1 (p.2 0)).1,
    Circle.exp (neckAngles g j p.1 (p.2 0)).2)),
    neckAngles_mem g j (mem_sphere_zero_iff_norm.1 p.1.2) _⟩

/-- The thickened circle has no self-intersection. -/
theorem neckPoint_injective (g : ℕ) (j : Fin (g + 1)) : Function.Injective (neckPoint g j) := by
  rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨y, hy⟩, u⟩ h
  have e := congrArg (fun a : ChainPiece g => a.1.2) 
    (TorusChain.Topo.mk_injective_piece (a := ⟨(neckPiece g j, _), neckAngles_mem g j
      (mem_sphere_zero_iff_norm.1 hx) (t 0)⟩) (b := ⟨(neckPiece g j, _), neckAngles_mem g j
      (mem_sphere_zero_iff_norm.1 hy) (u 0)⟩) rfl h)
  simp only [Prod.mk.injEq] at e
  obtain ⟨c, s, hs, he, -, -⟩ := neckAngles_eq_tube g j
  rw [he] at e
  have hxn := mem_sphere_zero_iff_norm.1 hx
  have hyn := mem_sphere_zero_iff_norm.1 hy
  have bound : ∀ {z : EuclideanSpace ℝ (Fin 2)}, ‖z‖ = 1 → ∀ w : ℝ,
      |TorusChain.NeckCircle.radius s w * z 0| < 1 ∧
        |s * (TorusChain.NeckCircle.radius s w * z 1)| < 1 := by
    intro z hz w
    have hr := TorusChain.NeckCircle.sq_add_sq_tube hs hz w
    have hm := TorusChain.NeckCircle.radius_mem hs w
    rw [mem_Ioo] at hm
    constructor <;> rw [← sq_lt_one_iff_abs_lt_one] <;>
      nlinarith [sq_nonneg (TorusChain.NeckCircle.radius s w * z 0),
        sq_nonneg (s * (TorusChain.NeckCircle.radius s w * z 1))]
  have key : ∀ a b : ℝ, |a - b| < 2 * π → Circle.exp a = Circle.exp b → a = b := by
    intro a b hab heq
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 heq
    obtain ⟨h1, h2⟩ := abs_lt.1 hab
    have hn1 : n < 1 := by
      by_contra hh
      have : (1 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hh
      nlinarith [pi_pos]
    have hn2 : -1 < n := by
      by_contra hh
      have : (n : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hh
      nlinarith [pi_pos]
    obtain rfl : n = 0 := by omega
    simpa using hn
  obtain ⟨bx0, bx1⟩ := bound hxn (t 0)
  obtain ⟨by0, by1⟩ := bound hyn (u 0)
  simp only [abs_lt] at bx0 bx1 by0 by1
  obtain ⟨h1, h2⟩ := TorusChain.NeckCircle.tube_injective (c := c) hs hxn hyn (t := t 0) (u := u 0)
    (Prod.ext (key _ _ (abs_lt.2 (by
        simp only [TorusChain.NeckCircle.tube]
        constructor <;> linarith [pi_gt_three])) e.1)
      (key _ _ (abs_lt.2 (by
        simp only [TorusChain.NeckCircle.tube]
        constructor <;> linarith [pi_gt_three])) e.2))
  subst h1
  exact Prod.ext rfl (PiLp.ext fun i => by fin_cases i; exact h2)

/-- The thickened circle is smooth. -/
theorem contMDiff_neckPoint (g : ℕ) (j : Fin (g + 1)) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (neckPoint g j) ∧
      ∀ p, ((sphereOrientation 1).prod (Manifold.Orientation.euclidean 1)).PreservesAt
        (-(TorusChain.chartOrientation g)) (neckPoint g j) p := by
  obtain ⟨c, s, hs, he, -, -⟩ := neckAngles_eq_tube g j
  let k : TorusChain.Atlas.Idx g := ⟨neckPiece g j, ⟨_, neckAngles_mem g j
    (x := EuclideanSpace.single 0 1) (by simp) 0⟩⟩
  have hF : neckPoint g j =
      TorusChain.PieceCover.cover k ∘ TorusChain.NeckCircle.turnTube c s := by
    funext p
    have h := (TorusChain.PieceCover.cover_turn k
      (neckAngles_mem g j (mem_sphere_zero_iff_norm.1 p.1.2) (p.2 0))).2
    rw [Function.comp_apply, TorusChain.NeckCircle.turnTube, ← he]
    exact h.symm
  have hdom : ∀ p, TorusChain.NeckCircle.turnTube c s p ∈
      TorusChain.PieceCover.coverDom k := fun p => by
    rw [TorusChain.NeckCircle.turnTube, ← he]
    exact (TorusChain.PieceCover.cover_turn k
      (neckAngles_mem g j (mem_sphere_zero_iff_norm.1 p.1.2) (p.2 0))).1
  rw [hF]
  refine ⟨fun p => (TorusChain.PieceCover.contMDiffAt_cover k (hdom p)).comp p
    (TorusChain.NeckCircle.contMDiff_turnTube c s p), fun p => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (TorusChain.PieceCover.preservesAt_cover k (hdom p)))
    (TorusChain.NeckCircle.preservesAt_neg_turnTube hs p)
    ((TorusChain.PieceCover.contMDiffAt_cover k (hdom p)).mdifferentiableAt (by simp))
    ((TorusChain.NeckCircle.contMDiff_turnTube c s p).mdifferentiableAt (by simp))

/-- The circle `s_j` of `Σ_g`, `0 ≤ j ≤ g`, as a framed `1`-sphere.  Its core is the circle of
radius `1/2` in angles about the point `(1, 1)` of torus `j` (counted from `1`), run so that it
bounds the tori up to number `j`; `s_0` is the one about `(-1, 1)` of torus `1`, bounding the
small disc there.  The height `t` increases towards the side of larger x, which makes the
thickening reverse orientation.

See more: juhasz-tqft-via-surgery p.35
See more: juhasz-tqft-via-surgery p.36
See more: juhasz-tqft-via-surgery p.35
Convention: the small number ε of the source is `1/2`, so each inner circle is the middle of its neck; the circle is parametrised by angle, and the chosen neighbourhood is the annulus `|ρ - 1/2| ≤ π/64` of height `t ↦ ρ = 1/2 ± arctan t / 16`; orientations are boundary orientations, outward normal first; for `g = 0` the only circle is the equator of the two discs, bounding the second, which holds the first end. -/
def neckCircle (g : ℕ) (j : Fin (g + 1)) :
    Manifold.FramedSphere.Embedding (TorusChain.chartOrientation g) 1 1 where
  toFun p := neckPoint g j (p.1, p.2)
  injective' _ _ h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (neckPoint_injective g j h)
    exact Prod.ext h1 (Subtype.ext h2)
  exists_extension' := ⟨neckPoint g j, (contMDiff_neckPoint g j).1, fun _ => rfl,
    fun p => (contMDiff_neckPoint g j).2 (p.1, p.2)⟩

/-- Half of a point of the unit disc has squared norm below `1`. -/
theorem sq_half_lt_one (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((v : EuclideanSpace ℝ (Fin 2)) 0 / 2) ^ 2 + ((v : EuclideanSpace ℝ (Fin 2)) 1 / 2) ^ 2 < 1 := by
  have h : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  nlinarith

/-- The disc about the first end `p_g = (-1, 1)` of the first torus, of radius `1/2` in angles;
on the unit circle it is `s_0` run backwards.  For `g = 0` the first end is `(-1, 1)` of the
second disc.

See more: juhasz-tqft-via-surgery p.36
Convention: the disc of radius ε = 1/2 about the point, linear in the angles; it ends on `s_0` at the same parameter up to the reflection `(x₀, x₁) ↦ (x₀, -x₁)` that reverses the circle. -/
def firstDisc : (g : ℕ) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → StandardSurface g
  | 0, v => (Quot.mk _ ⟨((⟨1, Nat.one_lt_two⟩ : Fin (chainLength 0)),
      (Circle.exp (π + -((v : EuclideanSpace ℝ (Fin 2)) 0 / 2)),
        Circle.exp ((v : EuclideanSpace ℝ (Fin 2)) 1 / 2))), by
    simp only [chainRegion, Nat.one_ne_zero, ↓reduceIte, mem_ofPred_eq]
    rw [(TorusChain.NeckCircle.dist_near_negOne (by rw [neg_sq]; exact sq_half_lt_one v)).1,
      neg_sq]
    exact sq_half_lt_one v⟩ : ChainSpace 0)
  | g + 1, v => (Quot.mk _ ⟨((⟨0, g.succ_pos⟩ : Fin (chainLength (g + 1))),
      (Circle.exp (π + (v : EuclideanSpace ℝ (Fin 2)) 0 / 2),
        Circle.exp (-((v : EuclideanSpace ℝ (Fin 2)) 1 / 2)))), by
    refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
    have := (TorusChain.NeckCircle.dist_near_negOne
      (a := (v : EuclideanSpace ℝ (Fin 2)) 0 / 2) (b := -((v : EuclideanSpace ℝ (Fin 2)) 1 / 2))
      (by rw [neg_sq]; exact sq_half_lt_one v)).2
    linarith⟩ : ChainSpace (g + 1))

/-- The disc about the last end `q_g = (1, 1)` of the last torus, of radius `1/2` in angles; on
the unit circle it is `s_g` run backwards.  For `g = 0` the last end is `(1, 1)` of the first
disc.

See more: juhasz-tqft-via-surgery p.36
Convention: the disc of radius ε = 1/2 about the point, linear in the angles; it ends on `s_g` at the same parameter up to the reflection `(x₀, x₁) ↦ (x₀, -x₁)` that reverses the circle. -/
def lastDisc : (g : ℕ) → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → StandardSurface g
  | 0, v => (Quot.mk _ ⟨((⟨0, Nat.two_pos⟩ : Fin (chainLength 0)),
      (Circle.exp ((v : EuclideanSpace ℝ (Fin 2)) 0 / 2),
        Circle.exp ((v : EuclideanSpace ℝ (Fin 2)) 1 / 2))), by
    simp only [chainRegion, ↓reduceIte, mem_ofPred_eq]
    rw [(TorusChain.NeckCircle.dist_near_one (sq_half_lt_one v)).1]
    exact sq_half_lt_one v⟩ : ChainSpace 0)
  | g + 1, v => (Quot.mk _ ⟨((Fin.last g : Fin (chainLength (g + 1))),
      (Circle.exp ((v : EuclideanSpace ℝ (Fin 2)) 0 / 2),
        Circle.exp ((v : EuclideanSpace ℝ (Fin 2)) 1 / 2))), by
    refine ⟨fun h => absurd h (lt_irrefl g), fun _ => ?_⟩
    have := (TorusChain.NeckCircle.dist_near_one (sq_half_lt_one v)).2
    linarith⟩ : ChainSpace (g + 1))

end StandardSurface
