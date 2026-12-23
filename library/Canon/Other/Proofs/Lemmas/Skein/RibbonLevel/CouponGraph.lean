import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.FrameLoops
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Legs

/-!
# Families of ribbon graphs with coupons

A family of ribbon graphs in the slab, with time in a compact space, has embedded squares as
coupons, on whose horizontal sides the arcs end at right angles, and with each square a path of
frames from a flat one to its differential at the centre. Small slow shells about all centres are
clear of the rest of the graphs.

## Main definitions

* `Canon.Skein.RibbonLevel.CouponGraph`: such families.
* `Canon.Skein.RibbonLevel.CouponGraph.Shelling`: shells clear of the rest.

## Main statements

* `Canon.Skein.RibbonLevel.CouponGraph.nonempty_shelling`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The square round the origin. -/
abbrev centredSquare : Set (ℝ × ℝ) := Icc ((-1 / 2, -1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2)

/-- The sign of the framing of an end in a drawing. -/
def frameSign (a : TangleEnd κ) : ℝ := if a.2 then -1 else 1

/-- A place of a coupon in the square round the origin. -/
def centredPlace (l : CouponLabel κ Coupon) (p : l.Port) : ℝ × ℝ :=
  ((l.portPoint p).1 - 1 / 2, if p.isRight then 1 / 2 else -1 / 2)

lemma frameSign_sq (a : TangleEnd κ) : frameSign a * frameSign a = 1 := by
  unfold frameSign; split_ifs <;> norm_num

lemma abs_centredPlace_lt (l : CouponLabel κ Coupon) (p : l.Port) :
    |(centredPlace l p).1| < 1 / 2 := by
  have key : ∀ {n : ℕ} (j : Fin n), |((j : ℕ) + 1 : ℝ) / (n + 1) - 1 / 2| < 1 / 2 := fun {n} j => by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have h1 : 0 < ((j : ℕ) + 1 : ℝ) / (n + 1) := by positivity
    have h2 : ((j : ℕ) + 1 : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rcases p with j | j <;> exact key j

lemma centredPlace_injective (l : CouponLabel κ Coupon) : Function.Injective (centredPlace l) := by
  have key : ∀ {n : ℕ} (i j : Fin n),
      ((i : ℕ) + 1 : ℝ) / (n + 1) - 1 / 2 = ((j : ℕ) + 1 : ℝ) / (n + 1) - 1 / 2 → i = j :=
    fun {n} i j h => by
      have : ((i : ℕ) : ℝ) = (j : ℕ) := by
        have := (div_left_inj' (by positivity : ((n : ℝ) + 1) ≠ 0)).1 (sub_left_injective h)
        linarith
      exact Fin.ext (by exact_mod_cast this)
  rintro (i | i) (j | j) h <;>
    simp only [centredPlace, CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (key i j h.1)
  · norm_num at h
  · norm_num at h
  · exact congrArg Sum.inr (key i j h.1)

lemma centredPlace_mem (l : CouponLabel κ Coupon) (p : l.Port) :
    centredPlace l p ∈ centredSquare := by
  have h := abs_lt.1 (abs_centredPlace_lt l p)
  rcases p with j | j <;>
    exact ⟨⟨by linarith [h.1], by norm_num [centredPlace]⟩,
      by linarith [h.2], by norm_num [centredPlace]⟩

namespace Strands

variable (K : Strands κ Coupon) (bottom : Level (Fin K.numBottom)) (top : Level (Fin K.numTop))

/-- The point and framing vector of an end on a face. -/
def faceData : Fin K.numBottom ⊕ Fin K.numTop → Point × Point :=
  Sum.elim
    (fun i => (!₂[(bottom i).1.1, -1, (bottom i).1.2], !₂[(bottom i).2.1, 0, (bottom i).2.2]))
    fun j => (!₂[(top j).1.1, 1, (top j).1.2], !₂[(top j).2.1, 0, (top j).2.2])

end Strands

variable {A : Type w} [TopologicalSpace A] {K : Strands κ Coupon}

/-- The arcs start at the stop: at the place of a square at right angles to its side, framed
along it as in a drawing, or at an end on a face, leaving it strictly into the slab. -/
def StartsAt (centre : Fin K.numCoupons → A → Point) (shell : Fin K.numCoupons → ShellData A)
    (bottom : Level (Fin K.numBottom)) (top : Level (Fin K.numTop)) (f : TimedArc A) :
    Stop K.label K.numBottom K.numTop → Prop
  | .inl p => ∀ a, ∃ k e : ℝ, 0 < k ∧ 0 < e * frameSign ((K.label p.1).portEnd p.2) ∧
      f.curve a 0 = (centre p.1 a + (shell p.1).square a (centredPlace (K.label p.1) p.2),
        (shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2) (e, 0)) ∧
      f.velocity a 0 = (shell p.1).squareDeriv a (centredPlace (K.label p.1) p.2)
        (0, k * (centredPlace (K.label p.1) p.2).2)
  | .inr x => ∀ a, f.curve a 0 = K.faceData bottom top x ∧
      0 < (if x.isRight then -1 else 1) * f.velocity a 0 1

variable (A K) in
/-- A family of ribbon graphs in the slab with squares as coupons. -/
structure CouponGraph where
  /-- The circles. -/
  loop : Fin K.numLoops → A → ℝ → Point × Point
  /-- The velocities of the circles. -/
  loopVelocity : Fin K.numLoops → A → ℝ → Point
  /-- The arcs between the sides of the squares and the faces. -/
  edge : Fin K.numEdges → TimedArc A
  /-- The centres of the squares. -/
  centre : Fin K.numCoupons → A → Point
  /-- The squares and the paths of frames at their centres. -/
  shell : Fin K.numCoupons → ShellData A
  /-- The level at the bottom. -/
  bottom : Level (Fin K.numBottom)
  /-- The level at the top. -/
  top : Level (Fin K.numTop)
  continuous_loop : ∀ i, Continuous fun p : A × ℝ => loop i p.1 p.2
  continuous_loopVelocity : ∀ i, Continuous fun p : A × ℝ => loopVelocity i p.1 p.2
  hasDerivAt_loop : ∀ i a t, HasDerivAt (fun u => (loop i a u).1) (loopVelocity i a t) t
  periodic : ∀ i a t, loop i a (t + 1) = loop i a t
  continuous_centre : ∀ c, Continuous (centre c)
  isFlat : ∀ c a, IsFlatFrame ((shell c).frame a 0)
  start_tail : ∀ i, StartsAt centre shell bottom top (edge i) (K.tail i).1
  start_head : ∀ i, StartsAt centre shell bottom top (edge i).reverse (K.head i).1
  independent_loop : ∀ i a t, LinearIndependent ℝ ![loopVelocity i a t, (loop i a t).2]
  independent_edge : ∀ i a, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![(edge i).velocity a t, ((edge i).curve a t).2]
  injOn : ∀ a, InjOn (fun p : (Fin K.numLoops ⊕ Fin K.numEdges) × ℝ =>
      (Sum.elim (fun i => loop i a p.2) (fun i => (edge i).curve a p.2) p.1).1)
    {p | p.2 ∈ Sum.elim (fun _ => Ico (0 : ℝ) 1) (fun _ => Icc (0 : ℝ) 1) p.1}
  loop_notMem : ∀ i a t c, ∀ q ∈ centredSquare, (loop i a t).1 ≠ centre c a + (shell c).square a q
  edge_notMem : ∀ i a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c, ∀ q ∈ centredSquare,
    ((edge i).curve a t).1 ≠ centre c a + (shell c).square a q
  disjoint_squares : ∀ a c c', ∀ q ∈ centredSquare, ∀ q' ∈ centredSquare,
    centre c a + (shell c).square a q = centre c' a + (shell c').square a q' → c = c'
  isLevel_bottom : IsLevel bottom
  isLevel_top : IsLevel top
  loop_mem : ∀ i a t, (loop i a t).1 1 ∈ Ioo (-1 : ℝ) 1
  edge_mem : ∀ i a, ∀ t ∈ Ioo (0 : ℝ) 1, ((edge i).curve a t).1 1 ∈ Ioo (-1 : ℝ) 1
  square_mem : ∀ c a, ∀ q ∈ centredSquare, (centre c a + (shell c).square a q) 1 ∈ Ioo (-1 : ℝ) 1

namespace CouponGraph

variable (G : CouponGraph A K)

/-- The point of a square. -/
def squarePoint (c : Fin K.numCoupons) (a : A) (q : ℝ × ℝ) : Point :=
  G.centre c a + (G.shell c).square a q

lemma continuous_squarePoint (c : Fin K.numCoupons) :
    Continuous fun p : A × (ℝ × ℝ) => G.squarePoint c p.1 p.2 :=
  ((G.continuous_centre c).comp continuous_fst).add (G.shell c).continuous_square

lemma zero_mem_centredSquare : (0 : ℝ × ℝ) ∈ centredSquare := by
  constructor <;> constructor <;> norm_num

lemma squarePoint_zero (c : Fin K.numCoupons) (a : A) : G.squarePoint c a 0 = G.centre c a := by
  simp [squarePoint, (G.shell c).square_zero]

lemma centre_mem (c : Fin K.numCoupons) (a : A) : G.centre c a 1 ∈ Ioo (-1 : ℝ) 1 := by
  rw [← G.squarePoint_zero c a]; exact G.square_mem c a 0 zero_mem_centredSquare

lemma abs_faceData_height (x : Fin K.numBottom ⊕ Fin K.numTop) :
    |(K.faceData G.bottom G.top x).1 1| = 1 := by
  rcases x with i | j <;> simp [Strands.faceData]

lemma centredPlace_ne_zero (p : Σ c, (K.label c).Port) : centredPlace (K.label p.1) p.2 ≠ 0 :=
  fun h => by
    have := congrArg Prod.snd h
    simp only [centredPlace, Prod.snd_zero] at this
    split_ifs at this <;> norm_num at this

lemma start_ne_centre {f : TimedArc A} {s : Stop K.label K.numBottom K.numTop}
    (h : StartsAt G.centre G.shell G.bottom G.top f s) (a : A) (c : Fin K.numCoupons) :
    (f.curve a 0).1 ≠ G.centre c a := by
  intro he
  rcases s with p | x
  · obtain ⟨k, e, -, -, hc, -⟩ := h a
    rw [hc, ← G.squarePoint_zero c a] at he
    obtain rfl := G.disjoint_squares a _ _ _ (centredPlace_mem _ _) _ zero_mem_centredSquare he
    exact centredPlace_ne_zero p ((G.shell p.1).injOn_square a (centredPlace_mem _ _)
      zero_mem_centredSquare (add_left_cancel he))
  · have h1 := G.abs_faceData_height x
    rw [← (h a).1, he] at h1
    exact absurd h1 (abs_lt.2 (G.centre_mem c a)).ne

lemma edge_ne_centre (i : Fin K.numEdges) (a : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (c : Fin K.numCoupons) : ((G.edge i).curve a t).1 ≠ G.centre c a := by
  rcases ht.1.eq_or_lt with rfl | h0
  · exact G.start_ne_centre (G.start_tail i) a c
  rcases ht.2.eq_or_lt with rfl | h1
  · simpa using G.start_ne_centre (G.start_head i) a c
  rw [← G.squarePoint_zero c a]
  exact G.edge_notMem i a t ⟨h0, h1⟩ c 0 zero_mem_centredSquare

lemma exists_loop_eq_mod (i : Fin K.numLoops) (a : A) (t : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1, G.loop i a t = G.loop i a u ∧
      G.loopVelocity i a t = G.loopVelocity i a u := by
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have hp : Function.Periodic (G.loop i a) 1 := G.periodic i a
  have e : ∀ u, G.loop i a (u - ⌊t⌋) = G.loop i a u := fun u => by
    simpa using hp.sub_int_mul_eq (x := u) ⌊t⌋
  refine ⟨(e t).symm, ?_⟩
  have hd : HasDerivAt (fun u => (G.loop i a (u - ⌊t⌋)).1) (G.loopVelocity i a (Int.fract t)) t :=
    (G.hasDerivAt_loop i a (t - ⌊t⌋)).comp_sub_const t _
  exact (G.hasDerivAt_loop i a t).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun u => congrArg Prod.fst (e u).symm))

/-- Shells clear of the rest: within the radius of a centre there is nothing but its square. -/
structure Shelling where
  /-- The radius. -/
  radius : ℝ
  /-- The slowness of the shells. -/
  delta : Fin K.numCoupons → ℝ
  /-- The size of the shells. -/
  eps : Fin K.numCoupons → ℝ
  isFine : ∀ c, (G.shell c).IsFine (delta c) (eps c) radius
  edge_far : ∀ c i a, ∀ t ∈ Icc (0 : ℝ) 1,
    radius < dist ((G.edge i).curve a t).1 (G.centre c a)
  loop_far : ∀ c i a t, radius < dist (G.loop i a t).1 (G.centre c a)
  square_far : ∀ c c' a, c ≠ c' → ∀ q ∈ centredSquare,
    2 * radius < dist (G.squarePoint c' a q) (G.centre c a)
  height_lt : ∀ c a, radius < 1 - |G.centre c a 1|

/-- A positive continuous function on a compact set exceeds all small numbers. -/
lemma eventually_forall_lt {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ s, r < f x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ x hx => hx.elim
  obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn hne hf
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hpos y hy))] with r hr x hx
  exact lt_of_lt_of_le hr (hmin hx)

variable [CompactSpace A]

lemma eventually_clear : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    (∀ c i a, ∀ t ∈ Icc (0 : ℝ) 1, r < dist ((G.edge i).curve a t).1 (G.centre c a)) ∧
    (∀ c i a t, r < dist (G.loop i a t).1 (G.centre c a)) ∧
    (∀ c c' a, c ≠ c' → ∀ q ∈ centredSquare,
      2 * r < dist (G.squarePoint c' a q) (G.centre c a)) ∧
    ∀ c a, r < 1 - |G.centre c a 1| := by
  have hA : IsCompact ((univ : Set A) ×ˢ Icc (0 : ℝ) 1) := isCompact_univ.prod isCompact_Icc
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  · refine eventually_all.2 fun c => eventually_all.2 fun i => ?_
    have hf : ContinuousOn (fun p : A × ℝ => dist ((G.edge i).curve p.1 p.2).1 (G.centre c p.1))
        (univ ×ˢ Icc 0 1) :=
      continuous_dist.comp_continuousOn ((continuous_fst.comp_continuousOn
        (G.edge i).continuous_curve).prodMk
          ((G.continuous_centre c).comp continuous_fst).continuousOn)
    filter_upwards [eventually_forall_lt hA hf fun p hp =>
      dist_pos.2 (G.edge_ne_centre i p.1 hp.2 c)] with r hr a t ht
    exact hr (a, t) ⟨mem_univ a, ht⟩
  · refine eventually_all.2 fun c => eventually_all.2 fun i => ?_
    have hf : Continuous fun p : A × ℝ => dist (G.loop i p.1 p.2).1 (G.centre c p.1) :=
      (G.continuous_loop i).fst.dist ((G.continuous_centre c).comp continuous_fst)
    filter_upwards [eventually_forall_lt hA hf.continuousOn fun p _ => dist_pos.2 fun h =>
      G.loop_notMem i p.1 p.2 c 0 zero_mem_centredSquare
        (h.trans (G.squarePoint_zero c p.1).symm)] with r hr a t
    obtain ⟨u, hu, he, -⟩ := G.exists_loop_eq_mod i a t
    rw [he]
    exact hr (a, u) ⟨mem_univ a, hu⟩
  · refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    by_cases hne : c = c'
    · exact Eventually.of_forall fun r a h => absurd hne h
    have hf : Continuous fun p : A × (ℝ × ℝ) =>
        dist (G.squarePoint c' p.1 p.2) (G.centre c p.1) / 2 :=
      ((G.continuous_squarePoint c').dist
        ((G.continuous_centre c).comp continuous_fst)).div_const 2
    filter_upwards [eventually_forall_lt (isCompact_univ.prod isCompact_Icc) hf.continuousOn
      fun p hp => half_pos (dist_pos.2 fun h => hne (G.disjoint_squares p.1 c' c p.2 hp.2 0
        zero_mem_centredSquare (h.trans (G.squarePoint_zero c p.1).symm)).symm)] with r hr a _ q hq
    have := hr (a, q) ⟨mem_univ a, hq⟩
    linarith
  · refine eventually_all.2 fun c => ?_
    have hc : Continuous fun a : A => G.centre c a 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (G.continuous_centre c)
    filter_upwards [eventually_forall_lt isCompact_univ (continuous_const.sub hc.abs).continuousOn
      fun a _ => sub_pos.2 (abs_lt.2 (G.centre_mem c a))] with r hr a
    exact hr a (mem_univ a)

/-- A family has shells clear of the rest. -/
theorem nonempty_shelling : Nonempty G.Shelling := by
  obtain ⟨r, h, hr⟩ := (G.eventually_clear.and self_mem_nhdsWithin).exists
  choose δ ε hf using fun c => (G.shell c).exists_isFine (r := r) hr
  exact ⟨⟨r, δ, ε, hf, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end CouponGraph

end Canon.Skein.RibbonLevel

end
