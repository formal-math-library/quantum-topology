import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Skein.ModelBox
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Tangles of ribbons in the cube

A tangle in the cube is a ribbon graph in space inside the cube whose free ends lie on the bottom
and the top face, near which its strands run in the middle plane with the framing of a drawing. It
is moved by families of graphs that are constant near the free ends. Such a tangle gives a drawing
of a sliced diagram once its coupons are flat, its framing is that of a drawing and its projection
is generic for the height.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable (κ Coupon) in
/-- A ribbon graph in space, seen as a tangle. -/
abbrev Tangle : Type _ := EmbeddedRibbonGraph κ Coupon (𝓡 3) Space

/-- The end `b` of the arc `i` is free. -/
def IsFreeEnd (G : Tangle κ Coupon) (i : Fin G.numEdges) (b : Fin 2) : Prop :=
  ∃ k, G.endpoint (i, b) = Sum.inr k

/-- The velocity of a strand, as a vector of space. -/
def speed (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) : Space := G.velocity e t

/-- A ribbon point of a strand, with the velocity as its direction. -/
def ribbonPointAt (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) : RibbonPoint κ (𝓡 3) Space :=
  (G.band e t, ⟨G.curve e t, G.velocity e t⟩, G.strandColour e)

/-- One parameter for each point of a strand. -/
def paramSet (G : Tangle κ Coupon) : G.Strand → Set ℝ :=
  Sum.elim (fun _ => Ico 0 1) fun _ => Icc 0 1

/-- The tangle lies in the cube, off the collars of height `δ` of the bottom and the top face but
for strands that leave their free ends there upwards or downwards in the middle plane, framed as in
a drawing. -/
structure IsBoxed (G : Tangle κ Coupon) (δ : ℝ) : Prop where
  pos : 0 < δ
  loop_mem : ∀ i t, (G.loop i t).proj ∈ modelBox ∧ |(G.loop i t).proj 1| < 1 - δ
  coupon_mem : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    G.coupon c p ∈ modelBox ∧ |G.coupon c p 1| < 1 - δ
  edge_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (G.edge i t).proj ∈ modelBox
  free_mem : ∀ i b, IsFreeEnd G i b → |(G.edge i ((b : ℕ) : ℝ)).proj 0| < 1 ∧
    |(G.edge i ((b : ℕ) : ℝ)).proj 1| = 1 ∧ (G.edge i ((b : ℕ) : ℝ)).proj 2 = 0
  collar : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ |(G.edge i t).proj 1| →
    (G.edge i t).proj 2 = 0 ∧ speed G (Sum.inr i) t 1 ≠ 0 ∧
      IsFramedLeft (ribbonPointAt G (Sum.inr i) t)

/-- A continuous function below one on a compact set stays a little below one there. -/
lemma eventually_lt_one_sub {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) (h : ∀ x ∈ K, f x < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, f x < 1 - ε := by
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (f := fun x => 1 - f x) (a := 0)
    (continuousOn_const.sub hf) fun x hx => sub_pos.2 (h x hx)
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε x hx
  linarith [hle x hx, hε.2]

/-- A family of tangles in the cube from `G` to `G'`, constant near the free ends. -/
structure Motion (G G' : Tangle κ Coupon) where
  /-- The circles of the family. -/
  loop : Fin G.numLoops → ℝ × ℝ → TangentBundle (𝓡 3) Space
  /-- The arcs of the family. -/
  edge : Fin G.numEdges → ℝ × ℝ → TangentBundle (𝓡 3) Space
  /-- The squares of the family. -/
  coupon : Fin G.numCoupons → ℝ × (ℝ × ℝ) → Space
  smooth_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (loop i)
  smooth_edge : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (edge i) (univ ×ˢ Icc (0 : ℝ) 1)
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 3) ∞ (coupon c)
  exists_tangle : ∀ s, ∃ S : Tangle κ Coupon, S.numEnds = G.numEnds ∧
    S.HasPieces G (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c p => coupon c (s, p)
  loop_zero : ∀ i t, loop i (0, t) = G.loop i t
  edge_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i (0, t) = G.edge i t
  coupon_zero : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (0, p) = G.coupon c p
  numEnds_eq : G'.numEnds = G.numEnds
  hasPieces_one : G'.HasPieces G (fun i t => loop i (1, t)) (fun i t => edge i (1, t))
    fun c p => coupon c (1, p)
  loop_mem : ∀ i s t, (loop i (s, t)).proj ∈ modelBox
  edge_mem : ∀ i s, ∀ t ∈ Ioo (0 : ℝ) 1, (edge i (s, t)).proj ∈ modelBox
  coupon_mem : ∀ c s, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (s, p) ∈ modelBox
  fixed_ends : ∃ η > 0, ∀ i b, IsFreeEnd G i b → ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
    |t - ((b : ℕ) : ℝ)| < η → edge i (s, t) = G.edge i t

/-- Isotopy of tangles in the cube relative to their free ends. -/
def RelIsotopic (G G' : Tangle κ Coupon) : Prop :=
  Relation.EqvGen (fun S S' => Nonempty (Motion S S')) G G'

/-- A motion is an isotopy relative to the free ends. -/
lemma Motion.relIsotopic {G G' : Tangle κ Coupon} (m : Motion G G') : RelIsotopic G G' :=
  Relation.EqvGen.rel _ _ ⟨m⟩

/-- Isotopy relative to the free ends is transitive. -/
lemma RelIsotopic.trans {G G' G'' : Tangle κ Coupon} (h : RelIsotopic G G')
    (h' : RelIsotopic G' G'') : RelIsotopic G G'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Isotopy relative to the free ends is symmetric. -/
lemma RelIsotopic.symm {G G' : Tangle κ Coupon} (h : RelIsotopic G G') : RelIsotopic G' G :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy relative to the free ends is reflexive. -/
lemma RelIsotopic.refl (G : Tangle κ Coupon) : RelIsotopic G G :=
  Relation.EqvGen.refl _

/-- Every coupon is a rectangle parallel to the plane of the drawing and to its axes, with its
bottom side below. -/
def HasFlatCoupons (G : Tangle κ Coupon) : Prop :=
  ∀ c, ∃ (q : Space) (r h : ℝ), 0 < r ∧ 0 < h ∧
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = flatCoupon q r h p

/-- The height band of a coupon. -/
def couponBand (G : Tangle κ Coupon) (c : Fin G.numCoupons) : Set ℝ :=
  Icc (G.coupon c (0, 0) 1) (G.coupon c (0, 1) 1)

/-- The projection of every strand to the plane of the drawing is immersed. -/
def IsRegularProjection (G : Tangle κ Coupon) : Prop :=
  ∀ e, ∀ t ∈ G.domain e, speed G e t 0 ≠ 0 ∨ speed G e t 1 ≠ 0

/-- All strands are framed in the plane of the drawing to the left. -/
def IsLeftFramed (G : Tangle κ Coupon) : Prop :=
  ∀ e, ∀ t ∈ G.domain e, IsFramedLeft (ribbonPointAt G e t)

/-- A tangle framed as in a drawing has an immersed projection. -/
lemma IsLeftFramed.isRegularProjection {G : Tangle κ Coupon} (h : IsLeftFramed G) :
    IsRegularProjection G := by
  intro e t ht
  by_contra hne
  push Not at hne
  have hd : 0 < speed G e t 0 * coord 1 (G.band e t) - speed G e t 1 * coord 0 (G.band e t) :=
    (h e t ht).2
  simp [hne.1, hne.2] at hd

/-- Near every attached end the arc stays at the depth of that end. -/
def HasPlanarEnds (G : Tangle κ Coupon) : Prop :=
  ∀ i b, ¬IsFreeEnd G i b → ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
    (G.edge i t).proj 2 = (G.edge i ((b : ℕ) : ℝ)).proj 2

/-- Two parameters of different points of the strands that lie over one point of the plane. -/
def IsDoublePoint (G : Tangle κ Coupon) (a b : G.Strand × ℝ) : Prop :=
  a.2 ∈ paramSet G a.1 ∧ b.2 ∈ paramSet G b.1 ∧ a ≠ b ∧
    G.curve a.1 a.2 0 = G.curve b.1 b.2 0 ∧ G.curve a.1 a.2 1 = G.curve b.1 b.2 1

/-- A parameter at which the height of a strand is stationary. -/
def IsCriticalPoint (G : Tangle κ Coupon) (a : G.Strand × ℝ) : Prop :=
  a.2 ∈ paramSet G a.1 ∧ speed G a.1 a.2 1 = 0

/-- The projection is generic for the height: finitely many strict extrema and finitely many
transversal double points, at distinct heights, none of which is the height of a point of a
coupon; the height bands of the coupons are disjoint, and no strand runs over or under one. -/
structure IsGenericProjection (G : Tangle κ Coupon) : Prop where
  regular : IsRegularProjection G
  finite_critical : {a | IsCriticalPoint G a}.Finite
  finite_double : {p : (G.Strand × ℝ) × (G.Strand × ℝ) | IsDoublePoint G p.1 p.2}.Finite
  extremum : ∀ a, IsCriticalPoint G a → ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε,
    speed G a.1 (a.2 - u) 1 * speed G a.1 (a.2 + u) 1 < 0
  transversal : ∀ a b, IsDoublePoint G a b →
    speed G a.1 a.2 0 * speed G b.1 b.2 1 - speed G a.1 a.2 1 * speed G b.1 b.2 0 ≠ 0
  critical_ne : ∀ a a', IsCriticalPoint G a → IsCriticalPoint G a' → a ≠ a' →
    G.curve a.1 a.2 1 ≠ G.curve a'.1 a'.2 1
  double_ne : ∀ a b a' b', IsDoublePoint G a b → IsDoublePoint G a' b' →
    G.curve a.1 a.2 1 = G.curve a'.1 a'.2 1 → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')
  critical_ne_double : ∀ a a' b', IsCriticalPoint G a → IsDoublePoint G a' b' →
    G.curve a.1 a.2 1 ≠ G.curve a'.1 a'.2 1
  critical_notMem_band : ∀ a c, IsCriticalPoint G a → G.curve a.1 a.2 1 ∉ couponBand G c
  double_notMem_band : ∀ a b c, IsDoublePoint G a b → G.curve a.1 a.2 1 ∉ couponBand G c
  band_disjoint : Pairwise fun c c' => Disjoint (couponBand G c) (couponBand G c')
  coupon_free : ∀ e, ∀ t ∈ paramSet G e, ∀ c,
    G.curve e t 0 ∈ Icc (G.coupon c (0, 0) 0) (G.coupon c (1, 0) 0) →
      G.curve e t 1 ∈ couponBand G c → G.curve e t ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1

end Canon.Skein.RibbonTangle
