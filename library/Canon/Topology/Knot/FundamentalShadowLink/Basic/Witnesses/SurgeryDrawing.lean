/-
Surgery drawings of fundamental shadow links.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic
import Canon.Topology.Knot.RibbonTangle.Surgery
import Canon.TopManifold.Submanifold

/-!
# Surgery drawings

A fundamental shadow link is drawn in three steps.  A connected 4-valent graph is embedded in the
3-sphere, and a maximal subtree is chosen.  Each vertex becomes six strands, one for each pair of
its four ends, and each edge a 3-braid.  Each braid off the tree is encircled by a circle with the
framing `0`.  Surgery on the circles gives a 3-manifold with a link in it.

## Main definitions

* `FurtherNotions.SurgeryDrawing g`: such a drawing, for a graph with `g` vertices.
* `FurtherNotions.SurgeryDrawing.circle`: the circles around the braids.
* `FurtherNotions.SurgeryDrawing.Surgery`, `FurtherNotions.SurgeryDrawing.surgeryLink`: the 3-manifold and
  the link.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink (Block)

open scoped unitInterval

namespace FurtherNotions

/-- A drawing of a fundamental shadow link: a connected 4-valent graph with `g` vertices in the
3-sphere, thickened to balls and tubes, with a maximal subtree, six strands at each vertex and a
3-braid along each edge. -/
structure SurgeryDrawing (g : ℕ) where
  /-- The four ends at the vertex `v` are `(v, i)`; two ends form an edge. -/
  partner : Fin g × Fin 4 → Fin g × Fin 4
  partner_partner : ∀ e, partner (partner e) = e
  partner_ne : ∀ e, partner e ≠ e
  /-- The ends of the edges of a maximal subtree. -/
  tree : Set (Fin g × Fin 4)
  partner_mem : ∀ e ∈ tree, partner e ∈ tree
  /-- The tree has one edge less than vertices. -/
  ncard_tree : tree.ncard + 2 = 2 * g
  /-- It joins all vertices. -/
  connected : ∀ v w,
    Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (partner (x, i)).1 = y) v w
  /-- A ball at each vertex, in the shape of a tetrahedron whose corners are cut off at the ends of
  the edges of the graph.  The edges of the tetrahedron are the six strands. -/
  ball : C(Fin g × Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  injective_ball : Function.Injective ball
  /-- A tube along each edge, which is named by the first of its ends. -/
  tube : C({e // toLex e < toLex (partner e)} × closedBall (0 : ℂ) 1 × I,
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  injective_tube : Function.Injective tube
  /-- It starts at the triangle where the corner at the first end is cut off. -/
  image_tube_zero : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 0} =
    ball '' {x | x.1 = e.1.1 ∧ x.2.1 e.1.2 = 2 / 3}
  /-- It stops at the triangle at the second end. -/
  image_tube_one : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 1} =
    ball '' {x | x.1 = (partner e.1).1 ∧ x.2.1 (partner e.1).2 = 2 / 3}
  /-- Otherwise it avoids the balls. -/
  eq_of_tube_eq_ball : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1
  /-- The tree is tame: the balls with the tubes along it are locally flat. -/
  isSubmanifold_tree : TopManifold.IsSubmanifold 3 3 (range ball ∪ tube '' {x | x.1.1 ∈ tree})
  /-- So is the whole graph. -/
  isSubmanifold : TopManifold.IsSubmanifold 3 3 (range ball ∪ range tube)
  /-- The 3-braid in a tube. -/
  braid : {e // toLex e < toLex (partner e)} → Fin 3 → C(I, closedBall (0 : ℂ) 1)
  injective_braid : ∀ e t, Function.Injective fun k => braid e k t
  /-- Away from the ends of the tube it leaves room for a circle around it. -/
  norm_braid_le : ∀ e k t, ‖(braid e k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|
  /-- It joins the strands at the two vertices. -/
  tube_braid_mem : ∀ e k t, t = 0 ∨ t = 1 → tube (e, braid e k t, t) ∈
    ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0}

namespace SurgeryDrawing

variable {g : ℕ} (P : SurgeryDrawing g)

/-- The edges of the graph. -/
abbrev Edge : Type := {e // toLex e < toLex (P.partner e)}

/-- The link in the 3-sphere: the strands at the vertices and in the tubes. -/
def link : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  P.ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0} ∪
    {s | ∃ e k t, P.tube (e, P.braid e k t, t) = s}

/-- The distance of a point near the circle from the axis of the tube. -/
theorem mem_closedBall (w : Circle) (ζ : closedBall (0 : ℂ) 1) :
    ((3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have h := abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
  rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The place of a point near the circle along the tube. -/
theorem mem_Icc (ζ : closedBall (0 : ℂ) 1) : 1 / 2 + (ζ : ℂ).im / 4 ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
  constructor <;> linarith

/-- The circles around the braids off the tree, each with a solid torus around it: `w` goes around
the tube, and `ζ` across the circle. -/
def circle : C({e : P.Edge // e.1 ∉ P.tree} × Circle × closedBall (0 : ℂ) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun x := P.tube (x.1.1, ⟨_, mem_closedBall x.2.1 x.2.2⟩, ⟨_, mem_Icc x.2.2⟩)
  continuous_toFun := by fun_prop

theorem injective_circle : Function.Injective P.circle := by
  rintro ⟨e, w, ζ⟩ ⟨e', w', ζ'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (P.injective_tube h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  have hw : ((3 / 4 + (ζ : ℂ).re / 8 : ℝ) : ℂ) * w = ((3 / 4 + (ζ' : ℂ).re / 8 : ℝ) : ℂ) * w' :=
    congrArg Subtype.val h2
  have him : 1 / 2 + (ζ : ℂ).im / 4 = 1 / 2 + (ζ' : ℂ).im / 4 := congrArg Subtype.val h3
  have hζ := abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
  have hζ' := abs_le.1 ((Complex.abs_re_le_norm (ζ' : ℂ)).trans (mem_closedBall_zero_iff.1 ζ'.2))
  have hre : 3 / 4 + (ζ : ℂ).re / 8 = 3 / 4 + (ζ' : ℂ).re / 8 := by
    have h4 := congrArg norm hw
    rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at h4
  rw [hre] at hw
  refine Prod.ext (Subtype.ext h1) (Prod.ext (Circle.ext (mul_left_cancel₀ ?_ hw))
    (Subtype.ext (Complex.ext ?_ ?_)))
  · exact Complex.ofReal_ne_zero.2 (by linarith)
  · linarith
  · linarith

/-- The 3-manifold that the drawing presents: surgery on the circles along their parallels
`ζ = const`.  The parallel `ζ = -1` bounds a section of the tube, which the circle does not meet, so
these have the framing `0`. -/
abbrev Surgery : Type :=
  DehnFilling (LinkTubularNeighborhood.surgeryGluing P.circle P.injective_circle fun _ => 1)

/-- **The link that the drawing presents.** -/
def surgeryLink : Set P.Surgery :=
  DehnFilling.ofSpace _ '' {x | x.1 ∈ P.link}

/-- The drawing has the graph of `D`, and each strand of a braid joins two points that `D` glues. -/
structure Draws (D : FundamentalShadowLink g) : Prop where
  partner_eq : P.partner = D.partner
  gluing_apply : ∀ e k x y, P.tube (e, P.braid e k 0, 0) = P.ball x →
    P.tube (e, P.braid e k 1, 1) = P.ball y → ∀ j, y.2.1 (D.gluing e.1 j) = x.2.1 j

/-- Three different points of a triangle on the strands are its corners. -/
theorem exists_corners (s : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hs : Function.Injective s) (v : Fin g) (i : Fin 4)
    (h : ∀ k, s k ∈ P.ball '' {x | x.1 = v ∧ x.2.1 i = 2 / 3})
    (h' : ∀ k, s k ∈ P.ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0}) :
    ∃ c : Option (Fin 3) ≃ Fin 4, c none = i ∧ ∀ k x, s k = P.ball x →
      ∀ o, x.2.1 (c o) = if o = none then 2 / 3 else if o = some k then 1 / 3 else 0 := by
  have key : ∀ k, ∃ c, c ≠ i ∧ ∃ x, P.ball x = s k ∧ x.1 = v ∧
      ∀ j, x.2.1 j = if j = i then 2 / 3 else if j = c then 1 / 3 else 0 := by
    intro k
    obtain ⟨x, ⟨hv, hi⟩, hx⟩ := h k
    obtain ⟨y, ⟨a, b, hab, ha, hb⟩, hy⟩ := h' k
    obtain rfl : y = x := P.injective_ball (hy.trans hx.symm)
    have hai : a ≠ i := by rintro rfl; norm_num [ha] at hi
    have hbi : b ≠ i := by rintro rfl; norm_num [hb] at hi
    have hfour : ∀ i a b : Fin 4, a ≠ b → a ≠ i → b ≠ i →
        ∃ c, c ≠ i ∧ c ≠ a ∧ c ≠ b ∧ Finset.univ = ({i, a, b, c} : Finset (Fin 4)) := by decide
    obtain ⟨c, hci, hca, hcb, huniv⟩ := hfour i a b hab hai hbi
    have hsum : ∑ j ∈ {i, a, b, c}, y.2.1 j = 1 :=
      (congrArg (fun s => ∑ j ∈ s, y.2.1 j) huniv).symm.trans y.2.2.2
    rw [Finset.sum_insert (by simp [hai.symm, hbi.symm, hci.symm]),
      Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hcb.symm]),
      Finset.sum_singleton, hi, ha, hb] at hsum
    refine ⟨c, hci, y, hx, hv, fun j => ?_⟩
    have hj : j ∈ ({i, a, b, c} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · simpa using hi
    · simpa [hai, hca.symm] using ha
    · simpa [hbi, hcb.symm] using hb
    · simp only [hci, if_false, if_true]
      linarith
  choose c hci x hx hv hxc using key
  have hc : Function.Injective c := fun k l hkl => hs <| by
    rw [← hx, ← hx]
    exact congrArg _ (Prod.ext ((hv k).trans (hv l).symm) (Subtype.ext (funext fun j => by
      rw [hxc, hxc, hkl])))
  refine ⟨Equiv.ofBijective (fun o => o.elim i c) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨?_, rfl⟩), rfl, fun k y hy o => ?_⟩
  · rintro (_ | k) (_ | l) hkl
    · rfl
    · exact absurd hkl.symm (hci l)
    · exact absurd hkl (hci k)
    · exact congrArg some (hc hkl)
  · obtain rfl : x k = y := P.injective_ball ((hx k).trans hy)
    rw [hxc]
    rcases o with _ | l
    · simp
    · simp [hci, hc.eq_iff]

/-- The corners at which the strands of a braid start and stop. -/
theorem exists_ends (e : P.Edge) : ∃ c c' : Option (Fin 3) ≃ Fin 4,
    c none = e.1.2 ∧ c' none = (P.partner e.1).2 ∧
      (∀ k x, P.tube (e, P.braid e k 0, 0) = P.ball x →
        ∀ o, x.2.1 (c o) = if o = none then 2 / 3 else if o = some k then 1 / 3 else 0) ∧
      ∀ k x, P.tube (e, P.braid e k 1, 1) = P.ball x →
        ∀ o, x.2.1 (c' o) = if o = none then 2 / 3 else if o = some k then 1 / 3 else 0 := by
  have hinj : ∀ t, Function.Injective fun k => P.tube (e, P.braid e k t, t) := fun t k l h =>
    P.injective_braid e t (congrArg (fun x => x.2.1) (P.injective_tube h))
  obtain ⟨c, hc, h⟩ := P.exists_corners _ (hinj 0) e.1.1 e.1.2
    (fun k => P.image_tube_zero e ▸ ⟨_, ⟨rfl, rfl⟩, rfl⟩) fun k => P.tube_braid_mem e k 0 (.inl rfl)
  obtain ⟨c', hc', h'⟩ := P.exists_corners _ (hinj 1) (P.partner e.1).1 (P.partner e.1).2
    (fun k => P.image_tube_one e ▸ ⟨_, ⟨rfl, rfl⟩, rfl⟩) fun k => P.tube_braid_mem e k 1 (.inr rfl)
  exact ⟨c, c', hc, hc', h, h'⟩

/-- **A drawing is the drawing of one fundamental shadow link.** -/
theorem existsUnique_draws : ∃! D : FundamentalShadowLink g, P.Draws D := by
  choose c c' hc hc' h h' using P.exists_ends
  have hlt : ∀ e, ¬ toLex e < toLex (P.partner e) →
      toLex (P.partner e) < toLex (P.partner (P.partner e)) := fun e he => by
    rw [P.partner_partner]
    exact lt_of_le_of_ne (not_lt.1 he) fun h => P.partner_ne e (toLex.injective h)
  let f (e : P.Edge) : Equiv.Perm (Fin 4) := (c e).symm.trans (c' e)
  have hf : ∀ e o, f e (c e o) = c' e o := fun e o =>
    congrArg (c' e) ((c e).symm_apply_apply o)
  have hf' : ∀ e, f e e.1.2 = (P.partner e.1).2 := fun e => by rw [← hc' e, ← hc e, hf]
  let G (e : Fin g × Fin 4) : Equiv.Perm (Fin 4) :=
    if h : toLex e < toLex (P.partner e) then f ⟨e, h⟩ else (f ⟨P.partner e, hlt e h⟩)⁻¹
  have hG : ∀ e : P.Edge, G e = f e := fun e => dif_pos e.2
  have hG' : ∀ e (he : ¬ toLex e < toLex (P.partner e)), G e = (f ⟨P.partner e, hlt e he⟩)⁻¹ :=
    fun e he => dif_neg he
  refine ⟨⟨P.partner, G, P.partner_partner, P.partner_ne, fun e => ?_, fun e => ?_, fun v w => ?_,
    ?_⟩, ⟨rfl, ?_⟩, fun D hD => ?_⟩
  · by_cases he : toLex e < toLex (P.partner e)
    · rw [hG ⟨e, he⟩]
      exact hf' ⟨e, he⟩
    · rw [hG' e he, Equiv.Perm.inv_eq_iff_eq, hf']
      exact congrArg Prod.snd (P.partner_partner e).symm
  · by_cases he : toLex e < toLex (P.partner e)
    · have he' : ¬ toLex (P.partner e) < toLex (P.partner (P.partner e)) := by
        rw [P.partner_partner]
        exact he.not_gt
      rw [hG ⟨e, he⟩, hG' _ he']
      congr 2
      exact Subtype.ext (P.partner_partner e)
    · rw [hG' e he, inv_inv, hG ⟨_, hlt e he⟩]
  · exact (P.connected v w).lift id fun x y ⟨i, _, hi⟩ => ⟨i, hi⟩
  · have := P.ncard_tree
    omega
  · intro e k x y hx hy j
    obtain ⟨o, rfl⟩ := (c e).surjective j
    refine Eq.trans ?_ ((h' e k y hy o).trans (h e k x hx o).symm)
    rw [← hf, ← hG]
  · obtain ⟨partner, gluing, h1, h2, h3, h4, h5, h6⟩ := D
    obtain ⟨rfl, h7⟩ := hD
    have key : ∀ e : P.Edge, gluing e = f e := fun e => Equiv.ext fun j => by
      obtain ⟨o, rfl⟩ := (c e).surjective j
      rw [hf]
      rcases o with _ | k
      · rw [hc, hc', h3]
      · obtain ⟨x, -, hx⟩ := P.tube_braid_mem e k 0 (.inl rfl)
        obtain ⟨y, -, hy⟩ := P.tube_braid_mem e k 1 (.inr rfl)
        have h8 := (h7 e k x y hx.symm hy.symm (c e (some k))).trans (h e k x hx.symm (some k))
        obtain ⟨o, ho⟩ := (c' e).surjective (gluing e (c e (some k)))
        rw [← ho, h' e k y hy.symm, if_neg (Option.some_ne_none k), if_pos rfl] at h8
        rw [← ho]
        congr
        by_contra hok
        rw [if_neg hok] at h8
        split_ifs at h8 <;> norm_num at h8
    congr
    funext e
    by_cases he : toLex e < toLex (P.partner e)
    · rw [hG ⟨e, he⟩, ← key]
    · rw [hG' e he, ← key, h4, inv_inv]

end SurgeryDrawing

end FurtherNotions
