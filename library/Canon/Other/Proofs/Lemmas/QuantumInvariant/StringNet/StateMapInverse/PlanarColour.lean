import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarRoots
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarWords

/-!
# Two colours for a graph drawn in the closed disc

A graph in the closed disc has its vertices inside and possibly ends on the circle. For a set of
edges that is even at every vertex the product of the values of its edges, divided by the
matching square root for its ends, is `1` or `-1` and constant on the complement of the edges. Its
limits on the sides of the edges colour the sides, opposite colours on the two sides of a chosen
edge.

## Main definitions

* `Canon.StringNet.PlanarWords.Drawing`: vertices, edges and the words of half-edges.
* `Canon.StringNet.PlanarWords.Drawing.colour`: the colour of a point.
* `Canon.StringNet.PlanarWords.Drawing.side`: the colour on the left of a half-edge.
-/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Canon.StringNet.PlanarWords

/-- For a point `exp (θ i)` of the circle, a square root of `exp (θ i) - z` for `z` in the disc. -/
def rimRoot (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (θ / 2 * I) * (1 - z * Complex.exp (-θ * I)) ^ (1 / 2 : ℂ)

theorem rimRoot_sq (θ : ℝ) (z : ℂ) : rimRoot θ z ^ 2 = Complex.exp (θ * I) - z := by
  have h : Complex.exp (θ * I) * Complex.exp (-θ * I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  rw [rimRoot, mul_pow, one_div, Complex.cpow_ofNat_inv_pow _ 2, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (θ / 2 * I) = θ * I by push_cast; ring]
  linear_combination -z * h

theorem one_sub_mem_slitPlane {ζ : ℂ} (h : ‖ζ‖ ≤ 1) (h' : ζ ≠ 1) : 1 - ζ ∈ slitPlane := by
  refine .inl ?_
  rw [sub_re, one_re, sub_pos]
  refine lt_of_le_of_ne ((Complex.re_le_norm ζ).trans h) fun e => h' (Complex.ext (by simp [e]) ?_)
  have h1 : ‖ζ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, e] at h1
  simpa using (mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg ζ.im)))

theorem continuousWithinAt_rimRoot {θ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ Complex.exp (θ * I)) :
    ContinuousWithinAt (rimRoot θ) (closedBall 0 1) z := by
  refine continuousWithinAt_const.mul (ContinuousAt.comp_continuousWithinAt
    (f := fun w : ℂ => 1 - w * Complex.exp (-θ * I))
    (continuousAt_cpow_const (one_sub_mem_slitPlane ?_ fun e => h ?_))
      (by fun_prop : Continuous fun w : ℂ => 1 - w * Complex.exp (-θ * I)).continuousWithinAt)
  · simpa [Complex.norm_exp] using hz
  · calc z = z * Complex.exp (-θ * I) * Complex.exp (θ * I) := by
          rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [e, one_mul]

/-- Vertices and edges in the disc, the cyclic words of half-edges at the vertices, and those
leaving points of the circle. -/
structure Drawing (κ ι : Type*) where
  /-- The edges, on `[0, 1]`. -/
  edge : κ → ℝ → ℂ
  /-- The vertices. -/
  vertex : ι → ℂ
  /-- The half-edges at a vertex, anticlockwise. -/
  word : ι → List (TangleEnd κ)
  /-- The half-edges from the circle, clockwise. -/
  rim : List (TangleEnd κ)
  /-- The angles of their first points. -/
  angle : TangleEnd κ → ℝ

namespace Drawing

variable {κ ι : Type*} (D : Drawing κ ι)

/-- The half-edge as a path from its first point. -/
def germ (a : TangleEnd κ) (t : ℝ) : ℂ :=
  D.edge a.1 (cond a.2 t (1 - t))

/-- The points of the drawing. -/
def support : Set ℂ :=
  range D.vertex ∪ ⋃ e, D.edge e '' Icc 0 1

/-- The drawing is an embedded graph in the closed disc, straight near each vertex in an
orientation-preserving chart, with the half-edges in anticlockwise order. -/
structure IsDisc : Prop where
  /-- The vertices are distinct. -/
  vertex_injective : Function.Injective D.vertex
  /-- They are inside. -/
  vertex_mem : ∀ v, ‖D.vertex v‖ < 1
  /-- The edges are continuous. -/
  continuousOn : ∀ e, ContinuousOn (D.edge e) (Icc 0 1)
  /-- An edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (D.edge e) (Ioo 0 1)
  /-- Two edges do not meet away from their ends. -/
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    D.edge e t ≠ D.edge e' t'
  /-- Away from their ends edges are inside and off the vertices. -/
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, ‖D.edge e t‖ < 1 ∧ D.edge e t ∉ range D.vertex
  /-- No half-edge is listed twice at a vertex. -/
  nodup_word : ∀ v, (D.word v).Nodup
  /-- Each half-edge leaves a vertex or the circle. -/
  mem : ∀ a, a ∈ D.rim ∨ ∃ v, a ∈ D.word v
  /-- A half-edge starts at its vertex. -/
  germ_word : ∀ v, ∀ a ∈ D.word v, D.germ a 0 = D.vertex v
  /-- A half-edge from the circle starts at its point. -/
  germ_rim : ∀ a ∈ D.rim, D.germ a 0 = Complex.exp (D.angle a * I)
  /-- The points on the circle go clockwise. -/
  rim_sorted : D.rim.Pairwise fun a b => D.angle b < D.angle a
  /-- They lie within one turn. -/
  rim_turn : ∀ a ∈ D.rim, ∀ b ∈ D.rim, D.angle a < D.angle b + 2 * π
  /-- Around a vertex the graph is a fan of straight legs, in their order. -/
  star : ∀ v, ∃ x : Fin (D.word v).length → ℝ, ∃ h : ℂ → ℂ, ∃ δ : ℝ, 0 < δ ∧ StrictMono x ∧
    ContinuousOn h (ball 0 δ) ∧ InjOn h (ball 0 δ) ∧
    (∀ z ∈ ball (0 : ℂ) δ, IsPlaneOrientationPreservingAt h z) ∧ h 0 = D.vertex v ∧
    (∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → h z ∈ D.support →
      ∃ i, ∃ s : ℝ, 0 ≤ s ∧ z = s * ⟨x i, -1⟩) ∧
    ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 ε) ∧
      ContinuousOn φ (Icc 0 ε) ∧ MapsTo φ (Icc 0 ε) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) ε, D.germ ((D.word v).get i) (φ s) = h (s * ⟨x i, -1⟩)

variable {D}

theorem germ_flip (a : TangleEnd κ) (t : ℝ) : D.germ a.flip t = D.germ a (1 - t) := by
  obtain ⟨e, _ | _⟩ := a <;> simp [germ, TangleEnd.flip]

theorem germ_mem_range (a : TangleEnd κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D.germ a t ∈ D.edge a.1 '' Icc 0 1 := by
  obtain ⟨e, _ | _⟩ := a
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · exact ⟨t, ht, rfl⟩

theorem continuousOn_germ (h : D.IsDisc) (a : TangleEnd κ) :
    ContinuousOn (D.germ a) (Icc 0 1) := by
  obtain ⟨e, _ | _⟩ := a
  · show ContinuousOn (fun t => D.edge e (1 - t)) _
    exact (h.continuousOn e).comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact h.continuousOn e

theorem germ_mem (h : D.IsDisc) (a : TangleEnd κ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖D.germ a t‖ < 1 ∧ D.germ a t ∉ range D.vertex := by
  obtain ⟨e, _ | _⟩ := a
  · exact h.edge_mem e (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact h.edge_mem e t ht

theorem germ_start (h : D.IsDisc) (a : TangleEnd κ) :
    (∃ v, a ∈ D.word v ∧ D.germ a 0 = D.vertex v) ∨
      (a ∈ D.rim ∧ D.germ a 0 = Complex.exp (D.angle a * I)) :=
  (h.mem a).symm.imp (fun ⟨v, hv⟩ => ⟨v, hv, h.germ_word v a hv⟩) fun ha => ⟨ha, h.germ_rim a ha⟩

theorem norm_germ_le (h : D.IsDisc) (a : TangleEnd κ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖D.germ a t‖ ≤ 1 := by
  have h0 : ∀ b : TangleEnd κ, ‖D.germ b 0‖ ≤ 1 := fun b => by
    rcases germ_start h b with ⟨v, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact (h.vertex_mem v).le
    · simp [Complex.norm_exp_ofReal_mul_I]
  rcases eq_or_lt_of_le ht.1 with rfl | h₀
  · exact h0 a
  rcases eq_or_lt_of_le ht.2 with rfl | h₁
  · simpa [germ_flip] using h0 a.flip
  exact (germ_mem h a ⟨h₀, h₁⟩).1.le

theorem start_ne_interior (h : D.IsDisc) (a b : TangleEnd κ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    D.germ b 0 ≠ D.germ a t := by
  rcases germ_start h b with ⟨v, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro e'
  · exact (germ_mem h a ht).2 ⟨v, e'⟩
  · have := (germ_mem h a ht).1
    rw [← e', Complex.norm_exp_ofReal_mul_I] at this
    exact lt_irrefl _ this

theorem isArc_germ (h : D.IsDisc) (a : TangleEnd κ) : IsArc (D.germ a) where
  continuousOn := continuousOn_germ h a
  ne s t hs hst ht hor := by
    rcases eq_or_lt_of_le hs with rfl | hs'
    · exact start_ne_interior h a a ⟨hst, hor.resolve_left (lt_irrefl 0)⟩
    rcases eq_or_lt_of_le ht with rfl | ht'
    · have := start_ne_interior h a a.flip ⟨hs', hst⟩
      rw [germ_flip, sub_zero] at this
      exact this.symm
    intro e
    obtain ⟨e₀, _ | _⟩ := a
    · have := h.edge_injOn e₀ (x₁ := 1 - s) (x₂ := 1 - t) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ e
      linarith
    · exact hst.ne (h.edge_injOn e₀ ⟨hs', hst.trans ht'⟩ ⟨hs'.trans hst, ht'⟩ e)

theorem interior_not_other (h : D.IsDisc) (a : TangleEnd κ) {e : κ} (he : e ≠ a.1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : D.edge e t ≠ D.germ a s := by
  rcases eq_or_lt_of_le ht.1 with rfl | h₀
  · simpa [germ] using start_ne_interior h a (e, true) hs
  rcases eq_or_lt_of_le ht.2 with rfl | h₁
  · simpa [germ] using start_ne_interior h a (e, false) hs
  obtain ⟨e', _ | _⟩ := a
  · exact h.edge_disjoint e e' he t ⟨h₀, h₁⟩ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact h.edge_disjoint e e' he t ⟨h₀, h₁⟩ s hs

variable [Fintype κ] [Fintype ι]

open scoped Classical in
/-- The chosen half-edges from the circle. -/
def rimChosen (D : Drawing κ ι) (E : κ → Bool) : Finset (TangleEnd κ) :=
  {a ∈ D.rim.toFinset | E a.1 = true}

/-- The square root for the vertices. -/
def vertexRoot (D : Drawing κ ι) (E : κ → Bool) (z : ℂ) : ℂ :=
  ∏ v, (D.vertex v - z) ^ ((D.word v).countP (fun a => E a.1) / 2)

/-- The square root for all ends of chosen edges. -/
def endsRoot (D : Drawing κ ι) (E : κ → Bool) (z : ℂ) : ℂ :=
  D.vertexRoot E z * ∏ a ∈ D.rimChosen E, rimRoot (D.angle a) z

/-- The chosen edges. -/
def chosen (E : κ → Bool) : Finset κ :=
  {e | E e = true}

/-- The colour of a point off the chosen edges: `1` or `-1`. -/
def colour (D : Drawing κ ι) (E : κ → Bool) (z : ℂ) : ℂ :=
  (∏ e ∈ chosen E, rootProduct (D.edge e) 0 1 z) / D.endsRoot E z

open scoped Classical in
/-- The colour on the left of a half-edge at a parameter. -/
def sideAt (D : Drawing κ ι) (E : κ → Bool) (a : TangleEnd κ) (s : ℝ) : ℂ :=
  (if E a.1 then sideValue (D.germ a) s else 1) *
    (∏ e ∈ (chosen E).erase a.1, rootProduct (D.edge e) 0 1 (D.germ a s)) /
      D.endsRoot E (D.germ a s)

/-- The colour on the left of a half-edge. -/
def side (D : Drawing κ ι) (E : κ → Bool) (a : TangleEnd κ) : ℂ :=
  D.sideAt E a (1 / 2)

variable {E : κ → Bool}

/-- The parity says whether the number of chosen half-edges is odd. -/
theorem parity_eq_countP {κ : Type*} (E : κ → Bool) (w : List (TangleEnd κ)) :
    parity E w = decide (w.countP (fun a => E a.1) % 2 = 1) := by
  induction w with
  | nil => simp [parity]
  | cons a w ih =>
    have hp : parity E (a :: w) = xor (E a.1) (parity E w) := rfl
    rw [hp, ih, List.countP_cons]
    cases E a.1
    · simp
    · rcases Nat.mod_two_eq_zero_or_one (w.countP fun a => E a.1) with e | e <;>
        simp [Nat.add_mod, e]

open scoped Classical in
/-- The square of the root for all ends. -/
theorem endsRoot_sq (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (z : ℂ) :
    D.endsRoot E z ^ 2 = ∏ e ∈ chosen E, ((D.edge e 0 - z) * (D.edge e 1 - z)) := by
  let H : Finset (TangleEnd κ) := {a | E a.1 = true}
  let place : ι → Finset (TangleEnd κ) := fun v => {a ∈ (D.word v).toFinset | E a.1 = true}
  have hsplit : H = D.rimChosen E ∪ Finset.univ.biUnion place := by
    ext a
    simp only [H, place, rimChosen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · exact fun ha => (h.mem a).imp (⟨·, ha⟩) fun ⟨v, hv⟩ => ⟨v, hv, ha⟩
    · rintro (⟨-, ha⟩ | ⟨-, -, ha⟩) <;> exact ha
  have hd : Disjoint (D.rimChosen E) (Finset.univ.biUnion place) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    simp only [rimChosen, place, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset] at ha ha'
    obtain ⟨v, hv, -⟩ := ha'
    have := h.vertex_mem v
    rw [← h.germ_word v a hv, h.germ_rim a ha.1, Complex.norm_exp_ofReal_mul_I] at this
    exact lt_irrefl _ this
  have hd' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint place := fun u _ v _ huv =>
    Finset.disjoint_left.2 fun a hu hv => huv (h.vertex_injective (by
      simp only [place, Finset.mem_filter, List.mem_toFinset] at hu hv
      rw [← h.germ_word u a hu.1, ← h.germ_word v a hv.1]))
  have hH : ∏ e ∈ chosen E, ((D.edge e 0 - z) * (D.edge e 1 - z)) = ∏ a ∈ H, (D.germ a 0 - z) := by
    have : H = chosen E ×ˢ (Finset.univ : Finset Bool) := by
      ext a; simp [H, chosen]
    rw [this, Finset.prod_product]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool]
    simp [germ]
  rw [hH, hsplit, Finset.prod_union hd, Finset.prod_biUnion hd', endsRoot, mul_pow, vertexRoot,
    ← Finset.prod_pow, ← Finset.prod_pow, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a ha => ?_)
      (Finset.prod_congr rfl fun v _ => ?_)
  · simp only [rimChosen, Finset.mem_filter, List.mem_toFinset] at ha
    rw [rimRoot_sq, h.germ_rim a ha.1]
  · have hc : (place v).card = (D.word v).countP fun a => E a.1 := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((h.nodup_word v).filter _)]
      congr 1
      ext a; simp [place]
    rw [Finset.prod_congr rfl (g := fun _ => D.vertex v - z) fun a ha => by
        simp only [place, Finset.mem_filter, List.mem_toFinset] at ha
        rw [h.germ_word v a ha.1], Finset.prod_const, hc, ← pow_mul]
    have h2 := hE v
    rw [parity_eq_countP, decide_eq_false_iff_not] at h2
    congr 1
    omega

/-- The colour is a sign off the chosen edges. -/
theorem colour_sq (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) {z : ℂ}
    (hz : ∀ e, E e = true → ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ z) : D.colour E z ^ 2 = 1 := by
  rw [colour, div_pow, endsRoot_sq h hE, ← Finset.prod_pow, Finset.prod_congr (s₁ := chosen E) rfl
    (g := fun e => (D.edge e 0 - z) * (D.edge e 1 - z)) fun e he =>
      rootProduct_sq zero_le_one (h.continuousOn e) (hz e (Finset.mem_filter.1 he).2)]
  refine div_self (Finset.prod_ne_zero_iff.2 fun e he => ?_)
  exact mul_ne_zero (sub_ne_zero.2 (hz e (Finset.mem_filter.1 he).2 0 (by simp)))
    (sub_ne_zero.2 (hz e (Finset.mem_filter.1 he).2 1 (by simp)))

theorem endsRoot_ne_zero (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) {z : ℂ}
    (hz : ∀ a : TangleEnd κ, E a.1 = true → D.germ a 0 ≠ z) : D.endsRoot E z ≠ 0 := fun e0 => by
  have := endsRoot_sq h hE z
  rw [e0, zero_pow two_ne_zero] at this
  obtain ⟨e, he, e1⟩ := Finset.prod_eq_zero_iff.1 this.symm
  rcases mul_eq_zero.1 e1 with e1 | e1
  · exact hz (e, true) (Finset.mem_filter.1 he).2 (by simpa [germ] using sub_eq_zero.1 e1)
  · exact hz (e, false) (Finset.mem_filter.1 he).2 (by simpa [germ] using sub_eq_zero.1 e1)

theorem continuous_vertexRoot : Continuous (D.vertexRoot E) :=
  continuous_finsetProd _ fun _ _ => (continuous_const.sub continuous_id).pow _

theorem continuousWithinAt_endsRoot (h : D.IsDisc) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz' : ∀ a : TangleEnd κ, E a.1 = true → D.germ a 0 ≠ z) :
    ContinuousWithinAt (D.endsRoot E) (closedBall 0 1) z := by
  refine continuous_vertexRoot.continuousWithinAt.mul
    (tendsto_finsetProd (f := fun a => rimRoot (D.angle a)) _ fun a ha =>
      continuousWithinAt_rimRoot hz ?_)
  classical
  simp only [rimChosen, Finset.mem_filter, List.mem_toFinset] at ha
  rw [← h.germ_rim a ha.1]
  exact (hz' a ha.2).symm

/-- The colour is constant on connected sets off the chosen edges. -/
theorem colour_eq_of_isPreconnected (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false)
    {s : Set ℂ} (hs : IsPreconnected s) (hs' : s ⊆ closedBall 0 1)
    (hoff : ∀ z ∈ s, ∀ e, E e = true → ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ z) {x y : ℂ}
    (hx : x ∈ s) (hy : y ∈ s) : D.colour E x = D.colour E y := by
  have hne : ∀ z ∈ s, ∀ a : TangleEnd κ, E a.1 = true → D.germ a 0 ≠ z := fun z hz a ha => by
    obtain ⟨t, ht, e⟩ := germ_mem_range (D := D) a (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    rw [← e]
    exact hoff z hz a.1 ha t ht
  have hc : ContinuousOn (D.colour E) s := fun z hz => by
    refine ContinuousWithinAt.div ?_ ((continuousWithinAt_endsRoot h
      (mem_closedBall_zero_iff.1 (hs' hz)) (hne z hz)).mono hs')
      (endsRoot_ne_zero h hE (hne z hz))
    exact (tendsto_finsetProd _ fun e he => (continuousAt_rootProduct zero_le_one (h.continuousOn e)
      (hoff z hz e (Finset.mem_filter.1 he).2)).continuousWithinAt)
  rcases hs.eq_or_eq_neg_of_sq_eq (g := fun _ => (1 : ℂ)) hc continuousOn_const
      (fun z hz => by simp [colour_sq h hE (hoff z hz)]) (fun {_} _ => one_ne_zero) with e | e
  · rw [e hx, e hy]
  · simp only [e hx, e hy, Pi.neg_apply]

/-- The colour on the left is a sign. -/
theorem sideAt_sq (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (a : TangleEnd κ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : D.sideAt E a s ^ 2 = 1 := by
  classical
  set z := D.germ a s with hz
  have hrest : ∀ e ∈ (chosen E).erase a.1,
      rootProduct (D.edge e) 0 1 z ^ 2 = (D.edge e 0 - z) * (D.edge e 1 - z) := fun e he =>
    rootProduct_sq zero_le_one (h.continuousOn e) fun t ht =>
      interior_not_other h a (Finset.ne_of_mem_erase he) hs ht
  have hself : (if E a.1 then sideValue (D.germ a) s else 1) ^ 2 *
      ∏ e ∈ (chosen E).erase a.1, ((D.edge e 0 - z) * (D.edge e 1 - z)) =
      ∏ e ∈ chosen E, ((D.edge e 0 - z) * (D.edge e 1 - z)) := by
    by_cases ha : E a.1 = true
    · rw [if_pos ha, (isArc_germ h a).sideValue_sq hs,
        ← Finset.mul_prod_erase _ _ (show a.1 ∈ chosen E by simp [chosen, ha])]
      obtain ⟨e, _ | _⟩ := a <;> simp [germ, hz, mul_comm]
    · rw [if_neg ha, one_pow, one_mul,
        Finset.erase_eq_of_notMem (show a.1 ∉ chosen E by simp [chosen, ha])]
  rw [sideAt, ← hz, div_pow, mul_pow, ← Finset.prod_pow, Finset.prod_congr rfl hrest, hself,
    endsRoot_sq h hE]
  refine div_self (Finset.prod_ne_zero_iff.2 fun e _ => mul_ne_zero ?_ ?_) <;> rw [sub_ne_zero, hz]
  · simpa [germ] using start_ne_interior h a (e, true) hs
  · simpa [germ] using start_ne_interior h a (e, false) hs

/-- The colour on the left is one along the half-edge. -/
theorem sideAt_eq (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (a : TangleEnd κ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : D.sideAt E a s = D.side E a := by
  classical
  have hgs : ∀ s ∈ Ioo (0 : ℝ) 1, ‖D.germ a s‖ ≤ 1 ∧
      ∀ b : TangleEnd κ, E b.1 = true → D.germ b 0 ≠ D.germ a s := fun s hs =>
    ⟨(germ_mem h a hs).1.le, fun b _ => start_ne_interior h a b hs⟩
  have hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (D.germ a) (Ioo 0 1) s := fun s hs =>
    (continuousOn_germ h a s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self
  have hc : ContinuousOn (D.sideAt E a) (Ioo 0 1) := fun s hs => by
    refine ContinuousWithinAt.div (.mul ?_ (tendsto_finsetProd _ fun e he =>
      (continuousAt_rootProduct zero_le_one (h.continuousOn e) fun t ht =>
        interior_not_other h a (Finset.ne_of_mem_erase he) hs ht).tendsto.comp (hgc s hs))) ?_
      (endsRoot_ne_zero h hE (hgs s hs).2)
    · split_ifs
      · exact (isArc_germ h a).continuousOn_sideValue s hs
      · exact continuousWithinAt_const
    · exact (continuousWithinAt_endsRoot h (hgs s hs).1 (hgs s hs).2).comp (hgc s hs)
        fun t ht => mem_closedBall_zero_iff.2 (hgs t ht).1
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rcases isPreconnected_Ioo.eq_or_eq_neg_of_sq_eq (g := fun _ => (1 : ℂ)) hc continuousOn_const
      (fun s hs => by simp [sideAt_sq h hE a hs]) (fun {_} _ => one_ne_zero) with e | e
  · rw [side, e hs, e h2]
  · simp only [side, e hs, e h2, Pi.neg_apply]

/-- The two sides of a chosen edge differ, and those of another edge agree. -/
theorem side_flip (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false) (a : TangleEnd κ) :
    D.side E a.flip = (if E a.1 then -1 else 1) * D.side E a := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hh : D.germ a.flip (1 / 2) = D.germ a (1 / 2) := by rw [germ_flip]; norm_num
  have hv : sideValue (D.germ a.flip) (1 / 2) = -sideValue (D.germ a) (1 / 2) := by
    have := (isArc_germ h a).sideValue_reverse hs
    norm_num at this
    rw [show D.germ a.flip = fun t => D.germ a (1 - t) from funext (germ_flip a)]
    simpa using this
  simp only [side, sideAt, hh, hv, show a.flip.1 = a.1 from rfl]
  split_ifs <;> ring

/-- Just to the left of a straight piece of a half-edge the colour is that of the left side. -/
theorem eventually_colour_left (h : D.IsDisc) (hE : ∀ v, parity E (D.word v) = false)
    (a : TangleEnd κ) {g : ℂ → ℂ} {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (closedBall 0 R)) (hi : InjOn g (closedBall 0 R))
    (ho : IsPlaneOrientationPreservingAt g 0) (hφc : ContinuousOn φ (Icc (-R) R))
    (hφm : StrictMonoOn φ (Icc (-R) R)) (hφ : MapsTo φ (Icc (-R) R) (Icc 0 1))
    (he : ∀ x ∈ Icc (-R) R, D.germ a (φ x) = g x)
    (hoff : ∀ η : ℝ, 0 < η → η ≤ R → ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ≠ g (η * I))
    (hin : ∀ η : ℝ, 0 < η → η ≤ R → ‖g (η * I)‖ ≤ 1) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, D.colour E (g (η * I)) = D.side E a := by
  classical
  have m0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have mN : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have mP : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hs : φ 0 ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hφ mN).1.trans_lt (hφm mN m0 (by linarith)), (hφm m0 mP hR).trans_le (hφ mP).2⟩
  have hg0 : D.germ a (φ 0) = g 0 := by simpa using he 0 m0
  have hgz : Tendsto (fun η : ℝ => g (η * I)) (𝓝[>] 0) (𝓝 (D.germ a (φ 0))) := by
    rw [hg0]
    refine (hc.continuousAt (closedBall_mem_nhds _ hR)).tendsto.comp ?_
    have : Continuous fun η : ℝ => (η : ℂ) * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ R := Ioc_mem_nhdsGT hR
  have hgz' : Tendsto (fun η : ℝ => g (η * I)) (𝓝[>] 0)
      (𝓝[closedBall 0 1] (D.germ a (φ 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨hgz, hev.mono fun η hη =>
      mem_closedBall_zero_iff.2 (hin η hη.1 hη.2)⟩
  have hne : ∀ b : TangleEnd κ, E b.1 = true → D.germ b 0 ≠ D.germ a (φ 0) := fun b _ =>
    start_ne_interior h a b hs
  have hself : Tendsto (fun η : ℝ => if E a.1 then rootProduct (D.edge a.1) 0 1 (g (η * I)) else 1)
      (𝓝[>] 0) (𝓝 (if E a.1 then sideValue (D.germ a) (φ 0) else 1)) := by
    split_ifs
    · have hoff' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ η : ℝ, 0 < η → η ≤ R → D.germ a t ≠ g (η * I) :=
        fun t ht η h1 h2 => by
          obtain ⟨t', ht', e⟩ := germ_mem_range (D := D) a ht
          rw [← e]; exact hoff η h1 h2 a.1 t' ht'
      refine ((isArc_germ h a).tendsto_rootProduct_left hR hc hi ho hφc hφm hφ he hoff').congr' ?_
      filter_upwards [hev] with η hη
      obtain ⟨e, _ | _⟩ := a
      · exact rootProduct_reverse (h.continuousOn e) (hoff η hη.1 hη.2 e)
      · rfl
    · exact tendsto_const_nhds
  have hlim : Tendsto (fun η : ℝ => D.colour E (g (η * I))) (𝓝[>] 0) (𝓝 (D.sideAt E a (φ 0))) := by
    refine Tendsto.congr' ?_ (((hself.mul (tendsto_finsetProd _ fun e he' =>
      (continuousAt_rootProduct zero_le_one (h.continuousOn e) fun t ht =>
        interior_not_other h a (Finset.ne_of_mem_erase he') hs ht).tendsto.comp hgz)).div
      ((continuousWithinAt_endsRoot h (germ_mem h a hs).1.le hne).tendsto.comp hgz')
      (endsRoot_ne_zero h hE hne)))
    refine Eventually.of_forall fun η => ?_
    simp only [Pi.div_apply, Function.comp_apply, colour]
    by_cases ha : E a.1 = true
    · rw [if_pos ha, ← Finset.mul_prod_erase _ _ (show a.1 ∈ chosen E by simp [chosen, ha])]
    · rw [if_neg ha, one_mul, Finset.erase_eq_of_notMem (show a.1 ∉ chosen E by simp [chosen, ha])]
  rw [sideAt_eq h hE a hs] at hlim
  have hsq : D.side E a ^ 2 = 1 := by
    rw [← sideAt_eq h hE a hs]; exact sideAt_sq h hE a hs
  filter_upwards [hlim (ball_mem_nhds _ one_pos), hev] with η hη hη'
  have hc2 := colour_sq h hE fun e _ => hoff η hη'.1 hη'.2 e
  rcases sq_eq_one_iff.1 hc2 with e | e <;> rcases sq_eq_one_iff.1 hsq with e' | e' <;>
    first
    | (rw [e, e']; done)
    | exfalso
      simp only [mem_preimage, mem_ball, e, e', dist_eq_norm] at hη
      norm_num at hη

end Drawing

end Canon.StringNet.PlanarWords
