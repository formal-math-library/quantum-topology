/-
Tests for fundamental shadow links and their coloured Jones invariants.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic
import Canon.Topology.Knot.FundamentalShadowLink.Basic.Witnesses.SurgeryDrawing
import Canon.Lemmas.Checks.ShadowLink.Space
import Canon.Lemmas.FurtherTheory.ConeManifoldChart
import Canon.Lemmas.FurtherTheory.RacahFunction
import Canon.Lemmas.FurtherTheory.ShadowLinkJones
import Canon.Lemmas.RefinedNotions.FundamentalShadowLink.Layers
import Canon.Lemmas.RefinedNotions.FundamentalShadowLink.Meridians
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Drawing
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Exists
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.LevelSum
import Canon.Lemmas.FurtherTheory.ShadowLinkRational
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Models.Agreement

/-!
# Tests of fundamental shadow links

* `oneVertex`: one vertex, two loops, the gluings two transpositions; its link has at least three
  components; `crossed`: an even gluing, which changes the layer; `twoVertices`: four edges
  joining two vertices, with a link of six components;
* there is none without vertices and there are `2g` edges; the sphere over an end is embedded, as
  the two ends of an edge undo each other; the space is a compact connected manifold of dimension
  three, and its link a locally flat submanifold made of the strands;
* the links are those that the surgery drawings of the source present, where a circle with the
  framing `0` goes around each braid off the tree; the orientation makes no difference; the space is
  glued from the blocks of the source;
* the link has a shadow, a spine of a 4-manifold, whose state sums of large level are the values of
  the invariant and whose coloured Jones function it is;
* the regions of the shadow are annuli and correspond to the components, so that there is at most
  one stable state, and another framing multiplies the invariant by twists;
* a disc gives the unknot, and a disc between two annuli takes several colours;
* values of the coloured Jones invariant and of its evaluations, with their phases; at a positive
  `q^{1/2}` it is the product over the vertices of the `6j`-symbols, and so are the absolute values
  of the evaluations; it is a rational function of `q^{1/2}` with rational coefficients, at every
  point and also where weights have poles that cancel.
-/

noncomputable section

open QuantumGroup Finset

namespace FundamentalShadowLink.Sanity

/-- The other end at the one vertex: `0 ↔ 1`, `2 ↔ 3`. -/
def other : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- One vertex with two loops, glued by transpositions. -/
def oneVertex : FundamentalShadowLink 1 where
  partner e := (e.1, other e.2)
  gluing e := Equiv.swap e.2 (other e.2)
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := by rw [Subsingleton.elim v w]
  pos := one_pos

/-- One vertex with two loops, glued by a product of two transpositions. -/
def crossed : FundamentalShadowLink 1 where
  partner e := (e.1, other e.2)
  gluing _ := Equiv.swap 0 1 * Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := by rw [Subsingleton.elim v w]
  pos := one_pos

/-- Two vertices joined by four edges. -/
def twoVertices : FundamentalShadowLink 2 where
  partner e := (1 - e.1, e.2)
  gluing _ := 1
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := by
    rcases eq_or_ne v w with h | h
    · rw [h]
    · exact .single ⟨0, by revert h; revert v w; decide⟩
  pos := two_pos

/-- An edge is one braid, seen from its two ends: the strand that leaves an end and comes back
along the same edge returns to where it started, and both ends agree on the change of layer. -/
theorem edge_there_and_back :
    ∀ {g : ℕ} (D : FundamentalShadowLink g) (e : Fin g × Fin 4),
      (∀ k, D.gluing (D.partner e) (D.gluing e k) = k) ∧
        Equiv.Perm.sign (D.gluing (D.partner e)) = Equiv.Perm.sign (D.gluing e) :=
  fun D e => ⟨fun k => by rw [D.gluing_partner, Equiv.Perm.coe_inv, Equiv.symm_apply_apply],
    by rw [D.gluing_partner, Equiv.Perm.sign_inv]⟩

theorem isEmpty_zero : IsEmpty (FundamentalShadowLink 0) := ⟨fun D => lt_irrefl 0 D.pos⟩

/-- A 4-valent graph with `g` vertices has `2g` edges, each with two ends. -/
theorem card_edges {g : ℕ} (D : FundamentalShadowLink g) :
    #{e : Fin g × Fin 4 | toLex e < toLex (D.partner e)} = 2 * g := by
  have h : #{e : Fin g × Fin 4 | ¬toLex e < toLex (D.partner e)} =
      #{e : Fin g × Fin 4 | toLex e < toLex (D.partner e)} := by
    refine card_nbij' D.partner D.partner (fun e he => ?_) (fun e he => ?_)
      (fun e _ => D.partner_partner e) fun e _ => D.partner_partner e
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_lt] at he ⊢
      rw [D.partner_partner]
      exact lt_of_le_of_ne he fun h => D.partner_ne e (toLex.injective h)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_lt] at he ⊢
      rw [D.partner_partner]
      exact he.le
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin g × Fin 4)))
    fun e => toLex e < toLex (D.partner e)
  rw [h, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- Two vertices without an edge between them are refused. -/
theorem no_split (D : FundamentalShadowLink 2) : ∃ i, (D.partner (0, i)).1 = 1 := by
  by_contra h
  push Not at h
  have key : ∀ w, Relation.ReflTransGen (fun x y => ∃ i, (D.partner (x, i)).1 = y) 0 w → w = 0 := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, hi⟩ := step
      subst ih
      have := h i
      omega
  exact absurd (key 1 (D.connected 0 1)) (by decide)

theorem nonempty_one : Nonempty (FundamentalShadowLink 1) := ⟨oneVertex⟩

/-- The three strands at a corner have it as an end. -/
theorem cornerStrands_end (i : Fin 4) :
    (i = (strandEnds (cornerStrands i).1).1 ∨ i = (strandEnds (cornerStrands i).1).2) ∧
    (i = (strandEnds (cornerStrands i).2.1).1 ∨ i = (strandEnds (cornerStrands i).2.1).2) ∧
    (i = (strandEnds (cornerStrands i).2.2).1 ∨ i = (strandEnds (cornerStrands i).2.2).2) := by
  revert i; decide

/-- The point with coordinates in the triangle at the corner `0`. -/
def onTriangle : Block :=
  ⟨![2 / 3, 1 / 6, 1 / 12, 1 / 12],
    fun i => by fin_cases i <;> simp <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩

/-- Its image at the corner `1`. -/
def onTriangle' : Block :=
  ⟨![1 / 6, 2 / 3, 1 / 12, 1 / 12],
    fun i => by fin_cases i <;> simp <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩

theorem oneVertex_glue (b : Bool) :
    Quot.mk oneVertex.Glued (0, onTriangle, b) = Quot.mk oneVertex.Glued (0, onTriangle', b) := by
  refine Quot.sound (Or.inr ⟨0, by simp [onTriangle], rfl, fun j => ?_, ?_⟩)
  · fin_cases j <;> simp [oneVertex, other, onTriangle, onTriangle', Equiv.swap_apply_def]
  · simp [oneVertex, other]

theorem crossed_glue (b : Bool) :
    Quot.mk crossed.Glued (0, onTriangle, b) = Quot.mk crossed.Glued (0, onTriangle', !b) := by
  refine Quot.sound (Or.inr ⟨0, by simp [onTriangle], rfl, fun j => ?_, ?_⟩)
  · fin_cases j <;> simp [crossed, onTriangle, onTriangle', Equiv.swap_apply_def]
  · simp [crossed]

/-- The product of the coordinates with the sign of the layer, a function on the space. -/
def side : oneVertex.Space → ℝ :=
  Quot.lift (fun x => (if x.2.2 then 1 else -1) * ∏ i, x.2.1.1 i) fun x y h => by
    rcases h with ⟨-, h2, i, hi⟩ | ⟨i, -, -, hp, hl⟩
    · simp only [← h2, prod_eq_zero (f := fun i => x.2.1.1 i) (mem_univ i) hi, mul_zero]
    · have hsign : Equiv.Perm.sign (oneVertex.gluing (x.1, i)) ≠ 1 := by
        have hne : ∀ k, other k ≠ k := by decide
        simp [oneVertex, Equiv.Perm.sign_swap (hne i).symm]
      rw [hl, if_neg hsign]
      congr 1
      exact Fintype.prod_equiv (oneVertex.gluing (x.1, i)) _ _ fun j => (hp j).symm

/-- The two layers of a block are different away from the faces. -/
theorem oneVertex_layers_ne :
    Quot.mk oneVertex.Glued (0, onTriangle, true) ≠
      Quot.mk oneVertex.Glued (0, onTriangle, false) := fun h => by
  have := congrArg side h
  simp [side, onTriangle, Fin.prod_univ_four] at this
  norm_num at this

/-- An interior point is off the link. -/
theorem link_ne_univ : oneVertex.link ≠ Set.univ := fun h => by
  obtain ⟨x, ⟨i, j, -, hi, -⟩, hx⟩ := h.ge (Set.mem_univ (Quot.mk _ (0, onTriangle, true)))
  have := congrArg side hx
  simp [side, prod_eq_zero (f := fun i => x.2.1.1 i) (mem_univ i) hi] at this
  simp [onTriangle, Fin.prod_univ_four] at this

/-- At most one coordinate of a point of a block is `2 / 3`. -/
theorem eq_of_eq_two_thirds (p : Block) {i j : Fin 4} (hi : p.1 i = 2 / 3) (hj : p.1 j = 2 / 3) :
    i = j := by
  by_contra hij
  have h := p.2.2
  have hle : p.1 i + p.1 j ≤ ∑ k, p.1 k := by
    rw [← sum_pair hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (p.2.1 k).1
  rw [h, hi, hj] at hle
  norm_num at hle

/-- The two points over a point off the faces on a triangle, one on each side of the sphere. -/
theorem glued_across {g : ℕ} {D : FundamentalShadowLink g} {x y : Fin g × Block × Bool}
    (hx : ∀ j, x.2.1.1 j ≠ 0) (h : D.Glued x y) :
    (∀ j, y.2.1.1 j ≠ 0) ∧ D.Glued y x ∧ ∀ z, D.Glued x z → z = y := by
  rcases h with ⟨-, -, j, hj⟩ | ⟨i, hi, hv, hp, hl⟩
  · exact absurd hj (hx j)
  obtain ⟨v, p, b⟩ := x
  obtain ⟨w, q, c⟩ := y
  simp only at hi hv hp hl hx
  refine ⟨fun j => ?_, .inr ⟨(D.partner (v, i)).2, ?_, ?_, fun j => ?_, ?_⟩, fun z hz => ?_⟩
  · obtain ⟨k, rfl⟩ := (D.gluing (v, i)).surjective j
    exact (hp k).symm ▸ hx k
  · rw [← D.gluing_apply, hp, hi]
  · simp [hv, D.partner_partner]
  · rw [hv, Prod.mk.eta, D.gluing_partner]
    exact (by simpa using hp ((D.gluing (v, i))⁻¹ j) : q.1 j = _).symm
  · rw [hl, hv, Prod.mk.eta, D.gluing_partner, Equiv.Perm.sign_inv]
    split_ifs <;> simp
  · rcases hz with ⟨-, -, j, hj⟩ | ⟨i', hi', hv', hp', hl'⟩
    · exact absurd hj (hx j)
    obtain rfl := eq_of_eq_two_thirds p hi' hi
    refine Prod.ext (hv'.trans hv.symm) (Prod.ext (Subtype.ext (funext fun j => ?_))
      (hl'.trans hl.symm))
    obtain ⟨k, rfl⟩ := (D.gluing (v, i')).surjective j
    exact (hp' k).trans (hp k).symm

/-- Off the faces, the points that become one point of the space: the point and its partner. -/
def pointsOver {g : ℕ} (D : FundamentalShadowLink g) :
    D.Space → Set (Fin g × Block × Bool) :=
  Quot.lift (fun x => {u | (∀ j, x.2.1.1 j ≠ 0) ∧ (u = x ∨ D.Glued x u)}) fun x y h => by
    by_cases hx : ∀ j, x.2.1.1 j ≠ 0
    · obtain ⟨hy, hyx, hu⟩ := glued_across hx h
      obtain ⟨-, -, hu'⟩ := glued_across hy hyx
      ext u
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨-, rfl | hxu⟩
        exacts [⟨hy, Or.inr hyx⟩, ⟨hy, Or.inl (hu u hxu)⟩]
      · rintro ⟨-, rfl | hyu⟩
        exacts [⟨hx, Or.inr h⟩, ⟨hx, Or.inl (hu' u hyu)⟩]
    · have hy : ¬∀ j, y.2.1.1 j ≠ 0 := by
        push Not at hx ⊢
        obtain ⟨j, hj⟩ := hx
        rcases h with ⟨-, h2, -⟩ | ⟨i, -, -, hp, -⟩
        · exact ⟨j, h2 ▸ hj⟩
        · exact ⟨D.gluing (x.1, i) j, (hp j).trans hj⟩
      ext u
      simp [hx, hy]

/-- The sphere over an end of an edge, made of two triangles, is embedded in the space: off the
faces no two of its points are identified. -/
theorem endSphere_injective :
    ∀ {g : ℕ} (D : FundamentalShadowLink g) (i : Fin 4) (x y : Fin g × Block × Bool),
      (∀ j, x.2.1.1 j ≠ 0) → x.1 = y.1 → x.2.1.1 i = 2 / 3 → y.2.1.1 i = 2 / 3 →
        Quot.mk D.Glued x = Quot.mk D.Glued y → x = y := by
  intro g D i x y h0 hv hx hy h
  have hmem : y ∈ pointsOver D (Quot.mk D.Glued y) := by
    have hx' : x ∈ pointsOver D (Quot.mk D.Glued x) := ⟨h0, .inl rfl⟩
    rw [h] at hx'
    exact ⟨hx'.1, .inl rfl⟩
  rw [← h] at hmem
  rcases hmem.2 with rfl | ⟨-, -, j, hj⟩ | ⟨i', hi', hv', hp, -⟩
  · rfl
  · exact absurd hj (h0 j)
  · obtain rfl := eq_of_eq_two_thirds x.2.1 hi' hx
    refine absurd (Prod.ext ?_ ?_) (D.partner_ne (x.1, i'))
    · exact hv'.symm.trans hv.symm
    · rw [← D.gluing_apply]
      exact eq_of_eq_two_thirds y.2.1 ((hp i').trans hx) hy

theorem compactSpace_block : CompactSpace Block := by
  have hc : IsCompact {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
    apply (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset
    · simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · exact fun p hp i _ => hp.1 i
  exact isCompact_iff_compactSpace.1 hc

theorem compactSpace_space {g : ℕ} (D : FundamentalShadowLink g) : CompactSpace D.Space := by
  have := compactSpace_block
  exact Quot.compactSpace

/-- The height `p₀ + p₁`, a function on the space of `oneVertex`. -/
def height : oneVertex.Space → ℝ :=
  Quot.lift (fun x => x.2.1.1 0 + x.2.1.1 1) fun x y h => by
    rcases h with ⟨-, h2, -⟩ | ⟨i, -, -, hp, -⟩
    · simp only [h2]
    · have h0 := hp 0; have h1 := hp 1
      fin_cases i <;> simp [oneVertex, other, Equiv.swap_apply_def] at h0 h1 ⊢ <;> linarith

theorem continuous_height : Continuous height :=
  continuous_quot_lift _ (((continuous_apply (0 : Fin 4)).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_apply (1 : Fin 4)).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))

theorem height_link (x : oneVertex.link) :
    height x = 0 ∨ height x = 1 ∨ (1 / 3 ≤ height x ∧ height x ≤ 2 / 3) := by
  obtain ⟨_, ⟨⟨v, ⟨p, hp, hs⟩, b⟩, ⟨i, j, hij, hi, hj⟩, rfl⟩⟩ := x
  rw [Fin.sum_univ_four] at hs
  have := hp 0; have := hp 1; have := hp 2; have := hp 3
  simp only [height] at hi hj ⊢
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals simp at hi hj ⊢
  all_goals first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; constructor <;> linarith)

/-- The colour of the edge `01` is `0`, of `23` is `4`, and of the other four edges `2`. -/
def pointColour (x : oneVertex.link) : ℕ :=
  if height x < 1 / 6 then 4 else if 5 / 6 < height x then 0 else 2

theorem isLocallyConstant_pointColour : IsLocallyConstant pointColour := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : oneVertex.link => height y :=
    continuous_height.comp continuous_subtype_val
  rcases height_link x with h | h | ⟨h, h'⟩
  · filter_upwards [(hc.tendsto x).eventually (Iio_mem_nhds (show height x < 1 / 6 by linarith))]
      with y hy
    have hy' : height y < 1 / 6 := hy
    simp only [pointColour]
    rw [if_pos hy', if_pos (show height x < 1 / 6 by linarith)]
  · filter_upwards [(hc.tendsto x).eventually (Ioi_mem_nhds (show 5 / 6 < height x by linarith))]
      with y hy
    have hy' : 5 / 6 < height y := hy
    simp only [pointColour]
    rw [if_neg (show ¬height y < 1 / 6 by linarith), if_pos hy',
      if_neg (show ¬height x < 1 / 6 by linarith), if_pos (show 5 / 6 < height x by linarith)]
  · filter_upwards [(hc.tendsto x).eventually
      (Ioo_mem_nhds (show 1 / 6 < height x by linarith) (show height x < 5 / 6 by linarith))]
      with y hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [pointColour]
    rw [if_neg (show ¬height y < 1 / 6 by linarith), if_neg (show ¬5 / 6 < height y by linarith),
      if_neg (show ¬height x < 1 / 6 by linarith), if_neg (show ¬5 / 6 < height x by linarith)]

/-- A colouring of the components of `oneVertex` that takes three values. -/
def colour : ConnectedComponents oneVertex.link → ℕ :=
  (isLocallyConstant_pointColour.continuous).connectedComponentsLift

/-- The colours along the six strands. -/
theorem colour_strand (j : Fin 6) :
    colour (oneVertex.strand 0 j) = ![0, 2, 2, 4, 2, 2] j := by
  rw [colour, strand, Continuous.connectedComponentsLift_apply_coe]
  fin_cases j <;> simp [pointColour, height, edgeMiddle, strandEnds] <;> norm_num

/-- So the link of `oneVertex` has at least three components. -/
theorem oneVertex_components :
    Function.Injective fun k : Fin 3 => oneVertex.strand 0 (![0, 1, 3] k) := by
  intro k l h
  have h' := congrArg colour h
  fin_cases k <;> fin_cases l <;> simp [colour_strand] at h' ⊢

/-- With colours `0, 2, 4` the invariant is `[5] · [3]⁻¹ [5]⁻¹ = [3]⁻¹`, here at `t = 1`. -/
theorem coloredJones_colour : oneVertex.coloredJones colour 1 = 1 / 3 := by
  have adm : ∀ v, IsAdmissibleSpinTuple fun j => (colour (oneVertex.strand v j) : ℚ) / 2 := by
    intro v
    fin_cases v
    simp only [Fin.zero_eta, colour_strand]
    refine ⟨⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩, ⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩,
      ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩, ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩⟩ <;>
      simp <;> norm_num
  have hs : (Finset.univ.filter fun e : Fin 1 × Fin 4 => toLex e < toLex (oneVertex.partner e))
      = {(0, 0), (0, 2)} := by decide
  rw [oneVertex.coloredJones_eq one_ne_zero adm, hs]
  simp [cornerStrands, colour_strand, tetrahedralCoefficient, trihedralCoefficient, sixJSymbol,
    racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    balancedFactorial, balancedInt, prod_range_succ]
  norm_num

/-- The colours `0, 2, 4` on the regions of `oneVertex`. -/
def regionColour : oneVertex.Region → ℕ :=
  Quot.lift (fun x => ![0, 2, 2, 4, 2, 2] x.2) fun x y => by
    rintro ⟨⟨v, i⟩, k, hk, rfl, rfl⟩
    fin_cases v
    revert hk i k
    decide

/-- Their weight is `1/3` at `t = 1`. -/
theorem stateWeight_colour : ShadowSum.stateWeight oneVertex.regionAt oneVertex.edgeRegions oneVertex.regionEulerChar
    (fun _ => 1) (fun _ => 0) 1 regionColour = 1 / 3 := by
  have hs : (Finset.univ.filter fun e : Fin 1 × Fin 4 => toLex e < toLex (oneVertex.partner e))
      = {(0, 0), (0, 2)} := by decide
  refine (oneVertex.stateWeight_eq 1 regionColour).trans ?_
  rw [one_pow, hs]
  simp [regionColour, regionAt, cornerStrands, tetrahedralCoefficient, trihedralCoefficient,
    sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    balancedFactorial, balancedInt, prod_range_succ]
  norm_num

/-- All colours zero: the invariant is `1`. -/
theorem coloredJones_zero {g : ℕ} (D : FundamentalShadowLink g) {t : ℂ} (ht : t ≠ 0) :
    D.coloredJones (fun _ => 0) t = 1 := by
  have adm : ∀ v, IsAdmissibleSpinTuple fun j =>
      (((fun _ => 0) (D.strand v j) : ℕ) : ℚ) / 2 := fun v => by
    refine ⟨⟨⟨0, 0, 0, ?_⟩, ?_, ?_, ?_, 0, ?_⟩, ⟨⟨0, 0, 0, ?_⟩, ?_, ?_, ?_, 0, ?_⟩,
      ⟨⟨0, 0, 0, ?_⟩, ?_, ?_, ?_, 0, ?_⟩, ⟨⟨0, 0, 0, ?_⟩, ?_, ?_, ?_, 0, ?_⟩⟩ <;> simp
  rw [D.coloredJones_eq ht adm]
  simp [tetrahedralCoefficient, trihedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
      racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, balancedFactorial, balancedInt]

theorem coloredJonesLeadingAbs_zero {g : ℕ} (D : FundamentalShadowLink g) (n : ℕ) :
    D.coloredJonesLeadingAbs n (fun _ => 0) = 1 := by
  rw [coloredJonesLeadingAbs, meromorphicTrailingCoeffAt_congr_nhdsNE (f₂ := fun _ => (1 : ℂ))]
  · simp [meromorphicTrailingCoeffAt_const]
  · filter_upwards [(QuantumGroup.tendsto_sqrtNearRoot n).eventually (eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (QuantumGroup.halfRoot_ne_zero n)))] with t ht
    exact coloredJones_zero D ht

/-- All colours `1`: no triad has an integral sum, and the invariant is `0`. -/
theorem coloredJones_odd {g : ℕ} (D : FundamentalShadowLink g) (t : ℂ) :
    D.coloredJones (fun _ => 1) t = 0 := by
  refine D.coloredJones_eq_zero t ?_
  intro h
  obtain ⟨⟨-, -, -, -, n, hn⟩, -⟩ := h ⟨0, D.pos⟩
  have h2 : (2 * n : ℚ) = 3 := by push_cast at hn ⊢; linarith
  have : 2 * n = 3 := by exact_mod_cast h2
  omega

/-- All colours `2` on `oneVertex`: the invariant is `([5] - 1) / ([2] [3] [4])`, the product
`S ∏ Δ` of the `6j`-symbol, where `[2] ≠ 0`. -/
theorem coloredJones_two {t : ℂ} (ht : t ≠ 0) (h2 : t + t⁻¹ ≠ 0) :
    oneVertex.coloredJones (fun _ => 2) t =
      (t ^ 4 + t ^ 2 + (t ^ 2)⁻¹ + (t ^ 4)⁻¹) /
        ((t + t⁻¹) * (t ^ 2 + 1 + (t ^ 2)⁻¹) * (t ^ 3 + t + t⁻¹ + (t ^ 3)⁻¹)) := by
  have adm : ∀ v : Fin 1,
      IsAdmissibleSpinTuple fun j => (((fun _ => 2) (oneVertex.strand v j) : ℕ) : ℚ) / 2 := by
    intro v
    refine ⟨⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩, ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩,
      ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩, ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩⟩ <;> norm_num
  have hs : (Finset.univ.filter fun e : Fin 1 × Fin 4 => toLex e < toLex (oneVertex.partner e))
      = {(0, 0), (0, 2)} := by decide
  rw [oneVertex.coloredJones_eq ht adm, hs]
  simp [tetrahedralCoefficient, trihedralCoefficient, sixJSymbol, racahSum, racahFaceSum,
    racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, balancedFactorial, balancedInt,
    prod_range_succ, sum_range_succ, Units.val_zpow_eq_zpow_val]
  rw [show Finset.Icc 3 4 = ({3, 4} : Finset ℕ) by decide, sum_pair (by decide)]
  simp [prod_range_succ, sum_range_succ]
  generalize t + t⁻¹ = A, t ^ 2 + 1 + (t ^ 2)⁻¹ = B,
    t ^ 3 + t + t⁻¹ + (t ^ 3)⁻¹ = C at h2 ⊢
  rcases eq_or_ne (A * B * C) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- On `oneVertex` with all colours `2` the function of `t` has a simple pole at `z = e^{πi/4}`,
with the residue `-1 / (4 z)`. -/
theorem coloredJones_two_pole :
    MeromorphicAt (oneVertex.coloredJones fun _ => 2) (QuantumGroup.halfRoot 4) ∧
      meromorphicOrderAt (oneVertex.coloredJones fun _ => 2) (QuantumGroup.halfRoot 4) = (-1 : ℤ) ∧
      meromorphicTrailingCoeffAt (oneVertex.coloredJones fun _ => 2) (QuantumGroup.halfRoot 4) =
        -1 / (4 * QuantumGroup.halfRoot 4) := by
  set z := Complex.exp (Real.pi * Complex.I / (4 : ℕ)) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have h4 : z ^ 4 = -1 := by
    rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h22 : z ^ 2 + (z ^ 2)⁻¹ = 0 := by
    field_simp
    linear_combination h4
  have hsq : (z + z⁻¹) ^ 2 = 2 := by
    have : (z + z⁻¹) ^ 2 = z ^ 2 + (z ^ 2)⁻¹ + 2 := by field_simp; ring
    rw [this, h22, zero_add]
  have h2 : z + z⁻¹ ≠ 0 := fun h => by simp [h] at hsq
  set P : ℂ → ℂ := fun t => ∑ i ∈ range 4, t ^ i * z ^ (4 - 1 - i) with hP
  have hPz : P z = 4 * z ^ 3 := by
    simp [hP, sum_range_succ]
    ring
  have hB : z ^ 2 + 1 + (z ^ 2)⁻¹ = 1 := by linear_combination h22
  have hden : (z + z⁻¹) ^ 2 * (z ^ 2 + 1 + (z ^ 2)⁻¹) * P z ≠ 0 := by
    rw [hsq, hPz, hB]
    simp [hz0]
  let g : ℂ → ℂ := fun t => (t ^ 4 + t ^ 2 + (t ^ 2)⁻¹ + (t ^ 4)⁻¹) * t ^ 2 /
    ((t + t⁻¹) ^ 2 * (t ^ 2 + 1 + (t ^ 2)⁻¹) * P t)
  have hgz : g z = -2 * z ^ 2 / (2 * 1 * (4 * z ^ 3)) := by
    simp only [g, hsq, hPz, hB, h4]
    rw [show (-1 : ℂ) + z ^ 2 + (z ^ 2)⁻¹ + (-1)⁻¹ = -2 by
      rw [inv_neg, inv_one]; linear_combination h22]
  have hg0 : g z ≠ 0 := by rw [hgz]; simp [hz0]
  have hg : AnalyticAt ℂ g z := by
    have a1 : AnalyticAt ℂ (fun t : ℂ => t) z := analyticAt_id
    have b1 := a1.inv hz0
    have b2 := (a1.pow 2).inv (pow_ne_zero 2 hz0)
    have b4 := (a1.pow 4).inv (pow_ne_zero 4 hz0)
    have hPa : AnalyticAt ℂ P z :=
      Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).mul analyticAt_const
    exact ((((a1.pow 4).add (a1.pow 2)).add b2).add b4 |>.mul (a1.pow 2)).div
      ((((a1.add b1).pow 2).mul (((a1.pow 2).add analyticAt_const).add b2)).mul hPa) hden
  have hev : oneVertex.coloredJones (fun _ => 2) =ᶠ[nhdsWithin z {z}ᶜ]
      fun t => (t - z) ^ (-1 : ℤ) • g t := ?_
  · have hm : MeromorphicAt (oneVertex.coloredJones fun _ => 2) z := by
      rw [MeromorphicAt.meromorphicAt_congr hev]
      fun_prop
    have ho : meromorphicOrderAt (oneVertex.coloredJones fun _ => 2) (QuantumGroup.halfRoot 4) = (-1 : ℤ) :=
      (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, hg0, hev⟩
    refine ⟨hm, ho, ?_⟩
    rw [show QuantumGroup.halfRoot 4 = z from rfl,
      hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hev, hgz]
    field_simp
  · have hne : ∀ᶠ t in nhds z, t ≠ 0 ∧ t + t⁻¹ ≠ 0 :=
      (eventually_ne_nhds hz0).and <| ContinuousAt.eventually_ne
        (continuousAt_id.add (continuousAt_id.inv₀ hz0)) h2
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hne, self_mem_nhdsWithin]
      with t ⟨ht, ht2⟩ htz
    have hsub : t - z ≠ 0 := sub_ne_zero.2 htz
    have key : (t - z) * P t = t ^ 4 + 1 := by
      rw [mul_comm, hP, geom_sum₂_mul, h4, sub_neg_eq_add]
    have e : t ^ 3 + t + t⁻¹ + (t ^ 3)⁻¹ = (t + t⁻¹) * ((t - z) * P t / t ^ 2) := by
      rw [key]
      field_simp
      ring
    rw [coloredJones_two ht ht2, e, zpow_neg_one, smul_eq_mul]
    simp only [g]
    field_simp

/-- The evaluation there is `-1/2`: a negative number, and the lowest coefficient in `q - i`, where
the one in `t = q^{1/2}` has absolute value `1/4`. -/
theorem coloredJonesEval_two_four : oneVertex.coloredJonesEval 4 (fun _ => 2) = -1 / 2 := by
  obtain ⟨hm, ho, hc⟩ := coloredJones_two_pole
  set p := Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) with hp
  have hz2 : QuantumGroup.halfRoot 4 ^ 2 = p := by
    rw [QuantumGroup.halfRoot, ← Complex.exp_nat_mul, hp]
    congr 1
    push_cast
    ring
  have hd := (QuantumGroup.hasDerivAt_sqrtNearRoot 4).deriv
  have h0 := QuantumGroup.halfRoot_ne_zero 4
  rw [FurtherTheory.coloredJonesEval_eq, QuantumGroup.meromorphicTrailingCoeffAt_fun_comp
      (by rwa [QuantumGroup.sqrtNearRoot_self]) (QuantumGroup.analyticAt_sqrtNearRoot 4)
      (by rw [hd]; exact div_ne_zero h0 (by simp)),
    QuantumGroup.sqrtNearRoot_self, ho, hc, hd, ← hp, ← hz2]
  simp
  field_simp
  ring

/-- The absolute value is the modulus of the evaluation. -/
theorem coloredJonesLeadingAbs_eq_norm {g : ℕ} (D : FundamentalShadowLink g) (n : ℕ)
    (c : ConnectedComponents D.link → ℕ) :
    D.coloredJonesLeadingAbs n c = ‖D.coloredJonesEval n c‖ :=
  (FurtherTheory.norm_coloredJonesEval D c n).symm

/-- On `oneVertex` with all colours `2` the absolute value at `q = i` is `1/2`. -/
theorem coloredJonesLeadingAbs_two_four :
    oneVertex.coloredJonesLeadingAbs 4 (fun _ => 2) = 1 / 2 := by
  rw [coloredJonesLeadingAbs_eq_norm, coloredJonesEval_two_four]
  simp

/-- All colours zero: the evaluation is `1` at every root. -/
theorem coloredJonesEval_zero {g : ℕ} (D : FundamentalShadowLink g) (n : ℕ) :
    D.coloredJonesEval n (fun _ => 0) = 1 := by
  rw [FurtherTheory.coloredJonesEval_eq,
    meromorphicTrailingCoeffAt_congr_nhdsNE (f₂ := fun _ => (1 : ℂ))]
  · simp [meromorphicTrailingCoeffAt_const]
  · filter_upwards [(QuantumGroup.tendsto_sqrtNearRoot n).eventually
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_ne_nhds (QuantumGroup.halfRoot_ne_zero n)))] with t ht
    exact coloredJones_zero D ht

/-- The doubled colours `0, 1, 0` on the three components of `oneVertex`. -/
def oddColour : ConnectedComponents oneVertex.link → ℕ := fun l => if colour l = 2 then 1 else 0

/-- Their invariant is `-1/[2] = -(q^{1/2} + q^{-1/2})⁻¹`. -/
theorem coloredJones_oddColour {t : ℂ} (ht : t ≠ 0) :
    oneVertex.coloredJones oddColour t = -(t + t⁻¹)⁻¹ := by
  have hcol : ∀ j, oddColour (oneVertex.strand 0 j) = ![0, 1, 1, 0, 1, 1] j := fun j => by
    rw [oddColour, colour_strand]
    fin_cases j <;> simp
  have adm : ∀ v, IsAdmissibleSpinTuple fun j => (oddColour (oneVertex.strand v j) : ℚ) / 2 := by
    intro v
    fin_cases v
    simp only [Fin.zero_eta, hcol]
    refine ⟨⟨⟨0, 1, 1, ?_⟩, ?_, ?_, ?_, 1, ?_⟩, ⟨⟨0, 1, 1, ?_⟩, ?_, ?_, ?_, 1, ?_⟩,
      ⟨⟨0, 1, 1, ?_⟩, ?_, ?_, ?_, 1, ?_⟩, ⟨⟨0, 1, 1, ?_⟩, ?_, ?_, ?_, 1, ?_⟩⟩ <;>
      simp <;> norm_num
  have hs : (Finset.univ.filter fun e : Fin 1 × Fin 4 => toLex e < toLex (oneVertex.partner e))
      = {(0, 0), (0, 2)} := by decide
  rw [oneVertex.coloredJones_eq ht adm, hs]
  simp [cornerStrands, hcol, tetrahedralCoefficient, trihedralCoefficient, sixJSymbol,
    racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    balancedFactorial, balancedInt, prod_range_succ, sum_range_succ, Units.val_zpow_eq_zpow_val]
  rcases eq_or_ne (t + t⁻¹) 0 with h | h
  · simp [h, show -t⁻¹ + -t = (0 : ℂ) by linear_combination -h]
  · field_simp
    rw [show -1 + -t ^ 2 = -(t ^ 2 + 1) by ring, div_neg]

/-- Its evaluation at `q = -1` is `-i`: there is a pole, and the phase is that of the branch with
`q^{1/2} = i` there. -/
theorem coloredJonesEval_oddColour_two : oneVertex.coloredJonesEval 2 oddColour = -Complex.I := by
  set p := Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) with hp
  have hp1 : p = -1 := by
    rw [hp, show (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hw : QuantumGroup.halfRoot 2 = Complex.I := by
    rw [QuantumGroup.halfRoot, show (Real.pi * Complex.I / (2 : ℕ) : ℂ) = (Real.pi : ℂ) / 2 *
      Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hsq : ∀ q, sqrtNearRoot 2 q ^ 2 = q := fun q => by
    rw [sqrtNearRoot, mul_pow, cpow_half_sq, ← hp, ← QuantumGroup.halfRoot, hw, Complex.I_sq, hp1]
    ring
  have hg : AnalyticAt ℂ (fun q => -sqrtNearRoot 2 q) p :=
    (QuantumGroup.analyticAt_sqrtNearRoot 2).neg
  rw [FurtherTheory.coloredJonesEval_eq, ← hp,
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := -1)]
  · rw [hp, QuantumGroup.sqrtNearRoot_self, hw]
  · rw [hp, QuantumGroup.sqrtNearRoot_self, hw]
    simp
  · filter_upwards [(QuantumGroup.tendsto_sqrtNearRoot 2).eventually
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_ne_nhds (QuantumGroup.halfRoot_ne_zero 2))), self_mem_nhdsWithin] with q hq hqp
    have e := hsq q
    have h1 : q + 1 ≠ 0 := fun h => hqp (by simpa [hp1] using eq_neg_of_add_eq_zero_left h)
    show oneVertex.coloredJones oddColour (sqrtNearRoot 2 q) = _
    rw [coloredJones_oddColour hq, hp1, smul_eq_mul, zpow_neg_one, sub_neg_eq_add,
      show sqrtNearRoot 2 q + (sqrtNearRoot 2 q)⁻¹ = (q + 1) / sqrtNearRoot 2 q by
        field_simp; linear_combination e, inv_div]
    ring

/-- With the colours `0, 2, 4` the invariant is `[3]⁻¹ = (q^{1/2} - q^{-1/2})/(q^{3/2} - q^{-3/2})`
in the variable `t = q^{1/2}`. -/
theorem coloredJones_colour_quotient {t : ℂ} (ht : t ≠ 0) (h1 : t - t⁻¹ ≠ 0)
    (_h3 : t ^ 3 - (t ^ 3)⁻¹ ≠ 0) (h5 : t ^ 5 - (t ^ 5)⁻¹ ≠ 0) (h2 : t + t⁻¹ ≠ 0)
    (h4 : t ^ 2 + (t ^ 2)⁻¹ ≠ 0) :
    oneVertex.coloredJones colour t = (t - t⁻¹) / (t ^ 3 - (t ^ 3)⁻¹) := by
  have adm : ∀ v, IsAdmissibleSpinTuple fun j => (colour (oneVertex.strand v j) : ℚ) / 2 := by
    intro v
    fin_cases v
    simp only [Fin.zero_eta, colour_strand]
    refine ⟨⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩, ⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩,
      ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩, ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩⟩ <;>
      simp <;> norm_num
  have hs : (Finset.univ.filter fun e : Fin 1 × Fin 4 => toLex e < toLex (oneVertex.partner e))
      = {(0, 0), (0, 2)} := by decide
  have hF : ∀ j : ℕ, balancedFactorial (Units.mk0 t ht) j =
      ∏ i ∈ range j, (t ^ (i + 1) - (t ^ (i + 1))⁻¹) / (t - t⁻¹) :=
    fun j => QuantumGroup.balancedFactorial_mk0_eq ht h1 j
  rw [oneVertex.coloredJones_eq ht adm, hs]
  simp [cornerStrands, colour_strand, tetrahedralCoefficient, trihedralCoefficient, sixJSymbol,
    racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, hF,
    prod_range_succ]
  rw [show t ^ 2 - (t ^ 2)⁻¹ = (t - t⁻¹) * (t + t⁻¹) by rw [← inv_pow]; ring,
    show t ^ 4 - (t ^ 4)⁻¹ = (t - t⁻¹) * (t + t⁻¹) * (t ^ 2 + (t ^ 2)⁻¹) by field_simp; ring]
  have a2 : t ^ 2 + 1 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  have a4 : t ^ 4 + 1 ≠ 0 := fun h => h4 (by field_simp; linear_combination h)
  have a10 : t ^ 10 - 1 ≠ 0 := fun h => h5 (by field_simp; linear_combination h)
  field_simp

/-- So its value at `q = e^{2πi/r}` is `sin (π/r) / sin (3π/r)`, the page's `{1}/{3}` with
`{k} = 2 sin (kπ/r)` there. -/
theorem coloredJones_colour_root {r : ℕ} (hr : 6 ≤ r) :
    oneVertex.coloredJones colour (Complex.exp (Real.pi * Complex.I / r)) =
      (Real.sin (Real.pi / r) / Real.sin (3 * Real.pi / r) : ℝ) := by
  set z := Complex.exp (Real.pi * Complex.I / r) with hz
  have hzz : z = QuantumGroup.halfRoot r := rfl
  have hk : ∀ k : ℕ, z ^ k - (z ^ k)⁻¹ = 2 * Real.sin (k * Real.pi / r) * Complex.I := fun k => by
    rw [hzz, QuantumGroup.halfRoot_pow, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    push_cast
    ring_nf
  have hne : ∀ k : ℕ, 0 < k → k < r → z ^ k - (z ^ k)⁻¹ ≠ 0 := fun k h0 hk' => by
    rw [hk]
    simp [Complex.I_ne_zero, -Complex.ofReal_sin,
      mul_div_assoc, (QuantumGroup.sin_pi_div_nat_pos h0 hk').ne']
  have e1 : z - z⁻¹ ≠ 0 := by simpa using hne 1 one_pos (by omega)
  have e2 : z + z⁻¹ ≠ 0 := fun h => hne 2 two_pos (by omega) (by
    rw [show z ^ 2 - (z ^ 2)⁻¹ = (z - z⁻¹) * (z + z⁻¹) by rw [← inv_pow]; ring, h, mul_zero])
  have e4 : z ^ 2 + (z ^ 2)⁻¹ ≠ 0 := fun h => hne 4 (by norm_num) (by omega) (by
    rw [show z ^ 4 - (z ^ 4)⁻¹ = (z ^ 2 - (z ^ 2)⁻¹) * (z ^ 2 + (z ^ 2)⁻¹) by
      simp only [← inv_pow]; ring, h, mul_zero])
  have hz1 : z - z⁻¹ = 2 * Real.sin (Real.pi / r) * Complex.I := by simpa using hk 1
  have hz3 := hk 3
  push_cast at hz3
  rw [coloredJones_colour_quotient (Complex.exp_ne_zero _) e1 (hne 3 (by norm_num) (by omega))
    (hne 5 (by norm_num) (by omega)) e2 e4, hz1, hz3]
  rw [mul_div_mul_right _ _ Complex.I_ne_zero, mul_div_mul_left _ _ two_ne_zero]
  push_cast
  ring

/-- The point of the edge `eⱼ` with coordinates `s` and `1 - s`. -/
def edgePoint (j : Fin 6) (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) : Block :=
  ⟨fun m => if m = (strandEnds j).1 then s.1 else if m = (strandEnds j).2 then 1 - s.1 else 0, by
    obtain ⟨s, h1, h2⟩ := s
    refine ⟨fun i => by dsimp only; split_ifs <;> constructor <;> linarith, ?_⟩
    fin_cases j <;> simp [strandEnds, Fin.sum_univ_four]⟩

theorem edgePoint_mem {g : ℕ} (D : FundamentalShadowLink g) (v : Fin g) (j : Fin 6)
    (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) (b : Bool) :
    Quot.mk D.Glued (v, edgePoint j s, b) ∈ D.link := by
  refine ⟨(v, edgePoint j s, b), ?_, rfl⟩
  fin_cases j
  exacts [⟨2, 3, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩,
    ⟨1, 3, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩,
    ⟨1, 2, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩,
    ⟨0, 1, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩,
    ⟨0, 2, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩,
    ⟨0, 3, by decide, by simp [edgePoint, strandEnds], by simp [edgePoint, strandEnds]⟩]

/-- An edge lies in the component of its middle. -/
theorem component_edgePoint {g : ℕ} (D : FundamentalShadowLink g) (v : Fin g) (j : Fin 6)
    (s : Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    ConnectedComponents.mk ⟨_, edgePoint_mem D v j s false⟩ = D.strand v j := by
  have : PreconnectedSpace (Set.Icc (1 / 3 : ℝ) (2 / 3)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hf : Continuous fun s : Set.Icc (1 / 3 : ℝ) (2 / 3) =>
      (⟨_, edgePoint_mem D v j s false⟩ : D.link) := by
    refine (continuous_quot_mk.comp (continuous_const.prodMk
      (Continuous.prodMk ?_ continuous_const))).subtype_mk _
    refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
    split_ifs
    exacts [continuous_subtype_val, continuous_const.sub continuous_subtype_val, continuous_const]
  have hc := (isPreconnected_range (ConnectedComponents.continuous_coe.comp hf)).subsingleton
    ⟨s, rfl⟩ ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  simp only [Function.comp_apply] at hc
  rw [hc, strand]
  congr 1
  apply Subtype.ext
  have e : edgePoint j ⟨1 / 2, by norm_num, by norm_num⟩ = edgeMiddle j := by
    apply Subtype.ext
    funext m
    simp only [edgePoint, edgeMiddle]
    split_ifs <;> first | rfl | tauto | norm_num
  exact congrArg (fun p => Quot.mk D.Glued (v, p, false)) e

/-- A component can pass several strands: in `oneVertex` the gluing continues `e₁` into `e₅`. -/
theorem oneVertex_strand_one_five : oneVertex.strand 0 1 = oneVertex.strand 0 5 := by
  rw [← component_edgePoint oneVertex 0 1 ⟨2 / 3, by norm_num, le_rfl⟩,
    ← component_edgePoint oneVertex 0 5 ⟨2 / 3, by norm_num, le_rfl⟩]
  congr 1
  apply Subtype.ext
  refine Quot.sound (Or.inr ⟨0, by simp [edgePoint, strandEnds], rfl, fun j => ?_,
    by simp [oneVertex, other]⟩)
  fin_cases j <;> simp [oneVertex, other, edgePoint, strandEnds, Equiv.swap_apply_def]

/-- Every component of a link is a strand at a vertex, so there are finitely many. -/
theorem exists_strand {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link) :
    ∃ v j, D.strand v j = c := by
  obtain ⟨⟨_, ⟨⟨v, p, b⟩, ⟨i, k, hik, hi, hk⟩, rfl⟩⟩, rfl⟩ :=
    ConnectedComponents.surjective_coe c
  have cover : ∀ i k : Fin 4, i ≠ k → ∃ j : Fin 6, ∀ m, m ≠ (strandEnds j).1 →
      m ≠ (strandEnds j).2 → m = i ∨ m = k := by decide
  have facts : ∀ j : Fin 6, (strandEnds j).1 ≠ (strandEnds j).2 ∧
      ∃ m, m ≠ (strandEnds j).1 ∧ m ≠ (strandEnds j).2 := by decide
  obtain ⟨j, hj⟩ := cover i k hik
  obtain ⟨hne, m₀, hm1, hm2⟩ := facts j
  have hz : ∀ m, m ≠ (strandEnds j).1 → m ≠ (strandEnds j).2 → p.1 m = 0 := fun m h h' => by
    rcases hj m h h' with rfl | rfl
    exacts [hi, hk]
  have hsum : p.1 (strandEnds j).1 + p.1 (strandEnds j).2 = 1 := by
    rw [← sum_pair hne, sum_subset (subset_univ _) fun m _ hm => ?_]
    · exact p.2.2
    · simp only [mem_insert, mem_singleton, not_or] at hm
      exact hz m hm.1 hm.2
  have h1 := (p.2.1 (strandEnds j).1).2
  have h2 := (p.2.1 (strandEnds j).2).2
  refine ⟨v, j, (component_edgePoint D v j
    ⟨p.1 (strandEnds j).1, by linarith, h1⟩).symm.trans (congrArg _ (Subtype.ext ?_))⟩
  refine Quot.sound (Or.inl ⟨rfl, ?_, ?_⟩)
  · apply Subtype.ext
    funext m
    simp only [edgePoint]
    split_ifs with e1 e2
    · rw [e1]
    · rw [e2]; linarith
    · exact (hz m e1 e2).symm
  · exact ⟨m₀, by simp [edgePoint, hm1, hm2]⟩

theorem finite_components {g : ℕ} (D : FundamentalShadowLink g) :
    Finite (ConnectedComponents D.link) :=
  Finite.of_surjective (fun x : Fin g × Fin 6 => D.strand x.1 x.2) fun c => by
    obtain ⟨v, j, h⟩ := exists_strand D c
    exact ⟨(v, j), h⟩

/-- At `t = 1` the value for all colours `2` is `(5 - 1)/4!`. -/
theorem coloredJones_two_one : oneVertex.coloredJones (fun _ => 2) 1 = 1 / 6 := by
  rw [coloredJones_two one_ne_zero (by norm_num)]
  norm_num

/-! ### Product of `6j`-symbols, and connectedness -/

section General

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The strand between two corners has them as its ends. -/
theorem strandBetween_ends : ∀ {i k : Fin 4}, i ≠ k → ∀ m,
    (m = (strandEnds (strandBetween i k)).1 ∨ m = (strandEnds (strandBetween i k)).2) ↔
      (m = i ∨ m = k) := by
  decide

/-- A point on the edge `eⱼ` of the tetrahedron at `v` lies in the component of the strand `j`. -/
theorem mk_eq_strand (v : Fin g) (j : Fin 6) (p : Block) (b : Bool)
    (hz : ∀ m, ¬(m = (strandEnds j).1 ∨ m = (strandEnds j).2) → p.1 m = 0)
    (h : Quot.mk D.Glued (v, p, b) ∈ D.link) :
    ConnectedComponents.mk (⟨_, h⟩ : D.link) = D.strand v j := by
  have facts : ∀ j : Fin 6, (strandEnds j).1 ≠ (strandEnds j).2 ∧
      ∃ i k, i ≠ k ∧ ¬(i = (strandEnds j).1 ∨ i = (strandEnds j).2) ∧
        ¬(k = (strandEnds j).1 ∨ k = (strandEnds j).2) := by decide
  obtain ⟨hne, i, k, hik, hi, hk⟩ := facts j
  let seg : unitInterval → Block := fun s =>
    ⟨fun m => (1 - s.1) * p.1 m + s.1 * (edgeMiddle j).1 m, fun m => by
      have h1 := p.2.1 m; have h2 := (edgeMiddle j).2.1 m; have h3 := s.2.1; have h4 := s.2.2
      constructor <;> nlinarith, by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.2.2, (edgeMiddle j).2.2]; ring⟩
  have mem : ∀ s, Quot.mk D.Glued (v, seg s, b) ∈ D.link := fun s =>
    ⟨_, ⟨i, k, hik, by simp [seg, hz i hi, edgeMiddle, hi],
      by simp [seg, hz k hk, edgeMiddle, hk]⟩, rfl⟩
  have hf : Continuous fun s => (⟨_, mem s⟩ : D.link) := by
    refine (continuous_quot_mk.comp (continuous_const.prodMk
      (Continuous.prodMk ?_ continuous_const))).subtype_mk _
    exact Continuous.subtype_mk (by fun_prop) _
  have hc := (isPreconnected_range (ConnectedComponents.continuous_coe.comp hf)).subsingleton
    ⟨0, rfl⟩ ⟨1, rfl⟩
  simp only [Function.comp_apply] at hc
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (hc.trans (congrArg _ (Subtype.ext ?_)))
  · exact congrArg (fun q => Quot.mk D.Glued (v, q, b)) (Subtype.ext (by simp [seg]))
  · show Quot.mk D.Glued (v, seg 1, b) = Quot.mk D.Glued (v, edgeMiddle j, false)
    have e : seg 1 = edgeMiddle j := Subtype.ext (by simp [seg])
    rw [e]
    exact Quot.sound (Or.inl ⟨rfl, rfl, i, by simp [edgeMiddle, hi]⟩)

/-- The gluing at the end `(v, i)` continues the strand between the corners `i`, `k` into the
strand between their images. -/
theorem strand_gluing (v : Fin g) {i k : Fin 4} (hik : i ≠ k) :
    D.strand v (strandBetween i k) = D.strand (D.partner (v, i)).1
      (strandBetween (D.gluing (v, i) i) (D.gluing (v, i) k)) := by
  set σ := D.gluing (v, i) with hσ
  let f : Fin 4 → ℝ := fun m => if m = i then 2 / 3 else if m = k then 1 / 3 else 0
  have hf : (∀ m, 0 ≤ f m ∧ f m ≤ 2 / 3) ∧ ∑ m, f m = 1 := by
    refine ⟨fun m => by simp only [f]; split_ifs <;> norm_num, ?_⟩
    rw [← sum_subset (subset_univ {i, k}) fun m _ hm => ?_, sum_pair hik]
    · simp [f, hik.symm]; norm_num
    · simp only [mem_insert, mem_singleton, not_or] at hm
      simp [f, hm.1, hm.2]
  let q : Block := ⟨f, hf⟩
  let q' : Block := ⟨fun m => f (σ.symm m), fun m => hf.1 _, by
    rw [Equiv.sum_comp σ.symm f]; exact hf.2⟩
  have hne : σ i ≠ σ k := σ.injective.ne hik
  obtain ⟨a, c, hac, ha, hc⟩ : ∃ a c : Fin 4, a ≠ c ∧ ¬(a = i ∨ a = k) ∧ ¬(c = i ∨ c = k) := by
    revert hik
    clear * -
    revert i k
    decide
  have memq : ∀ b, Quot.mk D.Glued (v, q, b) ∈ D.link := fun b =>
    ⟨_, ⟨a, c, hac, by simp [q, f, not_or.1 ha], by simp [q, f, not_or.1 hc]⟩, rfl⟩
  set b' := if Equiv.Perm.sign σ = 1 then !false else false
  have glue : Quot.mk D.Glued (v, q, false) = Quot.mk D.Glued ((D.partner (v, i)).1, q', b') :=
    Quot.sound (Or.inr ⟨i, by simp [q, f], rfl, fun m => by simp [q, q', σ], rfl⟩)
  rw [← mk_eq_strand D v (strandBetween i k) q false (fun m hm => ?_) (memq false),
    ← mk_eq_strand D _ (strandBetween (σ i) (σ k)) q' b' (fun m hm => ?_) (glue ▸ memq false)]
  · exact congrArg _ (Subtype.ext glue)
  · rw [strandBetween_ends hne, not_or] at hm
    simp [q', f, σ.symm_apply_eq, hm.1, hm.2]
  · rw [strandBetween_ends hik, not_or] at hm
    simp [q, f, hm.1, hm.2]

/-- The colours of the three strands at a corner. -/
def cornerColours (c : ConnectedComponents D.link → ℕ) (e : Fin g × Fin 4) : Multiset ℕ :=
  (univ.erase e.2).val.map fun k => c (D.strand e.1 (strandBetween e.2 k))

/-- The two ends of an edge carry the same colours. -/
theorem cornerColours_partner (c : ConnectedComponents D.link → ℕ) (e : Fin g × Fin 4) :
    cornerColours D c (D.partner e) = cornerColours D c e := by
  obtain ⟨v, i⟩ := e
  have h : (univ.erase i).map (D.gluing (v, i)).toEmbedding = univ.erase (D.partner (v, i)).2 := by
    rw [Finset.map_erase, Finset.map_univ_equiv, ← D.gluing_apply (v, i)]
    rfl
  rw [cornerColours, cornerColours, ← h, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun k hk => ?_
  have hk' : i ≠ k := fun e => (Finset.mem_erase.1 (show k ∈ univ.erase i from hk)).1 e.symm
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, ← D.gluing_apply (v, i)]
  rw [strand_gluing D v hk']

/-- The trihedral coefficient depends on the multiset of its three colours. -/
theorem trihedralCoefficient_eq_of_multiset (q : ℂˣ) {a b c : ℕ} (M : Multiset ℕ)
    (h : M = a ::ₘ b ::ₘ c ::ₘ 0) : trihedralCoefficient q a b c = (-1) ^ (M.sum / 2) *
      (balancedFactorial q (M.sum / 2 + 1) *
        (M.map fun x => balancedFactorial q ((M.sum - 2 * x) / 2)).prod) /
      (M.map fun x => balancedFactorial q x).prod := by
  subst h
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
    Multiset.sum_cons, Multiset.sum_zero, add_zero, ← add_assoc, mul_one, trihedralCoefficient]
  rw [show (a + b + c - 2 * a) / 2 = (b + c - a) / 2 by omega,
    show (a + b + c - 2 * b) / 2 = (c + a - b) / 2 by omega,
    show (a + b + c - 2 * c) / 2 = (a + b - c) / 2 by omega]
  ring

/-- The colours at a corner, listed as in `cornerStrands`. -/
theorem cornerColours_eq (c : ConnectedComponents D.link → ℕ) (e : Fin g × Fin 4) :
    cornerColours D c e = c (D.strand e.1 (cornerStrands e.2).1) ::ₘ
      c (D.strand e.1 (cornerStrands e.2).2.1) ::ₘ
        c (D.strand e.1 (cornerStrands e.2).2.2) ::ₘ 0 := by
  have h : ∀ i : Fin 4, (univ.erase i).val.map (strandBetween i) =
      (cornerStrands i).1 ::ₘ (cornerStrands i).2.1 ::ₘ (cornerStrands i).2.2 ::ₘ 0 := by decide
  rw [cornerColours]
  have := congrArg (Multiset.map fun j => c (D.strand e.1 j)) (h e.2)
  simpa [Multiset.map_map] using this

/-- The two ends of an edge have the same trihedral coefficient. -/
theorem trihedralCoefficient_partner (c : ConnectedComponents D.link → ℕ) (q : ℂˣ)
    (e : Fin g × Fin 4) :
    trihedralCoefficient q (c (D.strand (D.partner e).1 (cornerStrands (D.partner e).2).1))
        (c (D.strand (D.partner e).1 (cornerStrands (D.partner e).2).2.1))
        (c (D.strand (D.partner e).1 (cornerStrands (D.partner e).2).2.2)) =
      trihedralCoefficient q (c (D.strand e.1 (cornerStrands e.2).1))
        (c (D.strand e.1 (cornerStrands e.2).2.1)) (c (D.strand e.1 (cornerStrands e.2).2.2)) := by
  rw [trihedralCoefficient_eq_of_multiset q _ (cornerColours_eq D c (D.partner e)),
    trihedralCoefficient_eq_of_multiset q _ (cornerColours_eq D c e), cornerColours_partner D]

/-- The triangle coefficient of halved colours, squared. -/
theorem spinTriangleCoefficient_sq (q : ℂˣ) {a b c : ℕ}
    (h : IsAdmissibleSpinTriple ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)) :
    spinTriangleCoefficient q ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ^ 2 =
      balancedFactorial q ((a + b - c) / 2) * balancedFactorial q ((c + a - b) / 2) *
        balancedFactorial q ((b + c - a) / 2) / balancedFactorial q ((a + b + c) / 2 + 1) ∧
      (a + b + c) % 2 = 0 ∧ c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c := by
  obtain ⟨-, h1, h2, h3, n, hn⟩ := h
  have e : a + b + c = 2 * n := by
    have : ((a + b + c : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have c1 : c ≤ a + b := by
    have : (c : ℚ) ≤ ((a + b : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have c2 : a ≤ b + c := by
    have : (a : ℚ) ≤ ((b + c : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have c3 : b ≤ a + c := by
    have : (b : ℚ) ≤ ((a + c : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨?_, by omega, c1, c2, c3⟩
  obtain ⟨k1, hk1⟩ : ∃ k, a + b = c + 2 * k := ⟨(a + b - c) / 2, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k, c + a = b + 2 * k := ⟨(c + a - b) / 2, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k, b + c = a + 2 * k := ⟨(b + c - a) / 2, by omega⟩
  have q1 : (a : ℚ) + b = c + 2 * k1 := by exact_mod_cast hk1
  have q2 : (c : ℚ) + a = b + 2 * k2 := by exact_mod_cast hk2
  have q3 : (b : ℚ) + c = a + 2 * k3 := by exact_mod_cast hk3
  have q4 : (a : ℚ) + b + c = 2 * n := by exact_mod_cast e
  rw [spinTriangleCoefficient, cpow_half_sq,
    show (a : ℚ) / 2 + b / 2 - c / 2 = (k1 : ℚ) by linarith,
    show (a : ℚ) / 2 + c / 2 - b / 2 = (k2 : ℚ) by linarith,
    show (b : ℚ) / 2 + c / 2 - a / 2 = (k3 : ℚ) by linarith,
    show (a : ℚ) / 2 + b / 2 + c / 2 = (n : ℚ) by linarith]
  simp only [Nat.floor_natCast]
  rw [show (a + b - c) / 2 = k1 by omega, show (c + a - b) / 2 = k2 by omega,
    show (b + c - a) / 2 = k3 by omega, show (a + b + c) / 2 = n by omega]

/-- At one vertex: the square of the tetrahedral coefficient over the four trihedral ones is the
square of the `6j`-symbol. -/
theorem vertex_sq (q : ℂˣ) (hroot : ∀ n : ℕ, balancedFactorial q n ≠ 0) {a b c d e f : ℕ}
    (h : IsAdmissibleSpinTuple
      ![(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2, (e : ℚ) / 2, (f : ℚ) / 2]) :
    tetrahedralCoefficient q a b c d e f ^ 2 *
      ((trihedralCoefficient q a b c)⁻¹ * (trihedralCoefficient q a e f)⁻¹ *
        (trihedralCoefficient q b d f)⁻¹ * (trihedralCoefficient q c d e)⁻¹) =
      spinSixJSymbol q ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ((d : ℚ) / 2) ((e : ℚ) / 2)
        ((f : ℚ) / 2) ^ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Matrix.cons_val] at h0 h1 h2 h3
  obtain ⟨s0, p0, t0, u0, w0⟩ := spinTriangleCoefficient_sq q h0
  obtain ⟨s1, p1, t1, u1, w1⟩ := spinTriangleCoefficient_sq q h1
  obtain ⟨s2, p2, t2, u2, w2⟩ := spinTriangleCoefficient_sq q h2
  obtain ⟨s3, p3, t3, u3, w3⟩ := spinTriangleCoefficient_sq q h3
  have hi : (Complex.I ^ (-⌊2 * ((a : ℚ) / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2)⌋)) ^ 2 =
      (-1 : ℂ) ^ (a + b + c + d + e + f) := by
    rw [show 2 * ((a : ℚ) / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2) =
        ((a + b + c + d + e + f : ℕ) : ℚ) by push_cast; ring, Int.floor_natCast, zpow_neg,
      zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, Complex.I_sq, ← inv_pow, inv_neg,
      inv_one]
  have hf : ∀ x : ℕ, ⌊2 * ((x : ℚ) / 2)⌋₊ = x := fun x => by
    rw [mul_div_cancel₀ _ two_ne_zero, Nat.floor_natCast]
  simp only [spinSixJSymbol, hf, mul_pow, hi, s0, s1, s2, s3, tetrahedralCoefficient,
    trihedralCoefficient, racahQuadSum, racahFaceSum, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val]
  rw [show (a + b + d + e) / 2 - (a + b + c) / 2 = (d + e - c) / 2 by omega,
    show (a + c + d + f) / 2 - (a + b + c) / 2 = (d + f - b) / 2 by omega,
    show (b + c + e + f) / 2 - (a + b + c) / 2 = (e + f - a) / 2 by omega,
    show (a + b + d + e) / 2 - (a + e + f) / 2 = (b + d - f) / 2 by omega,
    show (a + c + d + f) / 2 - (a + e + f) / 2 = (c + d - e) / 2 by omega,
    show (b + c + e + f) / 2 - (a + e + f) / 2 = (b + c - a) / 2 by omega,
    show (a + b + d + e) / 2 - (b + d + f) / 2 = (a + e - f) / 2 by omega,
    show (a + c + d + f) / 2 - (b + d + f) / 2 = (a + c - b) / 2 by omega,
    show (b + c + e + f) / 2 - (b + d + f) / 2 = (c + e - d) / 2 by omega,
    show (a + b + d + e) / 2 - (c + d + e) / 2 = (a + b - c) / 2 by omega,
    show (a + c + d + f) / 2 - (c + d + e) / 2 = (a + f - e) / 2 by omega,
    show (b + c + e + f) / 2 - (c + d + e) / 2 = (b + f - d) / 2 by omega]
  simp only [Nat.add_comm d b, Nat.add_comm c a, Nat.add_comm f a, Nat.add_comm f b,
    Nat.add_comm e c, Nat.add_comm f d]
  rw [show d + e + c = c + d + e by omega]
  have hT : (-1 : ℂ) ^ (a + b + c + d + e + f) = (-1) ^ ((a + b + c) / 2) *
      (-1) ^ ((a + e + f) / 2) * (-1) ^ ((b + d + f) / 2) * (-1) ^ ((c + d + e) / 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hu : ∀ n : ℕ, ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := fun n => by rw [← inv_pow, inv_neg, inv_one]
  rw [hT]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, hu]
  field_simp [hroot]

/-- The invariant is, up to a sign, the product over the vertices of the `6j`-symbols. -/
theorem coloredJones_sq (c : ConnectedComponents D.link → ℕ) (q : ℂˣ)
    (hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2)
    (hroot : ∀ n : ℕ, balancedFactorial q n ≠ 0) :
    D.coloredJones c q ^ 2 =
      ∏ v, spinSixJSymbol q ((c (D.strand v 0) : ℚ) / 2) ((c (D.strand v 1) : ℚ) / 2)
        ((c (D.strand v 2) : ℚ) / 2) ((c (D.strand v 3) : ℚ) / 2) ((c (D.strand v 4) : ℚ) / 2)
        ((c (D.strand v 5) : ℚ) / 2) ^ 2 := by
  set θ : Fin g × Fin 4 → ℂ := fun e => (trihedralCoefficient q (c (D.strand e.1 (cornerStrands e.2).1))
    (c (D.strand e.1 (cornerStrands e.2).2.1)) (c (D.strand e.1 (cornerStrands e.2).2.2)))⁻¹ with hθ
  have hd : (∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e), θ e) ^ 2 = ∏ e, θ e := by
    rw [sq, ← prod_filter_mul_prod_filter_not univ (fun e => toLex e < toLex (D.partner e))]
    congr 1
    refine prod_nbij' D.partner D.partner ?_ ?_ (fun e _ => D.partner_partner e)
      (fun e _ => D.partner_partner e) fun e _ => by simp only [hθ, trihedralCoefficient_partner]
    · intro e he
      simp only [mem_univ, true_and, mem_filter, not_lt] at he ⊢
      rw [D.partner_partner]
      exact he.le
    · intro e he
      simp only [mem_univ, true_and, mem_filter, not_lt] at he ⊢
      rw [D.partner_partner]
      exact lt_of_le_of_ne he fun h => D.partner_ne e (toLex.injective h)
  rw [D.coloredJones_eq q.ne_zero hc, Units.mk0_val, mul_pow, hd, Fintype.prod_prod_type,
    ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  simp only [hθ, Fin.prod_univ_four, cornerStrands, Matrix.cons_val]
  refine vertex_sq q hroot ?_
  convert hc v using 1
  funext j
  fin_cases j <;> rfl

theorem balancedFactorial_one_ne_zero (n : ℕ) : balancedFactorial (1 : ℂˣ) n ≠ 0 :=
  prod_ne_zero_iff.2 fun k _ => by
    have h : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [balancedInt, Int.sign_eq_one_of_pos (by omega), h]
    simp
    exact_mod_cast k.succ_ne_zero

/-- So the colours `0, 2, 4` on `oneVertex` give the square of one `6j`-symbol at `t = 1`. -/
theorem coloredJones_colour_sq :
    spinSixJSymbol 1 0 1 1 2 1 1 ^ 2 = (1 / 3 : ℂ) ^ 2 := by
  have h := coloredJones_sq oneVertex colour 1 (fun v => ?_) balancedFactorial_one_ne_zero
  · rw [Units.val_one, coloredJones_colour, Fin.prod_univ_one] at h
    simp only [colour_strand, Matrix.cons_val] at h
    norm_num at h ⊢
    exact h.symm
  · fin_cases v
    simp only [Fin.zero_eta, colour_strand]
    refine ⟨⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩, ⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩,
      ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩, ⟨⟨4, 2, 2, ?_⟩, ?_, ?_, ?_, 4, ?_⟩⟩ <;>
      simp <;> norm_num

/-- With two vertices the invariant has one factor for each vertex: for all colours `2` its square
is the fourth power of one `6j`-symbol. -/
theorem coloredJones_twoVertices_sq :
    twoVertices.coloredJones (fun _ => 2) ((1 : ℂˣ) : ℂ) ^ 2 = spinSixJSymbol 1 1 1 1 1 1 1 ^ 4 := by
  rw [coloredJones_sq twoVertices (fun _ => 2) 1 (fun v => ?_) balancedFactorial_one_ne_zero]
  · simp
    ring
  · refine ⟨⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩, ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩,
      ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩, ⟨⟨2, 2, 2, ?_⟩, ?_, ?_, ?_, 3, ?_⟩⟩ <;> norm_num

/-- A positive real number, as a complex one. -/
def IsPos (z : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ z = r

theorem IsPos.mul {z w : ℂ} : IsPos z → IsPos w → IsPos (z * w) := by
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨a * b, mul_pos ha hb, by push_cast; rfl⟩

theorem IsPos.div {z w : ℂ} : IsPos z → IsPos w → IsPos (z / w) := by
  rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨a / b, div_pos ha hb, by push_cast; rfl⟩

theorem IsPos.inv {z : ℂ} : IsPos z → IsPos z⁻¹ := by
  rintro ⟨a, ha, rfl⟩
  exact ⟨a⁻¹, inv_pos.2 ha, by push_cast; rfl⟩

theorem isPos_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, IsPos (f i)) :
    IsPos (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsPos (fun _ _ => IsPos.mul) ⟨1, one_pos, by simp⟩ h

/-- Two positive numbers with the same square times a common factor give the same product. -/
theorem IsPos.mul_eq {A A' S : ℂ} (hA : IsPos A) (hA' : IsPos A')
    (h : (A * S) ^ 2 = (A' * S) ^ 2) : A * S = A' * S := by
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hA'
  rcases eq_or_ne S 0 with rfl | hS
  · simp
  · rw [mul_pow, mul_pow, mul_left_inj' (pow_ne_zero 2 hS)] at h
    have h' : a ^ 2 = b ^ 2 := by exact_mod_cast h
    rw [(sq_eq_sq₀ ha.le hb.le).1 h']

/-- For `t > 0` the quantum factorials are positive. -/
theorem isPos_balancedFactorial {x : ℝ} (hx : 0 < x) (q : ℂˣ) (hq : (q : ℂ) = x) (n : ℕ) :
    IsPos (balancedFactorial q n) := by
  refine isPos_prod _ fun k _ => ⟨∑ i ∈ range (k + 1), x ^ ((k : ℤ) - 2 * i), ?_, ?_⟩
  · exact sum_pos (fun i _ => zpow_pos hx _) nonempty_range_add_one
  · have h : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [balancedInt, Int.sign_eq_one_of_pos (by omega), h]
    simp [Units.val_zpow_eq_zpow_val, hq]

/-- For `t > 0` the triangle coefficient is positive. -/
theorem isPos_spinTriangleCoefficient {x : ℝ} (hx : 0 < x) (q : ℂˣ) (hq : (q : ℂ) = x)
    (a b c : ℚ) : IsPos (spinTriangleCoefficient q a b c) := by
  obtain ⟨r, hr, e⟩ := (((isPos_balancedFactorial hx q hq ⌊a + b - c⌋₊).mul
    (isPos_balancedFactorial hx q hq ⌊a + c - b⌋₊)).mul
      (isPos_balancedFactorial hx q hq ⌊b + c - a⌋₊)).div
        (isPos_balancedFactorial hx q hq (⌊a + b + c⌋₊ + 1))
  refine ⟨r ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hr _, ?_⟩
  rw [spinTriangleCoefficient, e, Complex.ofReal_cpow hr.le]
  norm_num

/-- **Proposition 4.1 of the source**: at `q^{1/2} = x > 0`, where the square roots in the `Δ` are
those of positive numbers, the invariant is the product over the vertices of the `6j`-symbols of
the colours, sign included. -/
theorem coloredJones_eq_prod_racahFunction (c : ConnectedComponents D.link → ℕ) {x : ℝ}
    (hx : 0 < x) :
    D.coloredJones c x = ∏ v, racahFunction (fun j => (c (D.strand v j) : ℚ) / 2) x := by
  by_cases hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2
  swap
  · push Not at hc
    obtain ⟨v, hv⟩ := hc
    rw [D.coloredJones_eq_zero _ fun h => hv (h v), eq_comm]
    exact prod_eq_zero (mem_univ v) (by rw [racahFunction, dif_neg fun h => hv h.2])
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set q : ℂˣ := Units.mk0 (x : ℂ) hne
  have hq : (q : ℂ) = x := rfl
  have hbf := isPos_balancedFactorial hx q hq
  have hsum : ∀ e : Fin g × Fin 4, (cornerColours D c e).sum =
      c (D.strand e.1 (cornerStrands e.2).1) + c (D.strand e.1 (cornerStrands e.2).2.1) +
        c (D.strand e.1 (cornerStrands e.2).2.2) := fun e => by
    simp [cornerColours_eq, add_assoc]
  have hsv : ∑ v, ∑ j, c (D.strand v j) =
      ∑ e ∈ univ.filter fun e => toLex e < toLex (D.partner e), (cornerColours D c e).sum := by
    have h2 : ∑ e, (cornerColours D c e).sum = 2 * ∑ v, ∑ j, c (D.strand v j) := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [hsum, Fin.sum_univ_four, Fin.sum_univ_six, cornerStrands, Matrix.cons_val]
      ring
    have h3 : ∑ e ∈ univ.filter (fun e => ¬toLex e < toLex (D.partner e)),
        (cornerColours D c e).sum =
        ∑ e ∈ univ.filter (fun e => toLex e < toLex (D.partner e)), (cornerColours D c e).sum := by
      refine sum_nbij' D.partner D.partner ?_ ?_ (fun e _ => D.partner_partner e)
        (fun e _ => D.partner_partner e) fun e _ => by rw [cornerColours_partner]
      · intro e he
        simp only [mem_univ, true_and, mem_filter, not_lt] at he ⊢
        rw [D.partner_partner]
        exact lt_of_le_of_ne he fun h => D.partner_ne e (toLex.injective h)
      · intro e he
        simp only [mem_univ, true_and, mem_filter, not_lt] at he ⊢
        rw [D.partner_partner]
        exact he.le
    rw [← sum_filter_add_sum_filter_not univ (fun e => toLex e < toLex (D.partner e)), h3] at h2
    omega
  have heven : ∀ e, 2 ∣ (cornerColours D c e).sum := fun e => by
    obtain ⟨v, i⟩ := e
    obtain ⟨h0, h1, h2, h3⟩ := hc v
    rw [hsum, Nat.dvd_iff_mod_eq_zero]
    obtain ⟨-, o0, -⟩ := spinTriangleCoefficient_sq q h0
    obtain ⟨-, o1, -⟩ := spinTriangleCoefficient_sq q h1
    obtain ⟨-, o2, -⟩ := spinTriangleCoefficient_sq q h2
    obtain ⟨-, o3, -⟩ := spinTriangleCoefficient_sq q h3
    fin_cases i <;> simp [cornerStrands] <;> omega
  set ε : ℂ := (-1) ^ ∑ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
    (cornerColours D c e).sum / 2 with hε
  set S : ℂ := ∏ v, sixJSymbol q (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
    (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5))
  obtain ⟨A, hA, hJ⟩ : ∃ A, IsPos A ∧ D.coloredJones c x = ε * (A * S) := by
    refine ⟨(∏ v, (∏ a, ∏ b, balancedFactorial q
        (racahQuadSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2)) (c (D.strand v 3))
          (c (D.strand v 4)) (c (D.strand v 5)) b -
        racahFaceSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2)) (c (D.strand v 3))
          (c (D.strand v 4)) (c (D.strand v 5)) a)) /
        (balancedFactorial q (c (D.strand v 0)) * balancedFactorial q (c (D.strand v 1)) *
          balancedFactorial q (c (D.strand v 2)) * balancedFactorial q (c (D.strand v 3)) *
          balancedFactorial q (c (D.strand v 4)) * balancedFactorial q (c (D.strand v 5)))) *
      ∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
        ((-1) ^ ((cornerColours D c e).sum / 2) *
          (trihedralCoefficient q (c (D.strand e.1 (cornerStrands e.2).1))
            (c (D.strand e.1 (cornerStrands e.2).2.1))
            (c (D.strand e.1 (cornerStrands e.2).2.2)))⁻¹), ?_, ?_⟩
    · refine (isPos_prod _ fun v _ => (isPos_prod _ fun a _ => isPos_prod _ fun b _ => hbf _).div
        (((((hbf _).mul (hbf _)).mul (hbf _)).mul (hbf _)).mul (hbf _) |>.mul (hbf _))).mul
          (isPos_prod _ fun e _ => ?_)
      rw [hsum, trihedralCoefficient, mul_div_assoc, mul_inv, ← mul_assoc, ← inv_pow, ← mul_pow,
        mul_inv_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0), one_pow, one_mul]
      exact (((((hbf _).mul (hbf _)).mul (hbf _)).mul (hbf _)).div
        (((hbf _).mul (hbf _)).mul (hbf _))).inv
    · rw [D.coloredJones_eq hne hc, show Units.mk0 (x : ℂ) hne = q from rfl, prod_mul_distrib,
        prod_pow_eq_pow_sum, ← hε]
      simp only [tetrahedralCoefficient, prod_mul_distrib, S]
      have hεε : ε * ε = 1 := by rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
      have key : ∀ P U T : ℂ, P * U * T = ε * (P * (ε * T) * U) := fun P U T => by
        linear_combination -(P * U * T) * hεε
      exact key _ _ _
  obtain ⟨A', hA', hP⟩ : ∃ A, IsPos A ∧
      ∏ v, racahFunction (fun j => (c (D.strand v j) : ℚ) / 2) x = ε * (A * S) := by
    have hf : ∀ y : ℕ, ⌊2 * ((y : ℚ) / 2)⌋₊ = y := fun y => by
      rw [mul_div_cancel₀ _ two_ne_zero, Nat.floor_natCast]
    refine ⟨∏ v, (spinTriangleCoefficient q ((c (D.strand v 0) : ℚ) / 2)
        ((c (D.strand v 1) : ℚ) / 2) ((c (D.strand v 2) : ℚ) / 2) *
      spinTriangleCoefficient q ((c (D.strand v 0) : ℚ) / 2)
        ((c (D.strand v 4) : ℚ) / 2) ((c (D.strand v 5) : ℚ) / 2) *
      spinTriangleCoefficient q ((c (D.strand v 3) : ℚ) / 2)
        ((c (D.strand v 1) : ℚ) / 2) ((c (D.strand v 5) : ℚ) / 2) *
      spinTriangleCoefficient q ((c (D.strand v 3) : ℚ) / 2)
        ((c (D.strand v 4) : ℚ) / 2) ((c (D.strand v 2) : ℚ) / 2)),
      isPos_prod _ fun v _ => ?_, ?_⟩
    · have hΔ := isPos_spinTriangleCoefficient hx q hq
      exact (((hΔ _ _ _).mul (hΔ _ _ _)).mul (hΔ _ _ _)).mul (hΔ _ _ _)
    · have hI : ε = ∏ v, Complex.I ^ (-(((∑ j, c (D.strand v j) : ℕ)) : ℤ)) := by
        simp only [zpow_neg, zpow_natCast, prod_inv_distrib, prod_pow_eq_pow_sum, hsv]
        rw [← sum_congr rfl fun e _ => Nat.mul_div_cancel' (heven e), ← mul_sum, pow_mul,
          Complex.I_sq, ← inv_pow, inv_neg, inv_one]
      rw [hI, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      rw [FurtherTheory.racahFunction_eq_spinSixJSymbol (hc v) hne, spinSixJSymbol,
        show Units.mk0 (x : ℂ) hne = q from rfl]
      simp only [hf]
      rw [show (2 : ℚ) * ((c (D.strand v 0) : ℚ) / 2 + c (D.strand v 1) / 2 + c (D.strand v 2) / 2 +
          c (D.strand v 3) / 2 + c (D.strand v 4) / 2 + c (D.strand v 5) / 2) =
          ((∑ j, c (D.strand v j) : ℕ) : ℚ) by simp [Fin.sum_univ_six]; ring, Int.floor_natCast]
      ring
  have hε0 : ε ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hJ, hP]
  refine congrArg (ε * ·) (hA.mul_eq hA' (mul_left_cancel₀ (pow_ne_zero 2 hε0) ?_))
  rw [← mul_pow, ← mul_pow, ← hJ, ← hP, show (x : ℂ) = (q : ℂ) from rfl,
    coloredJones_sq D c q hc fun n => ?_, ← prod_pow]
  · refine prod_congr rfl fun v _ => ?_
    rw [FurtherTheory.racahFunction_eq_spinSixJSymbol (hc v) q.ne_zero, Units.mk0_val]
  · obtain ⟨r, hr, e⟩ := hbf n
    rw [e]
    exact_mod_cast hr.ne'

/-- A function that agrees at all but finitely many points with a quotient of two polynomials
with rational coefficients. -/
def IsRationalExpr (f : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
    ∀ᶠ t in Filter.cofinite, f t = Polynomial.aeval t P / Polynomial.aeval t Q

theorem IsRationalExpr.congr {f g : ℂ → ℂ} (h : f =ᶠ[Filter.cofinite] g) :
    IsRationalExpr g → IsRationalExpr f :=
  fun ⟨P, Q, hQ, hg⟩ => ⟨P, Q, hQ, by filter_upwards [h, hg] with t a b using a.trans b⟩

theorem eventually_aeval_ne_zero {Q : Polynomial ℚ} (hQ : Q ≠ 0) :
    ∀ᶠ t : ℂ in Filter.cofinite, Polynomial.aeval t Q ≠ 0 := by
  refine (Polynomial.finite_setOfPred_isRoot (p := Q.map (algebraMap ℚ ℂ))
    ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hQ)).subset fun t ht => ?_
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using ht

theorem isRationalExpr_polynomial (P : Polynomial ℚ) :
    IsRationalExpr fun t => Polynomial.aeval t P :=
  ⟨P, 1, one_ne_zero, .of_forall fun t => by simp⟩

theorem IsRationalExpr.mul {f g : ℂ → ℂ} :
    IsRationalExpr f → IsRationalExpr g → IsRationalExpr fun t => f t * g t :=
  fun ⟨P, Q, hQ, hf⟩ ⟨P', Q', hQ', hg⟩ => ⟨P * P', Q * Q', mul_ne_zero hQ hQ',
    by filter_upwards [hf, hg] with t a b; rw [a, b, map_mul, map_mul, div_mul_div_comm]⟩

theorem IsRationalExpr.add {f g : ℂ → ℂ} :
    IsRationalExpr f → IsRationalExpr g → IsRationalExpr fun t => f t + g t :=
  fun ⟨P, Q, hQ, hf⟩ ⟨P', Q', hQ', hg⟩ => ⟨P * Q' + Q * P', Q * Q', mul_ne_zero hQ hQ', by
    filter_upwards [hf, hg, eventually_aeval_ne_zero hQ, eventually_aeval_ne_zero hQ'] with t a b c d
    rw [a, b, div_add_div _ _ c d, map_add, map_mul, map_mul, map_mul]⟩

theorem IsRationalExpr.inv {f : ℂ → ℂ} :
    IsRationalExpr f → IsRationalExpr fun t => (f t)⁻¹ :=
  fun ⟨P, Q, hQ, hf⟩ => by
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, 1, one_ne_zero, by filter_upwards [hf] with t a; simp [a]⟩
    · exact ⟨Q, P, hP, by filter_upwards [hf] with t a; rw [a, inv_div]⟩

theorem IsRationalExpr.div {f g : ℂ → ℂ} (hf : IsRationalExpr f) (hg : IsRationalExpr g) :
    IsRationalExpr fun t => f t / g t := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem isRationalExpr_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsRationalExpr (f i)) : IsRationalExpr fun t => ∏ i ∈ s, f i t := by
  have := Finset.prod_induction f IsRationalExpr (fun _ _ => IsRationalExpr.mul)
    ⟨1, 1, one_ne_zero, .of_forall fun t => by simp⟩ h
  simpa only [Finset.prod_apply, show (∏ i ∈ s, f i) = fun t => ∏ i ∈ s, f i t from
    funext fun t => Finset.prod_apply t s f] using this

theorem isRationalExpr_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsRationalExpr (f i)) : IsRationalExpr fun t => ∑ i ∈ s, f i t := by
  have := Finset.sum_induction f IsRationalExpr (fun _ _ => IsRationalExpr.add)
    ⟨0, 1, one_ne_zero, .of_forall fun t => by simp⟩ h
  simpa only [show (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t from
    funext fun t => Finset.sum_apply t s f] using this

/-- **The invariant is a rational function of `q^{1/2}` with rational coefficients.** -/
theorem isRationalExpr_coloredJones (c : ConnectedComponents D.link → ℕ) :
    IsRationalExpr (D.coloredJones c) := by
  by_cases hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2
  swap
  · exact ⟨0, 1, one_ne_zero, .of_forall fun t => by simp [D.coloredJones_eq_zero t hc]⟩
  set F : ℕ → ℂ → ℂ := fun k t => ∏ i ∈ range k, (t ^ (i + 1) - (t ^ (i + 1))⁻¹) / (t - t⁻¹)
  have hF : ∀ k, IsRationalExpr (F k) := fun k => by
    have h : ∀ j : ℕ, IsRationalExpr fun t => t ^ j - (t ^ j)⁻¹ := fun j => by
      have := (isRationalExpr_polynomial (Polynomial.X ^ j)).add
        ((isRationalExpr_polynomial (-1)).mul (isRationalExpr_polynomial (Polynomial.X ^ j)).inv)
      simpa [sub_eq_add_neg] using this
    exact isRationalExpr_prod _ fun i _ => (h _).div (by simpa using h 1)
  have hev : ∀ᶠ t : ℂ in Filter.cofinite, t ≠ 0 ∧ t - t⁻¹ ≠ 0 := by
    filter_upwards [(Set.toFinite ({0, 1, -1} : Set ℂ)).compl_mem_cofinite] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    obtain ⟨h0, h1, h2⟩ := ht
    refine ⟨h0, fun h => ?_⟩
    have : (t - 1) * (t + 1) = 0 := by field_simp at h; linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    exacts [h1 (sub_eq_zero.1 h'), h2 (eq_neg_of_add_eq_zero_left h')]
  refine IsRationalExpr.congr (g := fun t =>
    (∏ v, (∏ a, ∏ b, F (racahQuadSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5)) b -
        racahFaceSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5)) a) t) /
      (F (c (D.strand v 0)) t * F (c (D.strand v 1)) t * F (c (D.strand v 2)) t *
        F (c (D.strand v 3)) t * F (c (D.strand v 4)) t * F (c (D.strand v 5)) t) *
      racahSum (fun k => F k t) (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5))) *
    ∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e),
      (let i := c (D.strand e.1 (cornerStrands e.2).1)
       let j := c (D.strand e.1 (cornerStrands e.2).2.1)
       let k := c (D.strand e.1 (cornerStrands e.2).2.2)
       (-1) ^ ((i + j + k) / 2) * (F ((i + j + k) / 2 + 1) t * F ((i + j - k) / 2) t *
        F ((j + k - i) / 2) t * F ((k + i - j) / 2) t) / (F i t * F j t * F k t))⁻¹) ?_ ?_
  · filter_upwards [hev] with t ⟨h0, h1⟩
    have hb : balancedFactorial (Units.mk0 t h0) = fun k => F k t :=
      funext fun k => QuantumGroup.balancedFactorial_mk0_eq h0 h1 k
    rw [D.coloredJones_eq h0 hc]
    simp only [tetrahedralCoefficient, trihedralCoefficient, sixJSymbol, hb]
  · have hsign : ∀ n : ℕ, IsRationalExpr fun _ => (-1 : ℂ) ^ n := fun n => by
      simpa using isRationalExpr_polynomial ((-1) ^ n)
    refine (isRationalExpr_prod _ fun v _ => IsRationalExpr.mul ((isRationalExpr_prod _ fun a _ =>
      isRationalExpr_prod _ fun b _ => hF _).div
        ((((((hF _).mul (hF _)).mul (hF _)).mul (hF _)).mul (hF _)).mul (hF _))) ?_).mul
          (isRationalExpr_prod _ fun e _ => IsRationalExpr.inv (((hsign _).mul
            ((((hF _).mul (hF _)).mul (hF _)).mul (hF _))).div
              (((hF _).mul (hF _)).mul (hF _))))
    exact isRationalExpr_sum _ fun z _ => ((hsign z).mul (hF _)).div
      ((isRationalExpr_prod _ fun a _ => hF _).mul (isRationalExpr_prod _ fun b _ => hF _))

/-- The shadow has one region for each component of the link. -/
theorem regions_bijective :
    ∃ f : D.Region → ConnectedComponents D.link, Function.Bijective f ∧
      ∀ v j, f (D.regionAt v j) = D.strand v j :=
  ⟨D.regionComponent, D.regionComponent_bijective, fun _ _ => rfl⟩

/-- So admissible colours extend to one stable state, and others to none. -/
theorem existsUnique_isStableState (c : ConnectedComponents D.link → ℕ) :
    (∃! s, ShadowSum.IsStableState D.Adjoins D.edgeRegions c s) ↔
      ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2 :=
  ⟨fun ⟨_, hs, _⟩ => (D.isStableState_iff.1 hs).2,
    fun h => ⟨_, D.isStableState_iff.2 ⟨rfl, h⟩, fun _ hs => (D.isStableState_iff.1 hs).1⟩⟩

/-- The states of every large enough level are the stable ones. -/
theorem eventually_isLevelState_iff (c : ConnectedComponents D.link → ℕ) :
    ∀ᶠ r in Filter.atTop, ∀ s, ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s ↔ ShadowSum.IsStableState D.Adjoins D.edgeRegions c s := by
  obtain ⟨M, hM⟩ := ((univ : Finset (Fin g × Fin 6)).image fun x => c (D.strand x.1 x.2)).bddAbove
  filter_upwards [Filter.eventually_ge_atTop (3 * M + 3)] with r hr s
  constructor
  · rintro ⟨-, hb, he⟩
    have h1 : ∀ Y, s Y ≤ M := fun Y => Quot.inductionOn Y fun x => by
      exact (hb _ (D.strand x.1 x.2) ⟨x.1, x.2, rfl, rfl⟩).trans_le
        (hM (mem_coe.2 (mem_image.2 ⟨x, mem_univ _, rfl⟩)))
    refine Filter.eventually_atTop.2 ⟨3 * M + 3, fun r' hr' => ⟨fun Y => ?_, hb, fun e => ?_⟩⟩
    · have := h1 Y
      simp only [levelColors, mem_range]
      omega
    · obtain ⟨-, -, -, h3, h4, h5, h6, -⟩ := he e
      have := h1 (D.edgeRegions e 0); have := h1 (D.edgeRegions e 1)
      have := h1 (D.edgeRegions e 2)
      refine ⟨?_, ?_, ?_, h3, h4, h5, h6, ?_⟩ <;>
        (try simp only [levelColors, mem_range]) <;> omega
  · intro hs
    obtain ⟨rfl, -⟩ := D.isStableState_iff.1 hs
    have h1 : ∀ Y, (c ∘ D.regionComponent) Y ≤ M := fun Y => Quot.inductionOn Y fun x =>
      hM (mem_coe.2 (mem_image.2 ⟨x, mem_univ _, rfl⟩))
    obtain ⟨r', -, hb, he⟩ := hs.exists
    refine ⟨fun Y => ?_, hb, fun e => ?_⟩
    · have := h1 Y
      simp only [levelColors, mem_range]
      omega
    · obtain ⟨-, -, -, h3, h4, h5, h6, -⟩ := he e
      have := h1 (D.edgeRegions e 0); have := h1 (D.edgeRegions e 1)
      have := h1 (D.edgeRegions e 2)
      refine ⟨?_, ?_, ?_, h3, h4, h5, h6, ?_⟩ <;>
        (try simp only [levelColors, mem_range]) <;> omega

/-- The state sum of level `r` at `q = e^{2πi/r}`. -/
def levelStateSum (r : ℕ) (c : ConnectedComponents D.link → ℕ) : ℂ :=
  ∑ᶠ s ∈ {s | ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s},
    ShadowSum.stateWeight D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1) (fun _ => 0)
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / (4 * r))) (Complex.exp_ne_zero _)) s

/-- A value at `t` is the state sum at any fourth root of `t`. -/
theorem stableStateSum_eq (c : ConnectedComponents D.link → ℕ) (u : ℂˣ) :
    D.shadowStateSum u c = D.coloredJones c ((u : ℂ) ^ 4) := by
  have hne : ((u : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ u.ne_zero
  rw [coloredJones, dif_neg hne]
  refine finsum_congr fun s => finsum_congr fun _ => ?_
  refine (D.stateWeight_eq u s).trans (Eq.symm ((D.stateWeight_eq _ s).trans ?_))
  rw [show (Units.mk0 (((u : ℂ) ^ 4) ^ (1 / 4 : ℂ)) _) ^ 4 = u ^ 4 from
    Units.ext (fourthRoot_pow _)]

/-- **The state sums of large level are the values of `J_b`** at `q^{1/2} = e^{πi/r}`. -/
theorem eventually_levelStateSum_eq (c : ConnectedComponents D.link → ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop,
      levelStateSum D r c = D.coloredJones c (Complex.exp (Real.pi * Complex.I / r)) := by
  filter_upwards [eventually_isLevelState_iff D c] with r hr
  rw [levelStateSum, show {s | ShadowSum.IsLevelState D.Adjoins D.edgeRegions r c s} =
      {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} from Set.ext hr, ← ShadowSum.stableStateSum,
    ← shadowStateSum, stableStateSum_eq, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Each region is an annulus with one component of the link on its boundary. -/
theorem region_annulus (Y : D.Region) :
    D.regionEulerChar Y = 0 ∧ ∃! l, D.Adjoins Y l := by
  refine ⟨D.regionEulerChar_eq_zero Y, D.regionComponent Y, ?_, ?_⟩
  · obtain ⟨⟨v, j⟩, rfl⟩ := Quot.exists_rep Y
    exact ⟨v, j, rfl, rfl⟩
  · rintro l ⟨v, j, rfl, rfl⟩
    rfl

/-- Another framing changes the gleams, and `J_b` by the twists of the colours. -/
theorem stableStateSum_framing (c : ConnectedComponents D.link → ℕ) (u : ℂˣ) (h : D.Region → ℤ) :
    ShadowSum.stableStateSum D.Adjoins D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1) h u c =
      D.coloredJones c ((u : ℂ) ^ 4) *
        ∏ᶠ Y, LinkShadow.regionTwist u (c (D.regionComponent Y)) (h Y) := by
  rw [← stableStateSum_eq, shadowStateSum, ShadowSum.stableStateSum, ShadowSum.stableStateSum]
  by_cases hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2
  · have hs : {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} = {c ∘ D.regionComponent} := by
      ext s
      exact ⟨fun h => (D.isStableState_iff.1 h).1, fun h => D.isStableState_iff.2 ⟨h, hc⟩⟩
    rw [hs, finsum_mem_singleton, finsum_mem_singleton]
    simp only [ShadowSum.stateWeight, D.regionEulerChar_eq_zero, zpow_zero, one_mul,
      LinkShadow.regionTwist, finprod_one, Function.comp_apply]
    ring
  · have hs : {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun s hs => hc (D.isStableState_iff.1 hs).2
    rw [hs, finsum_mem_empty, finsum_mem_empty, zero_mul]

/-- The space is connected. -/
theorem connectedSpace_space : ConnectedSpace D.Space := by
  have hB : PreconnectedSpace Block := by
    have hc : Convex ℝ {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
      rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hx i; have := hy i
        constructor <;> nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx1, hy1,
          mul_one, hab]
    exact Subtype.preconnectedSpace hc.isPreconnected
  let K : Fin g → Bool → Set D.Space := fun v b =>
    connectedComponent (Quot.mk D.Glued (v, edgeMiddle 0, b))
  have hK : ∀ v p b, connectedComponent (Quot.mk D.Glued (v, p, b)) = K v b := fun v p b => by
    have hc : Continuous fun p => (Quot.mk D.Glued (v, p, b) : D.Space) :=
      continuous_quot_mk.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact connectedComponent_eq ((isPreconnected_range hc).subset_connectedComponent
      (Set.mem_range_self (edgeMiddle 0)) (Set.mem_range_self p)) |>.symm
  have hb : ∀ v b, K v b = K v false := fun v b => by
    show connectedComponent _ = connectedComponent _
    congr 1
    exact Quot.sound (Or.inl ⟨rfl, rfl, 2, by simp [edgeMiddle, strandEnds]⟩)
  have hstep : ∀ v i, K v false = K (D.partner (v, i)).1 false := fun v i => by
    let f : Fin 4 → ℝ := fun m => if m = i then 2 / 3 else 1 / 9
    have hf : (∀ m, 0 ≤ f m ∧ f m ≤ 2 / 3) ∧ ∑ m, f m = 1 := by
      refine ⟨fun m => by simp only [f]; split_ifs <;> norm_num, ?_⟩
      fin_cases i <;> simp [f, Fin.sum_univ_four] <;> norm_num
    let p : Block := ⟨f, hf⟩
    let σ := D.gluing (v, i)
    let p' : Block := ⟨fun m => f (σ.symm m), fun m => hf.1 _, by
      rw [Equiv.sum_comp σ.symm f]; exact hf.2⟩
    have glue : Quot.mk D.Glued (v, p, false) = Quot.mk D.Glued ((D.partner (v, i)).1, p',
        if Equiv.Perm.sign σ = 1 then !false else false) :=
      Quot.sound (Or.inr ⟨i, by simp [p, f], rfl, fun m => by simp [p, p', σ], rfl⟩)
    rw [← hK v p false, glue, hK, hb]
  have h0 : ∀ w, K ⟨0, D.pos⟩ false = K w false := fun w => by
    induction D.connected ⟨0, D.pos⟩ w with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, rfl⟩ := step
      exact ih.trans (hstep _ i)
  have : Nonempty D.Space := ⟨Quot.mk _ (⟨0, D.pos⟩, edgeMiddle 0, false)⟩
  refine connectedSpace_iff_connectedComponent.2 ⟨Quot.mk _ (⟨0, D.pos⟩, edgeMiddle 0, false),
    Set.eq_univ_of_forall fun x => ?_⟩
  obtain ⟨⟨w, p, b⟩⟩ := x
  show _ ∈ K ⟨0, D.pos⟩ false
  rw [h0 w, ← hb w b, ← hK w p b]
  exact mem_connectedComponent

/-- A cone manifold homeomorphic to `N`, with the link for its singular locus. -/
theorem exists_isConeManifold : ∃ (Y : Type) (_ : MetricSpace Y) (h : D.Space ≃ₜ Y) (α : Y → ℝ),
    Hyperbolic.IsConeManifold Y {y | h.symm y ∈ D.link} α := by
  obtain ⟨a, hirr, -, ⟨B⟩⟩ := D.exists_irrational_blockModel one_pos
  have hc : (Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ = Set.univ :=
    Set.compl_univ_iff.2 (Set.eq_empty_of_forall_notMem fun x ⟨_, h0⟩ => (hirr _).ne_zero h0)
  exact ⟨B.Space, inferInstance,
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hc.symm)).trans B.toSpace, _,
    B.singularSet_toSpace ▸ B.isConeManifold_space⟩

/-- The space is Hausdorff. -/
theorem t2Space_space : T2Space D.Space := by
  obtain ⟨Y, _, h, -⟩ := exists_isConeManifold D
  exact h.symm.t2Space

/-- **The space is a manifold of dimension three**: every point, also on the link, has a
neighbourhood that is homeomorphic to an open set of `ℝ³`. -/
theorem exists_chart_space (x : D.Space) :
    ∃ e : OpenPartialHomeomorph D.Space (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
  obtain ⟨Y, _, h, α, hY⟩ := exists_isConeManifold D
  obtain ⟨e, he⟩ := FurtherTheory.exists_openPartialHomeomorph hY (h x)
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨(h.toOpenPartialHomeomorph.trans e).trans L.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using he⟩

/-- **The link is a link**, a locally flat submanifold of dimension one: near each of its points
there is a chart that takes it to a line. -/
theorem exists_chart_link {x : D.Space} (hx : x ∈ D.link) :
    ∃ e : OpenPartialHomeomorph D.Space (ℂ × ℝ),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ D.link ↔ (e y).1 = 0 := by
  obtain ⟨Y, _, h, α, hY⟩ := exists_isConeManifold D
  have hx' : h x ∈ {y | h.symm y ∈ D.link} := by simpa using hx
  obtain ⟨e, he, hS⟩ := FurtherTheory.exists_openPartialHomeomorph_of_cone hx' (hY.2 _ hx').2
  exact ⟨h.toOpenPartialHomeomorph.trans e, by simpa using he, fun y hy =>
    by simpa using (hS (h y) (by simpa using hy)).symm⟩

/-- **Every surgery drawing as in the source is the drawing of exactly one link `D`.** -/
theorem existsUnique_draws (P : FurtherNotions.SurgeryDrawing g) :
    ∃! D : FundamentalShadowLink g, P.Draws D :=
  P.existsUnique_draws

/-- **Every link has a surgery drawing.** -/
theorem exists_draws : ∃ P : FurtherNotions.SurgeryDrawing g, P.Draws D :=
  (FurtherNotions.SurgeryDrawing.exists_draws_and_presents D).imp fun _ h => h.1

/-- **The drawing presents the link**: surgery on its circles gives the space, with the same link in
it. -/
theorem exists_surgery_homeomorph {P : FurtherNotions.SurgeryDrawing g} (h : P.Draws D) :
    ∃ F : P.Surgery ≃ₜ D.Space, F '' P.surgeryLink = D.link :=
  h.presents

open Metric RefinedNotions unitInterval in
/-- **The circles are those of step (3) of Definition 2.6**, meridians with the framing `0`: the
circle around a braid off the tree bounds a disc that meets the link in one point of each strand and
no other circle, and its parallel that the surgery fills bounds a disc that it does not meet. -/
theorem exists_disc_circle {P : FurtherNotions.SurgeryDrawing g} (e : {e : P.Edge // e.1 ∉ P.tree}) :
    (∃ δ : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Function.Injective δ ∧
      (∀ (w : Circle) (z ζ : closedBall (0 : ℂ) 1), (z : ℂ) = w → (ζ : ℂ) = 0 →
        δ z = P.circle (e, w, ζ)) ∧
      Set.range δ ∩ P.link = {s | ∃ k, ∃ t : I, (t : ℝ) = 1 / 2 ∧
        P.tube (e, P.braid e k t, t) = s} ∧
      ∀ e' w ζ, P.circle (e', w, ζ) ∈ Set.range δ → e' = e) ∧
    ∃ δ : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Function.Injective δ ∧
      (∀ (w : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = w → δ z =
        LinkTubularNeighborhood.surgeryGluing P.circle P.injective_circle (fun _ => 1) e (-1, w)) ∧
      ∀ w (ζ : closedBall (0 : ℂ) 1), (ζ : ℂ) = 0 → P.circle (e, w, ζ) ∉ Set.range δ := by
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by simpa [m] using congrArg Subtype.val h
  have hm1 : m ≠ 1 := fun h => by simpa [m] using congrArg Subtype.val h
  have hr : ∀ {r : ℝ} (h : r ∈ I), 0 < r → (⟨r, h⟩ : I) ≠ 0 := fun h h0 h1 =>
    h0.ne' (congrArg Subtype.val h1)
  obtain ⟨δ, h1, h2, h3, h4⟩ := ShadowLink.exists_disc_circle P.injective_tube
    {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0} P.eq_of_tube_eq_ball (braid := P.braid) e.1
    (r := ⟨3 / 4, by norm_num⟩) (t := m) (hr _ (by norm_num)) hm0 hm1
    fun k => (P.norm_braid_le e k m).trans (by norm_num [m])
  obtain ⟨δ', h1', h2', h3'⟩ := ShadowLink.exists_disc_parallel P.injective_tube e.1
    (r := ⟨5 / 8, by norm_num⟩) (hr _ (by norm_num)) m
  refine ⟨⟨δ, h1, fun w z ζ hz hζ => ?_, ?_, fun e' w ζ h => Subtype.ext (h4 _ _ _ h)⟩, δ', h1',
    fun w z hz => ?_, fun w ζ hζ => h3' _ _ _ ?_⟩
  · rw [h2]
    refine congrArg (fun x => P.tube (e.1, x)) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      simp [m, ShadowLink.scale, hz, hζ]
  · refine h3.trans (Set.ext fun s => ⟨?_, ?_⟩)
    · rintro ⟨k, rfl⟩
      exact ⟨k, m, rfl, rfl⟩
    · rintro ⟨k, t, ht, rfl⟩
      obtain rfl : t = m := Subtype.ext ht
      exact ⟨k, rfl⟩
  · rw [h2']
    refine congrArg (fun x => P.tube (e.1, x)) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
      norm_num [m, ShadowLink.scale, hz]
  · rw [norm_mul, Circle.norm_coe, hζ]
    norm_num

/-- **The definition agrees with Definition 2.6 of the source** (p. 6): a set in a space is the link
of some `D`, up to homeomorphism, if and only if it is the link that a surgery drawing presents.  In
such a drawing of a 4-valent graph with `g` vertices in the 3-sphere, with a maximal subtree, six
strands stand for each vertex and a 3-braid for each edge, and a circle with the framing `0` goes
around each braid off the tree. -/
theorem exists_surgeryDrawing_iff {N : Type*} [TopologicalSpace N] (L : Set N) :
    (∃ (D : FundamentalShadowLink g) (F : D.Space ≃ₜ N), F '' D.link = L) ↔
      ∃ (P : FurtherNotions.SurgeryDrawing g) (F : P.Surgery ≃ₜ N), F '' P.surgeryLink = L := by
  constructor
  · rintro ⟨D, F, rfl⟩
    obtain ⟨P, h⟩ := exists_draws D
    obtain ⟨G, hG⟩ := exists_surgery_homeomorph D h
    exact ⟨P, G.trans F, by rw [← hG, Set.image_image]; rfl⟩
  · rintro ⟨P, F, rfl⟩
    obtain ⟨D, h, -⟩ := existsUnique_draws P
    obtain ⟨G, hG⟩ := exists_surgery_homeomorph D h
    exact ⟨D, G.symm.trans F, by rw [← hG, Set.image_image]; simp⟩

/-- **The orientation makes no difference**: the exchange of the layers is a homeomorphism that fixes
every point of the link and reverses the orientation, as it is a reflection in some chart. -/
theorem exists_reflection : ∃ (F : D.Space ≃ₜ D.Space) (ψ : (Fin 3 → ℝ) → D.Space),
    (∀ v p b, F (Quot.mk D.Glued (v, p, b)) = Quot.mk D.Glued (v, p, !b)) ∧
      (∀ x ∈ D.link, F x = x) ∧ Topology.IsOpenEmbedding ψ ∧
        ∀ a b c, F (ψ ![a, b, c]) = ψ ![-a, b, c] :=
  RefinedNotions.ShadowLink.exists_reflection D

open Metric in
/-- **The space is made of the blocks** of the source: `g` copies of the 3-sphere without four open
balls, where the boundary sphere at each end of an edge is glued to the one at the other end. -/
theorem exists_gluing : ∃ (β : Fin 4 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : Fin g × ↥(⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ → D.Space),
    (∀ i, Topology.IsEmbedding (β i)) ∧
    (Pairwise fun i j => Disjoint (Set.range (β i)) (Set.range (β j))) ∧
    Topology.IsQuotientMap q ∧
    (∀ e, Set.InjOn q {x | x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}} ∧
      q '' {x | x.1 = e.1 ∧ x.2.1 ∈ β e.2 '' {z | ‖z.1‖ = 1}} =
        q '' {x | x.1 = (D.partner e).1 ∧ x.2.1 ∈ β (D.partner e).2 '' {z | ‖z.1‖ = 1}}) ∧
    ∀ x y, q x = q y → x = y ∨ ∃ i, x.2.1 ∈ β i '' {z | ‖z.1‖ = 1} ∧
      y.1 = (D.partner (x.1, i)).1 ∧ y.2.1 ∈ β (D.partner (x.1, i)).2 '' {z | ‖z.1‖ = 1} :=
  Checks.ShadowLinkBlocks.exists_gluing D

/-- Four parallel edges without crossings give a link of six components. -/
theorem card_components_twoVertices : Nat.card (ConnectedComponents twoVertices.link) = 6 := by
  let f : twoVertices.Region → Fin 6 := Quot.lift Prod.snd (by
    rintro _ _ ⟨e, k, -, rfl, rfl⟩; rfl)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun j => ⟨twoVertices.regionAt 0 j, rfl⟩⟩
    have h0 : ∀ v j, twoVertices.regionAt v j = twoVertices.regionAt 0 j := fun v j => by
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · rfl
      · exact Quot.sound ⟨(1, (strandEnds j).1), (strandEnds j).2, by revert j; decide,
          by revert j; decide, by revert j; decide⟩
    rintro ⟨v, j⟩ ⟨w, k⟩ (rfl : j = k)
    exact (h0 v j).trans (h0 w j).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ twoVertices.regionComponent_bijective),
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

end General

/-! ### Small shadows -/

/-- A disc bounded by a knot, with twice the gleam `h`, gives the coloured Jones polynomial
`(-1)^a [a + 1]` of the unknot times a twist for each unit of gleam. -/
theorem stableStateSum_disc (h : ℤ) (a : ℕ) (u : ℂˣ) :
    ShadowSum.stableStateSum (fun (_ : Unit) (_ : Unit) => True) Empty.elim
      (Empty.elim : Empty → Fin 3 → Unit) (fun _ => 1) Empty.elim (fun _ => h) u (fun _ => a) =
      colorWeight (u ^ 4) a * LinkShadow.regionTwist u a h := by
  have hs : {s | ShadowSum.IsStableState (fun (_ : Unit) (_ : Unit) => True)
      (Empty.elim : Empty → Fin 3 → Unit) (fun _ => a) s} = {fun _ => a} := by
    ext s
    refine ⟨fun hs => funext fun Y => ?_, ?_⟩
    · obtain ⟨r, -, hb, -⟩ := hs.exists
      exact hb Y () trivial
    · rintro rfl
      refine Filter.eventually_atTop.2 ⟨a + 2, fun r hr => ⟨fun _ => ?_, fun _ _ _ => rfl,
        fun e => e.elim⟩⟩
      simp only [levelColors, mem_range]
      omega
  rw [ShadowSum.stableStateSum, hs, finsum_mem_singleton]
  simp [ShadowSum.stateWeight, finprod_unique, finprod_of_isEmpty]

/-- A gleam of one is one twist. -/
theorem regionTwist_two (u : ℂˣ) (a : ℕ) :
    LinkShadow.regionTwist u a 2 = (-1) ^ a * ((u : ℂ) ^ 2) ^ (a * (a + 2)) := by
  rw [LinkShadow.regionTwist, zpow_ofNat, mul_pow, ← pow_mul, mul_comm a 2, pow_mul, Complex.I_sq,
    ← pow_mul, ← pow_mul, mul_comm 2]

/-- In the shadow of two annuli, at a boundary circle each, and a disc that meet along a circle,
the disc takes each colour that fits between the annuli: `1 + [3] = [2]²`. -/
theorem stableStateSum_twoAnnuliDisc (u : ℂˣ) :
    ShadowSum.stableStateSum (fun (Y : Fin 3) (l : Fin 2) => (Y : ℕ) = l) Empty.elim
      (fun _ : Unit => id) ![0, 0, 1] (fun _ => 0) (fun _ => 0) u (fun _ => 1) =
      colorWeight (u ^ 4) 1 ^ 2 := by
  classical
  have hs : {s | ShadowSum.IsStableState (fun (Y : Fin 3) (l : Fin 2) => (Y : ℕ) = l)
      (fun _ : Unit => id) (fun _ => 1) s} = {![1, 1, 0], ![1, 1, 2]} := by
    ext s
    constructor
    · intro hs
      obtain ⟨r, -, hb, he⟩ := hs.exists
      have h0 : s 0 = 1 := hb 0 0 rfl
      have h1 : s 1 = 1 := hb 1 1 rfl
      obtain ⟨-, -, -, h3, h4, h5, ⟨n, hn⟩, -⟩ := he ()
      simp only [id_eq] at h3 hn
      have h2 : s 2 = 0 ∨ s 2 = 2 := by omega
      refine h2.imp ?_ ?_ <;> intro h2 <;> funext Y <;> fin_cases Y <;> assumption
    · intro hs
      refine Filter.eventually_atTop.2 ⟨4, fun r hr => ⟨?_, ?_, fun _ => ?_⟩⟩ <;>
        rcases hs with rfl | rfl
      all_goals first
        | (intro Y; fin_cases Y <;> simp [levelColors] <;> omega)
        | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [levelColors, Nat.even_iff] <;> omega)
  rw [ShadowSum.stableStateSum, hs, finsum_mem_pair fun h => absurd (congrFun h 2) (by decide)]
  simp [ShadowSum.stateWeight, finprod_eq_prod_of_fintype, Fin.prod_univ_three,
    colorWeight, balancedInt, LinkShadow.regionTwist, sum_range_succ]
  ring_nf
  simp [show Int.sign 2 = 1 from rfl]

/-! ### The invariant as a rational function -/

section Invariant

open FurtherTheory

variable {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link → ℕ)

/-- **The invariant is an element of `ℚ(q^{1/2})`**: one rational function with rational
coefficients has its values at all points. -/
theorem existsUnique_ratFunc : ∃! J : RatFunc ℚ,
    ∀ t : ℂ, coloredJonesInvariant D c t = J.eval (algebraMap ℚ ℂ) t := by
  obtain ⟨J, hJ⟩ := exists_coloredJonesInvariant_eq_eval D c
  exact ⟨J, fun t => congrFun hJ t, fun K hK =>
    ratFunc_eq_of_eval_eq fun t => (hK t).symm.trans (congrFun hJ t)⟩

/-- Unless a quantum integer in a denominator vanishes, the invariant is the state sum computed
weight by weight. -/
theorem coloredJonesInvariant_eq {M : ℕ} (hM : ∀ l, c l ≤ M) (t : ℂˣ)
    (h : balancedFactorial t (2 * M + 1) ≠ 0) :
    coloredJonesInvariant D c t = D.coloredJones c t :=
  coloredJonesInvariant_eq_coloredJones D c hM t.ne_zero (by rwa [Units.mk0_val])

/-- All but finitely many points are no roots of unity of a given order, and not `0`. -/
theorem eventually_pow_ne_one (N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ t : ℂ in Filter.cofinite, t ≠ 0 ∧ t ^ N ≠ 1 := by
  have hQ : (Polynomial.X * (Polynomial.X ^ N - 1) : Polynomial ℚ) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) 1)
  filter_upwards [eventually_eval₂_ne_zero hQ] with t ht
  simpa [Polynomial.eval₂_mul, sub_eq_zero] using ht

/-- All colours zero: the invariant is `1` at every point. -/
theorem coloredJonesInvariant_zero : coloredJonesInvariant D (fun _ => 0) = fun _ => 1 := by
  simpa using! toMeromorphicNFOn_eq_div (f := D.coloredJones fun _ => 0) (P := fun _ => 1)
    (Q := fun _ => 1) (fun _ => analyticAt_const) (fun _ => analyticAt_const) (by simp) (by
      filter_upwards [eventually_pow_ne_one 1 one_ne_zero] with t ht
      rw [coloredJones_zero D ht.1, div_one])

/-- All colours `1`: the invariant is `0`. -/
theorem coloredJonesInvariant_odd : coloredJonesInvariant D (fun _ => 1) = fun _ => 0 := by
  funext t
  refine coloredJonesInvariant_eq_of_tendsto D _ ?_
  simp only [funext (coloredJones_odd D)]
  exact tendsto_const_nhds

/-- With the colours `0, 2, 4` on `oneVertex` the invariant is `[3]⁻¹`, at every point. -/
theorem coloredJonesInvariant_colour :
    coloredJonesInvariant oneVertex colour = fun t => t ^ 2 / (t ^ 4 + t ^ 2 + 1) := by
  refine toMeromorphicNFOn_eq_div (f := oneVertex.coloredJones colour) (by fun_prop) (by fun_prop)
    (fun z hz h0 => ?_) ?_
  · simp [pow_eq_zero_iff (two_ne_zero) |>.1 h0] at hz
  · filter_upwards [eventually_pow_ne_one 120 (by norm_num)] with t ⟨h0, h1⟩
    have hk : ∀ k, k ∣ 120 → t ^ k - 1 ≠ 0 := fun k hk h => by
      obtain ⟨m, hm⟩ := hk
      exact h1 (by rw [hm, pow_mul, sub_eq_zero.1 h, one_pow])
    have h2 := hk 2 (by norm_num); have h4 := hk 4 (by norm_num); have h6 := hk 6 (by norm_num)
    have h8 := hk 8 (by norm_num); have h10 := hk 10 (by norm_num)
    rw [coloredJones_colour_quotient h0 (fun h => h2 (by field_simp at h; linear_combination h))
      (fun h => h6 (by field_simp at h; linear_combination h))
      (fun h => h10 (by field_simp at h; linear_combination h))
      (fun h => h4 (by field_simp at h; linear_combination (t ^ 2 - 1) * h))
      (fun h => h8 (by field_simp at h; linear_combination (t ^ 4 - 1) * h))]
    have e : t ^ 4 + t ^ 2 + 1 ≠ 0 := fun h => h6 (by linear_combination (t ^ 2 - 1) * h)
    rw [div_eq_div_iff (fun h => h6 (by field_simp at h; linear_combination h)) e]
    field_simp
    ring

/-- At `t = i`, where `[2] = 0`, the weights of the colours `0, 2, 4` computed one by one give the
default `0`. -/
theorem coloredJones_colour_I : oneVertex.coloredJones colour Complex.I = 0 := by
  by_cases hc : ∀ v, IsAdmissibleSpinTuple fun j => (colour (oneVertex.strand v j) : ℚ) / 2
  · have h2 : balancedFactorial (Units.mk0 Complex.I Complex.I_ne_zero) 2 = 0 := by
      simp [balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
        Units.val_zpow_eq_zpow_val]
    rw [oneVertex.coloredJones_eq Complex.I_ne_zero hc]
    simp [colour_strand, tetrahedralCoefficient, h2]
  · exact oneVertex.coloredJones_eq_zero _ hc

/-- **A removable singularity**: there the invariant is `[3]⁻¹ = -1`. -/
theorem coloredJonesInvariant_colour_I : coloredJonesInvariant oneVertex colour Complex.I = -1 := by
  simp [coloredJonesInvariant_colour, show Complex.I ^ 4 = 1 from Complex.I_pow_four]

/-- All colours `2` on `oneVertex`: the invariant at every point. -/
theorem coloredJonesInvariant_two : coloredJonesInvariant oneVertex (fun _ => 2) = fun t =>
    t ^ 2 * (t ^ 4 - t ^ 2 + 1) / ((t ^ 4 + t ^ 2 + 1) * (t ^ 4 + 1)) := by
  refine toMeromorphicNFOn_eq_div (f := oneVertex.coloredJones fun _ => 2) (by fun_prop)
    (by fun_prop) (fun z hz h0 => ?_) ?_
  · rcases mul_eq_zero.1 h0 with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.1 h] at hz
    · rcases mul_eq_zero.1 hz with h' | h'
      · have : z ^ 2 = 0 := by linear_combination (h' - h) / 2
        simp [pow_eq_zero_iff two_ne_zero |>.1 this] at h'
      · have : z ^ 2 = 0 := by linear_combination h' - h
        simp [pow_eq_zero_iff two_ne_zero |>.1 this] at h'
  · filter_upwards [eventually_pow_ne_one 24 (by norm_num)] with t ⟨h0, h1⟩
    have hk : ∀ k, k ∣ 24 → t ^ k - 1 ≠ 0 := fun k hk h => by
      obtain ⟨m, hm⟩ := hk
      exact h1 (by rw [hm, pow_mul, sub_eq_zero.1 h, one_pow])
    have h4 := hk 4 (by norm_num); have h6 := hk 6 (by norm_num); have h8 := hk 8 (by norm_num)
    have a2 : t ^ 2 + 1 ≠ 0 := fun h => h4 (by linear_combination (t ^ 2 - 1) * h)
    have a3 : t ^ 4 + t ^ 2 + 1 ≠ 0 := fun h => h6 (by linear_combination (t ^ 2 - 1) * h)
    have a4 : t ^ 4 + 1 ≠ 0 := fun h => h8 (by linear_combination (t ^ 4 - 1) * h)
    rw [coloredJones_two h0 fun h => a2 (by field_simp at h; linear_combination h),
      show t + t⁻¹ = (t ^ 2 + 1) / t by field_simp,
      show t ^ 2 + 1 + (t ^ 2)⁻¹ = (t ^ 4 + t ^ 2 + 1) / t ^ 2 by field_simp,
      show t ^ 3 + t + t⁻¹ + (t ^ 3)⁻¹ = (t ^ 2 + 1) * (t ^ 4 + 1) / t ^ 3 by field_simp; ring]
    field_simp
    ring

/-- At `q^{1/2} = e^{πi/3}` the invariant of the colour `(3 - 1)/2` has order `1 - k = -1`, as `N`
is a connected sum of `k = 2` copies of `S² × S¹`. -/
theorem meromorphicOrderAt_coloredJonesInvariant_two :
    meromorphicOrderAt (coloredJonesInvariant oneVertex fun _ => 2) (halfRoot 3) = (-1 : ℤ) := by
  set z := halfRoot 3 with hz
  have h3 : z ^ 3 = -1 := by
    rw [hz, halfRoot_pow]
    rw [show ((((3 : ℕ) : ℝ) * (Real.pi / (3 : ℕ)) : ℝ) : ℂ) = Real.pi by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h1 : z + 1 ≠ 0 := fun h => by
    have := halfRoot_sub_inv_ne_zero (n := 3) (by norm_num)
    rw [← hz, eq_neg_of_add_eq_zero_left h] at this
    norm_num at this
  have h2 : z ^ 2 - z + 1 = 0 :=
    (mul_eq_zero.1 (by linear_combination h3 : (z + 1) * (z ^ 2 - z + 1) = 0)).resolve_left h1
  have hz0 : z ≠ 0 := halfRoot_ne_zero 3
  have hz1 : 1 - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at h2
    norm_num at h2
  let g : ℂ → ℂ := fun t => t ^ 2 * (t ^ 4 - t ^ 2 + 1) /
    ((t ^ 2 + t + 1) * (t + z - 1) * (t ^ 4 + 1))
  have hden : (z ^ 2 + z + 1) * (z + z - 1) * (z ^ 4 + 1) ≠ 0 := by
    have e : (z ^ 2 + z + 1) * (z + z - 1) * (z ^ 4 + 1) = 2 * z * (2 * z - 1) * (1 - z) := by
      linear_combination (2 * z - 1) * (z ^ 4 + 1) * h2 + 2 * z * (2 * z - 1) * z * h3
    have e1 : 2 * z - 1 ≠ 0 := fun h => by
      rw [show z = 1 / 2 by linear_combination h / 2] at h2
      norm_num at h2
    rw [e]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) e1) hz1
  have hg : AnalyticAt ℂ g z := by
    refine AnalyticAt.div (by fun_prop) (by fun_prop) hden
  rw [coloredJonesInvariant_two, meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨g, hg, div_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) ?_) hden, ?_⟩
  · rw [show z ^ 4 - z ^ 2 + 1 = 2 * (1 - z) by linear_combination z * h3 - h2]
    exact mul_ne_zero two_ne_zero hz1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t - z ≠ 0 := sub_ne_zero.2 ht
    rw [show t ^ 4 + t ^ 2 + 1 = (t - z) * ((t ^ 2 + t + 1) * (t + z - 1)) by
      linear_combination (t ^ 2 + t + 1) * h2, mul_assoc (t - z), zpow_neg_one, smul_eq_mul]
    simp only [g]
    field_simp

/-- The colours `0, 1, 0` on `oneVertex`: the invariant is `-[2]⁻¹`, with a pole at `t = i`. -/
theorem coloredJonesInvariant_oddColour :
    coloredJonesInvariant oneVertex oddColour = fun t => -t / (t ^ 2 + 1) := by
  refine toMeromorphicNFOn_eq_div (f := oneVertex.coloredJones oddColour) (by fun_prop)
    (by fun_prop) (fun z hz h0 => ?_) ?_
  · simp [neg_eq_zero.1 h0] at hz
  · filter_upwards [eventually_pow_ne_one 1 one_ne_zero] with t ht
    rw [coloredJones_oddColour ht.1, show t + t⁻¹ = (t ^ 2 + 1) / t by field_simp [ht.1], inv_div,
      neg_div]

/-- For `t > 0` no quantum integer vanishes. -/
theorem balancedFactorial_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    balancedFactorial (Units.mk0 (x : ℂ) (by exact_mod_cast hx.ne')) n ≠ 0 := by
  obtain ⟨r, hr, e⟩ := isPos_balancedFactorial hx _ (Units.val_mk0 _) n
  rw [e]
  exact_mod_cast hr.ne'

/-- The colours of a link are bounded. -/
theorem exists_colour_le : ∃ M, ∀ l, c l ≤ M := by
  have := finite_components D
  obtain ⟨M, hM⟩ := (Set.finite_range c).bddAbove
  exact ⟨M, fun l => hM (Set.mem_range_self l)⟩

/-- **Proposition 4.1 of the source** for the invariant: at `q^{1/2} = x > 0` it is the product over
the vertices of the `6j`-symbols of the colours. -/
theorem coloredJonesInvariant_eq_prod_racahFunction {x : ℝ} (hx : 0 < x) :
    coloredJonesInvariant D c x = ∏ v, racahFunction (fun j => (c (D.strand v j) : ℚ) / 2) x := by
  obtain ⟨M, hM⟩ := exists_colour_le D c
  rw [coloredJonesInvariant_eq_coloredJones D c hM (by exact_mod_cast hx.ne')
    (balancedFactorial_ne_zero_of_pos hx _), coloredJones_eq_prod_racahFunction D c hx]

/-- **The state sums of all large levels are the values of the invariant** at
`q^{1/2} = e^{πi/r}`. -/
theorem eventually_levelStateSum_eq_coloredJonesInvariant : ∀ᶠ r : ℕ in Filter.atTop,
    levelStateSum D r c = coloredJonesInvariant D c (Complex.exp (Real.pi * Complex.I / r)) := by
  obtain ⟨M, hM⟩ := exists_colour_le D c
  filter_upwards [eventually_levelStateSum_eq D c, Filter.eventually_gt_atTop (2 * M + 2)]
    with r h hr
  rw [h, coloredJonesInvariant_eq_coloredJones D c hM (Complex.exp_ne_zero _)]
  refine (QuantumGroup.balancedFactorial_mk0_eq (QuantumGroup.halfRoot_ne_zero r)
    (QuantumGroup.halfRoot_sub_inv_ne_zero (by omega)) _).trans_ne (prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero ?_ (QuantumGroup.halfRoot_sub_inv_ne_zero (by omega)))
  rw [QuantumGroup.halfRoot_pow_sub_inv]
  rw [mem_range] at hi
  refine mul_ne_zero (by simp) ?_
  exact_mod_cast (QuantumGroup.sin_pi_div_nat_pos i.succ_pos (by omega)).ne'

open SimplePolyhedron in
/-- **The invariant is that of a shadow**: the link bounds a simple polyhedron, a spine of a
4-manifold with boundary `N`, with one vertex for each vertex of the graph and one region for each
component of the link.  For the gleams `0` its state sums of large level are the values of the
invariant. -/
theorem exists_linkShadow : ∃ S : LinkShadow D.Space D.link,
    (pointsOf S.P .vertex).ncard = g ∧
    (∃ ρ : ConnectedComponents D.link ≃ SimplePolyhedron.Region S.P, ∀ (n : D.link) (x : S.P),
      (S.boundaryEquiv n : S.W) = x →
        ∀ e : OpenPartialHomeomorph S.P LocalModel.boundaryPlane.carrier, IsChartAt e x →
          ∀ Y, IsRegionNear e (wing 0) Y ↔ Y = ρ (ConnectedComponents.mk n)) ∧
    ∀ c : ConnectedComponents D.link → ℕ,
      ∀ᶠ r : ℕ in Filter.atTop, S.gleamedStateSum (fun _ => 0) c r =
        coloredJonesInvariant D c (Complex.exp (Real.pi * Complex.I / r)) :=
  ⟨D.shadow, (Nat.card_congr D.vertexEquiv).symm.trans (Nat.card_fin g), ⟨D.regionEquiv,
    fun n x hx e he => D.isRegionNear_shadow_iff hx he⟩, fun c =>
    (eventually_levelStateSum_eq_coloredJonesInvariant D c).mono fun r hr =>
      (D.gleamedStateSum_shadow c r).trans hr⟩

/-- Another framing changes the gleams, and the invariant by the twists of the colours. -/
theorem stableStateSum_framing_invariant (u : ℂˣ) (hu : ∀ n, balancedFactorial (u ^ 4) n ≠ 0)
    (h : D.Region → ℤ) :
    ShadowSum.stableStateSum D.Adjoins D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1) h u
      c = coloredJonesInvariant D c ((u : ℂ) ^ 4) *
        ∏ᶠ Y, LinkShadow.regionTwist u (c (D.regionComponent Y)) (h Y) := by
  obtain ⟨M, hM⟩ := exists_colour_le D c
  rw [stableStateSum_framing, ← Units.val_pow_eq_pow_val, coloredJonesInvariant_eq D c hM _ (hu _)]

/-- Off the unit circle no quantum factorial vanishes. -/
theorem balancedFactorial_ne_zero_of_one_lt_norm {t : ℂ} (ht : 1 < ‖t‖) (h0 : t ≠ 0) (k : ℕ) :
    balancedFactorial (Units.mk0 t h0) k ≠ 0 := by
  have hne : ∀ i : ℕ, t ^ (i + 1) - (t ^ (i + 1))⁻¹ ≠ 0 := fun i h => by
    have h2 : t ^ (2 * (i + 1)) = 1 := by
      rw [two_mul, pow_add]
      nth_rewrite 2 [sub_eq_zero.1 h]
      exact mul_inv_cancel₀ (pow_ne_zero _ h0)
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (one_lt_pow₀ ht (by omega)).ne' this
  have h1 : t - t⁻¹ ≠ 0 := by simpa using hne 0
  rw [balancedFactorial_mk0_eq h0 h1, prod_ne_zero_iff]
  exact fun i _ => div_ne_zero (hne i) h1

open Filter Topology in
/-- **The evaluation of the invariant is the product of those of the symbols**: in absolute value,
and for all colours. -/
theorem norm_coloredJonesEval_eq_prod (n : ℕ) : ‖D.coloredJonesEval n c‖ =
    ∏ v, sixJLeadingAbs n fun j => (c (D.strand v j) : ℚ) / 2 := by
  rw [FurtherTheory.norm_coloredJonesEval, coloredJonesLeadingAbs]
  set b : Fin g → Fin 6 → ℚ := fun v j => (c (D.strand v j) : ℚ) / 2
  by_cases hc : ∀ v, IsAdmissibleSpinTuple (b v)
  swap
  · obtain ⟨v, hv⟩ := not_forall.1 hc
    have h0 : sixJLeadingAbs n (b v) = 0 := by
      simp [sixJLeadingAbs, racahFunction, hv]
    rw [prod_eq_zero (mem_univ v) h0]
    simp [fun t => D.coloredJones_eq_zero t hc]
  have hf : MeromorphicAt (D.coloredJones c) (halfRoot n) := by
    obtain ⟨J, hJ⟩ := FurtherTheory.isRationalExpr_coloredJones D c
    exact (MeromorphicAt.meromorphicAt_congr (hJ.filter_mono (nhdsNE_le_cofinite _))).2
      (FurtherTheory.meromorphicNFAt_eval J _).meromorphicAt
  have hR : ∀ v, MeromorphicAt (fun t => racahFunction (b v) t ^ 2) (halfRoot n) := fun v => by
    have hT := fun i j k => meromorphicAt_triangleSqFunction (b v i) (b v j) (b v k)
      (x := halfRoot n)
    refine ((MeromorphicAt.const ((Complex.I ^ (-⌊2 * (b v 0 + b v 1 + b v 2 + b v 3 + b v 4 +
      b v 5)⌋)) ^ 2) _).fun_mul (((meromorphicAt_racahSumFunction (b v)).fun_pow 2).fun_mul
        ((((hT 0 1 2).fun_mul (hT 0 4 5)).fun_mul (hT 3 1 5)).fun_mul (hT 3 4 2)))).congr ?_
    filter_upwards [nhdsNE_le_cofinite _ ((Set.toFinite {0}).compl_mem_cofinite)] with t ht
    exact (racahFunction_sq (hc v) ht).symm
  have hsq : (fun t => D.coloredJones c t ^ 2) =ᶠ[𝓝[≠] halfRoot n]
      fun t => ∏ v, racahFunction (b v) t ^ 2 := by
    refine (MeromorphicAt.frequently_eq_iff_eventuallyEq (hf.fun_pow 2)
      (MeromorphicAt.fun_prod fun v _ => hR v)).1 ?_
    have hn : ‖halfRoot n‖ = 1 := by
      rw [halfRoot, show (Real.pi * Complex.I / n : ℂ) = ((Real.pi / n : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have ht : Tendsto (fun r : ℝ => (r : ℂ) * halfRoot n) (𝓝[>] 1) (𝓝[≠] halfRoot n) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left)
      · filter_upwards [self_mem_nhdsWithin] with r hr h
        have := congrArg norm h
        rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_pos.trans hr)] at this
        exact (ne_of_gt hr) this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    set t := (r : ℂ) * halfRoot n
    have hnorm : 1 < ‖t‖ := by
      rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_pos.trans hr)]
      exact hr
    have h0 : t ≠ 0 := norm_pos_iff.1 (one_pos.trans hnorm)
    have := coloredJones_sq D c (Units.mk0 t h0) hc
      (balancedFactorial_ne_zero_of_one_lt_norm hnorm h0)
    rw [Units.val_mk0] at this
    rw [this]
    exact prod_congr rfl fun v _ => by rw [racahFunction_eq_spinSixJSymbol (hc v) h0]
  have h := meromorphicTrailingCoeffAt_congr_nhdsNE (hsq.comp_tendsto (tendsto_sqrtNearRoot n))
  simp only [Function.comp_def] at h
  rw [(meromorphicAt_comp_sqrtNearRoot hf).meromorphicTrailingCoeffAt_fun_pow,
    meromorphicTrailingCoeffAt_fun_prod fun v _ => meromorphicAt_comp_sqrtNearRoot (hR v)] at h
  refine (pow_left_inj₀ (norm_nonneg _) (prod_nonneg fun v _ => Real.sqrt_nonneg _) two_ne_zero).1 ?_
  rw [← norm_pow, h, norm_prod, ← prod_pow]
  exact prod_congr rfl fun v _ => (Real.sq_sqrt (norm_nonneg _)).symm

end Invariant

end FundamentalShadowLink.Sanity

end
