import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningFrame
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningLayouts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Mathlib.Data.Finset.Sort

/-!
# The places of the pieces of states in a frame

The ends of the edges at a vertex are listed by their exits, and each end has a layer of its own
in the band, higher for later exits. In these layers lie the squares on the ends, which the cube
of the vertex and the cube across the edge see alike.

## Main definitions

* `Canon.Skein.GraphModel.SpanningFrame.ends`, `slot`: the order of the ends and their layers.
* `Canon.Skein.GraphModel.SpanningFrame.legShape`: the places in the cube of a vertex.
* `Canon.Skein.GraphModel.SpanningFrame.midShape`: the places in the cube across an edge.
* `Canon.Skein.GraphModel.SpanningFrame.IsMidHybrid`: a graph in which some middles are replaced.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel.SpanningFrame

open RibbonTangle (Space)
open CategoryTheory MonoidalCategory

universe u v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  (F : Γ.SpanningFrame)

/-- The exits at one vertex are different. -/
lemma exit_injOn (v : Γ.Vertex) :
    Function.Injective fun h : {h // Γ.endPoint h = v} => F.exit h.1 :=
  fun h h' (e : F.exit h.1 = F.exit h'.1) => Subtype.ext <| by
    by_contra hne
    have := F.exit_sep h.1 h'.1 hne (h.2.trans h'.2.symm)
    rw [e, sub_self, abs_zero] at this
    linarith [F.size_pos]

/-- The ends of the edges at a vertex, by their exits. -/
def ends (v : Γ.Vertex) : List (Γ.Edge × Bool) :=
  letI : LinearOrder {h // Γ.endPoint h = v} := LinearOrder.lift' _ (F.exit_injOn v)
  open scoped Classical in
  ((Finset.univ : Finset {h // Γ.endPoint h = v}).sort (· ≤ ·)).map Subtype.val

/-- The ends at a vertex are all there, once each. -/
theorem ends_spec (v : Γ.Vertex) :
    (F.ends v).Nodup ∧ ∀ h, h ∈ F.ends v ↔ Γ.endPoint h = v := by
  classical
  let : LinearOrder {h // Γ.endPoint h = v} := LinearOrder.lift' _ (F.exit_injOn v)
  refine ⟨(Finset.sort_nodup _ _).map Subtype.val_injective, fun h => ?_⟩
  simp [ends]

/-- The ends at a vertex are in the order of their exits. -/
theorem exit_strictMono (v : Γ.Vertex) :
    StrictMono fun i : Fin (F.ends v).length => F.exit ((F.ends v).get i) := by
  classical
  let : LinearOrder {h // Γ.endPoint h = v} := LinearOrder.lift' _ (F.exit_injOn v)
  have h : ((F.ends v).map F.exit).Pairwise (· < ·) := by
    rw [ends, List.map_map, List.pairwise_map]
    exact (Finset.sortedLT_sort (Finset.univ : Finset {h // Γ.endPoint h = v})).pairwise
  intro i j hij
  exact List.pairwise_iff_get.1 (List.pairwise_map.1 h) i j hij

/-- An end of a list at a vertex ends there. -/
lemma endPoint_get (v : Γ.Vertex) (i : Fin (F.ends v).length) :
    Γ.endPoint ((F.ends v).get i) = v :=
  ((F.ends_spec v).2 _).1 (List.get_mem _ _)

/-! ### The layers -/

/-- The key by which the ends of all edges are ordered. -/
def key (h : Γ.Edge × Bool) : ℝ ×ₗ ℕ :=
  toLex (F.exit h, (Fintype.equivFin (Γ.Edge × Bool) h : ℕ))

/-- The layer of an end. -/
def slot (h : Γ.Edge × Bool) : ℕ :=
  open scoped Classical in (Finset.univ.filter fun h' => F.key h' < F.key h).card

/-- The number of layers. -/
def numSlots (_ : Γ.SpanningFrame) : ℕ := Fintype.card (Γ.Edge × Bool)

/-- A later end has a higher layer. -/
lemma slot_lt_slot {h h' : Γ.Edge × Bool} (hk : F.key h < F.key h') : F.slot h < F.slot h' := by
  classical
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans hk
  · exact lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ h, hk⟩))).2

/-- Different ends have different layers. -/
lemma slot_injective : Function.Injective F.slot := fun h h' e => by
  rcases lt_trichotomy (F.key h) (F.key h') with hk | hk | hk
  · exact absurd e (F.slot_lt_slot hk).ne
  · exact (Fintype.equivFin _).injective (Fin.ext (congrArg (fun x => (ofLex x).2) hk))
  · exact absurd e (F.slot_lt_slot hk).ne'

/-- The layers of the ends at a vertex rise with their exits. -/
lemma slot_strictMono (v : Γ.Vertex) :
    StrictMono fun i : Fin (F.ends v).length => F.slot ((F.ends v).get i) := fun _ _ hij =>
  F.slot_lt_slot (Prod.Lex.toLex_lt_toLex.2 (.inl (F.exit_strictMono v hij)))

/-- The layers are fewer than the ends. -/
lemma slot_lt (h : Γ.Edge × Bool) : F.slot h < F.numSlots := by
  classical
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub =>
    lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_univ h))).2⟩

/-- The depth of one layer. -/
def layer : ℝ := F.band / (F.numSlots + 1)

/-- The layers are deep. -/
lemma layer_pos : 0 < F.layer := div_pos F.band_pos (by positivity)

/-- The height above the exits of the lower side of the square on an end. -/
def bandBottom (h : Γ.Edge × Bool) : ℝ := F.layer * (F.slot h + 1 / 3)

/-- The height of the squares on the ends. -/
def bandHeight : ℝ := F.layer / 3

/-- The squares on the ends lie in their layers, in the band. -/
lemma band_bounds (h : Γ.Edge × Bool) :
    0 < F.bandBottom h ∧ F.bandBottom h + F.bandHeight < F.band - F.layer / 4 := by
  have hl := F.layer_pos
  have hs : (F.slot h : ℝ) + 1 ≤ F.numSlots := by exact_mod_cast F.slot_lt h
  have hb : F.layer * (F.numSlots + 1) = F.band := div_mul_cancel₀ _ (by positivity)
  refine ⟨by unfold bandBottom; positivity, ?_⟩
  unfold bandBottom bandHeight
  nlinarith [mul_le_mul_of_nonneg_left hs hl.le]

/-- A square in a higher layer lies higher. -/
lemma bandBottom_lt {h h' : Γ.Edge × Bool} (hs : F.slot h < F.slot h') :
    F.bandBottom h + F.bandHeight < F.bandBottom h' := by
  have hl := F.layer_pos
  have : (F.slot h : ℝ) + 1 ≤ F.slot h' := by exact_mod_cast hs
  unfold bandBottom bandHeight
  nlinarith [mul_le_mul_of_nonneg_left this hl.le]

/-- Half the width of the squares on the ends. -/
def bandWidth : ℝ := F.size / 2

/-- The places in the cube of a vertex: a square at each exit, each in its layer, and a coupon
over them. -/
def legShape (v : Γ.Vertex) : LegShape (F.ends v).length where
  place i := F.exit ((F.ends v).get i)
  halfWidth _ := F.bandWidth
  bottom i := -1 + F.bandBottom ((F.ends v).get i)
  height _ := F.bandHeight
  level i := if h : 0 < i ∧ i ≤ (F.ends v).length then
      -1 + F.layer * (F.slot ((F.ends v).get ⟨i - 1, by omega⟩) + 5 / 6)
    else -1
  level_zero := dif_neg (by simp)
  level_le := by
    split_ifs with h
    · have hl := F.layer_pos
      obtain ⟨-, h2⟩ := F.band_bounds ((F.ends v).get ⟨(F.ends v).length - 1, by omega⟩)
      unfold bandBottom bandHeight at h2
      nlinarith [F.band_lt_size, F.size_le]
    · norm_num
  mem_level i := by
    have hl := F.layer_pos
    refine ⟨?_, ?_⟩
    · split_ifs with h
      · have hs : F.slot ((F.ends v).get ⟨(i : ℕ) - 1, by omega⟩) < F.slot ((F.ends v).get i) :=
          F.slot_strictMono v (Fin.lt_def.2 (Nat.sub_lt h.1 one_pos))
        have : (F.slot ((F.ends v).get ⟨(i : ℕ) - 1, by omega⟩) : ℝ) + 1 ≤
            F.slot ((F.ends v).get i) := by exact_mod_cast hs
        unfold bandBottom
        nlinarith [mul_le_mul_of_nonneg_left this hl.le]
      · linarith [(F.band_bounds ((F.ends v).get i)).1]
    · rw [dif_pos ⟨Nat.succ_pos _, i.2⟩]
      simp only [Nat.add_sub_cancel, Fin.eta, bandBottom, bandHeight]
      linarith
  halfWidth_pos _ := half_pos F.size_pos
  height_pos _ := div_pos F.layer_pos (by norm_num)
  mem i := by
    have := F.exit_mem ((F.ends v).get i)
    have := abs_le.1 (le_refl |F.exit ((F.ends v).get i)|)
    unfold bandWidth
    constructor <;> linarith [F.size_pos]
  sep i j hij := by
    have h := F.exit_strictMono v hij
    have hne : (F.ends v).get i ≠ (F.ends v).get j := fun e => absurd (congrArg F.exit e) h.ne
    have := F.exit_sep _ _ hne ((F.endPoint_get v i).trans (F.endPoint_get v j).symm)
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at this
    unfold bandWidth
    linarith [F.size_pos]

/-- The places in the cube across an edge: a coupon in the middle, a square near each exit, the one
of the true end on the left, and above them strands fanning out to places near the exits. -/
def midShape (e : Γ.Edge) {m n : ℕ} (pl : Fin m → ℝ) (pr : Fin n → ℝ) (hl : StrictMono pl)
    (hr : StrictMono pr) (hl' : ∀ i, |pl i - F.top (e, true)| < F.size)
    (hr' : ∀ i, |pr i - F.top (e, false)| < F.size) : BranchShape m n where
  leftPlace := pl
  rightPlace := pr
  wall := (F.top (e, true) + F.top (e, false)) / 2
  centre k := F.top (e, !k)
  halfWidth _ := F.bandWidth
  bottom k := 1 - F.band + F.bandBottom (e, !k)
  height _ := F.bandHeight
  rampEnd := 1 - F.layer / 4
  leftPlace_strictMono := hl
  rightPlace_strictMono := hr
  leftPlace_mem i := by
    have := abs_lt.1 (hl' i)
    have := abs_le.1 (le_refl |F.top (e, true)|)
    constructor <;> linarith [F.top_mem (e, true), F.top_sep e, F.size_pos]
  rightPlace_mem i := by
    have := abs_lt.1 (hr' i)
    have := abs_le.1 (le_refl |F.top (e, false)|)
    constructor <;> linarith [F.top_mem (e, false), F.top_sep e, F.size_pos]
  wall_mem := by
    have := abs_le.1 (le_refl |F.top (e, true)|)
    have := abs_le.1 (le_refl |F.top (e, false)|)
    constructor <;> linarith [F.top_mem (e, true), F.top_mem (e, false), F.size_pos]
  left_mem := by
    have := abs_le.1 (le_refl |F.top (e, true)|)
    simp only [Bool.not_false, bandWidth]
    constructor <;> linarith [F.top_mem (e, true), F.top_sep e, F.size_pos]
  right_mem := by
    have := abs_le.1 (le_refl |F.top (e, false)|)
    simp only [Bool.not_true, bandWidth]
    constructor <;> linarith [F.top_mem (e, false), F.top_sep e, F.size_pos]
  halfWidth_pos _ := half_pos F.size_pos
  height_pos _ := div_pos F.layer_pos (by norm_num)
  bottom_pos k := by linarith [(F.band_bounds (e, !k)).1, F.band_lt_size, F.size_le]
  top_lt k := by linarith [(F.band_bounds (e, !k)).2]
  rampEnd_le := by linarith [F.layer_pos]

/-- Which square of the cube across an edge is higher: the right one if the flag is set. -/
def midOrder (e : Γ.Edge) : Bool := decide (F.slot (e, true) < F.slot (e, false))

/-- The lower square of the cube across an edge lies below the higher one. -/
lemma midOrder_spec (e : Γ.Edge) {m n : ℕ} (pl : Fin m → ℝ) (pr : Fin n → ℝ) (hl : StrictMono pl)
    (hr : StrictMono pr) (hl' : ∀ i, |pl i - F.top (e, true)| < F.size)
    (hr' : ∀ i, |pr i - F.top (e, false)| < F.size) :
    (F.midShape e pl pr hl hr hl' hr').bottom (!F.midOrder e) +
        (F.midShape e pl pr hl hr hl' hr').height (!F.midOrder e) <
      (F.midShape e pl pr hl hr hl' hr').bottom (F.midOrder e) := by
  simp only [midShape, Bool.not_not]
  rcases Nat.lt_or_gt_of_ne (F.slot_injective.ne (show (e, true) ≠ (e, false) by simp)) with h | h
  · simp only [midOrder, h, decide_true, Bool.not_true]
    linarith [F.bandBottom_lt h]
  · simp only [midOrder, h.not_gt, decide_false, Bool.not_false]
    linarith [F.bandBottom_lt h]

/-! ### Graphs in which some middles are replaced -/

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] {R : Type w} [CommRing R] [Linear R V]
  (C : SkeinColours V R)

/-- Outside the cubes across the edges in `done` the graph `H` is as `T`, and each of these cubes
shows a turn up through a colour of the level `N` followed by a coupon at either exit and strands
fanning out to the top face. -/
structure IsMidHybrid (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
    (done : Finset Γ.Edge) (N : ℕ) (H : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    Prop where
  image_subset : H.1.image ⊆ Γ.regionOpens
  restrict_compl : (RibbonPicture.ofGraph H.1).restrict (⋃ e ∈ done, F.mid e '' closedBox)ᶜ =
    (RibbonPicture.ofGraph T.1).restrict (⋃ e ∈ done, F.mid e '' closedBox)ᶜ
  restrict_mid : ∀ e ∈ done, ∃ a ∈ C.colours N, ∃ (l r : List (TangleEnd V)) (pl : Fin l.length → ℝ)
    (pr : Fin r.length → ℝ) (hl : StrictMono pl) (hr : StrictMono pr)
    (hl' : ∀ i, |pl i - F.top (e, true)| < F.size) (hr' : ∀ i, |pr i - F.top (e, false)| < F.size)
    (f : CouponColour V [(C.obj a, true)] l) (g : CouponColour V [(C.obj a, false)] r),
    (RibbonPicture.ofGraph H.1).restrict (F.mid e '' closedBox) =
      ((stepPicture ((F.midShape e pl pr hl hr hl' hr').strand F.unit_pos (C.obj a, true)
          (C.obj a, false)) ((F.midShape e pl pr hl hr hl' hr').square (C.bendUp a) f g)).restrict
        closedBox).map (F.mid e)

end Canon.Skein.GraphModel.SpanningFrame
