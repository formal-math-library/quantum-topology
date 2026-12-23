import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses
import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Homotopy.Equiv

/-!
# Discs joined by bands

A space made of finitely many disjoint compact contractible pieces, the discs, joined by finitely
many disjoint squares, the bands, each glued to discs along two opposite sides, is path connected
when the graph of discs and bands is, and its abelianised fundamental group is then free of rank
`#bands + 1 - #discs`.

The proof uses the open cover by the discs, widened along the ends of the bands, and the open
bands: the number of times a path runs along each band is a homomorphism onto the cycles of the
graph, and a loop is determined by it.

## Main results

* `Canon.IsDiscsAndBands.pathConnectedSpace`
* `Canon.IsDiscsAndBands.abelianizedFundamentalGroup`
-/

noncomputable section

open Set Function
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → pathClass

namespace Canon

/-- The square that parametrises a band between two discs; its second coordinate runs along the
band. -/
def discBandSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The value of the second coordinate at the chosen end of a band. -/
def bandEnd (b : Bool) : ℝ := if b then 1 else -1

/-- The cycles of a connected graph: the kernel of a map to the functions on the vertices whose
values have sum zero and span all differences of vertices. -/
private lemma finrank_ker_of_connected {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (d : (E → ℤ) →ₗ[ℤ] V → ℤ) (v₀ : V)
    (hsum : ∀ e, ∑ v, d (Pi.single e 1) v = 0)
    (hconn : ∀ v, Pi.single v 1 - Pi.single v₀ 1 ∈ LinearMap.range d) :
    Module.finrank ℤ (LinearMap.ker d) = Nat.card E + 1 - Nat.card V := by
  let ε : (V → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ fun _ => 1
  have hrange : LinearMap.range d = LinearMap.ker ε := by
    refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨f, rfl⟩
      show (ε.comp d) f = 0
      suffices ε.comp d = 0 by rw [this]; rfl
      refine (Pi.basisFun ℤ E).ext fun e => ?_
      simpa [ε, Fintype.linearCombination_apply] using hsum e
    · have hg0 : ∑ v, g v = 0 := by simpa [ε, Fintype.linearCombination_apply] using hg
      have hgs : g = ∑ v, g v • (Pi.single v (1 : ℤ) - Pi.single v₀ 1 : V → ℤ) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hg0, zero_smul, sub_zero]
        exact pi_eq_sum_univ' g
      rw [hgs]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hconn v)
  have h1 := (LinearMap.ker d).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker ε).finrank_quotient_add_finrank
  rw [d.quotKerEquivRange.finrank_eq, hrange] at h1
  rw [(ε.quotKerEquivOfSurjective fun k => ⟨Pi.single v₀ k, by
      simp [ε, Fintype.linearCombination_apply_single]⟩).finrank_eq, Module.finrank_self] at h2
  simp only [Module.finrank_pi, Nat.card_eq_fintype_card] at h1 h2 ⊢
  omega

/-- Disjoint discs joined by disjoint bands along a connected graph: each band is glued to the
discs at its two ends along one pair of opposite sides. -/
structure IsDiscsAndBands {X V E : Type*} [TopologicalSpace X] (disc : V → Set X)
    (param : E → ℝ × ℝ → X) (endV : E → Bool → V) : Prop where
  /-- The discs are compact. -/
  isCompact_disc : ∀ v, IsCompact (disc v)
  /-- The discs are contractible. -/
  contractible_disc : ∀ v, ContractibleSpace (disc v)
  /-- The discs are disjoint. -/
  disjoint_disc : Pairwise fun v w => Disjoint (disc v) (disc w)
  /-- The bands are continuous. -/
  continuousOn : ∀ e, ContinuousOn (param e) discBandSquare
  /-- The bands are embedded. -/
  injOn : ∀ e, InjOn (param e) discBandSquare
  /-- The bands are disjoint. -/
  disjoint_band :
    Pairwise fun e e' => Disjoint (param e '' discBandSquare) (param e' '' discBandSquare)
  /-- A band meets a disc in those of its two end sides that are glued to it. -/
  band_inter_disc : ∀ e v, param e '' discBandSquare ∩ disc v =
    ⋃ b ∈ {b | endV e b = v}, param e '' (Icc (-1) 1 ×ˢ {bandEnd b})
  /-- Discs and bands cover the space. -/
  cover : ∀ x, (∃ v, x ∈ disc v) ∨ ∃ e, x ∈ param e '' discBandSquare
  /-- There is a disc. -/
  nonempty : Nonempty V
  /-- The graph is connected. -/
  connected : ∀ v w, Relation.EqvGen (fun v w => ∃ e, endV e false = v ∧ endV e true = w) v w

namespace IsDiscsAndBands

variable {X V E : Type*} [TopologicalSpace X] {disc : V → Set X} {param : E → ℝ × ℝ → X}
  {endV : E → Bool → V}

/-- The end of a band near a disc, without its free half. -/
private def collar (param : E → ℝ × ℝ → X) (e : E) (b : Bool) : Set X :=
  param e '' (Icc (-1) 1 ×ˢ {s ∈ Icc (-1 : ℝ) 1 | 1 / 3 < bandEnd b * s})

/-- A disc with the ends of the bands at it. -/
private def wideDisc (disc : V → Set X) (param : E → ℝ × ℝ → X) (endV : E → Bool → V) (v : V) :
    Set X :=
  disc v ∪ ⋃ e, ⋃ b ∈ {b | endV e b = v}, collar param e b

/-- A band without the two sides that are glued. -/
private def openBand (param : E → ℝ × ℝ → X) (e : E) : Set X :=
  param e '' (Icc (-1) 1 ×ˢ Ioo (-1) 1)

/-- The coordinates on a band. -/
private def coord (param : E → ℝ × ℝ → X) (e : E) (x : X) : ℝ × ℝ :=
  invFunOn (param e) discBandSquare x

/-- Whether a point of a band is in the half towards its second end. -/
private def side (param : E → ℝ × ℝ → X) (e : E) (x : X) : Bool :=
  decide (0 < (coord param e x).2)

variable (h : IsDiscsAndBands disc param endV)

private lemma bandEnd_mul_self (b : Bool) : bandEnd b * bandEnd b = 1 := by
  cases b <;> simp [bandEnd]

private lemma bandEnd_mem (b : Bool) : bandEnd b ∈ Icc (-1 : ℝ) 1 := by
  cases b <;> simp [bandEnd]

private lemma eq_of_lt_mul {b b' : Bool} {s : ℝ} (hb : 1 / 3 ≤ bandEnd b * s)
    (hb' : 1 / 3 ≤ bandEnd b' * s) : b = b' := by
  cases b <;> cases b' <;> simp [bandEnd] at hb hb' ⊢ <;> linarith

private lemma decide_pos_of_lt_mul {b : Bool} {s : ℝ} (hb : 1 / 3 ≤ bandEnd b * s) :
    decide (0 < s) = b := by
  cases b <;> simp [bandEnd] at hb ⊢ <;> linarith

omit [TopologicalSpace X] in
private lemma mem_wideDisc {v : V} {x : X} (hx : x ∈ wideDisc disc param endV v) :
    x ∈ disc v ∨ ∃ e b z, endV e b = v ∧ z ∈ discBandSquare ∧ 1 / 3 < bandEnd b * z.2 ∧
      param e z = x := by
  simp only [wideDisc, collar, mem_union, mem_iUnion] at hx
  obtain hx | ⟨e, b, hb, z, hz, rfl⟩ := hx
  · exact .inl hx
  · exact .inr ⟨e, b, z, hb, ⟨hz.1, hz.2.1⟩, hz.2.2, rfl⟩

omit [TopologicalSpace X] in
private lemma openBand_subset (e : E) : openBand param e ⊆ param e '' discBandSquare :=
  image_mono (prod_mono_right Ioo_subset_Icc_self)

include h

private lemma coord_param {e : E} {z : ℝ × ℝ} (hz : z ∈ discBandSquare) :
    coord param e (param e z) = z :=
  (h.injOn e).leftInvOn_invFunOn hz

private lemma param_mem_image {e e' : E} {z : ℝ × ℝ} {A : Set (ℝ × ℝ)} (hz : z ∈ discBandSquare)
    (hA : A ⊆ discBandSquare) (hx : param e z ∈ param e' '' A) : e = e' ∧ z ∈ A := by
  obtain ⟨z', hz', heq⟩ := hx
  obtain rfl : e = e' := by
    by_contra hne
    exact (h.disjoint_band hne).le_bot ⟨mem_image_of_mem _ hz, z', hA hz', heq⟩
  exact ⟨rfl, h.injOn e (hA hz') hz heq ▸ hz'⟩

private lemma param_mem_disc {e : E} {z : ℝ × ℝ} {v : V} (hz : z ∈ discBandSquare)
    (hx : param e z ∈ disc v) : ∃ b, endV e b = v ∧ z.2 = bandEnd b := by
  have hm : param e z ∈ ⋃ b ∈ {b | endV e b = v}, param e '' (Icc (-1) 1 ×ˢ {bandEnd b}) :=
    h.band_inter_disc e v ▸ ⟨mem_image_of_mem _ hz, hx⟩
  simp only [mem_iUnion] at hm
  obtain ⟨b, hb, hzb⟩ := hm
  have := (h.param_mem_image hz (prod_mono_right (singleton_subset_iff.2 (bandEnd_mem b))) hzb).2
  exact ⟨b, hb, this.2⟩

private lemma end_mem_disc (e : E) (b : Bool) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    param e (t, bandEnd b) ∈ disc (endV e b) := by
  refine inter_subset_right (s := param e '' discBandSquare) ?_
  rw [h.band_inter_disc]
  exact mem_biUnion (show b ∈ {b' | endV e b' = endV e b} from rfl)
    (mem_image_of_mem _ ⟨ht, rfl⟩)

private lemma param_mem_wideDisc {e : E} {z : ℝ × ℝ} {v : V} (hz : z ∈ discBandSquare) :
    param e z ∈ wideDisc disc param endV v ↔ ∃ b, endV e b = v ∧ 1 / 3 < bandEnd b * z.2 := by
  constructor
  · intro hx
    obtain hx | ⟨e', b, z', hb, hz', hlt, heq⟩ := mem_wideDisc hx
    · obtain ⟨b, hb, hzb⟩ := h.param_mem_disc hz hx
      exact ⟨b, hb, by rw [hzb, bandEnd_mul_self]; norm_num⟩
    · obtain ⟨rfl, hmem⟩ := h.param_mem_image hz subset_rfl ⟨z', hz', heq⟩
      exact ⟨b, hb, h.injOn e hz' hz heq ▸ hlt⟩
  · rintro ⟨b, rfl, hlt⟩
    exact .inr (mem_iUnion.2 ⟨e, mem_biUnion (show b ∈ {b' | endV e b' = endV e b} from rfl)
      (mem_image_of_mem _ ⟨hz.1, hz.2, hlt⟩)⟩)

/-- The widened discs are disjoint. -/
private lemma eq_of_mem_wideDisc {v w : V} {x : X} (hv : x ∈ wideDisc disc param endV v)
    (hw : x ∈ wideDisc disc param endV w) : v = w := by
  by_cases hband : ∃ e, x ∈ param e '' discBandSquare
  · obtain ⟨e, z, hz, rfl⟩ := hband
    obtain ⟨b, rfl, hb⟩ := (h.param_mem_wideDisc hz).1 hv
    obtain ⟨b', rfl, hb'⟩ := (h.param_mem_wideDisc hz).1 hw
    rw [eq_of_lt_mul hb.le hb'.le]
  · have hd : ∀ u, x ∈ wideDisc disc param endV u → x ∈ disc u := fun u hu =>
      (mem_wideDisc hu).elim id fun ⟨e, _, z, _, hz, _, heq⟩ =>
        absurd ⟨e, z, hz, heq⟩ hband
    by_contra hne
    exact (h.disjoint_disc hne).le_bot ⟨hd v hv, hd w hw⟩

private lemma eq_of_mem_openBand {e e' : E} {x : X} (he : x ∈ openBand param e)
    (he' : x ∈ openBand param e') : e = e' := by
  by_contra hne
  exact (h.disjoint_band hne).le_bot ⟨openBand_subset e he, openBand_subset e' he'⟩

/-- A point of an open band and of a widened disc is at the end that is glued to it. -/
private lemma endV_side {e : E} {v : V} {x : X} (he : x ∈ openBand param e)
    (hv : x ∈ wideDisc disc param endV v) :
    endV e (side param e x) = v ∧ x ∈ collar param e (side param e x) := by
  obtain ⟨z, hz, rfl⟩ := he
  have hz' : z ∈ discBandSquare := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨b, hb, hlt⟩ := (h.param_mem_wideDisc hz').1 hv
  have hside : side param e (param e z) = b := by
    rw [side, h.coord_param hz']; exact decide_pos_of_lt_mul hlt.le
  rw [hside]
  exact ⟨hb, mem_image_of_mem _ ⟨hz.1, hz'.2, hlt⟩⟩

section Separation

variable [T2Space X] [Finite V] [Finite E]

private lemma isOpen_wideDisc (v : V) : IsOpen (wideDisc disc param endV v) := by
  let K : E → Set (ℝ × ℝ) := fun e =>
    discBandSquare ∩ {z | ∀ b, endV e b = v → bandEnd b * z.2 ≤ 1 / 3}
  have hK : ∀ e, IsClosed (param e '' K e) := fun e => by
    refine (IsCompact.image_of_continuousOn ?_
      ((h.continuousOn e).mono inter_subset_left)).isClosed
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul continuous_snd) continuous_const
  have hD : ∀ w, IsClosed (disc w) := fun w => (h.isCompact_disc w).isClosed
  rw [← isClosed_compl_iff]
  convert (isClosed_iUnion_of_finite fun w : {w // w ≠ v} => hD w).union
    (isClosed_iUnion_of_finite hK) using 1
  ext x
  simp only [mem_compl_iff, mem_union, mem_iUnion]
  constructor
  · intro hx
    obtain ⟨w, hw⟩ | ⟨e, z, hz, rfl⟩ := h.cover x
    · exact .inl ⟨⟨w, by rintro rfl; exact hx (.inl hw)⟩, hw⟩
    · exact .inr ⟨e, z, ⟨hz, fun b hb =>
        not_lt.1 fun hlt => hx ((h.param_mem_wideDisc hz).2 ⟨b, hb, hlt⟩)⟩, rfl⟩
  · rintro (⟨⟨w, hw⟩, hxw⟩ | ⟨e, z, hz, rfl⟩) hx
    · exact hw (h.eq_of_mem_wideDisc (.inl hxw) hx)
    · obtain ⟨b, hb, hlt⟩ := (h.param_mem_wideDisc hz.1).1 hx
      exact absurd (hz.2 b hb) (not_le.2 hlt)

private lemma isOpen_openBand (e : E) : IsOpen (openBand param e) := by
  rw [← isClosed_compl_iff]
  convert (isClosed_iUnion_of_finite fun w => (h.isCompact_disc w).isClosed).union
    (isClosed_iUnion_of_finite fun e' : {e' // e' ≠ e} =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.continuousOn e')).isClosed)
    using 1
  ext x
  simp only [mem_compl_iff, mem_union, mem_iUnion]
  constructor
  · intro hx
    obtain hw | ⟨e', z, hz, rfl⟩ := h.cover x
    · exact .inl hw
    by_cases he : e' = e
    · subst he
      rcases eq_or_lt_of_le hz.2.1 with h1 | h1
      · refine .inl ⟨endV e' false, ?_⟩
        have := h.end_mem_disc e' false hz.1
        simpa [bandEnd, h1] using this
      rcases eq_or_lt_of_le hz.2.2 with h2 | h2
      · refine .inl ⟨endV e' true, ?_⟩
        have := h.end_mem_disc e' true hz.1
        simpa [bandEnd, ← h2] using this
      exact (hx ⟨z, ⟨hz.1, h1, h2⟩, rfl⟩).elim
    · exact .inr ⟨⟨e', he⟩, z, hz, rfl⟩
  · rintro (⟨w, hw⟩ | ⟨⟨e', he⟩, hxe⟩) hx
    · obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨b, -, hb⟩ := h.param_mem_disc ⟨hz.1, Ioo_subset_Icc_self hz.2⟩ hw
      have := hz.2
      cases b <;> simp [hb, bandEnd] at this
    · exact disjoint_left.1 (h.disjoint_band he) hxe (openBand_subset e hx)

omit [Finite V] [Finite E] in
private lemma isSimplyConnected_openBand (e : E) : IsSimplyConnected (openBand param e) := by
  set C : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Ioo (-1) 1
  have hC : C ⊆ discBandSquare := prod_mono_right Ioo_subset_Icc_self
  have : ContractibleSpace C :=
    ((convex_Icc _ _).prod (convex_Ioo _ _)).contractibleSpace ⟨0, by simp [C]⟩
  have hmem : ∀ x ∈ openBand param e, coord param e x ∈ C := by
    rintro _ ⟨z, hz, rfl⟩; rwa [h.coord_param (hC hz)]
  let φ : openBand param e ≃ₜ C :=
    { toFun := fun x => ⟨coord param e x, hmem x x.2⟩
      invFun := fun z => ⟨param e z, mem_image_of_mem _ z.2⟩
      left_inv := by rintro ⟨_, z, hz, rfl⟩; simp [h.coord_param (hC hz)]
      right_inv := fun z => Subtype.ext (h.coord_param (hC z.2))
      continuous_toFun := (((continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
        (h.continuousOn e) (h.injOn e)).mono (openBand_subset e)).domRestrict).subtype_mk
          fun x => hmem x x.2
      continuous_invFun := (((h.continuousOn e).mono hC).domRestrict).subtype_mk _ }
  have := φ.contractibleSpace
  exact inferInstanceAs (SimplyConnectedSpace (openBand param e))

omit [Finite V] in
/-- A widened disc retracts to its disc along the bands. -/
private lemma contractibleSpace_wideDisc (v : V) :
    ContractibleSpace (wideDisc disc param endV v) := by
  classical
  set U := wideDisc disc param endV v
  let P : Option {p : E × Bool // endV p.1 p.2 = v} → Set X := fun i => i.elim (disc v) fun p =>
    param p.1.1 '' (discBandSquare ∩ {z | 1 / 3 ≤ bandEnd p.1.2 * z.2})
  have hP : ∀ i, IsClosed (P i) := by
    rintro (_ | ⟨⟨e, b⟩, hb⟩)
    · exact (h.isCompact_disc v).isClosed
    · exact (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
        (continuous_const.mul continuous_snd))).image_of_continuousOn
          ((h.continuousOn e).mono inter_subset_left)).isClosed
  let move : E → Bool → X → ℝ → X := fun e b x u =>
    param e ((coord param e x).1,
      (coord param e x).2 + u * (bandEnd b - (coord param e x).2))
  let g : U × I → X := fun q =>
    if (q.1 : X) ∈ disc v then q.1
    else if hp : ∃ p : {p : E × Bool // endV p.1 p.2 = v}, (q.1 : X) ∈ P (some p) then
      move hp.choose.1.1 hp.choose.1.2 q.1 q.2
    else q.1
  -- the formula on one collar
  have hg : ∀ (p : {p : E × Bool // endV p.1 p.2 = v}) (q : U × I), (q.1 : X) ∈ P (some p) →
      g q = move p.1.1 p.1.2 q.1 q.2 := by
    rintro ⟨⟨e, b⟩, hb⟩ ⟨⟨x, hxU⟩, u⟩ ⟨z, ⟨hz, hle⟩, (rfl : param e z = x)⟩
    by_cases hd : param e z ∈ disc v
    · obtain ⟨b', -, hz2⟩ := h.param_mem_disc hz hd
      obtain rfl : b = b' := eq_of_lt_mul hle (by rw [hz2, bandEnd_mul_self]; norm_num)
      simp only [g, hd, if_true, move, h.coord_param hz, hz2]
      rw [sub_self, mul_zero, add_zero, ← hz2]
    · have hp : ∃ p : {p : E × Bool // endV p.1 p.2 = v}, param e z ∈ P (some p) :=
        ⟨⟨(e, b), hb⟩, z, ⟨hz, hle⟩, rfl⟩
      simp only [g, hd, if_false, dif_pos hp]
      have key : ∀ p : {p : E × Bool // endV p.1 p.2 = v}, param e z ∈ P (some p) →
          move p.1.1 p.1.2 (param e z) u = move e b (param e z) u := by
        rintro ⟨⟨e', b'⟩, _⟩ hmem
        obtain ⟨rfl, -, hle'⟩ := h.param_mem_image hz inter_subset_left hmem
        obtain rfl : b = b' := eq_of_lt_mul hle hle'
        rfl
      exact key _ hp.choose_spec
  have hmem : ∀ q, g q ∈ U := by
    rintro ⟨⟨x, hxU⟩, u⟩
    obtain hd | ⟨e, b, z, hb, hz, hlt, rfl⟩ := mem_wideDisc hxU
    · simp only [g, hd, if_true]; exact hxU
    · rw [hg ⟨(e, b), hb⟩ _ ⟨z, ⟨hz, hlt.le⟩, rfl⟩]
      simp only [move, h.coord_param hz]
      have hu := u.2
      have h1 := bandEnd_mem b
      have h2 := hz.2
      have hσ := bandEnd_mul_self b
      refine (h.param_mem_wideDisc (z := (z.1, z.2 + (u : ℝ) * (bandEnd b - z.2)))
        ⟨hz.1, ?_, ?_⟩).2 ⟨b, hb, ?_⟩
      · nlinarith [hu.1, hu.2, h1.1, h2.1]
      · nlinarith [hu.1, hu.2, h1.2, h2.2]
      · have : bandEnd b * z.2 ≤ 1 := by
          cases b <;> simp [bandEnd] at h2 ⊢ <;> linarith [h2.1, h2.2]
        nlinarith [hu.1]
  have hcont : Continuous g := by
    refine (locallyFinite_of_finite fun i => {q : U × I | (q.1 : X) ∈ P i}).continuous ?_
      (fun i => (hP i).preimage (continuous_subtype_val.comp continuous_fst)) ?_
    · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
      obtain hd | ⟨e, b, z, hb, hz, hlt, heq⟩ := mem_wideDisc q.1.2
      · exact ⟨none, hd⟩
      · exact ⟨some ⟨(e, b), hb⟩, z, ⟨hz, hlt.le⟩, heq⟩
    · rintro (_ | p)
      · refine (continuous_subtype_val.comp continuous_fst).continuousOn.congr fun q hq => ?_
        exact if_pos hq
      · refine ContinuousOn.congr ?_ (hg p)
        have hx : ContinuousOn (fun q : U × I => coord param p.1.1 q.1)
            {q | (q.1 : X) ∈ P (some p)} :=
          (continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc) (h.continuousOn p.1.1)
            (h.injOn p.1.1)).comp (continuous_subtype_val.comp continuous_fst).continuousOn
            fun q hq => image_mono inter_subset_left hq
        refine (h.continuousOn p.1.1).comp (hx.fst.prodMk (hx.snd.add
          ((continuous_subtype_val.comp continuous_snd).continuousOn.mul
            (continuousOn_const.sub hx.snd)))) ?_
        rintro ⟨⟨x, hxU⟩, u⟩ ⟨z, ⟨hz, -⟩, rfl⟩
        simp only [h.coord_param hz]
        have hu := u.2
        have h1 := bandEnd_mem p.1.2
        refine ⟨hz.1, ?_, ?_⟩ <;> nlinarith [hu.1, hu.2, h1.1, h1.2, hz.2.1, hz.2.2]
  have h0 : ∀ x, g (x, 0) = x := fun x => by
    obtain hd | ⟨e, b, z, hb, hz, hlt, heq⟩ := mem_wideDisc x.2
    · simp [g, hd]
    · rw [hg ⟨(e, b), hb⟩ _ ⟨z, ⟨hz, hlt.le⟩, heq⟩]
      simp [move, ← heq, h.coord_param hz]
  have h1 : ∀ x, g (x, 1) ∈ disc v := fun x => by
    obtain hd | ⟨e, b, z, hb, hz, hlt, heq⟩ := mem_wideDisc x.2
    · simp [g, hd]
    · rw [hg ⟨(e, b), hb⟩ _ ⟨z, ⟨hz, hlt.le⟩, heq⟩]
      simp [move, ← heq, h.coord_param hz, ← hb, h.end_mem_disc e b hz.1]
  have := h.contractible_disc v
  let r : C(U, disc v) :=
    ⟨fun x => ⟨g (x, 1), h1 x⟩, (hcont.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let i : C(disc v, U) :=
    ⟨fun x => ⟨x, .inl x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ContinuousMap.HomotopyEquiv.contractibleSpace (Y := disc v)
    ⟨r, i, .symm ⟨?_⟩, ?_⟩
  · exact
      { toFun := fun q => ⟨g (q.2, q.1), hmem _⟩
        continuous_toFun := (hcont.comp continuous_swap).subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun x => rfl }
  · rw [show r.comp i = ContinuousMap.id _ from ContinuousMap.ext fun x => Subtype.ext (by
      show g (i x, 1) = x
      simp [g, i, x.2])]

omit [Finite V] in
private lemma isSimplyConnected_wideDisc (v : V) :
    IsSimplyConnected (wideDisc disc param endV v) :=
  have := h.contractibleSpace_wideDisc v
  inferInstanceAs (SimplyConnectedSpace (wideDisc disc param endV v))

end Separation

/-- The point of a band at two thirds of the way to one of its ends. -/
private def mid (param : E → ℝ × ℝ → X) (e : E) (b : Bool) : X :=
  param e (0, bandEnd b * (2 / 3))

omit h in
private lemma mid_coords (b : Bool) :
    ((0 : ℝ), bandEnd b * (2 / 3)) ∈
      Icc (-1 : ℝ) 1 ×ˢ {s ∈ Ioo (-1 : ℝ) 1 | 1 / 3 < bandEnd b * s} := by
  cases b <;> norm_num [bandEnd]

omit [TopologicalSpace X] h in
private lemma mid_mem_openBand (e : E) (b : Bool) : mid param e b ∈ openBand param e :=
  mem_image_of_mem _ ⟨(mid_coords b).1, (mid_coords b).2.1⟩

private lemma mid_mem_wideDisc (e : E) (b : Bool) :
    mid param e b ∈ wideDisc disc param endV (endV e b) :=
  (h.param_mem_wideDisc ⟨(mid_coords b).1, Ioo_subset_Icc_self (mid_coords b).2.1⟩).2
    ⟨b, rfl, (mid_coords b).2.2⟩

private lemma side_mid (e : E) (b : Bool) : side param e (mid param e b) = b := by
  rw [side, mid, h.coord_param ⟨(mid_coords b).1, Ioo_subset_Icc_self (mid_coords b).2.1⟩]
  exact decide_pos_of_lt_mul (mid_coords b).2.2.le

/-- The graph is connected by any relation that holds between the ends of each band. -/
private lemma rel_of_connected {R : V → V → Prop} (hR : Equivalence R)
    (hband : ∀ e, R (endV e false) (endV e true)) (v w : V) : R v w := by
  induction h.connected v w with
  | rel v w hvw => obtain ⟨e, rfl, rfl⟩ := hvw; exact hband e
  | refl v => exact hR.refl v
  | symm v w _ ih => exact hR.symm ih
  | trans u v w _ _ ih ih' => exact hR.trans ih ih'

section Paths

variable [T2Space X] [Finite V] [Finite E]

omit [T2Space X] [Finite V] [Finite E] in
private lemma isPathConnected_openBand (e : E) : IsPathConnected (openBand param e) :=
  ((((convex_Icc (-1 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1))).isPathConnected
    ⟨0, by simp⟩).image' ((h.continuousOn e).mono (prod_mono_right Ioo_subset_Icc_self))

omit [T2Space X] [Finite V] [Finite E] in
/-- A point near an end of an open band is joined there to the point at two thirds. -/
private lemma joinedIn_mid {e : E} {v : V} {x : X} (he : x ∈ openBand param e)
    (hv : x ∈ wideDisc disc param endV v) :
    JoinedIn (openBand param e ∩ wideDisc disc param endV v)
      (mid param e (side param e x)) x := by
  obtain ⟨hb, hc⟩ := h.endV_side he hv
  set b := side param e x
  obtain ⟨z, hz, rfl⟩ := he
  obtain ⟨-, hzc⟩ := h.param_mem_image ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    (prod_mono_right fun s hs => hs.1) hc
  set S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ {s ∈ Ioo (-1 : ℝ) 1 | 1 / 3 < bandEnd b * s}
  have hS : IsPathConnected S :=
    ((convex_Icc _ _).prod ((convex_Ioo _ _).inter ((convex_Ioi (1 / 3 : ℝ)).linear_preimage
      (LinearMap.mul ℝ ℝ (bandEnd b))))).isPathConnected ⟨_, mid_coords b⟩
  refine ((hS.image' ((h.continuousOn e).mono fun w hw => ⟨hw.1, Ioo_subset_Icc_self hw.2.1⟩)
    ).joinedIn _ (mem_image_of_mem _ (mid_coords b)) _
      (mem_image_of_mem _ ⟨hz.1, hz.2, hzc.2.2⟩)).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨mem_image_of_mem _ ⟨hw.1, hw.2.1⟩,
    hb ▸ (h.param_mem_wideDisc ⟨hw.1, Ioo_subset_Icc_self hw.2.1⟩).2 ⟨b, rfl, hw.2.2⟩⟩

omit [T2Space X] [Finite V] [Finite E] in
private lemma exists_mem_openBand_or_wideDisc (x : X) :
    (∃ v, x ∈ wideDisc disc param endV v) ∨ ∃ e, x ∈ openBand param e := by
  obtain ⟨v, hv⟩ | ⟨e, z, hz, rfl⟩ := h.cover x
  · exact .inl ⟨v, .inl hv⟩
  rcases eq_or_lt_of_le hz.2.1 with h1 | h1
  · exact .inl ⟨endV e false, (h.param_mem_wideDisc hz).2
      ⟨false, rfl, by norm_num [bandEnd, ← h1]⟩⟩
  rcases eq_or_lt_of_le hz.2.2 with h2 | h2
  · exact .inl ⟨endV e true, (h.param_mem_wideDisc hz).2 ⟨true, rfl, by norm_num [bandEnd, h2]⟩⟩
  exact .inr ⟨e, z, ⟨hz.1, h1, h2⟩, rfl⟩

/-- A chosen point of a disc. -/
private def centre (v : V) : X :=
  have := h.contractible_disc v
  ((Classical.arbitrary (disc v) : disc v) : X)

omit [T2Space X] [Finite V] [Finite E] in
private lemma centre_mem (v : V) : h.centre v ∈ wideDisc disc param endV v :=
  .inl (Subtype.prop _)

omit [Finite V] in
include h in
/-- A space made of discs joined by bands along a connected graph is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace X := by
  obtain ⟨v₀⟩ := h.nonempty
  have hU : ∀ v, ∀ a ∈ wideDisc disc param endV v, Joined (h.centre v) a := fun v a ha =>
    ((h.isSimplyConnected_wideDisc v).isPathConnected.joinedIn _ (h.centre_mem v) a ha).joined
  have hW : ∀ e, ∀ a ∈ openBand param e, Joined (h.centre (endV e false)) a := fun e a ha =>
    (hU _ _ (h.mid_mem_wideDisc e false)).trans
      ((h.isPathConnected_openBand e).joinedIn _ (mid_mem_openBand e false) a ha).joined
  have hc : ∀ v w, Joined (h.centre v) (h.centre w) :=
    h.rel_of_connected (R := fun v w => Joined (h.centre v) (h.centre w))
      ⟨fun _ => Joined.refl _, fun h => h.symm, fun h h' => h.trans h'⟩ fun e =>
        (hW e _ (mid_mem_openBand e true)).trans (hU _ _ (h.mid_mem_wideDisc e true)).symm
  have hx : ∀ x, Joined (h.centre v₀) x := fun x => by
    obtain ⟨v, hv⟩ | ⟨e, he⟩ := h.exists_mem_openBand_or_wideDisc x
    · exact (hc v₀ v).trans (hU v x hv)
    · exact (hc v₀ _).trans (hW e x he)
  exact ⟨⟨h.centre v₀⟩, fun x y => (hx x).symm.trans (hx y)⟩

omit [Finite V] [Finite E] in
/-- A path in a widened disc and an open band stays in the half at one end. -/
private lemma side_eq_of_path {e : E} {v : V} {a b : X} (p : Path a b)
    (hp : range p ⊆ openBand param e ∩ wideDisc disc param endV v) :
    side param e a = side param e b := by
  let f : I → ℝ := fun t => (coord param e (p t)).2
  have hf : Continuous f := (((continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
    (h.continuousOn e) (h.injOn e)).comp_continuous p.continuous
      fun t => openBand_subset e (hp ⟨t, rfl⟩).1)).snd
  have h0 : ∀ t, f t ≠ 0 := fun t hzero => by
    obtain ⟨hmem, hv⟩ := hp ⟨t, rfl⟩
    obtain ⟨z, hz, hzp⟩ := (h.endV_side hmem hv).2
    simp only [f, ← hzp, h.coord_param ⟨hz.1, hz.2.1⟩] at hzero
    have := hz.2.2
    norm_num [hzero] at this
  suffices hs : 0 < f 0 ↔ 0 < f 1 by simpa [f, side] using hs
  constructor <;> intro hpos <;> by_contra hneg
  · obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hf ⟨le_of_not_gt hneg, hpos.le⟩
    exact h0 t ht
  · obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hf ⟨le_of_not_gt hneg, hpos.le⟩
    exact h0 t ht

omit [Finite V] in
/-- A path from the base point to each point, through its piece in the given way. -/
private lemma exists_normal_path {x₀ : X} (τ : ∀ v, Path x₀ (h.centre v)) (x : X) :
    ∃ ρ : Path x₀ x,
      (∀ v, ∀ p : Path (h.centre v) x, range p ⊆ wideDisc disc param endV v →
        pathClass ρ = (pathClass (τ v)).trans (pathClass p)) ∧
      ∀ e, ∀ p : Path (h.centre (endV e (side param e x))) (mid param e (side param e x)),
        ∀ q : Path (mid param e (side param e x)) x,
          range p ⊆ wideDisc disc param endV (endV e (side param e x)) →
            range q ⊆ openBand param e →
              pathClass ρ = ((pathClass (τ _)).trans (pathClass p)).trans (pathClass q) := by
  by_cases hx : ∃ v, x ∈ wideDisc disc param endV v
  · obtain ⟨v, hv⟩ := hx
    have hU := h.isSimplyConnected_wideDisc v
    let p₀ := (hU.isPathConnected.joinedIn _ (h.centre_mem v) x hv).somePath
    have hp₀ : range p₀ ⊆ wideDisc disc param endV v := range_subset_iff.2 (JoinedIn.somePath_mem _)
    refine ⟨(τ v).trans p₀, fun w p hp => ?_, fun e p q hp hq => ?_⟩
    · obtain rfl := h.eq_of_mem_wideDisc hv (hp ⟨1, p.target⟩)
      rw [Path.Homotopic.Quotient.mk_trans, PathClass.eq_of_range_subset hU hp₀ hp]
    · have he : x ∈ openBand param e := hq ⟨1, q.target⟩
      have hj := h.joinedIn_mid he hv
      obtain rfl := (h.endV_side he hv).1
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        PathClass.eq_of_range_subset (h.isSimplyConnected_openBand e) hq
          (range_subset_iff.2 fun t => (hj.somePath_mem t).1),
        ← Path.Homotopic.Quotient.mk_trans p, PathClass.eq_of_range_subset hU hp₀ ?_]
      rw [Path.trans_range]
      exact union_subset hp (range_subset_iff.2 fun t => (hj.somePath_mem t).2)
  · obtain ⟨e, he⟩ := (h.exists_mem_openBand_or_wideDisc x).resolve_left hx
    have hU := h.isSimplyConnected_wideDisc (endV e (side param e x))
    let p₀ := (hU.isPathConnected.joinedIn _ (h.centre_mem _) _
      (h.mid_mem_wideDisc e (side param e x))).somePath
    let q₀ := ((h.isPathConnected_openBand e).joinedIn _
      (mid_mem_openBand e (side param e x)) x he).somePath
    refine ⟨((τ _).trans p₀).trans q₀, fun v p hp => absurd ⟨v, hp ⟨1, p.target⟩⟩ hx,
      fun e' p q hp hq => ?_⟩
    obtain rfl := h.eq_of_mem_openBand he (hq ⟨1, q.target⟩)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      PathClass.eq_of_range_subset hU (range_subset_iff.2 (JoinedIn.somePath_mem _)) hp,
      PathClass.eq_of_range_subset (h.isSimplyConnected_openBand e)
        (range_subset_iff.2 (JoinedIn.somePath_mem _)) hq]

include h in
/-- How often paths run along each band, as values on path classes. -/
private lemma exists_bandCount [LocallyPathConnectedSpace X] [DecidableEq E] :
    ∃ Ψ : ∀ a b : X, Quotient a b → E → ℤ,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ a b γ + Ψ b c δ) ∧
      (∀ v (a b : X) (p : Path a b), range p ⊆ wideDisc disc param endV v →
        Ψ a b (pathClass p) = 0) ∧
      ∀ e (a b : X) (p : Path a b), range p ⊆ openBand param e →
        Ψ a b (pathClass p) = Pi.single e
          ((if side param e b then (1 : ℤ) else 0) - if side param e a then 1 else 0) := by
  let U : V ⊕ E → Set X := Sum.elim (wideDisc disc param endV) (openBand param)
  have hsc : ∀ i, IsSimplyConnected (U i) := fun i =>
    i.rec h.isSimplyConnected_wideDisc h.isSimplyConnected_openBand
  let lab : E → X → E → ℤ := fun e x => Pi.single e (if side param e x then (1 : ℤ) else 0)
  let pot : V ⊕ E → X → E → ℤ := Sum.elim (fun _ _ => 0) lab
  have hagree : ∀ i k {a b : X} (p : Path a b), range p ⊆ U i ∩ U k →
      pot i b - pot i a = pot k b - pot k a := by
    rintro (v | e) (w | e') a b p hp
    · rfl
    · simp [pot, lab, h.side_eq_of_path p (hp.trans_eq (inter_comm _ _))]
    · simp [pot, lab, h.side_eq_of_path p hp]
    · obtain rfl : e = e' :=
        h.eq_of_mem_openBand (hp ⟨0, p.source⟩).1 (hp ⟨0, p.source⟩).2
      rfl
  obtain ⟨Ψ, hadd, hval⟩ := exists_pathValue_of_cover (G := Multiplicative (E → ℤ)) (U := U)
    (fun i => i.rec h.isOpen_wideDisc h.isOpen_openBand)
    (fun x => (h.exists_mem_openBand_or_wideDisc x).elim (fun ⟨v, hv⟩ => ⟨.inl v, hv⟩)
      fun ⟨e, he⟩ => ⟨.inr e, he⟩)
    (fun i x => ⟨univ, Filter.univ_mem, fun a l _ => by
      have := (hsc i).simplyConnectedSpace
      exact SimplyConnectedSpace.paths_homotopic _ _⟩)
    (fun i a b _ => Multiplicative.ofAdd (pot i b - pot i a))
    (fun i a b c _ _ => by
      rw [← ofAdd_add]; congr 1; abel)
    (fun i k a b a' b' p q hpq => by
      obtain ha : (a' : X) = a := by simpa using (hpq 0).symm
      obtain hb : (b' : X) = b := by simpa using (hpq 1).symm
      rw [ha, hb, hagree i k (p.map continuous_subtype_val)
        (range_subset_iff.2 fun t => ⟨(p t).2, by
          show (p t : X) ∈ U k
          rw [hpq t]; exact (q t).2⟩)])
  have hlocal : ∀ i (a b : X) (p : Path a b), range p ⊆ U i →
      (Ψ a b (pathClass p)).toAdd = pot i b - pot i a := by
    intro i a b p hp
    let p' : Path (⟨a, hp ⟨0, p.source⟩⟩ : U i) ⟨b, hp ⟨1, p.target⟩⟩ :=
      { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact congrArg Multiplicative.toAdd (hval i _ _ (pathClass p'))
  refine ⟨fun a b γ => (Ψ a b γ).toAdd, fun a b c γ δ => ?_, fun v a b p hp => ?_,
    fun e a b p hp => ?_⟩
  · simp only [hadd, toAdd_mul, add_comm]
  · simpa [pot] using hlocal (.inl v) a b p hp
  · simpa [pot, lab, Pi.single_sub] using hlocal (.inr e) a b p hp

include h in
/-- The abelianised fundamental group of discs joined by bands along a connected graph is free of
rank one more than the number of bands minus the number of discs. -/
theorem abelianizedFundamentalGroup [LocallyPathConnectedSpace X] (x : X) :
    Nonempty (AbelianizedFundamentalGroup X x ≃+ (Fin (Nat.card E + 1 - Nat.card V) → ℤ)) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype E
  obtain ⟨v₀⟩ := h.nonempty
  have := h.pathConnectedSpace
  obtain ⟨Ψ, hadd, hU, hW⟩ := h.exists_bandCount
  have hrefl : ∀ a, Ψ a a (Path.Homotopic.Quotient.refl a) = 0 := fun a => by
    have := hadd a a a (.refl a) (.refl a)
    rwa [Path.Homotopic.Quotient.refl_trans, left_eq_add] at this
  have hsymm : ∀ {a b : X} (γ : Quotient a b), Ψ b a γ.symm = -Ψ a b γ := fun {a b} γ => by
    have := hadd a b a γ γ.symm
    rw [Path.Homotopic.Quotient.trans_symm, hrefl] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  let d : (E → ℤ) →ₗ[ℤ] V → ℤ := Fintype.linearCombination ℤ
    fun e => Pi.single (endV e true) (1 : ℤ) - Pi.single (endV e false) 1
  have hd : ∀ e, d (Pi.single e 1) =
      Pi.single (endV e true) (1 : ℤ) - Pi.single (endV e false) 1 := fun e => by
    simp [d, Fintype.linearCombination_apply_single]
  -- paths to the midpoints and along the bands
  have hUp : ∀ e b, ∃ p : Path (h.centre (endV e b)) (mid param e b),
      range p ⊆ wideDisc disc param endV (endV e b) := fun e b =>
    let J := (h.isSimplyConnected_wideDisc _).isPathConnected.joinedIn _ (h.centre_mem _) _
      (h.mid_mem_wideDisc e b)
    ⟨J.somePath, range_subset_iff.2 J.somePath_mem⟩
  choose pe hpe using hUp
  have hWp : ∀ e, ∃ p : Path (mid param e false) (mid param e true),
      range p ⊆ openBand param e := fun e =>
    let J := (h.isPathConnected_openBand e).joinedIn _ (mid_mem_openBand e false) _
      (mid_mem_openBand e true)
    ⟨J.somePath, range_subset_iff.2 J.somePath_mem⟩
  choose l hl using hWp
  have hΨl : ∀ e, Ψ _ _ (pathClass (l e)) = Pi.single e 1 := fun e => by
    rw [hW e _ _ _ (hl e), h.side_mid, h.side_mid]; simp
  -- paths to the centres with known boundary
  let c : X := h.centre v₀
  have hτ : ∀ v, ∃ γ : Path c (h.centre v),
      d (Ψ _ _ (pathClass γ)) = Pi.single v (1 : ℤ) - Pi.single v₀ 1 := by
    let R : V → V → Prop := fun v w => ∃ γ : Path (h.centre v) (h.centre w),
      d (Ψ _ _ (pathClass γ)) = Pi.single w (1 : ℤ) - Pi.single v 1
    refine h.rel_of_connected (R := R) ⟨fun v => ⟨Path.refl _, ?_⟩, ?_, ?_⟩ (fun e => ?_) v₀
    · simp [hrefl]
    · rintro v w ⟨γ, hγ⟩
      refine ⟨γ.symm, ?_⟩
      rw [Path.Homotopic.Quotient.mk_symm, hsymm, map_neg, hγ, neg_sub]
    · rintro u v w ⟨γ, hγ⟩ ⟨δ, hδ⟩
      refine ⟨γ.trans δ, ?_⟩
      rw [Path.Homotopic.Quotient.mk_trans, hadd, map_add, hγ, hδ]; abel
    · refine ⟨((pe e false).trans (l e)).trans (pe e true).symm, ?_⟩
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hadd, hsymm,
        hU _ _ _ _ (hpe e _), hΨl, zero_add, add_zero, neg_zero, hd]
  choose τ hτ using hτ
  choose ρ hρU hρW using fun y => h.exists_normal_path τ y
  -- classes of paths
  obtain ⟨Φ, hΦadd, hΦ⟩ := exists_pathValue_of_hom
    (Abelianization.of : FundamentalGroup X c →* _) ρ fun _ => 1
  simp only [one_mul, mul_one, inv_one] at hΦ
  let cl : ∀ a b : X, Quotient a b → AbelianizedFundamentalGroup X c := fun a b γ =>
    Additive.ofMul (Φ a b γ)
  have hcl : ∀ (a b b' : X) (γ : Quotient a b) (δ : Quotient b b'),
      cl a b' (γ.trans δ) = cl a b γ + cl b b' δ := fun a b b' γ δ => by
    simp only [cl, hΦadd, mul_comm, ofMul_mul]
  have hcl0 : ∀ {a b : X} (γ : Quotient a b), (pathClass (ρ b)) = (pathClass (ρ a)).trans γ →
      cl a b γ = 0 := fun {a b} γ he => by
    simp only [cl, hΦ, ← he, Path.Homotopic.Quotient.trans_symm]
    exact congrArg Additive.ofMul (map_one _)
  have hclU : ∀ v (a b : X) (p : Path a b), range p ⊆ wideDisc disc param endV v →
      cl a b (pathClass p) = 0 := fun v a b p hp => by
    let J := (h.isSimplyConnected_wideDisc v).isPathConnected.joinedIn _ (h.centre_mem v) a
      (hp ⟨0, p.source⟩)
    refine hcl0 _ ?_
    rw [hρU a v J.somePath (range_subset_iff.2 J.somePath_mem),
      hρU b v (J.somePath.trans p) (by
        rw [Path.trans_range]; exact union_subset (range_subset_iff.2 J.somePath_mem) hp),
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  let L : E → AbelianizedFundamentalGroup X c := fun e => cl _ _ (pathClass (l e))
  let lab : E → X → ℤ := fun e y => if side param e y then 1 else 0
  have hclW : ∀ e (a b : X) (p : Path a b), range p ⊆ openBand param e →
      cl a b (pathClass p) = (lab e b - lab e a) • L e := by
    intro e
    have hfrom : ∀ y, ∀ q : Path (mid param e false) y, range q ⊆ openBand param e →
        cl _ y (pathClass q) = lab e y • L e := by
      intro y q hq
      let J := (h.isPathConnected_openBand e).joinedIn _ (mid_mem_openBand e (side param e y)) y
        (hq ⟨1, q.target⟩)
      have hJ : range J.somePath ⊆ openBand param e := range_subset_iff.2 J.somePath_mem
      have hz : cl _ y (pathClass J.somePath) = 0 := hcl0 _ (by
        rw [hρW y e _ _ (hpe e _) hJ, hρU _ _ _ (hpe e _)])
      by_cases hs : side param e y
      · have key : ∀ b (r : Path (mid param e b) y), range r ⊆ openBand param e →
            cl _ y (pathClass r) = 0 → b = true → cl _ y (pathClass q) = L e := by
          rintro b r hr hr0 rfl
          rw [PathClass.eq_of_range_subset (h.isSimplyConnected_openBand e) hq
            (q := (l e).trans r) (by rw [Path.trans_range]; exact union_subset (hl e) hr),
            Path.Homotopic.Quotient.mk_trans, hcl, hr0, add_zero]
        simpa [lab, hs] using key _ _ hJ hz hs
      · have key : ∀ b (r : Path (mid param e b) y), range r ⊆ openBand param e →
            cl _ y (pathClass r) = 0 → b = false → cl _ y (pathClass q) = 0 := by
          rintro b r hr hr0 rfl
          rwa [PathClass.eq_of_range_subset (h.isSimplyConnected_openBand e) hq hr]
        simpa [lab, hs] using key _ _ hJ hz (Bool.eq_false_iff.2 hs)
    intro a b p hp
    let J := (h.isPathConnected_openBand e).joinedIn _ (mid_mem_openBand e false) a
      (hp ⟨0, p.source⟩)
    have h2 := hfrom b (J.somePath.trans p) (by
      rw [Path.trans_range]; exact union_subset (range_subset_iff.2 J.somePath_mem) hp)
    rw [Path.Homotopic.Quotient.mk_trans, hcl,
      hfrom a _ (range_subset_iff.2 J.somePath_mem)] at h2
    rw [sub_smul, ← h2, add_sub_cancel_left]
  let θ : (E → ℤ) →ₗ[ℤ] AbelianizedFundamentalGroup X c := Fintype.linearCombination ℤ L
  have hθ : ∀ (a b : X) (γ : Quotient a b), cl a b γ = θ (Ψ a b γ) := fun a b γ => by
    refine PathClass.induction_of_local (U := Sum.elim (wideDisc disc param endV) (openBand param))
      (fun i => i.rec h.isOpen_wideDisc h.isOpen_openBand)
      (fun y => (h.exists_mem_openBand_or_wideDisc y).elim (fun ⟨v, hv⟩ => ⟨.inl v, hv⟩)
        fun ⟨e, he⟩ => ⟨.inr e, he⟩)
      (R := fun a b γ => cl a b γ = θ (Ψ a b γ))
      (fun a b b' p q hp hq => by rw [hcl, hp, hq, hadd, map_add]) ?_ γ
    rintro (v | e) a b p hp
    · rw [hclU v a b p hp, hU v a b p hp, map_zero]
    · rw [hclW e a b p hp, hW e a b p hp]
      simp [θ, lab, Fintype.linearCombination_apply_single]
  -- the boundary of the count of a class vanishes, and every cycle is a count
  let cnt : AbelianizedFundamentalGroup X c →+ (E → ℤ) := MonoidHom.toAdditiveLeft
    (Abelianization.lift (A := Multiplicative (E → ℤ))
      { toFun := fun γ => Multiplicative.ofAdd (Ψ c c (FundamentalGroup.toPath γ))
        map_one' := by
          show Multiplicative.ofAdd (Ψ c c (Path.Homotopic.Quotient.refl c)) = 1
          rw [hrefl]; rfl
        map_mul' := fun p q => by
          show Multiplicative.ofAdd (Ψ c c ((FundamentalGroup.toPath q).trans
            (FundamentalGroup.toPath p))) = _
          rw [hadd, ofAdd_add, mul_comm] })
  have hcnt : ∀ {a b : X} (γ : Quotient a b), cnt (cl a b γ) =
      Ψ _ _ (pathClass (ρ a)) + Ψ a b γ - Ψ _ _ (pathClass (ρ b)) := fun {a b} γ => by
    simp only [cl, hΦ]
    show Ψ c c (((pathClass (ρ a)).trans γ).trans (pathClass (ρ b)).symm) = _
    rw [hadd, hadd, hsymm, sub_eq_add_neg]
  have hρmid : ∀ e b, d (Ψ _ _ (pathClass (ρ (mid param e b)))) =
      Pi.single (endV e b) (1 : ℤ) - Pi.single v₀ 1 := fun e b => by
    rw [hρU _ _ _ (hpe e b), hadd, hU _ _ _ _ (hpe e b), add_zero, hτ]
  let T : (E → ℤ) →ₗ[ℤ] E → ℤ := Fintype.linearCombination ℤ fun e =>
    Ψ _ _ (pathClass (ρ (mid param e true))) - Ψ _ _ (pathClass (ρ (mid param e false)))
  have hcntθ : ∀ f, cnt (θ f) = f - T f := by
    suffices cnt.toIntLinearMap.comp θ = LinearMap.id - T from fun f => LinearMap.congr_fun this f
    refine (Pi.basisFun ℤ E).ext fun e => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, θ,
      T, Fintype.linearCombination_apply_single, one_smul]
    show cnt (cl _ _ (pathClass (l e))) = _
    rw [hcnt, hΨl]; abel
  let T' : (V → ℤ) →ₗ[ℤ] E → ℤ := Fintype.linearCombination ℤ fun v => Ψ _ _ (pathClass (τ v))
  have hT : T = T'.comp d := by
    refine (Pi.basisFun ℤ E).ext fun e => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, hd, map_sub]
    simp only [T, T', Fintype.linearCombination_apply_single, one_smul]
    simp only [hρU _ _ _ (hpe e _), hadd, hU _ _ _ _ (hpe e _), add_zero]
  have hdT : d.comp T = d := by
    refine (Pi.basisFun ℤ E).ext fun e => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, T, Fintype.linearCombination_apply_single,
      one_smul, map_sub, hρmid, hd]
    abel
  have hθcnt : ∀ a, θ (cnt a) = a := fun a => by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul a)
    obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
    show θ (Ψ c c (FundamentalGroup.toPath g)) = _
    rw [← hθ]
    simp only [cl, hΦ]
    show abelianizedClass _ = abelianizedClass g
    let u : FundamentalGroup X c := FundamentalGroup.fromPath (pathClass (ρ c))
    show Additive.ofMul (Abelianization.of (u⁻¹ * (g * u))) = Additive.ofMul (Abelianization.of g)
    congr 1
    rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of g), inv_mul_cancel_left]
  let M := LinearMap.ker d
  have hker : ∀ a, cnt a ∈ M := fun a => by
    show d (cnt a) = 0
    rw [← hθcnt a, hcntθ, map_sub, ← LinearMap.comp_apply, hdT, sub_self]
  let iso : AbelianizedFundamentalGroup X c ≃+ M :=
    { toFun := fun a => ⟨cnt a, hker a⟩
      invFun := fun f => θ f
      left_inv := hθcnt
      right_inv := fun f => Subtype.ext (by
        show cnt (θ f) = f
        rw [hcntθ, hT, LinearMap.comp_apply, show d f = 0 from f.2, map_zero, sub_zero])
      map_add' := fun a b => Subtype.ext (map_add cnt a b) }
  have hrk : Module.finrank ℤ M = Nat.card E + 1 - Nat.card V :=
    finrank_ker_of_connected d v₀ (fun e => by simp [hd])
      fun v => ⟨_, hτ v⟩
  exact ⟨((AbelianizedFundamentalGroup.conj (PathConnectedSpace.somePath x c)).trans iso).trans
    ((Module.finBasisOfFinrankEq ℤ M hrk).equivFun.toAddEquiv)⟩

end Paths

end IsDiscsAndBands

end Canon
