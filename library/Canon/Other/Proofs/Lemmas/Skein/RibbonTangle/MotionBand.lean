import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# How the pieces of a motion meet

At every time of a motion its strands and squares meet as at the start: an end of an arc stays at
its place, and the free ends are the same throughout. A motion can be run backwards.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The parameter `u` of the strand `σ` is a free end. -/
def IsFreeParam (G : Tangle κ Coupon) (σ : G.Strand) (u : ℝ) : Prop :=
  ∃ (i : Fin G.numEdges) (b : Fin 2), σ = Sum.inr i ∧ u = ((b : ℕ) : ℝ) ∧ IsFreeEnd G i b

namespace Motion

variable {G G' : Tangle κ Coupon} (m : Motion G G')

/-- The strands of a motion. -/
def band : G.Strand → ℝ × ℝ → TangentBundle (𝓡 3) Space := Sum.elim m.loop m.edge

/-- The strands of a motion are smooth. -/
lemma contMDiffOn_band (σ : G.Strand) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (m.band σ) (univ ×ˢ G.domain σ) := by
  rcases σ with i | i
  exacts [(m.smooth_loop i).contMDiffOn, m.smooth_edge i]

/-- The squares of a motion are smooth at every time. -/
lemma contMDiff_coupon_slice (c : Fin G.numCoupons) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => m.coupon c (s, p) :=
  (m.smooth_coupon c).comp (contDiff_prodMk_right s).contMDiff

/-- A motion begins with its first tangle. -/
lemma band_zero (σ : G.Strand) {u : ℝ} (hu : u ∈ G.domain σ) :
    m.band σ (0, u) = G.band σ u := by
  rcases σ with i | i
  exacts [m.loop_zero i u, m.edge_zero i u hu]

/-- The pieces of a motion at a time. -/
def pieces (s : ℝ) : RibbonPieces κ Coupon (𝓡 3) Space :=
  ⟨G.numLoops, G.numEdges, G.numCoupons, fun i t => m.loop i (s, t), fun i t => m.edge i (s, t),
    fun c p => m.coupon c (s, p), G.loopColour, G.edgeColour, G.label⟩

/-- The pieces of a motion at a time are those of a tangle. -/
lemma isValid_pieces (s : ℝ) : (m.pieces s).IsValid := by
  obtain ⟨S, -, eL, eE, eC, -, hκ, hlab, hl, he, hc⟩ := m.exists_tangle s
  exact S.isValid_pieces eL eE eC hlab hl he hc (fun c => m.contMDiff_coupon_slice c s) hκ

/-- The tangle of a motion at a time, numbered as its first. -/
def tangleAt (s : ℝ) : Tangle κ Coupon := (m.isValid_pieces s).toGraph

/-- The strands of the tangle at a time. -/
lemma band_tangleAt (s : ℝ) (σ : G.Strand) (u : ℝ) :
    (m.tangleAt s).band σ u = m.band σ (s, u) := by
  rcases σ with i | i <;> rfl

/-- The parameters of the tangle at a time. -/
lemma domain_tangleAt (s : ℝ) (σ : G.Strand) : (m.tangleAt s).domain σ = G.domain σ := by
  rcases σ with i | i <;> rfl

/-- The cores of the tangle at a time. -/
lemma curve_tangleAt (s : ℝ) (σ : G.Strand) (u : ℝ) :
    (m.tangleAt s).curve σ u = (m.band σ (s, u)).proj :=
  congrArg Bundle.TotalSpace.proj (m.band_tangleAt s σ u)

/-- An end stays at its place. -/
lemma endPoint_eq_portAt_of (s s' : ℝ) (q : Fin G.numEdges × Fin 2)
    (x : Σ c, (G.label c).Port) (h : (m.pieces s).endPoint q = (m.pieces s).portAt x) :
    (m.pieces s').endPoint q = (m.pieces s').portAt x := by
  let A : Fin G.numEdges × Fin 2 → Set ℝ := fun q =>
    {t | (m.pieces t).endPoint q = (m.pieces t).portAt x}
  have hA : ∀ q, IsClosed (A q) := fun q => by
    refine isClosed_eq ?_ ?_
    · have hc : Continuous fun t : ℝ => m.edge q.1 (t, ((q.2 : ℕ) : ℝ)) :=
        (m.smooth_edge q.1).continuousOn.comp_continuous (by fun_prop) fun t =>
          ⟨mem_univ _, arcEnd_mem_Icc _⟩
      exact (FiberBundle.continuous_proj _ _).comp hc
    · exact (m.smooth_coupon x.1).continuous.comp (continuous_id.prodMk
        (continuous_const (y := (G.label x.1).portPoint x.2)))
  have hopen : IsOpen (A q) := by
    have he : A q = (⋃ q' ∈ {q' | q' ≠ q}, A q')ᶜ := by
      ext t
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      refine ⟨fun ht q' hq' ht' => hq' ((m.isValid_pieces t).endPoint_injective
        (ht'.trans ht.symm)), fun ht => ?_⟩
      obtain ⟨q', hq'⟩ := (m.isValid_pieces t).port_used x
      by_contra hne
      exact ht q' (fun e => hne (e ▸ hq')) hq'
    rw [he]
    exact ((Set.toFinite _).isClosed_biUnion fun q' _ => hA q').isOpen_compl
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hA q, hopen⟩ ⟨s, h⟩) s'

/-- The free ends are the same throughout. -/
lemma not_isAttached_iff (s : ℝ) (i : Fin G.numEdges) (b : Fin 2) :
    ¬(m.pieces s).IsAttached (i, b) ↔ IsFreeEnd G i b := by
  have h0 : ¬(m.pieces 0).IsAttached (i, b) ↔ IsFreeEnd G i b :=
    G.not_isAttached_iff (P := m.pieces 0) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun j t ht => (m.edge_zero j t ht).symm) (fun c p hp => (m.coupon_zero c p hp).symm) i b
  rw [← h0]
  exact not_congr ⟨fun ⟨x, hx⟩ => ⟨x, m.endPoint_eq_portAt_of s 0 _ x hx⟩,
    fun ⟨x, hx⟩ => ⟨x, m.endPoint_eq_portAt_of 0 s _ x hx⟩⟩

/-- Strands of one time at one point come from one point of the first tangle. -/
lemma curve_eq_of_band_proj_eq {σ σ' : G.Strand} {s u u' : ℝ} (hu : u ∈ G.domain σ)
    (hu' : u' ∈ G.domain σ') (h : (m.band σ (s, u)).proj = (m.band σ' (s, u')).proj) :
    G.curve σ u = G.curve σ' u' := by
  rw [← m.curve_tangleAt, ← m.curve_tangleAt] at h
  obtain ⟨he, k, rfl, hk, -⟩ := (m.tangleAt s).exists_shift_of_curve_eq
    ((m.domain_tangleAt s σ).symm ▸ hu) ((m.domain_tangleAt s σ').symm ▸ hu') h
  obtain rfl : σ = σ' := he
  rcases σ with i | i
  · exact congrArg Bundle.TotalSpace.proj (G.band_inl_add_int i u k).symm
  · rw [hk i rfl, Int.cast_zero, add_zero]

/-- Parameters of one point of the first tangle give one framed point at every time. -/
lemma band_eq_of_curve_eq {σ σ' : G.Strand} (s : ℝ) {u u' : ℝ} (hu : u ∈ G.domain σ)
    (hu' : u' ∈ G.domain σ') (h : G.curve σ u = G.curve σ' u') :
    m.band σ (s, u) = m.band σ' (s, u') := by
  obtain ⟨rfl, k, rfl, hk, -⟩ := G.exists_shift_of_curve_eq hu hu' h
  rcases σ with i | i
  · exact ((m.tangleAt s).band_inl_add_int i u k).symm
  · rw [hk i rfl, Int.cast_zero, add_zero]

/-- A point of a strand on a square stays there. -/
lemma band_proj_eq_coupon_of {σ : G.Strand} {c : Fin G.numCoupons} {s : ℝ} (s' : ℝ) {u : ℝ}
    (hu : u ∈ G.domain σ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (h : (m.band σ (s, u)).proj = m.coupon c (s, p)) :
    (m.band σ (s', u)).proj = m.coupon c (s', p) := by
  obtain ⟨i, b, q, rfl, rfl, hq, rfl⟩ := (m.tangleAt s).exists_port_of_curve_eq_coupon
    (e := σ) (c := c) ((m.domain_tangleAt s σ).symm ▸ hu) hp
    ((m.curve_tangleAt s σ u).trans h)
  exact m.endPoint_eq_portAt_of s s' (i, b) ⟨c, q⟩ ((m.tangleAt s).attached i b c q hq).2.2.1

/-- A point of a strand is on a square exactly when it is so at the start. -/
lemma band_proj_eq_coupon_iff {σ : G.Strand} {c : Fin G.numCoupons} (s : ℝ) {u : ℝ}
    (hu : u ∈ G.domain σ) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    (m.band σ (s, u)).proj = m.coupon c (s, p) ↔ G.curve σ u = G.coupon c p := by
  have h0 : (m.band σ (0, u)).proj = m.coupon c (0, p) ↔ G.curve σ u = G.coupon c p := by
    rw [m.band_zero σ hu, m.coupon_zero c p hp]
    rfl
  rw [← h0]
  exact ⟨m.band_proj_eq_coupon_of 0 hu hp, m.band_proj_eq_coupon_of s hu hp⟩

/-- Different points of the squares stay different. -/
lemma coupon_injective {c c' : Fin G.numCoupons} {s : ℝ} {p p' : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hp' : p' ∈ Icc (0 : ℝ × ℝ) 1)
    (h : m.coupon c (s, p) = m.coupon c' (s, p')) : c = c' ∧ p = p' :=
  Prod.ext_iff.1 ((m.isValid_pieces s).injOn_coupon (x₁ := (c, p)) (x₂ := (c', p')) hp hp' h)

/-- The free ends do not move. -/
lemma band_free {σ : G.Strand} {u : ℝ} (h : IsFreeParam G σ u) (s : ℝ) :
    m.band σ (s, u) = G.band σ u := by
  obtain ⟨i, b, rfl, rfl, hb⟩ := h
  obtain ⟨η, hη, hfix⟩ := m.fixed_ends
  exact hfix i b hb s _ (arcEnd_mem_Icc b) (by simpa using hη)

/-- Apart from the free ends the strands stay in the cube. -/
lemma band_proj_mem {σ : G.Strand} {u : ℝ} (hu : u ∈ G.domain σ) (h : ¬IsFreeParam G σ u)
    (s : ℝ) : (m.band σ (s, u)).proj ∈ modelBox := by
  rcases σ with i | i
  · exact m.loop_mem i s u
  by_cases hi : u ∈ Ioo (0 : ℝ) 1
  · exact m.edge_mem i s u hi
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, u = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd ⟨h0, h1⟩ hi
  obtain ⟨⟨c, q⟩, hx⟩ := not_not.1 fun hn =>
    h ⟨i, b, rfl, rfl, (m.not_isAttached_iff s i b).1 hn⟩
  show (m.edge i (s, _)).proj ∈ modelBox
  rw [show (m.edge i (s, ((b : ℕ) : ℝ))).proj = m.coupon c (s, (G.label c).portPoint q) from hx]
  exact m.coupon_mem c s _ ((G.label c).portPoint_mem q)

include m in
/-- The numberings of the last tangle, under which its free ends are those of the first. -/
lemma exists_equiv_one :
    ∃ (eL : Fin G.numLoops ≃ Fin G'.numLoops) (eE : Fin G.numEdges ≃ Fin G'.numEdges)
      (eC : Fin G.numCoupons ≃ Fin G'.numCoupons),
      (∀ i, G'.loopColour (eL i) = G.loopColour i) ∧
      (∀ i, G'.edgeColour (eE i) = G.edgeColour i) ∧ (∀ c, G'.label (eC c) = G.label c) ∧
      (∀ i t, G'.loop (eL i) t = m.loop i (1, t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G'.edge (eE i) t = m.edge i (1, t)) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G'.coupon (eC c) p = m.coupon c (1, p)) ∧
      ∀ i b, IsFreeEnd G' (eE i) b ↔ IsFreeEnd G i b := by
  obtain ⟨eL, eE, eC, hκl, hκ, hlab, hl, he, hc⟩ := m.hasPieces_one
  exact ⟨eL, eE, eC, hκl, hκ, hlab, hl, he, hc, fun i b =>
    (G'.not_isAttached_iff (P := m.pieces 1) eE eC hlab he hc i b).symm.trans
      (m.not_isAttached_iff 1 i b)⟩

include m in
/-- A motion can be run backwards. -/
lemma nonempty_symm : Nonempty (Motion G' G) := by
  obtain ⟨eL, eE, eC, hκl, hκ, hlab, hl, he, hc, hfree⟩ := m.exists_equiv_one
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) := by fun_prop
  have hrev' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (1 - p.1, p.2) := by fun_prop
  refine ⟨{
    loop := fun i p => m.loop (eL.symm i) (1 - p.1, p.2)
    edge := fun i p => m.edge (eE.symm i) (1 - p.1, p.2)
    coupon := fun c p => m.coupon (eC.symm c) (1 - p.1, p.2)
    smooth_loop := fun i => (m.smooth_loop _).comp hrev.contMDiff
    smooth_edge := fun i => (m.smooth_edge _).comp hrev.contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩
    smooth_coupon := fun c => (m.smooth_coupon _).comp hrev'.contMDiff
    exists_tangle := fun s => ?_
    loop_zero := fun i t => ?_
    edge_zero := fun i t ht => ?_
    coupon_zero := fun c p hp => ?_
    numEnds_eq := m.numEnds_eq.symm
    hasPieces_one := ?_
    loop_mem := fun i s t => m.loop_mem _ _ t
    edge_mem := fun i s t ht => m.edge_mem _ _ t ht
    coupon_mem := fun c s p hp => m.coupon_mem _ _ p hp
    fixed_ends := ?_ }⟩
  · obtain ⟨S, hn, eL', eE', eC', hκl', hκ', hlab', hl', he', hc'⟩ := m.exists_tangle (1 - s)
    exact ⟨S, hn.trans m.numEnds_eq.symm, eL.symm.trans eL', eE.symm.trans eE',
      eC.symm.trans eC', fun i => by simp [hκl', ← hκl], fun i => by simp [hκ', ← hκ],
      fun c => by simp [hlab', ← hlab], fun i t => hl' _ t, fun i t ht => he' _ t ht,
      fun c p hp => hc' _ p hp⟩
  · simp [← hl]
  · simp [← he _ t ht]
  · simp [← hc _ p hp]
  · refine ⟨eL.symm, eE.symm, eC.symm, fun i => by simp [← hκl], fun i => by simp [← hκ],
      fun c => by simp [← hlab], fun i t => by simp [m.loop_zero],
      fun i t ht => by simp [m.edge_zero _ t ht], fun c p hp => by simp [m.coupon_zero _ p hp]⟩
  · obtain ⟨η, hη, hfix⟩ := m.fixed_ends
    refine ⟨η, hη, fun i b hb s t ht hlt => ?_⟩
    obtain ⟨j, rfl⟩ := eE.surjective i
    have hj := (hfree j b).1 hb
    simp only [Equiv.symm_apply_apply]
    rw [hfix j b hj (1 - s) t ht hlt, he j t ht, hfix j b hj 1 t ht hlt]

end Motion

end Canon.Skein.RibbonTangle

end
