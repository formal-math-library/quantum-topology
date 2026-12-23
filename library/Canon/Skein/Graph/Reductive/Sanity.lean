import Canon.Skein.Graph.Reductive
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.RingQuot
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

open Set

universe v

namespace ArcMarkedSurface

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings ManifoldGraph

section StatedWebs

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (𝓝 F) in
/-- The empty diagram (no vertices, edges, circles or crossings). -/
def emptyA2Diagram : WithCrossings 𝓝 F (Neg.neg : SignType → SignType) where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem c := c.elim (fun i => i.elim0) (fun j => j.elim0)
  cell_inj c := c.elim (fun i => i.elim0) (fun j => j.elim0)
  valence_ne_two _ hv := hv.elim
  valence_ext _ hv := hv.elim
  label c := c.elim (fun i => i.elim0) (fun j => j.elim0)
  involutive := neg_neg
  label_not c := c.elim (fun i => i.elim0) (fun j => j.elim0)
  X := ∅
  X_subset := empty_subset _
  over p := p.1.elim0
  card_strand _ hx := hx.elim
  opposite p := p.1.elim0
  transverse p := p.1.elim0

/-- The empty diagram has empty support. -/
theorem support_emptyA2Diagram : (emptyA2Diagram 𝓝 F).support = ∅ := by
  simp only [ManifoldGraph.support, union_empty_iff]
  exact ⟨rfl, iUnion_eq_empty.2 fun c => c.elim (fun i => i.elim0) (fun j => j.elim0)⟩

/-- The empty stated web of `Σ` (no ends). -/
def emptyStatedWeb (S : ArcMarkedSurface 𝓝 F) : S.StatedA2Web where
  ends := ∅
  ends_mem x hx := absurd hx (Finset.notMem_empty x)
  sign _ := 0
  web := ⟨emptyA2Diagram 𝓝 F, by rw [Finset.coe_empty]; exact ⟨empty_inter _,
    fun c => c.elim (fun i => i.elim0) (fun j => j.elim0), fun p => p.1.elim0,
    fun _ hv => hv.1.elim⟩⟩
  state _ := 0
  height _ := 0
  height_injOn _ x hx := absurd hx.1 (Finset.notMem_empty x)

variable {S : ArcMarkedSurface 𝓝 F}

/-- The ends of a stated web are exactly the external vertices of its A2-web, `B = V ∩ ∂Σ`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.coe_ends (W : S.StatedA2Web) :
    (W.ends : Set F) = W.web.1.V ∩ 𝓝.boundary F :=
  W.web.2.1.symm

/-- Every stated web is isotopic to itself (the constant isotopy).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.Isotopic.refl (W : S.StatedA2Web) : W.Isotopic W := by
  refine ⟨fun _ => Homeomorph.refl F, continuous_snd, rfl, fun _ _ _ => rfl,
    fun _ _ => image_id _, image_id _, image_id _, Equiv.refl _, fun _ => false,
    fun c => ⟨id, ?_, image_id _, fun _ _ => rfl⟩,
    fun c b => by simp only [Equiv.refl_apply, Bool.xor_false],
    fun i j b h _ => ?_, image_id _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => Iff.rfl⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte] using strictMonoOn_id
  · obtain rfl := Sum.inl_injective h
    simp only [Bool.xor_false]

/-- Isotopy of stated webs is a bijection on ends: isotopic stated webs have equally many ends.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.Isotopic.card_ends {W W' : S.StatedA2Web} (h : W.Isotopic W') :
    W.ends.card = W'.ends.card := by
  classical
  obtain ⟨h, -, -, -, -, -, -, -, -, -, -, -, he, -⟩ := h
  have : W'.ends = W.ends.image (h 1) := Finset.coe_injective (by rw [Finset.coe_image, he])
  rw [this, Finset.card_image_of_injective _ (h 1).injective]

/-- Isotopy of stated webs is a bijection on cells: isotopic stated webs have equally many edges
and circles, so a web with a cell is not isotopic to the empty web.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.not_isotopic_emptyStatedWeb {W : S.StatedA2Web}
    (hW : 0 < W.web.1.nE + W.web.1.nC) : ¬ W.Isotopic (emptyStatedWeb S) := by
  rintro ⟨-, -, -, -, -, -, -, σ, -⟩
  have := Fintype.card_congr σ
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  exact hW.ne' this

/-- Stacking a stated web `W` over the empty web gives `W`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.isStacking_emptyStatedWeb (W : S.StatedA2Web) :
    W.IsStacking W (emptyStatedWeb S) := by
  have hV : W.web.1.V ⊆ W.web.1.support := subset_union_left
  have hpath : ∀ c, ∀ s ∈ W.web.1.dom c, W.web.1.path c s ∈ W.web.1.support := fun c s hs =>
    mem_union_right _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ hs⟩)
  have h0 : (emptyStatedWeb S).web.1.support = ∅ := support_emptyA2Diagram
  have hV0 : (emptyStatedWeb S).web.1.V = ∅ := rfl
  have hX0 : (emptyStatedWeb S).web.1.X = ∅ := rfl
  have hE0 : (emptyStatedWeb S).ends = ∅ := rfl
  have hself : AgreesOff ∅ W.web.1.1 W.web.1.1 := ⟨rfl, rfl, fun c s _ _ => ⟨c, false, id, 1,
    one_pos, strictMonoOn_id,
    fun _ ht => ht.1, fun _ _ => rfl, fun _ => by simp only [Bool.xor_false]⟩⟩
  refine ⟨h0 ▸ hself, h0 ▸ hself, ⟨?_, ?_, fun c => c.elim (fun i => i.elim0) (fun j => j.elim0)⟩,
    ⟨?_, ?_, fun c s hs hs' => (hs' (hpath c s hs)).elim⟩, ?_, fun p hp => ?_,
    fun _ _ => rfl, fun x hx => by rw [hX0] at hx; exact hx.elim, ?_,
    Finset.disjoint_empty_right _, fun _ _ => ⟨rfl, rfl⟩, fun x hx => ?_, fun b => ⟨?_, ?_, ?_⟩⟩
  · simp only [h0, empty_sdiff, sdiff_self]
  · simp only [hV0, empty_sdiff, sdiff_eq_empty.2 hV]
  · simp only [h0, empty_sdiff, sdiff_self]
  · simp only [hV0, empty_sdiff, sdiff_eq_empty.2 hV]
  · simp only [hX0, h0, inter_empty, union_empty]
  · rw [h0, inter_empty] at hp; exact hp.elim
  · simp only [hE0, Finset.coe_empty, union_empty]
  · exact absurd hx (Finset.notMem_empty x)
  · exact fun x _ y hy => absurd hy.1 (Finset.notMem_empty y)
  · exact fun _ _ _ _ => Iff.rfl
  · exact fun x hx => absurd hx.1 (Finset.notMem_empty x)

/-- Stacking takes the disjoint union of the ends: `|B| = |B₁| + |B₂|`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsStacking.card_ends {W W₁ W₂ : S.StatedA2Web} (h : W.IsStacking W₁ W₂) :
    W.ends.card = W₁.ends.card + W₂.ends.card := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, he, hd, -⟩ := h
  rw [← Finset.card_union_of_disjoint hd]
  exact congrArg Finset.card (Finset.coe_injective (by rw [Finset.coe_union]; exact he))

/-- Stacking on the empty web keeps the over/under information at every crossing of the top web:
`W₁ · ∅` has the over rays of `W₁` at each crossing of `W₁`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsStacking.overRays_of_emptyStatedWeb {W W₁ : S.StatedA2Web}
    (h : W.IsStacking W₁ (emptyStatedWeb S)) :
    ∀ x ∈ W₁.web.1.X, W.web.1.overRays x = W₁.web.1.overRays x :=
  h.2.2.2.2.2.2.1

/-- (B1) keeps the height order of the edge: each end of the edge of `x` off the half-disc lies
below both ends of the fork or above both.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsBadEndSplitting.consecutive {φ : ℂ → F} {W W' : S.StatedA2Web} {x : F}
    (h : W.IsBadEndSplitting φ W' x) :
    ∃ y ∈ ↑W'.ends ∩ φ '' halfDisc, ∃ z ∈ ↑W'.ends ∩ φ '' halfDisc, W'.height y < W'.height z ∧
      ∀ b, x ∈ range (S.edge b) → ∀ w ∈ ↑W'.ends ∩ range (S.edge b), w ∉ φ '' halfDisc →
        (W'.height w < W'.height y ↔ W'.height w < W'.height z) := by
  obtain ⟨hA, -, -, -, -, -, -, -, y, hy, z, hz, hyz, -, -, -, -, hc⟩ := h
  refine ⟨y, hy, z, hz, hyz, fun b hx w hw hwK => ?_⟩
  have hwU : w ∉ φ '' halfBall := fun hU =>
    hwK (image_mono (inter_subset_inter_left _ Metric.ball_subset_closedBall) hU)
  obtain ⟨-, -, -, -, -, -, hE, -⟩ := hA
  have hw' : w ∈ (W'.ends : Set F) \ φ '' halfBall := ⟨hw.1, hwU⟩
  rw [← hE] at hw'
  obtain ⟨h1, h2⟩ := hc b hx w ⟨hw'.1, hw.2⟩ hwK
  exact h1.symm.trans h2

/-- (B2) keeps the height order of the edge: no end of the edge off the half-disc lies between
the two ends of the left side.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsHeightExchange.consecutive {φ : ℂ → F} {W W₁ W₂ : S.StatedA2Web}
    (h : W.IsHeightExchange φ W₁ W₂) :
    ∃ x₁ ∈ ↑W.ends ∩ φ '' halfDisc, ∃ x₂ ∈ ↑W.ends ∩ φ '' halfDisc, W.height x₁ < W.height x₂ ∧
      ∀ b, x₁ ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ φ '' halfDisc →
        (W.height w < W.height x₁ ↔ W.height w < W.height x₂) := by
  obtain ⟨-, -, -, -, -, -, -, x₁, hx₁, x₂, hx₂, h12, -, -, -, -, -, -, -, -, -, -, -,
    y₁, hy₁, y₂, hy₂, -, -, -, -, -, hc⟩ := h
  refine ⟨x₁, hx₁, x₂, hx₂, h12, fun b hb w hw hwK => ⟨fun h1 => h1.trans h12, fun h2 => ?_⟩⟩
  refine lt_of_le_of_ne (not_lt.1 fun h1 => (hc b hb w hw hwK).2.2 ⟨h1, h2⟩) fun he => hwK ?_
  rw [W.height_injOn b hw ⟨hx₁.1, hb⟩ he]
  exact hx₁.2

/-- (B3) keeps the height order of the edge: no end of the edge off the half-disc lies between
the two ends of the fork.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsEqualStateFork.consecutive {φ : ℂ → F} {W : S.StatedA2Web}
    (h : W.IsEqualStateFork φ) :
    ∃ y ∈ ↑W.ends ∩ φ '' halfDisc, ∃ z ∈ ↑W.ends ∩ φ '' halfDisc, y ≠ z ∧
      ∀ b, y ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ φ '' halfDisc →
        ¬ (W.height y < W.height w ∧ W.height w < W.height z) := by
  obtain ⟨-, -, -, y, hy, z, hz, hyz, -, -, -, hc⟩ := h
  exact ⟨y, hy, z, hz, hyz, fun b hb w hw hwK h12 =>
    lt_asymm h12.1 ((hc b hb w hw hwK).2 h12.2)⟩

/-- (B4) keeps the height order of the edge: no end of the edge off the half-disc lies between
the lowest and the highest end of the tripod.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.IsBoundaryTripod.consecutive {φ : ℂ → F} {W W' : S.StatedA2Web}
    (h : W.IsBoundaryTripod φ W') :
    ∃ x ∈ ↑W.ends ∩ φ '' halfDisc, ∃ z ∈ ↑W.ends ∩ φ '' halfDisc, W.height x < W.height z ∧
      ∀ b, x ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ φ '' halfDisc →
        ¬ (W.height x < W.height w ∧ W.height w < W.height z) := by
  obtain ⟨-, -, -, -, -, x, hx, y, -, z, hz, hxy, hyz, -, -, -, -, -, -, hc⟩ := h
  exact ⟨x, hx, z, hz, hxy.trans hyz, fun b hb w hw hwK h12 =>
    (hc b hb w hw hwK).elim (fun h1 => lt_asymm h1 h12.1) fun h2 => lt_asymm h2 h12.2⟩

/-- Stated webs with the same diagram, the same ends and the same markings, states and heights on
the ends are isotopic (the constant isotopy); the data off the ends plays no role.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.isotopic_of_web_eq {W W' : S.StatedA2Web} (hD : W.web.1 = W'.web.1)
    (he : W.ends = W'.ends) (hs : ∀ x ∈ W.ends, W'.sign x = W.sign x ∧ W'.state x = W.state x)
    (hh : ∀ x ∈ W.ends, W'.height x = W.height x) : W.Isotopic W' := by
  obtain ⟨B, hB, ε, ⟨D, hDw⟩, σ, h, hinj⟩ := W
  obtain ⟨B', hB', ε', ⟨D', hDw'⟩, σ', h', hinj'⟩ := W'
  obtain rfl : D = D' := hD
  obtain rfl : B = B' := he
  refine ⟨fun _ => Homeomorph.refl F, continuous_snd, rfl, fun _ _ _ => rfl,
    fun _ _ => image_id _, image_id _, image_id _, Equiv.refl _, fun _ => false,
    fun c => ⟨id, ?_, image_id _, fun _ _ => rfl⟩,
    fun c b => by simp only [Equiv.refl_apply, Bool.xor_false],
    fun i j b h _ => ?_, image_id _, fun x hx => hs x hx, fun b x hx y hy => ?_⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte] using strictMonoOn_id
  · obtain rfl := Sum.inl_injective h
    simp only [Bool.xor_false]
  · have e₁ : h' x = h x := hh x hx.1
    have e₂ : h' y = h y := hh y hy.1
    change h x < h y ↔ h' x < h' y
    rw [e₁, e₂]

/-- A diagram isotopy of `Σ` fixing `∂Σ` (the isotopy of the A2-web space) is an isotopy of stated
webs with the same ends, markings, states and heights.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.isotopic_of_isotopic {W W' : S.StatedA2Web}
    (hD : WithCrossings.Isotopic W.web.1 W'.web.1) (he : W.ends = W'.ends)
    (hs : ∀ x ∈ W.ends, W'.sign x = W.sign x ∧ W'.state x = W.state x)
    (hh : ∀ x ∈ W.ends, W'.height x = W.height x) : W.Isotopic W' := by
  obtain ⟨h, hl, hX, hover⟩ := hD
  have hfix : ∀ x ∈ W.ends, h.toFun 1 x = x := fun x hx => by
    obtain ⟨b, s, -, -, rfl⟩ := W.ends_mem x hx
    exact h.fix_boundary 1 _ (S.edge_mem b s)
  have himg : ∀ (t : unitInterval) (T : Set F), T ⊆ 𝓝.boundary F → h.toFun t '' T = T :=
    fun t T hT => (image_congr fun x hx => h.fix_boundary t x (hT hx)).trans (image_id T)
  refine ⟨h.toFun, h.continuous_uncurry, h.toFun_zero, fun t x hx => h.fix_boundary t x hx.1,
    fun t b => himg t _ (range_subset_iff.2 (S.edge_mem b)), h.image_V, hX, h.σ, h.rev,
    h.reparam, hl, hover, ?_, fun x hx => ?_, fun b x hx y hy => ?_⟩
  · refine (himg 1 _ fun x hx => ?_).trans (congrArg _ he)
    obtain ⟨b, s, -, -, rfl⟩ := W.ends_mem x hx
    exact S.edge_mem b s
  · rw [hfix x hx]; exact hs x hx
  · rw [hfix x hx.1, hfix y hy.1, hh x hx.1, hh y hy.1]

/-- End slide: a path of homeomorphisms of `Σ` from the identity that fixes `∂Σ` only off the
boundary edges and maps each edge onto itself, so that it may move the ends along their edges,
carries a stated web `W` to an isotopic one `W'` (its transport: cells composed with `h 1`, ends
`h 1 '' B`, markings, states and heights carried along).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem StatedA2Web.Isotopic.of_slide {W W' : S.StatedA2Web} (h : unitInterval → F ≃ₜ F)
    (hc : Continuous fun p : unitInterval × F ↦ h p.1 p.2) (h0 : h 0 = Homeomorph.refl F)
    (hfix : ∀ t, ∀ x ∈ 𝓝.boundary F \ ⋃ b, range (S.edge b), h t x = x)
    (hedge : ∀ t b, h t '' range (S.edge b) = range (S.edge b))
    (hV : h 1 '' W.web.1.V = W'.web.1.V) (hX : h 1 '' W.web.1.X = W'.web.1.X)
    (σ : Fin W.web.1.nE ⊕ Fin W.web.1.nC ≃ Fin W'.web.1.nE ⊕ Fin W'.web.1.nC)
    (hdom : ∀ c, W'.web.1.dom (σ c) = W.web.1.dom c)
    (hpath : ∀ c, ∀ s ∈ W.web.1.dom c, W'.web.1.path (σ c) s = h 1 (W.web.1.path c s))
    (hlabel : ∀ c b, W'.web.1.label (σ c) b = W.web.1.label c b)
    (hover : ∀ i j b, σ (.inl i) = .inl j → W'.web.1.over (j, b) = W.web.1.over (i, b))
    (hends : h 1 '' ↑W.ends = ↑W'.ends)
    (hs : ∀ x ∈ W.ends, W'.sign (h 1 x) = W.sign x ∧ W'.state (h 1 x) = W.state x)
    (hh : ∀ x ∈ W.ends, W'.height (h 1 x) = W.height x) : W.Isotopic W' := by
  refine ⟨h, hc, h0, hfix, hedge, hV, hX, σ, fun _ => false, fun c => ⟨id, ?_, ?_, fun s hs =>
    (hpath c s hs).symm⟩, fun c b => by simp only [Bool.xor_false, hlabel],
    fun i j b hij _ => by simp only [Bool.xor_false, hover i j b hij], hends, hs,
    fun b x hx y hy => ?_⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte] using strictMonoOn_id
  · rw [image_id, hdom]
  · rw [hh x hx.1, hh y hy.1]

variable (S) in
/-- The stated web without ends on an A2-web `D` of `Σ` without ends. -/
def endlessStatedWeb (ε : F → SignType)
    (D : Subtype (IsA2Web (I := 𝓝) ((∅ : Finset F) : Set F) ε)) : S.StatedA2Web where
  ends := ∅
  ends_mem x hx := absurd hx (Finset.notMem_empty x)
  sign := ε
  web := D
  state _ := 0
  height _ := 0
  height_injOn _ x hx := absurd hx.1 (Finset.notMem_empty x)

end StatedWebs

end ArcMarkedSurface

namespace Kuperberg

open ArcMarkedSurface LabeledManifoldGraph LabeledManifoldGraph.WithCrossings Metric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {S : ArcMarkedSurface 𝓝 F}
  {o : ManifoldOrientation 𝓝 F} {R : Type*} [CommRing R] {t : Rˣ}
  {A A' : Type v} [Ring A] [Algebra R A] [Ring A'] [Algebra R A']

/-- Two SL₃ stated skein algebras of `Σ` are isomorphic by an algebra isomorphism matching the
classes of stated webs.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.exists_algEquiv (P : SLThreeStatedSkeinAlgebra S o R t A)
    (P' : SLThreeStatedSkeinAlgebra S o R t A') :
    ∃ e : A ≃ₐ[R] A', ∀ W, e (P.of W) = P'.of W := by
  obtain ⟨φ, hφ⟩ := P.exists_lift A' P'.of P'.isSkeinMap
  obtain ⟨ψ, hψ⟩ := P'.exists_lift A P.of P.isSkeinMap
  have h₁ : φ.comp ψ = AlgHom.id R A' := AlgHom.ext_of_adjoin_eq_top P'.adjoin_eq_top (by
    rintro _ ⟨W, rfl⟩
    simp only [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply])
  have h₂ : ψ.comp φ = AlgHom.id R A := AlgHom.ext_of_adjoin_eq_top P.adjoin_eq_top (by
    rintro _ ⟨W, rfl⟩
    simp only [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply])
  exact ⟨AlgEquiv.ofAlgHom φ ψ h₁ h₂, hφ⟩

/-- Stacking convention: `[W₁] · [W₂] = [W]` for `W` the web `W₁` stacked on top of `W₂`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_mul_of (P : SLThreeStatedSkeinAlgebra S o R t A)
    {W W₁ W₂ : S.StatedA2Web} (h : W.IsStacking W₁ W₂) : P.of W₁ * P.of W₂ = P.of W :=
  P.isSkeinMap.2.2.2 W W₁ W₂ h

/-- Degenerate case: the class of the empty stated web is `1`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_emptyStatedWeb (P : SLThreeStatedSkeinAlgebra S o R t A) :
    P.of (emptyStatedWeb S) = 1 :=
  P.isSkeinMap.2.2.1 _ support_emptyA2Diagram

/-- Stacking a stated web over the empty web multiplies its class by `[∅]`: `[W] · [∅] = [W]`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_mul_of_emptyStatedWeb
    (P : SLThreeStatedSkeinAlgebra S o R t A) (W : S.StatedA2Web) :
    P.of W * P.of (emptyStatedWeb S) = P.of W :=
  P.isSkeinMap.2.2.2 _ _ _ W.isStacking_emptyStatedWeb

/-- The relations of A2-webs hold for stated webs with any states, in the parameter
`Kuperberg.interiorParameter t`. -/
theorem SLThreeStatedSkeinAlgebra.sum_eq_zero (P : SLThreeStatedSkeinAlgebra S o R t A)
    {B : Finset F}
    (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
    {ε : F → SignType} (σ : F → Fin 3) {h : F → ℝ} (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
    {x : Subtype (IsA2Web (I := 𝓝) (B : Set F) ε) →₀ R}
    (hx : x ∈ a2Relations 𝓝 R (interiorParameter t) o (B : Set F) ε) :
    x.sum (fun D c => c • P.of ⟨B, hB, ε, D, σ, h, hh⟩) = 0 :=
  P.isSkeinMap.2.1.1 B hB ε σ h hh x hx

/-- Kuperberg's circle relation holds for stated webs: a trivial circle is `q_K + 1 + q_K⁻¹`,
`q_K = t⁶` Kuperberg's `q` (`q_K = q²` in Higgins' letters, so this is `[3] = q² + 1 + q⁻²`).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_circle (P : SLThreeStatedSkeinAlgebra S o R t A)
    (B : Finset F)
    (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
    (ε : F → SignType) (σ : F → Fin 3) (h : F → ℝ) (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
    (φ : ℂ → F)
    (D D' : Subtype (IsA2Web (I := 𝓝) (B : Set F) ε)) (hφ : IsOrientedEmbeddedDisc o φ)
    (hDD' : AgreeOffDisc φ D.1 D'.1) (hD : IsBlob φ D.1 0 0 0)
    (hD' : D'.1.support ∩ φ '' closedBall 0 1 = ∅) :
    P.of ⟨B, hB, ε, D, σ, h, hh⟩ =
      ((t : R) ^ 6 + 1 + (↑t⁻¹ : R) ^ 6) • P.of ⟨B, hB, ε, D', σ, h, hh⟩ := by
  have hx := P.sum_eq_zero hB σ hh (Or.inl (Or.inl (Or.inl ⟨φ, D, D', hφ, hDD', hD, hD', rfl⟩)))
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)] at hx
  simp only [Finsupp.sum_single_index, zero_smul, one_smul, sub_eq_zero] at hx
  rw [hx, interiorParameter, inv_inv]
  congr 1
  ring

/-- Kuperberg's bigon relation holds for stated webs: a bigon is `-[2] = -(q + q⁻¹)` times an edge,
in Higgins' letters `q = t³`. -/
theorem SLThreeStatedSkeinAlgebra.of_bigon (P : SLThreeStatedSkeinAlgebra S o R t A)
    {B : Finset F}
    (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
    {ε : F → SignType} (σ : F → Fin 3) {h : F → ℝ} (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
    {φ : ℂ → F} {D D' : Subtype (IsA2Web (I := 𝓝) (B : Set F) ε)}
    (hφ : IsOrientedEmbeddedDisc o φ) (hDD' : AgreeOffDisc φ D.1 D'.1) (hD : IsBlob φ D.1 2 0 2)
    (hD' : IsArcs φ D'.1) :
    P.of ⟨B, hB, ε, D, σ, h, hh⟩ =
      -((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) • P.of ⟨B, hB, ε, D', σ, h, hh⟩ := by
  have hx := P.sum_eq_zero hB σ hh (Or.inl (Or.inl (Or.inr ⟨φ, D, D', hφ, hDD', hD, hD', rfl⟩)))
  rw [Finsupp.sum_add_index' (fun a => zero_smul R (P.of ⟨B, hB, ε, a, σ, h, hh⟩))
    (fun _ _ _ => add_smul _ _ _)] at hx
  simp only [Finsupp.sum_single_index, zero_smul, one_smul] at hx
  rw [eq_neg_of_add_eq_zero_left hx, interiorParameter, inv_inv, neg_smul, add_comm]

/-- The relation at a crossing of sign `s`: it is `t ^ (2 * s)` times the web without the crossing
plus `t ^ (-s)` times the web with two vertices.  For a positive crossing these are Higgins' factors
`q^(2/3)` and `q^(-1/3)`. -/
theorem SLThreeStatedSkeinAlgebra.of_crossing (P : SLThreeStatedSkeinAlgebra S o R t A)
    {B : Finset F}
    (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
    {ε : F → SignType} (σ : F → Fin 3) {h : F → ℝ} (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
    {φ : ℂ → F} {D D₁ D₂ : Subtype (IsA2Web (I := 𝓝) (B : Set F) ε)} {s : SignType}
    (hφ : IsOrientedEmbeddedDisc o φ) (hD₁ : AgreeOffDisc φ D.1 D₁.1)
    (hD₂ : AgreeOffDisc φ D.1 D₂.1) (hD : IsBlob φ D.1 1 1 4) (hs : CrossingSign φ D.1 s)
    (h₁ : IsArcs φ D₁.1) (h₂ : IsBlob φ D₂.1 2 0 4) :
    P.of ⟨B, hB, ε, D, σ, h, hh⟩ =
      (↑(t ^ (2 * (s : ℤ))) : R) • P.of ⟨B, hB, ε, D₁, σ, h, hh⟩ +
        (↑(t ^ (-(s : ℤ))) : R) • P.of ⟨B, hB, ε, D₂, σ, h, hh⟩ := by
  have hx := P.sum_eq_zero hB σ hh
    (Or.inr ⟨φ, D, D₁, D₂, s, hφ, hD₁, hD₂, hD, hs, h₁, h₂, rfl⟩)
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
    Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)] at hx
  simp only [Finsupp.sum_single_index, zero_smul, one_smul] at hx
  rw [sub_sub, sub_eq_zero] at hx
  rw [hx, interiorParameter, inv_zpow', inv_zpow', neg_mul, neg_neg]

/-- Removing a positive kink multiplies a web by `t⁸ = q^(8/3)`: without the crossing the kink is a
trivial circle beside the strand, and with two vertices instead it is a strand with a bigon. -/
theorem SLThreeStatedSkeinAlgebra.of_positive_kink (P : SLThreeStatedSkeinAlgebra S o R t A)
    {B : Finset F}
    (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
    {ε : F → SignType} (σ : F → Fin 3) {h : F → ℝ} (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
    {φ φ₁ φ₂ : ℂ → F} {D D₁ D₂ D₀ : Subtype (IsA2Web (I := 𝓝) (B : Set F) ε)}
    (hφ : IsOrientedEmbeddedDisc o φ) (hD₁ : AgreeOffDisc φ D.1 D₁.1)
    (hD₂ : AgreeOffDisc φ D.1 D₂.1) (hD : IsBlob φ D.1 1 1 4) (hs : CrossingSign φ D.1 1)
    (h₁ : IsArcs φ D₁.1) (h₂ : IsBlob φ D₂.1 2 0 4)
    (hφ₁ : IsOrientedEmbeddedDisc o φ₁) (hD₁₀ : AgreeOffDisc φ₁ D₁.1 D₀.1)
    (hc : IsBlob φ₁ D₁.1 0 0 0) (hc₀ : D₀.1.support ∩ φ₁ '' closedBall 0 1 = ∅)
    (hφ₂ : IsOrientedEmbeddedDisc o φ₂) (hD₂₀ : AgreeOffDisc φ₂ D₂.1 D₀.1)
    (hb : IsBlob φ₂ D₂.1 2 0 2) (hb₀ : IsArcs φ₂ D₀.1) :
    P.of ⟨B, hB, ε, D, σ, h, hh⟩ = (t : R) ^ 8 • P.of ⟨B, hB, ε, D₀, σ, h, hh⟩ := by
  rw [P.of_crossing hB σ hh hφ hD₁ hD₂ hD hs h₁ h₂,
    P.of_circle B hB ε σ h hh φ₁ D₁ D₀ hφ₁ hD₁₀ hc hc₀, P.of_bigon hB σ hh hφ₂ hD₂₀ hb hb₀,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  have ht : (t : R) * ↑t⁻¹ = 1 := t.mul_inv
  have e₁ : ((t ^ (2 * ((1 : SignType) : ℤ)) : Rˣ) : R) = (t : R) ^ 2 := by
    rw [SignType.coe_one, mul_one]; norm_cast
  have e₂ : ((t ^ (-((1 : SignType) : ℤ)) : Rˣ) : R) = ↑t⁻¹ := by
    rw [SignType.coe_one, zpow_neg_one]
  rw [e₁, e₂]
  linear_combination ((↑t⁻¹ : R) ^ 4 * ((t : R) * ↑t⁻¹ + 1) - (t : R) ^ 2) * ht

/-- Two strands that come from one vertex and leave the surface at neighbouring ends in the wrong
order are `-q = -t³` times those with the states exchanged: the web with two vertices has a bigon
then, which is `-(q + q⁻¹)` times a strand. -/
theorem SLThreeStatedSkeinAlgebra.of_heightExchange_of_bigon
    (P : SLThreeStatedSkeinAlgebra S o R t A) {b : S.Edge} {φ : ℂ → F} {W W₁ W₂ : S.StatedA2Web}
    (hφ : S.IsPositiveHalfDisc o b φ) (hW : W.IsHeightExchange φ W₁ W₂)
    (hW₂ : P.of W₂ = -((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3) • P.of W₁) :
    P.of W = -(t : R) ^ 3 • P.of W₁ := by
  have e : ((t ^ (-3 : ℤ) : Rˣ) : R) = (↑t⁻¹ : R) ^ 3 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, inv_zpow']
    rfl
  rw [P.isSkeinMap.2.1.2.2.2.1 b φ W W₁ W₂ hφ hW, hW₂, e, ← add_smul]
  congr 1
  ring

/-- The factors at the boundary and those inside the surface fit together.  Cut a circle along an
arc.  Both halves are arcs with two ends on one edge.  The end at which an arc enters the surface,
with a state of value `i`, is split into a fork, with the factor `(-1) ^ i * t ^ (8 - 3 * i)`.  Then
the three leaving ends are put in order, each exchange of two of them giving `-t³`, and the tripod
gives `t⁻¹⁵`.  On one side of the cut the heights of the ends run against the edge; so the arc there
has a positive kink beside the edge, whose factor is computed from the relations inside the surface,
in the parameter `Kuperberg.interiorParameter t`.  The sum over the three states is `t⁶ + 1 + t⁻⁶`,
the value of the circle.  Only the factors are compared here; no webs are drawn. -/
theorem sum_halfCircle (t : ℚˣ) :
    ∑ i : Fin 3, (-1) ^ stateValue i * (t : ℚ) ^ (8 - 3 * stateValue i) *
        (-(t : ℚ) ^ 3) ^ (1 - stateValue i) * (t : ℚ) ^ (-15 : ℤ) *
      ((interiorParameter t : ℚ) ^ (-2 : ℤ) * ((t : ℚ) ^ 6 + 1 + (t : ℚ)⁻¹ ^ 6) -
        interiorParameter t * ((t : ℚ) ^ 3 + (t : ℚ)⁻¹ ^ 3)) *
      ((-1) ^ (-stateValue i) * (t : ℚ) ^ (8 - 3 * -stateValue i) *
        (-(t : ℚ) ^ 3) ^ (1 - stateValue i) * (t : ℚ) ^ (-15 : ℤ)) =
      (t : ℚ) ^ 6 + 1 + (t : ℚ)⁻¹ ^ 6 := by
  have ht : (t : ℚ) ≠ 0 := t.ne_zero
  have e : ((interiorParameter t : ℚˣ) : ℚ) = (t : ℚ)⁻¹ := by
    rw [interiorParameter, Units.val_inv_eq_inv_val]
  rw [e, Fin.sum_univ_three]
  norm_num [stateValue, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The map: Kuperberg's A2 web space of `Σ` with no ends, `A₂(Σ, ∅, R)`, maps `R`-linearly
to the SL₃ stated skein algebra, `[D] ↦ [D as a stated web without ends]`: isotopic diagrams and
Kuperberg's relations go to equal classes.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
def SLThreeStatedSkeinAlgebra.ofWebSpace (P : SLThreeStatedSkeinAlgebra S o R t A)
    (ε : F → SignType) :
    A2WebSpace 𝓝 R (interiorParameter t) o ((∅ : Finset F) : Set F) ε →ₗ[R] A :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun D => P.of (S.endlessStatedWeb ε D)) (by
    rw [Submodule.span_le]
    rintro x (⟨D, D', hDD', rfl⟩ | hx)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, sub_eq_zero]
      exact P.isSkeinMap.1 _ _ (StatedA2Web.isotopic_of_isotopic hDD' rfl
        (fun x hx => absurd hx (Finset.notMem_empty x))
        fun x hx => absurd hx (Finset.notMem_empty x))
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_apply]
      exact P.isSkeinMap.2.1.1 ∅ _ ε _ _ _ x hx)

/-- The map sends the class of an A2-web `D` without ends to the class of the stated web
without ends on `D`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.ofWebSpace_mk (P : SLThreeStatedSkeinAlgebra S o R t A)
    (ε : F → SignType) (D : Subtype (IsA2Web (I := 𝓝) ((∅ : Finset F) : Set F) ε)) :
    P.ofWebSpace ε (Submodule.Quotient.mk (Finsupp.single D 1)) =
      P.of (S.endlessStatedWeb ε D) := by
  rw [ofWebSpace, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- Surjectivity: with no boundary edges every stated web has no ends and the
map `A₂(Σ, ∅, R) → A` is onto, given general position (each product `[W₁][W₂]` is the class of a
stacking after an isotopy of `W₁`, the existence of stackings not being proved in the library).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.ofWebSpace_surjective [IsEmpty S.Edge]
    (P : SLThreeStatedSkeinAlgebra S o R t A) (ε : F → SignType)
    (hgp : ∀ W₁ W₂ : S.StatedA2Web, ∃ W₁' W : S.StatedA2Web,
      W₁.Isotopic W₁' ∧ W.IsStacking W₁' W₂) :
    Function.Surjective (P.ofWebSpace ε) := by
  have hof : ∀ W : S.StatedA2Web, P.of W ∈ LinearMap.range (P.ofWebSpace ε) := fun W => by
    have hW : W.ends = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      (W.ends_mem x hx).elim fun b _ => isEmptyElim b
    have h2 := W.web.2
    have hD : IsA2Web (I := 𝓝) ((∅ : Finset F) : Set F) ε W.web.1 :=
      ⟨h2.1.trans (by rw [hW]), h2.2.1,
        fun p hp => absurd hp (by rw [Finset.coe_empty]; exact notMem_empty _), h2.2.2.2⟩
    refine ⟨Submodule.Quotient.mk (Finsupp.single ⟨W.web.1, hD⟩ 1), ?_⟩
    rw [ofWebSpace_mk]
    exact P.isSkeinMap.1 _ _ (StatedA2Web.isotopic_of_web_eq rfl hW.symm
      (fun x hx => absurd hx (Finset.notMem_empty x)) fun x hx => absurd hx (Finset.notMem_empty x))
  let M : Submonoid A :=
    { carrier := range P.of
      mul_mem' := by
        rintro _ _ ⟨W₁, rfl⟩ ⟨W₂, rfl⟩
        obtain ⟨W₁', W, hiso, hst⟩ := hgp W₁ W₂
        exact ⟨W, by rw [P.isSkeinMap.1 _ _ hiso, P.isSkeinMap.2.2.2 _ _ _ hst]⟩
      one_mem' := ⟨emptyStatedWeb S, P.of_emptyStatedWeb⟩ }
  have hsub : (Submonoid.closure (range P.of) : Set A) ⊆ LinearMap.range (P.ofWebSpace ε) :=
    fun a ha => by
      obtain ⟨W, rfl⟩ := (Submonoid.closure_le (S := M)).2 subset_rfl ha
      exact hof W
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro a _
  have ha : a ∈ Subalgebra.toSubmodule (Algebra.adjoin R (range P.of)) := by
    rw [P.adjoin_eq_top, Algebra.top_toSubmodule]; exact Submodule.mem_top
  rw [Algebra.adjoin_eq_span] at ha
  exact Submodule.span_le.2 hsub ha

/-- Relation (B3) at work: stacking any stated web on top of Higgins' triangle (a vertex with two
legs of equal states in a half-disc at an edge) gives a web of class `0`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_eq_zero_of_isStacking_fork
    (P : SLThreeStatedSkeinAlgebra S o R t A) {b : S.Edge} {φ : ℂ → F}
    {V W₁ W : S.StatedA2Web} (hφ : S.IsPositiveHalfDisc o b φ) (hW : W.IsEqualStateFork φ)
    (hV : V.IsStacking W₁ W) : P.of V = 0 := by
  rw [← P.isSkeinMap.2.2.2 _ _ _ hV, P.isSkeinMap.2.1.2.2.2.2.1 b φ W hφ hW, mul_zero]

/-- Higgins' Proposition 1(c) at `(a, b) = (−, +)`, through (B1) and (B4): a bad end of state `−`
split by (B1) into a source fork whose legs, with a good end `+` beside them, make the boundary
tripod `−, 0, +` of (B4), so the web is `−q^{−4/3} = −t⁻⁴` times the web without the tripod
(Lean's coefficients `(−1)^{−1} t¹¹` and `t⁻¹⁵`).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem SLThreeStatedSkeinAlgebra.of_eq_neg_inv_pow_four_smul_of_badEnd_tripod
    (P : SLThreeStatedSkeinAlgebra S o R t A) {b b' : S.Edge} {φ φ' : ℂ → F}
    {W W₁ W₂ : S.StatedA2Web} {x : F} (hφ : S.IsPositiveHalfDisc o b φ)
    (hφ' : S.IsPositiveHalfDisc o b' φ') (hW₁ : W.IsBadEndSplitting φ W₁ x)
    (hx : stateValue (W.state x) = -1) (hW₂ : W₁.IsBoundaryTripod φ' W₂) :
    P.of W = -(↑t⁻¹ : R) ^ 4 • P.of W₂ := by
  rw [P.isSkeinMap.2.1.2.2.1 b φ W W₁ x hφ hW₁, hx, P.isSkeinMap.2.1.2.2.2.2.2 b' φ' W₁ W₂ hφ' hW₂,
    smul_smul, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_neg]
  congr 2
  rw [mul_assoc, ← zpow_add, zpow_neg_one, inv_neg_one, neg_one_mul, ← zpow_natCast, inv_zpow']
  norm_num

end Kuperberg

open Topology ArcMarkedSurface Kuperberg LabeledManifoldGraph
open LabeledManifoldGraph.WithCrossings
open scoped Manifold ContDiff

namespace Kuperberg.AnnulusModel

section Universal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] (S : ArcMarkedSurface I F)
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (t : Rˣ)

/-- The relations of `IsSLThreeStatedSkeinMap` on the free algebra on stated webs: isotopy,
Kuperberg's relations, the boundary exchange move, Higgins' (B1)–(B4), `[∅] = 1` and stacking.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
inductive SkeinRel : FreeAlgebra R S.StatedA2Web → FreeAlgebra R S.StatedA2Web → Prop
  | isotopy (W W' : S.StatedA2Web) : W.Isotopic W' →
      SkeinRel (FreeAlgebra.ι R W) (FreeAlgebra.ι R W')
  | kuperberg (B : Finset F)
      (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
      (ε : F → SignType) (σ : F → Fin 3) (h : F → ℝ) (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b)))
      (x : Subtype (IsA2Web (I := I) (B : Set F) ε) →₀ R)
      (hx : x ∈ a2Relations I R (interiorParameter t) o (B : Set F) ε) :
      SkeinRel (x.sum fun D c => c • FreeAlgebra.ι R ⟨B, hB, ε, D, σ, h, hh⟩) 0
  | exchange (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsEndExchange φ W' → SkeinRel (FreeAlgebra.ι R W) (FreeAlgebra.ι R W')
  | badEnd (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) (x : F) : S.IsPositiveHalfDisc o b φ →
      W.IsBadEndSplitting φ W' x → SkeinRel (FreeAlgebra.ι R W)
        ((↑((-1) ^ stateValue (W.state x) * t ^ (8 - 3 * stateValue (W.state x))) : R) •
          FreeAlgebra.ι R W')
  | heightExchange (b : S.Edge) (φ : ℂ → F) (W W₁ W₂ : S.StatedA2Web) :
      S.IsPositiveHalfDisc o b φ → W.IsHeightExchange φ W₁ W₂ → SkeinRel (FreeAlgebra.ι R W)
        ((↑(t ^ (-3 : ℤ)) : R) • FreeAlgebra.ι R W₁ + FreeAlgebra.ι R W₂)
  | fork (b : S.Edge) (φ : ℂ → F) (W : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsEqualStateFork φ → SkeinRel (FreeAlgebra.ι R W) 0
  | tripod (b : S.Edge) (φ : ℂ → F) (W W' : S.StatedA2Web) : S.IsPositiveHalfDisc o b φ →
      W.IsBoundaryTripod φ W' → SkeinRel (FreeAlgebra.ι R W)
        ((↑(t ^ (-15 : ℤ)) : R) • FreeAlgebra.ι R W')
  | empty (W : S.StatedA2Web) : W.web.1.support = ∅ → SkeinRel (FreeAlgebra.ι R W) 1
  | stack (W W₁ W₂ : S.StatedA2Web) : W.IsStacking W₁ W₂ →
      SkeinRel (FreeAlgebra.ι R W₁ * FreeAlgebra.ι R W₂) (FreeAlgebra.ι R W)

/-- The universal SL₃ stated skein algebra: stated webs modulo the relations `SkeinRel`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
abbrev UniversalAlgebra : Type _ := RingQuot (SkeinRel S o R t)

/-- The class map of the universal SL₃ stated skein algebra.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
def universalOf (W : S.StatedA2Web) : UniversalAlgebra S o R t :=
  RingQuot.mkAlgHom R (SkeinRel S o R t) (FreeAlgebra.ι R W)

/-- The universal SL₃ stated skein algebra satisfies the laws of `SLThreeStatedSkeinAlgebra`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
def universal : SLThreeStatedSkeinAlgebra S o R t (UniversalAlgebra S o R t) where
  of := universalOf S o R t
  isSkeinMap := by
    refine ⟨fun W W' hW => RingQuot.mkAlgHom_rel R (SkeinRel.isotopy W W' hW),
      ⟨?_, fun b φ W W' hφ hW => ?_, fun b φ W W' x hφ hW => ?_,
        fun b φ W W₁ W₂ hφ hW => ?_, fun b φ W hφ hW => ?_, fun b φ W W' hφ hW => ?_⟩,
      fun W hW => ?_, fun W W₁ W₂ hW => ?_⟩
    · intro B hB ε σ h hh x hx
      have := RingQuot.mkAlgHom_rel R (SkeinRel.kuperberg (t := t) (o := o) B hB ε σ h hh x hx)
      rw [map_zero, map_finsuppSum] at this
      simpa only [universalOf, map_smul] using this
    · exact RingQuot.mkAlgHom_rel R (SkeinRel.exchange (R := R) (t := t) b φ W W' hφ hW)
    · simpa only [universalOf, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.badEnd (R := R) (t := t) b φ W W' x hφ hW)
    · simpa only [universalOf, map_add, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.heightExchange (R := R) (t := t) b φ W W₁ W₂ hφ hW)
    · simpa only [universalOf, map_zero] using
        RingQuot.mkAlgHom_rel R (SkeinRel.fork (R := R) (t := t) b φ W hφ hW)
    · simpa only [universalOf, map_smul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.tripod (R := R) (t := t) b φ W W' hφ hW)
    · simpa only [universalOf, map_one] using
        RingQuot.mkAlgHom_rel R (SkeinRel.empty (o := o) (t := t) W hW)
    · simpa only [universalOf, map_mul] using
        RingQuot.mkAlgHom_rel R (SkeinRel.stack (o := o) (t := t) W W₁ W₂ hW)
  adjoin_eq_top := by
    rw [show range (universalOf S o R t) =
        RingQuot.mkAlgHom R (SkeinRel S o R t) '' range (FreeAlgebra.ι R) from
      range_comp _ _, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective R _
  exists_lift B _ _ g hg := by
    refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R g, fun x y r => ?_⟩, fun W => ?_⟩
    · induction r with
      | isotopy W W' hW => simpa using hg.1 W W' hW
      | kuperberg B' hB ε σ h hh x hx =>
        simpa [map_finsuppSum] using hg.2.1.1 B' hB ε σ h hh x hx
      | exchange b φ W W' hφ hW => simpa using hg.2.1.2.1 b φ W W' hφ hW
      | badEnd b φ W W' x hφ hW => simpa using hg.2.1.2.2.1 b φ W W' x hφ hW
      | heightExchange b φ W W₁ W₂ hφ hW => simpa using hg.2.1.2.2.2.1 b φ W W₁ W₂ hφ hW
      | fork b φ W hφ hW => simpa using hg.2.1.2.2.2.2.1 b φ W hφ hW
      | tripod b φ W W' hφ hW => simpa using hg.2.1.2.2.2.2.2 b φ W W' hφ hW
      | empty W hW => simpa using hg.2.2.1 W hW
      | stack W W₁ W₂ hW => simpa using hg.2.2.2 W W₁ W₂ hW
    · simp [universalOf]

end Universal

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
noncomputable def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
noncomputable def torusPick (t : UnitAddCircle) : Bool := by
  classical exact if t = ((1 : ℝ) : UnitAddCircle) then true else false

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

/-- The circle chart reads `u` as `toIcoMod 1 a u`. -/
theorem circle_symm_coe (a u : ℝ) :
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm (u : UnitAddCircle) =
      toIcoMod one_pos a u := rfl

/-- `finrank ℝ ℝ² = 2`, the dimension hypothesis of Kuperberg's relations. -/
instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

/-- The unit vector `(1, 0)` of `ℝ²`. -/
def unitX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- The annulus `S¹ × [0, 1]`. -/
abbrev Annulus : Type := UnitAddCircle × Icc (0 : ℝ) 1

/-- The sign of an end chart (`1` at `t = 0`, `-1` at `t = 1`). -/
def annSign (e : Bool) : ℝ := if e then -1 else 1

/-- The end of the annulus read by an end chart. -/
def annEnd (e : Bool) : ℝ := if e then 1 else 0

/-- An end chart squares its sign away. -/
theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

/-- An end chart lands in the half-plane. -/
theorem annSign_mul_nonneg (e : Bool) (t : Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

/-- An end chart is inverted inside `[0, 1]`. -/
theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

/-- The circle coordinate on the window `(a, a + 1)`. -/
noncomputable def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

/-- The circle coordinate lies in its window. -/
theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

/-- The circle coordinate is a section of the projection. -/
theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

/-- The circle coordinate of a point of the window. -/
theorem circ_coe {a v : ℝ} (h : v ∈ Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

/-- A point of the window avoids its end. -/
theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

/-- The end chart of the annulus on the circle window `c.1`, at the end `c.2`; both
coordinates carry the sign of the end, so every chart change is `±1`, of determinant `1`. -/
noncomputable def annulusChart (c : Bool × Bool) :
    OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2 * ((p.2 : ℝ) - annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2 p.2⟩
  invFun x := (((annSign c.2 * x.1 1 : ℝ) : UnitAddCircle),
    projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 * x.1 0))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
    annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1}
  target := {x | x.1 0 < 1 ∧ annSign c.2 * x.1 1 ∈ Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, ?_⟩
    rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, t⟩ := p
    obtain ⟨h1, -⟩ := hp
    refine Prod.ext ?_ ?_
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2 + annSign c.2 * (annSign c.2 * ((t : ℝ) - annEnd c.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 *
        (annSign c.2 * ((t : ℝ) - annEnd c.2))) = t
      rw [e, projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter ?_
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      continuous_snd).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annulus => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
          annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          continuous_snd).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

/-- The end chart used at height `t`: the one at the end `t = 1` above `1/2`. -/
noncomputable def annHalf (t : ℝ) : Bool := if 1 / 2 < t then true else false

/-- The end chart picked at height `t` reaches `t`. -/
theorem annPick_lt_one {t : ℝ} (_h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    annSign (annHalf t) * (t - annEnd (annHalf t)) < 1 := by
  by_cases h : 1 / 2 < t
  · simp only [annHalf, if_pos h, annSign, annEnd, ↓reduceIte]; linarith
  · simp only [annHalf, if_neg h, annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

/-- The picked end chart reads the boundary as the line `x₀ = 0`. -/
theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (annHalf t) * (t - annEnd (annHalf t)) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · simp only [annHalf, if_pos h, annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · simp only [annHalf, if_neg h, annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''; exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

/-- The chart used at a point of the annulus. -/
noncomputable def annPick (p : Annulus) : Bool × Bool :=
  (torusPick p.1, annHalf (p.2 : ℝ))

/-- A point lies in the source of its chart. -/
theorem mem_annulusChart_source (p : Annulus) : p ∈ (annulusChart (annPick p)).source :=
  ⟨ne_torusWindow_torusPick _, annPick_lt_one p.2.2.1 p.2.2.2⟩

/-- The annulus as a surface charted on the half-plane. -/
noncomputable local instance : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The boundary of the annulus is its two circles `t = 0`, `t = 1`. -/
theorem mem_boundary_annulus (p : Annulus) :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (annHalf (p.2 : ℝ)) *
    ((p.2 : ℝ) - annEnd (annHalf (p.2 : ℝ))) ↔ _
  exact annPick_boundary p.2.2.1 p.2.2.2

/-- The transition maps of the annulus are locally `y ↦ ±y + c`. -/
theorem annulusChart_transition (i j : Bool × Bool) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (𝓡∂ 2).symm ⁻¹' ((annulusChart i).symm ≫ₕ annulusChart j).source ∩
      range (𝓡∂ 2)) :
    ∃ c, ((𝓡∂ 2) ∘ ((annulusChart i).symm ≫ₕ annulusChart j) ∘ (𝓡∂ 2).symm)
      =ᶠ[𝓝[range (𝓡∂ 2)] x] fun y => (annSign j.2 * annSign i.2) • y + c := by
  obtain ⟨⟨hxt, hxs⟩, hxr⟩ := hx
  rw [range_modelWithCornersEuclideanHalfSpace] at hxr
  have hx0 : 0 ≤ x 0 := hxr
  have hx1 : max (x 0) 0 < 1 := hxt.1
  rw [max_eq_left hx0] at hx1
  have h2 : ((annSign i.2 * x 1 : ℝ) : UnitAddCircle) ≠ ((torusWindow j.1 : ℝ) : UnitAddCircle) :=
    hxs.1
  have e1 := eventuallyEq_toIcoDiv_nhds one_pos (torusWindow j.1)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr h2)
  have c0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (𝓝 x) (𝓝 (x 0)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto x
  have c1 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 2) => annSign i.2 * y 1) (𝓝 x)
      (𝓝 (annSign i.2 * x 1)) :=
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).tendsto x
  refine ⟨WithLp.toLp 2 ![annSign j.2 * (annEnd i.2 - annEnd j.2),
    -(annSign j.2 * (toIcoDiv one_pos (torusWindow j.1) (annSign i.2 * x 1) : ℝ))], ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c1.eventually e1),
    nhdsWithin_le_nhds (c0.eventually (gt_mem_nhds hx1))] with y hyr hy1 hy0
  have hyr' : 0 ≤ y 0 := by rw [range_modelWithCornersEuclideanHalfSpace] at hyr; exact hyr
  change (WithLp.toLp 2 ![annSign j.2 * ((projIcc 0 1 zero_le_one
    (annEnd i.2 + annSign i.2 * max (y 0) 0) : ℝ) - annEnd j.2),
    annSign j.2 * circ (torusWindow j.1) ((annSign i.2 * y 1 : ℝ) : UnitAddCircle)] :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [max_eq_left hyr', projIcc_of_mem _ (annEnd_add_mem i.2 hyr' hy0), circ, circle_symm_coe,
    ← self_sub_toIcoDiv_zsmul, hy1]
  ext k
  fin_cases k <;> simp <;> ring

/-- The annulus is a smooth surface. -/
instance : IsManifold (𝓡∂ 2) ∞ Annulus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := he'
    intro x hx
    obtain ⟨c, hc⟩ := annulusChart_transition i j hx
    exact (((contDiff_id.const_smul _).add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq
      (hc.filter_mono (nhdsWithin_mono _ inter_subset_right)) (hc.eq_of_nhdsWithin hx.2))

/-- The change of charts of the annulus has derivative `±1`. -/
theorem tangentCoordChange_annulus {x y z : Annulus}
    (hx : z ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy : z ∈ (chartAt (EuclideanHalfSpace 2) y).source) :
    tangentCoordChange (𝓡∂ 2) x y z =
      (annSign (annPick y).2 * annSign (annPick x).2) • ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡∂ 2) x z ∈ (𝓡∂ 2).symm ⁻¹'
      ((chartAt (EuclideanHalfSpace 2) x).symm ≫ₕ chartAt (EuclideanHalfSpace 2) y).source ∩
        range (𝓡∂ 2) := by
    refine ⟨?_, mem_range_self _⟩
    simp only [extChartAt_coe, Function.comp_apply, ModelWithCorners.left_inv, mem_preimage,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨c, hc⟩ := annulusChart_transition (annPick x) (annPick y) hp
  rw [tangentCoordChange_def]
  exact ((((hasFDerivAt_id _).const_smul _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq
    hc (hc.eq_of_nhdsWithin hp.2)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hp.2)

/-- The derivative of a chart of the annulus is `±1`. -/
theorem mfderiv_extChartAt_annulus {x y : Annulus}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) y =
      (annSign (annPick x).2 * annSign (annPick y).2) • ContinuousLinearMap.id ℝ _ := by
  rw [(mdifferentiableAt_extChartAt hy).mfderiv]
  have h := tangentCoordChange_annulus (mem_chart_source _ y) hy
  rw [tangentCoordChange_def] at h
  exact h

/-- The orientation of the annulus by its charts. -/
noncomputable def annulusOrientation : ManifoldOrientation (𝓡∂ 2) Annulus where
  toFun _ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  eventually_det_pos x := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x] with y hy b b' hb hb'
    rw [mfderiv_extChartAt_annulus hy]
    have hσ : (annSign (annPick x).2 * annSign (annPick y).2) ^ 2 = 1 := by
      rw [mul_pow, sq, sq, annSign_mul_self, annSign_mul_self, one_mul]
    have hd := (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
    change 0 < b.det fun i => (annSign (annPick x).2 * annSign (annPick y).2) • b' i
    rw [(b.det).map_smul_univ (fun _ => _) b', Finset.prod_const, Finset.card_univ]
    simp only [finrank_euclideanSpace, Fintype.card_fin, hσ, one_smul]
    exact hd

/-- The level `t = annEnd b` of the annulus. -/
def annulusLevel (b : Bool) : Icc (0 : ℝ) 1 :=
  ⟨annEnd b, by cases b <;> norm_num [annEnd]⟩

/-- The boundary edge `t ↦ (t / 2, annEnd b)` on the circle `annEnd b` of the annulus. -/
def annulusEdge (b : Bool) : C(unitInterval, Annulus) :=
  ⟨fun t => ((((t : ℝ) / 2 : ℝ) : UnitAddCircle), annulusLevel b),
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const 2)).prodMk
      continuous_const⟩

/-- The annulus `S¹ × [0, 1]` as a marked surface, charted on `𝓡∂ 2`, with one boundary
edge on each boundary circle (`false`: the circle `t = 0`, `true`: the circle `t = 1`). -/
def annulusSurface : ArcMarkedSurface (𝓡∂ 2) Annulus where
  Edge := Bool
  edge := annulusEdge
  injective := by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    have h1 : ((((s : ℝ) / 2 : ℝ) : UnitAddCircle)) = (((t : ℝ) / 2 : ℝ) : UnitAddCircle) :=
      congrArg Prod.fst h
    have h2 : annEnd a = annEnd b := congrArg (fun p : Annulus => (p.2 : ℝ)) h
    have hab : a = b := by
      cases a <;> cases b
      · rfl
      · norm_num [annEnd] at h2
      · norm_num [annEnd] at h2
      · rfl
    have hs : (s : ℝ) / 2 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have ht : (t : ℝ) / 2 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hst := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) hs ht).1 h1
    exact Prod.ext hab (Subtype.ext (by linarith))
  edge_mem a t := by
    rw [mem_boundary_annulus]
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The arc `s ↦ (1/4, s)` across the annulus. -/
def arcPath (s : ℝ) : Annulus := (((1 / 4 : ℝ) : UnitAddCircle), projIcc 0 1 zero_le_one s)

/-- The height coordinate of the arc. -/
theorem arcPath_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ((arcPath s).2 : ℝ) = s := by
  simp only [arcPath, projIcc_of_mem _ hs]

/-- The ends of the arc are distinct. -/
theorem arcPath_one_ne_zero : arcPath 1 ≠ arcPath 0 := fun h => by
  have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
  simp only [arcPath_snd (right_mem_Icc.2 zero_le_one),
    arcPath_snd (left_mem_Icc.2 zero_le_one)] at this
  exact one_ne_zero this

/-- The arc is continuous. -/
theorem continuous_arcPath : Continuous arcPath :=
  continuous_const.prodMk continuous_projIcc

/-- The arc read in the chart `annulusChart c`, an affine map of `s`. -/
def arcAff (c : Bool × Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (annSign c.2 * s) • unitX + WithLp.toLp 2 ![-(annSign c.2 * annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) ((1 / 4 : ℝ) : UnitAddCircle)]

/-- On `[0, 1]`, the arc in the chart at `arcPath s` is `arcAff`. -/
theorem extChartAt_arcPath (s : ℝ) {s' : ℝ} (hs' : s' ∈ Icc (0 : ℝ) 1) :
    extChartAt (𝓡∂ 2) (arcPath s) (arcPath s') = arcAff (annPick (arcPath s)) s' := by
  change (WithLp.toLp 2 ![annSign (annPick (arcPath s)).2 *
    (((projIcc 0 1 zero_le_one s') : ℝ) - annEnd (annPick (arcPath s)).2),
    annSign (annPick (arcPath s)).2 * circ (torusWindow (annPick (arcPath s)).1)
      ((1 / 4 : ℝ) : UnitAddCircle)] : EuclideanSpace ℝ (Fin 2)) = _
  rw [projIcc_of_mem _ hs']
  ext k
  fin_cases k <;> simp [arcAff, unitX]; ring

/-- The arc is a smooth curve on `[0, 1]`. -/
theorem contMDiffOn_arcPath : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ arcPath (Icc 0 1) := by
  intro s hs
  rw [contMDiffWithinAt_iff]
  refine ⟨continuous_arcPath.continuousWithinAt, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, preimage_id_eq, id, inter_univ]
  exact (((contDiff_const.mul contDiff_id).smul contDiff_const).add
    contDiff_const).contDiffWithinAt.congr (fun s' hs' => extChartAt_arcPath s hs')
    (extChartAt_arcPath s hs)

/-- The arc is an immersion on `[0, 1]`. -/
theorem mfderivWithin_arcPath_ne_zero :
    ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) arcPath (Icc 0 1) s ≠ 0 := by
  intro s hs
  have hd := (contMDiffOn_arcPath s hs).mdifferentiableWithinAt (by simp)
  have hf : HasFDerivWithinAt (arcAff (annPick (arcPath s)))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((annSign (annPick (arcPath s)).2 * 1) • unitX)) (Icc 0 1) s :=
    ((((hasDerivAt_id s).const_mul _).smul_const unitX).add_const _).hasFDerivAt.hasFDerivWithinAt
  rw [hd.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id,
    preimage_id_eq, inter_univ]
  have key : fderivWithin ℝ (extChartAt (𝓡∂ 2) (arcPath s) ∘ arcPath) (Icc 0 1) s = _ :=
    (hf.congr (fun s' hs' => extChartAt_arcPath s hs') (extChartAt_arcPath s hs)).fderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  intro h
  have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1 0) (key.symm.trans h)
  change _ = (0 : EuclideanSpace ℝ (Fin 2)) 0 at h1
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, mul_one,
    annSign] at h1
  split_ifs at h1 <;> simp [unitX] at h1

/-- The ends of the arc are its only edge ends, each once. -/
theorem card_arcPath_ends {v : Annulus} (hv : v ∈ ({arcPath 0, arcPath 1} : Set Annulus)) :
    Nat.card {p : Fin 1 × Bool // arcPath (if p.2 then 1 else 0) = v} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  rcases hv with rfl | rfl
  · refine ⟨⟨(0, false), rfl⟩, fun ⟨⟨i, b⟩, hb⟩ => ?_⟩
    cases b
    · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
    · exact absurd hb arcPath_one_ne_zero
  · refine ⟨⟨(0, true), rfl⟩, fun ⟨⟨i, b⟩, hb⟩ => ?_⟩
    cases b
    · exact absurd hb arcPath_one_ne_zero.symm
    · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The arc `s ↦ (1/4, s)`, oriented upward (labels `±1`), as a web diagram in the
annulus: one edge, its two ends on the two boundary circles, no crossings. -/
def arcWeb : WithCrossings (𝓡∂ 2) Annulus (Neg.neg : SignType → SignType) where
  V := {arcPath 0, arcPath 1}
  finite_V := (finite_singleton _).insert _
  nE := 1
  nC := 0
  edge _ := arcPath
  loop := Fin.elim0
  contMDiffOn_edge _ := contMDiffOn_arcPath
  mfderivWithin_edge_ne_zero _ := mfderivWithin_arcPath_ne_zero
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem _ b := by cases b <;> simp
  cell_notMem c s hs := by
    rcases c with i | j
    · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      change arcPath s ∉ ({arcPath 0, arcPath 1} : Set Annulus) ∪ (𝓡∂ 2).boundary Annulus
      rintro ((h | h) | h)
      · have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simp only [arcPath_snd hs', arcPath_snd (left_mem_Icc.2 zero_le_one)] at this
        exact hs.1.ne' this
      · have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simp only [arcPath_snd hs', arcPath_snd (right_mem_Icc.2 zero_le_one)] at this
        exact hs.2.ne this
      · rw [mem_boundary_annulus, arcPath_snd hs'] at h
        exact h.elim hs.1.ne' hs.2.ne
    · exact j.elim0
  cell_inj c c' s s' hs hs' h := by
    rcases c with i | j
    · rcases c' with i' | j'
      · refine ⟨congrArg Sum.inl (Subsingleton.elim i i'), ?_⟩
        have := congrArg (fun p : Annulus => (p.2 : ℝ)) h
        simpa only [Sum.elim_inl, arcPath_snd (Ioo_subset_Icc_self hs),
          arcPath_snd (Ioo_subset_Icc_self hs')] using this
      · exact j'.elim0
    · exact j.elim0
  valence_ne_two _ hv := by rw [card_arcPath_ends hv]; norm_num
  valence_ext _ hv _ := card_arcPath_ends hv
  label _ b := if b then 1 else -1
  involutive := neg_neg
  label_not _ b := by cases b <;> rfl
  X := ∅
  X_subset := empty_subset _
  over _ := true
  card_strand _ hx := hx.elim
  opposite _ _ _ hp := hp.elim
  transverse _ _ hp := hp.elim

/-- The ends of the arc, as a finite set. -/
def arcEnds : Finset Annulus := by classical exact {arcPath 0, arcPath 1}

/-- The ends of the arc. -/
theorem coe_arcEnds : (arcEnds : Set Annulus) = {arcPath 0, arcPath 1} := by
  classical
  simp only [arcEnds, Finset.coe_insert, Finset.coe_singleton]

/-- The in/out marking of the arc's ends: inward on the circle `t = 0`. -/
def arcSign (x : Annulus) : SignType := if (x.2 : ℝ) = 0 then 1 else -1

/-- The arc is a Kuperberg A2-web with ends `arcEnds`, marked by `arcSign`. -/
theorem isA2Web_arcWeb : IsA2Web (I := 𝓡∂ 2) (arcEnds : Set Annulus) arcSign arcWeb := by
  have h0 := arcPath_snd (left_mem_Icc.2 (zero_le_one' ℝ))
  have h1 := arcPath_snd (right_mem_Icc.2 (zero_le_one' ℝ))
  have hV : arcWeb.V ⊆ (𝓡∂ 2).boundary Annulus := by
    rintro v (rfl | rfl)
    · rw [mem_boundary_annulus, h0]; exact Or.inl rfl
    · rw [mem_boundary_annulus, h1]; exact Or.inr rfl
  refine ⟨by rw [coe_arcEnds, inter_eq_left.2 hV]; rfl, fun c b => ?_, fun p _ => ?_,
    fun v hv => (hv.2 (hV hv.1)).elim⟩
  · cases b <;> simp [arcWeb]
  · obtain ⟨i, b⟩ := p
    cases b
    · change (-1 : SignType) = -arcSign (arcPath 0)
      simp [arcSign, h0]
    · change (1 : SignType) = -arcSign (arcPath 1)
      simp [arcSign, h1]

/-- The unit `t = T¹` of `ℤ[t^{±1}]`, so that `q = t⁶`. -/
def laurentT : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- Example: the arc `s ↦ (1/4, s)` across the annulus, oriented from the circle `t = 0` to the
circle `t = 1`, as a stated SL₃-web with two ends, one inside each boundary edge (edge parameter
`1/2`): at `(1/4, 0)` the edge points inward (`ε = 1`), state `−` (`0 : Fin 3`, `stateValue`
`-1`), height `0`; at `(1/4, 1)` it points outward (`ε = -1`), state `+` (`2 : Fin 3`,
`stateValue` `1`), height `1`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
def arcStatedWeb_prepWitness : annulusSurface.StatedA2Web where
  ends := arcEnds
  ends_mem x hx := by
    have hx' : x ∈ (arcEnds : Set Annulus) := hx
    rw [coe_arcEnds] at hx'
    have hq : ((((1 / 2 : ℝ) / 2 : ℝ)) : UnitAddCircle) = ((1 / 4 : ℝ) : UnitAddCircle) := by
      norm_num
    rcases hx' with rfl | rfl
    · refine ⟨false, ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num,
        Prod.ext hq (Subtype.ext ?_)⟩
      rw [arcPath_snd (left_mem_Icc.2 zero_le_one)]; rfl
    · refine ⟨true, ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num,
        Prod.ext hq (Subtype.ext ?_)⟩
      rw [arcPath_snd (right_mem_Icc.2 zero_le_one)]; rfl
  sign := arcSign
  web := ⟨arcWeb, isA2Web_arcWeb⟩
  state x := if (x.2 : ℝ) = 0 then 0 else 2
  height x := x.2
  height_injOn _ := by
    refine InjOn.mono inter_subset_left ?_
    rw [coe_arcEnds]
    have h0 := arcPath_snd (left_mem_Icc.2 (zero_le_one' ℝ))
    have h1 := arcPath_snd (right_mem_Icc.2 (zero_le_one' ℝ))
    rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · simp only [h0, h1] at h; norm_num at h
    · simp only [h0, h1] at h; norm_num at h
    · rfl

/-- Example: Higgins' SL₃ stated skein algebra `S_q^{SL₃}` of the annulus with one boundary edge
on each boundary circle, over `ℤ[t^{±1}]`, `t = q^{1/3}` (Kuperberg's `q` is `q² = t⁶`), oriented
by its charts: the universal algebra generated by stated A2-webs (states `−, 0, +`) modulo isotopy
(ends sliding along their edge), the boundary exchange move, Kuperberg's relations, Higgins'
boundary relations (B1)–(B4), `[∅] = 1` and stacking. Its generators include the two-ended
`arcStatedWeb_prepWitness`.
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
def annulusSL3_prepWitness :
    SLThreeStatedSkeinAlgebra annulusSurface annulusOrientation (LaurentPolynomial ℤ) laurentT
      (UniversalAlgebra annulusSurface annulusOrientation (LaurentPolynomial ℤ) laurentT) :=
  universal _ _ _ _

/-- Isotopy compares the over/under information at the crossings only: on the annulus, the arc
with every edge end marked over is isotopic to the same arc with every edge end marked under
(no crossings: the marks are no information of the diagram).
Catalogue: qt-con-sl3-stated-skein-algebra-via-kuperberg-webs. -/
theorem isotopic_of_over_ne_off_crossings :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (S : ArcMarkedSurface (𝓡∂ 2) F) (W W' : S.StatedA2Web),
      W'.web.1.nC = 0 ∧ 0 < W.web.1.nE ∧ (∀ p, W.web.1.over p = true) ∧
        (∀ p, W'.web.1.over p = false) ∧ W.Isotopic W' := by
  refine ⟨Annulus, inferInstance, inferInstance, annulusSurface, arcStatedWeb_prepWitness,
    { arcStatedWeb_prepWitness with
      web := ⟨{ arcWeb with
        over := fun _ => false
        card_strand := fun _ hx => hx.elim
        opposite := fun _ _ _ hp => hp.elim
        transverse := fun _ _ hp => hp.elim }, isA2Web_arcWeb⟩ },
    rfl, Nat.one_pos, fun _ => rfl, fun _ => rfl, ?_⟩
  refine ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => rfl,
    fun _ _ => image_id _, image_id _, image_id _, Equiv.refl _, fun _ => false,
    fun c => ⟨id, ?_, image_id _, fun _ _ => rfl⟩,
    fun c b => by simp only [Bool.xor_false]; rfl,
    fun _ _ _ _ hX => hX.elim, image_id _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => Iff.rfl⟩
  simpa only [Bool.false_eq_true, ↓reduceIte] using strictMonoOn_id

end Kuperberg.AnnulusModel

end
