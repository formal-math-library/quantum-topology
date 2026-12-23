import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

open Set Topology

namespace FlatTangle

variable {m n : ℕ}

/-- The circle-removed picture of a parametrised flat `(m, n)`-tangle is the union of its arcs:
this compares `discardCircles`, which keeps the points whose component meets the boundary lines,
with the source's step that removes the circles of the diagram, producing the diagram of arcs.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem removeCircles_image (p : FlatTangleEmbedding m n) :
    FlatTangle.discardCircles p.image = ⋃ i, p.arc i '' Icc 0 1 := by
  have hcpt : ∀ j, IsCompact (range (p.loop j)) := fun j => by
    have h : range (p.loop j) = p.loop j '' Icc 0 1 := by
      refine (Subset.antisymm ?_ (image_subset_range _ _))
      rintro _ ⟨t, rfl⟩
      refine ⟨t - ⌊t⌋ * 1, ⟨?_, ?_⟩, (p.periodic j).sub_int_mul_eq ⌊t⌋⟩
      · rw [mul_one]
        exact sub_nonneg.2 (Int.floor_le t)
      · rw [mul_one]
        linarith [Int.lt_floor_add_one t]
    rw [h]
    exact isCompact_Icc.image (p.smooth_loop j).continuous
  ext x
  constructor
  · rintro ⟨hx, y, hy, hy01⟩
    rcases hx with hx | hx
    · exact hx
    exfalso
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    set v : Set (ℝ × ℝ) :=
      (⋃ i, p.arc i '' Icc 0 1) ∪ ⋃ j' ∈ ({j}ᶜ : Set (Fin p.nL)), range (p.loop j')
    have hv : IsClosed v :=
      ((isCompact_iUnion fun i => isCompact_Icc.image (p.smooth_arc i).continuous).union
        ((toFinite _).isCompact_biUnion fun j' _ => hcpt j')).isClosed
    have hnv : ∀ z ∈ range (p.loop j), z ∉ v := by
      rintro _ ⟨t, rfl⟩ (hz | hz)
      · obtain ⟨i, t', ht', he⟩ := mem_iUnion.1 hz
        exact p.arc_ne_loop i j t' ht' t he
      · obtain ⟨j', hj', t', he⟩ := mem_iUnion₂.1 hz
        exact hj' (p.loop_inj j' j t' t he).1
    have hcover : connectedComponentIn p.image (p.loop j s) ⊆ range (p.loop j) ∪ v := by
      intro z hz
      rcases connectedComponentIn_subset _ _ hz with hz | hz
      · exact Or.inr (Or.inl hz)
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hz
        by_cases hjj : j' = j
        · rw [hjj] at hj'
          exact Or.inl hj'
        · exact Or.inr (Or.inr (mem_biUnion (mem_compl_singleton_iff.2 hjj) hj'))
    have hdisj : connectedComponentIn p.image (p.loop j s) ∩ (range (p.loop j) ∩ v) = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨_, hz, hzv⟩ => hnv z hz hzv
    have hsub : connectedComponentIn p.image (p.loop j s) ⊆ range (p.loop j) := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
        _ _ (hcpt j).isClosed hv hcover hdisj with h' | h'
      · exact h'
      · exact absurd (h' (mem_connectedComponentIn (mem_union_right _ hx)))
          (hnv _ (mem_range_self s))
    obtain ⟨t, rfl⟩ := hsub hy
    have := p.loop_mem j t
    rcases hy01 with h' | h' <;> rw [h'] at this <;> simp at this
  · intro hx
    refine ⟨mem_union_left _ hx, ?_⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    refine ⟨p.arc i 0, ?_, ?_⟩
    · have hconn : IsPreconnected (p.arc i '' Icc 0 1) :=
        isPreconnected_Icc.image _ (p.smooth_arc i).continuous.continuousOn
      exact hconn.subset_connectedComponentIn ⟨s, hs, rfl⟩
        (fun z hz => mem_union_left _ (mem_iUnion.2 ⟨i, hz⟩))
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    · obtain ⟨k, ⟨-, h⟩ | ⟨-, h⟩⟩ := (p.ends _).2 ⟨i, Or.inl rfl⟩
      exacts [Or.inl (by rw [h]), Or.inr (by rw [h])]

end FlatTangle

namespace FlatTangleEmbedding

variable {m n : ℕ}

/-- Helper lemma: dropping the circles of a parametrisation is a continuous operation on the
space of parametrised flat tangles, and its picture is the circle-removed picture.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem exists_continuous_dropCircles :
    ∃ D : FlatTangleEmbedding m n → FlatTangleEmbedding m n, Continuous D ∧
      ∀ p, (D p).image = FlatTangle.discardCircles p.image ∧ (D p).nL = 0 := by
  let D : FlatTangleEmbedding m n → FlatTangleEmbedding m n := fun p =>
    { nA := p.nA
      nL := 0
      arc := p.arc
      loop := fun j => j.elim0
      smooth_arc := p.smooth_arc
      smooth_loop := fun j => j.elim0
      periodic := fun j => j.elim0
      immersion_arc := p.immersion_arc
      immersion_loop := fun j => j.elim0
      arc_inj := p.arc_inj
      loop_inj := fun j => j.elim0
      arc_ne_loop := fun _ j => j.elim0
      arc_mem := p.arc_mem
      loop_mem := fun j => j.elim0
      ends := p.ends
      vertical := p.vertical }
  refine ⟨D, ?_, fun p => ⟨?_, rfl⟩⟩
  · apply continuous_induced_rng.2
    let G : (Σ k : ℕ × ℕ,
        (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) →
        (Σ k : ℕ × ℕ,
        (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) :=
      Sigma.map (fun k : ℕ × ℕ => (k.1, 0)) fun k x =>
        ((x.1, fun j => j.elim0) :
          (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin 0 → C(unitInterval, ℝ × ℝ)))
    have hG : Continuous G :=
      Continuous.sigma_map fun _ => continuous_fst.prodMk continuous_const
    have h2 : toMaps ∘ D = G ∘ toMaps := by
      funext p
      simp only [Function.comp_apply, toMaps, G, D]
      congr 2
      funext j
      exact j.elim0
    rw [h2]
    exact hG.comp continuous_induced_dom
  · rw [FlatTangle.removeCircles_image]
    simp only [image, D]
    refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_union_left _ hx
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact j.elim0

/-- Helper lemma: reflecting a parametrisation in `ℝ × {1/2}`, `(x, y) ↦ (x, 1 - y)`, is a
continuous map from parametrised flat `(m, n)`-tangles to parametrised flat `(n, m)`-tangles; its
picture is the reflected picture and it keeps the number of circles.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem exists_continuous_reflect :
    ∃ R : FlatTangleEmbedding m n → FlatTangleEmbedding n m, Continuous R ∧
      ∀ p, (R p).image = FlatTangle.flip p.image ∧ (R p).nL = p.nL := by
  have hmk : ∀ {x : ℝ × ℝ}, (x.1, 1 - x.2) ∈ FlatTangle.markedPoints m n ↔
      x ∈ FlatTangle.markedPoints n m := by
    intro x
    simp only [FlatTangle.markedPoints, mem_ofPred_eq, Prod.ext_iff]
    constructor
    · rintro ⟨k, ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩⟩
      exacts [⟨k, Or.inr ⟨hk, h1, by linarith⟩⟩, ⟨k, Or.inl ⟨hk, h1, by linarith⟩⟩]
    · rintro ⟨k, ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩⟩
      exacts [⟨k, Or.inr ⟨hk, h1, by linarith⟩⟩, ⟨k, Or.inl ⟨hk, h1, by linarith⟩⟩]
  let R : FlatTangleEmbedding m n → FlatTangleEmbedding n m := fun p =>
    { nA := p.nA
      nL := p.nL
      arc := fun i s => ((p.arc i s).1, 1 - (p.arc i s).2)
      loop := fun j s => ((p.loop j s).1, 1 - (p.loop j s).2)
      smooth_arc := fun i => (contDiff_fst.comp (p.smooth_arc i)).prodMk
        (contDiff_const.sub (contDiff_snd.comp (p.smooth_arc i)))
      smooth_loop := fun j => (contDiff_fst.comp (p.smooth_loop j)).prodMk
        (contDiff_const.sub (contDiff_snd.comp (p.smooth_loop j)))
      periodic := fun j s => by simp only [p.periodic j s]
      immersion_arc := fun i s hs => by
        rcases p.immersion_arc i s hs with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          show deriv (fun s => 1 - (p.arc i s).2) s ≠ 0
          rw [deriv_const_sub]
          exact neg_ne_zero.2 h
      immersion_loop := fun j s => by
        rcases p.immersion_loop j s with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          show deriv (fun s => 1 - (p.loop j s).2) s ≠ 0
          rw [deriv_const_sub]
          exact neg_ne_zero.2 h
      arc_inj := fun i i' s hs s' hs' h => p.arc_inj i i' s hs s' hs' (by
        simp only [Prod.mk.injEq, sub_right_inj] at h
        exact Prod.ext h.1 h.2)
      loop_inj := fun j j' s s' h => p.loop_inj j j' s s' (by
        simp only [Prod.mk.injEq, sub_right_inj] at h
        exact Prod.ext h.1 h.2)
      arc_ne_loop := fun i j s hs s' h => p.arc_ne_loop i j s hs s' (by
        simp only [Prod.mk.injEq, sub_right_inj] at h
        exact Prod.ext h.1 h.2)
      arc_mem := fun i s hs => by
        obtain ⟨h1, h2⟩ := p.arc_mem i s hs
        simp only [mem_Ioo]
        constructor <;> linarith
      loop_mem := fun j s => by
        obtain ⟨h1, h2⟩ := p.loop_mem j s
        simp only [mem_Ioo]
        constructor <;> linarith
      ends := fun x => by
        rw [← hmk, p.ends]
        constructor
        · rintro ⟨i, h | h⟩
          exacts [⟨i, Or.inl (by simp [h])⟩, ⟨i, Or.inr (by simp [h])⟩]
        · rintro ⟨i, h | h⟩ <;> subst h
          exacts [⟨i, Or.inl (by simp)⟩, ⟨i, Or.inr (by simp)⟩]
      vertical := fun i => by
        obtain ⟨ε, hε, h⟩ := p.vertical i
        exact ⟨ε, hε, h⟩ }
  refine ⟨R, ?_, fun p => ⟨?_, rfl⟩⟩
  · apply continuous_induced_rng.2
    let r : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun x => (x.1, 1 - x.2), by fun_prop⟩
    let G : (Σ k : ℕ × ℕ,
        (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) →
        (Σ k : ℕ × ℕ,
        (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) :=
      Sigma.map id fun _ x => (fun i => r.comp (x.1 i), fun j => r.comp (x.2 j))
    have hG : Continuous G := by
      apply Continuous.sigma_map
      intro k
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun i =>
          (ContinuousMap.continuous_postcomp r).comp ((continuous_apply i).comp continuous_fst)
      · exact continuous_pi fun i =>
          (ContinuousMap.continuous_postcomp r).comp ((continuous_apply i).comp continuous_snd)
    have h2 : toMaps ∘ R = G ∘ toMaps := by
      funext p
      rfl
    rw [h2]
    exact hG.comp continuous_induced_dom
  · simp only [image, FlatTangle.flip, image_union, image_iUnion, ← image_comp, ← range_comp]
    rfl

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- A parametrised flat `(m, n)`-tangle is circle-free, in the sense that circle removal keeps its
whole picture, exactly when it has no circles: this compares `HasNoCircles` with the printed
⸤embeddings without circles⸥.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem isCircleFree_image_iff_nL_eq_zero (p : FlatTangleEmbedding m n) :
    FlatTangle.HasNoCircles p.image ↔ p.nL = 0 := by
  unfold FlatTangle.HasNoCircles
  rw [removeCircles_image]
  constructor
  · intro h
    by_contra hL
    set j : Fin p.nL := ⟨0, Nat.pos_of_ne_zero hL⟩
    have hx : p.loop j 0 ∈ p.image := mem_union_right _ (mem_iUnion.2 ⟨j, mem_range_self 0⟩)
    rw [← h] at hx
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hx
    exact p.arc_ne_loop i j s hs 0 he
  · intro hL
    refine Subset.antisymm (fun x hx => mem_union_left _ hx) fun x hx => ?_
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact absurd j.2 (by omega)

end FlatTangle

namespace FlatTangleEmbedding

variable {m n : ℕ}

/-- A parametrised flat `(m, n)`-tangle has exactly `n + m` arcs: its `2 nA` arc ends are distinct
and are the `2n + 2m` marked points. This compares the free field `nA` with the number of arcs
given in the source.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered, Figure 4). -/
theorem nA_eq_add (p : FlatTangleEmbedding m n) : p.nA = n + m := by
  let e : Fin p.nA × Bool → ℝ × ℝ := fun x => p.arc x.1 (if x.2 then 1 else 0)
  have he : Function.Injective e := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have hb : ∀ c : Bool, (if c then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun c => by
      cases c <;> simp
    obtain ⟨rfl, h2⟩ := p.arc_inj i i' _ (hb b) _ (hb b') h
    cases b <;> cases b' <;> simp_all
  have hre : range e = FlatTangle.markedPoints m n := by
    ext x
    rw [p.ends]
    constructor
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inl (by simp [e])⟩
      · exact ⟨i, Or.inr (by simp [e])⟩
    · rintro ⟨i, h | h⟩
      · exact ⟨(i, false), by simpa [e] using h⟩
      · exact ⟨(i, true), by simpa [e] using h⟩
  let g : Fin (2 * n) ⊕ Fin (2 * m) → ℝ × ℝ :=
    Sum.elim (fun k => (((k : ℕ) : ℝ) + 1, 0)) (fun k => (((k : ℕ) : ℝ) + 1, 1))
  have hg : Function.Injective g := by
    rintro (k | k) (k' | k') h <;> simp [g, Prod.ext_iff, Fin.val_inj] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr h
  have hrg : range g = FlatTangle.markedPoints m n := by
    ext x
    constructor
    · rintro ⟨k | k, rfl⟩
      · exact ⟨k, Or.inl ⟨k.2, rfl⟩⟩
      · exact ⟨k, Or.inr ⟨k.2, rfl⟩⟩
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨Sum.inl ⟨k, hk⟩, rfl⟩
      · exact ⟨Sum.inr ⟨k, hk⟩, rfl⟩
  have h1 := ncard_range_of_injective he
  have h2 := ncard_range_of_injective hg
  rw [hre] at h1
  rw [hrg, h1] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_sum] at h2
  omega

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- Circle removal takes a flat `(m, n)`-tangle to a flat `(m, n)`-tangle without circles, the
diagram `c` produced by the source's circle-removal step.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem isFlatTangle_removeCircles {T : Set (ℝ × ℝ)} (hT : IsFlatTangle m n T) :
    IsFlatTangle m n (discardCircles T) ∧ HasNoCircles (discardCircles T) := by
  obtain ⟨p, rfl⟩ := hT
  obtain ⟨D, -, hD⟩ := FlatTangleEmbedding.exists_continuous_dropCircles (m := m) (n := n)
  refine ⟨⟨D p, (hD p).1⟩, ?_⟩
  rw [← (hD p).1]
  exact (isCircleFree_image_iff_nL_eq_zero (D p)).2 (hD p).2

/-- Helper lemma: the reflection `W` of a flat `(m, n)`-tangle is a flat `(n, m)`-tangle, and it
is circle-free exactly when the tangle is.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem isFlatTangle_flip_and_isCircleFree_iff {T : Set (ℝ × ℝ)} (hT : IsFlatTangle m n T) :
    IsFlatTangle n m (flip T) ∧ (HasNoCircles (flip T) ↔ HasNoCircles T) := by
  obtain ⟨p, rfl⟩ := hT
  obtain ⟨R, -, hR⟩ := FlatTangleEmbedding.exists_continuous_reflect (m := m) (n := n)
  refine ⟨⟨R p, (hR p).1⟩, ?_⟩
  rw [← (hR p).1, isCircleFree_image_iff_nL_eq_zero, isCircleFree_image_iff_nL_eq_zero, (hR p).2]

/-- Helper lemma: the circle-free flat `(m, n)`-tangles form a clopen subset of `B̂ᵐₙ`, since the
number of circles of a parametrisation is locally constant.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem isClopen_setOf_isCircleFree_carrier (m n : ℕ) :
    IsClopen {T : FlatTangle m n | HasNoCircles T.carrier} := by
  have key : (fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) ⁻¹'
      {T | HasNoCircles T.carrier} =
        (fun p : FlatTangleEmbedding m n => p.toMaps.1) ⁻¹' {k : ℕ × ℕ | k.2 = 0} := by
    ext p
    exact isCircleFree_image_iff_nL_eq_zero p
  have hc : IsClopen
      ((fun p : FlatTangleEmbedding m n => p.toMaps.1) ⁻¹' {k : ℕ × ℕ | k.2 = 0}) :=
    (isClopen_discrete _).preimage
      ((continuous_sigma_iff.2 fun _ => continuous_const).comp continuous_induced_dom)
  rw [← key] at hc
  exact ⟨isClosed_coinduced.2 hc.1, isOpen_coinduced.2 hc.2⟩

/-- Helper lemma: the points of a flat `(m, n)`-tangle on the lines `ℝ × {0}` and `ℝ × {1}` are
exactly its marked points, as in the source's description of the tangle's boundary.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered, Figure 4). -/
theorem mem_and_boundary_iff_mem_markedPoints {T : Set (ℝ × ℝ)} (hT : IsFlatTangle m n T)
    (x : ℝ × ℝ) : (x ∈ T ∧ (x.2 = 0 ∨ x.2 = 1)) ↔ x ∈ markedPoints m n := by
  obtain ⟨p, rfl⟩ := hT
  constructor
  · rintro ⟨hx, hy⟩
    simp only [FlatTangleEmbedding.image, mem_union, mem_iUnion, mem_image, mem_range] at hx
    rcases hx with ⟨i, s, hs, rfl⟩ | ⟨j, s, rfl⟩
    · rcases eq_or_lt_of_le hs.1 with h0 | h0
      · exact (p.ends _).2 ⟨i, Or.inl (by rw [h0])⟩
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · exact (p.ends _).2 ⟨i, Or.inr (by rw [h1])⟩
      have := p.arc_mem i s ⟨h0, h1⟩
      rcases hy with hy | hy <;> rw [hy] at this <;> simp at this
    · have := p.loop_mem j s
      rcases hy with hy | hy <;> rw [hy] at this <;> simp at this
  · intro hx
    obtain ⟨i, hi⟩ := (p.ends x).1 hx
    refine ⟨Or.inl (mem_iUnion.2 ⟨i, ?_⟩), ?_⟩
    · rcases hi with h | h
      · exact ⟨0, ⟨le_refl _, zero_le_one⟩, h⟩
      · exact ⟨1, ⟨zero_le_one, le_refl _⟩, h⟩
    · obtain ⟨k, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hx
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The connected component of a circle-free flat tangle consists of circle-free flat tangles, so
the corresponding object of the source is taken here as a component of `B̂ᵐₙ` through a
circle-free point.
Not claimed: that the component is the isotopy class.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem isCircleFree_of_mem_connectedComponent {T T' : FlatTangle m n}
    (hT : HasNoCircles T.carrier) (hT' : T' ∈ connectedComponent T) : HasNoCircles T'.carrier :=
  (isClopen_setOf_isCircleFree_carrier m n).connectedComponent_subset hT hT'

/-- The reflection `W` induces a continuous map `B̂ᵐₙ → B̂ⁿₘ`. This is the typed map `W` that the
source's construction presupposes: on carriers it acts by `flip`. Nothing is said here about
base points.
See more: Khovanov, A functor-valued invariant of tangles, §2.2 (unnumbered). -/
theorem exists_continuous_flip :
    ∃ W : FlatTangle m n → FlatTangle n m, Continuous W ∧ ∀ T, (W T).carrier = flip T.carrier := by
  obtain ⟨R, hRc, hR⟩ := FlatTangleEmbedding.exists_continuous_reflect (m := m) (n := n)
  refine ⟨fun T => ⟨flip T.carrier, (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).1⟩,
    ?_, fun _ => rfl⟩
  apply continuous_coinduced_dom.2
  have : ((fun T : FlatTangle m n =>
      (⟨flip T.carrier, (isFlatTangle_flip_and_isCircleFree_iff T.isFlatTangle).1⟩ :
        FlatTangle n m)) ∘
      fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n)) =
      (fun q : FlatTangleEmbedding n m => (⟨q.image, q, rfl⟩ : FlatTangle n m)) ∘ R := by
    funext p
    exact FlatTangle.ext (hR p).1.symm
  rw [this]
  exact continuous_coinduced_rng.comp hRc


end FlatTangle
