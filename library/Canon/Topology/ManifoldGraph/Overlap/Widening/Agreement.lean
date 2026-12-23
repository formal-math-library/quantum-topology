import Canon.Topology.ManifoldGraph.Overlap

open Set

namespace LabeledManifoldGraph

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H H₀ : Type*}
  [TopologicalSpace H] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H}
  {I₀ : ModelWithCorners ℝ E H₀} {M M₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M₀] [ChartedSpace H₀ M₀] {Λ : Type*} {τ : Λ → Λ}

namespace WithBoundary

/-- A helper lemma: in a labeled graph with external vertices `B` and outward labels `β`, each
point `x` of `B` is the end of exactly one edge end `(i, b)`, and the label of that edge with the
orientation `b` pointing towards `x` is `β x`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.2 (unnumbered, prose) and §3.3
(unnumbered, prose). -/
theorem existsUnique_end_label_eq {B : Set M₀} {β : M₀ → Λ} (T : WithBoundary I₀ M₀ τ B β)
    {x : M₀} (hx : x ∈ B) :
    ∃ p : Fin T.nE × Bool, T.edge p.1 (if p.2 then 1 else 0) = x ∧
      T.label (.inl p.1) p.2 = β x ∧
      ∀ q : Fin T.nE × Bool, T.edge q.1 (if q.2 then 1 else 0) = x → q = p := by
  have hx' : x ∈ T.V ∩ I₀.boundary M₀ := by
    rw [T.ext_eq]
    exact hx
  obtain ⟨⟨p, hp⟩, hu⟩ := Nat.card_eq_one_iff_exists.mp (T.valence_ext x hx'.1 hx'.2)
  refine ⟨p, hp, ?_, fun q hq ↦ congrArg Subtype.val (hu ⟨q, hq⟩)⟩
  rw [T.label_outward p.1 p.2 (hp ▸ hx), hp]

end WithBoundary

namespace ReductionRule

/-- The common external vertices `B` of a rule `T₀ →ˢ T` are the external vertices
`V(T₀) ∩ ∂M₀` of its graph `T₀`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem B_eq_extVertices_lhs {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R) :
    S.B = S.lhs.V ∩ I₀.boundary M₀ :=
  S.lhs.ext_eq.symm

/-- Every summand `Tᵢ` of a rule `T₀ →ˢ T` has the same external vertices as `T₀`, as the
citation asks.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem extVertices_eq_lhs {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    (T : WithBoundary I₀ M₀ τ S.B S.β) :
    T.V ∩ I₀.boundary M₀ = S.lhs.V ∩ I₀.boundary M₀ :=
  T.ext_eq.trans S.lhs.ext_eq.symm

/-- At each point `x` of the common external vertices `B` of a rule `T₀ →ˢ T`, the graph `T₀`
has exactly one edge end `(i, b)` at `x`, and `β x` is the label of that edge with the outward
orientation `b` (towards `x`). This is the clause of the cited
definition, read on `T₀`.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem existsUnique_end_label_eq_β {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    {x : M₀} (hx : x ∈ S.B) :
    ∃ p : Fin S.lhs.nE × Bool, S.lhs.edge p.1 (if p.2 then 1 else 0) = x ∧
      S.lhs.label (.inl p.1) p.2 = S.β x ∧
      ∀ q : Fin S.lhs.nE × Bool, S.lhs.edge q.1 (if q.2 then 1 else 0) = x → q = p :=
  S.lhs.existsUnique_end_label_eq hx

/-- For a rule `T₀ →ˢ T` and any summand `Tᵢ` (any graph with the rule's `B` and `β`), at each
external vertex `x` the outward orientations of the unique external edges of `T₀` and of `Tᵢ`
at `x` have the same label, as the cited definition asks.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem outward_label_eq_lhs {R : Type*} [Zero R] (S : ReductionRule I₀ M₀ τ R)
    (T : WithBoundary I₀ M₀ τ S.B S.β) {x : M₀} (hx : x ∈ S.B)
    (p : Fin S.lhs.nE × Bool) (hp : S.lhs.edge p.1 (if p.2 then 1 else 0) = x)
    (q : Fin T.nE × Bool) (hq : T.edge q.1 (if q.2 then 1 else 0) = x) :
    T.label (.inl q.1) q.2 = S.lhs.label (.inl p.1) p.2 := by
  rw [T.label_outward q.1 q.2 (hq ▸ hx), S.lhs.label_outward p.1 p.2 (hp ▸ hx), hp, hq]

variable [FiniteDimensional ℝ E] {R : Type*} [AddCommMonoid R] {B' : Set M} {β' : M → Λ}

/-- A helper lemma, one direction of `inducesAlong_iff_of_eqOn_β`: if two rules have the same
`B`, values of `β` equal on `B`, the same graph `T₀` and the same coefficient on corresponding
summands, a reduction induced by the first along `j` is induced by the second.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem inducesAlong_of_eqOn_β {S S' : ReductionRule I₀ M₀ τ R} (hB : S.B = S'.B)
    (hβ : EqOn S.β S'.β S.B) (hl : S.lhs.toLabeledManifoldGraph = S'.lhs.toLabeledManifoldGraph)
    (hr : ∀ (T : WithBoundary I₀ M₀ τ S.B S.β) (T' : WithBoundary I₀ M₀ τ S'.B S'.β),
      T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
        S.rhs (Quot.mk _ T) = S'.rhs (Quot.mk _ T'))
    {φ : OrientationFlavor} {o₀ : φ.Data I₀ M₀} {o : φ.Data I M} {j : M₀ → M}
    {Γ : WithBoundary I M τ B' β'} {Y : LinearManifoldGraph I M τ R B' β'}
    (h : S.InducesAlong φ o₀ o j Γ Y) : S'.InducesAlong φ o₀ o j Γ Y := by
  obtain ⟨SB, Sβ, Sl, Sr⟩ := S
  obtain ⟨SB', Sβ', Sl', Sr'⟩ := S'
  dsimp only at hB hβ hl hr
  subst hB
  obtain ⟨hj, hres, ⟨e, he, hadm⟩, ρ, hρ, hY⟩ := h
  let f : WithBoundary I₀ M₀ τ SB Sβ → WithBoundary I₀ M₀ τ SB Sβ' := fun T ↦
    ⟨T.1, T.ext_eq, fun i b hb ↦ (T.label_outward i b hb).trans (hβ hb)⟩
  let g : WithBoundary I₀ M₀ τ SB Sβ' → WithBoundary I₀ M₀ τ SB Sβ := fun T ↦
    ⟨T.1, T.ext_eq, fun i b hb ↦ (T.label_outward i b hb).trans (hβ hb).symm⟩
  let qf : (Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ ↦ T.Isotopic T'.1) →
      Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ' ↦ T.Isotopic T'.1 :=
    Quot.map f fun _ _ h ↦ h
  let qg : (Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ' ↦ T.Isotopic T'.1) →
      Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ ↦ T.Isotopic T'.1 :=
    Quot.map g fun _ _ h ↦ h
  have hgf : ∀ c, qg (qf c) = c := fun c ↦ by
    induction c using Quot.ind
    rfl
  have hfg : ∀ c, qf (qg c) = c := fun c ↦ by
    induction c using Quot.ind
    rfl
  have hr' : ∀ c, Sr' c = Sr (qg c) := fun c ↦ by
    induction c using Quot.ind with
    | mk T => exact (hr (g T) T rfl).symm
  refine ⟨hj, hl ▸ hres, ?_, ρ ∘ qg, ?_, ?_⟩
  · show ∃ e : Sl'.toLabeledManifoldGraph.Embedding Γ.1, _
    rw [← hl]
    exact ⟨e, he, hadm⟩
  · intro c hc
    rw [hr'] at hc
    obtain ⟨T, Γ', hT, hΓ', hres', hag⟩ := hρ (qg c) hc
    refine ⟨f T, Γ', ?_, hΓ', hres', hag⟩
    rw [← hfg c, ← hT]
    rfl
  · rw [hY, Finsupp.mapDomain_comp]
    congr 1
    ext c
    have hinj : Function.Injective qg := fun a b hab ↦ by rw [← hfg a, ← hfg b, hab]
    rw [← hgf c, Finsupp.mapDomain_apply hinj, hr']

/-- Rules that differ only in the values of `β` off the common external vertices `B` induce the
same reductions along each embedding: if two rules have the same `B`, values of `β` equal on `B`,
the same graph `T₀`, and the same coefficient on summands with the same underlying graph, then
`Γ →ˢ Y` is induced along `j` by the one iff it is by the other. So `β` off `B` is not part of the
cited notion of a rule, whose data are the graphs with their external vertices
labeled alike.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem inducesAlong_iff_of_eqOn_β {S S' : ReductionRule I₀ M₀ τ R} (hB : S.B = S'.B)
    (hβ : EqOn S.β S'.β S.B) (hl : S.lhs.toLabeledManifoldGraph = S'.lhs.toLabeledManifoldGraph)
    (hr : ∀ (T : WithBoundary I₀ M₀ τ S.B S.β) (T' : WithBoundary I₀ M₀ τ S'.B S'.β),
      T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
        S.rhs (Quot.mk _ T) = S'.rhs (Quot.mk _ T'))
    (φ : OrientationFlavor) (o₀ : φ.Data I₀ M₀) (o : φ.Data I M) (j : M₀ → M)
    (Γ : WithBoundary I M τ B' β') (Y : LinearManifoldGraph I M τ R B' β') :
    S.InducesAlong φ o₀ o j Γ Y ↔ S'.InducesAlong φ o₀ o j Γ Y :=
  ⟨inducesAlong_of_eqOn_β hB hβ hl hr,
    inducesAlong_of_eqOn_β hB.symm (fun _ hx ↦ (hβ (hB ▸ hx)).symm) hl.symm
      fun T T' h ↦ (hr T' T h.symm).symm⟩

/-- Rules that differ only in the values of `β` off the common external vertices `B` induce the
same reductions `Γ →ˢ Y` (along some embedding), in each flavour: the corollary of
`inducesAlong_iff_of_eqOn_β` for reductions along some embedding.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem induces_iff_of_eqOn_β {S S' : ReductionRule I₀ M₀ τ R} (hB : S.B = S'.B)
    (hβ : EqOn S.β S'.β S.B) (hl : S.lhs.toLabeledManifoldGraph = S'.lhs.toLabeledManifoldGraph)
    (hr : ∀ (T : WithBoundary I₀ M₀ τ S.B S.β) (T' : WithBoundary I₀ M₀ τ S'.B S'.β),
      T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
        S.rhs (Quot.mk _ T) = S'.rhs (Quot.mk _ T'))
    (φ : OrientationFlavor) (o₀ : φ.Data I₀ M₀) (o : φ.Data I M)
    (Γ : WithBoundary I M τ B' β') (Y : LinearManifoldGraph I M τ R B' β') :
    S.Induces φ o₀ o Γ Y ↔ S'.Induces φ o₀ o Γ Y := by
  constructor
  · rintro ⟨T₀, Γ', j, hT, hΓ, h⟩
    let T₀' : WithBoundary I₀ M₀ τ S'.B S'.β :=
      ⟨T₀.1, T₀.ext_eq.trans hB,
        fun i b hb ↦ (T₀.label_outward i b ((Set.ext_iff.1 hB _).2 hb)).trans (hβ ((Set.ext_iff.1 hB _).2 hb))⟩
    refine ⟨T₀', Γ', j, ?_, hΓ, ?_⟩
    · show S'.lhs.toLabeledManifoldGraph.Isotopic T₀.1
      rw [← hl]
      exact hT
    · exact (inducesAlong_iff_of_eqOn_β (S := { S with lhs := T₀ })
        (S' := { S' with lhs := T₀' }) hB hβ rfl hr φ o₀ o j Γ' Y).1 h
  · rintro ⟨T₀, Γ', j, hT, hΓ, h⟩
    let T₀' : WithBoundary I₀ M₀ τ S.B S.β :=
      ⟨T₀.1, T₀.ext_eq.trans hB.symm,
        fun i b hb ↦ (T₀.label_outward i b ((Set.ext_iff.1 hB _).1 hb)).trans (hβ hb).symm⟩
    refine ⟨T₀', Γ', j, ?_, hΓ, ?_⟩
    · show S.lhs.toLabeledManifoldGraph.Isotopic T₀.1
      rw [hl]
      exact hT
    · exact (inducesAlong_iff_of_eqOn_β (S := { S with lhs := T₀' })
        (S' := { S' with lhs := T₀ }) hB hβ rfl hr φ o₀ o j Γ' Y).2 h

/-- The values of `β` off `B` can be chosen freely: for a rule `S` and any `β''` equal to `S.β` on
`S.B` there is a rule with the same `B`, with `β''`, the same graph `T₀` and the same coefficient
on summands with the same underlying graph; by `inducesAlong_iff_of_eqOn_β` it induces the same
reductions as `S`. So rules differing only off `B` stand for one rule.
See more: Sikora–Westbury, Confluence theory for graphs, §3.4 (unnumbered, prose). -/
theorem exists_β_eq_of_eqOn (S : ReductionRule I₀ M₀ τ R) (β'' : M₀ → Λ)
    (hβ : EqOn S.β β'' S.B) :
    ∃ S' : ReductionRule I₀ M₀ τ R, S'.B = S.B ∧ S'.β = β'' ∧
      S.lhs.toLabeledManifoldGraph = S'.lhs.toLabeledManifoldGraph ∧
      (∀ (T : WithBoundary I₀ M₀ τ S.B S.β) (T' : WithBoundary I₀ M₀ τ S'.B S'.β),
        T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
          S.rhs (Quot.mk _ T) = S'.rhs (Quot.mk _ T')) ∧
      ∀ (φ : OrientationFlavor) (o₀ : φ.Data I₀ M₀) (o : φ.Data I M) (j : M₀ → M)
        (Γ : WithBoundary I M τ B' β') (Y : LinearManifoldGraph I M τ R B' β'),
        S.InducesAlong φ o₀ o j Γ Y ↔ S'.InducesAlong φ o₀ o j Γ Y := by
  obtain ⟨SB, Sβ, Sl, Sr⟩ := S
  dsimp only at hβ ⊢
  let f : WithBoundary I₀ M₀ τ SB Sβ → WithBoundary I₀ M₀ τ SB β'' := fun T ↦
    ⟨T.1, T.ext_eq, fun i b hb ↦ (T.label_outward i b hb).trans (hβ hb)⟩
  let qf : (Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ ↦ T.Isotopic T'.1) →
      Quot fun T T' : WithBoundary I₀ M₀ τ SB β'' ↦ T.Isotopic T'.1 :=
    Quot.map f fun _ _ h ↦ h
  let g : WithBoundary I₀ M₀ τ SB β'' → WithBoundary I₀ M₀ τ SB Sβ := fun U ↦
    ⟨U.1, U.ext_eq, fun i b hb ↦ (U.label_outward i b hb).trans (hβ hb).symm⟩
  let qg : (Quot fun T T' : WithBoundary I₀ M₀ τ SB β'' ↦ T.Isotopic T'.1) →
      Quot fun T T' : WithBoundary I₀ M₀ τ SB Sβ ↦ T.Isotopic T'.1 :=
    Quot.map g fun _ _ h ↦ h
  have hgf : ∀ c, qg (qf c) = c := fun c ↦ by
    induction c using Quot.ind
    rfl
  have hinj : Function.Injective qf := fun a b hab ↦ by rw [← hgf a, ← hgf b, hab]
  have hr : ∀ (T : WithBoundary I₀ M₀ τ SB Sβ) (T' : WithBoundary I₀ M₀ τ SB β''),
      T.toLabeledManifoldGraph = T'.toLabeledManifoldGraph →
        Sr (Quot.mk _ T) = Finsupp.mapDomain qf Sr (Quot.mk _ T') := by
    intro T T' h
    have hT : f T = T' := by
      obtain ⟨T₁, _, _⟩ := T'
      dsimp only at h
      subst h
      rfl
    rw [← hT]
    exact (Finsupp.mapDomain_apply hinj Sr (Quot.mk _ T)).symm
  refine ⟨⟨SB, β'', f Sl, Finsupp.mapDomain qf Sr⟩, rfl, rfl, rfl, hr, ?_⟩
  intro φ o₀ o j Γ Y
  exact inducesAlong_iff_of_eqOn_β (S := ⟨SB, Sβ, Sl, Sr⟩)
    (S' := ⟨SB, β'', f Sl, Finsupp.mapDomain qf Sr⟩) rfl hβ rfl hr φ o₀ o j Γ Y

end ReductionRule

end LabeledManifoldGraph
