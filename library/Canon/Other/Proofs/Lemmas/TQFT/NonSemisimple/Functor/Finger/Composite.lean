import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Cap
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Cut
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.CutClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Push

/-!
# Cobordisms with fingers are composites with finger caps

The part below height one of a cobordism with fingers of a projective colour is admissible: a
strand of projective colour in the collar has an end on the level, and a loop is raised to below
the level along the collar unless it meets the component of an arch.

## Main results

* `Canon.DecoratedCobordism.HasFinger.admissible`;
* `Canon.DecoratedCobordism.IsFingerCap.exists_isComposite`: with a strand of a projective colour
  in the component of each plane, a cobordism is a composite of some cobordism and the finger cap.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open CollarStretch DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T : DecoratedSurface r} {n : ℕ}
  {W : DecoratedCobordism R S} {κ : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
  {V : UnrolledWeightModule r}

namespace HasFinger

variable (hW : W.HasFinger κ V)

/-- Where a strand runs in the cylinder of the collar it is one of the finger graph, of the same
colour, and conversely. -/
lemma strand_iff {m : W.Carrier} (hm : m ∈ range (cylinderPart W.bordism.outCollar))
    (c : UnrolledWeightModule r) :
    (∃ s, W.graph.strandColour s = c ∧ ∃ u ∈ W.graph.domain s, W.graph.curve s u = m) ↔
      ∃ e, (hW.planes.fingerGraph V).strandColour e = c ∧
        ∃ u ∈ (hW.planes.fingerGraph V).domain e,
          cylinderPart W.bordism.outCollar ((hW.planes.fingerGraph V).curve e u) = m := by
  constructor
  · rintro ⟨s, rfl, u, hu, rfl⟩
    obtain ⟨e, u', hu', -, hq⟩ := hW.strandsAlong_eq.subset ⟨s, u, hu, hm, rfl⟩
    exact ⟨e, (congrArg Prod.fst hq).symm, u', hu',
      (congrArg (fun q : _ × TangentBundle (collarModel 2) W.Carrier × _ ↦ q.2.1.proj) hq).symm⟩
  · rintro ⟨e, rfl, u, hu, rfl⟩
    obtain ⟨s, u', hu', -, hq⟩ := hW.strandsAlong_eq.superset ⟨e, u, hu, trivial, rfl⟩
    exact ⟨s, (congrArg Prod.fst hq).symm, u', hu',
      (congrArg (fun q : _ × TangentBundle (collarModel 2) W.Carrier × _ ↦ q.2.1.proj) hq).symm⟩

/-- Every strand of the finger graph stands on the bottom. -/
lemma exists_bottom (e : (hW.planes.fingerGraph V).Strand) :
    ∃ u ∈ (hW.planes.fingerGraph V).domain e,
      ((hW.planes.fingerGraph V).curve e u).2 = 0 := by
  rcases e with e | e
  · exact Fin.elim0 e
  obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
  rcases e with i | i
  · refine ⟨if S.sign i then 1 else 0, ?_, ?_⟩
    · show _ ∈ Icc (0 : ℝ) 1
      split_ifs <;> simp
    · show ((hW.planes.fingerGraph V).edge _ _).proj.2 = 0
      rw [hW.planes.edge_line i]
      refine Subtype.ext ((coe_segmentHeight _ ?_).trans ?_)
      · split_ifs <;> simp
      · cases S.sign i <;> simp
  · refine ⟨0, by show (0 : ℝ) ∈ Icc (0 : ℝ) 1; simp, ?_⟩
    show ((hW.planes.fingerGraph V).edge _ _).proj.2 = 0
    rw [hW.planes.edge_arch i, archBand_proj]
    exact Subtype.ext (by rw [coe_archTime ⟨le_rfl, zero_le_one⟩]; simp)

/-- A strand of the finger graph in a component gives a strand of its colour there on the level. -/
lemma exists_strand_level {e : (hW.planes.fingerGraph V).Strand} {u : ℝ}
    (hu : u ∈ (hW.planes.fingerGraph V).domain e) {x : W.Carrier}
    (hx : cylinderPart W.bordism.outCollar ((hW.planes.fingerGraph V).curve e u) ∈
      connectedComponent x) :
    ∃ s, W.graph.strandColour s = (hW.planes.fingerGraph V).strandColour e ∧
      ∃ t ∈ W.graph.domain s, W.graph.curve s t ∈ connectedComponent x ∧
        W.bordism.outLevel (W.graph.curve s t) ≤ 0 := by
  obtain ⟨u₀, hu₀, h0⟩ := hW.exists_bottom e
  obtain ⟨s, hs, t, ht, hst⟩ := (hW.strand_iff ⟨_, rfl⟩ _).2 ⟨e, rfl, u₀, hu₀, rfl⟩
  refine ⟨s, hs, t, ht, ?_, ?_⟩
  · rw [hst]
    have hc := ((hW.planes.fingerGraph V).contMDiffOn_curve e).continuousOn
    have hp : IsPreconnected ((hW.planes.fingerGraph V).domain e) := by
      rcases e with l | l
      exacts [Fin.elim0 l, isPreconnected_Icc]
    rw [connectedComponent_eq hx]
    exact (hp.image _ (W.bordism.contMDiff_cylinderPart.continuous.comp_continuousOn hc)
      ).subset_connectedComponent ⟨u, hu, rfl⟩ ⟨u₀, hu₀, rfl⟩
  · rw [hst, Bordism.outLevel_cylinderPart, h0]
    simp

include hW in
/-- In a component without arches a point off the graph is raised off the graph. -/
lemma raise_notMem_image {x : W.Carrier}
    (harch : ∀ (i : Fin n), ∀ u ∈ Icc (0 : ℝ) 1, cylinderPart W.bordism.outCollar
      (κ i (archPlace u), archTime u) ∉ connectedComponent x)
    (v : Icc (0 : ℝ) 1) {m : W.Carrier} (hm : m ∈ connectedComponent x)
    (hn : m ∉ W.graph.image) : W.bordism.raise v m ∉ W.graph.image := fun hi ↦ by
  by_cases hL : m ∈ range (cylinderPart W.bordism.outCollar)
  · obtain ⟨⟨y, t⟩, rfl⟩ := hL
    obtain ⟨t', ht'⟩ := W.bordism.exists_raise_cylinderPart v y t
    rw [ht'] at hi
    have hmem : (y, t') ∈ (hW.planes.fingerGraph V).image :=
      (injective_cylinderPart W.bordism.isOpenEmbedding_outCollar).mem_set_image.1
        (hW.image_inter.subset ⟨hi, _, rfl⟩)
    rcases (hW.planes.image_fingerGraph V).subset hmem with ⟨hy, -⟩ | h
    · exact hn (hW.image_inter.superset ⟨(y, t),
        (hW.planes.image_fingerGraph V).superset (Or.inl ⟨hy, trivial⟩), rfl⟩).1
    · obtain ⟨i, ⟨z, s⟩, ⟨h0, hs⟩, he⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hb := abs_le.1 (Arch.abs_le_one_of_height_nonneg (hs ▸ s.2.1))
      have hu : (z 1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
      refine harch i _ hu ?_
      have hz : archPlace ((z 1 + 1) / 2) = z := by
        ext j; fin_cases j <;> simp [archPlace] at h0 ⊢ <;> linarith
      rw [connectedComponent_eq hm, hz]
      exact (isPreconnected_range (W.bordism.contMDiff_cylinderPart.continuous.comp
        (continuous_const (y := κ i z).prodMk continuous_id))).subset_connectedComponent
        ⟨t, rfl⟩ ⟨_, rfl⟩
  · rw [W.bordism.raise_of_outLevel_nonpos v.2.2
      (le_of_lt (not_le.1 fun h ↦ hL (W.bordism.outLevel_nonneg_iff.1 h)))] at hi
    exact hn hi

include hW in
/-- The part below the level is admissible. -/
theorem admissible [CategoryTheory.Projective V] (x : W.Carrier) (hx : W.bordism.outLevel x ≤ 0)
    (hdis : Disjoint (connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x)
      W.bordism.inBoundary) :
    (∃ s, CategoryTheory.Projective (W.graph.strandColour s) ∧ ∃ t ∈ W.graph.domain s,
      W.graph.curve s t ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∨
    ∃ γ : C(Circle, W.Complement),
      (∀ w, (γ w : W.Carrier) ∈ connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x) ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom W.omega (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
  set K := connectedComponentIn {p | W.bordism.outLevel p ≤ 0} x
  have hr : Continuous (W.bordism.raise 1) :=
    W.bordism.continuous_raise.comp
      ((continuous_const (y := (1 : Icc (0 : ℝ) 1))).prodMk continuous_id)
  have hF : W.bordism.raise 1 '' connectedComponent x ⊆ {p | W.bordism.outLevel p ≤ 0} := by
    rintro _ ⟨m, -, rfl⟩
    exact W.bordism.outLevel_raise_one m
  have hK : ∀ m ∈ connectedComponent x, W.bordism.raise 1 m ∈ K := fun m hm ↦
    (isPreconnected_connectedComponent.image _ hr.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponent, W.bordism.raise_of_outLevel_nonpos le_rfl hx⟩
      hF ⟨m, hm, rfl⟩
  have hK' : ∀ m ∈ connectedComponent x, W.bordism.outLevel m ≤ 0 → m ∈ K := fun m hm h ↦
    W.bordism.raise_of_outLevel_nonpos le_rfl h ▸ hK m hm
  have hdis' : Disjoint (connectedComponent x) W.bordism.inBoundary := by
    refine disjoint_left.2 fun m hm ⟨y, hy⟩ ↦ disjoint_left.1 hdis (hK' m hm ?_) ⟨y, hy⟩
    rw [← hy]
    exact (W.bordism.outLevel_inFace_neg y).le
  by_cases harch : ∃ i : Fin n, ∃ u ∈ Icc (0 : ℝ) 1, cylinderPart W.bordism.outCollar
      (κ i (archPlace u), archTime u) ∈ connectedComponent x
  · obtain ⟨i, u, hu, hm⟩ := harch
    obtain ⟨s, hs, t, ht, h1, h2⟩ := hW.exists_strand_level
      (e := Sum.inr (finSumFinEquiv (Sum.inr i))) (u := u) hu (x := x)
      (by show cylinderPart _ ((hW.planes.fingerGraph V).edge _ u).proj ∈ _
          rw [hW.planes.edge_arch i]
          exact hm)
    refine Or.inl ⟨s, ?_, t, ht, hK' _ h1 h2⟩
    rw [hs]
    show CategoryTheory.Projective (Sum.elim _ _ (finSumFinEquiv.symm _))
    rw [Equiv.symm_apply_apply]
    exact ‹CategoryTheory.Projective V›
  push Not at harch
  rcases W.admissible x hdis' with ⟨s, hs, hm⟩ | ⟨γ, hγ, hint⟩
  · have h0 : (0 : ℝ) ∈ W.graph.domain s := by
      rcases s with l | l
      exacts [trivial, ⟨le_rfl, zero_le_one⟩]
    rcases le_or_gt (W.bordism.outLevel (W.graph.curve s 0)) 0 with h | h
    · exact Or.inl ⟨s, hs, 0, h0, hK' _ hm h⟩
    obtain ⟨e, he, u, hu, hue⟩ :=
      (hW.strand_iff (W.bordism.outLevel_nonneg_iff.1 h.le) _).1 ⟨s, rfl, 0, h0, rfl⟩
    obtain ⟨s', hs', t, ht, h1, h2⟩ := hW.exists_strand_level hu (x := x) (hue ▸ hm)
    exact Or.inl ⟨s', hs'.trans he ▸ hs, t, ht, hK' _ h1 h2⟩
  · have hγK : ∀ w, (γ w : W.Carrier) ∈ connectedComponent x := fun w ↦ by
      rw [connectedComponent_eq hγ]
      exact (isPreconnected_range (continuous_subtype_val.comp γ.continuous)
        ).subset_connectedComponent ⟨1, rfl⟩ ⟨w, rfl⟩
    have hoff : ∀ (v : Icc (0 : ℝ) 1) (w : Circle), W.bordism.raise v (γ w) ∉ W.graph.image :=
      fun v w ↦ hW.raise_notMem_image harch v (hγK w) (γ w).2
    let γ' : C(Circle, W.Complement) :=
      ⟨fun w ↦ ⟨W.bordism.raise 1 (γ w), hoff 1 w⟩,
        (hr.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
    have hhom : γ.Homotopic γ' := ⟨{
      toFun := fun p ↦ ⟨W.bordism.raise p.1 (γ p.2), hoff p.1 p.2⟩
      continuous_toFun := (W.bordism.continuous_raise.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun w ↦ Subtype.ext (W.bordism.raise_zero _)
      map_one_left := fun w ↦ rfl }⟩
    exact Or.inr ⟨γ', fun w ↦ hK _ (hγK w), fun m ↦
      loopHomologyClass_eq_of_homotopic hhom ▸ hint m⟩

end HasFinger

/-- A cobordism with fingers of a projective colour is a composite of some cobordism and any
finger cap over the same planes. -/
theorem IsFingerCap.exists_isComposite_of_hasFinger [CategoryTheory.Projective V]
    [Nontrivial V.obj] {C : DecoratedCobordism T S} (hC : C.IsFingerCap κ V)
    (hW : W.HasFinger κ V) : ∃ Wp : DecoratedCobordism R T, IsComposite Wp C W := by
  obtain ⟨ι, Φ, hΦ, hbase, c, hc, hk⟩ := hW.exists_collarPiece_class hC
  exact hΦ.exists_isComposite hbase hW.admissible hc hk

/-- A strand of a colour in the component of a point of the outgoing surface is one in any
diffeomorphic cobordism. -/
theorem IsDiffeomorphic.exists_strand_mem {M N : DecoratedCobordism R S} (h : M.IsDiffeomorphic N)
    {e : M.graph.Strand} {y : S.surface.carrier}
    (he : M.graph.curve e 0 ∈ connectedComponent (M.bordism.outFace y)) :
    ∃ e', N.graph.strandColour e' = M.graph.strandColour e ∧
      N.graph.curve e' 0 ∈ connectedComponent (N.bordism.outFace y) := by
  obtain ⟨-, φ, -, -, hout, hG, -⟩ := h
  obtain ⟨e', ρ, -, -, hD, hcol, hcur⟩ := hG.exists_strand e
  have h0 : (0 : ℝ) ∈ M.graph.domain e := by
    rcases e with l | l
    exacts [trivial, left_mem_Icc.2 zero_le_one]
  have h0' : (0 : ℝ) ∈ N.graph.domain e' := by
    rcases e' with l | l
    exacts [trivial, left_mem_Icc.2 zero_le_one]
  have hpre : IsPreconnected (N.graph.domain e') := by
    rcases e' with l | l
    exacts [isPreconnected_univ, isPreconnected_Icc]
  refine ⟨e', hcol, ?_⟩
  rw [← hout, connectedComponent_eq (φ.continuous.image_connectedComponent_subset _ ⟨_, he, rfl⟩),
    hcur 0 h0]
  exact (hpre.image _ fun t ht ↦
    (N.graph.mdifferentiableWithinAt_curve e' ht).continuousWithinAt).subset_connectedComponent
      ⟨ρ 0, hD h0, rfl⟩ ⟨0, h0', rfl⟩

/-- A cobordism with a strand of the projective colour of a finger cap in the component of each
of its planes is a composite of some cobordism and the cap. -/
theorem IsFingerCap.exists_isComposite [CategoryTheory.Projective V] [Nontrivial V.obj]
    {C : DecoratedCobordism T S} (hC : C.IsFingerCap κ V) (W : DecoratedCobordism R S)
    (hsite : ∀ i, ∃ e, W.graph.strandColour e = V ∧
      W.graph.curve e 0 ∈ connectedComponent (W.bordism.outFace (κ i 0))) :
    ∃ Wp : DecoratedCobordism R T, IsComposite Wp C W := by
  obtain ⟨W₁, h₁, hW₁, -⟩ := W.exists_adaptedCollars
  obtain ⟨W₂, h₂, hW₂⟩ := W₁.exists_isDiffeomorphic_hasFinger hC.planes V hW₁ fun i ↦ by
    obtain ⟨e, he, hm⟩ := hsite i
    obtain ⟨e', he', hm'⟩ := h₁.exists_strand_mem hm
    exact ⟨e', he'.trans he, hm'⟩
  obtain ⟨Wp, hWp⟩ := hC.exists_isComposite_of_hasFinger hW₂
  exact ⟨Wp, hWp.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (h₁.trans h₂).symm⟩

end Canon.DecoratedCobordism

end
