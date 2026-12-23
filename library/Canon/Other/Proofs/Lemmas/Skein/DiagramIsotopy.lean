import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy

/-!
# Isotopy of simple diagrams is an equivalence relation

Disjoint circles with the same points are the same circles, so the components at the end of one
isotopy are matched with those at the start of the next; an isotopy is then reversed, or composed
with the next one, component by component, without ever making two components meet.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]

namespace SimpleClosedCurve

/-- A curve inside a finite family of disjoint curves lies on one of them. -/
lemma exists_range_subset {m : ℕ} (γ : SimpleClosedCurve I F) {δ : Fin m → SimpleClosedCurve I F}
    (hδ : Pairwise fun i j => Disjoint (δ i).range (δ j).range)
    (h : γ.range ⊆ ⋃ j, (δ j).range) : ∃ j, γ.range ⊆ (δ j).range := by
  classical
  have hcl : ∀ k, IsClosed (δ k).range := fun k => by
    have hp : Function.Periodic (δ k).toFun 1 := (δ k).periodic
    exact (hp.compact_of_continuous one_ne_zero (δ k).contMDiff_toFun.continuous).isClosed
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h (show γ.toFun 0 ∈ γ.range from ⟨0, rfl⟩))
  refine ⟨j, ?_⟩
  have hc : IsClosed (⋃ k ∈ {k | k ≠ j}, (δ k).range) :=
    (Set.toFinite _).isClosed_biUnion fun k _ => hcl k
  have hd : Disjoint (δ j).range (⋃ k ∈ {k | k ≠ j}, (δ k).range) :=
    disjoint_iUnion₂_right.2 fun k hk => hδ (Ne.symm hk)
  have hsub : γ.range ⊆ (δ j).range ∪ ⋃ k ∈ {k | k ≠ j}, (δ k).range := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h hx)
    by_cases e : k = j
    · exact .inl (e ▸ hk)
    · exact .inr (mem_biUnion e hk)
  have hp : Function.Periodic γ.toFun 1 := γ.periodic
  rcases isPreconnected_iff_subset_of_fully_disjoint_closed
    ((hp.compact_of_continuous one_ne_zero γ.contMDiff_toFun.continuous).isClosed)
    |>.1 (isConnected_range γ.contMDiff_toFun.continuous).isPreconnected _ _ (hcl j) hc hsub hd
    with h1 | h1
  · exact h1
  · exact absurd (h1 ⟨0, rfl⟩) (hd.notMem_of_mem_left hj)

/-- Two families of disjoint curves with the same points are the same circles. -/
lemma exists_equiv_of_iUnion_range_eq {n m : ℕ} {γ : Fin n → SimpleClosedCurve I F}
    {δ : Fin m → SimpleClosedCurve I F}
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (hδ : Pairwise fun i j => Disjoint (δ i).range (δ j).range)
    (h : ⋃ i, (γ i).range = ⋃ j, (δ j).range) :
    ∃ e : Fin n ≃ Fin m, ∀ i, (γ i).range = (δ (e i)).range := by
  choose f hf using fun i => (γ i).exists_range_subset hδ
    (h ▸ subset_iUnion (fun i => (γ i).range) i)
  choose g hg using fun j => (δ j).exists_range_subset hγ
    (h.symm ▸ subset_iUnion (fun j => (δ j).range) j)
  have hgf : ∀ i, g (f i) = i := fun i => by
    by_contra hne
    exact (hγ hne).notMem_of_mem_left (((hf i).trans (hg _)) ⟨0, rfl⟩) ⟨0, rfl⟩
  have hfg : ∀ j, f (g j) = j := fun j => by
    by_contra hne
    exact (hδ hne).notMem_of_mem_left (((hg j).trans (hf _)) ⟨0, rfl⟩) ⟨0, rfl⟩
  exact ⟨⟨f, g, hgf, hfg⟩, fun i => (hf i).antisymm (by simpa [hgf] using hg (f i))⟩

end SimpleClosedCurve

namespace SimpleDiagram

open SimpleClosedCurve

omit [T2Space F] in
lemma IsIsotopic.refl (D : SimpleDiagram I F) : D.IsIsotopic D :=
  ⟨fun i _ => D.component i, fun i => (D.component i).contMDiff_toFun.comp contMDiff_snd,
    fun _ => D.disjoint, fun _ => rfl, rfl⟩

variable [IsManifold I ∞ F]

lemma IsIsotopic.symm {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') : D'.IsIsotopic D := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  obtain ⟨e, he⟩ := exists_equiv_of_iUnion_range_eq (hd 1) D'.disjoint h1
  choose u hu hD' using fun i => exists_eq_reparam (he i).symm.subset
  refine ⟨fun j s => (Φ (e.symm j) (1 - s)).reparam (u (e.symm j)) (hu _), fun j =>
    SimpleClosedCurve.IsIsotopic.contMDiff_reparam (hΦ _) (contDiff_const.sub contDiff_id) (hu _),
    fun s i j hij => ?_, fun j => ?_, ?_⟩
  · show Disjoint (SimpleClosedCurve.range _) (SimpleClosedCurve.range _)
    rw [range_reparam, range_reparam]
    exact hd _ (e.symm.injective.ne hij)
  · show ((Φ (e.symm j) (1 - 0)).reparam _ _).toFun = _
    rw [sub_zero, hD', e.apply_symm_apply]
  · simp only [range_reparam, sub_self]
    rw [e.symm.surjective.iUnion_comp fun i => (Φ i 0).range]
    exact iUnion_congr fun i => congrArg Set.range (h0 i)

lemma IsIsotopic.trans {D D' D'' : SimpleDiagram I F} (h : D.IsIsotopic D')
    (h' : D'.IsIsotopic D'') : D.IsIsotopic D'' := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  obtain ⟨Ψ, hΨ, hd', h0', h1'⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv_of_iUnion_range_eq (hd 1) D'.disjoint h1
  choose u hu hΦ1 using fun i => exists_eq_reparam (he i).subset
  refine ⟨fun i => SimpleClosedCurve.IsIsotopic.concat (Φ i) (Ψ (e i)) (hu i), fun i =>
    SimpleClosedCurve.IsIsotopic.contMDiff_concat (hu i) (hΦ i) (hΨ _) ?_, fun s i j hij => ?_,
    fun i => ?_, ?_⟩
  · rw [← hΦ1]
    exact funext fun t => (congrFun (h0' (e i)) (u i t)).symm
  · simp only [SimpleClosedCurve.IsIsotopic.concat]
    split_ifs
    · exact hd _ hij
    · rw [range_reparam, range_reparam]
      exact hd' _ (e.injective.ne hij)
  · show (SimpleClosedCurve.IsIsotopic.concat (Φ i) (Ψ (e i)) (hu i) 0).toFun = _
    rw [SimpleClosedCurve.IsIsotopic.concat_zero, h0]
  · simp only [SimpleClosedCurve.IsIsotopic.range_concat_one]
    rw [e.surjective.iUnion_comp fun j => (Ψ j 1).range, h1']

/-- Isotopy of simple diagrams is an equivalence relation. -/
theorem isIsotopic_equivalence : Equivalence (IsIsotopic (I := I) (F := F)) :=
  ⟨IsIsotopic.refl, IsIsotopic.symm, IsIsotopic.trans⟩

omit [IsManifold I ∞ F] in
/-- Isotopic diagrams have as many components as each other. -/
lemma IsIsotopic.numComponents_eq {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') :
    D.numComponents = D'.numComponents := by
  obtain ⟨Φ, -, hd, -, h1⟩ := h
  obtain ⟨e, -⟩ := exists_equiv_of_iUnion_range_eq (hd 1) D'.disjoint h1
  exact Fin.equiv_iff_eq.1 ⟨e⟩

end SimpleDiagram

end Canon
