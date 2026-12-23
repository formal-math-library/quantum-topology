import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionGroup
import Canon.Other.Proofs.TQFT.BHMV.Collar
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The collar of a standard handlebody is connected and carries the fundamental group

Outside any compact subset of an open standard handlebody lies a connected part near the top, into
which every loop can be pushed. So a surface with a boundary collar in the handlebody is
connected, and every path between two points of one level of the collar is homotopic to a path of
that level.

## Main results

* `Canon.BHMVPlanar.pathConnectedSpace_of_collar`
* `Canon.BHMVPlanar.exists_level_path`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The handlebody as the product of the planar region and the open unit interval. -/
def regionHomeomorph (g : ℕ) :
    planarRegion g × openUnitInterval ≃ₜ standardHandlebodyUnion [g] where
  toFun := thickenedRegionMap g
  invFun := thickenedRegionInv g
  left_inv := leftInverse_thickenedRegionInv g
  right_inv := rightInverse_thickenedRegionInv g
  continuous_toFun := (contMDiff_thickenedRegionMap g).continuous
  continuous_invFun := (contMDiff_thickenedRegionInv g).continuous

/-- The open unit interval is contractible. -/
instance contractibleSpace_openUnitInterval : ContractibleSpace openUnitInterval :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩

/-- Outside a compact subset of the handlebody lie a connected set containing all far points and,
inside it, a part near the top into which every loop there can be pushed. -/
theorem exists_end (K : Set (standardHandlebodyUnion [g])) (hK : IsCompact K) :
    ∃ W T : Set (standardHandlebodyUnion [g]), IsPathConnected W ∧ T ⊆ W ∧ T.Nonempty ∧
      Disjoint K W ∧ IsCompact Wᶜ ∧
      ∀ z ∈ T, ∀ ℓ : Path z z, ∃ ℓ' : Path z z, range ℓ' ⊆ T ∧ ℓ.Homotopic ℓ' := by
  set e := regionHomeomorph g
  have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
  set B : Set (planarRegion g) := Prod.fst '' (e.symm '' K) ∪ {Classical.arbitrary _}
  have hB : IsCompact B := (hK'.image continuous_fst).union isCompact_singleton
  have hBne : B ≠ univ := by
    intro h
    have hc : IsCompact (Subtype.val '' B) := hB.image continuous_subtype_val
    rw [h, image_univ, Subtype.range_coe_subtype] at hc
    rcases isClopen_iff.1 ⟨hc.isClosed, (planarRegion g).isOpen⟩ with h' | h'
    · exact (nonempty_iff_ne_empty.1 ((isPathConnected_planarRegion g).nonempty)) h'
    · have hmem : ((3 * g + 2 : ℝ), (0 : ℝ)) ∈ {x | x ∈ planarRegion g} := by
        rw [h']; trivial
      simpa using (mem_planarRegion.1 hmem).1
  obtain ⟨q₁, hq₁⟩ := (ne_univ_iff_exists_notMem B).1 hBne
  obtain ⟨δ, hδ, hδ2, hKδ⟩ : ∃ δ > (0 : ℝ), δ < 1 / 2 ∧
      ∀ p ∈ e.symm '' K, δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 - δ := by
    obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ p ∈ e.symm '' K,
        m ≤ min (p.2 : ℝ) (1 - p.2) := by
      rcases (e.symm '' K).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨p₀, hp₀, hmin⟩ := hK'.exists_isMinOn h
          (f := fun p => min (p.2 : ℝ) (1 - p.2)) (by fun_prop)
        exact ⟨_, lt_min p₀.2.2.1 (sub_pos.2 p₀.2.2.2), fun p hp => hmin hp⟩
    refine ⟨min m (1 / 4), lt_min hm (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun p hp => ?_⟩
    have h1 := hmle p hp
    have h2 := min_le_left m (1 / 4)
    have h3 := min_le_left (p.2 : ℝ) (1 - p.2)
    have h4 := min_le_right (p.2 : ℝ) (1 - p.2)
    constructor <;> linarith
  let top : openUnitInterval := ⟨1 - δ / 2, by linarith, by linarith⟩
  set W' : Set (planarRegion g × openUnitInterval) :=
    {p | (p.2 : ℝ) < δ ∨ 1 - δ < p.2 ∨ p.1 ∉ B}
  set T' : Set (planarRegion g × openUnitInterval) := {p | 1 - δ < p.2}
  have hW' : IsPathConnected W' := by
    have hvert : ∀ u v : openUnitInterval, JoinedIn W' (q₁, u) (q₁, v) := fun u v =>
      ⟨(PathConnectedSpace.somePath u v).map (f := fun w => (q₁, w)) (by fun_prop),
        fun _ => .inr (.inr hq₁)⟩
    have hhor : ∀ (u : openUnitInterval) (q : planarRegion g),
        ((u : ℝ) < δ ∨ 1 - δ < u) → JoinedIn W' (q₁, u) (q, u) := fun u q hu =>
      ⟨(PathConnectedSpace.somePath q₁ q).map (f := fun w => (w, u)) (by fun_prop),
        fun _ => hu.elim .inl fun h => .inr (.inl h)⟩
    refine ⟨(q₁, top), .inr (.inr hq₁), fun {p} hp => ?_⟩
    rcases hp with h | h | h
    · exact (hvert _ _).trans (hhor _ _ (.inl h))
    · exact (hvert _ _).trans (hhor _ _ (.inr h))
    · exact ((hhor top p.1 (.inr (show 1 - δ < (1 - δ / 2 : ℝ) by linarith))).trans
        ⟨(PathConnectedSpace.somePath top p.2).map (f := fun w => (p.1, w)) (by fun_prop),
          fun _ => .inr (.inr h)⟩)
  refine ⟨e '' W', e '' T', hW'.image e.continuous,
    image_mono fun p hp => .inr (.inl hp), ⟨_, (q₁, top), show 1 - δ < (1 - δ / 2 : ℝ) by linarith,
      rfl⟩, ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ hx ⟨p, hp, rfl⟩
    have hpK : p ∈ e.symm '' K := ⟨e p, hx, e.symm_apply_apply p⟩
    rcases hp with h | h | h
    · linarith [(hKδ p hpK).1]
    · linarith [(hKδ p hpK).2]
    · exact h (.inl ⟨p, hpK, rfl⟩)
  · rw [← e.image_compl]
    refine IsCompact.image ?_ e.continuous
    have hI : IsCompact {u : openUnitInterval | (u : ℝ) ∈ Icc δ (1 - δ)} := by
      refine IsInducing.subtypeVal.isCompact_iff.2 ?_
      convert (isCompact_Icc (a := δ) (b := 1 - δ)) using 1
      ext t
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu,
        fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩⟩
    refine (hB.prod hI).of_isClosed_subset ?_ fun p hp => ?_
    · refine IsOpen.isClosed_compl ?_
      have hh : Continuous fun p : planarRegion g × openUnitInterval => (p.2 : ℝ) := by fun_prop
      exact (isOpen_lt hh continuous_const).union
        ((isOpen_lt continuous_const hh).union
          ((hB.isClosed.preimage continuous_fst).isOpen_compl))
    · simp only [W', mem_compl_iff, mem_ofPred_eq, not_or, not_lt, not_not] at hp
      exact ⟨hp.2.2, hp.1, hp.2.1⟩
  · rintro _ ⟨z, hz, rfl⟩ ℓ
    have hz' : 1 - δ < (z.2 : ℝ) := hz
    set v : ℝ := (1 - δ + z.2) / 2 with hv
    let push : unitInterval × (planarRegion g × openUnitInterval) →
        planarRegion g × openUnitInterval := fun w =>
      (w.2.1, ⟨(1 - (w.1 : ℝ)) * w.2.2 + w.1 * max (w.2.2 : ℝ) v, by
        obtain ⟨a1, a2⟩ := w.1.2
        obtain ⟨b1, b2⟩ := w.2.2.2
        obtain ⟨c1, c2⟩ := z.2.2
        have hm : max (w.2.2 : ℝ) v < 1 := max_lt b2 (by simp only [hv]; linarith)
        have hm' := le_max_left (w.2.2 : ℝ) v
        constructor <;> nlinarith⟩)
    have hpush : Continuous push := by fun_prop
    have hfix : ∀ s, push (s, z) = z := fun s => Prod.ext rfl (Subtype.ext (by
      simp only [push]
      rw [max_eq_left (by simp only [hv]; linarith)]
      ring))
    let G : C(unitInterval × standardHandlebodyUnion [g], standardHandlebodyUnion [g]) :=
      ⟨fun w => e (push (w.1, e.symm w.2)), by fun_prop⟩
    have h0 : ∀ x, G (0, x) = x := fun x => by
      show e (push (0, e.symm x)) = x
      rw [show push (0, e.symm x) = e.symm x from Prod.ext rfl (Subtype.ext (by simp [push]))]
      exact e.apply_symm_apply x
    have hend : ∀ s, G (s, e z) = e z := fun s => by
      show e (push (s, e.symm (e z))) = e z
      rw [e.symm_apply_apply, hfix]
    let ℓ' : Path (e z) (e z) :=
      { toFun := fun t => G (1, ℓ t)
        continuous_toFun := by fun_prop
        source' := by simp [hend]
        target' := by simp [hend] }
    refine ⟨ℓ', ?_, ⟨{ toFun := fun w => G (w.1, ℓ w.2)
                       continuous_toFun := by fun_prop
                       map_zero_left := fun t => h0 _
                       map_one_left := fun t => rfl
                       prop' := fun s t ht => ?_ }⟩⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨push (1, e.symm (ℓ t)), ?_, rfl⟩
      show 1 - δ < (1 - ((1 : unitInterval) : ℝ)) * (e.symm (ℓ t)).2 +
        ((1 : unitInterval) : ℝ) * max ((e.symm (ℓ t)).2 : ℝ) v
      have := le_max_right ((e.symm (ℓ t)).2 : ℝ) v
      simp only [Icc.coe_one]
      simp only [hv] at this ⊢
      linarith
    · rcases ht with rfl | rfl
      · simp [hend]
      · simp [hend]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {c : F × openUnitInterval → standardHandlebodyUnion [g]}

/-- A surface with a boundary collar in a standard handlebody is connected by paths. -/
theorem pathConnectedSpace_of_collar [LocallyPathConnectedSpace F]
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c) : PathConnectedSpace F := by
  obtain ⟨W, T, hW, hTW, hT, hKW, hWc, -⟩ :=
    exists_end _ (hc.isCompact_compl middleHeight)
  have hWsub : W ⊆ c '' (univ ×ˢ Ioi middleHeight) := fun x hx => by
    by_contra h
    exact disjoint_left.1 hKW h hx
  obtain ⟨t, ht⟩ := hc.exists_disjoint _ hWc
  obtain ⟨u, hu⟩ : ∃ u : openUnitInterval, t < u :=
    ⟨⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
      show (t : ℝ) < ((t : ℝ) + 1) / 2 by linarith [t.2.2]⟩
  have hin : ∀ x : F, c (x, u) ∈ W := fun x => by
    by_contra h
    exact disjoint_left.1 ht h ⟨(x, u), ⟨trivial, hu⟩, rfl⟩
  obtain ⟨x₀, -⟩ : ∃ x₀ : F, True := by
    obtain ⟨z, hz⟩ := hT
    obtain ⟨p, -, -⟩ := hWsub (hTW hz)
    exact ⟨p.1, trivial⟩
  have : Nonempty (F × openUnitInterval) := ⟨(x₀, u)⟩
  refine pathConnectedSpace_iff_connectedSpace.2 (connectedSpace_iff_univ.2
    ⟨⟨x₀, trivial⟩, isPreconnected_of_forall x₀ fun y _ => ⟨(fun w => (Function.invFun c w).1) '' W,
      subset_univ _, ?_, ?_, ?_⟩⟩)
  · exact ⟨_, hin x₀, by simp [Function.leftInverse_invFun hc.injective (x₀, u)]⟩
  · exact ⟨_, hin y, by simp [Function.leftInverse_invFun hc.injective (y, u)]⟩
  · refine hW.isConnected.isPreconnected.image _ fun w hw => ?_
    obtain ⟨p, -, rfl⟩ := hWsub hw
    refine (hc.isOpenEmbedding.continuousAt_iff.1 ?_).continuousWithinAt
    exact continuous_fst.continuousAt.congr (Eventually.of_forall fun q => by
      simp [Function.leftInverse_invFun hc.injective q])

/-- A path of the handlebody between two points of one level of the collar is homotopic to a path
of that level. -/
theorem exists_level_path [PathConnectedSpace F]
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c) {x y : F}
    (h : openUnitInterval) (α : Path (c (x, h)) (c (y, h))) :
    ∃ β : Path x y, α.Homotopic
      ((β.prod (Path.refl h)).map hc.contMDiff.continuous) := by
  obtain ⟨W, T, -, hTW, ⟨z, hz⟩, hKW, -, hloop⟩ := exists_end _ (hc.isCompact_compl middleHeight)
  have hTc : T ⊆ range c := fun w hw => by
    by_contra h'
    exact disjoint_left.1 hKW (fun hm => h' (image_subset_range _ _ hm)) (hTW hw)
  obtain ⟨⟨z₀, h₀⟩, rfl⟩ := hTc hz
  -- join both ends to `z` inside the collar
  let a : Path (z₀, h₀) (x, h) :=
    (PathConnectedSpace.somePath z₀ x).prod (PathConnectedSpace.somePath h₀ h)
  let b : Path (z₀, h₀) (y, h) :=
    (PathConnectedSpace.somePath z₀ y).prod (PathConnectedSpace.somePath h₀ h)
  have hcc := hc.contMDiff.continuous
  obtain ⟨ℓ', hℓ', hhom⟩ := hloop _ hz (((a.map hcc).trans α).trans (b.map hcc).symm)
  have hr : ∀ t, ∃ p, c p = ℓ' t := fun t => hTc (hℓ' ⟨t, rfl⟩)
  choose P hP using hr
  let L : Path (z₀, h₀) (z₀, h₀) :=
    { toFun := P
      continuous_toFun := hc.isOpenEmbedding.isInducing.continuous_iff.2
        (by simpa [Function.comp_def, hP] using ℓ'.continuous)
      source' := hc.injective (by rw [hP, ℓ'.source])
      target' := hc.injective (by rw [hP, ℓ'.target]) }
  let Q : Path (x, h) (y, h) := (a.symm.trans L).trans b
  refine ⟨Q.map continuous_fst, ?_⟩
  have hQ : Q.Homotopic ((Q.map continuous_fst).prod (Path.refl h)) := by
    have h2 : (Q.map continuous_snd).Homotopic (Path.refl h) :=
      SimplyConnectedSpace.paths_homotopic _ _
    obtain ⟨G⟩ := h2
    exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl (Q.map continuous_fst)) G).cast
      (Path.ext rfl) rfl⟩
  have hL : L.map hcc = ℓ' := Path.ext (funext hP)
  refine Path.Homotopic.trans ?_ (hQ.map ⟨c, hcc⟩)
  have hmap : Q.map hcc = ((a.map hcc).symm.trans ℓ').trans (b.map hcc) := by
    simp only [Q, Path.map_trans, Path.map_symm, hL]
  show α.Homotopic (Q.map hcc)
  rw [hmap]
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h3 := Path.Homotopic.Quotient.eq.2 hhom
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h3 ⊢
  rw [← h3]
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

end Canon.BHMVPlanar
