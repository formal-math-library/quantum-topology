import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.DeepModel
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Canon.Other.Proofs.Lemmas.Skein.Curve.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.NegativeEuler
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureIsotopy
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.IsotopyExtension
import Canon.Other.Proofs.Manifold.Surface.FiniteType

/-!
# The peripheral loops of a punctured closed surface

On a smooth oriented surface of genus `g` with `p` punctures and negative Euler characteristic
there are `p` peripheral loops which bound no disc and are pairwise not isotopic, each with
isotopic copies outside every compact set. A compact set lies in a deep model, which is a closed
surface less points, and there peripheral loops are round loops at the points.

## Main results

* `Canon.IsPuncturedClosedSurface.exists_peripheralLoops`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace SimpleClosedCurve

omit [IsManifold (𝓡 2) ∞ F] in
/-- Curves with the same points are isotopic. -/
lemma IsIsotopic.of_range_eq {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.range = δ.range) :
    γ.IsIsotopic δ :=
  ⟨fun _ => γ, γ.contMDiff_toFun.comp contMDiff_snd, rfl, h⟩

/-- On an oriented surface a curve isotopic to one that bounds a disc bounds a disc. -/
theorem IsIsotopic.boundsDisc [T2Space F] (o : ManifoldOrientation (𝓡 2) F)
    {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.IsIsotopic δ) (hγ : γ.BoundsDisc) :
    δ.BoundsDisc := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨f, hf, hfb⟩ := hγ
  obtain ⟨φ, -, hφ⟩ := exists_homeomorph_of_curveFamily finrank_euclideanSpace_fin o
    (Φ := fun _ : Fin 1 => Φ) (fun _ => hΦ) (fun _ => Subsingleton.pairwise) 1
  refine ⟨φ ∘ f, φ.isEmbedding.comp hf, ?_⟩
  rw [image_comp, hfb, ← h1, SimpleClosedCurve.range, ← h0, ← range_comp]
  exact congrArg Set.range (funext (hφ 0))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {f : M → F}

omit [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ M] in
/-- An injective immersion carries isotopic curves to isotopic curves. -/
lemma IsIsotopic.map_of_immersion (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hi : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) f x)) {γ δ : SimpleClosedCurve (𝓡 2) M}
    (h : γ.IsIsotopic δ) : (γ.map hf hi himm).IsIsotopic (δ.map hf hi himm) := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  exact ⟨fun s => (Φ s).map hf hi himm, hf.comp hΦ, funext fun t => congrArg f (congrFun h0 t),
    by rw [range_map, range_map, h1]⟩

end SimpleClosedCurve

namespace EndSystem

open Skein SimpleClosedCurve

variable [T2Space F] [SecondCountableTopology F]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S]
  [CompactSpace S] {V : Finset S} [Nonempty ↥V] {h : F ≃ₜ ((V : Set S)ᶜ : Set S)}
  {c : ↥V → ℂ → S} {g : ℕ} (o : ManifoldOrientation (𝓡 2) F) (hS : IsSurfaceOfType g 0 S)
  (D : EndSystem F ↥V) (hD : D.IsExtendedBy h c)

include o hS hD in
/-- The compact sets of the surface lie in open pieces where the cores of the bands are isotopic to
round loops at the punctures of a closed surface of genus `g`. -/
theorem exists_roundModel {K : Set F} (hK : IsCompact K) :
    ∃ (T : ClosedOrientedManifold 2) (P : ↥V → T.carrier) (U : Opens T.carrier) (f : U → F),
      IsSurfaceOfType g 0 T.carrier ∧ Injective P ∧ (U : Set T.carrier) = (Set.range P)ᶜ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f ∧ K ⊆ Set.range f ∧
      ∀ v, ∃ (γ : SimpleClosedCurve (𝓡 2) U) (e : ℂ → T.carrier)
        (he : IsPunctureChart (𝓡 2) U e (P v)), f '' γ.range = (D.isEndBand v).loop.range ∧
          ∀ r (hr : 0 < r), γ.IsIsotopic (he.loop hr) := by
  obtain ⟨T, P, U, f, hT, hP, hU, hf, hi, hKf, hγ⟩ := exists_deepModel o hS D hD hK
  refine ⟨T, P, U, f, hT, hP, hU, hf, hi, hKf, fun v => ?_⟩
  obtain ⟨γ, hγr, hγp⟩ := hγ v
  have := hT.connectedSpace
  have hfin : (U : Set T.carrier)ᶜ.Finite := by rw [hU, compl_compl]; exact finite_range P
  obtain ⟨e, he⟩ := exists_isPunctureChart (I := 𝓡 2) finrank_euclideanSpace_fin hfin
    (show P v ∉ U from fun hv => hU.le hv (mem_range_self v))
  exact ⟨γ, e, he, hγr, fun r hr => hγp.isIsotopic_loop he hr⟩

variable (hχ : surfaceEulerChar g V.card < 0)

include o hS hD hχ in
/-- With negative Euler characteristic the cores of the bands bound no disc. -/
theorem not_boundsDisc_loop (v : ↥V) : ¬(D.isEndBand v).loop.BoundsDisc := by
  classical
  rintro ⟨d, hd, hdb⟩
  obtain ⟨T, P, U, f, hT, hP, hU, hf, hi, hKf, hγ⟩ :=
    D.exists_roundModel o hS hD (isCompact_range hd.continuous)
  obtain ⟨γ, e, he, hγr, hγi⟩ := hγ v
  let q := (hf.isOpenEmbedding hi).isEmbedding.toHomeomorph
  let d' : closedBall (0 : ℂ) 1 → U := fun z => q.symm ⟨d z, hKf (mem_range_self z)⟩
  have hfd : ∀ z, f (d' z) = d z := fun z =>
    congrArg Subtype.val (q.apply_symm_apply ⟨d z, hKf (mem_range_self z)⟩)
  have hγd : γ.BoundsDisc := by
    refine ⟨d', IsEmbedding.of_comp (q.symm.continuous.comp (hd.continuous.subtype_mk _))
      hf.contMDiff.continuous (by rwa [show f ∘ d' = d from funext hfd]), ?_⟩
    refine hi.image_injective ?_
    rw [← image_comp, show f ∘ d' = d from funext hfd, hdb, hγr]
  have hV : surfaceEulerChar g (Finset.univ.image P).card < 0 := by
    rwa [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_coe]
  exact he.not_boundsDisc_loop hT hV (by simp [hU]) one_pos
    ((hγi 1 one_pos).boundsDisc (T.orientation.restrict U) hγd)

include o hS hD hχ in
/-- With negative Euler characteristic the cores of bands round different ends are not
isotopic. -/
theorem not_isIsotopic_loop {v w : ↥V} (hvw : v ≠ w) :
    ¬(D.isEndBand v).loop.IsIsotopic (D.isEndBand w).loop := by
  classical
  rintro ⟨Φ, hΦ, h0, h1⟩
  let σ := Real.smoothTransition
  have hΦσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ fun p : ℝ × ℝ => Φ (σ p.1) p.2 :=
    hΦ.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  set K : Set F := (fun p : ℝ × ℝ => Φ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  obtain ⟨T, P, U, f, hT, hP, hU, hf, hi, hKf, hγ⟩ :=
    D.exists_roundModel o hS hD
        ((isCompact_Icc.prod isCompact_Icc).image hΦ.continuous : IsCompact K)
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_family_preimage hf hi (Φ := fun s => Φ (σ s)) hΦσ fun s => by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, hut⟩ := (Φ (σ s)).periodic.exists_mem_Ico₀ one_pos t
    exact hut ▸ hKf ⟨(σ s, u),
      ⟨⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, hu.1, hu.2.le⟩, rfl⟩
  obtain ⟨γ, e, he, hγr, hγi⟩ := hγ v
  obtain ⟨δ, e', he', hδr, hδi⟩ := hγ w
  have hrange : ∀ s, f '' (Ψ s).range = (Φ (σ s)).range := fun s => by
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext (hΨf s))
  have hγ0 : γ.range = (Ψ 0).range := hi.image_injective <| by
    rw [hγr, hrange, show σ 0 = 0 from Real.smoothTransition.zero, SimpleClosedCurve.range,
      SimpleClosedCurve.range, h0]
  have hδ1 : (Ψ 1).range = δ.range := hi.image_injective <| by
    rw [hδr, hrange, show σ 1 = 1 from Real.smoothTransition.one, h1]
  have hV : surfaceEulerChar g (Finset.univ.image P).card < 0 := by
    rwa [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_coe]
  refine he.not_isIsotopic_loop finrank_euclideanSpace_fin hT hV (by simp [hU]) he'
    (hP.ne hvw) one_pos one_pos ?_
  have hΨγ : (Ψ 0).IsIsotopic δ := ⟨Ψ, hΨ, rfl, hδ1⟩
  exact (hγi 1 one_pos).symm.trans ((IsIsotopic.of_range_eq hγ0).trans
    (hΨγ.trans (hδi 1 one_pos)))

include o hS hD in
/-- A core has isotopic copies outside every compact set. -/
theorem exists_disjoint_isIsotopic_loop {K : Set F} (hK : IsCompact K) (v : ↥V) :
    ∃ δ : SimpleClosedCurve (𝓡 2) F,
      Disjoint δ.range K ∧ δ.IsIsotopic (D.isEndBand v).loop := by
  obtain ⟨T, P, U, f, hT, hP, hU, hf, hi, hKf, hγ⟩ := D.exists_roundModel o hS hD hK
  obtain ⟨γ, e, he, hγr, hγi⟩ := hγ v
  obtain ⟨r, hr, -, hd⟩ := he.exists_disjoint_loops
    ((hf.isOpenEmbedding hi).isInducing.isCompact_preimage' hK hKf) 1
  have himm : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) f x) := fun x =>
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨(he.loop (hr 0)).map hf.contMDiff hi himm, ?_,
    ((hγi _ (hr 0)).symm.map_of_immersion hf.contMDiff hi himm).trans
      (IsIsotopic.of_range_eq ?_)⟩
  · rw [range_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    exact disjoint_left.1 (hd 0) hx hxK
  · rw [range_map, hγr]

end EndSystem

/-- **The peripheral loops of a punctured closed surface**: with negative Euler characteristic
there is one for each puncture, none bounding a disc and no two isotopic, with copies outside
every compact set. -/
theorem IsPuncturedClosedSurface.exists_peripheralLoops {g p : ℕ}
    (hF : IsPuncturedClosedSurface g p F) (o : ManifoldOrientation (𝓡 2) F)
    (hχ : surfaceEulerChar g p < 0) :
    ∃ P : Fin p → SimpleClosedCurve (𝓡 2) F, (∀ j, (P j).IsPeripheral) ∧
      Injective (fun j => (Quot.mk _ (P j) : SimpleClosedCurve.IsotopyClass (𝓡 2) F)) ∧
      (∀ j (K : Set F), IsCompact K → ∃ c : SimpleClosedCurve (𝓡 2) F,
        Disjoint c.range K ∧ c.IsIsotopic (P j) ∧ ¬c.BoundsDisc) ∧
      ∀ j, ¬(P j).BoundsDisc := by
  obtain ⟨S, _, hS, V, hV, ⟨h⟩⟩ := hF
  have := hS.orientable.1.t2Space
  have := hS.compactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := hS.chartedSpace
  have := hS.orientable.1.secondCountable
  have : T2Space F := h.isEmbedding.t2Space
  have : SecondCountableTopology F := h.isEmbedding.secondCountableTopology
  rcases V.eq_empty_or_nonempty with rfl | hne
  · subst hV
    exact ⟨fun j => (Fin.cast Finset.card_empty j).elim0,
      fun j => (Fin.cast Finset.card_empty j).elim0, fun j => (Fin.cast Finset.card_empty j).elim0,
      fun j => (Fin.cast Finset.card_empty j).elim0, fun j => (Fin.cast Finset.card_empty j).elim0⟩
  have : Nonempty ↥V := hne.to_subtype
  obtain ⟨D, c, hD, -⟩ := exists_endSystem o h isOpen_univ (subset_univ _)
  let en : Fin p ≃ ↥V := (V.equivFin.trans (finCongr hV)).symm
  have hχ' : surfaceEulerChar g V.card < 0 := hV.symm ▸ hχ
  refine ⟨fun j => (D.isEndBand (en j)).loop,
    fun j => (D.isEndBand _).isPeripheral_loop (D.isEndCoordinate _), fun i j hij => ?_,
    fun j K hK => ?_, fun j => D.not_boundsDisc_loop o hS hD hχ' _⟩
  · by_contra hne'
    exact D.not_isIsotopic_loop o hS hD hχ' (en.injective.ne hne')
      (SimpleClosedCurve.isIsotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact hij))
  · obtain ⟨δ, hδK, hδ⟩ := D.exists_disjoint_isIsotopic_loop o hS hD hK (en j)
    exact ⟨δ, hδK, hδ, fun hb => D.not_boundsDisc_loop o hS hD hχ' _ (hδ.boundsDisc o hb)⟩

end Canon

end
