/-
Two linked triangulations of one link without free vertices are joined by free steps.
-/
import Canon.Lemmas.SpineCalculus.Moves.Image
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.CommonWeights
import Canon.SpineCalculus.HMoves.Proofs.Carried.LinearSubdivision
import Canon.SpineCalculus.HMoves.Proofs.DerivedPair
import Canon.SpineCalculus.HMoves.Proofs.StateRelation

/-!
# Free steps join the triangulations of a link

The states of two linked triangulations without free vertices become, by derived subdivision,
states of the weights of two triangulations of the pair. These have weights linear over both, up
to an isotopy keeping the link, and states follow linear subdivisions by the steps. So the two are
joined, whenever isotopies are steps and edges and derived subdivisions can be reached by steps.

## Main results

* `SpineCalculus.LinkedTriangulation.eqvGen_of_carrier_eq`
-/

noncomputable section

open Set Manifold3 TuraevViro Relation SpineCalculus.EdgeStar
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The end of an isotopy of the identity is the last stage of a family of homeomorphisms. -/
theorem exists_family_of_isIsotopicToIdRel {A : Set M} {h : M ≃ₜ M}
    (hh : Canon.IsIsotopicToIdRel A h) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      H 1 = h := by
  obtain ⟨F, hF, hF0, hF1, -⟩ := hh
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p =>
    (hF (F.symm p)).symm.trans (congrArg Prod.fst (F.apply_symm_apply p))
  let H : I → M ≃ₜ M := fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun y => (F.symm (t, y)).2
      left_inv := fun x => by
        show (F.symm (t, (F (t, x)).2)).2 = x
        rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun y => by
        show (F (t, (F.symm (t, y)).2)).2 = y
        rw [show (t, (F.symm (t, y)).2) = F.symm (t, y) from Prod.ext (hF' (t, y)).symm rfl,
          F.apply_symm_apply] }
  have hc : Continuous fun p : I × M => (F (p.1, p.2)).2 := continuous_snd.comp F.continuous
  exact ⟨H, hc, Homeomorph.ext fun x => congrArg Prod.snd (hF0 x),
    Homeomorph.ext fun x => congrArg Prod.snd (hF1 x)⟩

namespace LinkedTriangulation

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Free steps join the triangulations of a link.** If isotopies are steps, edges can be
starred and derived subdivisions reached by steps, two linked triangulations of one tame link
without free vertices are joined by steps. -/
theorem eqvGen_of_carrier_eq {r : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (hiso : ∀ X Y : LinkedTriangulation M, X.IsIsotopicTo Y → r X Y)
    (hstar : ∀ (X : LinkedTriangulation M) (φ : X.tri.Tet × Equiv.Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Iio (ringLength φ)) →
      ∃ Y, EqvGen r X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y)
    (hderived : ∀ X : LinkedTriangulation M, ∃ Y, EqvGen r X Y ∧ Y.carrier = X.carrier ∧
      ∀ z, ∃ x : FlagTwo X.tri.Tet,
        Y.IsPiece z (fun y => derivedPoint (T := X.tri) X.quasiRegular.1 ⟨x, y⟩))
    {X X' : LinkedTriangulation M} (hX : X.level = 0) (hX' : X'.level = 0)
    (hc : X.carrier = X'.carrier) (hL : QuantumHyperbolic.IsTameLink X.carrier) :
    EqvGen r X X' := by
  classical
  have hne : X.carrier.Nonempty := X.carrier_nonempty
  have : Nonempty M := ⟨hne.some⟩
  obtain ⟨V, _, K, f, P, hK, hf, hfc, hP, hP2, hPL, Y, hXY, hY, hYK⟩ :=
    exists_simplicialPair X hX (hderived X)
  obtain ⟨V', _, K', g, P', hK', hg, hgc, hP', hP2', hPL', Y', hXY', hY', hYK'⟩ :=
    exists_simplicialPair X' hX' (hderived X')
  rw [← hc] at hP2' hPL' hY'
  obtain ⟨h, T, W, B, B', pos, pos', hh, hhL, hT, hB, hB', hU, hV, hV', ⟨H, hH⟩, ⟨H', hH'⟩,
      hlin, hlin'⟩ :=
    exists_isotopic_common_weights hL hK hf hfc hP (fun v hv hv' => by convert hP2 v hv hv')
      hPL hK' hg hgc hP' (fun v hv hv' => by convert hP2' v hv hv') hPL'
  let : Fintype {v : V → ℝ // {v} ∈ K.faces} := (finite_vertices hK).fintype
  let : Fintype {v : V' → ℝ // {v} ∈ K'.faces} := (finite_vertices hK').fintype
  let : Fintype {v : V → ℝ // {v} ∈ T.faces} := (finite_vertices hT).fintype
  -- the derived states are states of the weights of the two triangulations
  have hstate : ∀ {V : Type} [Fintype V] {K : Geometry.SimplicialComplex ℝ (V → ℝ)}
      {f : (V → ℝ) → M} {B : Weights M {v : V → ℝ // {v} ∈ K.faces}} {Y : LinkedTriangulation M},
      (∀ v, ∀ z ∈ K.space, B.weight v (f z) = Canon.bary K v z) →
      (∀ z, ∃ v : Fin 4 → V → ℝ, Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧
        ∀ y : stdSimplex ℝ (Fin 4), f (∑ a, y.1 a • v a) = tetMap Y.quasiRegular z y) →
      Y.IsStateOf B := by
    intro V _ K f B Y hB hY z
    obtain ⟨v, hv, hs, hfv⟩ := hY z
    refine ⟨fun a => ⟨v a, K.down_closed hs (Finset.singleton_subset_iff.2
      (Finset.mem_image_of_mem v (Finset.mem_univ a))) (Finset.singleton_nonempty _)⟩,
      fun x a => ?_⟩
    let w : (V → ℝ) → ℝ := Function.extend v x.1 0
    have hw : ∀ b, w (v b) = x.1 b := fun b => hv.extend_apply _ _ b
    have hsum : ∑ u ∈ Finset.univ.image v, w u • u = ∑ b, x.1 b • v b := by
      rw [Finset.sum_image fun b _ c _ e => hv e]
      exact Finset.sum_congr rfl fun b _ => by rw [hw]
    have hw0 : ∀ u ∈ Finset.univ.image v, 0 ≤ w u := fun u hu => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hu
      exact hw b ▸ x.2.1 b
    have hw1 : ∑ u ∈ Finset.univ.image v, w u = 1 := by
      rw [Finset.sum_image fun b _ c _ e => hv e]
      exact (Finset.sum_congr rfl fun b _ => hw b).trans x.2.2
    rw [← hfv x, ← hsum, hB _ _ (K.convexHull_subset_space hs
      (Finset.mem_convexHull'.2 ⟨w, hw0, hw1, rfl⟩)), Canon.bary_eq hs hw0 hw1]
    rw [if_pos (Finset.mem_image_of_mem v (Finset.mem_univ a)), hw]
  have hYB : Y.IsStateOf B := hstate hB hYK
  have hYB' : Y'.IsStateOf B' := hstate hB' hYK'
  obtain ⟨hiff, hrel⟩ := (isStepClosed_statesRelated (B := B) (HB := H) hL hne (by convert hH)
    hiso hstar).rel_of_linear W B hU hV pos hlin
  obtain ⟨hiff', hrel'⟩ := (isStepClosed_statesRelated (B := B') (HB := H') hL hne
    (by convert hH') hiso hstar).rel_of_linear (W.comap h.symm) B' hU hV' pos' hlin'
  obtain ⟨Z, hZ, hZW⟩ := hiff.1 ⟨Y, hY, hYB⟩
  obtain ⟨Z', hZ', hZW'⟩ := hiff'.1 ⟨Y', hY', hYB'⟩
  obtain ⟨F, hFc, hF0, hF1⟩ := exists_family_of_isIsotopicToIdRel hh
  have hZZ : Z.IsIsotopicTo Z' := ⟨F, hFc, hF0, hZW.nonempty_carrying hZW' (F 1)
    (fun u q => by
      show W.weight u (h.symm (F 1 q)) = _
      rw [hF1, h.symm_apply_apply])
    (by rw [hZ, hZ', hF1, hhL])⟩
  exact hXY.trans _ _ _ ((hrel Y Z hY hYB hZ hZW).trans _ _ _ ((EqvGen.rel _ _ (hiso _ _ hZZ)).trans
    _ _ _ (((hrel' Y' Z' hY' hYB' hZ' hZW').symm _ _).trans _ _ _ (hXY'.symm _ _))))

end LinkedTriangulation

end SpineCalculus

end
