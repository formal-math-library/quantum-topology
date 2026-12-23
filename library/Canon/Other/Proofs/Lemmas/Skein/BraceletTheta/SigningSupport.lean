import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryStates
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ChainHomotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.PlaceSigns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ClassicalLimit.PieceValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.ForcedState
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TraceSpecialisation

/-!
# The support of a normal diagram contains its signings

At parameter one the value of a piece on a state is one unless the state has a bad arc, whatever
the heights of the ends, and then zero. So the coefficients of the state sum of a normal diagram
with positive signs go to numbers of states without bad arcs. A signing of the colouring is such a
state: in the place of a side it is negative where the signing is. So the coefficient at the
exponent of a signing goes to a positive number, and in particular does not vanish.

## Main results

* `Canon.IdealTriangulation.exists_coeff_and_map_eq_prod`
* `Canon.SurfaceGluing.SideCoordinates.exists_state`
* `Canon.SurfaceGluing.IsNormal.map_repr_ne_zero_of_isSigning`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite TriangleGluing

namespace IdealTriangulation

variable {P : MarkedSurface} {R R' : Type*} [CommRing R] [CommRing R'] {ω : Rˣ}

/-- A homomorphism that sends the parameter to one sends the coefficient of a diagram in a
triangle to zero if one of its arcs is bad and to one otherwise. -/
theorem exists_coeff_and_map_eq_prod (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (φ : R →+* R') (hφ : Units.map (φ : R →* R') ω = 1)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (α : StatedTangle P.punctured) (hα : α.toTangle.IsEmbeddedDiagram) (hloop : α.numLoops = 0)
    (b : Fin α.numArcs → Bool)
    (hb : ∀ i, ∃ f n, T.side f (n + 1) = T.endEdge α.toTangle (i, b i) ∧
      T.side f n = T.endEdge α.toTangle (i, !b i)) :
    ∃ c : R, unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) =
        c • monomial ω T.gluing.skewAdjacency (signSum (T.endEdge α.toTangle) α.state) ∧
      φ c = ∏ i, if α.state (i, b i) = -1 ∧ α.state (i, !b i) = 1 then (0 : R') else 1 := by
  obtain ⟨c, hc⟩ := exists_value_eq_smul_monomial_endEdge hP T g hg α
  refine ⟨c, hc, ?_⟩
  obtain ⟨g', hg'⟩ := StatedSkeinAlgebra.exists_algHom_comp φ (v := (1 : R'ˣ)⁻¹)
    (by rw [map_inv, hφ])
    (RingHom.op (coeffMap φ hφ : T.gluing.ChekhovFockAlgebra ω →+* _))
    (fun r x => unop_injective (coeffMap_smul φ hφ r (unop x))) g
  have hcorner : T.HasCornerValues 1 fun α =>
      unop (g' (StatedSkeinAlgebra.mk P.puncturedOrientation (1 : R'ˣ)⁻¹ α)) := by
    intro γ p q hγ hpq t n hp hq
    have e := hg γ p q hγ hpq t n hp hq
    simp only [hg', RingHom.op_apply_apply, unop_op] at e ⊢
    rw [e, apply_ite (coeffMap φ hφ), map_zero, coeffMap_monomial]
  have h := value_eq_prod_smul_monomial_at_one hP T g' hcorner α hα hloop _
    (T.endOnEdge_endEdge α.toTangle) b hb
  rw [hg', RingHom.op_apply_apply, unop_op, hc, coeffMap_smul, coeffMap_monomial] at h
  simpa using congrArg (fun x => (basis (1 : R'ˣ) T.gluing.skewAdjacency).repr x
    (signSum (T.endEdge α.toTangle) α.state)) h

end IdealTriangulation

namespace SurfaceGluing

open IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : StatedTangle S.punctured} {β : ∀ k, Skein.Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

open scoped Classical in
/-- **The state of a signing.** The state negative in the places where a signing is negative is
compatible with positive signs, has no bad arc and has the exponent of the signing. -/
theorem SideCoordinates.exists_state (P : SideCoordinates G T Tp π β c)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hn : G.IsNormal Tp α.toTangle β) (hα : α.IsPlus) (hc : T.IsNormalWithColour α.toTangle c)
    {M : Fin T.numFaces × Fin 3 → ℕ → Prop} (hM : T.gluing.IsSigning c M)
    {b : ∀ k, Fin (β k).numArcs → Bool}
    (hb : ∀ k i, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (i, b k i) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (i, !b k i))
    (N : Fin T.numEdges → ℕ)
    (hN : ∀ h, N (T.gluing.side h.1 h.2) = ((Finset.range (sideCount c h)).filter (M h)).card) :
    ∃ s, G.IsCompatibleState α β s ∧ HasNoBadArc b s ∧ ∀ k e,
      signSum ((Tp k).endEdge (β k)) (s k) e =
        (T.crossingCount α.toTangle (π k e) : ℤ) - 2 * N (π k e) := by
  classical
  have hend : ∀ k (q : (β k).End), ∃ l p, P.endAt l p = ⟨k, q⟩ := fun k q =>
    let ⟨l, p, h⟩ := exists_place P.place k q
    ⟨l, p, h.symm⟩
  let s : ∀ k, (β k).End → ℤˣ := fun k q =>
    if ∃ l p, P.endAt l p = ⟨k, q⟩ ∧ M l p then -1 else 1
  have hs : ∀ l p, s (P.endAt l p).1 (P.endAt l p).2 = if M l p then -1 else 1 := fun l p => by
    refine if_congr ⟨fun ⟨l', p', e, h⟩ => ?_, fun h => ⟨l, p, rfl, h⟩⟩ rfl rfl
    obtain ⟨rfl, hp⟩ := P.endAt_inj e
    rwa [← hp]
  have hbd : ∀ k e, ((Tp k).edge e).IsBoundary := fun k e =>
    (Tp k).isBoundary_of_isIdealTriangle (hpiece k) e
  have hinner : ∀ l p, (G.proj (P.endAt l p).1 ((β _).endPoint (P.endAt l p).2).proj.1 :
      S.carrier) ∈ (T.edge (T.side l.1 l.2)).inner := fun l p => by
    rw [← P.endEdge_endAt]
    exact (hG.1 _ _).subset ⟨_, (Tp _).endEdge_eq_iff.1 rfl, rfl⟩
  refine ⟨s, ⟨fun k q k' q' e => ?_, fun k q r e => ?_⟩, fun k i => ?_, fun k e => ?_⟩
  · -- ends over one point are glued
    obtain ⟨l, p, hlp⟩ := hend k q
    obtain ⟨l', p', hlp'⟩ := hend k' q'
    rw [show s k q = s (P.endAt l p).1 (P.endAt l p).2 by rw [hlp],
      show s k' q' = s (P.endAt l' p').1 (P.endAt l' p').2 by rw [hlp'], hs, hs]
    have he : G.proj (P.endAt l p).1 ((β _).endPoint (P.endAt l p).2).proj.1 =
        G.proj (P.endAt l' p').1 ((β _).endPoint (P.endAt l' p').2).proj.1 := by
      rw [hlp, hlp']
      exact congrArg Prod.fst e
    have hside : T.side l.1 l.2 = T.side l'.1 l'.2 := by
      by_contra hne
      exact Set.disjoint_left.1 (T.edge_disjoint hne) (hinner l p) (he ▸ hinner l' p')
    -- two ends on one side over one point are equal
    have hsame : ∀ m (x y : Fin (sideCount c m)),
        G.proj (P.endAt m x).1 ((β _).endPoint (P.endAt m x).2).proj.1 =
          G.proj (P.endAt m y).1 ((β _).endPoint (P.endAt m y).2).proj.1 → x = y := by
      intro m x y exy
      have hz : ∀ z, (((β (P.piece m.1)).endPoint (P.place m z).1).proj.1 :
          (G.piece (P.piece m.1)).carrier) ∈ ((Tp _).edge (P.edge m.1 m.2)).inner := fun z =>
        (Tp _).endEdge_eq_iff.1 (P.place m z).2
      have h1 := injOn_proj_edge hbd hG _ (hz x) (hz y) (congrArg Subtype.val exy)
      have hmem : ∀ z, G.thickProj (P.piece m.1)
          ((β (P.piece m.1)).endPoint (P.place m z).1).proj ∈ α.toTangle.image := fun z =>
        ⟨_, (hn.isPreimage _).subset ((β _).endPoint_mem_support (P.place m z).1), rfl⟩
      have h2 := congrArg Prod.snd (hn.isEmbeddedDiagram.injOn_fst (hmem x) (hmem y) exy)
      exact (P.place m).injective (Subtype.ext ((β _).endPoint_injective (Prod.ext h1 h2)))
    rcases eq_or_ne l l' with rfl | hne
    · rw [hsame l p p' he]
    have hnext := T.gluing.nextCorner_prevSide (x := l') (y := l) hside.symm hne.symm
    have hp := p.2
    have hrow := sideCount_eq_of_nextCorner hc hnext
    rw [nextSide_prevSide] at hrow
    have hpartner := P.glue l _ hnext p ⟨sideCount c l - 1 - p, by rw [nextSide_prevSide]; omega⟩
      (by simp only; omega)
    have hglue := hM.glue l _ hnext p hp
    rw [nextSide_prevSide] at hglue
    refine if_congr (hglue.trans ?_) rfl rfl
    have key : ∀ {m m' : Fin T.numFaces × Fin 3} (_ : m = m') {x : ℕ} (h : x < sideCount c m)
        (h' : x < sideCount c m'), P.endAt m ⟨x, h⟩ = P.endAt m' ⟨x, h'⟩ := by
      rintro m _ rfl x h h'
      rfl
    have he' := hsame l' ⟨sideCount c l - 1 - p, by omega⟩ p' (by
      rw [← key (nextSide_prevSide l') (by rw [nextSide_prevSide]; omega) _, ← he]
      exact hpartner.symm)
    rw [← he']
  · -- an end of the diagram is positive
    obtain ⟨l, p, hlp⟩ := hend k q
    rw [show s k q = s (P.endAt l p).1 (P.endAt l p).2 by rw [hlp], hs, hα r, if_neg]
    refine hM.boundary l ((T.gluing_isBoundaryEdge_iff _).2 ?_) p p.2
    refine isBoundary_of_mem_inner (x := (α.endPoint r).proj.1)
      (α.isTangleBand.end_boundary r.1 r.2) ?_
    rw [← show G.proj k ((β k).endPoint q).proj.1 = (α.endPoint r).proj.1 from congrArg Prod.fst e]
    have := hinner l p
    rwa [hlp] at this
  · -- a segment that comes in negative goes out negative
    suffices key : ∀ l j (hj : j < c l), ¬(s (P.piece l.1)
          ((P.lowEnd l hj).2.1, b (P.piece l.1) (P.lowEnd l hj).2.1) = -1 ∧
        s (P.piece l.1) ((P.lowEnd l hj).2.1, !b (P.piece l.1) (P.lowEnd l hj).2.1) = 1) by
      obtain ⟨l, j, hj, h | h⟩ := P.exists_lowEnd ⟨k, (i, false)⟩
      all_goals
        obtain ⟨rfl, hq⟩ := Sigma.mk.inj h
        obtain rfl : i = (P.lowEnd l hj).2.1 := congrArg Prod.fst (eq_of_heq hq)
        exact key l j hj
    intro l j hj
    have hp : j < sideCount c l := by rw [sideCount]; omega
    have hsc := TriangleGluing.sideCount_nextSide (c := c) l
    obtain ⟨e₁, e₂⟩ := place_nextSide_eq P.place b hb P.exists_shift P.opp ⟨j, hp⟩
      ⟨sideCount c (nextSide l) - 1 - j, by omega⟩ hj (by simp only; omega)
    have h₁ := hs l ⟨j, hp⟩
    have h₂ := hs (nextSide l) ⟨sideCount c (nextSide l) - 1 - j, by omega⟩
    change s (P.piece l.1) (P.place l ⟨j, hp⟩).1 = _ at h₁
    change s (P.piece l.1) (P.place (nextSide l) _).1 = _ at h₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    rintro ⟨hin, hout⟩
    have hm : M (nextSide l) (sideCount c (nextSide l) - 1 - j) := by
      by_contra hM'
      exact absurd (hin.symm.trans (h₂.trans (if_neg hM'))) (by decide)
    exact absurd (hout.symm.trans (h₁.trans (if_pos (hM.out_of_in l j hj hm)))) (by decide)
  · -- the exponent
    obtain ⟨f, rfl⟩ := P.piece.surjective k
    obtain ⟨n, rfl⟩ := (P.edge f).surjective e
    rw [signSum_eq_sub_two_mul (s (P.piece f)) (P.place (f, n)), P.π_edge,
      show N (T.side f n) = _ from hN (f, n)]
    refine congrArg₂ (fun x y => (x : ℤ) - 2 * (y : ℕ))
      (hc.crossingCount_side (f, n)).symm ?_
    refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
    have hp := Finset.mem_range.1 hp
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hp, (hs (f, n) ⟨p, hp⟩).trans (if_pos h)⟩⟩
    by_contra hM'
    exact absurd (h.symm.trans ((hs (f, n) ⟨p, hp⟩).trans (if_neg hM'))) (by decide)

variable {R R' : Type*} [CommRing R] [CommRing R'] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

open scoped Classical in
/-- **Signings in the support.** The coefficient of the state sum of a normal diagram with positive
signs at the exponent of a signing of its colouring goes to a non-zero number under every
homomorphism to a ring of characteristic zero that sends the parameter to one. -/
theorem IsNormal.map_repr_ne_zero_of_isSigning [CharZero R']
    (φ : R →+* R') (hφ : Units.map (φ : R →* R') ω = 1)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hn : G.IsNormal Tp α.toTangle β) (hα : α.IsPlus) (hc : T.IsNormalWithColour α.toTangle c)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {M : Fin T.numFaces × Fin 3 → ℕ → Prop} (hM : T.gluing.IsSigning c M)
    (N : Fin T.numEdges → ℕ)
    (hN : ∀ h, N (T.gluing.side h.1 h.2) = ((Finset.range (sideCount c h)).filter (M h)).card) :
    φ ((basis ω T.gluing.skewAdjacency).repr x
      fun i => T.gluing.edgeSum (fun l => (c l : ℤ)) i - 2 * N i) ≠ 0 := by
  have hcross : T.gluing.edgeSum (fun l => (c l : ℤ)) =
      fun i => (T.crossingCount α.toTangle i : ℤ) := funext fun i => by
    obtain ⟨l, rfl⟩ := T.gluing.exists_side_eq i
    rw [edgeSum_side hc.isCornerData, hc.crossingCount_side]
    rfl
  rw [hcross]
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates hpiece hG hc
  choose b hb using fun k i => exists_side_succ_of_ne (hpiece k) (Tp k) ((Tp k).endEdge (β k))
    (hn.endEdge_ne k i)
  have hemb : ∀ k, (β k).IsEmbeddedDiagram := fun k =>
    hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k
  choose v hv hv' using fun k (s : (β k).End → ℤˣ) =>
    exists_coeff_and_map_eq_prod (hpiece k) (Tp k) φ hφ (g k) (hcorner k) ⟨β k, s⟩ (hemb k)
      (hn.numLoops_eq k) (b k) (hb k)
  rw [repr_eq_sum_ite_of_sum (u := ω) π hG.2.1 (G.compatibleStates α β) _ hx
    (fun s k => v k (s k)) (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hv k (s k)), map_sum]
  let Good : (∀ k, (β k).End → ℤˣ) → Prop := fun s => HasNoBadArc b s ∧
    ∀ k, signSum ((Tp k).endEdge (β k)) (s k) =
      (fun i => (T.crossingCount α.toTangle i : ℤ) - 2 * N i) ∘ π k
  rw [Finset.sum_congr rfl fun s _ => show _ = ((if Good s then 1 else 0 : ℕ) : R') by
    rw [apply_ite φ, map_zero, map_prod]
    simp only [hv']
    by_cases he : ∀ k, signSum ((Tp k).endEdge (β k)) (s k) =
        (fun i => (T.crossingCount α.toTangle i : ℤ) - 2 * N i) ∘ π k
    · rw [if_pos he]
      by_cases hbad : HasNoBadArc b s
      · rw [if_pos ⟨hbad, he⟩, Nat.cast_one]
        exact Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun i _ => if_neg (hbad k i)
      · rw [if_neg fun h => hbad h.1, Nat.cast_zero]
        simp only [HasNoBadArc, not_forall, not_not] at hbad
        obtain ⟨k, i, hi⟩ := hbad
        exact Finset.prod_eq_zero (Finset.mem_univ k)
          (Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi))
    · rw [if_neg he, if_neg fun h => he h.2, Nat.cast_zero],
    ← Nat.cast_sum, Nat.cast_ne_zero, ← Finset.card_filter]
  obtain ⟨s, hs, hbad, he⟩ := P.exists_state hpiece hG hn hα hc hM hb N hN
  exact Finset.card_ne_zero.2 ⟨s, Finset.mem_filter.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, hbad, fun k => funext (he k)⟩⟩

end SurfaceGluing

end Canon

end
