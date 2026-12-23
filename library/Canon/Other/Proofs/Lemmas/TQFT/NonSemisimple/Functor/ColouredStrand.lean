import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Drawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StrandInCube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarAvoiding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.VariationExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Finger.Placing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ProjectiveStrand
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurgeryTrade.Vector

/-!
# States with a strand of colour `V_α` span

A state with a projective strand in the component of a point of its boundary has the vector of a
state with a strand coloured `V_α` there, as the projective colour is a direct summand of a tensor
product with `V_α`: two coupons take the place of a piece of the strand and substitution in the
cube applies. With the surgery trade, the states with such a strand span for `r` not divisible by
four.

## Main results

* `Canon.IsStatePairing.exists_coloured_strand`
* `Canon.IsStatePairing.vector_mem_span_coloured_strand`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding IsDrawing closedBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A picture that shows two coupons with legs in a cube has a point of a ribbon of each colour of
the legs between them. -/
theorem Skein.exists_ribbon_colour_of_isDrawing_inserted {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {A B C : κ}
    {f : Coupon [(A, true)] [(B, true), (C, true)]}
    {g : Coupon [(B, true), (C, true)] [(A, true)]} {P : SpacePicture κ Coupon}
    (h : IsDrawing (P.restrict closedBox) (ModifiedStrand.inserted f g)) :
    ∃ d ∈ P.ribbons, d.colour = B := by
  obtain ⟨-, ⟨b, -, ⟨p, q, -, -, -, -, -, hel, -⟩, -⟩, -⟩ := h
  obtain ⟨c, w, k, γ, -, hk, hac, hcb, -, ⟨-, hγ, hcov, hend⟩, -⟩ := hel
  have hy : (c 1 + k + b) / 2 ∈ Ioo (c 1 + k) b := ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, hdp⟩ := hcov.symm.subset (mem_iUnion.2 ⟨Fin.natAdd 1 0, (c 1 + k + b) / 2,
    by
      erw [Fin.append_right, Fin.append_right]
      exact Ioo_subset_Icc_self hy, rfl⟩)
  refine ⟨d, hd.1.1, ?_⟩
  have := ((hend d hd).2 (Fin.natAdd 1 0) ((c 1 + k + b) / 2)
    (by
      erw [Fin.append_right, Fin.append_right]
      exact hy) hdp).1
  erw [Fin.append_right] at this
  exact this

variable {r : ℕ} [r.AtLeastTwo] {T : DecoratedSurface r}

namespace DecoratedCobordism

variable {S : DecoratedSurface r}

/-- The strand through a point has the component of the point. -/
theorem curve_zero_mem_connectedComponent (W : DecoratedCobordism S T) {e : W.graph.Strand}
    {t : ℝ} (ht : t ∈ W.graph.domain e) {p : W.Carrier}
    (hp : W.graph.curve e t ∈ connectedComponent p) :
    W.graph.curve e 0 ∈ connectedComponent p := by
  have hpre : _root_.IsPreconnected (W.graph.domain e) ∧ (0 : ℝ) ∈ W.graph.domain e := by
    rcases e with i | i
    · exact ⟨isPreconnected_univ, trivial⟩
    · exact ⟨isPreconnected_Icc, left_mem_Icc.2 zero_le_one⟩
  rw [connectedComponent_eq hp]
  exact (hpre.1.image _ (W.graph.contMDiffOn_band e |>.continuousOn |>
      (Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2) : W.Carrier → Type _)).continuous.comp_continuousOn)
    ).subset_connectedComponent (mem_image_of_mem _ ht) (mem_image_of_mem _ hpre.2)

end DecoratedCobordism

variable {Q : StatePairing r} (hQ : IsStatePairing Q)
  (hread : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
    ∃ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → E3)
      (ψ : SphereThree → X.manifold.carrier)
      (σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier) (G : SpaceRibbonGraph r)
      (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ ∧ X.IsReadBy L ψ G g)
  (hE : ∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsAdmissible →
    ∃! x, X.IsExtendedCGPInvariant x)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)

namespace IsStatePairing

open UnrolledQuantumGroup UnrolledWeightModule

include hQ hread hE hI in
/-- **A projective strand gives a strand of colour `V_α`.** The vector of a state with a
projective strand in the component of a point of the boundary is in the span of those of states
with a strand coloured `V_α` there. -/
theorem exists_coloured_strand (α : ℂ)
    (W : DecoratedCobordism (DecoratedSurface.empty r) T) (y : T.surface.carrier)
    (hW : ∃ e, Projective (W.graph.strandColour e) ∧
      W.graph.curve e 0 ∈ connectedComponent (W.bordism.outFace y)) :
    universalSpace.vector (Q T) W ∈ Submodule.span ℂ (universalSpace.vector (Q T) ''
      {V | ∃ e, V.graph.strandColour e = highestWeightModule r α ∧
        V.graph.curve e 0 ∈ connectedComponent (V.bordism.outFace y)}) := by
  classical
  obtain ⟨e₀, hproj, hcomp₀⟩ := hW
  obtain ⟨M₀, hdiff, hM₀, -⟩ := W.exists_adaptedCollars
  rw [hQ.vector_eq_of_isDiffeomorphic (DecoratedCobordism.existsUnique_isZValue hE hI) hdiff]
  -- the strand in the representative with adapted collars
  obtain ⟨-, χ, -, -, hχo, hχG, -⟩ := id hdiff
  obtain ⟨e, ρ, -, -, hρ, hcol, hcur⟩ := hχG.exists_strand e₀
  have h0 : (0 : ℝ) ∈ W.graph.domain e₀ := by
    rcases e₀ with i | i
    · trivial
    · exact left_mem_Icc.2 zero_le_one
  have hcomp : M₀.graph.curve e (ρ 0) ∈ connectedComponent (M₀.bordism.outFace y) := by
    rw [← hcur 0 h0, ← hχo y]
    exact χ.continuous.image_connectedComponent_subset _ ⟨_, hcomp₀, rfl⟩
  replace hcomp := M₀.curve_zero_mem_connectedComponent (hρ h0) hcomp
  set A := W.graph.strandColour e₀ with hA
  -- a chart in which the strand is vertical
  obtain ⟨t₀, ht₀⟩ : (interior (M₀.graph.domain e)).Nonempty := by
    rcases e with i | i
    · exact ⟨0, by simp [EmbeddedRibbonGraph.domain]⟩
    · refine ⟨1 / 2, ?_⟩
      show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      constructor <;> norm_num
  obtain ⟨φ, P₀, hφ, hmem, hshow⟩ := Skein.exists_showsInCube_strand planeLineEquiv
    M₀.bordism.orientation M₀.graph ht₀ (M₀.curve_mem_interior ht₀)
  rw [hcol] at hshow
  -- shorter collars that miss the cube
  obtain ⟨cI, cO, hc, -, hdisj, hM₁, -⟩ := M₀.exists_collars_avoiding
    (Skein.RibbonTangle.isCompact_closedBox.image hφ.1.continuous).isClosed (disjoint_left.2 <| by
      rintro _ ⟨z, -, rfl⟩
      exact DecoratedCobordism.IsCubeFamily.notMem_boundary hφ z)
  rw [hQ.vector_eq_of_isDiffeomorphic (DecoratedCobordism.existsUnique_isZValue hE hI)
    (M₀.isDiffeomorphic_withCollars hc)]
  replace hM₁ := hM₁ hM₀
  let M₁ := M₀.withCollars hc
  replace hcomp : M₁.graph.curve e 0 ∈ connectedComponent (M₁.bordism.outFace y) := by
    rw [show M₁.bordism.outFace = M₀.bordism.outFace from Bordism.outFace_withCollars hc]
    exact hcomp
  by_cases hzero : ∃ g g', weightDegree g A ∧ weightDegree g' A ∧ g ≠ g'
  · -- then the colour is zero
    have hid : 𝟙 A = 0 := by
      obtain ⟨g, g', hg, hg', hne⟩ := hzero
      exact id_eq_zero_of_weightDegree hg hg' hne
    have hend : (SlicedTangle.id [(A, true)] : SlicedTangle (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) _ _).eval id (fun _ _ f ↦ f) = 0 := by
      rw [SlicedTangle.eval_id]
      show 𝟙 (A ⊗ 𝟙_ (UnrolledWeightModule r)) = 0
      rw [← id_whiskerRight, hid, MonoidalPreadditive.zero_whiskerRight]
    have hvec : (1 : ℂ) • universalSpace.vector (Q T) M₁ = 0 := by
      have h := sum_smul_vector_eq_zero hread hE hI hQ (n := 1) (M := fun _ => M₁)
        (ψ := fun _ => Diffeomorph.refl _ _ _) (d := fun _ => SlicedTangle.id [(A, true)])
        (P := fun _ => P₀)
        ⟨hφ, fun _ => DecoratedCobordism.IsVariation.refl _ _, fun _ => hshow⟩ one_pos
        ⟨(A, true), by simp, hproj⟩ hM₁ (fun _ => hM₁) (fun _ => 1)
        (by simp only [hend, smul_zero, Finset.sum_const_zero])
      simpa using h
    rw [one_smul] at hvec
    rw [hvec]
    exact zero_mem _
  · push Not at hzero
    obtain ⟨γ, hγ⟩ : ∃ g, weightDegree g A := by
      obtain ⟨γ, hγ⟩ := M₁.graph.exists_isMeridianLoop_of_mem_interior planeLineEquiv
        M₁.bordism.orientation ht₀ (M₁.curve_mem_interior ht₀)
      exact ⟨_, hcol ▸ M₁.omega_meridian e γ hγ⟩
    have := hproj
    obtain ⟨B, f, g, hfg, hB⟩ := ColouredTriple.exists_modificationCoupons α A
    let V := highestWeightModule r α
    let dV : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk (α + r - 1)
    have hV : weightDegree dV V := weightDegree_highestWeightModule_iff.2 rfl
    let deg : UnrolledWeightModule r → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun X =>
      if X = A then γ else if X = V then dV else γ - dV
    have hdV : deg V = dV := by
      by_cases hVA : V = A
      · simp only [deg, if_pos hVA]
        exact hzero _ _ hγ (hVA ▸ hV)
      · simp [deg, if_neg hVA]
    have hdA : deg A = γ := if_pos rfl
    have hdB : weightDegree (deg B) B ∧ deg V + deg B = deg A := by
      have hB' : weightDegree (γ - dV) B := hB γ hγ
      by_cases hBA : B = A
      · rw [hBA] at hB' ⊢
        rw [hdA, hdV]
        refine ⟨hγ, ?_⟩
        rw [show dV = 0 from sub_eq_self.1 (hzero _ _ hγ hB').symm, zero_add]
      by_cases hBV : B = V
      · rw [hBV] at hB' ⊢
        rw [hdA, hdV]
        refine ⟨hV, ?_⟩
        have e : γ - dV = dV := weightDegree_highestWeightModule_iff.1 hB'
        exact (sub_eq_iff_eq_add.1 e).symm
      have hdB' : deg B = γ - dV := by simp [deg, hBA, hBV]
      rw [hdB', hdV, hdA]
      exact ⟨hB', add_sub_cancel _ _⟩
    obtain ⟨M, ψ, P, hM, hMa, -⟩ := DecoratedCobordism.exists_isCubeFamily M₁ hφ one_pos hshow
      ⟨(A, true), by simp, hproj⟩ ![SlicedTangle.id [(A, true)], ModifiedStrand.inserted f g] deg
      (fun e he g hg => by
        simp only [List.mem_append, List.mem_singleton, or_self] at he
        subst he
        simpa [deg] using hzero g γ hg hγ)
      (fun i c hc e he => by
        fin_cases i
        · simp at hc
        · simp [ModifiedStrand.inserted] at hc
          rcases hc with rfl | rfl <;>
            simp only [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
            rcases he with rfl | rfl | rfl <;>
            first
              | exact hdB.1
              | exact hdV.symm ▸ hV
              | (simpa [deg] using hγ))
      (fun i c hc => by
        fin_cases i
        · simp at hc
        · simp [ModifiedStrand.inserted] at hc
          rcases hc with rfl | rfl <;>
            simp [SlicedTangle.Generator.src, SlicedTangle.Generator.tgt]
          exacts [hdB.2.symm, hdB.2])
    replace hMa := hMa hdisj hM₁
    have hsum := sum_smul_vector_eq_zero hread hE hI hQ hM one_pos
      ⟨(A, true), by simp, hproj⟩ hM₁ hMa ![1, -1] (by
        have heval : (ModifiedStrand.inserted f g).eval id (fun _ _ h => h) =
            𝟙 (endsObject id [(A, true)]) := by
          show ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g)).eval id
            (fun _ _ h => h) = _
          rw [SlicedTangle.eval_comp, SlicedTangle.eval_couponDiagram,
            SlicedTangle.eval_couponDiagram]
          exact hfg
        rw [Fin.sum_univ_two]
        show (1 : ℂ) • (SlicedTangle.id [(A, true)]).eval id (fun _ _ h => h) +
          (-1 : ℂ) • (ModifiedStrand.inserted f g).eval id (fun _ _ h => h) = 0
        rw [heval, SlicedTangle.eval_id, ← add_smul, add_neg_cancel, zero_smul])
    have hsum₀ := sum_smul_vector_eq_zero hread hE hI hQ (n := 2) (M := ![M₁, M 0])
      (ψ := Fin.cons (Diffeomorph.refl _ _ _) (Fin.cons (ψ 0) finZeroElim))
      (d := fun _ => SlicedTangle.id [(A, true)]) (P := ![P₀, P 0])
      ⟨hφ, Fin.forall_fin_two.2 ⟨DecoratedCobordism.IsVariation.refl _ _, hM.isVariation 0⟩,
        Fin.forall_fin_two.2 ⟨hshow, hM.shows 0⟩⟩ one_pos ⟨(A, true), by simp, hproj⟩ hM₁
      (Fin.forall_fin_two.2 ⟨hM₁, hMa 0⟩) ![1, -1] (by
        rw [Fin.sum_univ_two]
        exact (add_smul (1 : ℂ) (-1) _).symm.trans (by rw [add_neg_cancel, zero_smul]))
    rw [Fin.sum_univ_two] at hsum hsum₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      ← sub_eq_add_neg, sub_eq_zero] at hsum hsum₀
    rw [hsum₀, hsum]
    refine Submodule.subset_span ⟨M 1, ?_, rfl⟩
    -- the new strand
    obtain ⟨d, hd, hdc⟩ := Skein.exists_ribbon_colour_of_isDrawing_inserted (hM.shows 1).isDrawing
    obtain ⟨⟨e', t, ht, _, -, hde⟩, z, -, hz⟩ :=
      (congrArg RibbonPicture.ribbons (hM.shows 1).restrict_eq).symm.subset ⟨d, hd, rfl⟩
    refine ⟨e', ?_, (M 1).curve_zero_mem_connectedComponent ht ?_⟩
    · have := congrArg (fun q : Skein.RibbonPoint (UnrolledWeightModule r) (collarModel 2)
        (M 1).Carrier => q.colour) hde
      exact this.symm.trans hdc
    obtain ⟨z₀, hz₀⟩ := hmem
    have hφc : range φ ⊆ connectedComponent (M₁.bordism.outFace y) := by
      rw [connectedComponent_eq hcomp]
      refine (isPreconnected_range hφ.1.continuous).subset_connectedComponent ⟨z₀, hz₀⟩ |>.trans
        (le_of_eq ?_)
      exact (connectedComponent_eq (M₁.curve_zero_mem_connectedComponent (interior_subset ht₀)
        mem_connectedComponent)).symm.symm
    have hcur' : (M 1).graph.curve e' t = (ψ 1).symm (φ z) := by
      have := congrArg (fun q : Skein.RibbonPoint (UnrolledWeightModule r) (collarModel 2)
        (M 1).Carrier => q.framed.proj) hde
      exact (this.symm.trans hz.symm :)
    rw [hcur', show (M 1).bordism.outFace y = (ψ 1).symm (M₁.bordism.outFace y) by
      rw [← (hM.isVariation 1).outFace y]; exact ((ψ 1).symm_apply_apply _).symm]
    exact (ψ 1).symm.continuous.image_connectedComponent_subset _ ⟨_, hφc ⟨z, rfl⟩, rfl⟩

include hQ in
omit hread hE hI in
/-- **States with a strand of colour `V_α` span.** For `r` not divisible by four the vector of
every state is in the span of those of states with a strand coloured `V_α` in the component of a
given point of the boundary. -/
theorem vector_mem_span_coloured_strand (hr : ¬ 4 ∣ r) (α : ℂ)
    (W : DecoratedCobordism (DecoratedSurface.empty r) T) (y : T.surface.carrier) :
    universalSpace.vector (Q T) W ∈ Submodule.span ℂ (universalSpace.vector (Q T) ''
      {V | ∃ e, V.graph.strandColour e = highestWeightModule r α ∧
        V.graph.curve e 0 ∈ connectedComponent (V.bordism.outFace y)}) := by
  refine (Submodule.span_le.2 ?_) (DecoratedCobordism.exists_projective_strand
    (fun W x σ τ ψ G K δ β V hs hdis hG hK hband hδ hβ hω hV => ?_) W y)
  · rintro _ ⟨V, hV, rfl⟩
    exact hQ.exists_coloured_strand (fun X hc _ => X.exists_surgery_isReadBy hc)
      (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
      (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr) α V y hV
  · obtain ⟨a, ha, h⟩ := hQ.exists_vector_eq_smul_sum_of_surgery hr W x σ τ ψ hs G hdis.symm hG K
      hK (fun i t => congrFun (hband i) t) δ (QuotientAddGroup.mk β) hδ hω (kirbyColour r β)
      ⟨β, hβ, rfl, rfl⟩ V W.weight hV
    exact ⟨a, ha, h⟩

end IsStatePairing

end Canon

end
