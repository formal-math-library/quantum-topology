import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Relations
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Links over the interior of a marked surface

The skein algebra of the surface without its marked points maps to the skein algebra of the marked
surface, in which the second factor of a product is on top, by an antihomomorphism which sends a
link to the class of its tangle.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface} (R : Type*) [CommRing R] (A : Rˣ)

/-- A tangle without arcs and with signs `+` is a link of the marked surface. -/
lemma isLink_of_numArcs_eq_zero {α : StatedTangle S.punctured} (h : α.numArcs = 0) : S.IsLink α :=
  ⟨fun p => (Fin.cast h p.1).elim0, fun p => (Fin.cast h p.1).elim0⟩

/-- An antihomomorphism from the skein algebra of the surface without its marked points to that of
the marked surface sends a link over the interior to the class of its tangle. -/
theorem exists_algHom_skeinAlgebra :
    ∃ θ : SkeinAlgebra S.puncturedOrientation R A →ₐ[R] (S.MarkedSkeinAlgebra R A)ᵐᵒᵖ,
      ∀ L (α : StatedTangle S.punctured) (h : α.toTangle.IsClosedLinkOf L),
        θ (SkeinAlgebra.mk _ R A L) =
          .op (MarkedSkeinAlgebra.mk R A α (isLink_of_numArcs_eq_zero h.1)) := by
  classical
  obtain ⟨c, hc, hmul, hone, hcl⟩ := exists_linkTangleClass S.punctured
  let q : TangleClass S.punctured → (S.MarkedSkeinAlgebra R A)ᵐᵒᵖ := fun x =>
    if hx : x ∈ S.linkClasses then .op (RingQuot.mkAlgHom R (S.skeinRelation R A)
      (MonoidAlgebra.single (MulOpposite.op (⟨x, hx⟩ : S.linkClasses)) 1)) else 0
  have hq : ∀ (α : StatedTangle S.punctured) (h : S.IsLink α),
      q (TangleClass.mk α) = .op (MarkedSkeinAlgebra.mk R A α h) := fun α h =>
    dif_pos (show TangleClass.mk α ∈ S.linkClasses from Submonoid.subset_closure ⟨α, h, rfl⟩)
  have hmem : ∀ L, c L ∈ S.linkClasses := fun L => by
    obtain ⟨L', hLL', hL'⟩ := L.exists_isIsotopic_interior
    have hi := ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ)) (M := S.punctured)
      (N := openUnitInterval)
    obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior L'
      fun i t => (hi.subset (hL' i t)).1
    rw [hc L L' hLL', hcl L' ⟨α, fun _ => 1⟩ hα]
    exact Submonoid.subset_closure ⟨⟨α, fun _ => 1⟩, isLink_of_numArcs_eq_zero hα.1, rfl⟩
  have hqmul : ∀ L K, q (c (L.stack K)) = q (c L) * q (c K) := fun L K => by
    have e : (⟨c (L.stack K), hmem _⟩ : S.linkClasses) = ⟨c L, hmem L⟩ * ⟨c K, hmem K⟩ :=
      Subtype.ext (hmul L K)
    simp only [q, dif_pos (hmem _)]
    refine (congrArg MulOpposite.op (Eq.trans ?_ (map_mul (RingQuot.mkAlgHom R _) _ _))).trans
      (MulOpposite.op_mul _ _)
    rw [MonoidAlgebra.single_mul_single, mul_one, ← MulOpposite.op_mul, ← e]
  have hqone : q 1 = 1 := by
    simp only [q, dif_pos (one_mem S.linkClasses)]
    rw [show (⟨1, one_mem _⟩ : S.linkClasses) = 1 from rfl, MulOpposite.op_one,
      ← MonoidAlgebra.one_def, map_one]
    rfl
  let f : SkeinAlgebra S.puncturedOrientation R A →ₗ[R] (S.MarkedSkeinAlgebra R A)ᵐᵒᵖ :=
    SkeinModule.lift (fun L => q (c L)) (fun L L' h => congrArg q (hc L L' (.rel _ _ h)))
      (fun L LA LB h => by
        obtain ⟨L', LA', LB', α, αA, αB, hi, hiA, hiB, hα, hαA, hαB, hs⟩ :=
          h.exists_isStatedKauffmanTriple
        rw [hc _ _ hi, hc _ _ hiA, hc _ _ hiB, hcl _ _ hα, hcl _ _ hαA, hcl _ _ hαB,
          hq _ (isLink_of_numArcs_eq_zero hα.1), hq _ (isLink_of_numArcs_eq_zero hαA.1),
          hq _ (isLink_of_numArcs_eq_zero hαB.1),
          MarkedSkeinAlgebra.mk_kauffman hs _ (isLink_of_numArcs_eq_zero hαA.1)
            (isLink_of_numArcs_eq_zero hαB.1)]
        simp only [MulOpposite.op_add, MulOpposite.op_smul])
      fun L L₁ h => by
        obtain ⟨L', L₁', α, α₁, hi, hi₁, hα, hα₁, hs⟩ := h.exists_isStatedTrivialLoop
        rw [hc _ _ hi, hc _ _ hi₁, hcl _ _ hα, hcl _ _ hα₁,
          hq _ (isLink_of_numArcs_eq_zero hα.1), hq _ (isLink_of_numArcs_eq_zero hα₁.1),
          MarkedSkeinAlgebra.mk_trivialLoop hs _ (isLink_of_numArcs_eq_zero hα.1)]
        simp only [MulOpposite.op_smul]
  have hf : ∀ L, f (SkeinAlgebra.mk _ R A L) = q (c L) := fun L => SkeinModule.lift_mk _ _ _ _ L
  refine ⟨AlgHom.ofLinearMap f ?_ fun x y => ?_, fun L α h =>
    (hf L).trans ((congrArg q (hcl L α h)).trans (hq α _))⟩
  · rw [SkeinAlgebra.one_eq_mk, hf, hone, hqone]
  · induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hmk r L =>
      induction y using SkeinAlgebra.induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
      | hmk s K =>
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk, hf, hqmul]

end Canon.MarkedSurface

end
