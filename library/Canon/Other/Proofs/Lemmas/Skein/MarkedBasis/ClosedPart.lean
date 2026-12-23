import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.MarkedArcCount
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Unmarked

/-!
# The closed part of the reduced skein algebra

On any marked surface the links with arcs span an ideal, and modulo it the skein algebra of the
marked surface is that of the surface. This ideal contains all links with an arc parallel to the
boundary, so by freeness of the skein algebra of the surface the ground ring embeds in the reduced
skein algebra.

## Main results

* `Canon.MarkedSurface.exists_closedPart`
* `Canon.MarkedSurface.injective_algebraMap_reducedSkeinAlgebra`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein MulOpposite

namespace Canon

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [T2Space F] [SecondCountableTopology F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The ground ring embeds in the skein algebra of a surface: the class of the empty multicurve
is a member of a basis. -/
theorem injective_algebraMap (hF : Module.finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (algebraMap R (SkeinAlgebra o R A)) := by
  classical
  have hps := isIntervalBundleWithZeroSection_prod I F
  let q₀ : Multicurve I F := Quot.mk _ (SimpleDiagram.empty I F)
  choose L hL using fun q : Multicurve I F =>
    (Quot.out q).exists_isFramedLift (J := I.prod 𝓘(ℝ)) hF hps
  obtain ⟨b, hb⟩ := hps.exists_basis (o := thickeningOrientation o) (R := R) (A := A) hF
    (c := fun q => if q = q₀ then FramedLink.emptyLink _ _ else L q) fun q => by
      by_cases h : q = q₀
      · subst h
        refine ⟨SimpleDiagram.empty I F, rfl, ?_⟩
        rw [if_pos rfl]
        exact ⟨⟨_, hps⟩, Equiv.refl (Fin 0), fun i => i.elim0⟩
      · refine ⟨Quot.out q, Quot.out_eq q, ?_⟩
        erw [if_neg h]
        exact hL q
  intro r s h
  have h1 : (1 : SkeinAlgebra o R A) = b q₀ := by
    rw [hb, if_pos rfl]
    rfl
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, h1] at h
  have := congrArg (fun x => b.repr x q₀) h
  erw [map_smul, map_smul, b.repr_self] at this
  simpa using this

end SkeinAlgebra

namespace MarkedSurface

variable (S : MarkedSurface) (R : Type*) [CommRing R] (A : Rˣ)

/-- An algebra map sends a link without arcs to the class of its loops and a link with arcs to
zero, reversing products. -/
theorem exists_closedPart :
    ∃ η : S.MarkedSkeinAlgebra R A →ₐ[R] (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ,
      ∀ α (h : S.IsLink α), η (MarkedSkeinAlgebra.mk R A α h) =
        if α.numArcs = 0 then op (SkeinAlgebra.mk _ R A α.toTangle.loopsLink) else 0 := by
  classical
  let v : StatedTangle S.punctured → SkeinAlgebra S.puncturedOrientation R A := fun α =>
    if α.numArcs = 0 then SkeinAlgebra.mk _ R A α.toTangle.loopsLink else 0
  have hloops : ∀ α β : StatedTangle S.punctured, α.IsIsotopic β →
      α.toTangle.loopsLink.IsIsotopic β.toTangle.loopsLink := by
    intro α β h
    induction h with
    | rel a b h => exact h.isIsotopic_loopsLink
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hv : ∀ α β : StatedTangle S.punctured, α.IsIsotopic β → v α = v β := fun α β h => by
    simp only [v, numArcs_eq h, SkeinAlgebra.mk_eq_of_isIsotopic _ R A (hloops α β h)]
  let q : TangleClass S.punctured → SkeinAlgebra S.puncturedOrientation R A :=
    Quotient.lift v hv
  let φ : (S.linkClasses)ᵐᵒᵖ →* (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ :=
    MonoidHom.op
      { toFun := fun x => q x.1
        map_one' := (if_pos rfl).trans ((SkeinAlgebra.mk_eq_of_isIsotopic _ R A
          (Tangle.IsClosedLinkOf.isIsotopic_loopsLink (α := Tangle.empty S.punctured)
            (L := FramedLink.emptyLink _ _) ⟨rfl, Equiv.refl _, fun i => i.elim0⟩)).symm.trans
          (SkeinAlgebra.one_eq_mk _ R A).symm)
        map_mul' := fun x y => by
          rw [Submonoid.coe_mul]
          induction x.1 using Quotient.inductionOn with
          | h α =>
            induction y.1 using Quotient.inductionOn with
            | h β =>
              show v (α.stack β) = v α * v β
              by_cases hα : α.numArcs = 0
              · by_cases hβ : β.numArcs = 0
                · simp only [v, hα, hβ, add_zero, if_true, SkeinAlgebra.mk_mul_mk]
                  exact (SkeinAlgebra.mk_eq_of_isIsotopic _ R A
                    (StatedTangle.isClosedLinkOf_stack (Tangle.isClosedLinkOf_loopsLink hα)
                      (Tangle.isClosedLinkOf_loopsLink hβ)).isIsotopic_loopsLink).symm
                · simp [v, hα, hβ]
              · simp [v, hα] }
  let g := MonoidAlgebra.lift R _ _ φ
  have hg : ∀ α h, g (S.linkVector R α h) = op (v α) := fun α h => by
    simp only [g, linkVector, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → g a = g b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · obtain ⟨n₁, n₂⟩ : α.numArcs = αA.numArcs ∧ α.numArcs = αB.numArcs := by
        obtain ⟨ψ, c, r, K, E, -, -, e, eA, eB⟩ := id ht
        exact ⟨Nat.eq_of_mul_eq_mul_right two_pos ((ncard_statedEnds α).symm.trans
          ((congrArg Set.ncard (e.2.trans eA.2.symm)).trans (ncard_statedEnds αA))),
          Nat.eq_of_mul_eq_mul_right two_pos ((ncard_statedEnds α).symm.trans
          ((congrArg Set.ncard (e.2.trans eB.2.symm)).trans (ncard_statedEnds αB)))⟩
      rw [map_add, map_smul, map_smul, hg, hg, hg, ← op_smul, ← op_smul, ← op_add]
      by_cases h0 : α.numArcs = 0
      · simp only [v, ← n₁, ← n₂, h0, if_true]
        exact congrArg op (SkeinModule.mk_kauffmanTriple
          (ht.isKauffmanTriple_loopsLink _ h0 (n₁ ▸ h0) (n₂ ▸ h0)))
      · simp [v, ← n₁, ← n₂, h0]
    · have n : α.numArcs = β.numArcs := by
        obtain ⟨ψ, c, r, -, -, e⟩ := id ht
        exact Nat.eq_of_mul_eq_mul_right two_pos ((ncard_statedEnds α).symm.trans
          ((congrArg Set.ncard (e.2.trans (by simp [columnEnds]))).trans (ncard_statedEnds β)))
      rw [map_smul, hg, hg, ← op_smul]
      by_cases h0 : α.numArcs = 0
      · simp only [v, ← n, h0, if_true]
        exact congrArg op (SkeinModule.mk_trivialCircleExtension
          (ht.isTrivialCircleExtension_loopsLink _ (n ▸ h0) h0))
      · simp [v, ← n, h0]
  refine ⟨RingQuot.liftAlgHom R ⟨g, hrel⟩, fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R g hrel _).trans ((hg α h).trans ?_)⟩
  simp only [v]
  split_ifs <;> rfl

/-- The ground ring embeds in the reduced skein algebra: every link with an arc parallel to the
boundary has an arc. -/
theorem injective_algebraMap_reducedSkeinAlgebra :
    Function.Injective (algebraMap R (S.ReducedSkeinAlgebra R A)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  obtain ⟨η, hη⟩ := S.exists_closedPart R A
  have hrel : ∀ ⦃a b⦄, S.reducedRelation R A a b → η a = η b := by
    rintro a b ⟨α, h, ⟨T, i, -, hT, -⟩, rfl, rfl⟩
    rw [hη, map_zero, if_neg (hT.numArcs_eq ▸ i.pos.ne')]
  let f : S.ReducedSkeinAlgebra R A →ₐ[R] (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ :=
    RingQuot.liftAlgHom R ⟨η, hrel⟩
  intro r s h
  refine SkeinAlgebra.injective_algebraMap (by simp) S.puncturedOrientation R A (op_injective ?_)
  have := congrArg f h
  rwa [f.commutes, f.commutes] at this

end MarkedSurface

end Canon

end
