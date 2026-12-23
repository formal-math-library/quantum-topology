import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Relations
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# From the skein algebra to the stated skein algebra

For an oriented surface with boundary the skein algebra at `A = u²` maps to the stated skein
algebra at `u` by an algebra homomorphism that sends a link over the interior to its tangle. It
factors through the algebra of Bonahon and Wong, whose product is the opposite one.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R]
  (u : Rˣ)

/-- There is an algebra homomorphism from the skein algebra, with the lower factor first, to the
algebra of Bonahon and Wong at the same `A`; it sends every link to the class of its tangle, when
it has one. -/
theorem exists_algHom_skeinAlgebra_bwStated (A : Rˣ) :
    ∃ θ : (SkeinAlgebra o R A)ᵐᵒᵖ →ₐ[R] BWStatedSkein o A,
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (α : StatedTangle F),
        α.toTangle.IsClosedLinkOf L →
          θ (.op (SkeinAlgebra.mk o R A L)) = BWStatedSkein.mk o A α := by
  obtain ⟨c, hc, hmul, hone, hcl⟩ := exists_linkTangleClass F
  let I := relatorIdeal (isStackClosed_kauffmanRelators (F := F) o A)
  let q : TangleClass F →* TangleModule F R ⧸ I :=
    ((Ideal.Quotient.mkₐ R I).toMonoidHom).comp (MonoidAlgebra.of R (TangleClass F))
  have hq : ∀ L (α : StatedTangle F), α.toTangle.IsClosedLinkOf L →
      q (c L) = Ideal.Quotient.mkₐ R I (freeClass R α) := fun L α h => by
    rw [hcl L α h]
    rfl
  have hrel : ∀ x ∈ kauffmanRelators o A, Ideal.Quotient.mkₐ R I x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Submodule.subset_span hx)
  let f : SkeinAlgebra o R A →ₗ[R] TangleModule F R ⧸ I :=
    SkeinModule.lift (fun L => q (c L)) (fun L L' h => congrArg q (hc L L' (.rel _ _ h)))
      (fun L LA LB h => by
        obtain ⟨L', LA', LB', α, αA, αB, hi, hiA, hiB, hα, hαA, hαB, hs⟩ :=
          h.exists_isStatedKauffmanTriple
        rw [hc _ _ hi, hc _ _ hiA, hc _ _ hiB, hq _ _ hα, hq _ _ hαA, hq _ _ hαB]
        have := hrel _ (.inl ⟨α, αA, αB, hs, rfl⟩)
        rwa [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at this)
      fun L L₁ h => by
        obtain ⟨L', L₁', α, α₁, hi, hi₁, hα, hα₁, hs⟩ := h.exists_isStatedTrivialLoop
        rw [hc _ _ hi, hc _ _ hi₁, hq _ _ hα, hq _ _ hα₁]
        have := hrel _ (.inr ⟨α, α₁, hs, rfl⟩)
        rwa [map_add, map_smul, add_eq_zero_iff_eq_neg, ← neg_smul] at this
  have hf : ∀ L, f (SkeinAlgebra.mk o R A L) = q (c L) :=
    fun L => SkeinModule.lift_mk _ _ _ _ L
  refine ⟨AlgHom.op (AlgHom.ofLinearMap f ?_ fun x y => ?_),
    fun L α h => congrArg MulOpposite.op ((hf L).trans (hq L α h))⟩
  · rw [SkeinAlgebra.one_eq_mk, hf, hone, map_one]
  · induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hmk r L =>
      induction y using SkeinAlgebra.induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
      | hmk s K =>
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk, hf, hmul,
          map_mul]

/-- There is an algebra homomorphism from the skein algebra at `A = u²` to the stated skein
algebra that sends every link to the class of its tangle, when it has one. -/
theorem exists_algHom_skeinAlgebra_stated :
    ∃ θ : SkeinAlgebra o R (u ^ 2) →ₐ[R] StatedSkeinAlgebra o u,
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (α : StatedTangle F),
        α.toTangle.IsClosedLinkOf L →
          θ (SkeinAlgebra.mk o R (u ^ 2) L) = StatedSkeinAlgebra.mk o u α := by
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra_bwStated o (u ^ 2)
  refine ⟨AlgHom.unop ((StatedSkeinAlgebra.ofBWStatedSkein o u).comp θ), fun L α h => ?_⟩
  show ((StatedSkeinAlgebra.ofBWStatedSkein o u) (θ (.op (SkeinAlgebra.mk o R _ L)))).unop = _
  rw [hθ L α h]
  rfl

end Canon.Skein

end
