/-
The strip cut along its middle line into two strips, as a gluing of two boundary edges.
-/
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Skein.BigonCoproduct
import Canon.Lemmas.Skein.BigonCoproductOfCut
import Canon.Lemmas.Skein.BigonHalvesCut
import Canon.Lemmas.Skein.BigonHalvesWallCut
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.PuncturedBorderedCompl
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Surface.EdgeGluing.Sanity

/-!
# The strip cut along its middle line

The bigon is the strip `[0, 1] × ℝ`.  The maps `Skein.stripLeft` and `Skein.stripRight` send two
copies of the strip onto its left and its right half; together they glue the boundary line
`x = 1` of the first copy to the boundary line `x = 0` of the second.  This file shows that the
gluing is a gluing of two boundary edges of a punctured bordered surface in the sense of
`Surface.IsEdgeGluing`, the bigon cut along an ideal arc into two bigons, and works out its
splitting homomorphism.

The strip is charted over the product of the half-line and the line, and the cut theorem is
proved for surfaces charted over the half-plane; the linear state sum is carried over from the
half-plane copies of the strips
(`Skein.StatedSkein.exists_linearMap_finsum_lifts_of_modelChange`).

## Main results

* `Skein.StripHalves.exists_isPuncturedBordered_strip`: the strip is a punctured bordered
  surface, the half-plane without the origin in polar coordinates.
* `Skein.StripHalves.isEdgeGluing`: the two halves of the strip glue two boundary edges of the
  disjoint union of two strips.
* `Skein.StripHalves.existsUnique_isSplittingHom`: the cut has exactly one splitting
  homomorphism.
* `Skein.StripHalves.exists_isCoproduct_of_isSplittingHom`: followed by the identification of
  the stated skein module of two strips with the tensor square, the splitting homomorphism is
  the coproduct of the stated skein algebra of the bigon.
* `Skein.StripHalves.injective_of_isSplittingHom`: the splitting homomorphism is injective.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

namespace Skein.StripHalves

/-- **The strip is a punctured bordered surface.**  Polar coordinates
`(x, y) ↦ (e ^ y * sin (π x), e ^ y * cos (π x))` are a diffeomorphism of the strip
`[0, 1] × ℝ`, with the orientation of the bigon, onto the closed half-plane without the origin,
with one of its two orientations; the half-plane without the origin is the closed disc minus two
points of its boundary circle. -/
theorem exists_isPuncturedBordered_strip :
    ∃ (o' : Manifold.Orientation (𝓡∂ 2) puncturedHalfPlane)
      (e : (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ puncturedHalfPlane),
      Surface.IsPuncturedBordered o' ∧ Bigon.orientation.Preserves o' e ∧
        ∀ p : Icc (0 : ℝ) 1 × ℝ,
          (e p).1.val 0 = Real.exp p.2 * Real.sin (Real.pi * (p.1 : ℝ)) ∧
            (e p).1.val 1 = Real.exp p.2 * Real.cos (Real.pi * (p.1 : ℝ)) := by
  have h₀ : Surface.IsPuncturedBordered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) :=
    (Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane
      halfPlaneOrientation).restrictOpens (finite_singleton 0) puncturedHalfPlane rfl
  rcases Bigon.preserves_puncturedDiffeomorph_or
    (halfPlaneOrientation.restrictOpens puncturedHalfPlane) with h | h
  · exact ⟨_, Bigon.puncturedDiffeomorph, h₀, h, Bigon.toPunctured_val⟩
  · exact ⟨_, Bigon.puncturedDiffeomorph,
      Surface.PuncturedBorderedSanity.isPuncturedBordered_neg h₀, h, Bigon.toPunctured_val⟩

/-- **The strip cut along its middle line is a gluing of two boundary edges.**  The maps onto
the left and the right half of the strip `[0, 1] × ℝ` exhibit the bigon as the disjoint union of
two bigons with the boundary line `x = 1` of the first glued to the boundary line `x = 0` of the
second. -/
theorem isEdgeGluing :
    Surface.IsEdgeGluing (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0})
      (Sum.elim stripLeft stripRight) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := (stripPath_mem_boundary_iff z0).2 (Or.inl rfl)
  have h1 := (stripPath_mem_boundary_iff z1).2 (Or.inr rfl)
  have hb : ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) =
      Sum.inl '' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∪
        Sum.inr '' ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    ModelWithCorners.boundary_disjointUnion
  have ca : Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1} = connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)))
      (Sum.inl (stripPath 1)) := by
    rw [hb, connectedComponentIn_inl h1, connectedComponentIn_boundary_strip h1,
      stripPath_fst_coe z1]
  have cb : Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} = connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)))
      (Sum.inr (stripPath 0)) := by
    rw [hb, connectedComponentIn_inr h0, connectedComponentIn_boundary_strip h0,
      stripPath_fst_coe z0]
  have hpr : Sum.elim stripLeft stripRight =
      Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1) := by
    rw [Bigon.half_zero_eq_stripLeft, Bigon.half_one_eq_stripRight]
  obtain ⟨o', e, hpb, he, -⟩ := exists_isPuncturedBordered_strip
  have he₂ : (Bigon.orientation.sum Bigon.orientation).Preserves (o'.sum o')
      (Diffeomorph.sumCongrModel e e) := he.sumMap he
  refine ⟨⟨Sum.inl (stripPath 1), ?_, ca⟩, ⟨Sum.inr (stripPath 0), ?_, cb⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ↥puncturedHalfPlane ⊕ ↥puncturedHalfPlane, inferInstance, inferInstance,
    inferInstance, o'.sum o', Diffeomorph.sumCongrModel e e,
    Surface.isPuncturedBordered_sum hpb hpb,
    he₂⟩
  · rw [hb]
    exact Or.inl ⟨_, h1, rfl⟩
  · rw [hb]
    exact Or.inr ⟨_, h0, rfl⟩
  · intro hab
    have hm : (Sum.inl (stripPath 1) : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∈
        Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1} :=
      ⟨_, stripPath_fst_coe z1, rfl⟩
    rw [hab] at hm
    obtain ⟨_, -, e'⟩ := hm
    cases e'
  · rw [hpr]
    exact Bigon.contMDiff_sumElim_half
  · rw [hpr]
    exact Bigon.preserves_sumElim_half
  · exact (sumElim_boundarySelfGluing stripHalves_boundaryGluing).1
  · rw [image_image, image_image]
    exact stripLeft_image_line_one.trans stripRight_image_line_zero.symm
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
    exact congrArg Sum.inl (isClosedEmbedding_stripLeft.injective hpq)
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpq
    exact congrArg Sum.inr (isClosedEmbedding_stripRight.injective hpq)
  · rintro (p | p) (q | q) hpq
    · exact Or.inl (congrArg Sum.inl (isClosedEmbedding_stripLeft.injective hpq))
    · obtain ⟨hp, hq, -⟩ := (stripLeft_eq_stripRight_iff p q).1 hpq
      exact Or.inr (Or.inl ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩)
    · obtain ⟨hq, hp, -⟩ := (stripLeft_eq_stripRight_iff q p).1 hpq.symm
      exact Or.inr (Or.inr ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩)
    · exact Or.inl (congrArg Sum.inr (isClosedEmbedding_stripRight.injective hpq))

/-- The linear state sum of the cut of the strip along its middle line: a linear map from the
stated skein module of the strip to that of two strips which sends the class of every stated
tangle transverse to the wall over the middle line to the sum of the classes of its lifts.  It
comes from the cut theorem for the strips charted over the half-plane. -/
theorem exists_linearMap_finsum_lifts (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ θ : StatedSkein Bigon.orientation R r →ₗ[R]
        StatedSkein (Bigon.orientation.sum Bigon.orientation) R r,
      ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T.IsWallTransverse Bigon.midLine →
        θ (StatedSkein.mk Bigon.orientation R r T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts
              (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) T,
            StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₁ := by
  obtain ⟨θ', hθ'⟩ :=
    (Bigon.isWallCut_halves.existsUnique_linearMap_finsum_lifts (R := R) (r := r)).exists
  exact StatedSkein.exists_linearMap_finsum_lifts_of_modelChange
    (Manifold.contMDiffOn_halfLineProdReal ∞ _) (Manifold.contMDiffOn_halfLineProdReal_symm ∞ _)
    (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
    (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) Bigon.midLine θ' hθ'

/-- **The splitting homomorphism of the bigon cut into two bigons.**  The cut of the strip
`[0, 1] × ℝ` along its middle line, into two strips glued along the line `x = 1` of the first
and the line `x = 0` of the second, has exactly one splitting homomorphism. -/
theorem existsUnique_isSplittingHom (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! θ : StatedSkein Bigon.orientation R r →ₐ[R]
        StatedSkein (Bigon.orientation.sum Bigon.orientation) R r,
      IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
        (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ := by
  obtain ⟨θ₁, hθ₁⟩ := exists_linearMap_finsum_lifts R r
  have hpr : Sum.elim stripLeft stripRight =
      Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1) := by
    rw [Bigon.half_zero_eq_stripLeft, Bigon.half_one_eq_stripRight]
  have hc : Sum.elim stripLeft stripRight ''
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) = Bigon.midLine := by
    rw [image_image]
    exact stripLeft_image_line_one
  have hrep : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T'.IsVerticallyTransverse (Sum.elim stripLeft stripRight ''
          (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})) ∧
        StatedSkein.mk Bigon.orientation R r T' = StatedSkein.mk Bigon.orientation R r T := by
    intro T
    obtain ⟨T', hT', e⟩ := KRel.exists_isWallTransverse_class (by simp) Bigon.orientation
      Bigon.isWallCurve_midLine (Quot.mk _ T)
    refine ⟨T', ?_, ?_⟩
    · rw [hc]
      exact (Bigon.isWallTransverse_midLine_iff T').1 hT'
    · rw [StatedSkein.mk, StatedSkein.mk, e]
  have hsum : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsVerticallyTransverse (Sum.elim stripLeft stripRight ''
        (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})) →
      θ₁ (StatedSkein.mk Bigon.orientation R r T) =
        ∑ᶠ T₀ ∈ IsSplittingHom.lifts (Sum.elim stripLeft stripRight) T,
          StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₀ := by
    intro T hT
    rw [hc] at hT
    rw [hpr]
    exact hθ₁ T ((Bigon.isWallTransverse_midLine_iff T).2 hT)
  obtain ⟨θ, hθ, -⟩ := IsSplittingHom.exists_algHom_of_linearMap isEdgeGluing θ₁ hrep hsum
  refine ⟨θ, hθ, fun θ' hθ' => AlgHom.ext fun x => ?_⟩
  induction x using StatedSkein.induction_on with
  | hmk T =>
    obtain ⟨T', hT', e⟩ := hrep T
    rw [← e, hθ'.2 T' hT', hθ.2 T' hT']
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, hx]

/-- **The coproduct of the bigon is the splitting homomorphism of the strip.**  Let `θ` be a
linear map with the state sum of the cut of the strip along its middle line.  Then there are a
coproduct `Δ` of the stated skein algebra of the bigon and a linear map `g`, from the stated
skein module of two strips to the tensor square, with `Δ = g ∘ θ`; here `g` sends the class of
the disjoint union of two stated tangles to the tensor product of their classes. -/
theorem exists_isCoproduct_of_linearMap {R : Type*} [CommRing R] {r : Rˣ}
    (θ : StatedSkein Bigon.orientation R r →ₗ[R]
      StatedSkein (Bigon.orientation.sum Bigon.orientation) R r)
    (hθ : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsWallTransverse Bigon.midLine →
      θ (StatedSkein.mk Bigon.orientation R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts
            (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) T,
          StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₁) :
    ∃ (Δ : StatedSkein Bigon.orientation R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r)
      (g : StatedSkein (Bigon.orientation.sum Bigon.orientation) R r →ₗ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r),
      Bigon.IsCoproduct R r Δ ∧ (∀ x, Δ x = g (θ x)) ∧
        ∀ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
          (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
            ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))),
          T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
            Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
          (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
            Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
          g (StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₁) =
            PiTensorProduct.tprod R fun f => StatedSkein.mk Bigon.orientation R r (T₀ f) := by
  obtain ⟨ed, hed, -⟩ :=
    StatedSkein.existsUnique_linearEquiv_sum Bigon.orientation Bigon.orientation R r
  obtain ⟨τ, hτ⟩ :=
    Bigon.exists_linearMap_tmul_pair (R := R) (A := StatedSkein Bigon.orientation R r)
  have hG : ∀ (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))),
      T₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.1 →
      (∀ l, T₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₀ 0).1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₀ 1).1.2 l) →
      τ (ed.symm (StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₁)) =
        PiTensorProduct.tprod R fun f => StatedSkein.mk Bigon.orientation R r (T₀ f) := by
    intro T₀ T₁ h1 h2
    rw [← hed (T₀ 0) (T₀ 1) T₁ h1 h2, LinearEquiv.symm_apply_apply, hτ]
    congr 1
    funext f
    revert f
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have hfin : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      (IsSplittingHom.lifts
        (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) T).Finite :=
    fun T => (StatedTangle.finite_setOf_fst_eq _).subset fun T₁ hT₁ => hT₁.1 ()
  obtain ⟨Δ, hΔ, hΔθ⟩ := Bigon.exists_isCoproduct_of_linearMap
    (τ ∘ₗ ed.symm.toLinearMap ∘ₗ θ) (fun T hT => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hθ T hT,
        ← IsTriangularDecomposition.finsum_lifts_sumElim Bigon.orientation
          Bigon.IsCoproduct.half T _ _ hG]
      exact AddMonoidHom.map_finsum_mem _ (τ ∘ₗ ed.symm.toLinearMap).toAddMonoidHom (hfin T))
    (KRel.exists_isWallTransverse_class (by simp) Bigon.orientation Bigon.isWallCurve_midLine)
  exact ⟨Δ, τ ∘ₗ ed.symm.toLinearMap, hΔ, hΔθ, hG⟩

/-- The tangle of two arcs across two strips is the disjoint union of the two arcs: its bands
are the bands of the first arc over the first strip and those of the second arc over the second
strip, and likewise for the ends with a given state. -/
theorem sumStripTangle_eq_union (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁).1.1 =
        Prod.map Sum.inl (id : ℝ → ℝ) '' (stripTangle a₀ a₁ w hw ε₀ ε₁).1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' (stripTangle b₀ b₁ w hw δ₀ δ₁).1.1 ∧
      ∀ l, (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁).1.2 l =
        Prod.map Sum.inl (id : ℝ → ℝ) '' (stripTangle a₀ a₁ w hw ε₀ ε₁).1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' (stripTangle b₀ b₁ w hw δ₀ δ₁).1.2 l := by
  have key : ∀ (A : Set (((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ))
      (B C : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)),
      (∀ z x, (Sum.inl z, x) ∈ A ↔ (z, x) ∈ B) → (∀ z x, (Sum.inr z, x) ∈ A ↔ (z, x) ∈ C) →
      A = Prod.map Sum.inl (id : ℝ → ℝ) '' B ∪ Prod.map Sum.inr (id : ℝ → ℝ) '' C := by
    intro A B C hl hr
    ext ⟨z | z, x⟩
    · rw [hl]
      constructor
      · intro hz
        exact Or.inl ⟨(z, x), hz, rfl⟩
      · rintro (⟨⟨z', x'⟩, hz, e⟩ | ⟨⟨z', x'⟩, -, e⟩)
        · rw [← Sum.inl_injective (congrArg Prod.fst e), ← show x' = x from congrArg Prod.snd e]
          exact hz
        · exact absurd (congrArg Prod.fst e) (by simp [Prod.map])
    · rw [hr]
      constructor
      · intro hz
        exact Or.inr ⟨(z, x), hz, rfl⟩
      · rintro (⟨⟨z', x'⟩, -, e⟩ | ⟨⟨z', x'⟩, hz, e⟩)
        · exact absurd (congrArg Prod.fst e) (by simp [Prod.map])
        · rw [← Sum.inr_injective (congrArg Prod.fst e), ← show x' = x from congrArg Prod.snd e]
          exact hz
  exact ⟨key _ _ _ (mem_sumStripTangle_bands_inl hw ε₀ ε₁ δ₀ δ₁)
      (mem_sumStripTangle_bands_inr hw ε₀ ε₁ δ₀ δ₁),
    fun l => key _ _ _ (mem_sumStripTangle_ends_inl hw ε₀ ε₁ δ₀ δ₁ l)
      (mem_sumStripTangle_ends_inr hw ε₀ ε₁ δ₀ δ₁ l)⟩

/-- **The splitting homomorphism of the bigon is its coproduct.**  Let `θ` be a splitting
homomorphism of the cut of the strip along its middle line.  Then there are a coproduct `Δ` of
the stated skein algebra of the bigon and a linear map `g`, from the stated skein module of two
strips to the tensor square, with `Δ = g ∘ θ`, where `g` sends the class of two arcs, one
across each strip, to the tensor product of the classes of the two arcs. -/
theorem exists_isCoproduct_of_isSplittingHom {R : Type*} [CommRing R] {r : Rˣ}
    {θ : StatedSkein Bigon.orientation R r →ₐ[R]
      StatedSkein (Bigon.orientation.sum Bigon.orientation) R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ) :
    ∃ (Δ : StatedSkein Bigon.orientation R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r)
      (g : StatedSkein (Bigon.orientation.sum Bigon.orientation) R r →ₗ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r),
      Bigon.IsCoproduct R r Δ ∧ (∀ x, Δ x = g (θ x)) ∧
        ∀ (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ),
          g (StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r
              (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁)) =
            PiTensorProduct.tprod R
              ![StatedSkein.mk Bigon.orientation R r (stripTangle a₀ a₁ w hw ε₀ ε₁),
                StatedSkein.mk Bigon.orientation R r (stripTangle b₀ b₁ w hw δ₀ δ₁)] := by
  have hpr : Sum.elim stripLeft stripRight =
      Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1) := by
    rw [Bigon.half_zero_eq_stripLeft, Bigon.half_one_eq_stripRight]
  have hc : Sum.elim stripLeft stripRight ''
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) = Bigon.midLine := by
    rw [image_image]
    exact stripLeft_image_line_one
  have hθ : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsWallTransverse Bigon.midLine →
      θ.toLinearMap (StatedSkein.mk Bigon.orientation R r T) =
        ∑ᶠ T₁ ∈ IsSplittingHom.lifts
            (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) T,
          StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r T₁ := by
    intro T hT
    have hT' := (Bigon.isWallTransverse_midLine_iff T).1 hT
    rw [← hc] at hT'
    rw [← hpr]
    exact h.2 T hT'
  obtain ⟨Δ, g, hΔ, hg, hG⟩ := exists_isCoproduct_of_linearMap θ.toLinearMap hθ
  refine ⟨Δ, g, hΔ, hg, fun a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁ => ?_⟩
  have hu := sumStripTangle_eq_union a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁
  rw [hG ![stripTangle a₀ a₁ w hw ε₀ ε₁, stripTangle b₀ b₁ w hw δ₀ δ₁] _ hu.1 hu.2]
  congr 1
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- **The splitting homomorphism of the bigon cut into two bigons is injective.**  Followed by
the identification of the stated skein module of two strips with the tensor square, it is the
coproduct of the stated skein algebra of the bigon, which is injective. -/
theorem injective_of_isSplittingHom {R : Type*} [CommRing R] {r : Rˣ}
    {θ : StatedSkein Bigon.orientation R r →ₐ[R]
      StatedSkein (Bigon.orientation.sum Bigon.orientation) R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ) :
    Function.Injective θ := by
  obtain ⟨Δ, g, hΔ, hg, -⟩ := exists_isCoproduct_of_isSplittingHom h
  obtain ⟨ψ, hψ⟩ := Bigon.exists_algEquiv_oqSL2 R r
  have hinj := Bigon.triangularDecomposition_injective R r ψ hψ Δ hΔ
  intro x y hxy
  refine hinj ?_
  rw [hg, hg, hxy]

end Skein.StripHalves
