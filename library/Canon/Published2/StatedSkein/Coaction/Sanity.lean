import Canon.Lemmas.Skein.BigonCoproductUnique
import Canon.Published2.StatedSkein.Coaction
import Canon.Skein.Bigon.Comultiplication.Sanity
import Canon.Skein.GluedModule.Sanity
import Canon.Skein.Splitting.Witnesses.StripHalves

/-!
# Tests for the coaction of a boundary edge on the stated skein algebra

The coaction for a given cut is unique.  For the left edge of the bigon itself it is the
comultiplication.
-/

namespace Published2.StatedSkein.CoactionSanity

open Set Skein
open scoped Manifold ContDiff TensorProduct

universe u

section Surfaces

variable {B S : Type u} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] [Nonempty B] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [Nonempty S] {b : Manifold.Orientation (𝓡∂ 2) B}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ}
  {φ : B ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ (Icc (0 : ℝ) 1 × ℝ)} {β : B → S}
  {K : Icc (0 : ℝ) 1 → S → S} {e : Set S}
  {Δ Δ' : StatedSkein o R r →ₐ[R] StatedSkein b R r ⊗[R] StatedSkein o R r}

/-- **Uniqueness.**  Two coactions for the same cut are equal. -/
theorem eq_of_isLeftCoaction (h : IsLeftCoaction φ β K e Δ) (h' : IsLeftCoaction φ β K e Δ') :
    Δ = Δ' := by
  obtain ⟨-, -, -, -, -, θ, F, hθ, hF, hΔ⟩ := h
  obtain ⟨-, -, -, -, -, θ', F', hθ', hF', hΔ'⟩ := h'
  rw [(SplittingSanity.existsUnique_isSplittingHom_of_isEdgeGluing hθ.1).unique hθ' hθ,
    (GluedModuleSanity.existsUnique_sumSplit b o R r).unique hF' hF] at hΔ'
  exact AlgHom.ext fun x => (hΔ x).trans (hΔ' x).symm

end Surfaces

section Edge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B S : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {b : Manifold.Orientation I B} {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {φ : B ≃ₘ^∞⟮I, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ (Icc (0 : ℝ) 1 × ℝ)} {β : B → S}
  {K : Icc (0 : ℝ) 1 → S → S} {e : Set S}
  {Δ : StatedSkein o R r →ₐ[R] StatedSkein b R r ⊗[R] StatedSkein o R r}

/-- The set `e` is an edge: a component of the boundary. -/
theorem exists_eq_connectedComponentIn (h : IsLeftCoaction φ β K e Δ) :
    ∃ x ∈ I.boundary S, e = connectedComponentIn (I.boundary S) x := by
  obtain ⟨-, -, -, -, -, θ, F, hθ, -, -⟩ := h
  obtain ⟨y, hy, he⟩ := hθ.1.2.1
  obtain ⟨x, hx, rfl⟩ := he.symm ▸ mem_connectedComponentIn hy
  rw [ModelWithCorners.boundary_disjointUnion] at hy he
  have hx' : x ∈ I.boundary S := by simpa using hy
  exact ⟨x, hx', Sum.inr_injective.image_injective (he.trans (connectedComponentIn_inr hx'))⟩

/-- The rest of the cut surface is a copy of the surface, pushed away from the edge: a path joins
each point to its copy. -/
theorem joined (h : IsLeftCoaction φ β K e Δ) (x : S) : Joined x (K 1 x) := by
  obtain ⟨-, -, h0, hK, -⟩ := h
  refine ⟨⟨⟨fun t => K t x, ?_⟩, congr_fun h0 x, rfl⟩⟩
  exact (continuous_snd.comp hK.continuous).comp (Continuous.prodMk_left x)

end Edge

/-- The isotopy of the strip that pushes it into its right half. -/
private noncomputable def push (t : Icc (0 : ℝ) 1) (z : Icc (0 : ℝ) 1 × ℝ) :
    Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (((z.1 : ℝ) + t) / (1 + t)), z.2)

private theorem push_fst (t : Icc (0 : ℝ) 1) (z : Icc (0 : ℝ) 1 × ℝ) :
    ((push t z).1 : ℝ) = (z.1 + t) / (1 + t) := by
  have h1 := t.2.1
  have h2 := z.1.2
  have h3 : ((z.1 : ℝ) + t) / (1 + t) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [h2.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [h2.2])⟩
  simp [push, projIcc_of_mem zero_le_one h3]

private theorem isClosedEmbedding_push :
    Topology.IsClosedEmbedding fun p : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × ℝ) =>
      (p.1, push p.1 p.2) := by
  have h (t : Icc (0 : ℝ) 1) : (1 + t : ℝ) ≠ 0 := by linarith [t.2.1]
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun p : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × ℝ) =>
      (p.1, (projIcc 0 1 zero_le_one ((p.2.1 : ℝ) * (1 + p.1) - p.1), p.2.2))) ?_ ?_ ?_
  · rintro ⟨t, z⟩
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    simp only [push_fst]
    rw [div_mul_cancel₀ _ (h t), add_sub_cancel_right, projIcc_val]
  · fun_prop
  · refine continuous_fst.prodMk (Continuous.prodMk ?_ (by fun_prop))
    exact continuous_projIcc.comp (.div (by fun_prop) (by fun_prop) fun p => h p.1)

/-- Two halves of the strip: the splitting homomorphism, the identification of the skein algebra of
the disjoint union, and the comultiplication which they give. -/
private theorem exists_splitting (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (θ : StatedSkein Bigon.orientation R r →ₐ[R]
        StatedSkein (Bigon.orientation.sum Bigon.orientation) R r)
      (F : StatedSkein (Bigon.orientation.sum Bigon.orientation) R r →ₗ[R]
        StatedSkein Bigon.orientation R r ⊗[R] StatedSkein Bigon.orientation R r),
      (∀ θ', IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
        (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0})
        (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) θ' ↔ θ' = θ) ∧
      (∀ F' : StatedSkein (Bigon.orientation.sum Bigon.orientation) R r →ₗ[R]
          StatedSkein Bigon.orientation R r ⊗[R] StatedSkein Bigon.orientation R r,
        (∀ T T₁ T₂, IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
          F' (.mk _ R r T) = .mk _ R r T₁ ⊗ₜ .mk _ R r T₂) ↔ F' = F) ∧
      ∀ Δ : StatedSkein Bigon.orientation R r →ₐ[R]
          StatedSkein Bigon.orientation R r ⊗[R] StatedSkein Bigon.orientation R r,
        (∀ x, Δ x = F (θ x)) ↔ Bigon.IsComultiplication R r Δ := by
  have hpr : Sum.elim stripLeft stripRight =
      Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1) := by
    rw [Bigon.half_zero_eq_stripLeft, Bigon.half_one_eq_stripRight]
  obtain ⟨θ, hθ, hθ'⟩ := StripHalves.existsUnique_isSplittingHom R r
  obtain ⟨F, hF, hF'⟩ :=
    GluedModuleSanity.existsUnique_sumSplit Bigon.orientation Bigon.orientation R r
  rw [hpr] at hθ
  simp only [hpr] at hθ'
  have hco : Bigon.IsComultiplication R r ((AlgHom.ofLinearMap F (GluedModuleSanity.sumSplit_one hF)
      (GluedModuleSanity.sumSplit_mul hF)).comp θ) := by
    rw [Bigon.isComultiplication_iff]
    intro T hT
    have hT' : T.IsVerticallyTransverse
        (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1) ''
          (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})) := by
      rw [← hpr, image_image]
      exact stripLeft_image_line_one.symm ▸ hT
    have hfin : (IsSplittingHom.lifts
        (Sum.elim (Bigon.IsCoproduct.half 0) (Bigon.IsCoproduct.half 1)) T).Finite :=
      (StatedTangle.finite_setOf_fst_eq _).subset fun T₁ hT₁ => hT₁.1 ()
    change F (θ _) = _
    rw [hθ.2 T hT']
    refine (AddMonoidHom.map_finsum_mem _ F.toAddMonoidHom hfin).trans ?_
    refine IsTriangularDecomposition.finsum_lifts_sumElim Bigon.orientation
      Bigon.IsCoproduct.half T _ _ fun T₀ T₁ h1 h2 => ?_
    refine hF T₁ _ _ ⟨?_, fun l => ?_⟩ ⟨?_, fun l => ?_⟩
    · exact h1 ▸ ext fun z => (mk_inl_mem_union_image_iff z.1 z.2).symm
    · exact h2 l ▸ ext fun z => (mk_inl_mem_union_image_iff z.1 z.2).symm
    · exact h1 ▸ ext fun z => (mk_inr_mem_union_image_iff z.1 z.2).symm
    · exact h2 l ▸ ext fun z => (mk_inr_mem_union_image_iff z.1 z.2).symm
  refine ⟨θ, F, fun θ' => ⟨hθ' θ', fun h => h ▸ hθ⟩, fun F₁ => ⟨hF' F₁, fun h => h ▸ hF⟩,
    fun Δ => ⟨fun h => ?_, fun h x => ?_⟩⟩
  · convert hco
    exact AlgHom.ext h
  · exact Bigon.IsComultiplication.pair_bijective.injective
      (DFunLike.congr_fun ((Bigon.existsUnique_isCoproduct R r).unique h hco) x)

section Bigon

variable {R : Type*} [CommRing R] {r : Rˣ} {Δ : StatedSkein Bigon.orientation R r →ₐ[R]
  StatedSkein Bigon.orientation R r ⊗[R] StatedSkein Bigon.orientation R r}

/-- **The bigon.**  The comultiplication is the coaction of the left edge, for the cut along the
middle line. -/
theorem exists_isLeftCoaction (h : Bigon.IsComultiplication R r Δ) :
    ∃ K : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ,
      K 1 = Bigon.IsCoproduct.half 1 ∧
        IsLeftCoaction (.refl _ _ _) (Bigon.IsCoproduct.half 0) K {z | (z.1 : ℝ) = 0} Δ := by
  obtain ⟨θ, F, hθ, hF, hΔ⟩ := exists_splitting R r
  have hK : push 1 = Bigon.IsCoproduct.half 1 := by
    funext z
    norm_num [push, Bigon.IsCoproduct.half]
  refine ⟨push, hK, .id _, ?_, ?_, isClosedEmbedding_push, fun t => ?_, θ, F, ?_, (hF F).2 rfl,
    (hΔ Δ).2 h⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (w.1 : ℝ) = 0 at hw
      rw [mem_ofPred, Bigon.half_zero_fst, hw, zero_div]
    · intro hz
      rw [mem_ofPred] at hz
      refine ⟨z, hz, Prod.ext (Subtype.ext ?_) rfl⟩
      rw [Bigon.half_zero_fst, hz, zero_div]
  · exact funext fun z => Prod.ext (Subtype.ext (by simp [push_fst])) rfl
  · rintro z ⟨hz, hz0⟩
    rw [mem_boundary_strip_iff] at hz ⊢
    refine .inr ?_
    rw [push_fst, hz.resolve_left hz0, div_self (by linarith [t.2.1])]
  · rw [hK]
    exact (hθ θ).2 rfl

/-- A coaction of the left edge of the bigon, for the cut along the middle line, is the
comultiplication. -/
theorem isComultiplication_of_isLeftCoaction
    {K : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hK : K 1 = Bigon.IsCoproduct.half 1) (h : IsLeftCoaction (.refl _ _ _)
      (Bigon.IsCoproduct.half 0) K {z | (z.1 : ℝ) = 0} Δ) : Bigon.IsComultiplication R r Δ := by
  obtain ⟨θ, F, hθ, hF, hΔ⟩ := exists_splitting R r
  obtain ⟨-, -, -, -, -, θ', F', h1, h2, h3⟩ := h
  rw [hK] at h1
  obtain rfl := (hθ θ').1 h1
  obtain rfl := (hF F').1 h2
  exact (hΔ Δ).1 h3

/-- The coaction on parallel arcs of the bigon: the sum over the states on the cut. -/
theorem apply_arcs {K : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hK : K 1 = Bigon.IsCoproduct.half 1) (h : IsLeftCoaction (.refl _ _ _)
      (Bigon.IsCoproduct.half 0) K {z | (z.1 : ℝ) = 0} Δ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    Δ (Bigon.arcs R r η μ) = ∑ ν, Bigon.arcs R r η ν ⊗ₜ Bigon.arcs R r ν μ :=
  (isComultiplication_of_isLeftCoaction hK h).apply_arcs η μ

/-- The homomorphism `x ↦ x ⊗ 1` is not the coaction. -/
theorem not_isLeftCoaction_includeLeft
    {K : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hK : K 1 = Bigon.IsCoproduct.half 1) :
    ¬ IsLeftCoaction (b := Bigon.orientation) (o := Bigon.orientation) (r := F9.i) (.refl _ _ _)
      (Bigon.IsCoproduct.half 0) K {z | (z.1 : ℝ) = 0} Algebra.TensorProduct.includeLeft :=
  fun h => Bigon.not_isComultiplication_includeLeft_of_three F9.three_eq_zero F9.i_sq
    (isComultiplication_of_isLeftCoaction hK h)

end Bigon

end Published2.StatedSkein.CoactionSanity
