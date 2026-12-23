/-
Tests of the gluing of two bigons to a bigon.
-/
import Canon.Published2.BigonCut
import Canon.Skein.Splitting.Witnesses.StripHalves

/-!
# Tests of the gluing of two bigons

The projection has the coordinates one expects (`gluing_inl`, `gluing_inr`), identifies exactly the
points of equal height on the two glued edges (`gluing_eq_iff`), and is a gluing of two boundary
edges in the sense of `Surface.IsEdgeGluing` (`isEdgeGluing`).  Cutting along the middle arc has
exactly one splitting homomorphism (`existsUnique_isSplittingHom`), and this is the coproduct of
the stated skein algebra of the bigon (`exists_isCoproduct`).
-/

namespace Published2.BigonCut.Sanity

open scoped TensorProduct
open Set

/-- The first copy of the bigon is compressed onto the left half. -/
theorem gluing_inl (p : Icc (0 : ℝ) 1 × ℝ) :
    ((gluing (Sum.inl p)).1 : ℝ) = (p.1 : ℝ) / 2 ∧ (gluing (Sum.inl p)).2 = p.2 := by
  refine ⟨?_, rfl⟩
  have h : ((p.1 : ℝ) + ((0 : Fin 2) : ℕ)) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> simp <;> linarith [p.1.2.1, p.1.2.2]
  simp only [gluing, Sum.elim_inl, Skein.Bigon.IsCoproduct.half, projIcc_of_mem zero_le_one h]
  simp

/-- The second copy of the bigon is compressed onto the right half. -/
theorem gluing_inr (p : Icc (0 : ℝ) 1 × ℝ) :
    ((gluing (Sum.inr p)).1 : ℝ) = ((p.1 : ℝ) + 1) / 2 ∧ (gluing (Sum.inr p)).2 = p.2 := by
  refine ⟨?_, rfl⟩
  have h : ((p.1 : ℝ) + ((1 : Fin 2) : ℕ)) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> simp <;> linarith [p.1.2.1, p.1.2.2]
  simp only [gluing, Sum.elim_inr, Skein.Bigon.IsCoproduct.half, projIcc_of_mem zero_le_one h]
  simp

/-- A point of the first copy and a point of the second copy are identified exactly if they lie at
the same height, the first one on the right edge and the second one on the left edge. -/
theorem gluing_eq_iff (p q : Icc (0 : ℝ) 1 × ℝ) :
    gluing (Sum.inl p) = gluing (Sum.inr q) ↔ (p.1 : ℝ) = 1 ∧ (q.1 : ℝ) = 0 ∧ p.2 = q.2 := by
  rw [Prod.ext_iff, Subtype.ext_iff, (gluing_inl p).1, (gluing_inr q).1, (gluing_inl p).2,
    (gluing_inr q).2]
  have := p.1.2.2
  have := q.1.2.1
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨by linarith, by linarith, h'⟩
  · rintro ⟨h, h', h''⟩
    exact ⟨by rw [h, h']; norm_num, h''⟩

/-- The glued edges cover the middle line of the bigon. -/
theorem gluing_image_edge :
    gluing '' (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) =
      {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1 / 2} := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, (gluing_inl p).1, show (p.1 : ℝ) = 1 from hp]
  · intro hz
    refine ⟨_, ⟨(1, z.2), rfl, rfl⟩, Prod.ext (Subtype.ext ?_) (gluing_inl _).2⟩
    rw [(gluing_inl _).1, show (z.1 : ℝ) = 1 / 2 from hz]
    rfl

private theorem gluing_eq : gluing = Sum.elim Skein.stripLeft Skein.stripRight := by
  rw [gluing, Skein.Bigon.half_zero_eq_stripLeft, Skein.Bigon.half_one_eq_stripRight]

/-- The projection is a gluing of boundary edges: the right edge of the first bigon is glued to the
left edge of the second one, compatibly with the orientations. -/
theorem isEdgeGluing :
    Surface.IsEdgeGluing (Skein.Bigon.orientation.sum Skein.Bigon.orientation)
      Skein.Bigon.orientation (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) gluing := by
  rw [gluing_eq]
  exact Skein.StripHalves.isEdgeGluing

/-- The cut of the bigon along its middle line has exactly one splitting homomorphism. -/
theorem existsUnique_isSplittingHom (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! θ : Skein.StatedSkein Skein.Bigon.orientation R r →ₐ[R]
        Skein.StatedSkein (Skein.Bigon.orientation.sum Skein.Bigon.orientation) R r,
      Skein.IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
        (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) gluing θ := by
  rw [gluing_eq]
  exact Skein.StripHalves.existsUnique_isSplittingHom R r

/-- The splitting homomorphism of the cut is the coproduct of the stated skein algebra of the bigon,
once the stated skein module of two bigons is identified with the tensor square. -/
theorem exists_isCoproduct {R : Type*} [CommRing R] {r : Rˣ}
    {θ : Skein.StatedSkein Skein.Bigon.orientation R r →ₐ[R]
      Skein.StatedSkein (Skein.Bigon.orientation.sum Skein.Bigon.orientation) R r}
    (h : Skein.IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) gluing θ) :
    ∃ (Δ : Skein.StatedSkein Skein.Bigon.orientation R r →ₐ[R]
        ⨂[R] _ : Fin 2, Skein.StatedSkein Skein.Bigon.orientation R r)
      (g : Skein.StatedSkein (Skein.Bigon.orientation.sum Skein.Bigon.orientation) R r →ₗ[R]
        ⨂[R] _ : Fin 2, Skein.StatedSkein Skein.Bigon.orientation R r),
      Skein.Bigon.IsCoproduct R r Δ ∧ (∀ x, Δ x = g (θ x)) ∧
        ∀ (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ),
          g (Skein.StatedSkein.mk (Skein.Bigon.orientation.sum Skein.Bigon.orientation) R r
              (Skein.sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁)) =
            PiTensorProduct.tprod R
              ![Skein.StatedSkein.mk Skein.Bigon.orientation R r
                  (Skein.stripTangle a₀ a₁ w hw ε₀ ε₁),
                Skein.StatedSkein.mk Skein.Bigon.orientation R r
                  (Skein.stripTangle b₀ b₁ w hw δ₀ δ₁)] := by
  rw [gluing_eq] at h
  exact Skein.StripHalves.exists_isCoproduct_of_isSplittingHom h

end Published2.BigonCut.Sanity
