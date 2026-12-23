import Canon.Published3.Surface.SymplecticFreeBasis
import Canon.Lemmas.HomologyCylinder.HoledTorusExample
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Lemmas.HomologyCylinder.SymplecticBoundaryBasis
import Canon.LinearAlgebra.SymplecticGroup.Similitude

/-!
# Tests for free bases that correspond to symplectic bases

Every surface has such a basis, also the torus with a hole, where the loops meet once, from `x` to
`y`.  Exchanging the two halves of such a basis spoils it, and the classes of the generators are a
symplectic basis in the sense of linear algebra.
-/

namespace Published3.SymplecticFreeBasisSanity

open AlgebraicTopology

variable {g : ℕ} {S : Surface.OneBoundary g}
  {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
  {b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint)}

/-- The intersection numbers of the generators. -/
theorem apply_eq (hω : S.IsIntersectionForm ω) (h : IsSymplecticFreeBasis S b)
    (i j : Fin g ⊕ Fin g) :
    ω (S.homologyClass (b i)) (S.homologyClass (b j)) = -Matrix.J (Fin g) ℤ i j := by
  obtain ⟨ω', hω', h⟩ := h
  rw [← hω.eq hω', h]

theorem J_swap (i j : Fin g ⊕ Fin g) :
    Matrix.J (Fin g) ℤ i.swap j.swap = -Matrix.J (Fin g) ℤ i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J]

/-- **Every surface has such a basis.** -/
theorem exists_isSymplecticFreeBasis (S : Surface.OneBoundary g) :
    ∃ b, IsSymplecticFreeBasis S b := by
  obtain ⟨ω, b, e, ε, -, hω, hb, -, -⟩ := S.exists_isSymplecticBasis
  have hval : ∀ i j, ω (S.homologyClass (b.reindex e.symm i))
      (S.homologyClass (b.reindex e.symm j)) = -(ε * Matrix.J (Fin g) ℤ i j) := by
    rintro (i | i) (j | j)
    · simpa [Matrix.J] using hb.inl_inl i j
    · simpa [Matrix.J, Matrix.one_apply] using hb.inl_inr i j
    · simpa [Matrix.J, Matrix.one_apply, apply_ite Neg.neg] using hb.inr_inl i j
    · simpa [Matrix.J] using hb.inr_inr i j
  rcases mul_self_eq_one_iff.1 hb.sign_mul_self with rfl | rfl
  · exact ⟨b.reindex e.symm, ω, hω, fun i j => by rw [hval, one_mul]⟩
  · refine ⟨(b.reindex e.symm).reindex (Equiv.sumComm _ _), ω, hω, fun i j => ?_⟩
    have h := hval i.swap j.swap
    rw [J_swap, neg_one_mul, neg_neg] at h
    rw [← h]
    simp

/-- On a torus with a hole some two loops that generate freely meet once, from `x` to `y`. -/
theorem exists_torus : ∃ (S : Surface.OneBoundary 1)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (b : FreeGroupBasis (Fin 1 ⊕ Fin 1) (FundamentalGroup S.carrier S.basepoint)),
    S.IsIntersectionForm ω ∧ IsSymplecticFreeBasis S b ∧
      ω (S.homologyClass (b (.inl 0))) (S.homologyClass (b (.inr 0))) = 1 := by
  obtain ⟨S, -⟩ := HomologyCylinder.HoledTorus.exists_oneBoundary
  obtain ⟨b, hb⟩ := exists_isSymplecticFreeBasis S
  obtain ⟨ω, hω, h⟩ := id hb
  exact ⟨S, ω, b, hω, hb, by simpa [Matrix.J] using h (.inl 0) (.inr 0)⟩

/-- When the `x_i` and the `y_i` change places, the basis is not symplectic any more. -/
theorem not_isSymplecticFreeBasis_swap (hg : 1 ≤ g) (h : IsSymplecticFreeBasis S b) :
    ¬ IsSymplecticFreeBasis S (b.reindex (Equiv.sumComm _ _)) := by
  rintro ⟨ω, hω, h'⟩
  have h1 := h' (.inr ⟨0, hg⟩) (.inl ⟨0, hg⟩)
  have h2 := apply_eq hω h (.inl ⟨0, hg⟩) (.inr ⟨0, hg⟩)
  simp [Matrix.J] at h1 h2
  omega

/-- The classes of the generators are a basis of the homology. -/
theorem exists_basis (b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint)) :
    ∃ c : Module.Basis (Fin g ⊕ Fin g) ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
      ∀ i, c i = S.homologyClass (b i) := by
  refine ⟨.ofRepr (LinearEquiv.ofBijective (S.basisClass b)
    (Surface.OneBoundary.basisClass_bijective b)).symm, fun i => ?_⟩
  exact Surface.OneBoundary.basisClass_single b i

/-- **In linear algebra**: the condition says that the basis of the classes is symplectic for the
intersection form. -/
theorem isSymplecticFreeBasis_iff (hω : S.IsIntersectionForm ω)
    {c : Module.Basis (Fin g ⊕ Fin g) ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hc : ∀ i, c i = S.homologyClass (b i)) :
    IsSymplecticFreeBasis S b ↔ ω.IsSymplecticBasis c := by
  have h : ∀ i j, -Matrix.J (Fin g) ℤ i j =
      (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j := by
    rintro (i | i) (j | j) <;> simp [Matrix.J]
  constructor
  · exact fun hb i j => by rw [← h i j, hc, hc, apply_eq hω hb]
  · exact fun hb => ⟨ω, hω, fun i j => by rw [h, ← hc, ← hc, hb i j]⟩

end Published3.SymplecticFreeBasisSanity
