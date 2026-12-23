/-
Tests for the homotopy equivalence of a Gaussian elimination.
-/
import Canon.Published.Homology.EliminationEquiv
import Mathlib.CategoryTheory.Abelian.Basic

namespace Published.Homology.GaussianElimination

open CategoryTheory Limits

universe v u w

section General

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex V c} (S : GaussianElimination K)

/-- The homotopy equivalence to the smaller complex is the identity on `rest i`, vanishes on
`source i`, and is `-μ φ⁻¹` on `target i`. -/
theorem homotopyEquiv_hom_f {i j : ι} (h : c.Rel i j) :
    S.inclRest j ≫ S.homotopyEquiv.hom.f j = 𝟙 _ ∧
      S.inclSource j ≫ S.homotopyEquiv.hom.f j = 0 ∧
      S.phi i j ≫ S.inclTarget j ≫ S.homotopyEquiv.hom.f j = -S.mu i j := by
  suffices H : ∀ f : K.X j ⟶ S.rest j,
      f = S.projRest j - S.projTarget j ≫ S.phiInv i j ≫ S.mu i j →
      S.inclRest j ≫ f = 𝟙 _ ∧ S.inclSource j ≫ f = 0 ∧
        S.phi i j ≫ S.inclTarget j ≫ f = -S.mu i j from H _ (S.contraction_proj h)
  rintro f rfl
  have h1 := S.phi_phiInv i
  rw [c.next_eq' h] at h1
  exact ⟨by simp, by simp, by simp [reassoc_of% h1]⟩

/-- The homotopy equivalence from the smaller complex includes `rest i`, corrected by `-φ⁻¹ λ` in
`source i`. -/
theorem homotopyEquiv_inv_f {i j : ι} (h : c.Rel i j) :
    S.homotopyEquiv.inv.f i ≫ S.projRest i = 𝟙 _ ∧
      S.homotopyEquiv.inv.f i ≫ S.projTarget i = 0 ∧
      (S.homotopyEquiv.inv.f i ≫ S.projSource i) ≫ S.phi i j = -S.lam i j := by
  suffices H : ∀ f : S.rest i ⟶ K.X i,
      f = S.inclRest i - S.lam i j ≫ S.phiInv i j ≫ S.inclSource i →
      f ≫ S.projRest i = 𝟙 _ ∧ f ≫ S.projTarget i = 0 ∧
        (f ≫ S.projSource i) ≫ S.phi i j = -S.lam i j from H _ (S.contraction_incl h)
  rintro f rfl
  have h1 := S.phiInv_phi j
  rw [c.prev_eq' h] at h1
  exact ⟨by simp, by simp, by simp [h1]⟩

/-- The smaller complex is a strong deformation retract: the map to `K` followed by the map from `K`
is the identity, and the homotopy `h` has square zero, vanishes on the smaller complex and has its
values in the kernel of the map from `K`. -/
theorem homotopyEquiv_retract (i j k : ι) :
    S.homotopyEquiv.inv.f i ≫ S.homotopyEquiv.hom.f i = 𝟙 _ ∧
      S.homotopyEquiv.inv.f i ≫ S.homotopyEquiv.homotopyHomInvId.hom i j = 0 ∧
      S.homotopyEquiv.homotopyHomInvId.hom i j ≫ S.homotopyEquiv.hom.f j = 0 ∧
      S.homotopyEquiv.homotopyHomInvId.hom i j ≫ S.homotopyEquiv.homotopyHomInvId.hom j k = 0 :=
  ⟨S.contraction.incl_proj i, (Preadditive.comp_neg _ _).trans (neg_eq_zero.2
    (S.contraction.incl_htpy i j)), (Preadditive.neg_comp _ _).trans (neg_eq_zero.2
    (S.contraction.htpy_proj i j)), by simp [homotopyEquiv]⟩

/-- If nothing remains, the complex is contractible. -/
theorem nonempty_homotopy_zero (h : ∀ i, IsZero (S.rest i)) : Nonempty (Homotopy (𝟙 K) 0) := by
  refine ⟨S.homotopyEquiv.homotopyHomInvId.symm.trans (.ofEq ?_)⟩
  ext i
  exact (congrArg (· ≫ _) ((h i).eq_of_tgt (S.homotopyEquiv.hom.f i) 0)).trans zero_comp

/-- In an abelian category a Gaussian elimination does not change the homology. -/
theorem nonempty_homology_iso {A : Type u} [Category.{v} A] [Abelian A]
    {L : HomologicalComplex A c} (T : GaussianElimination L) (i : ι) :
    Nonempty (L.homology i ≅ T.reducedComplex.homology i) :=
  ⟨T.homotopyEquiv.toHomologyIso i⟩

end General

end Published.Homology.GaussianElimination
