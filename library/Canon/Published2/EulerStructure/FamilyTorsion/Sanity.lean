/-
Tests for the torsion of a fundamental family of cells.
-/
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.Links2.EulerStructure.FamilyTorsion
import Canon.Published2.EulerStructure.FamilyTorsion

/-!
# Tests for torsions of fundamental families

* The torsion of a fundamental family is that of the Euler structure that it represents. So it has
  exactly one value, when the Euler characteristic is zero.
* It changes its sign with the homology orientation. If the lift of a vertex is translated by a
  class `g` of `H₁(X)`, then it is multiplied by `φ(g)`.
* On the circle, the torsion of the family of the vertex `a` and the edge `[b, b + 1]` of the line
  is `- 2 ^ (a - b)`, if `φ` sends the generator of `H₁(S¹)` to `2`.
-/

namespace Published2.EulerStructure.FamilyTorsionSanity

open AlgebraicTopology Topology Topology.CWComplex

universe u v

section General

variable {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)] [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)} {F : Type v} [Field F]
  (hp : IsMaximalAbelianCovering p)
  (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
  (f : FundamentalFamily p) (ω : HomologyOrientation X)

/-- The torsion of an Euler structure is that of the fundamental families that represent it. -/
theorem isEulerTorsion_iff {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e) (t : F) :
    IsEulerTorsion φ e ω t ↔ IsFamilyTorsion hp φ f ω t :=
  (isFamilyTorsion_iff hp φ hf ω t).symm

/-- The torsion of a fundamental family has exactly one value. -/
theorem existsUnique_isFamilyTorsion
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    ∃! t, IsFamilyTorsion hp φ f ω t := by
  have := hp.2.1
  obtain ⟨e, he⟩ := IsEulerTorsion.exists_isFamilyOf hχ f
  simp only [isFamilyTorsion_iff hp φ he]
  exact IsEulerTorsion.existsUnique_of_isMaximalAbelianCovering hp φ e ω

/-- The torsion changes its sign with the homology orientation. -/
theorem isFamilyTorsion_neg_iff
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0) (t : F) :
    IsFamilyTorsion hp φ f (-ω) t ↔ IsFamilyTorsion hp φ f ω (-t) := by
  have := hp.2.1
  obtain ⟨e, he⟩ := IsEulerTorsion.exists_isFamilyOf hχ f
  rw [isFamilyTorsion_iff hp φ he, isFamilyTorsion_iff hp φ he, IsEulerTorsion.neg_iff]

/-- If the lift of one cell, of dimension `n`, is translated by a class `g` of `H₁(X)`, then the
torsion is multiplied by `φ(g)` for even `n`, and by `φ(-g)` for odd `n`. -/
theorem isFamilyTorsion_translate
    (hχ : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0)
    {f' : FundamentalFamily p} (n : ℕ) (i : cell (Set.univ : Set X) n)
    (g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (h : ∀ x, f'.lift n i x = g +ᵥ f.lift n i x)
    (h' : ∀ m j, (⟨m, j⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨n, i⟩ → f'.lift m j = f.lift m j)
    {t : F} (ht : IsFamilyTorsion hp φ f ω t) :
    IsFamilyTorsion hp φ f' ω
      (φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd ((-1 : ℤ) ^ n • g))) * t) := by
  have := hp.2.1
  obtain ⟨e, he⟩ := IsEulerTorsion.exists_isFamilyOf hχ f
  rw [isFamilyTorsion_iff hp φ he] at ht
  rw [isFamilyTorsion_iff hp φ (IsEulerTorsion.IsFamilyOf.vadd_cell hp he n i g h h')]
  exact ht.vadd _

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex
  UnitAddCircle.homologyAddAction

/-- The torsion of the family of the vertex `a` and the edge `[b, b + 1]` of the line over the
circle, if the ring homomorphism sends the generator of `H₁(S¹)` to `2`, and the homology
orientation is that of the class of a point and the fundamental class. -/
theorem isFamilyTorsion_circle_iff
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* ℚ)
    (hφ : φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) = 2)
    (ω : HomologyOrientation UnitAddCircle)
    (h : ∀ n, Module.Basis (Fin (cellCount n)) ℝ
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of UnitAddCircle)))
    (h0 : ∀ j, h 0 j = pointClass ℝ (0 : UnitAddCircle)) (h1 : ∀ j, h 1 j = fundamentalClass ℝ)
    (hω : ω.IsPositive h) (a b : ℤ) (t : ℚ) :
    IsFamilyTorsion isMaximalAbelianCovering_coeMap φ (fundamentalFamily a b) ω t ↔
      t = -2 ^ (a - b) := by
  obtain ⟨e, he⟩ := IsEulerTorsion.exists_isFamilyOf (p := coeMap) (by
    rw [signedCellSum_eq]
    simp) (fundamentalFamily a b)
  rw [isFamilyTorsion_iff _ φ he, UnitAddCircle.isEulerTorsion_iff φ a b he h h0 h1 hω, hφ]
  norm_num

end Circle

end Published2.EulerStructure.FamilyTorsionSanity
