/-
The class of Meyer's signature cocycle: proof.
-/
import Canon.Surface.MeyerCocycle.Proofs.ChainValue
import Canon.Surface.MeyerCocycle.Statements
import Canon.Surface.Wajnryb.Proofs.UniversalTwists

/-!
# The class of Meyer's signature cocycle

In genus three or more the second cohomology of the mapping class group is infinite cyclic and the
class of Meyer's cocycle is four times a generator, up to sign.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology
open scoped Matrix

namespace Surface

open Wajnryb in
/-- In genus three or more, and in any symplectic basis, Meyer's function is a cocycle whose class
is four times a generator, up to sign, of an infinite cyclic group. -/
theorem ClosedOriented.exists_generator_meyerCocycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S))} (hb : IsSymplecticBasis Sg.orientation b) :
    ∃ h : HomeoMod.homologySignature Sg.orientation b ∈
        groupCohomology.cocycles₂ (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
      ∃ u : groupCohomology.H2 (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
        (∀ y, ∃ n : ℤ, y = n • u) ∧ (∀ n : ℤ, n • u = 0 → n = 0) ∧
          (groupCohomology.H2π _ ⟨_, h⟩ = (4 : ℤ) • u ∨
            groupCohomology.H2π _ ⟨_, h⟩ = -((4 : ℤ) • u)) := by
  obtain ⟨c, d, N, T, hc, hN, hT⟩ := Sg.exists_twistConfiguration hg
  have R := (Sg.twists_universal hg hc hN hT).1
  have h := meyerCocycle_mem_cocycles₂ (Sg.toMatrix_homologyAction_mem_symplecticGroup hb)
  refine (chainValue_meyerCocycle Sg hg hc hN hT hb R h).elim fun s hs => ?_
  refine (Sg.exists_generator_H2_of_chainValue hc hN hT R (RingEquiv.refl ℤ) hg ⟨_, h⟩
    (m := 4 * s) (by rcases hs.1 with e | e <;> omega) hs.2).elim fun u hu => ?_
  refine ⟨h, u, hu.1, hu.2.1, ?_⟩
  refine hs.1.imp (fun e => ?_) (fun e => ?_)
  · rw [hu.2.2, e, mul_one]
  · rw [hu.2.2, e, mul_neg, mul_one]
    exact neg_zsmul u 4

open Matrix in
/-- Meyer's form of two real symplectic matrices is symmetric on its space. -/
theorem meyerForm_symm {g : ℕ} (A B : Matrix.symplecticGroup (Fin g) ℝ)
    (x₁ y₁ x₂ y₂ : Fin g ⊕ Fin g → ℝ)
    (h₁ : ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₁ + (B.1 - 1) *ᵥ y₁ = 0)
    (h₂ : ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₂ + (B.1 - 1) *ᵥ y₂ = 0) :
    (x₁ + y₁) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₂) =
      (x₂ + y₂) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₁) := by
  set N := -Matrix.J (Fin g) ℝ with hN
  have hanti : ∀ u v, u ⬝ᵥ N *ᵥ v = -(v ⬝ᵥ N *ᵥ u) := fun u v => by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hN, transpose_neg, J_transpose,
      neg_neg, neg_mulVec, dotProduct_neg, neg_neg]
  have hpres : ∀ M : Matrix.symplecticGroup (Fin g) ℝ, ∀ u v,
      (M.1 *ᵥ u) ⬝ᵥ N *ᵥ (M.1 *ᵥ v) = u ⬝ᵥ N *ᵥ v := fun M u v => by
    rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
      hN, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 M.2]
  simp only [sub_mulVec, one_mulVec] at h₁ h₂ ⊢
  have e₁ : (A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 *ᵥ x₁ = x₁ + y₁ - B.1 *ᵥ y₁ := by
    linear_combination (norm := abel) h₁
  have e₂ : (A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 *ᵥ x₂ = x₂ + y₂ - B.1 *ᵥ y₂ := by
    linear_combination (norm := abel) h₂
  have hA := hpres A⁻¹ x₁ x₂
  rw [e₁, e₂] at hA
  have hB := hpres B y₁ y₂
  simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at hA hB ⊢
  linarith [hanti x₂ y₂, hanti x₂ (B.1 *ᵥ y₁), hanti y₂ y₁, hanti y₂ (B.1 *ᵥ y₁),
    hanti x₂ y₁, hanti y₂ x₁]

/-- **Meyer's signature class.**

Route: Harer's theorem that the second cohomology is infinite cyclic is
`ClosedOriented.exists_generator_H2_of_chainValue`, and Meyer's computation is
`Wajnryb.chainValue_meyerCocycle`. That his function is a cocycle, for him the additivity of the
signature, is `Surface.meyerCocycle_mem_cocycles₂`, from the cocycle identity of the Maslov index.
Departures: instead of Harer's complexes of curves, Wajnryb's presentation
(`ClosedOriented.twists_universal`) shows that a two-cocycle is determined up to coboundaries by its
chain value, and that the class of value one exists once one cocycle has a non-zero value; instead
of signatures of surface bundles, the value of Meyer's cocycle is computed on the transvections of a
chain. -/
theorem meyerCocycle_class_proved {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    Nonempty (groupCohomology.H2
        (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ) ≃+ ℤ) ∧
    (∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S)), IsSymplecticBasis Sg.orientation b) ∧
    (∀ A B : Matrix.symplecticGroup (Fin g) ℝ, ∀ x₁ y₁ x₂ y₂ : Fin g ⊕ Fin g → ℝ,
      ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₁ + (B.1 - 1) *ᵥ y₁ = 0 →
      ((A⁻¹ : Matrix.symplecticGroup (Fin g) ℝ).1 - 1) *ᵥ x₂ + (B.1 - 1) *ᵥ y₂ = 0 →
        (x₁ + y₁) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₂) =
          (x₂ + y₂) ⬝ᵥ (-Matrix.J (Fin g) ℝ) *ᵥ ((1 - B.1) *ᵥ y₁)) ∧
    ∀ b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S)), IsSymplecticBasis Sg.orientation b →
      (∀ φ : HomeoMod Sg.orientation (∅ : Set S),
        LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation φ) ∈
          Matrix.symplecticGroup (Fin g) ℤ) ∧
      ∃ hρ : ∀ φ : HomeoMod Sg.orientation (∅ : Set S),
          (LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation φ)).map
              (Int.cast : ℤ → ℝ) ∈ Matrix.symplecticGroup (Fin g) ℝ,
      ∃ h : (fun p => Matrix.meyerSignature ⟨_, hρ p.1⟩ ⟨_, hρ p.2⟩) ∈
          groupCohomology.cocycles₂ (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
        ∃ u : groupCohomology.H2 (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
          Submodule.span ℤ {u} = ⊤ ∧
            (groupCohomology.H2π _ ⟨_, h⟩ = (4 : ℤ) • u ∨
              groupCohomology.H2π _ ⟨_, h⟩ = -((4 : ℤ) • u)) := by
  obtain ⟨b₀, hb₀⟩ := Sg.exists_isSymplecticBasis
  refine (Sg.exists_generator_meyerCocycle hg hb₀).elim fun _ h₀ => h₀.elim fun u hu => ?_
  refine ⟨⟨(AddEquiv.ofBijective (zmultiplesHom _ u) ⟨?_, ?_⟩).symm⟩, ⟨b₀, hb₀⟩,
    meyerForm_symm, fun b hb =>
    ⟨Sg.toMatrix_homologyAction_mem_symplecticGroup hb, fun φ =>
      realHomologyMatrix_mem_symplecticGroup (Sg.toMatrix_homologyAction_mem_symplecticGroup hb) φ,
      ?_⟩⟩
  · exact (injective_iff_map_eq_zero _).2 hu.2.1
  · exact fun y => (hu.1 y).imp fun n hn => hn.symm
  · have e : (fun p : HomeoMod Sg.orientation (∅ : Set S) × HomeoMod Sg.orientation (∅ : Set S) =>
        Matrix.meyerSignature (l := Fin g)
          ⟨(LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation p.1)).map (Int.cast : ℤ →
              ℝ),
            realHomologyMatrix_mem_symplecticGroup
              (Sg.toMatrix_homologyAction_mem_symplecticGroup hb) p.1⟩
          ⟨(LinearMap.toMatrix b b (HomeoMod.homologyAction Sg.orientation p.2)).map (Int.cast : ℤ →
              ℝ),
            realHomologyMatrix_mem_symplecticGroup
              (Sg.toMatrix_homologyAction_mem_symplecticGroup hb) p.2⟩) =
        HomeoMod.homologySignature Sg.orientation b :=
      funext fun p => by
        rw [HomeoMod.homologySignature, dif_pos ⟨realHomologyMatrix_mem_symplecticGroup
          (Sg.toMatrix_homologyAction_mem_symplecticGroup hb) p.1,
          realHomologyMatrix_mem_symplecticGroup
            (Sg.toMatrix_homologyAction_mem_symplecticGroup hb) p.2⟩]
        rfl
    suffices key : ∀ f : HomeoMod Sg.orientation (∅ : Set S) × HomeoMod Sg.orientation
        (∅ : Set S) → ℤ, f = HomeoMod.homologySignature Sg.orientation b →
        ∃ h : f ∈ groupCohomology.cocycles₂
            (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
          ∃ u : groupCohomology.H2 (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
            Submodule.span ℤ {u} = ⊤ ∧
              (groupCohomology.H2π _ ⟨_, h⟩ = (4 : ℤ) • u ∨
                groupCohomology.H2π _ ⟨_, h⟩ = -((4 : ℤ) • u)) from key _ e
    intro f hf
    subst hf
    refine (Sg.exists_generator_meyerCocycle hg hb).elim fun h₁ h₂ => h₂.elim fun v hv => ?_
    refine ⟨h₁, v, ?_⟩
    exact ⟨eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2
      ((hv.1 y).imp fun n hn => (int_smul_eq_zsmul _ n v).trans hn.symm), hv.2.2⟩

end Surface
