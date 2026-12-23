import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Skein algebras that are polynomial algebras

When every nontrivial simple closed curve of a surface is isotopic to one of the curves of a
family, any numbers of copies of these curves occur in a simple diagram and diagrams give a basis
of the skein algebra, the skein algebra is the polynomial algebra on the family.
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single mapDomain)

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- When every nontrivial curve is isotopic to a member of a family, the exponent of a diagram
lives on that family. -/
lemma SimpleDiagram.exponent_mem_range_mapDomain {ι : Type*} (c : ι → SimpleClosedCurve I F)
    (hcurves : ∀ γ : SimpleClosedCurve I F, ¬γ.BoundsDisc → ∃ i, γ.IsIsotopic (c i))
    (D : SimpleDiagram I F) :
    D.exponent ∈ Set.range (mapDomain (M := ℕ) fun i =>
      (Quot.mk _ (c i) : SimpleClosedCurve.IsotopyClass I F)) := by
  choose f hf using fun k => hcurves (D.component k) (D.not_boundsDisc k)
  refine ⟨∑ k, single (f k) 1, ?_⟩
  rw [Finsupp.mapDomain_finsetSum, exponent]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.mapDomain_single, Quot.sound (hf k)]

/-- The skein algebra is the polynomial algebra on a complete family of non-isotopic curves all
whose multiples occur in diagrams, if the flat lifts of multicurves give a basis. -/
theorem SkeinAlgebra.exists_mvPolynomial_algEquiv (o : ManifoldOrientation I F) (R : Type*)
    [CommRing R] (A : Rˣ) {ι : Type*} (c : ι → SimpleClosedCurve I F)
    (hc : Function.Injective fun i => (Quot.mk _ (c i) : SimpleClosedCurve.IsotopyClass I F))
    (hcurves : ∀ γ : SimpleClosedCurve I F, ¬γ.BoundsDisc → ∃ i, γ.IsIsotopic (c i))
    (hdiag : ∀ n : ι →₀ ℕ,
      mapDomain (fun i => (Quot.mk _ (c i) : SimpleClosedCurve.IsotopyClass I F)) n ∈
        Set.range SimpleDiagram.exponent)
    (hspan : Submodule.span R (Set.range fun D : SimpleDiagram I F =>
      SkeinAlgebra.mk o R A D.flatLift) = ⊤)
    (hind : LinearIndependent R fun q : Multicurve I F =>
      SkeinAlgebra.mk o R A (Quot.out q).flatLift) :
    ∃ e : MvPolynomial ι R ≃ₐ[R] SkeinAlgebra o R A,
      ∀ i, e (MvPolynomial.X i) = SkeinAlgebra.mk o R A (c i).flatLift := by
  set q := fun i => (Quot.mk _ (c i) : SimpleClosedCurve.IsotopyClass I F) with hq
  let f : (ι →₀ ℕ) → Set.range (SimpleDiagram.exponent (I := I) (F := F)) := fun n =>
    ⟨mapDomain q n, hdiag n⟩
  have hf : Function.Injective f := fun n n' h =>
    Finsupp.mapDomain_injective hc (congrArg Subtype.val h)
  have hli : LinearIndependent R fun n => monomial o R A (mapDomain q n) :=
    ((linearIndepOn_monomial o R A hind).comp f hf :)
  have hspan' : ⊤ ≤ Submodule.span R (Set.range fun n => monomial o R A (mapDomain q n)) := by
    rw [← span_monomial o R A hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := D.exponent_mem_range_mapDomain c hcurves
    exact ⟨n, congrArg (monomial o R A) hn⟩
  let b := Module.Basis.mk hli hspan'
  let e := (MvPolynomial.basisMonomials ι R).equiv b (Equiv.refl _)
  have he : ∀ n, e (MvPolynomial.monomial n 1) = monomial o R A (mapDomain q n) := fun n => by
    have h := (MvPolynomial.basisMonomials ι R).equiv_apply n b (Equiv.refl _)
    rw [MvPolynomial.coe_basisMonomials] at h
    exact h.trans (by simp [b])
  have hone : e 1 = 1 := by
    rw [show (1 : MvPolynomial ι R) = MvPolynomial.monomial 0 1 from rfl, he, Finsupp.mapDomain_zero, monomial_zero]
  have hmul : ∀ x y, e (x * y) = e x * e y := by
    intro x y
    induction x using MvPolynomial.induction_on' with
    | add p p' hp hp' => simp [add_mul, hp, hp']
    | monomial m r =>
      induction y using MvPolynomial.induction_on' with
      | add p p' hp hp' => simp [mul_add, hp, hp']
      | monomial n s =>
        have hsmul : ∀ (k : ι →₀ ℕ) (t : R),
            MvPolynomial.monomial k t = t • MvPolynomial.monomial k (1 : R) := fun k t => by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [MvPolynomial.monomial_mul, hsmul m r, hsmul n s, hsmul _ (r * s)]
        simp only [map_smul, he, smul_mul_smul_comm, Finsupp.mapDomain_add]
        rw [monomial_add o R A (by rw [← Finsupp.mapDomain_add]; exact hdiag _)]
  refine ⟨AlgEquiv.ofLinearEquiv e hone hmul, fun i => ?_⟩
  show e (MvPolynomial.X i) = _
  rw [MvPolynomial.X, he, Finsupp.mapDomain_single]
  exact monomial_single o R A (c i)

end Canon

end
