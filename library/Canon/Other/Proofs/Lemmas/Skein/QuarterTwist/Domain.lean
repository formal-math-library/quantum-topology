import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.GradedThreading
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.LeadingTerms
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Exists
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Grading

/-!
# Domains by the quarter twist and threading

A Chebyshev–Frobenius homomorphism commutes with the winding automorphisms on the elements that
they fix, as the Chebyshev polynomial of degree `N` has the parity of `N`. So, with leading-term
data of one shape at `A`, at `B = i A` and at `ζ`, a commutative domain at `A` makes the skein
algebra at `ζ` a domain through the quarter twist and a Chebyshev–Frobenius homomorphism from `B`.
-/

noncomputable section

open Canon.ChordCalculus Module Polynomial
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- The Chebyshev polynomial `C` of degree `n` has the parity of `n`. -/
lemma chebyshevC_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (Chebyshev.C R n).comp (-X) = (-1 : R[X]) ^ n * Chebyshev.C R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₁ ih₂ =>
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.C_add_two, sub_comp,
      mul_comp, X_comp, ih₁, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, ih₂]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- A Chebyshev–Frobenius homomorphism sends elements fixed by a winding automorphism to elements
fixed by it. -/
theorem IsChebyshevThreading.windingEquiv_apply_eq (hE : finrank ℝ E = 2) {k : Type*} [CommRing k]
    {ε ζ : kˣ} {N : ℕ} {Ch : SkeinAlgebra o k ε →ₐ[k] SkeinAlgebra o k ζ}
    (hCh : IsChebyshevThreading N Ch) {p : F → Circle}
    (hp : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (p x : ℂ)) {x : SkeinAlgebra o k ε}
    (hx : SkeinAlgebra.windingEquiv hp o k ε x = x) :
    SkeinAlgebra.windingEquiv hp o k ζ (Ch x) = Ch x := by
  have hgen : ∀ γ : SimpleClosedCurve I F,
      SkeinAlgebra.windingEquiv hp o k ζ (Ch (γ.skein o k ε)) =
        (((γ.flatLift (I := I)).windingSign (fun y => p y.1) : ℤ) : k) ^ N •
          Ch (γ.skein o k ε) := by
    intro γ
    rw [hCh γ, ← aeval_algHom_apply, SimpleClosedCurve.skein, SkeinAlgebra.windingEquiv_mk]
    rcases Int.units_eq_one_or (γ.flatLift.windingSign fun y => p y.1) with h | h <;> rw [h]
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      rw [← aeval_X (R := k) (SkeinAlgebra.mk o k ζ γ.flatLift), ← map_neg, ← aeval_comp,
        chebyshevC_comp_neg_X, map_mul, map_pow, map_neg, map_one, aeval_X,
        Algebra.smul_def, map_pow, map_neg, map_one]
  have hadj := SkeinAlgebra.adjoin_simpleClosedCurve_eq_top o k ε hE (I := I)
  rcases Nat.even_or_odd N with hN | hN
  · have h : ((SkeinAlgebra.windingEquiv hp o k ζ).toAlgHom.comp Ch) = Ch := by
      refine AlgHom.ext_of_adjoin_eq_top hadj ?_
      rintro _ ⟨γ, rfl⟩
      refine (hgen γ).trans ?_
      rcases Int.units_eq_one_or (γ.flatLift.windingSign fun y => p y.1) with e | e <;> rw [e] <;>
        simp [hN.neg_one_pow, SimpleClosedCurve.skein]
    exact DFunLike.congr_fun h x
  · have h : ((SkeinAlgebra.windingEquiv hp o k ζ).toAlgHom.comp Ch) =
        Ch.comp (SkeinAlgebra.windingEquiv hp o k ε).toAlgHom := by
      refine AlgHom.ext_of_adjoin_eq_top hadj ?_
      rintro _ ⟨γ, rfl⟩
      refine (hgen γ).trans ?_
      show _ = Ch (SkeinAlgebra.windingEquiv hp o k ε (SkeinAlgebra.mk o k ε γ.flatLift))
      rw [SkeinAlgebra.windingEquiv_mk, map_smul, SimpleClosedCurve.skein]
      rcases Int.units_eq_one_or (γ.flatLift.windingSign fun y => p y.1) with e | e <;> rw [e] <;>
        simp [hN.neg_one_pow]
    exact (DFunLike.congr_fun h x).trans (congrArg Ch hx)

namespace Skein.BandModel

open BandData StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F}

/-- **Domain through the quarter twist.** Let the skein algebra at `A` be a commutative domain,
let `B = i A`, and let it, the one at `B` and the one at `ζ` carry leading-term data of one shape
with bases of crossingless chord diagrams, decomposing into simple loops. With a
Chebyshev–Frobenius homomorphism from `B` to `ζ`, the skein algebra at `ζ` is a domain. -/
theorem IsBandGraph.isDomain_of_quarterTwist (hG : IsBandGraph o G) {k : Type*} [Field k]
    (h2 : (-1 : k) ≠ 1) {A B ζ : kˣ} {i : k} (hi : i * i = -1) (hB : (B : k) = i * A)
    [IsDomain (SkeinAlgebra o k A)] (hcomm : ∀ x y : SkeinAlgebra o k A, x * y = y * x)
    (b : Basis (Multicurve 𝓘(ℝ, E) F) k (SkeinAlgebra o k A))
    (hb : ∀ P, b (Multicurve.mk P) = SkeinAlgebra.mk o k A P.flatLift)
    (hone : ∀ r : ℤ[T;T⁻¹],
      r • (1 : SkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 0 → r = 0)
    (hvA : IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o k A G))
    (hvB : IsKauffmanValue G.sidePos G.sideDisc B⁻¹ (diagramSkein o k B G))
    {N : ℕ} [NeZero N] {Ch : SkeinAlgebra o k B →ₐ[k] SkeinAlgebra o k ζ}
    (hCh : IsChebyshevThreading N Ch)
    {κ : Type*} [Finite κ] {S : Shape (Fin G.numEdges ⊕ κ)}
    (DC : Data S k (SkeinAlgebra o k A)) (DM : Data S k (SkeinAlgebra o k B))
    (DA : Data S k (SkeinAlgebra o k ζ))
    (d : S.L → List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (hd : ∀ s, IsState G.sideDisc (d s) ∧ IsCrossingless G.sidePos (d s) ∧
      ∀ e, (ends (d s)).countP (fun u => side u = (e, false)) =
        (s : Fin G.numEdges ⊕ κ → ℕ) (.inl e))
    (hdC : ∀ s, DC.basis s = diagramSkein o k A G (d s))
    (hdM : ∀ s, DM.basis s = diagramSkein o k B G (d s))
    (hdA : ∀ s, DA.basis s = diagramSkein o k ζ G (d s))
    (hloops : ∀ s : S.L, ∃ l : List S.L,
      (s : Fin G.numEdges ⊕ κ → ℕ) =
        (l.map fun t : S.L => (t : Fin G.numEdges ⊕ κ → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve 𝓘(ℝ, E) F) (a c : k), a ≠ 0 ∧ c ≠ 0 ∧
        DM.basis t = a • γ.skein o k B ∧ DA.basis t = c • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ DM.basis s = c • (l.map DM.basis).prod) :
    IsDomain (SkeinAlgebra o k ζ) := by
  obtain ⟨W, hW⟩ := hG.exists_windingCharacter (I := 𝓘(ℝ, E))
  have hbasis : ∀ {C : kˣ} (D : Data S k (SkeinAlgebra o k C)),
      (∀ s, D.basis s = diagramSkein o k C G (d s)) → IsDiagramBasis G D := fun D hD s =>
    ⟨d s, (hd s).1, (hd s).2.2, 1, by rw [hD s, one_smul]⟩
  have hC := isGraded_windingClass hG hW (hbasis DC hdC) h2
  have hA := isGraded_windingClass hG hW (hbasis DA hdA) h2
  have hnull : ∀ s : (S.degreeZero (windingClass W κ)).L,
      d ⟨s, s.2.1⟩ ∈ nullDiagrams G W := fun s => by
    refine ⟨(hd _).1, (hd _).2.1, ?_⟩
    simp only [(hd _).2.2]
    exact congrArg Subtype.val s.2.2
  obtain ⟨Θ, hΘ1, hΘmul, hΘd⟩ := hG.exists_quarterTwist hi hB b hb hone hvA hvB hW
  have hspan : ∀ x ∈ Data.degreeZero hC,
      x ∈ Submodule.span k (diagramSkein o k A G '' nullDiagrams G W) := fun x hx =>
    Data.mem_of_basis_mem_degreeZero hC LinearMap.id
      (Submodule.span k (diagramSkein o k A G '' nullDiagrams G W))
      (fun s => Submodule.subset_span ⟨_, hnull s, (hdC _).symm⟩) hx
  let : CommRing (SkeinAlgebra o k A) :=
    { (inferInstance : Ring (SkeinAlgebra o k A)) with mul_comm := hcomm }
  refine Data.isDomain_of_isGraded_transfer (cls := windingClass W κ) (DC := DC) (DM := DM)
    (DA := DA) hC hA N Θ hΘ1 (fun x hx y hy => hΘmul x (hspan x hx) y (hspan y hy))
    (fun s => ?_) Ch (fun s => ?_) fun s => ?_
  · obtain ⟨u, hu⟩ := hΘd _ (hnull s)
    exact ⟨u, u.ne_zero, by rw [hdC, hu, hdM]⟩
  · refine mem_degreeZero_of_windingEquiv hG hW (hbasis DA hdA) h2 fun p =>
      hCh.windingEquiv_apply_eq Fact.out p.2.1 ?_
    rw [hdM, hG.windingEquiv_diagramSkein k B hW p (hd _).1, congrFun (hnull s).2.2 p]
    simp
  · obtain ⟨l, hs, hl, c, hc, hprod⟩ := hloops ⟨s, s.2.1⟩
    exact hCh.exists_leading DM DA ⟨s, s.2.1⟩ l hs hl hc hprod

end Skein.BandModel

end Canon

end
