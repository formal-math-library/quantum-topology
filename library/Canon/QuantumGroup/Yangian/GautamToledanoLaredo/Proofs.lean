/-
Proofs of the theorems on the functor of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Proofs.DrinfeldPolynomials
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Proofs.StablePoles
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Statements

/-!
# The functor of Gautam and Toledano Laredo: proofs
-/

open CategoryTheory
open scoped ModuleCat

namespace QuantumGroup.Yangian

/-- A vertical strip of width one is non-congruent. -/
theorem isNonCongruent_strip (b : ℝ) :
    Complex.IsNonCongruent {z : ℂ | b ≤ z.re ∧ z.re < b + 1} := by
  intro x hx y hy n h
  have hre : x.re - y.re = n := by simpa using congrArg Complex.re h
  have h1 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < n := by linarith [hx.1, hy.2]
  have h3 : n < 1 := by exact_mod_cast h1
  have h4 : -1 < n := by exact_mod_cast h2
  omega

/-- The functor of Gautam and Toledano Laredo on modules with poles in a strip.

Route: as in the source, the loop generators are the monodromy of `ξ_i(u)` and the residues of
`g^±_i(u) x^±_i(u)`, and the relations follow from those of the currents (`GTL.loopHom`, through
`GTL.IsPoleBound.lift_rel`): `g^±_i(u)` and the monodromy move past the currents
(`GTL.IsPoleBound.gCartan_mul_applyFun`, `GTL.IsPoleBound.sCartan_mul_applyFun`), which gives the
relations of two loop currents (`GTL.IsPoleBound.loopX_exchange`,
`GTL.IsPoleBound.loopX_commutator`, the double integrals being the sums of
`GTL.sum_pairJet_add_const_mul`), and these give the Serre relations
(`GTL.IsPoleBound.lift_freeSerre`).
Departures: operators are computed in a normed matrix algebra above the module; the characterisation
of the categories by eigenvalues is not used, since the poles of all currents lie in the strip;
naturality comes from uniqueness of the action on a pair of modules; the highest l-weight is the
monodromy of `D (u + d ħ) / D u` (`GTL.isHighestLWeightVector_gtlHom`); simplicity holds because the
loop operators generate the image of the Yangian when `σ(V)` is non-congruent (`GTL.range_loopHom`),
the action being the same for that set as for the strip (`GTL.eq_gtlHom`); Drinfeld polynomials come
from the classification at the parameter `1` by rescaling (`exists_hasDrinfeldPolynomials`). -/
theorem exists_functor_stripModules_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (b : ℝ) :
    let P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ∀ i, xiPoles C ħ M i ⊆ {z | b ≤ z.re ∧ z.re < b + 1} ∧
        ∀ s, xPoles C ħ M s i ⊆ {z | b ≤ z.re ∧ z.re < b + 1}
    ∃ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine C q))
      (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
      (∀ (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj),
        F.map f (e M v) = e N (f.hom v)) ∧
      (∀ (M N : P.FullSubcategory) (f g : M ⟶ N) (r : ℂ),
        F.map (f + g) = F.map f + F.map g ∧ F.map (r • f) = r • F.map f) ∧
      (∀ M : P.FullSubcategory, QuantumAffine.IsTypeOne C q (F.obj M)) ∧
      (∀ (M : P.FullSubcategory) (μ : I → ℤ) (v : M.obj),
        v ∈ weightSpace C ħ M.obj (fun i => (μ i : ℂ)) →
          e M v ∈ QuantumAffine.weightSpace C q (F.obj M) μ) ∧
      (∀ M : P.FullSubcategory, IsSimpleModule (Yangian C ħ) M.obj →
        (∃ D, HasDrinfeldPolynomials C ħ M.obj D) ∧
        (∀ D, HasDrinfeldPolynomials C ħ M.obj D →
          ∃ w : F.obj M, QuantumAffine.IsHighestLWeightVector C q (F.obj M)
            (fun i => ((D i).roots.map fun a => 1 - Polynomial.C
              (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ C.d i) *
                Polynomial.X).prod) w) ∧
        (Complex.IsNonCongruent (poleSet C ħ M.obj) →
          IsSimpleModule (QuantumAffine C q) (F.obj M))) ∧
      F.Faithful ∧
      (∀ (L M N : P.FullSubcategory) (f : L ⟶ M) (g : M ⟶ N),
        (Function.Injective f.hom → Function.Injective (F.map f)) ∧
        (Function.Exact f.hom g.hom → Function.Exact (F.map f) (F.map g)) ∧
        (Function.Surjective g.hom → Function.Surjective (F.map g))) := by
  intro P
  set S : Set ℂ := {z | b ≤ z.re ∧ z.re < b + 1}
  have hS : ∀ _i : I, Complex.IsNonCongruent S := fun _ => isNonCongruent_strip b
  set c : Bool → I → ℂ := fun s i =>
    if s then (C.d i : ℂ) * Complex.Gamma (ħ * C.d i) ^ 2 else 1
  have hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2 := fun i => by
    simp [c]
  have hfd : ∀ M : P.FullSubcategory, FiniteDimensional ℂ M.obj := fun M => M.property.1
  have hb : ∀ M : P.FullSubcategory, GTL.HasBoundIn C ħ M.obj fun _ => S := fun M =>
    haveI := hfd M
    GTL.hasBoundIn fun s i z hz => (M.property.2 i).2 s <| by
      rwa [xPoles, RationalSeries.poles_const_smul (GTL.ne_zero_of_irrational hħ)]
  refine ⟨GTL.gtlFunctor hS hq hħ hc hfd hb, GTL.gtlEquiv hS hq hħ hc hfd hb,
    GTL.gtlFunctor_map_apply hS hq hħ hc hfd hb, GTL.gtlFunctor_map_linear hS hq hħ hc hfd hb,
    ?_, ?_, ?_, GTL.gtlFunctor_faithful hS hq hħ hc hfd hb,
    GTL.gtlFunctor_exact hS hq hħ hc hfd hb⟩
  all_goals
    have hweight : ∀ (M : P.FullSubcategory) (μ : I → ℤ) (v : M.obj),
        v ∈ weightSpace C ħ M.obj (fun i => (μ i : ℂ)) → GTL.gtlEquiv hS hq hħ hc hfd hb M v ∈
          QuantumAffine.weightSpace C q ((GTL.gtlFunctor hS hq hħ hc hfd hb).obj M) μ := by
      intro M μ v hv i
      have := hfd M
      exact (congrArg (GTL.gtlEquiv hS hq hħ hc hfd hb M)
        (GTL.gtlHom_k_apply hS hq hħ hc (hb M) hv i)).trans (map_smul _ _ _)
  · intro M
    have := hfd M
    refine ⟨(GTL.isGTLAction_gtlHom hS hq hħ hc (hb M)).cHalf_smul, eq_top_iff.2 fun w _ => ?_⟩
    obtain ⟨v, rfl⟩ := (GTL.gtlEquiv hS hq hħ hc hfd hb M).surjective w
    have hle : (⨆ μ : I → ℤ, weightSpace C ħ M.obj fun i => (μ i : ℂ)) ≤
        (⨆ μ : I → ℤ, QuantumAffine.weightSpace C q
          ((GTL.gtlFunctor hS hq hħ hc hfd hb).obj M) μ).comap
            (GTL.gtlEquiv hS hq hħ hc hfd hb M).toLinearMap :=
      iSup_le fun μ x hx => Submodule.mem_comap.2 (le_iSup (fun μ : I → ℤ =>
        QuantumAffine.weightSpace C q ((GTL.gtlFunctor hS hq hħ hc hfd hb).obj M) μ) μ
          (hweight M μ x hx))
    refine hle ?_
    rw [GTL.iSup_weightSpace_eq_top]
    trivial
  · exact hweight
  · intro M hM
    have := hfd M
    refine ⟨exists_hasDrinfeldPolynomials C hC (GTL.ne_zero_of_irrational hħ) M.obj, fun D hD => ?_,
      fun hσ => ?_⟩
    · obtain ⟨-, γ, v, hv, hD⟩ := hD
      exact ⟨_, GTL.isHighestLWeightVector_gtlHom hS hq hħ hc (hb M) hv hD⟩
    set T : Set ℂ := poleSet C ħ M.obj with hT
    have hne := GTL.ne_zero_of_irrational hħ
    have hS' : ∀ _i : I, Complex.IsNonCongruent T := fun _ => hσ
    have hbT : GTL.HasBoundIn C ħ M.obj fun _ => T :=
      GTL.hasBoundIn fun s i z hz => Set.mem_iUnion.2 ⟨i, Or.inr <| Set.mem_iUnion.2 ⟨s, by
        rwa [xPoles, RationalSeries.poles_const_smul hne]⟩⟩
    have heq : GTL.gtlHom hS hq hħ hc (hb M) = GTL.gtlHom hS' hq hħ hc hbT :=
      AlgHom.ext fun a => LinearMap.ext fun v => by
        have h := GTL.eq_gtlHom hS' hq hħ hc hbT _ _
          (GTL.isGTLAction_gtlHom hS hq hħ hc (hb M)) a v
        rwa [GTL.twistEquiv_symm_smul] at h
    change IsSimpleModule _ (GTL.twist (GTL.gtlHom hS hq hħ hc (hb M)))
    rw [heq]
    exact GTL.isSimpleModule_twist hS' hq hħ hc hbT (hsimple := hM)
      fun i => GTL.eigenSet_subset_of_poleSet hne subset_rfl i

/-- The functor of Gautam and Toledano Laredo is fully faithful on a non-congruent set that is
stable under the shifts by half the parameter.

Route: as in the source, the currents are rational functions (`GTL.exists_isPoleBound`) and the loop
generators act by their monodromy and residues (`GTL.loopHom`); the coefficients of these
give back the operators of the Yangian (`GTL.IsPoleBound.cartan_le`,
`GTL.IsPoleBound.xSeq_mem`), because a monodromy comes from one rational function with poles and
zeros in a non-congruent set (`GTL.IsRegular.eq_of_monodromy_eq`), and the poles of the currents are
zeros or poles of eigenvalues (`GTL.IsPoleBound.poles_xSeq_subset_eigenSet`); the zeros lie in the
set because the poles do (`eigenvalueZerosPoles_subset`).
Departures: no inverse functor is constructed; full faithfulness is proved for a pair of modules at
once, from the equality of the images of the two algebras (`GTL.range_loopHom`), the points where
`ξ_i(u)` is no unit being zeros or poles of its eigenvalues; the poles of the currents are among
them too. -/
theorem exists_fullyFaithful_gtlFunctor_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (S₀ : Set ℂ) (hS₀ : Complex.IsNonCongruent S₀)
    (hħS : ∀ z ∈ S₀, z + ħ / 2 ∈ S₀ ∧ z - ħ / 2 ∈ S₀) :
    let P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ M ⊆ S₀
    ∃ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine C q))
      (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
      (∀ M, IsGTLAction (q := q) C ħ c (e M)) ∧
      (∀ (M : P.FullSubcategory) (W : ModuleCat.{0} (QuantumAffine C q))
        (e' : M.obj ≃ₗ[ℂ] W), IsGTLAction (q := q) C ħ c e' → ∀ (a : QuantumAffine C q) (v : M.obj),
          e'.symm (a • e' v) = (e M).symm (a • e M v)) ∧
      (∀ (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj),
        F.map f (e M v) = e N (f.hom v)) ∧
      (∀ (M N : P.FullSubcategory) (f : M.obj →ₗ[ℂ] N.obj),
        (∀ (a : QuantumAffine C q) (v : M.obj),
          e N (f ((e M).symm (a • e M v))) = a • e N (f v)) →
        ∀ (y : Yangian C ħ) (v : M.obj), f (y • v) = y • f v) ∧
      F.Full ∧ F.Faithful ∧ F.toEssImage.IsEquivalence := by
  intro P
  have hS₀ : ∀ _i : I, Complex.IsNonCongruent S₀ := fun _ => hS₀
  have hfd : ∀ M : P.FullSubcategory, FiniteDimensional ℂ M.obj := fun M => M.property.1
  have hz : ∀ M : P.FullSubcategory, eigenvalueZerosPoles C ħ M.obj ⊆ S₀ := fun M =>
    haveI := hfd M
    eigenvalueZerosPoles_subset C hC (GTL.ne_zero_of_irrational hħ) hħS M.property.2
  have hb : ∀ M : P.FullSubcategory, GTL.HasBoundIn C ħ M.obj fun _ => S₀ := fun M =>
    haveI := hfd M
    GTL.hasBoundIn_of_eigenvalueZerosPoles (GTL.ne_zero_of_irrational hħ) fun _ => hz M
  have he : ∀ (M : P.FullSubcategory) (i : I),
      GTL.eigenSet (Algebra.lsmul ℂ ℂ M.obj : Yangian C ħ →ₐ[ℂ] Module.End ℂ M.obj) i ⊆ S₀ :=
    fun M i =>
      (GTL.eigenSet_subset_eigenvalueZerosPoles (GTL.ne_zero_of_irrational hħ) i).trans (hz M)
  have hfull := GTL.gtlFunctor_full hS₀ hq hħ hc hfd hb he
  have hfaith := GTL.gtlFunctor_faithful hS₀ hq hħ hc hfd hb
  refine ⟨GTL.gtlFunctor hS₀ hq hħ hc hfd hb, GTL.gtlEquiv hS₀ hq hħ hc hfd hb,
    fun M => haveI := hfd M; GTL.isGTLAction_gtlHom hS₀ hq hħ hc (hb M), fun M W e' h a v => ?_,
    GTL.gtlFunctor_map_apply hS₀ hq hħ hc hfd hb, fun M N f hf => ?_, hfull, hfaith, {}⟩
  · have := hfd M
    exact GTL.eq_gtlHom hS₀ hq hħ hc (hb M) W e' h a v
  · have := hfd M
    have := hfd N
    exact GTL.map_smul_of_gtlHom hS₀ hq hħ hc (hb M) (hb N) (he M) (he N) fun a v =>
      congrArg (GTL.gtlEquiv hS₀ hq hħ hc hfd hb N).symm (hf a v) |> fun h => by
        simp only [LinearEquiv.symm_apply_apply] at h
        exact h

end QuantumGroup.Yangian
