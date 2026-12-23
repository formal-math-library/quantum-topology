/-
The Azumaya property of quantised multiplicative quiver varieties.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePointIdeal
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.OpenLocus
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.StableSections
import Canon.QuantumGroup.QuantumQuiver.Reduction.Statements
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartTransport

/-!
# The Azumaya property of quantised multiplicative quiver varieties

The quantum Hamiltonian reduction of `D_q(Mat(Q, d))°` at an odd root of unity is a coherent sheaf
of algebras on the multiplicative quiver variety, and it is Azumaya on the stable locus.

* `QuantumGroup.frobenius_reduction_isAzumaya_centre`: the theorem over the spectrum of the centre
  of
  `D_q(Mat(Q, d))°`.
* `QuantumGroup.exists_frobenius_reduction_isAzumaya_quantumQuiver_proved`: the theorem.
-/

noncomputable section

namespace QuantumGroup

open SourceTargetQuiver DetLocalizedQuantumQuiverAlgebra ShortProofs.AlgebraSheaf
  FurtherProofs.QuiverAzumaya ShortProofs.QuiverReduction Supplements
open scoped TensorProduct

-- With these imports the quiver of a category would be found through `ReflQuiver`; the statement
-- has it through `CategoryStruct`.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The theorem over the spectrum of the centre of `D_q(Mat(Q, d))°`. -/
theorem frobenius_reduction_isAzumaya_centre (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    let Z := FramedCoordinateRing ℂ Q d
    let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
    let σ := FramedCoordinateRing.action Q d
    let hρ := isStandardAction_action Q d q
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    (Function.Injective Fr ∧
      Fr.range = Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d) ∧
      Module.Finite (Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d))
        (DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    IsFrobeniusSquare ℓ Fr ∧
    (∃ hc : ∀ (z : Z) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
        Fr.toRingHom z * a = a * Fr.toRingHom z,
      letI := Fr.toRingHom.toAlgebra' hc
      ∀ p : PrimeSpectrum Z,
        (∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map
            (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
          bigCell (Localization.AtPrime p.asIdeal) (d v)) →
        IsAzumaya (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal ⊗[Z] DetLocalizedQuantumQuiverAlgebra q Q d)) ∧
    ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
      let Iq := momentIdeal q Q d (fun v => (ξ v : ℂ))
      let I := FramedCoordinateRing.fibreIdeal ℂ Q d (fun v => (ξ v : ℂ) ^ ℓ)
      let R := QuantumGlModuleAlgebra.semiInvariants hρ hℓ hℓ1 hq ξ θ
      (∀ z ∈ I, Fr z ∈ Iq) ∧
      (∀ a ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
        ∀ b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ,
          a * b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ ∧ ∀ z ∈ Iq, z * b ∈ Iq) ∧
      (∀ m n, ∀ a ∈ R m, ∀ b ∈ R n, a * b ∈ R (m + n)) ∧
      (∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ R m) ∧
      ∃ (A : TopCat.Sheaf RingCat (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ))
        (ι : (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A),
        IsFrobeniusReductionSheaf hℓ hℓ1 hq ξ θ A ι ∧ IsCoherent A ι ∧
          (∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
            IsAzumayaOn A ι (frobeniusStableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ) ∧
            ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ Iq → ∀ x : Z →ₐ[ℂ] ℂ,
              (∀ y ∈ I, x y = 0) → FramedCoordinateRing.IsStablePoint θ x → x z = 0) := by
  have h := fun (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ) hξ (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) hx hs =>
    one_notMem_of_isStablePoint (θ := θ) (ξ := ξ) hℓ hℓ1 hq
      (fun _ hξ _ => one_notMem_pointIdeal hℓ hℓ1 hq hξ) hξ (x := x) hx hs
  exact FurtherTheory.QuiverAzumaya.frobenius_reduction_isAzumaya_of_stable ℓ hℓ hℓ1 q hq Q d
    (fun θ ξ hξ m z _ hz x hx hs =>
      apply_eq_zero_of_frobenius_mem hℓ hℓ1 hq ξ (h θ ξ hξ x hx hs) hz)
    fun θ ξ hξ m hm f φ hφ hc hf =>
      isAzumaya_sections_of_stable hℓ hℓ1 hq ξ (h θ ξ hξ) hm f φ hφ hc hf

/-- **Azumaya property of quantised multiplicative quiver varieties.**

Route: the central subalgebra of Theorem 5.21 is `existsUnique_frobeniusEmbedding`.  The paper
finds the centre from the zero representation (Lemma 3.31, Theorem 5.25) and spreads the Azumaya
property out from there along symplectic leaves (Theorems 3.32 and 5.23).  Instead,
`FurtherTheory.QuiverAzumaya.hasMatrixFibres` splits off one arrow after the other and finds matrix
algebras at all points over the big cell, from which
`FurtherTheory.QuiverAzumaya.HasMatrixFibres.nonempty_center_equiv` finds the centre, and
`isAzumaya_sections_of_stable` finds dual operators of the invariants near each stable point at
which the reduction is not zero.  That it is never zero there, which the paper leaves out, is
`one_notMem_pointIdeal` for simple representations, by counting invariants over a larger quiver,
and `one_notMem_of_isStablePoint` for stable ones, by deformation.  This gives the theorem over the
spectrum of the centre, `frobenius_reduction_isAzumaya_centre`.  The classical moment map (5.1) of
Theorem 5.31 is not found by Proposition 3.28, but through the explicit chart of
`isMomentChart_momentChart`, which identifies this spectrum with the part `δ ≠ 0` of `M_fr(Q, d)°`
and is the first factor of quantum Frobenius (`Supplements.locusFrobenius_eq`); the sheaf is the
direct image along the open immersion it induces. -/
theorem exists_frobenius_reduction_isAzumaya_quantumQuiver_proved (ℓ : ℕ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀]
    [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] (d : Q.I₀ → ℕ) :
    let Z := FramedLocusRing ℂ Q d
    let D := DetLocalizedQuantumQuiverAlgebra q Q d
    let σ := FramedLocusRing.action Q d
    let δ : Z := ∏ e, if h : Q.s e = Q.t e then
      Matrix.det (Matrix.of fun i j : Fin (d (Q.s e)) =>
        FramedLocusRing.gen ℂ Q d (.inl e) i (Fin.cast (m := d (Q.t e)) (congrArg d h) j)) else 1
    (Nonempty (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ≃ₐ[ℂ] QuiverCoordinateRing ℂ Q d) ∧
      Module.Finite (Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d))
        (QuantumQuiverAlgebra q Q d)) ∧
    Module.Finite (Subalgebra.center ℂ D) D ∧
    ∃ (Fr : Z →ₐ[ℂ] D) (hFr : ∀ z a, Fr z * a = a * Fr z) (hi : Function.Injective Fr)
      (hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi),
      (IsUnit (Fr δ) ∧
        (∀ c ∈ Subalgebra.center ℂ D, ∃ z n, Fr δ ^ n * c = Fr z) ∧
        ∀ e, Q.s e ≠ Q.t e → ∀ (i : Fin (d (Q.s e))) (j : Fin (d (Q.t e))),
          gen q Q d (.inl e) i j ^ ℓ ∈ Fr.range ∧ gen q Q d (.inr e) j i ^ ℓ ∈ Fr.range) ∧
      (letI := Fr.toRingHom.toAlgebra' hFr
      ∀ p : PrimeSpectrum Z, δ ∉ p.asIdeal →
        (∀ v, (FramedLocusRing.momentMap ℂ Q d v).map
            (algebraMap Z (Localization.AtPrime p.asIdeal)) ∈
          bigCell (Localization.AtPrime p.asIdeal) (d v)) →
        IsAzumaya (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[Z] D)) ∧
      ∀ (θ : Q.I₀ → ℤ) (ξ : Q.I₀ → ℂˣ),
        let Iq := momentIdeal q Q d (fun v => (ξ v : ℂ))
        let I := FramedLocusRing.fibreIdeal ℂ Q d (fun v => (ξ v : ℂ) ^ ℓ)
        let R := QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ
        let M := multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ
        (∀ z ∈ I, Fr z ∈ Iq) ∧
        (∀ x ∈ QuantumGlModuleAlgebra.smallInvariants q ξ,
          ∀ y ∈ QuantumGlModuleAlgebra.smallInvariants q ξ,
            ∃ z ∈ QuantumGlModuleAlgebra.smallInvariants q ξ, ∀ a b : D,
              ⟦a⟧ = x → ⟦b⟧ = y → ⟦a * b⟧ = z) ∧
        (∀ m n, ∀ a ∈ R m, ∀ b ∈ R n, a * b ∈ R (m + n)) ∧
        ∃ (hS : ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ R m) (hδ : δ ∈ σ.semiInvariants I θ 0)
          (A : TopCat.Sheaf RingCat M) (ι : M.ringCatSheaf ⟶ A),
          let U : M.Opens := basicLocus ⟨δ, hδ⟩
          IsReductionSheaf hμ hS A ι ∧ IsCoherentOn A ι U ∧
            (∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) →
              IsAzumayaOn A ι (stableLocus Q d (fun v => (ξ v : ℂ) ^ ℓ) θ ⊓ U) ∧
              ∀ m, ∀ z ∈ σ.semiInvariants I θ m, Fr z ∈ Iq → ∀ x : Z →ₐ[ℂ] ℂ,
                (∀ y ∈ I, x y = 0) → x δ ≠ 0 → FramedLocusRing.IsStablePoint θ x → x z = 0) := by
  intro Z D σ δ
  obtain ⟨h1, ⟨-, -, hfin⟩, -, -, hred⟩ := frobenius_reduction_isAzumaya_centre ℓ hℓ hℓ1 q hq Q d
  have hχ := isMomentChart_momentChart (Q := Q) (d := d)
  refine ⟨h1, hfin, locusFrobenius Q d hℓ hℓ1 hq, locusFrobenius_comm hℓ hℓ1 hq,
    locusFrobenius_injective hℓ hℓ1 hq, intertwinesMomentMaps_locusFrobenius hℓ hℓ1 hq,
    ⟨isUnit_locusFrobenius_loopDeterminant hℓ hℓ1 hq,
      fun _ hc => exists_pow_mul_eq_locusFrobenius hℓ hℓ1 hq hc,
      fun _ he => gen_pow_mem_range_locusFrobenius hℓ hℓ1 hq he⟩,
    isAzumaya_atPrime_locusFrobenius hℓ hℓ1 hq, fun θ ξ => ?_⟩
  obtain ⟨-, -, hmul, -, A, ι, hA, hcoh, h⟩ := hred θ ξ
  have H := hχ.isInvariantChart (fun v => (ξ v : ℂ) ^ ℓ) θ
  have := H.isOpenImmersion_morphism
  have := H.isAffineHom_morphism
  have hU : H.morphism.opensRange = basicLocus ⟨δ, loopDeterminant_mem _ θ⟩ :=
    TopologicalSpace.Opens.ext H.range_morphism
  refine ⟨fun _ hz => locusFrobenius_mem_momentIdeal hℓ hℓ1 hq ξ hz,
    fun x hx y hy => QuiverFrobenius.exists_mul_smallInvariants hx hy, hmul,
    locusFrobenius_mem_semiInvariants hℓ hℓ1 hq, loopDeterminant_mem _ θ,
    directImage H.morphism A, directImageMap H.morphism A ι,
    isReductionSheaf_directImage_momentChart hℓ hℓ1 hq hA,
    hU ▸ isCoherentOn_directImage H.morphism hcoh, fun hξ => ⟨?_, ?_⟩⟩
  · exact isAzumayaOn_directImage H.morphism (h hξ).1
      ((H.morphism.preimage_mono inf_le_left).trans (hχ.preimage_stableLocus_le _ θ))
      (inf_le_right.trans hU.ge)
  · intro m z hz hzI x hx hδx hs
    obtain ⟨y, rfl⟩ : ∃ y : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, y.comp (momentChart Q d) = x :=
      (hχ.invertsElement.exists_comp_eq hδx).imp fun _ => AlgHom.ext
    have hker : FramedCoordinateRing.fibreIdeal ℂ Q d (fun v => (ξ v : ℂ) ^ ℓ) ≤
        RingHom.ker y.toRingHom := by
      rw [hχ.fibreIdeal_eq_map, Ideal.map_le_iff_le_comap]
      exact fun a ha => hx a ha
    rw [locusFrobenius_eq] at hzI
    exact (h hξ).2 m _ (map_mem_semiInvariants H.equivariant H.le_comap hz) hzI y
      (fun w hw => hker hw) ((hχ.stable θ y).2 hs)

end QuantumGroup

end
