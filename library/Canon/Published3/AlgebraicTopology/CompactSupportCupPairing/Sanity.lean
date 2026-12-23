import Canon.Bordism.Lagrangian
import Canon.Lemmas.Links3.AlgebraicTopology.FundamentalChain
import Canon.Published3.AlgebraicTopology.CompactSupportCupPairing
import Canon.Published3.AlgebraicTopology.CompactSupportMaps

/-!
# Checks of the cup product pairing with compact supports

* `Published3.CompactSupport.existsUnique_isCupPairing`: on an oriented manifold there is exactly
  one pairing.
* `Published3.CompactSupport.isCupPairing_of_closed`: on a closed manifold it is the usual pairing,
  of cohomology with itself.
* `Published3.CompactSupport.isCupPairing_neg`: the opposite orientation gives the opposite pairing.
* `Published3.CompactSupport.isUnit_isCupPairing_line`: a value on the line.
* `Published3.CompactSupport.not_isCupPairing_zero`: zero is not the pairing of the line.
-/

namespace Published3.CompactSupport

open AlgebraicTopology Set TopManifold TopologicalSpace

universe u v

section General

variable {M : Type u} [TopologicalSpace M] {p q : ℕ}

/-- **Existence and uniqueness.**  On an oriented manifold of positive dimension `p + q` exactly one
bilinear map is the cup product pairing of `H^p(M; R)` with `H_c^q(M; R)`. -/
theorem existsUnique_isCupPairing [T2Space M] [NeZero (p + q)]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (p + q))), x ∈ e.source)
    (R : Type v) [CommRing R] (μ : ROrientation ℤ (p + q) M) :
    ∃! β : singularCohomologyB R M R p →ₗ[R] compactSupportCohomology R M R q →ₗ[R] R,
      IsCupPairing μ β := by
  choose z hz hzμ using fun K : Compacts M => exists_chain hM μ K.isCompact
  have hrel : ∀ (K : Compacts M) (z' : singularChain M (p + q)), IsFundamentalChain μ K z' →
      HomologousRel (K : Set M)ᶜ (z K) z' := fun K z' hz' =>
    homologousRel_of_class_eq hM K.isCompact (hz K) hz'.1 fun x hx =>
      (hzμ K x hx).trans (hz'.2 x hx).symm
  have hg : ∀ (K L : Compacts M) (h : (K : Set M) ⊆ L)
      (c : relativeCohomology R M R (K : Set M)ᶜ q),
      (relativeCupPairing R (hz L)).flip (relativeCohomology.complRestrict R R q h c) =
        (relativeCupPairing R (hz K)).flip c := fun K L h c => LinearMap.ext fun a => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (cupValue_eq_of_homologousRel (hrel K (z L) ⟨singularChainsIn_mono
      (compl_subset_compl.2 h) _ (hz L), fun x hx => hzμ L x (h hx)⟩) φ.2 ψ.2).symm
  have key : ∀ (K : Compacts M) (φ : singularCocyclesB R M R p)
      (ψ : relativeCocycles R M R (K : Set M)ᶜ q),
      (compactSupportCohomology.lift q (fun K => (relativeCupPairing R (hz K)).flip) hg).flip
        (Submodule.Quotient.mk φ) (compactSupportCohomology.ι R R q K (Submodule.Quotient.mk ψ)) =
      cupValue R (z K) φ.1 ψ.1 := fun K φ ψ =>
    LinearMap.congr_fun (compactSupportCohomology.lift_ι q _ hg K (Submodule.Quotient.mk ψ)) _
  refine ⟨_, fun K z' hz' φ ψ => (key K φ ψ).trans (cupValue_eq_of_homologousRel
    (hrel K z' hz') φ.2 ψ.2), fun β hβ => LinearMap.ext fun a => LinearMap.ext fun b => ?_⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨K, c, rfl⟩ := compactSupportCohomology.exists_eq_ι q b
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (hβ K (z K) ⟨hz K, hzμ K⟩ φ ψ).trans (key K φ ψ).symm

/-- **Property.**  The opposite orientation gives the opposite pairing. -/
theorem isCupPairing_neg {R : Type v} [CommRing R] {μ ν : ROrientation ℤ (p + q) M}
    (h : ∀ x, (ν.toFun x).val = -(μ.toFun x).val)
    {β : singularCohomologyB R M R p →ₗ[R] compactSupportCohomology R M R q →ₗ[R] R}
    (hβ : IsCupPairing μ β) : IsCupPairing ν (-β) := by
  intro K z hz φ ψ
  have h0 : ∀ x ∈ (K : Set M), singularChainBoundary M (p + q) z ∈
      singularChainsIn M ({x} : Set M)ᶜ (p + q - 1) := fun x hx =>
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hz.1
  have h1 : IsFundamentalChain μ K (-z) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [map_neg]
      exact Submodule.neg_mem _ hz.1
    · rw [← neg_one_zsmul z, relChainClass_zsmul (h0 x hx), hz.2 x hx, h x, neg_one_zsmul, neg_neg]
  refine (congrArg Neg.neg (hβ K (-z) h1 φ ψ)).trans ?_
  rw [map_neg, neg_neg]

end General

/-- **The closed case.**  On a closed oriented smooth manifold the pairing is that of cohomology
with itself: it takes on a class `a` and a class `b` with compact support the value of the usual
pairing on `a` and `b`. -/
theorem isCupPairing_of_closed {p q : ℕ} [NeZero (p + q)]
    (Y : BordismB.ClosedOrientedManifold (p + q)) {μ : ROrientation ℤ (p + q) Y.carrier}
    (hμ : Export.Manifold.IsFundamentalClass μ Y.fundamentalClass) (R : Type v) [CommRing R]
    {β : singularCohomologyB R Y.carrier R p →ₗ[R] singularCohomologyB R Y.carrier R q →ₗ[R] R}
    (hβ : Y.IsCupPairing R β) : IsCupPairing μ (β.compl₂ (toCohomology R R q)) := by
  obtain ⟨z, hz, hβ⟩ := hβ
  intro K z' hz' φ ψ
  have h0 := relChainClass_eq_of_isFundamentalCycle hz hμ (K : Set Y.carrier)
  have hrel : HomologousRel (K : Set Y.carrier)ᶜ z z' := homologousRel_of_class_eq
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin (p + q))) x, mem_chart_source _ x⟩) K.isCompact h0.1
    hz'.1 fun x hx => (h0.2 x hx).trans (hz'.2 x hx).symm
  have h1 : toCohomology R R q (compactSupportCohomology.ι R R q K (Submodule.Quotient.mk ψ)) =
      Submodule.Quotient.mk ⟨ψ.1, ψ.2.2⟩ :=
    compactSupportCohomology.lift_ι q _ _ K (Submodule.Quotient.mk ψ)
  refine (congrArg (β (Submodule.Quotient.mk φ)) h1).trans ((hβ φ ⟨ψ.1, ψ.2.2⟩).trans ?_)
  exact cupValue_eq_of_homologousRel hrel φ.2 ψ.2

section Line

variable {μ : ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))}

/-- **Value.**  On the line the pairing takes the value `1` or `-1` on the class `1` and the class
with compact support that takes the value `1` on the paths from the negative to the positive
half-line. -/
theorem isUnit_isCupPairing_line
    {β : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 1)) ℤ 0 →ₗ[ℤ]
      compactSupportCohomology ℤ (EuclideanSpace ℝ (Fin 1)) ℤ 1 →ₗ[ℤ] ℤ}
    (hβ : IsCupPairing μ β) :
    IsUnit (β (Submodule.Quotient.mk ⟨fun _ => 1, const_mem_singularCocycles_zero 1⟩)
      (compactSupportCohomology.ι ℤ ℤ 1 {0}
        (relativeCohomology.stepClass ℤ continuous_coordinate coordinate_ne_zero))) := by
  obtain ⟨z, hz, hzμ⟩ := exists_chain (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) μ
    ({0} : Compacts (EuclideanSpace ℝ (Fin 1))).isCompact
  exact (congrArg IsUnit (hβ {0} z ⟨hz, hzμ⟩ ⟨fun _ => 1, const_mem_singularCocycles_zero 1⟩
    ⟨_, singularCoboundary_stepCochain_mem ℤ continuous_coordinate coordinate_ne_zero⟩)).mpr
      (isUnit_cupValue_line hz (hzμ 0 (mem_singleton 0)))

/-- **Non-example.**  Zero is not the pairing of the line. -/
theorem not_isCupPairing_zero :
    ¬IsCupPairing μ (0 : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 1)) ℤ 0 →ₗ[ℤ]
      compactSupportCohomology ℤ (EuclideanSpace ℝ (Fin 1)) ℤ 1 →ₗ[ℤ] ℤ) :=
  fun h => not_isUnit_zero (isUnit_isCupPairing_line h)

end Line

end Published3.CompactSupport
