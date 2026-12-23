/-
Free compositions: subfactors whose relative commutants are the Fuss–Catalan algebras modulo
their negligible elements.
-/
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Image
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra.Proofs
import Canon.Lemmas.TopologicalTheories.Subfactor.FreeComposition.Morphism
import Canon.Lemmas.Subfactor.Intermediate.Generation
import Canon.Subfactor.Extremal.Proofs
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant

/-!
# Free compositions of subfactors

For every chain `N ⊆ P ⊆ M` of factors of type II₁ with `N ⊆ M` extremal the Fuss–Catalan planar
subalgebra of its planar algebra is a subfactor planar algebra, so it is the planar algebra of an
extremal subfactor: the free composition of the Temperley–Lieb–Jones subfactors of indices `b²`
and `a²`. All free compositions with the same `a`, `b` have isomorphic standard invariants.

## Main definitions

* `FarTopology.Subfactor.FreeComposition.IsFreeComposition`

## Main results

* `FarTopology.Subfactor.FreeComposition.exists_realisation`
* `FarTopology.Subfactor.FreeComposition.exists_planarMorphism`
* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.haveIsomorphicStandardInvariants`
-/

open PlanarAlgebraB TemperleyLiebB
open scoped ENNReal

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor

universe u v w

/-- The inclusion `N ⊆ M` is a free composition with loop values `b`, `a`: the planar algebra of
one of its Jones towers is the Fuss–Catalan planar algebra modulo negligible elements. -/
def IsFreeComposition {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : ℝ) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
    (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
    (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl)
    (Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)),
    IsFussCatalanImage a b N M T e tr Φ Ψ

/-- **Universality of free compositions.** Free compositions with the same loop values have
isomorphic standard invariants. -/
theorem IsFreeComposition.haveIsomorphicStandardInvariants {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {a b : ℝ} {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} (h : IsFreeComposition a b N M)
    (h' : IsFreeComposition a b P Q) : HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  obtain ⟨B', _, _, _, _, T', e', tr', incl', Φ', Ψ', hI'⟩ := h'
  have hJ := hI.planar.1.1
  have hJ' := hI'.planar.1.1
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
  obtain ⟨𝔅, j₁, j₂, j₃, j₄, G', hG'⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top
  refine ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG', ?_⟩
  obtain ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hJ₁, φ, hφ⟩ := hG
  obtain ⟨-, B₂, _, _, _, _, T₂, e₂, tr₂, hJ₂, φ', hφ'⟩ := hG'
  refine (Tower.isomorphic_of_realisations hJ₁ hJ φ hφ (StarAlgEquiv.refl ℂ _)
    ⟨fun _ _ _ => Iff.rfl, fun _ => rfl,
      fun i j y _ hz => Tower.tr_lattice_condR_mul hJ i j y hz, fun i => ?_⟩).trans
    ((hI.isomorphic_lattice hI').trans
      (Tower.isomorphic_of_realisations hJ' hJ₂ (StarAlgEquiv.refl ℂ _)
        ⟨fun _ _ _ => Iff.rfl, fun _ => rfl,
          fun i j y _ hz => Tower.tr_lattice_condR_mul hJ' i j y hz, fun i => ?_⟩ φ' hφ'))
  · obtain ⟨n, x, y, hxy⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
    exact ⟨n, x, y, hxy.1, hxy.2.1, hxy.2.2, fun j z => Tower.lattice_condL hJ hxy j z⟩
  · obtain ⟨n, x, y, hxy⟩ := Tower.exists_isBasisPairAt hJ'.isAlgebraic i
    exact ⟨n, x, y, hxy.1, hxy.2.1, hxy.2.2, fun j z => Tower.lattice_condL hJ' hxy j z⟩

/-- A free composition with positive loop values is extremal of index `(a b)²`. -/
theorem IsFreeComposition.isExtremal_and_index {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {a b : ℝ} {N M : VonNeumannAlgebra H}
    (h : IsFreeComposition a b N M) :
    IsExtremal N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((a * b) ^ 2) := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  exact ⟨hI.planar.1.2.1, hI.planar.1.2.2.2⟩

/-- **Realisation.** A morphism of the Fuss–Catalan planar algebra into the planar algebra of a
tower with the negligible elements as kernel gives a free composition, whose level `k` is the
image of the morphism. -/
theorem exists_realisation {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {a b : ℝ} {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ}
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl}
    {Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)}
    (hΦ : IsTowerPlanarAlgebra N M (a * b) T e tr Φ)
    (hM : FussCatalan.IsPlanarMorphism ![(b : ℂ), (a : ℂ)] Φ Ψ)
    (hstar : ∀ k x, Ψ k (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k x) = star (Ψ k x))
    (hker : ∀ k x, Ψ k x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] k
      (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k y * x) = 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N' M' : VonNeumannAlgebra K) (B' : Type) (_ : Ring B') (_ : StarRing B') (_ : Algebra ℂ B')
      (_ : StarModule ℂ B') (T' : ℕ → StarSubalgebra ℂ B') (e' : ℕ → B') (tr' : B' →ₗ[ℂ] ℂ)
      (incl' : ∀ k, relativeCommutant (T' 0) (T' k) →ₐ[ℂ] relativeCommutant (T' 0) (T' (k + 1)))
      (Φ' : Presentation ℂ (fun k => relativeCommutant (T' 0) (T' k))
        (fun k => relativeCommutant (T' 0) (T' k)) incl')
      (Ψ' : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T' 0) (T' k)),
      IsFussCatalanImage a b N' M' T' e' tr' Φ' Ψ' := by
  obtain ⟨S, ι, Φ₀, g, hS, hloop, hg, hsurj, hbox, hW⟩ := exists_image_presentation hΦ hM hstar
  obtain ⟨K, _, _, _, N', M', B', _, _, _, _, T', e', tr', inclT, Φ', Ω, -, -, -, -, -, -, -, hΦ',
    hbox', hhom⟩ := exists_extremal_subfactor_of_isSubfactorPlanarAlgebra_proved Φ₀ hS (a * b)
      hΦ.1.2.2.1 hloop
  let Ψ' : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T' 0) (T' k) :=
    fun k => ((Ω k).symm.toAlgEquiv.toLinearMap).comp (g k)
  refine ⟨K, inferInstance, inferInstance, inferInstance, N', M', B', inferInstance,
    inferInstance, inferInstance, inferInstance, T', e', tr', inclT, Φ', Ψ',
    hΦ', ⟨?_, fun n w hw => ?_⟩, fun k x => ?_, fun k x => ?_, fun k => ?_⟩
  · show (Ω 0).symm (g 0 1) = 1
    rw [show g 0 1 = 1 from Subtype.ext ((hg 0 1).trans hM.1), _root_.map_one]
  · show (Ω n).symm (g n (FussCatalan.tangleValue _ w hw)) = _
    rw [← FussCatalan.tangleMap_ofWord, hW]
    refine (hhom n _).trans ?_
    rw [TangleB.relabel_relabel]
    refine congrArg (fun f => Φ'.toFun n (MonoidAlgebra.of ℂ _
      (TangleB.relabel f (TangleB.ofWord w hw)))) (funext fun j => funext fun l => ?_)
    show (Ω j).symm (Φ₀.toFun j _) = (Ω j).symm (g j l)
    rw [hbox]
  · show (Ω k).symm (g k _) = star ((Ω k).symm (g k x))
    rw [← map_star, show g k (FussCatalan.adjoint _ k x) = star (g k x) from
      Subtype.ext ((hg k _).trans ((hstar k x).trans (congrArg star (hg k x).symm)))]
  · rw [← hker k x]
    show (Ω k).symm (g k x) = 0 ↔ _
    refine (EmbeddingLike.map_eq_zero_iff).trans ?_
    rw [Subtype.ext_iff, hg]
    rfl
  · exact (Ω k).symm.surjective.comp (hsurj k)

/-- **The morphism of a chain.** For a chain `N ⊆ P ⊆ M` with `N ⊆ M` extremal some Jones tower
carries a planar algebra to which the Fuss–Catalan planar algebra maps, respecting adjoints, with
the negligible elements as kernel. -/
theorem exists_planarMorphism {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N P M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hPN : VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal (a ^ 2)) (hext : IsExtremal N M) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) incl)
      (Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)),
      IsTowerPlanarAlgebra N M (a * b) T e tr Φ ∧
      FussCatalan.IsPlanarMorphism ![(b : ℂ), (a : ℂ)] Φ Ψ ∧
      (∀ k x, Ψ k (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k x) = star (Ψ k x)) ∧
      ∀ k x, Ψ k x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] k
        (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k y * x) = 0 := by
  obtain ⟨B, _, _, _, _, T, e, tr, Q, f, hJ, hI⟩ :=
    Intermediate.exists_tower hN hP hM hNP hPM ha hb hPN hMP
  obtain ⟨incl, E', E, Φ, hincl, hE', hE, -, hSph, hC, hbox, hjones, hclose, -, htr, -⟩ :=
    (exists_presentation_relativeCommutant_proved N M hN hM (hNP.trans hPM) hext (a * b)
      (mul_pos ha hb) (Intermediate.jonesIndex_eq_sq hN hP hM hNP hPM hPN hMP)).2 B T e tr hJ
  have hΦ : IsTowerPlanarAlgebra N M (a * b) T e tr Φ :=
    ⟨⟨hJ, hext, mul_pos ha hb, Intermediate.jonesIndex_eq_sq hN hP hM hNP hPM hPN hMP⟩,
      ⟨⟨hC.1.1, hC.1.2.1⟩, hC, hSph⟩, fun k x => ⟨hbox k x, hincl k x, htr k x⟩, hjones,
      E', E, hE', hE, hclose⟩
  obtain ⟨ρ, hs, hρ⟩ :=
    Intermediate.exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI
  obtain rfl : ρ = Intermediate.blockRho a b := funext fun k => (hρ k).trans rfl
  have hτ := Intermediate.tr_e_one_eq hP hNP hPM hPN hMP hJ
  have hR := Intermediate.blockRelations ha hb
  obtain ⟨π, hπ⟩ := hR.exists_hom ha hb hJ.isAlgebraic hs hτ rfl
  have hgens : ∀ n, ∀ j < n - 1, π n (Intermediate.normE a b n j) = e (j + 1) ∧
      π n (Intermediate.normF a b n j) = f (j + 1) := fun n j hj =>
    (Intermediate.hom_norm_iff ha hb n (π n)).1 (hπ n (by omega)).2.2.1 j hj
  let Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k) :=
    fun k =>
      { toFun := fun x =>
          ⟨π k x, Intermediate.hom_mem_relativeCommutant hR hJ.isAlgebraic hs hgens k x⟩
        map_add' := fun x y => Subtype.ext (map_add (π k) x y)
        map_smul' := fun c x => Subtype.ext (map_smul (π k) c x) }
  have hker : ∀ k x, Ψ k x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] k
      (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k y * x) = 0 := fun k x => by
    rw [← hom_eq_zero_iff hR hJ.isAlgebraic.tr_one
      (fun n hn => (hπ n hn).2.2.2.2.2.2.2.1) k x]
    exact Subtype.ext_iff.trans Iff.rfl
  have hstar : ∀ k x, Ψ k (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k x) = star (Ψ k x) := by
    intro k x
    rcases k with _ | k
    · have hx : x ∈ FussCatalanWords.wordAlg ℂ (Intermediate.normE a b 0)
          (Intermediate.normF a b 0) 0 := by rw [hR.generate 0]; exact Algebra.mem_top
      rw [FussCatalanWords.wordAlg, show FussCatalanWords.gens (Intermediate.normE a b 0)
          (Intermediate.normF a b 0) 0 = ∅ from Set.eq_empty_of_forall_notMem
            fun _ ⟨j, hj, _⟩ => j.not_lt_zero hj, Algebra.adjoin_empty, Algebra.mem_bot] at hx
      obtain ⟨r, rfl⟩ := hx
      have h1 : FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] 0 1 = 1 := by
        have := hR.adjoint_mul 0 (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] 0 1) 1
        rw [mul_one, hR.adjoint_adjoint, mul_one] at this
        exact this.symm
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smulₛₗ, h1, map_smul, map_smul, star_smul]
      refine Subtype.ext ?_
      show starRingEnd ℂ r • π 0 1 = starRingEnd ℂ r • star (π 0 1)
      rw [_root_.map_one, star_one]
    · exact Subtype.ext ((hπ (k + 1) k.succ_pos).2.1 x)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, incl, Φ, Ψ, hΦ,
    isPlanarMorphism_of_hom hR ha hb hJ.isAlgebraic hs hτ hgens hΦ Ψ fun _ _ => rfl,
    hstar, hker⟩

/-- **Free compositions exist.** The Fuss–Catalan planar subalgebra of a chain `N ⊆ P ⊆ M` with
`N ⊆ M` extremal is realised by a free composition, whose relative commutants are not larger
than those of `N ⊆ M`. -/
theorem exists_isFreeComposition {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N P M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hPN : VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal (a ^ 2)) (hext : IsExtremal N M) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N' M' : VonNeumannAlgebra K), IsFreeComposition a b N' M' := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hΦ, hmor, hstar, hker⟩ :=
    exists_planarMorphism hN hP hM hNP hPM ha hb hPN hMP hext
  obtain ⟨K, i₁, i₂, i₃, N', M', B', j₁, j₂, j₃, j₄, T', e', tr', incl', Φ', Ψ', hI'⟩ :=
    exists_realisation hΦ hmor hstar hker
  exact ⟨K, i₁, i₂, i₃, N', M', B', j₁, j₂, j₃, j₄, T', e', tr', incl', Φ', Ψ', hI'⟩

end FarTopology.Subfactor.FreeComposition
