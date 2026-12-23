import Canon.Lemmas.LambdaLattice.IndexTwoGenerated
import Canon.Lemmas.Links2.FussCatalan.LabelProduct
import Canon.Lemmas.SmallIndexSubfactors.Foundations.Reduction
import Canon.Lemmas.TemperleyLieb.FussCatalan.BoundaryWord
import Canon.Published2.FussCatalan
import Canon.Published2.FussCatalan.Witnesses
import Canon.Subfactor.Extremal.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.StandardInvariantExistence
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism.Sanity

/-!
# Tests for Fuss–Catalan planar algebras and subfactors

* The maps from the diagrams respect units and products, and the loop values determine the
  Fuss–Catalan planar algebra up to isomorphism.
* There are loop values for which the diagrams are a basis, so that the spaces have the dimensions
  `1, 1, 3, 12, …`; for the loop values `1` all spaces are one-dimensional.
* A Fuss–Catalan subfactor of the indices `α` and `β` is extremal of index `α β`, and irreducible.
* A chain `N ⊆ P ⊆ M` of these indices is Fuss–Catalan if its relative commutants contain nothing
  but what the Jones projections and the projections of the intermediate factors generate. For
  `P = M` these are the Temperley–Lieb–Jones subfactors, as those of index two.
* A subfactor of index four that is not irreducible has a planar algebra, but is not Fuss–Catalan.
-/

namespace Published2.FussCatalanSanity

open Module PlanarAlgebraB Subfactor TemperleyLiebB

universe u v w

/-! ### Planar algebras -/

section PlanarAlgebra

variable {k : ℕ} [NeZero k] {a : Fin k → ℂ} {P : ℕ → Type u} [∀ n, Ring (P n)]
  [∀ n, StarRing (P n)] [∀ n, Algebra ℂ (P n)] {incl : ∀ n, P n →ₐ[ℂ] P (n + 1)}
  {Φ : Presentation ℂ P P incl} {Ψ : ∀ n, FussCatalan ℂ a n →ₗ[ℂ] P n}

/-- The maps respect units. -/
theorem map_one (h : IsFussCatalan a Φ Ψ) (n : ℕ) : Ψ n 1 = 1 :=
  (FussCatalanPlanarMorphismSanity.isPlanarMorphism_hom h.isPlanarMorphism n).1

/-- The maps respect products. -/
theorem map_mul (h : IsFussCatalan a Φ Ψ) (n : ℕ) (x y : FussCatalan ℂ a n) :
    Ψ n (x * y) = Ψ n x * Ψ n y :=
  (FussCatalanPlanarMorphismSanity.isPlanarMorphism_hom h.isPlanarMorphism n).2.1 x y

/-- The adjoint of the spaces is conjugate linear. -/
theorem star_smul (h : IsFussCatalan a Φ Ψ) (n : ℕ) (c : ℂ) (x : P n) :
    star (c • x) = starRingEnd ℂ c • star x := by
  obtain ⟨y, rfl⟩ := h.surjective n x
  rw [← map_smul, ← h.map_adjoint, LinearMap.map_smulₛₗ, map_smul, h.map_adjoint]

/-- **The loop values determine the planar algebra.** -/
theorem exists_equiv (h : IsFussCatalan a Φ Ψ) {P' : ℕ → Type v} [∀ n, Ring (P' n)]
    [∀ n, StarRing (P' n)] [∀ n, Algebra ℂ (P' n)] {incl' : ∀ n, P' n →ₐ[ℂ] P' (n + 1)}
    {Φ' : Presentation ℂ P' P' incl'} {Ψ' : ∀ n, FussCatalan ℂ a n →ₗ[ℂ] P' n}
    (h' : IsFussCatalan a Φ' Ψ') (n : ℕ) : ∃ θ : P n ≃⋆ₐ[ℂ] P' n, ∀ x, θ (Ψ n x) = Ψ' n x := by
  have hker : LinearMap.ker (Ψ n) = LinearMap.ker (Ψ' n) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h.map_eq_zero_iff, h'.map_eq_zero_iff]
  let e₁ := (Ψ n).quotKerEquivOfSurjective (h.surjective n)
  let e₂ := (Ψ' n).quotKerEquivOfSurjective (h'.surjective n)
  let e : P n ≃ₗ[ℂ] P' n := e₁.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e₂)
  have he : ∀ x, e (Ψ n x) = Ψ' n x := fun x => by
    have h1 : e₁.symm (Ψ n x) = Submodule.Quotient.mk x := e₁.symm_apply_eq.2 rfl
    show e₂ (Submodule.quotEquivOfEq _ _ hker (e₁.symm (Ψ n x))) = _
    rw [h1]
    rfl
  refine ⟨StarAlgEquiv.ofAlgEquiv (AlgEquiv.ofLinearEquiv e ?_ fun p q => ?_) fun p => ?_, he⟩
  · rw [← map_one h n, he, map_one h' n]
  · obtain ⟨x, rfl⟩ := h.surjective n p
    obtain ⟨y, rfl⟩ := h.surjective n q
    rw [← map_mul h, he, he, he, map_mul h']
  · obtain ⟨x, rfl⟩ := h.surjective n p
    show e (star (Ψ n x)) = star (e (Ψ n x))
    rw [← h.map_adjoint, he, he, h'.map_adjoint]

/-- **For the loop values `1` all spaces are one-dimensional.** -/
theorem finrank_eq_one (h : IsFussCatalan a Φ Ψ) (ha : ∀ i, a i = 1) (n : ℕ) :
    finrank ℂ (P n) = 1 := by
  have h1 : (1 : P n) ≠ 0 := by
    rw [← map_one h n, Ne, h.map_eq_zero_iff]
    intro h0
    have := h0 1
    rw [mul_one, FussCatalan.markovTrace_one] at this
    simp [ha] at this
  refine (finrank_eq_one_iff_of_nonzero' 1 h1).2 fun p => ?_
  obtain ⟨x, rfl⟩ := h.surjective n p
  refine ⟨FussCatalan.markovTrace a n x, ?_⟩
  rw [← map_one h n, ← map_smul, ← sub_eq_zero, ← map_sub, h.map_eq_zero_iff]
  intro y
  rw [FussCatalanLemmas.markovTrace_mul ha, map_sub, map_smul, FussCatalan.markovTrace_one]
  simp [ha]

/-- **The loop values `1`.** The products of the labels of tangles are the Fuss–Catalan planar
algebra with loop values `1`, by the sums of the coefficients of diagrams. -/
theorem exists_isFussCatalan_one (ha : ∀ i, a i = 1) :
    ∃ (Φ : Presentation ℂ (fun _ => ℂ) (fun _ => ℂ) fun _ => AlgHom.id ℂ ℂ)
      (Ψ : ∀ n, FussCatalan ℂ a n →ₗ[ℂ] ℂ), IsFussCatalan a Φ Ψ := by
  obtain ⟨Φ, hΦ⟩ := FussCatalanLemmas.exists_labelProduct ℂ ℂ
  refine ⟨Φ, _, FussCatalanLemmas.isPlanarMorphism_coeffSum ha hΦ, fun n x => ?_,
    fun n c => ⟨c • 1, ?_⟩, fun n x => ?_⟩
  · simp [FussCatalanLemmas.markovTrace_adjoint ha]
  · simp [FussCatalan.markovTrace_one, ha]
  · simp only [FussCatalanLemmas.markovTrace_mul ha, LinearMap.smulRight_apply, smul_eq_mul,
      mul_one]
    refine ⟨fun h y => by rw [h, zero_mul], fun h => ?_⟩
    simpa [FussCatalan.markovTrace_one, ha] using h 1

/-- **Generic loop values.** There are loop values `t > 1` of two colours for which the diagrams
are a basis of the Fuss–Catalan planar algebra, so that its spaces have dimension
`(3 n).choose n / (2 n + 1)`. -/
theorem exists_generic :
    ∃ (t : ℝ) (_ : ∀ n, StarRing (FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n))
      (incl : ∀ n, FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n →ₐ[ℂ]
        FussCatalan ℂ ![(t : ℂ), (t : ℂ)] (n + 1))
      (Φ : Presentation ℂ (fun n => FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n)
        (fun n => FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n) incl),
      1 < t ∧ IsFussCatalan ![(t : ℂ), (t : ℂ)] Φ (fun _ => LinearMap.id) ∧
        ∀ n, (2 * n + 1) * finrank ℂ (FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n) = (3 * n).choose n := by
  obtain ⟨t, ht, hgen⟩ := FussCatalanWitnesses.exists_generic
  have hreal : ∀ i, star (![(t : ℂ), (t : ℂ)] i) = ![(t : ℂ), (t : ℂ)] i := fun i => by
    fin_cases i <;> exact Complex.conj_ofReal t
  obtain ⟨incl, Φ, hΦ⟩ := FussCatalanPlanarMorphismSanity.exists_isPlanarMorphism_id
    ![(t : ℂ), (t : ℂ)]
  let S : ∀ n, StarRing (FussCatalan ℂ ![(t : ℂ), (t : ℂ)] n) := fun n =>
    { star := FussCatalan.adjoint ![(t : ℂ), (t : ℂ)] n
      star_involutive := FussCatalan.adjoint_adjoint
      star_mul := FussCatalan.adjoint_mul hreal
      star_add := map_add _ }
  refine ⟨t, S, incl, Φ, ht,
    ⟨hΦ, fun _ _ => rfl, fun _ => Function.surjective_id, fun n x => ⟨?_, hgen n x⟩⟩, fun n => ?_⟩
  · rintro (rfl : x = 0) y
    rw [zero_mul, map_zero]
  · rw [finrank_eq_nat_card_basis (FussCatalan.basis ℂ ![(t : ℂ), (t : ℂ)] n)]
    exact FussCatalan.natCard_colouredDiagram_two n

end PlanarAlgebra

/-! ### Subfactors -/

section Subfactor

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {α β : ℝ}
  {N P M : VonNeumannAlgebra H}

/-- The inclusion is irreducible if the first relative commutant of a tower is the scalars. -/
theorem isIrreducible_of_forall {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (hJ : IsJonesTower N M T e tr)
    (h : ∀ x ∈ relativeCommutant (T 0) (T 1), ∃ c : ℂ, x = c • 1) : IsIrreducible N M := by
  refine (SmallIndexSubfactors.isIrreducible_iff (isStandardInvariant_towerLattice hJ)).2
    (le_antisymm (fun x hx => ?_) bot_le)
  obtain ⟨c, hc⟩ := h x ((Tower.mem_lattice_alg hJ).1 hx)
  exact StarSubalgebra.mem_bot.2 ⟨c, Subtype.ext (by
    rw [hc, Algebra.algebraMap_eq_smul_one]; rfl)⟩

/-- The index is the product of the two indices, which are positive, and the inclusion is
extremal. -/
theorem jonesIndex_eq (h : IsFussCatalanSubfactor α β N M) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (α * β) ∧ 0 < α ∧ 0 < β ∧
      IsExtremal N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, ⟨⟨-, hext, hpos, hindex⟩, -⟩, -⟩ := h
  have hα : 0 < α := Real.sqrt_pos.1 (pos_of_mul_pos_left hpos (Real.sqrt_nonneg β))
  have hβ : 0 < β := Real.sqrt_pos.1 (pos_of_mul_pos_right hpos (Real.sqrt_nonneg α))
  rw [mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le] at hindex
  exact ⟨hindex, hα, hβ, hext⟩

/-- **A Fuss–Catalan subfactor is irreducible.** -/
theorem isIrreducible (h : IsFussCatalanSubfactor α β N M) : IsIrreducible N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, ⟨⟨hJ, -, hpos, -⟩, -⟩, hΨ⟩ := h
  refine isIrreducible_of_forall hJ fun x hx => ?_
  obtain ⟨y, hy⟩ := hΨ.surjective 1 ⟨x, hx⟩
  have h1 : finrank ℂ (FussCatalan ℂ ![(√α : ℂ), (√β : ℂ)] 1) = 1 := by
    have h2 : 3 * Nat.card (FussCatalan.AdmissibleDiagram 2 1) = 3 :=
      FussCatalan.natCard_colouredDiagram_two 1
    rw [finrank_eq_nat_card_basis (FussCatalan.basis ℂ ![(√α : ℂ), (√β : ℂ)] 1)]
    exact Nat.eq_of_mul_eq_mul_left three_pos h2
  have h0 : (1 : FussCatalan ℂ ![(√α : ℂ), (√β : ℂ)] 1) ≠ 0 := fun h0 => by
    have h3 := FussCatalan.markovTrace_one (a := ![(√α : ℂ), (√β : ℂ)]) (n := 1)
    rw [h0, map_zero, pow_one, Fin.prod_univ_two] at h3
    exact hpos.ne (Complex.ofReal_injective ((Complex.ofReal_zero.trans h3).trans
      (Complex.ofReal_mul (√α) (√β)).symm))
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' 1 h0).1 h1 y
  refine ⟨c, ?_⟩
  rw [map_smul, map_one hΨ] at hy
  exact (congrArg Subtype.val hy).symm

/-- **Bisch–Jones.** A chain `N ⊆ P ⊆ M` with the indices `α` and `β` is Fuss–Catalan if the Jones
projections and the projections of the intermediate factors generate the relative commutants. -/
theorem of_isIntermediateTower (hP : P.IsIIOneFactor) (hα : 0 < α) (hβ : 0 < β)
    (hPN : VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal α)
    (hMP : VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal β) {B : Type w} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} (hI : IsIntermediateTower N P M T e tr Q f)
    (hgen : ∀ n, relativeCommutant (T 0) (T n) ≤
      StarAlgebra.adjoin ℂ {x | ∃ j, 1 ≤ j ∧ j < n ∧ (x = e j ∨ x = f j)}) :
    IsFussCatalanSubfactor α β N M := by
  have hJ := hI.1
  have hα' : √α ^ 2 = α := Real.sq_sqrt hα.le
  have hβ' : √β ^ 2 = β := Real.sq_sqrt hβ.le
  have hirr : IsIrreducible N M := isIrreducible_of_forall hJ fun x hx => by
    have h0 : x ∈ (⊥ : StarSubalgebra ℂ B) := by
      refine StarAlgebra.adjoin_le ?_ (hgen 1 hx)
      rintro _ ⟨j, hj, hj', -⟩
      omega
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.1 h0
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  have hext := SmallIndexSubfactors.isExtremal_of_isIrreducible hirr hJ.isIIOneFactor_fst
    hJ.isIIOneFactor_snd hJ.index_ne_top
  rw [← hα'] at hPN
  rw [← hβ'] at hMP
  have hindex := Intermediate.jonesIndex_eq_sq hJ.isIIOneFactor_fst hP hJ.isIIOneFactor_snd
    hI.2.2.1 hI.2.2.2.1 hPN hMP
  obtain ⟨incl, Φ, hΦ⟩ := FussCatalanWitnesses.exists_planarAlgebra hJ hext
    (mul_pos (Real.sqrt_pos.2 hα) (Real.sqrt_pos.2 hβ)) (mul_comm (√β) (√α) ▸ hindex)
  obtain ⟨Ψ, hΨ, hstar, hker, hrange⟩ := FussCatalanWitnesses.exists_morphism hP
    (Real.sqrt_pos.2 hα) (Real.sqrt_pos.2 hβ) hPN hMP hI hΦ
  refine ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hΦ, hΨ, hstar, fun n x => ?_, hker⟩
  obtain ⟨y, hy⟩ := hrange n x (hgen n x.2)
  exact ⟨y, Subtype.ext hy⟩

/-- **Temperley–Lieb–Jones subfactors** are the Fuss–Catalan subfactors with `P = M`. -/
theorem of_isTemperleyLiebJones (h : IsTemperleyLiebJones N M) (hα : 0 < α)
    (hindex : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal α) :
    IsFussCatalanSubfactor α 1 N M := by
  obtain ⟨𝔄, _, _, _, _, G, hG, hGT⟩ := h
  obtain ⟨hN, hM, hle, hfin⟩ := SmallIndexSubfactors.isIIOneFactor_of_standardInvariant hG
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hle hfin
  have hMM : VonNeumannAlgebra.jonesIndex M M = ENNReal.ofReal 1 := by
    rw [jonesIndex_self hM.2.2, ENNReal.ofReal_one]
  obtain ⟨Q, f, hI⟩ := Intermediate.exists_isIntermediateTower hM hle le_rfl one_pos
    (Real.sqrt_pos.2 hα) (by rw [Real.sq_sqrt hα.le, hindex]) (by rw [one_pow, hMM]) hJ
  refine of_isIntermediateTower hM hα one_pos hindex hMM hI fun n x hx => ?_
  have hT := SmallIndexSubfactors.isTemperleyLiebJones_of_isomorphic
    (SmallIndexSubfactors.standardInvariant_isomorphic hG (isStandardInvariant_towerLattice hJ)) hGT
  have hU : x ∈ Tower.relativeCommutantUnion T :=
    Tower.relativeCommutant_le_iSup hJ.isAlgebraic 0 n hx
  have h1 : (⟨x, hU⟩ : Tower.relativeCommutantUnion T) ∈ (Tower.lattice hJ).alg 0 n := hx
  rw [hT 0 n] at h1
  have h2 : x ∈ (StarAlgebra.adjoin ℂ {y | ∃ k, 0 < k ∧ k < n ∧ y = (Tower.lattice hJ).e k}).map
      (StarSubalgebra.subtype (Tower.relativeCommutantUnion T)) :=
    StarSubalgebra.mem_map.2 ⟨_, h1, rfl⟩
  rw [StarAlgHom.map_adjoin] at h2
  refine StarAlgebra.adjoin_mono ?_ h2
  rintro _ ⟨_, ⟨k, hk, hk', rfl⟩, rfl⟩
  exact ⟨k, hk, hk', Or.inl rfl⟩

/-- **A subfactor of index two** is Fuss–Catalan of the indices `2` and `1`. -/
theorem exists_index_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), VonNeumannAlgebra.jonesIndex N M = 2 ∧
        IsFussCatalanSubfactor 2 1 N M := by
  obtain ⟨hN, hM, h2⟩ := VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine
  have hle := GroupVonNeumann.fixedVN_le GroupVonNeumann.posAffine
  refine ⟨_, _, _, _, _, _, h2, of_isTemperleyLiebJones ?_ two_pos (by rw [h2]; norm_num)⟩
  obtain ⟨u, -, -, -, -, hu⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  have hirr : IsIrreducible (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) := by
    refine ⟨hle, fun x hx hxN => ?_⟩
    obtain ⟨c, hc⟩ := hu ⟨x, hx⟩ fun n hn =>
      Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hxN n hn).symm
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨𝔄, _, _, _, _, G, -, hG⟩ :=
    exists_isStandard_isStandardInvariant hN hM hle (by rw [h2]; exact ENNReal.ofNat_ne_top)
  refine (SmallIndexSubfactors.isTemperleyLiebJones_iff hG).2
    (G.isTemperleyLiebJones_of_modulus_sq_eq_two ?_
      ((SmallIndexSubfactors.isIrreducible_iff hG).1 hirr))
  have hd := SmallIndexSubfactors.jonesIndex_eq_modulus_sq hG
  rw [h2] at hd
  have := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at this
  simpa using this.symm

/-- **A subfactor that is not Fuss–Catalan.** There is a subfactor of index four with a planar
algebra that is not Fuss–Catalan for any indices. -/
theorem exists_not_isFussCatalanSubfactor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (incl : ∀ n, relativeCommutant (T 0) (T n) →ₐ[ℂ] relativeCommutant (T 0) (T (n + 1)))
      (Φ : Presentation ℂ (fun n => relativeCommutant (T 0) (T n))
        (fun n => relativeCommutant (T 0) (T n)) incl),
      IsTowerPlanarAlgebra N M 2 T e tr Φ ∧ ∀ α β, ¬ IsFussCatalanSubfactor α β N M := by
  obtain ⟨N, M, hN, hM, h4, hext, hirr⟩ :=
    exists_isIIOneFactor_isExtremal_not_isIrreducible
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM
    hext.2.2.1 (by rw [h4]; exact ENNReal.ofNat_ne_top)
  obtain ⟨incl, Φ, hΦ⟩ := FussCatalanWitnesses.exists_planarAlgebra hJ hext two_pos
    (by rw [h4]; norm_num)
  exact ⟨_, _, _, _, N, M, B, i₁, i₂, i₃, i₄, T, e, tr, incl, Φ, hΦ,
    fun α β h => hirr (isIrreducible h)⟩

end Subfactor

end Published2.FussCatalanSanity
