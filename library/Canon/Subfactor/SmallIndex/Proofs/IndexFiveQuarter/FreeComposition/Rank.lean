/-
The levels of a free composition are the least possible ones.
-/
import Canon.Lemmas.Subfactor.SmallIndex.DimensionBound
import Canon.Lemmas.TemperleyLieb.FussCatalanCount
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.LevelTwo

/-!
# The dimensions of the levels of a free composition

An inclusion with an intermediate factor contains the Fuss–Catalan algebras modulo their
negligible elements in its relative commutants, and a free composition has nothing else. So when
its relative commutants are not larger than those of a free composition with the same indices, it
has the standard invariant of that free composition.

## Main results

* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.haveIsomorphic_of_finrank_le`
* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.exists_orthogonal_projection`
-/

open Module PlanarAlgebraB TemperleyLiebB
open _root_.Subfactor

universe u v w x y

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor.Intermediate (normE normF)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H} {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The lattice of any Jones tower is isomorphic to each standard invariant. -/
theorem isomorphic_lattice_of_isStandardInvariant {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hJ : IsJonesTower N M T e tr)
    (hG : IsStandardInvariant N M G) : (Tower.lattice hJ).Isomorphic G := by
  obtain ⟨-, B₁, _, _, _, _, T₁, e₁, tr₁, hJ₁, φ, hφ⟩ := hG
  refine Tower.isomorphic_of_realisations hJ hJ₁ (StarAlgEquiv.refl ℂ _)
    ⟨fun _ _ _ => Iff.rfl, fun _ => rfl,
      fun i j y _ hz => Tower.tr_lattice_condR_mul hJ i j y hz, fun i => ?_⟩ φ hφ
  obtain ⟨n, a, b, hab⟩ := Tower.exists_isBasisPairAt hJ.isAlgebraic i
  exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j z => Tower.lattice_condL hJ hab j z⟩

/-- The relative commutants of any Jones tower have the dimensions of the boxes of each standard
invariant. -/
theorem finrank_relativeCommutant_eq {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hJ : IsJonesTower N M T e tr)
    (hG : IsStandardInvariant N M G) (i j : ℕ) :
    finrank ℂ (relativeCommutant (T i) (T j)) = finrank ℂ (G.alg i j) := by
  rw [← (Tower.latticeAlgEquiv hJ.isAlgebraic i j).finrank_eq]
  exact (isomorphic_lattice_of_isStandardInvariant hJ hG).finrank_alg_eq i j

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N' M' : VonNeumannAlgebra K} {a b : ℝ}

/-- **Free compositions are the least.** An extremal inclusion with an intermediate factor whose
boxes are not larger than those of a free composition with the same indices has the standard
invariant of that free composition. -/
theorem IsFreeComposition.haveIsomorphic_of_finrank_le (h : IsFreeComposition a b N' M')
    (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNP : N ≤ P)
    (hPM : P ≤ M) (ha : 0 < a) (hb : 0 < b)
    (hPN : VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal (a ^ 2)) (hext : IsExtremal N M)
    {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G)
    {𝔅 : Type y} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {G' : CommutingSquareLattice 𝔅} (hG' : IsStandardInvariant N' M' G')
    (hle : ∀ n, finrank ℂ (G.alg 0 n) ≤ finrank ℂ (G'.alg 0 n)) :
    HaveIsomorphicStandardInvariants N M N' M' := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hΦ, hmor, hstar, hker⟩ :=
    exists_planarMorphism hN hP hM hNP hPM ha hb hPN hMP hext
  obtain ⟨B', _, _, _, _, T', e', tr', incl', Φ', Ψ', hI'⟩ := h
  have hJ := hΦ.1.1
  have hJ' := hI'.planar.1.1
  have hsurj : ∀ k, Function.Surjective (Ψ k) := fun k => by
    have := hJ.finite_relativeCommutant k
    have hk : LinearMap.ker (Ψ k) = LinearMap.ker (Ψ' k) := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hker, hI'.map_eq_zero_iff]
    have hr : finrank ℂ (LinearMap.range (Ψ k)) = finrank ℂ (relativeCommutant (T' 0) (T' k)) := by
      rw [← (LinearMap.quotKerEquivRange (Ψ k)).finrank_eq, hk,
        (LinearMap.quotKerEquivRange (Ψ' k)).finrank_eq,
        LinearMap.range_eq_top.2 (hI'.surjective k), finrank_top]
    refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) ?_))
    rw [hr, finrank_relativeCommutant_eq hJ hG, finrank_relativeCommutant_eq hJ' hG']
    exact hle k
  have hI : IsFussCatalanImage a b N M T e tr Φ Ψ := ⟨hΦ, hmor, hstar, hker, hsurj⟩
  obtain ⟨𝔄₁, i₁, i₂, i₃, i₄, G₁, hG₁⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
  obtain ⟨𝔅₁, j₁, j₂, j₃, j₄, G₂, hG₂⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top
  exact ⟨𝔄₁, 𝔅₁, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G₁, G₂, hG₁, hG₂,
    ((isomorphic_lattice_of_isStandardInvariant hJ hG₁).symm.trans
      (hI.isomorphic_lattice hI')).trans (isomorphic_lattice_of_isStandardInvariant hJ' hG₂)⟩

/-- **The second level of a free composition** has dimension at most three and holds, next to the
Jones projection and orthogonal to it, a projection of trace `a⁻² - (a b)⁻²`. -/
theorem IsFreeComposition.exists_orthogonal_projection (h : IsFreeComposition a b N' M')
    (ha : 0 < a) (hb : 0 < b) :
    ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (g : B),
      IsJonesTower N' M' T e tr ∧ g ∈ relativeCommutant (T 0) (T 2) ∧ IsStarProjection g ∧
      e 1 * g = 0 ∧ tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) ∧
      tr g = (((a ^ 2)⁻¹ - ((a * b) ^ 2)⁻¹ : ℝ) : ℂ) ∧
      finrank ℂ (relativeCommutant (T 0) (T 2)) ≤ 3 := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Φ, Ψ, hI⟩ := h
  have hR := Intermediate.blockRelations ha hb
  have hJ := hI.planar.1.1.isAlgebraic
  have hte : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ) := by
    obtain ⟨r, hr, hre⟩ := hJ.exists_tau_pos
    have h1 := hI.planar.1.1.jonesIndex_eq
    rw [hI.planar.1.2.2.2, hre, Complex.ofReal_re,
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (inv_pos.2 hr).le] at h1
    rw [hre, h1, inv_inv]
  have hE : (Ψ 2 (normE a b 2 0) : B) = e 1 := hI.map_normE ha hb
  have hF : tr (Ψ 2 (normF a b 2 0) : B) = (((a ^ 2)⁻¹ : ℝ) : ℂ) := hI.tr_map_normF ha hb
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr,
    Ψ 2 (normF a b 2 0) - e 1, hI.planar.1.1,
    sub_mem (Ψ 2 _).2 (hE ▸ (Ψ 2 (normE a b 2 0)).2), ⟨?_, ?_⟩, ?_, hte, ?_, ?_⟩
  · show _ * _ = _
    have hff : (Ψ 2 (normF a b 2 0) : B) * Ψ 2 (normF a b 2 0) = Ψ 2 (normF a b 2 0) := by
      rw [← MulMemClass.coe_mul, ← hI.map_mul, (hR.family 2).f_mul_f 0 one_pos]
    have hfe : (Ψ 2 (normF a b 2 0) : B) * e 1 = e 1 := by
      rw [← hE, ← MulMemClass.coe_mul, ← hI.map_mul, (hR.family 2).f_mul_e 0 one_pos]
    have hef : e 1 * (Ψ 2 (normF a b 2 0) : B) = e 1 := by
      rw [← hE, ← MulMemClass.coe_mul, ← hI.map_mul, (hR.family 2).e_mul_f 0 one_pos]
    rw [mul_sub, sub_mul, sub_mul, hff, hfe, hef, hJ.e_mul_self 0, sub_self, sub_zero]
  · show star _ = _
    rw [star_sub, (hJ.e_isStarProjection 0).isSelfAdjoint.star_eq, ← StarMemClass.coe_star,
      ← hI.map_adjoint, (hR.adjoint_gen 2 0 one_pos).2]
  · rw [mul_sub, hJ.e_mul_self 0, ← hE, ← MulMemClass.coe_mul, ← hI.map_mul,
      (hR.family 2).e_mul_f 0 one_pos, sub_self]
  · rw [map_sub, hF, hte, Complex.ofReal_sub]
  · have : Module.Finite ℂ (FussCatalan ℂ ![(b : ℂ), (a : ℂ)] 2) :=
      Module.Finite.of_basis (FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] 2)
    rw [← finrank_top ℂ (relativeCommutant (T 0) (T 2)),
      ← LinearMap.range_eq_top.2 (hI.surjective 2)]
    exact (LinearMap.finrank_range_le _).trans_eq (FussCatalan.finrank_two_two _)

end FarTopology.Subfactor.FreeComposition
