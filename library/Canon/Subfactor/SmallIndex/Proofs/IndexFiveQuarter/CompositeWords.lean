import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.EvenCount
import Canon.Lemmas.Subfactor.FiniteIndexConverse
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.BoxDims
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeAlternative
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.CompositeBimodules

/-!
# The word data of a composite of indices `φ ^ 2` and `2`

For factors `N ≤ P ≤ M` of type II₁ with `N ⊆ M` irreducible, `[P : N] = φ ^ 2` and `[M : P] = 2`,
some word data either have no coincidence or a first coincidence at most three, and compute the
dimensions of the box spaces of every standard invariant of `N ⊆ M`.

## Main results

* `FarTopology.Subfactor.exists_wordData_finrank_alg`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat
  CategoryTheory.Semisimple
open _root_.Subfactor
open VonNeumannAlgebra (jonesIndex)

universe v u

namespace FarTopology.Subfactor

attribute [local instance] Abelian.hasFiniteBiproducts

section Setting

variable {B : Type u} [Ring B] [Algebra ℂ B] [Nontrivial B] {P' Mm : Subalgebra ℂ B}
  {N₀ : Subalgebra ℂ ↥P'} {δ : ℝ}

/-- The word data of a composite pair in a copy of `N ⊆ M` compute the dimensions of the box
spaces. -/
theorem IsWordDataOf.finrank_alg_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant N M G)
    (S : CompositeSetting P' Mm N₀ δ) (φ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥Mm)
    (hφ : ∀ x, φ x ∈ N₀.map (Subalgebra.inclusion S.le) ↔
      x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    {g τ : BimodCatB ℂ ↥P'}
    (h : IsCompositePair ℂ (IsEvenBimodule P')
      (rightRank (TensorPowerSucc.traceRestrict P' S.tr)) Real.goldenRatio (overBimod S.le)
      (inducedBimod N₀) g τ)
    {W : WordData (SimpleClass (EvenBimod P'))}
    (hW : IsWordDataOf S.tr ⟨g, h.selfAdjoint_g.prop⟩ ⟨τ, h.selfAdjoint_tau.prop⟩ W) (k : ℕ) :
    finrank ℂ (G.alg 0 (k + 1)) = W.boxCount (k + 1) := by
  have hc : ∀ z : ↥P', (∀ a : ↥P', a * z = z * a) → ∃ w : ℂ, z = w • (1 : ↥P') := fun z hz =>
    S.irreducible_N z fun a _ => hz a
  obtain ⟨hT, hS⟩ := isTensor_isSemisimple_bimodClass P' (IsEvenBimodule P')
    (isEvenBimodule_le_summandOfPowers P') (isEvenBimodule_inclusionBimodule P') S.F_mem
    S.F_mul_left S.F_mul_right S.b S.bs S.b_sum S.bs_sum S.schur hc
  have : IsTensor ℂ (EvenBimod P') := hT
  have : IsSemisimple (EvenBimod P') := hS
  have hpair := h.isWordPair S.F_mem S.F_mul_left S.F_mul_right S.b S.bs S.b_sum S.bs_sum S.tr
    hc S.schur
  have := hpair.simple_g
  have := hpair.simple_τ
  have : Simple (𝟙_ (EvenBimod P')) := simple_of_finrank_end_eq_one ℂ _ (by
    exact (InducedCategory.homLinearEquiv (R := ℂ) (X := (𝟙_ (IsEvenBimodule P').FullSubcategory))
      (Y := (𝟙_ (IsEvenBimodule P').FullSubcategory))).finrank_eq.trans h.finrank_end_unit)
  obtain ⟨eX⟩ := h.iso_unit_g
  obtain ⟨eY⟩ := h.iso_unit_tau
  let X : EvenBimod P' := ⟨overBimod S.le,
    h.prop_of_iso eX.symm (h.prop_biprod h.prop_unit h.selfAdjoint_g.prop)⟩
  let Y : EvenBimod P' := ⟨inducedBimod N₀,
    h.prop_of_iso eY.symm (h.prop_biprod h.prop_unit h.selfAdjoint_tau.prop)⟩
  rw [← hW.finrank_unit_hom_iterate (X := X) (Y := Y) eX eY (k + 1)]
  exact finrank_alg_succ_eq_finrank_unit_hom hG φ hφ S.E_mem S.E_mul_left S.E_mul_right S.c S.cs
    S.c_sum S.cs_sum k

end Setting

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H}

/-- The algebra of `A 0 0` is the scalars. -/
theorem finrank_alg_zero {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (G : CommutingSquareLattice 𝔄) : finrank ℂ (G.alg 0 0) = 1 := by
  have := G.nontrivial
  rw [G.alg_eq_bot 0 0 le_rfl]
  show finrank ℂ (⊥ : StarSubalgebra ℂ 𝔄).toSubalgebra = 1
  rw [StarSubalgebra.bot_toSubalgebra, Subalgebra.finrank_bot]

/-- **The box dimensions of a composite.** -/
theorem exists_wordData_finrank_alg (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (hirr : IsIrreducible N M)
    (hPN : jonesIndex N P = ENNReal.ofReal (Real.goldenRatio + 1)) (hMP : jonesIndex P M = 2) :
    ∃ (I : Type (u + 1)) (W : WordData I), ((∀ k, W.NoCoincidence k) ∨
        ∃ k, k + 1 ≤ 3 ∧ W.NoCoincidence (k + 1) ∧ W.a (2 * (k + 1)) = W.b (2 * (k + 1))) ∧
      ∀ {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
        (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G →
        ∀ n, finrank ℂ (G.alg 0 n) = W.boxCount n := by
  obtain ⟨M₁, e, hbc, S, g, τ, h⟩ := exists_compositeBimodules hN hP hM hNP hPM hirr hPN hMP
  let P' : Subalgebra ℂ M₁.toSubalgebra := Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra
  let Mm : Subalgebra ℂ M₁.toSubalgebra := Subalgebra.comap M₁.toSubalgebra.val M.toSubalgebra
  obtain ⟨τ₁, hτ₁⟩ := hbc.isIIOneFactor.2.2
  have hPM₁ : P ≤ M₁ := hPM.trans hbc.le
  have : Nontrivial H := nontrivial_of_isTrace hτ₁
  have : Nontrivial M₁.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h : (0 : H →L[ℂ] H) = 1)⟩⟩
  have hfin : jonesIndex P M₁ ≠ ⊤ :=
    VonNeumannAlgebra.jonesIndex_ne_top_of_finite_comap hbc.isIIOneFactor.1 hPM₁ hτ₁
      ⟨⟨(Set.finite_range S.bs).toFinset, by
        rw [eq_top_iff]
        intro x _
        rw [← S.bs_sum x]
        refine Submodule.sum_mem _ fun j _ => ?_
        exact Submodule.smul_mem _ (⟨_, S.F_mem (x * S.b j)⟩ : ↥P')
          (Submodule.subset_span (by simp))⟩⟩
  obtain ⟨W, hW, halt⟩ := exists_wordData_of_isCompositePair P M₁ hP hbc.isIIOneFactor hPM₁ hfin
    S.F_mem S.F_mul_left S.F_mul_right S.b S.bs S.b_sum S.bs_sum S.tr_mul_comm S.tr_F S.tr_one
    S.ranked h
  refine ⟨SimpleClass (EvenBimod P'), W, halt, fun {𝔄} _ _ _ _ G hG n => ?_⟩
  cases n with
  | zero =>
    rw [finrank_alg_zero, WordData.boxCount, Function.iterate_zero_apply,
      Finsupp.single_eq_same]
  | succ k =>
    let φ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥Mm :=
      { toFun := fun x => ⟨⟨x, hbc.le x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    refine hW.finrank_alg_succ hG S φ (fun x => ⟨?_, fun hx => ?_⟩) h k
    · rintro ⟨y, hy, hxy⟩
      have hxy' : ((y : M₁.toSubalgebra) : H →L[ℂ] H) = x :=
        congrArg (fun z : ↥Mm => ((z : M₁.toSubalgebra) : H →L[ℂ] H)) hxy
      show (x : H →L[ℂ] H) ∈ N
      rw [← hxy']
      exact hy
    · exact ⟨⟨⟨x, hbc.le x.2⟩, hNP hx⟩, hx, rfl⟩

end FarTopology.Subfactor
