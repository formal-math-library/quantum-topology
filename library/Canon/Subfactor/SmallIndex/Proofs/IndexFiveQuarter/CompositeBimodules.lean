import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Composite
import Canon.Lemmas.Subfactor.BasicConstructionOnSpace
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Subfactor.Extremal
import Canon.Subfactor.Witnesses.SchurSemisimple
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The composite pair of intermediate factors of index `2` and `φ ^ 2`

For factors `N ≤ P ≤ M` of type II₁ with `N ⊆ M` irreducible, `[P : N] = φ ^ 2` and `[M : P] = 2`,
the basic construction `M₁` of `N ⊆ M` carries the algebraic data of
`FarTopology.Subfactor.CompositeSetting`. So the even bimodules of `P` in `M₁` have a composite
pair `g`, `τ` with `M ≅ P ⊞ g` and `P ⊗_N P ≅ P ⊞ τ`.

## Main results

* `FarTopology.Subfactor.exists_compositeSetting`
* `FarTopology.Subfactor.exists_compositeBimodules`
-/

open VonNeumannAlgebra (IsTrace jonesIndex traceExpectation)
open _root_.Subfactor

universe u

namespace FarTopology.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A quasi-basis of the trace-preserving expectation with the Jones index as its index. -/
private theorem exists_quasiBasis_index {Q R : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (hQ : Q.IsFactorB) (hR : R.IsFactorB) (hQR : Q ≤ R) (hτ : R.IsTrace τ) {p : ℝ} (hp : 0 < p)
    (h : jonesIndex Q R = ENNReal.ofReal p) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), (∀ j, b j ∈ R) ∧
      IsQuasiBasis R (traceExpectation Q τ) b ∧
      (∀ x ∈ R, ∑ j, traceExpectation Q τ (x * b j) * star (b j) = x) ∧
      ∑ j, b j * star (b j) = (p : ℂ) • (1 : H →L[ℂ] H) := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hQR
  obtain ⟨n, b, hb⟩ := VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hR hQR hτ
    (h ▸ ENNReal.ofReal_ne_top)
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hR hE
  have hr' : ∑ j, b j * star (b j) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := jonesIndex_eq_of_isQuasiBasis_of_isFactor hQ hE hτ
    (fun x hx => hτ.traceExpectation_trace hQR hx) hb hr'
  rw [h, ENNReal.ofReal_eq_ofReal_iff hp.le r.coe_nonneg] at hidx
  refine ⟨n, b, hb.1, hb, fun x hx => ?_, hidx ▸ hr'⟩
  have h2 := congrArg star (hb.2 (star x) (star_mem hx))
  rw [star_sum, star_star] at h2
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
  rw [star_mul, ← hE.map_star (mul_mem (star_mem (hb.1 j)) (star_mem hx)), star_mul, star_star,
    star_star]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {N P M : VonNeumannAlgebra H}

/-- **The algebraic data of the basic construction.** -/
theorem exists_compositeSetting (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (hirr : IsIrreducible N M)
    (hPN : jonesIndex N P = ENNReal.ofReal (Real.goldenRatio + 1)) (hMP : jonesIndex P M = 2) :
    ∃ (M₁ : VonNeumannAlgebra H) (e : H →L[ℂ] H), IsBasicConstruction N M M₁ e ∧
      Nonempty (CompositeSetting (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra)
        (Subalgebra.comap M₁.toSubalgebra.val M.toSubalgebra)
        ((Subalgebra.comap M₁.toSubalgebra.val N.toSubalgebra).comap
          (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra).val) Real.goldenRatio) := by
  have hNM : N ≤ M := hNP.trans hPM
  have hφ : 0 < Real.goldenRatio + 1 := by linarith [Real.goldenRatio_pos]
  have hMP' : jonesIndex P M = ENNReal.ofReal 2 := by rw [hMP]; simp
  have hbasis : ∀ (A B : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ), A.IsFactorB →
      B.IsFactorB → A ≤ B → B.IsTrace τ → jonesIndex A B ≠ ⊤ →
      ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), IsQuasiBasis B (traceExpectation A τ) b :=
    fun _ _ _ _ hB hle hτ hne =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hB hle hτ hne
  obtain ⟨σ, hσ⟩ := hM.2.2
  have hidxNM : jonesIndex N M = ENNReal.ofReal (2 * (Real.goldenRatio + 1)) := by
    rw [jonesIndex_mul_of_basis hbasis hN.1 hP.1 hM.1 hNP hPM hσ, hMP', hPN,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨M₁, e, hbc⟩ := exists_isBasicConstruction hN hM hNM (hidxNM ▸ ENNReal.ofReal_ne_top)
  refine ⟨M₁, e, hbc, ?_⟩
  have hM₁ := hbc.isIIOneFactor
  obtain ⟨τ, hτ⟩ := hM₁.2.2
  have hτM := hτ.of_le hbc.le
  have hτP := hτM.of_le hPM
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hPM₁ : P ≤ M₁ := hPM.trans hbc.le
  have hidxPM₁ : jonesIndex P M₁ = ENNReal.ofReal (2 * (Real.goldenRatio + 1) * 2) := by
    rw [jonesIndex_mul_of_basis hbasis hP.1 hM.1 hM₁.1 hPM hbc.le hτ, hbc.jonesIndex_eq, hidxNM,
      hMP', ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨nB, b, hbM₁, hb, hbs, hbr⟩ :=
    exists_quasiBasis_index hP.1 hM₁.1 hPM₁ hτ (by positivity) hidxPM₁
  obtain ⟨nM, m, hmM, hm, -, hmr⟩ :=
    exists_quasiBasis_index hP.1 hM.1 hPM hτM two_pos hMP'
  obtain ⟨nP, c, hcP, hc, hcs, hcr⟩ := exists_quasiBasis_index hN.1 hP.1 hNP hτP hφ hPN
  have hEM := hτ.isExpectation_traceExpectation hbc.le
  have hF := hτ.isExpectation_traceExpectation hPM₁
  have hE := hτP.isExpectation_traceExpectation hNP
  have heM₁ : e ∈ M₁ := by
    have h : e ∈ M₁.toStarSubalgebra.toSubalgebra.toSubmodule := by
      rw [← hbc.span_eq]
      exact Submodule.subset_span ⟨1, one_mem M, 1, one_mem M, by simp⟩
    exact h
  -- `e x e = E x e`
  have hexe : ∀ x ∈ M, e * x * e = traceExpectation N τ x * e := fun x hx => by
    obtain ⟨y, hy, hyτ, hye⟩ := hbc.mul_mul_eq τ hτM x hx
    rw [hye, hτM.traceExpectation_eq hNM hx hy fun a ha => hyτ a ha]
  -- `e` commutes with `N`
  have heN : ∀ n ∈ N, n * e = e * n := fun n hn => by
    have h1 : ∀ n ∈ N, e * n * e = n * e := fun n hn => by
      rw [hexe n (hNM hn), (hτM.isExpectation_traceExpectation hNM).map_of_mem hn]
    have h2 := congrArg star (h1 (star n) (star_mem hn))
    rw [star_mul, star_mul, star_mul, star_star, hbc.isStarProjection.isSelfAdjoint.star_eq,
      ← mul_assoc, h1 n hn] at h2
    exact h2
  -- the value of the expectation at `e`
  have hFe : traceExpectation P τ e =
      (((2 * (Real.goldenRatio + 1))⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    refine hτ.traceExpectation_eq hPM₁ heM₁ (P.smul_mem _ (one_mem P)) fun a ha => ?_
    have h := hbc.markov τ hτ a (hPM ha)
    rw [hidxNM, ENNReal.toReal_ofReal (by positivity)] at h
    rw [smul_mul_assoc, one_mul, hτ.map_smul _ (hPM₁ ha), ← hτ.mul_comm (hPM₁ ha) heM₁, h]
  let B := M₁.toSubalgebra
  let P' : Subalgebra ℂ B := Subalgebra.comap B.val P.toSubalgebra
  let Mm : Subalgebra ℂ B := Subalgebra.comap B.val M.toSubalgebra
  let EM : B →ₗ[ℂ] B :=
    { toFun := fun x => ⟨traceExpectation M τ x, hbc.le (hEM.map_mem x.2)⟩
      map_add' := fun x y => Subtype.ext (hEM.map_add x.2 y.2)
      map_smul' := fun s x => Subtype.ext (hEM.map_smul s x.2) }
  let F : B →ₗ[ℂ] B :=
    { toFun := fun x => ⟨traceExpectation P τ x, hPM₁ (hF.map_mem x.2)⟩
      map_add' := fun x y => Subtype.ext (hF.map_add x.2 y.2)
      map_smul' := fun s x => Subtype.ext (hF.map_smul s x.2) }
  let E : ↥P' →ₗ[ℂ] ↥P' :=
    { toFun := fun x =>
        ⟨⟨traceExpectation N τ x, hPM₁ (hNP (hE.map_mem x.2))⟩, hNP (hE.map_mem x.2)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (hE.map_add x.2 y.2))
      map_smul' := fun s x => Subtype.ext (Subtype.ext (hE.map_smul s x.2)) }
  let tr : B →ₗ[ℂ] ℂ :=
    { toFun := fun x => τ x
      map_add' := fun x y => hτ.map_add x.2 y.2
      map_smul' := fun s x => hτ.map_smul s x.2 }
  exact ⟨{
    le := fun x hx => hPM hx
    EM := EM
    EM_mem := fun x => hEM.map_mem x.2
    EM_mul_left := fun a ha x => Subtype.ext (hEM.map_mul_left ha x.2)
    EM_mul_right := fun a ha x => Subtype.ext (hEM.map_mul_right x.2 ha)
    EM_apply_of_mem := fun x hx => Subtype.ext (hEM.map_of_mem hx)
    F := F
    F_mem := fun x => hF.map_mem x.2
    F_mul_left := fun a ha x => Subtype.ext (hF.map_mul_left ha x.2)
    F_mul_right := fun a ha x => Subtype.ext (hF.map_mul_right x.2 ha)
    F_one := Subtype.ext hF.map_one
    F_EM := fun x => Subtype.ext (hτ.traceExpectation_traceExpectation hPM hbc.le x.2)
    tr := tr
    tr_mul_comm := fun x y => hτ.mul_comm x.2 y.2
    tr_F := fun x => hτ.traceExpectation_trace hPM₁ x.2
    tr_one := hτ.map_one
    nB := nB
    b := fun j => ⟨b j, hbM₁ j⟩
    bs := fun j => ⟨star (b j), (star_mem (hbM₁ j) : star (b j) ∈ M₁)⟩
    b_sum := fun x => Subtype.ext (by simpa [F] using hb.2 x x.2)
    bs_sum := fun x => Subtype.ext (by simpa [F] using hbs x x.2)
    nM := nM
    m := fun i => ⟨⟨m i, hbc.le (hmM i)⟩, hmM i⟩
    ms := fun i => ⟨⟨star (m i), (star_mem (hbc.le (hmM i)) : star (m i) ∈ M₁)⟩,
      (star_mem (hmM i) : star (m i) ∈ M)⟩
    m_sum := fun x hx => Subtype.ext (by simpa [F] using hm.2 x hx)
    m_index := Subtype.ext (by simpa using hmr)
    E := E
    E_mem := fun x => hE.map_mem x.2
    E_mul_left := fun a ha x => Subtype.ext (Subtype.ext (hE.map_mul_left ha x.2))
    E_mul_right := fun a ha x => Subtype.ext (Subtype.ext (hE.map_mul_right x.2 ha))
    E_one := Subtype.ext (Subtype.ext hE.map_one)
    tr_E := fun x => hτP.traceExpectation_trace hNP x.2
    nP := nP
    c := fun j => ⟨⟨c j, hPM₁ (hcP j)⟩, hcP j⟩
    cs := fun j => ⟨⟨star (c j), (star_mem (hPM₁ (hcP j)) : star (c j) ∈ M₁)⟩,
      (star_mem (hcP j) : star (c j) ∈ P)⟩
    c_sum := fun x => Subtype.ext (Subtype.ext
      ((map_sum (B.val.comp P'.val) _ _).trans (hc.2 x x.2)))
    cs_sum := fun x => Subtype.ext (Subtype.ext
      ((map_sum (B.val.comp P'.val) _ _).trans (hcs x x.2)))
    c_index := Subtype.ext (Subtype.ext ((map_sum (B.val.comp P'.val) _ _).trans hcr))
    e := ⟨e, heM₁⟩
    e_comm := fun n hn => Subtype.ext (heN _ hn)
    e_mul_e := fun x => Subtype.ext (hexe _ (hPM x.2))
    q := ((2 * (Real.goldenRatio + 1) : ℝ) : ℂ)
    q_ne_zero := Complex.ofReal_ne_zero.2 (by positivity)
    F_e := Subtype.ext (hFe.trans (by rw [Complex.ofReal_inv]; rfl))
    irreducible_M := fun x hx h => by
      obtain ⟨w, hw⟩ := hirr.2 x hx (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
        congrArg Subtype.val (h ⟨g, hbc.le (hNM hg)⟩ (hNP hg)))
      exact ⟨w, Subtype.ext hw⟩
    irreducible_N := fun x h => by
      obtain ⟨w, hw⟩ := hirr.2 (x : B) (hPM x.2) (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg =>
        congrArg (fun z : ↥P' => ((z : B) : H →L[ℂ] H))
          (h ⟨⟨g, hPM₁ (hNP hg)⟩, hNP hg⟩ hg))
      exact ⟨w, Subtype.ext (Subtype.ext hw)⟩
    span_eq := fun z => by
      let S : Set B := {w | ∃ x ∈ Mm, ∃ y ∈ Mm, w = x * ⟨e, heM₁⟩ * y}
      have hmap : Submodule.map B.val.toLinearMap (Submodule.span ℂ S) =
          B.toSubmodule := by
        refine ((Submodule.map_span _ _).trans (congrArg _ ?_)).trans hbc.span_eq
        ext w
        constructor
        · rintro ⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩
          exact ⟨x, hx, y, hy, rfl⟩
        · rintro ⟨x, hx, y, hy, rfl⟩
          exact ⟨_, ⟨⟨x, hbc.le hx⟩, hx, ⟨y, hbc.le hy⟩, hy, rfl⟩, rfl⟩
      obtain ⟨v, hv, hvz⟩ : (z : H →L[ℂ] H) ∈
          Submodule.map B.val.toLinearMap (Submodule.span ℂ S) := by
        rw [hmap]
        exact z.2
      have hv' : v = z := Subtype.ext hvz
      rw [← hv']
      exact hv
    ranked := fun k => isRankedSemisimple_tensorPowerSucc (ψ := B.val) (N' := P') hP.1 hτ hF
      (fun x hx => hτ.traceExpectation_trace hPM₁ hx) hb hbr (by positivity)
      Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hPM₁ hx⟩, rfl⟩)
      (E := F) (fun a ha x => Subtype.ext (hF.map_mul_right x.2 ha)) (fun x => hF.map_mem x.2)
      (fun j => ⟨b j, hbM₁ j⟩) (fun j => ⟨star (b j), (star_mem (hbM₁ j) : star (b j) ∈ M₁)⟩)
      (fun x => Subtype.ext (by simpa [F] using hb.2 x x.2)) (fun x => rfl) (fun _ => rfl)
      (fun _ => rfl) tr (fun x => rfl) k
    schur := (isSchurSemisimple_tensorPowerSucc P M₁ hP hM₁ hPM₁
      (hidxPM₁ ▸ ENNReal.ofReal_ne_top)).1 }⟩

/-- **The composite pair of `N ≤ P ≤ M`.** For factors of type II₁ with `N ⊆ M` irreducible,
`[P : N] = φ ^ 2` and `[M : P] = 2`, the even bimodules of `P` in the basic construction `M₁` of
`N ⊆ M` have a composite pair `g`, `τ` with `M ≅ P ⊞ g`, `P ⊗_N P ≅ P ⊞ τ` for the dimension
given by the right rank. -/
theorem exists_compositeBimodules (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNP : N ≤ P) (hPM : P ≤ M) (hirr : IsIrreducible N M)
    (hPN : jonesIndex N P = ENNReal.ofReal (Real.goldenRatio + 1)) (hMP : jonesIndex P M = 2) :
    ∃ (M₁ : VonNeumannAlgebra H) (e : H →L[ℂ] H), IsBasicConstruction N M M₁ e ∧
      ∃ (S : CompositeSetting (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra)
          (Subalgebra.comap M₁.toSubalgebra.val M.toSubalgebra)
          ((Subalgebra.comap M₁.toSubalgebra.val N.toSubalgebra).comap
            (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra).val) Real.goldenRatio)
        (g τ : BimodCatB ℂ ↥(Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra)),
        IsCompositePair ℂ (IsEvenBimodule (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra))
          (rightRank (TensorPowerSucc.traceRestrict _ S.tr)) Real.goldenRatio (overBimod S.le)
          (inducedBimod ((Subalgebra.comap M₁.toSubalgebra.val N.toSubalgebra).comap
            (Subalgebra.comap M₁.toSubalgebra.val P.toSubalgebra).val)) g τ := by
  obtain ⟨M₁, e, hbc, ⟨S⟩⟩ := exists_compositeSetting hN hP hM hNP hPM hirr hPN hMP
  obtain ⟨τ₁, hτ₁⟩ := hbc.isIIOneFactor.2.2
  have hH : Nontrivial H := nontrivial_of_isTrace hτ₁
  have : Nontrivial M₁.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h : (0 : H →L[ℂ] H) = 1)⟩⟩
  obtain ⟨g, τ, h⟩ := exists_isCompositePair S Real.one_lt_goldenRatio Real.goldenRatio_lt_two
    (by rw [← sq, Real.goldenRatio_sq])
  exact ⟨M₁, e, hbc, S, g, τ, h⟩

end FarTopology.Subfactor
