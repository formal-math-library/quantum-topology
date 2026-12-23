import Canon.Lemmas.SmallIndexSubfactors.Foundations.IsoInvariance
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.DNumber
import Canon.Lemmas.Subfactor.EvenBimodSimplePower
import Canon.Lemmas.Subfactor.IndexGap.RankFPdim
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.LevelRank
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.Witnesses.EvenBimodFusion

/-!
# The even global dimension of a finite depth inclusion is a d-number

In a Jones tower the even vertices of the principal graph are the simple even bimodules, and the
trace weight of a vertex is the right rank, so the Frobenius–Perron dimension, of its bimodule.
So the sum of the squares of the even weights of a lattice of finite depth of an inclusion is
the Frobenius–Perron dimension of a fusion category, and its quotients by its conjugates are
algebraic integers.

## Main results

* `SmallIndexSubfactors.isFusion_evenBimod_baseLevel`: the even bimodules of the tower.
* `FarTopology.Subfactor.exists_simples_evenBimod_baseLevel`: the simple ones from the vertices.
* `FarTopology.Subfactor.exists_tower_simples_evenBimod`: the same for a lattice.
* `SmallIndexSubfactors.isIntegral_evenWeightSum_div_map`: the d-number property.
-/

-- Instances under the binders and subobjects here need the deeper synthesis of pending goals.
set_option maxSynthPendingDepth 3

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe u v w

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open LambdaLattice (IsMinimalProjection)

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The trace on the levels of the tower is tracial, normalised and preserved by a conditional
expectation of `T 1` onto its base with a finite dual basis. -/
theorem exists_algebraic_data_baseLevel (hJ : IsJonesTower N M T e tr) :
    ∃ (n : ℕ) (E : T 1 →ₗ[ℂ] T 1) (b bs : Fin n → T 1) (r : ℝ),
      (∀ x, E x ∈ baseLevel T) ∧ (∀ a ∈ baseLevel T, ∀ x, E (a * x) = a * E x) ∧
      (∀ a ∈ baseLevel T, ∀ x, E (x * a) = E x * a) ∧ (∀ x, ∑ j, b j * E (bs j * x) = x) ∧
      (∀ x, ∑ j, E (x * b j) * bs j = x) ∧ ∑ j, b j * bs j = (r : ℂ) • (1 : T 1) ∧
      (∀ x, levelTrace T tr (E x) = levelTrace T tr x) ∧
      ∀ z : ↥(baseLevel T), (∀ a : ↥(baseLevel T), a * z = z * a) →
        ∃ c : ℂ, z = c • (1 : ↥(baseLevel T)) := by
  obtain ⟨hN, hM, hNM, hidx, -, -, -, -, -, ι, hι, hιtr⟩ := hJ
  obtain ⟨τ, E₀, n, b₀, r, hτ, -, -, -, -, -, E, b, bs, tr₁, hE, -, -, htrτ, hEN, hEl, hEr, hb,
    hbs, hbr, -, htrE⟩ := exists_algebraic_data N M hN hM hNM hidx
  let φ : ↥M.toSubalgebra ≃ₐ[ℂ] T 1 := ι.toAlgEquiv
  have hφ : ∀ x, φ x ∈ baseLevel T ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
    fun x => hι x
  have hφ' : ∀ y, y ∈ baseLevel T ↔
      φ.symm y ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra := fun y => by
    rw [← hφ, φ.apply_symm_apply]
  have htr : ∀ x, levelTrace T tr (φ x) = tr₁ x := fun x => (hιtr τ hτ x).trans (htrτ x).symm
  refine ⟨n, φ.toLinearMap ∘ₗ E ∘ₗ φ.symm.toLinearMap, fun j => φ (b j), fun j => φ (bs j), r,
    fun x => (hφ _).2 (hEN _), fun a ha x => ?_, fun a ha x => ?_, fun x => ?_, fun x => ?_, ?_,
    fun x => ?_, fun z hz => ?_⟩
  · change φ (E (φ.symm (a * x))) = a * φ (E (φ.symm x))
    rw [map_mul, hEl _ ((hφ' a).1 ha), map_mul, φ.apply_symm_apply]
  · change φ (E (φ.symm (x * a))) = φ (E (φ.symm x)) * a
    rw [map_mul, hEr _ ((hφ' a).1 ha), map_mul, φ.apply_symm_apply]
  · refine φ.symm.injective ?_
    rw [map_sum]
    conv_rhs => rw [← hb (φ.symm x)]
    exact Finset.sum_congr rfl fun j _ => by
      change φ.symm (φ (b j) * φ (E (φ.symm (φ (bs j) * x)))) = _
      rw [map_mul, φ.symm_apply_apply, φ.symm_apply_apply, map_mul, φ.symm_apply_apply]
  · refine φ.symm.injective ?_
    rw [map_sum]
    conv_rhs => rw [← hbs (φ.symm x)]
    exact Finset.sum_congr rfl fun j _ => by
      change φ.symm (φ (E (φ.symm (x * φ (b j)))) * φ (bs j)) = _
      rw [map_mul, φ.symm_apply_apply, φ.symm_apply_apply, map_mul, φ.symm_apply_apply]
  · rw [← map_one φ, ← map_smul, ← hbr, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul φ _ _).symm
  · change levelTrace T tr (φ (E (φ.symm x))) = _
    rw [htr, htrE, ← htr, φ.apply_symm_apply]
  · have hcomm : ((φ.symm z : ↥M.toSubalgebra) : H →L[ℂ] H) ∈ N.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      let g' : ↥(baseLevel T) := ⟨φ ⟨g, hNM hg⟩, (hφ _).2 hg⟩
      have h1 := congrArg (fun w : ↥(baseLevel T) => φ.symm (w : T 1)) (hz g')
      simp only [MulMemClass.coe_mul, map_mul, g', φ.symm_apply_apply] at h1
      exact congrArg Subtype.val h1
    obtain ⟨c, hc⟩ := hN.1 _ ((hφ' z).1 z.2) hcomm
    refine ⟨c, Subtype.ext (φ.symm.injective ?_)⟩
    rw [show ((c • (1 : ↥(baseLevel T)) : ↥(baseLevel T)) : T 1) = c • 1 from rfl, map_smul,
      map_one]
    exact Subtype.ext hc

/-- The rank of a non-zero projection of a level is positive. -/
theorem exists_pos_rank (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {p : B} (hp : p ∈ T k)
    (hpp : IsStarProjection p) (h0 : p ≠ 0) (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ (tr (e 1))⁻¹ ^ m * tr p = ρ := by
  obtain ⟨t, ht, htt⟩ := h.exists_tau_pos
  obtain ⟨s, hs, hss⟩ := h.tr_star_mul_self_pos k p hp h0
  rw [hpp.isSelfAdjoint.star_eq, hpp.isIdempotentElem.eq] at hss
  exact ⟨t⁻¹ ^ m * s, by positivity, by rw [htt, hss]; push_cast; rfl⟩

/-- The tensor powers over the base of a tower have simple sub-bimodules of positive rank. -/
theorem isRankedSemisimple_baseLevel (hJ : IsJonesTower N M T e tr) (k : ℕ) :
    IsRankedSemisimple (baseLevel T) le_rfl
      (TensorPowerSucc.traceRestrict (baseLevel T) (levelTrace T tr))
      (TensorPowerSucc (baseLevel T) k) := by
  obtain ⟨hss, hfin, hschur⟩ := (isSchurSemisimple_baseLevel hJ).1 k
  refine ⟨hss, hfin, fun S hS => ⟨hschur S hS, ?_⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_levelEquiv hJ (a := 0) (c := 0) (n := k) (r := k + 1)
    (P := baseLevel T) (Q := baseLevel T) (by omega) zero_le_one zero_le_one (fun _ => Iff.rfl)
    (fun _ => Iff.rfl)
  obtain ⟨p, hp, hpS⟩ := exists_range_eq (R := ↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
    (tr_pos_relativeCommutant hJ) Φ S hS (hschur S hS)
  have hid : IsIdempotentElem p := Subtype.ext hp.2.1.isIdempotentElem.eq
  obtain ⟨ρ, hρ, hρe⟩ := exists_pos_rank hJ.isAlgebraic
    (Tower.mem_of_mem_relativeCommutant p.2) hp.2.1 hp.2.2.1 (k + 1)
  refine ⟨ρ, hρ, ?_⟩
  have hr := hasRightRank_levelSubmodule hJ k p.2 hp.2.1.isIdempotentElem
  rwa [levelSubmodule_eq_range hJ (by omega) (fun _ => Iff.rfl) (fun _ => Iff.rfl) hid (hΦ _),
    hpS, hρe] at hr

/-- With a finite graph of new projections the even bimodules of the base of the tower form a
fusion category. -/
theorem isFusion_evenBimod_baseLevel (hJ : IsJonesTower N M T e tr)
    [Finite (ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e)] :
    TensorCat.IsFusion ℂ (EvenBimod (baseLevel T)) := by
  obtain ⟨n, E, b, bs, r, hEN, hEl, hEr, hb, hbs, -, -, hc⟩ := exists_algebraic_data_baseLevel hJ
  have : Nontrivial (T 1) :=
    nontrivial_of_ne 1 0 fun h => hJ.isAlgebraic.one_ne_zero (congrArg Subtype.val h)
  have hss := (isSchurSemisimple_baseLevel hJ).1
  have hfd : Subfactor.IsFiniteDepth (baseLevel T) := by
    let G := principalGraphOfTower hJ
    have : Finite (ProjectionVertex (fun k => relativeCommutant (T 0) (T k)) e) := ‹_›
    obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin
      (ProjectionVertex (fun k => relativeCommutant (T 0) (T k)) e)
    let Γ : PointedGraph (Fin m) :=
      { adj := fun i j => G.adj (σ.symm i) (σ.symm j)
        adj_comm := fun i j => G.adj_comm _ _
        base := σ G.base }
    refine ⟨Fin m, inferInstance, Γ, (isPrincipalGraph_iff_baseLevel hJ Γ).1 ?_⟩
    exact (isPrincipalGraph_iff_isomorphic_tower hJ Γ).2
      ⟨σ.symm, σ.symm_apply_apply _, fun _ _ => rfl⟩
  exact isFusion_evenBimod (baseLevel T) (fun j => (hss j).1) (fun j => (hss j).2.1)
    (fun j S hS => (hss j).2.2 S hS) hfd hEN hEl hEr b bs hb hbs hc

/-- The bimodule of an even vertex of the graph of new projections has, as right rank, the trace
of the vertex over the power of `τ` of half its depth. -/
theorem exists_vertexLabel_eq_inl (hJ : IsJonesTower N M T e tr)
    (v : ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e) (hv : Even v.1) :
    ∃ (j : ℕ) (S : Submodule (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
        (TensorPowerSucc (baseLevel T) j)),
      vertexLabel hJ 0 e (baseLevel T) v = Sum.inl ⟨j.succPNat, S⟩ ∧
        HasRightRank (A := ↥(baseLevel T)) (baseLevel T) le_rfl
          (TensorPowerSucc.traceRestrict (baseLevel T) (levelTrace T tr)) S
          ((tr (e 1))⁻¹ ^ (v.1 / 2) * tr v.2.out.1) := by
  obtain ⟨d, a⟩ := v
  obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := even_iff_two_dvd.1 hv
  have h := hJ.isAlgebraic
  have hK : 2 * m + 0 + 2 = 0 + 2 * (m + 1) := by omega
  have hmin := isMinimalProjection_mul_e h (Nat.le_add_left 0 (2 * m)) a.out.2.1
  rw [hK] at hmin
  refine ⟨m, levelSubmodule hJ 0 (m + 1) m (baseLevel T) (baseLevel T)
    (a.out.1 * e (2 * m + 0 + 1)), ?_, ?_⟩
  · change depthLabel hJ 0 (baseLevel T) (2 * m) a.out.1 = _
    rw [depthLabel, hK, levelLabel_even]
  · have hr := hasRightRank_levelSubmodule hJ m hmin.1 hmin.2.1.isIdempotentElem
    rw [h.markov _ _ (h.mono_le (by omega) (Tower.mem_of_mem_relativeCommutant a.out.2.1.1)),
      pow_succ, mul_assoc, inv_mul_cancel_left₀ h.tau_ne_zero] at hr
    dsimp only
    rwa [Nat.mul_div_cancel_left m two_pos]

/-- **The simple even bimodules**: one for each even vertex, of dimension its rank. -/
theorem _root_.FarTopology.Subfactor.exists_simples_evenBimod_baseLevel (hJ : IsJonesTower N M T e tr)
    [TensorCat.IsFusion ℂ (EvenBimod (baseLevel T))] :
    ∃ Z : {v : ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e // Even v.1} →
        EvenBimod (baseLevel T),
      (∀ v, Simple (Z v)) ∧ (∀ v w, Nonempty (Z v ≅ Z w) → v = w) ∧
      (∀ X : EvenBimod (baseLevel T), Simple X → ∃ v, Nonempty (X ≅ Z v)) ∧
      ∀ v, TensorCat.FPdim (Z v) = ((tr (e 1))⁻¹ ^ (v.1.1 / 2) * tr v.1.2.out.1).re := by
  classical
  obtain ⟨n, E, b, bs, r, hEN, -, hEr, hb, -, hbr, htrE, -⟩ := exists_algebraic_data_baseLevel hJ
  have hss : ∀ j, IsSemisimpleModule (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
      (TensorPowerSucc (baseLevel T) j) := fun j => ((isSchurSemisimple_baseLevel hJ).1 j).1
  have h1 := isMinimalProjection_one_of_isJonesTower hJ
  obtain ⟨hirr, hinj, hsurj, -⟩ := isLabelling_vertexLabel (c := 0) (e' := e)
    hJ.isAlgebraic.e_zero (fun _ => rfl) hJ zero_le_one (P := baseLevel T) (fun _ => Iff.rfl) h1
  have htr : ∀ x y : T 1, levelTrace T tr (x * y) = levelTrace T tr (y * x) :=
    fun x y => hJ.isAlgebraic.tr_mul_comm 1 x x.2 y y.2
  have htr1 : levelTrace T tr 1 = 1 := hJ.isAlgebraic.tr_one
  have hX := isRankedSemisimple_baseLevel hJ
  let ιV := {v : ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e // Even v.1}
  choose j S hlab hrank using fun v : ιV => exists_vertexLabel_eq_inl hJ v.1 v.2
  let Y : ιV → BimodCatB ℂ (baseLevel T) := fun v =>
    ModuleCat.of (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ) (S v)
  have hsimple : ∀ v, Simple (Y v) := fun v => by
    have := hirr v.1
    rw [hlab v] at this
    exact (simple_iff_isSimpleModule' (Y v).toModuleCat).2 this
  have heven : ∀ v, IsEvenBimodule (baseLevel T) (Y v) := fun v => by
    let f : Y v ⟶ powerBimod (baseLevel T) (j v) :=
      ModuleCat.ofHom (X := (Y v).toModuleCat) (S v).subtype
    have : Mono f := (ModuleCat.mono_iff_injective (X := (Y v).toModuleCat)
      (Y := (powerBimod (baseLevel T) (j v)).toModuleCat) f).2 (S v).injective_subtype
    exact IsEvenBimodule.of_mono f (hss (j v)) (isEvenBimodule_powerBimod _ _)
  let Z : ιV → EvenBimod (baseLevel T) := fun v => ⟨Y v, heven v⟩
  have : ∀ v, Simple (Z v) := fun v => (simple_evenBimod_iff hss (Z v)).2 (hsimple v)
  have hZinj : ∀ v w, Nonempty (Z v ≅ Z w) → v = w := by
    rintro v w ⟨i⟩
    refine Subtype.ext (hinj v.1 w.1 ?_)
    rw [hlab v, hlab w]
    exact ⟨CategoryTheory.Iso.toLinearEquiv ((IsEvenBimodule (baseLevel T)).ι.mapIso i)⟩
  have hZsurj : ∀ X : EvenBimod (baseLevel T), Simple X → ∃ v, Nonempty (X ≅ Z v) := by
    intro X hX'
    obtain ⟨k, U, hU, ⟨g⟩⟩ := exists_linearEquiv_submodule_of_simple (baseLevel T) X.property
      ((simple_evenBimod_iff hss X).1 hX')
    obtain ⟨v, hv⟩ := hsurj (Sum.inl ⟨k.succPNat, U⟩) hU
    have hev : Even v.1 := by
      rcases Nat.even_or_odd v.1 with hev | hodd
      · exact hev
      · exfalso
        have h2 := Nat.odd_iff.1 hodd
        simp only [vertexLabel, depthLabel, levelLabel] at hv
        rw [if_pos (by omega)] at hv
        exact hv
    rw [hlab ⟨v, hev⟩] at hv
    obtain ⟨g'⟩ := hv
    exact ⟨⟨v, hev⟩, ⟨(IsEvenBimodule (baseLevel T)).isoMk
      (LinearEquiv.toModuleIso (g.symm.trans g'))⟩⟩
  have hFP : ∀ v, TensorCat.FPdim (Z v) =
      ((tr (e 1))⁻¹ ^ (v.1.1 / 2) * tr v.1.2.out.1).re := fun v =>
    (rightRank_eq_FPdim hEN hEr b bs hb hbr (levelTrace T tr) htr htrE htr1 hX ‹_› (Z v)).symm.trans
      (rightRank_eq (fun x y => htr _ _) (hrank v))
  exact ⟨Z, inferInstance, hZinj, hZsurj, hFP⟩

/-- **The even vertices of a lattice of finite depth of an inclusion** are the classes of simple
even bimodules of a tower, and their weights are the Frobenius–Perron dimensions. -/
theorem _root_.FarTopology.Subfactor.exists_tower_simples_evenBimod {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) [Fintype L.PrincipalVertex] :
    ∃ (B : Type (max v w)) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ TensorCat.IsFusion ℂ (EvenBimod (baseLevel T)) ∧
      ∃ Z : {v : L.PrincipalVertex // Even v.1} → EvenBimod (baseLevel T),
        (∀ v, Simple (Z v)) ∧ (∀ v w, Nonempty (Z v ≅ Z w) → v = w) ∧
        (∀ X : EvenBimod (baseLevel T), Simple X → ∃ v, Nonempty (X ≅ Z v)) ∧
        ∀ v, TensorCat.FPdim (Z v) = L.traceWeight v.1 := by
  classical
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, hφe, hφR, -⟩ := id h
  let ψ : 𝔄 →⋆ₐ[ℂ] B :=
    (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B).subtype.comp φ.toStarAlgHom
  have hψ : Function.Injective ψ := Subtype.val_injective.comp φ.injective
  have htr := Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR
  have halg₀ : ∀ k, (L.alg 0 k).map ψ = relativeCommutant (T 0) (T k) := fun k => by
    refine SetLike.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hc
      exact (hφ 0 k x).1 hx
    · refine StarSubalgebra.mem_map.2 ⟨φ.symm ⟨c, mem_iSup_relativeCommutant_zero hc⟩, ?_,
        congrArg Subtype.val (φ.apply_symm_apply _)⟩
      refine (hφ 0 k _).2 ?_
      rw [φ.apply_symm_apply]
      exact hc
  obtain ⟨ν, -, hν⟩ := exists_projectionVertex_equiv ψ hψ (A := fun k => L.alg 0 k)
    (e := L.e) (A' := fun k => relativeCommutant (T 0) (T (k + 0))) halg₀ hφe
    (monotone_relativeCommutant_add hT 0) L.isMinimalProjection_one
    (isMinimalProjection_one_of_isJonesTower hT)
  let _ : Fintype (ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e) :=
    Fintype.ofEquiv L.PrincipalVertex ν
  have hτ : tr (e 1) = (L.modulus : ℂ)⁻¹ ^ 2 := by
    rw [← hφe 1, ← htr]
    exact L.tr_e le_rfl
  have hwt : ∀ v : L.PrincipalVertex, Even v.1 → L.traceWeight v =
      ((tr (e 1))⁻¹ ^ ((ν v).1 / 2) * tr (ν v).2.out.1).re := fun v hv => by
    obtain ⟨hd, hequiv, -⟩ := hν v
    have htrp : tr (ν v).2.out.1 = L.tr v.2.out.1 := by
      obtain ⟨x, hx, h1, h2⟩ := hequiv
      rw [← h2, ← hT.isAlgebraic.tr_mul_comm (v.1 + 0) _
        (star_mem (Tower.mem_of_mem_relativeCommutant hx)) _
        (Tower.mem_of_mem_relativeCommutant hx), h1, htr]
      rfl
    rw [htrp, hd, hτ, inv_pow, ← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.1 hv), ← inv_pow,
      inv_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, LambdaLattice.traceWeight]
  have hfus := isFusion_evenBimod_baseLevel hT
  obtain ⟨Z, hsimple, hinj, hsurj, hFP⟩ := FarTopology.Subfactor.exists_simples_evenBimod_baseLevel hT
  let σ : {v : L.PrincipalVertex // Even v.1} ≃
      {v : ProjectionVertex (fun k => relativeCommutant (T 0) (T (k + 0))) e // Even v.1} :=
    ν.subtypeEquiv fun v => Iff.of_eq (congrArg Even (hν v).1.symm)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr, hT, hfus,
    fun v => Z (σ v), fun v => hsimple _, fun v w hvw => σ.injective (hinj _ _ hvw),
    fun X hX => let ⟨v, hv⟩ := hsurj X hX; ⟨σ.symm v,
      hv.map fun i => i ≪≫ eqToIso (congrArg Z (σ.apply_symm_apply v).symm)⟩,
    fun v => (hFP _).trans (hwt v.1 v.2).symm⟩

/-- **The even global dimension is a d-number.** For a lattice of finite depth of an inclusion
of factors, the sum of the squares of the weights at even depths divided by any of its
conjugates is an algebraic integer. -/
theorem isIntegral_evenWeightSum_div_map {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) [Fintype L.PrincipalVertex]
    (σ : ℂ →+* ℂ) :
    IsIntegral ℤ
      (((∑ v ∈ Finset.univ.filter fun v : L.PrincipalVertex => Even v.1,
          L.traceWeight v ^ 2 : ℝ) : ℂ) /
        σ ((∑ v ∈ Finset.univ.filter fun v : L.PrincipalVertex => Even v.1,
          L.traceWeight v ^ 2 : ℝ) : ℂ)) := by
  classical
  obtain ⟨B, _, _, _, _, T, e, tr, -, hfus, Z, hsimple, hinj, hsurj, hFP⟩ :=
    FarTopology.Subfactor.exists_tower_simples_evenBimod h
  have := hfus
  have := hsimple
  have key : ∑ v ∈ Finset.univ.filter (fun v : L.PrincipalVertex => Even v.1),
      L.traceWeight v ^ 2 = TensorCat.FPdimCat ℂ (EvenBimod (baseLevel T)) := by
    rw [TensorCat.FPdimCat, TensorCat.SimpleClass.finsum_out_eq_sum_of_complete Z hinj hsurj
      (fun X => TensorCat.FPdim X ^ 2)
      (fun X Y _ _ ⟨i⟩ => by rw [TensorCat.FrobeniusPerron.FPdim_eq_of_iso i]),
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Finset.sum_congr rfl fun v _ => by rw [hFP v]
  rw [key]
  exact isIntegral_FPdimCat_div_map σ

end SmallIndexSubfactors
