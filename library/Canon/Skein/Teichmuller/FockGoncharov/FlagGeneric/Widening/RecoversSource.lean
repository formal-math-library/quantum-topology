import Canon.Skein.Teichmuller.FockGoncharov.FlagGeneric.Sanity

open MulAction Matrix Matrix.SpecialLinearGroup DoubleCoset
namespace FlagGenericSanity
variable {K : Type*} [Field K]

/-- Scalars act trivially on flags under `flagVarietyGLAction`, so `GL_{n+1}(K)` acts on `B` through
`PGL_{n+1}(K)`, the group of trivial centre that §5 assumes (pp. 62-64, Theorem 5.2).
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem scalar_smul_flag (n : ℕ) (u : Kˣ) (x : FlagVariety n K) :
    GeneralLinearGroup.scalar (Fin (n + 1)) u • x = x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  show QuotientGroup.mk (glSLPart n K (GeneralLinearGroup.scalar (Fin (n + 1)) u) h) =
    QuotientGroup.mk h
  rw [QuotientGroup.eq]
  have hp : toGL (glSLPart n K (GeneralLinearGroup.scalar (Fin (n + 1)) u) h) =
      GeneralLinearGroup.scalar (Fin (n + 1)) u * toGL h *
        (detCorrection n K
          (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin (n + 1)) u)))⁻¹ :=
    Units.ext rfl
  have hc : (GeneralLinearGroup.scalar (Fin (n + 1)) u)⁻¹ * toGL h =
      toGL h * (GeneralLinearGroup.scalar (Fin (n + 1)) u)⁻¹ :=
    (Commute.inv_left (GeneralLinearGroup.scalar_commute u (toGL h) : Commute _ _)).eq
  have e : toGL ((glSLPart n K (GeneralLinearGroup.scalar (Fin (n + 1)) u) h)⁻¹ * h) =
      detCorrection n K (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin (n + 1)) u)) *
        (GeneralLinearGroup.scalar (Fin (n + 1)) u)⁻¹ := by
    rw [map_mul, map_inv, hp, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc,
      mul_assoc, hc]
    group
  change (((glSLPart n K (GeneralLinearGroup.scalar (Fin (n + 1)) u) h)⁻¹ * h :
    SpecialLinearGroup (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K).BlockTriangular id
  rw [← coe_GL_coe_matrix, e, Units.val_mul, ← map_inv (GeneralLinearGroup.scalar (Fin (n + 1))),
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  exact (blockTriangular_diagonal _).mul (blockTriangular_diagonal _)

/-- `flagVarietyGLAction` is, element by element, the standing action
`FlagVariety.instMulActionGL` of `GL_{n+1}(K)` on flags, through which the library reads its
configurations for the adjoint group `PGL_{n+1}`.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagVarietyGLAction_smul_eq (n : ℕ) (g : GL (Fin (n + 1)) K) (x : FlagVariety n K) :
    (flagVarietyGLAction n K).toSMul.smul g x =
      (FlagVariety.instMulActionGL n K).toSMul.smul g x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  show QuotientGroup.mk (glSLPart n K g h) = QuotientGroup.mk (glFlagRep n K g h)
  congr 1
  apply Subtype.ext
  show ((g * toGL h * (detCorrection n K (GeneralLinearGroup.det g))⁻¹ : GL (Fin (n + 1)) K) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) * (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
      flagTwistDiag n K (GeneralLinearGroup.det g)⁻¹
  rw [← map_inv (detCorrection n K), Units.val_mul, Units.val_mul, coe_GL_coe_matrix]
  congr 1
  show diagonal (Function.update 1 0 _) = diagonal _
  congr 1
  funext i
  rw [Function.update_apply]
  rfl

/-- At the source's `k`-tuples, two tuples give one point of `PGLFlagConfiguration n K (Fin k)`
exactly when one is a translate of the other by `PGL_{n+1}(K)` (Mathlib's `GL_{n+1}(K)` modulo its
centre, acting through `scalar_smul_flag`): the `G`-orbits on `Bᵏ` for the trivial-centre `G` of §5.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem pglFlagConfiguration_mk_eq_iff (n k : ℕ) (x y : Fin k → FlagVariety n K) :
    letI : MulAction (ProjGenLinGroup (Fin (n + 1)) K) (FlagVariety n K) :=
      ProjGenLinGroup.mulActionOfGL (scalar_smul_flag n)
    (configurationSpace.mk x : PGLFlagConfiguration n K (Fin k)) = configurationSpace.mk y ↔
      ∃ p : ProjGenLinGroup (Fin (n + 1)) K, p • y = x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (mk_eq_mk_iff x y).1 h
    exact ⟨ProjGenLinGroup.mk g, hg⟩
  · rintro ⟨p, hp⟩
    obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective p
    exact (mk_eq_mk_iff x y).2 ⟨g, hp⟩

/-- At the source's `k`-tuples, two tuples give one point of `FlagConfiguration n K (Fin k)`
exactly when one is an `SL_{n+1}(K)`-translate of the other: the `G`-orbits on `Bᵏ` for
`G = SL_{n+1}`.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagConfiguration_mk_eq_iff (n k : ℕ) (x y : Fin k → FlagVariety n K) :
    (configurationSpace.mk x : FlagConfiguration n K (Fin k)) = configurationSpace.mk y ↔
      ∃ g : SpecialLinearGroup (Fin (n + 1)) K, g • y = x :=
  mk_eq_mk_iff x y

/-- Outside the source's `n`-tuples (the infinite index set `ℕ`): `FlagConfiguration 1 K ℕ` is the
set of `SL_2(K)`-orbits of sequences of flags, which the source does not define; it keeps the
constant sequence `B⁺` apart from `(B⁺, B⁻, B⁻, …)`.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem flagConfiguration_nat_nontrivial : Nontrivial (FlagConfiguration 1 K ℕ) := by
  refine ⟨⟨configurationSpace.mk fun _ => flagPlus 1 K,
    configurationSpace.mk fun i => if i = 0 then flagPlus 1 K else flagMinus 1 K, fun h => ?_⟩⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
  have h0 : g • flagPlus 1 K = flagPlus 1 K := congrFun hg 0
  have h1 : g • flagMinus 1 K = flagPlus 1 K := congrFun hg 1
  exact not_isOpposite_self (flagPlus 1 K)
    ⟨1, one_smul _ _, (one_smul _ _).trans (smul_left_cancel g (h1.trans h0.symm))⟩

/-- Outside the source's `n`-tuples (the infinite index set `ℕ`): `PGLFlagConfiguration 1 K ℕ` is
the set of `GL_2(K)`-orbits of sequences of flags, which the source does not define; it keeps the
constant sequence `B⁺` apart from `(B⁺, B⁻, B⁻, …)`.
See more: fock-goncharov-moduli-local-systems, §5, prose.
Catalogue: qt-not-notation-conf-b-conf-b-conf-conf-b-for-configurations-of-fla. -/
theorem pglFlagConfiguration_nat_nontrivial : Nontrivial (PGLFlagConfiguration 1 K ℕ) := by
  refine ⟨⟨configurationSpace.mk fun _ => flagPlus 1 K,
    configurationSpace.mk fun i => if i = 0 then flagPlus 1 K else flagMinus 1 K, fun h => ?_⟩⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 h
  have h0 : g • flagPlus 1 K = flagPlus 1 K := congrFun hg 0
  have h1 : g • flagMinus 1 K = flagPlus 1 K := congrFun hg 1
  exact not_isOpposite_self (flagPlus 1 K)
    ⟨1, one_smul _ _, (one_smul _ _).trans (smul_left_cancel g (h1.trans h0.symm))⟩

/-- In `SL_2`, conjugating every `u_j` by an element `t` of the torus `H` leaves the chart
configuration unmoved, so whether `u` lies in `genericChartDomain` depends on its `H`-orbit alone.
Binds `n = 1`: agrees with the source's `(U_*^- × ⋯ × U_*^-)/H` there; for `n ≥ 2` not shown here.
See more: fock-goncharov-moduli-local-systems, §5.5, unnumbered, pp. 63-64, prose.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
theorem genericConfigurationChart_conj_cartan_sl2 {k : ℕ} (t : SpecialLinearGroup (Fin 2) K)
    (ht : t ∈ (diagonalCartan : Subgroup (SpecialLinearGroup (Fin 2) K)))
    (u : Fin k → SpecialLinearGroup (Fin 2) K) :
    genericConfigurationChart 1 K (fun j => t * u j * t⁻¹) = genericConfigurationChart 1 K u := by
  have htU : t ∈ (upperBorel : Subgroup (SpecialLinearGroup (Fin 2) K)) := ht.1
  have htL : (t : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := (mem_lowerBorel_two t).1 ht.2
  have hplus : t • flagPlus 1 K = flagPlus 1 K := by
    rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem htU)
  have hminus : t • flagMinus 1 K = flagMinus 1 K := by
    rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul]
    simp [W, mul_apply, Fin.sum_univ_two, htL]
  have hconj : ∀ j, (t * u j * t⁻¹) • flagPlus 1 K = t • u j • flagPlus 1 K := fun j => by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hplus.symm]
  refine (mk_eq_mk_iff _ _).2 ⟨t, funext fun i => ?_⟩
  induction i using Fin.cases with
  | zero => exact hminus
  | succ i =>
    induction i using Fin.cases with
    | zero => exact hplus
    | succ j => exact (hconj j).symm

/-- In `SL_2`, the `H`-conjugate of `(y(1))` by `t = diag(2, 1/2)` is `(y(1/4))`, another point of
`genericChartDomain` with the same chart: the set is not a set of `H`-orbit representatives.
See more: fock-goncharov-moduli-local-systems, §5.5, unnumbered, pp. 63-64, prose.
Catalogue: qt-def-generic-configurations-of-flags-and-the-moduli-space-conf-n. -/
theorem genericChartDomain_conj_sl2_rat :
    (![Y (1 / 4)] : Fin 1 → SpecialLinearGroup (Fin 2) ℚ) ∈ genericChartDomain 1 ℚ 1 ∧
      genericConfigurationChart 1 ℚ ![Y (1 / 4)] = genericConfigurationChart 1 ℚ ![Y 1] := by
  let t : SpecialLinearGroup (Fin 2) ℚ := ⟨!![2, 0; 0, 1 / 2], by rw [det_fin_two_of]; norm_num⟩
  have ht : t ∈ (diagonalCartan : Subgroup (SpecialLinearGroup (Fin 2) ℚ)) :=
    ⟨(mem_upperBorel_two t).2 rfl, (mem_lowerBorel_two t).2 rfl⟩
  have e : (fun j => t * (![Y 1] : Fin 1 → SpecialLinearGroup (Fin 2) ℚ) j * t⁻¹) =
      ![Y (1 / 4)] := by
    funext j
    fin_cases j
    show t * Y 1 * t⁻¹ = Y (1 / 4)
    apply Subtype.ext
    rw [coe_mul, coe_mul, coe_inv, adjugate_fin_two]
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [t, Y, mul_apply, Fin.sum_univ_two]
  have hc := genericConfigurationChart_conj_cartan_sl2 t ht ![Y 1]
  rw [e] at hc
  refine ⟨⟨fun j => ?_, ?_⟩, hc⟩
  · fin_cases j
    show Y (1 / 4 : ℚ) ∈ lowerUnipotentStar 1 ℚ
    obtain ⟨-, hd⟩ := (unipotentStar_sl2 (K := ℚ)).1
    obtain ⟨b, hb, b', hb', hbb⟩ := mem_doubleCoset.1 hd
    have e0 : Y (1 / 4 : ℚ) = t * Y 1 * t⁻¹ := (congrFun e 0).symm
    refine ⟨Y_mem _, mem_doubleCoset.2 ⟨t * b, mul_mem ht.1 (SetLike.mem_coe.1 hb), b' * t⁻¹,
      mul_mem (SetLike.mem_coe.1 hb') (inv_mem ht.1), ?_⟩⟩
    rw [e0, hbb]
    group
  · rw [hc]
    exact chart_mem_genericChartDomain.2

end FlagGenericSanity
