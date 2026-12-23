import Canon.Algebra.Vertex.Heisenberg.Fock
import Canon.Algebra.Vertex.Heisenberg.Fock.Sanity

set_option maxSynthPendingDepth 3

open TensorProduct LieModule.Cohomology LieAlgebra LieAlgebra.FockModule

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.Algebra.Vertex.Heisenberg.Fock

variable (c : twoCocycle ℚ (loopAlgebra ℚ ℤ ℚ) (TrivialLieModule ℚ (loopAlgebra ℚ ℤ ℚ) ℚ))
  (χ χ' : Module.Dual ℚ ℚ)

/-- The zero-mode shift `x ↦ x + (χ - χ')(x₀) 𝟏` of `ĥ = ofTwoCocycle c`, `h = ℚ`. -/
def shift : ofTwoCocycle c →ₗ⁅ℚ⁆ ofTwoCocycle c where
  toFun x := ofProd c (((ofProd c).symm x).1, ((ofProd c).symm x).2 +
    (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm
      ((χ - χ') (LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd c).symm x).1 0)))
  map_add' x y := by
    rw [← of_add]
    congr 1
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, Finsupp.add_apply, Prod.mk_add_mk]
    abel_nf
  map_smul' r x := by
    rw [RingHom.id_apply, ← of_smul]
    congr 1
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Finsupp.smul_apply,
      Prod.smul_mk, smul_add]
  map_lie' {x y} := by
    rw [bracket_ofTwoCocycle, bracket_ofTwoCocycle]
    simp [Sanity.loop_lie_eq_zero, trivial_lie_zero]

theorem shift_mode (a : ℚ) (n : ℤ) (hn : n ≠ 0) : shift c χ χ' (mode c a n) = mode c a n := by
  change ofProd c _ = _
  simp only [mode, Equiv.symm_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
    Finsupp.single_apply, if_neg hn, map_zero, add_zero]

theorem shift_mode_zero (a : ℚ) :
    shift c χ χ' (mode c a 0) = mode c a 0 + (χ a - χ' a) • central c := by
  change ofProd c _ = _
  simp only [mode, central, Equiv.symm_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
    Finsupp.single_eq_same, ← of_smul, ← of_add]
  congr 1
  ext
  · simp
  · simp only [zero_add, Prod.snd_add, Prod.smul_snd, LinearMap.sub_apply]
    rw [← map_smul, smul_eq_mul, mul_one]

theorem shift_central : shift c χ χ' (central c) = central c := by
  change ofProd c _ = _
  simp [central]

/-- `Φ = U(shift) : U(ĥ) → U(ĥ)`. -/
def shiftU : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c) →ₐ[ℚ]
    UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c) :=
  UniversalEnvelopingAlgebra.lift ℚ ((UniversalEnvelopingAlgebra.ι ℚ).comp (shift c χ χ'))

theorem shiftU_ι (x : ofTwoCocycle c) :
    shiftU c χ χ' (UniversalEnvelopingAlgebra.ι ℚ x) =
      UniversalEnvelopingAlgebra.ι ℚ (shift c χ χ' x) := by
  rw [shiftU, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]

/-- `Φ` as a `Φ`-semilinear self-map of the left regular `U(ĥ)`-module. -/
def shiftSL : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c) →ₛₗ[(shiftU c χ χ' :
    UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c) →+*
      UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c))]
    UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c) where
  toFun := shiftU c χ χ'
  map_add' := map_add _
  map_smul' := map_mul _

theorem shiftSL_apply (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c)) :
    shiftSL c χ χ' u = shiftU c χ χ' u :=
  rfl

theorem span_le_comap :
    Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c)) (relations c χ) ≤
      (Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c)) (relations c χ')).comap
        (shiftSL c χ χ') := by
  rw [Submodule.span_le]
  rintro x ((⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩) | rfl)
  · rw [SetLike.mem_coe, Submodule.mem_comap, shiftSL_apply]
    rw [shiftU_ι, shift_mode c χ χ' a n hn.ne']
    exact Submodule.subset_span (Or.inl (Or.inl ⟨a, n, hn, rfl⟩))
  · rw [SetLike.mem_coe, Submodule.mem_comap, shiftSL_apply]
    rw [map_sub, shiftU_ι, AlgHom.commutes, shift_mode_zero, map_add, map_smul]
    have e : UniversalEnvelopingAlgebra.ι ℚ (mode c a 0) +
        (χ a - χ' a) • UniversalEnvelopingAlgebra.ι ℚ (central c) - algebraMap ℚ _ (χ a) =
        (UniversalEnvelopingAlgebra.ι ℚ (mode c a 0) - algebraMap ℚ _ (χ' a)) +
          (χ a - χ' a) • (UniversalEnvelopingAlgebra.ι ℚ (central c) - 1) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [smul_sub, sub_smul]
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩)))
      (Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inr rfl)))
  · rw [SetLike.mem_coe, Submodule.mem_comap, shiftSL_apply]
    rw [map_sub, shiftU_ι, shift_central, map_one]
    exact Submodule.subset_span (Or.inr rfl)

/-- `[u] ↦ [Φ u] : π_χ → π_χ'`. -/
def shiftMap : FockModule c χ →ₗ[ℚ] FockModule c χ' where
  toFun := Submodule.mapQ _ _ (shiftSL c χ χ') (span_le_comap c χ χ')
  map_add' := map_add _
  map_smul' r v := by
    induction v using Submodule.Quotient.induction_on with
    | H u =>
      rw [← Submodule.Quotient.mk_smul, Submodule.mapQ_apply, Submodule.mapQ_apply,
        RingHom.id_apply, ← Submodule.Quotient.mk_smul]
      exact congrArg Submodule.Quotient.mk (map_smul (shiftU c χ χ') r u)

theorem shiftMap_mk (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c)) :
    shiftMap c χ χ' (Submodule.Quotient.mk u) = Submodule.Quotient.mk (shiftU c χ χ' u) :=
  rfl

/-- The translation operator `T : π_χ → π_χ'` of the free boson, for any level `c`. -/
def translationShift : Translation c χ χ' where
  toLinearMap := shiftMap c χ χ'
  map_highestWeight := by
    rw [highestWeight, highestWeight, shiftMap_mk, map_one]
  comp_act_mode a n hn := by
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with
    | H u =>
      change shiftMap c χ χ' (UniversalEnvelopingAlgebra.ι ℚ (mode c a n) •
          Submodule.Quotient.mk u) =
        UniversalEnvelopingAlgebra.ι ℚ (mode c a n) • shiftMap c χ χ' (Submodule.Quotient.mk u)
      rw [← Submodule.Quotient.mk_smul, shiftMap_mk, shiftMap_mk, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, smul_eq_mul, map_mul, shiftU_ι, shift_mode c χ χ' a n hn]

/-- The translation operator `T : π_0 → π_1` of one free boson at level one
(`[b_m, b_n] = m δ_{m+n,0} 𝟏`, `h = ℚ`, momentum `χ' = id`, i.e. `γ = 1`): Frenkel's
`T_{μ,ν} : Π_{0,0} → Π_{μ,ν}` for a single boson, identifying `π_0` and `π_1` as modules over the
non-zero modes.
See more: Frenkel, Langlands correspondence for loop groups, §7.2.3, p. 207. -/
def translationOne : Translation Sanity.c₁ 0 (LinearMap.id : Module.Dual ℚ ℚ) :=
  translationShift Sanity.c₁ 0 LinearMap.id

/-- The momentum really moves: `χ = 0 ≠ id = χ'`, so this is not the `γ = 0` identity. -/
theorem translationOne_momentum_ne :
    (0 : Module.Dual ℚ ℚ) ≠ (LinearMap.id : Module.Dual ℚ ℚ) := by
  intro h0
  have := LinearMap.congr_fun h0 1
  simp at this

/-- `T b_{-1}|0⟩ = b_{-1}|1⟩`. -/
theorem translationOne_mode_neg_one :
    translationOne.toLinearMap
        (act Sanity.c₁ 0 (mode Sanity.c₁ 1 (-1)) (highestWeight Sanity.c₁ 0)) =
      act Sanity.c₁ LinearMap.id (mode Sanity.c₁ 1 (-1))
        (highestWeight Sanity.c₁ LinearMap.id) := by
  rw [← LinearMap.comp_apply, translationOne.comp_act_mode 1 (-1) (by norm_num),
    LinearMap.comp_apply, translationOne.map_highestWeight]

section LevelOne

open VertexOperator

/-- The action of `ĥ` on `π_χ` is a Lie algebra map: `[x·, y·] = [x, y]·`. -/
theorem lie_act (x y : ofTwoCocycle c) : ⁅act c χ x, act c χ y⁆ = act c χ ⁅x, y⁆ := by
  refine LinearMap.ext fun v => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  change UniversalEnvelopingAlgebra.ι ℚ x • UniversalEnvelopingAlgebra.ι ℚ y • v -
      UniversalEnvelopingAlgebra.ι ℚ y • UniversalEnvelopingAlgebra.ι ℚ x • v =
    UniversalEnvelopingAlgebra.ι ℚ ⁅x, y⁆ • v
  rw [LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul]

/-- `x ∈ ĥ` commutes in `U(ĥ)` with every `u` if `[x, ·] = 0`. -/
theorem commute_ι_of_lie_eq_zero (z : ofTwoCocycle c) (hz : ∀ x : ofTwoCocycle c, ⁅z, x⁆ = 0)
    (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle c)) :
    Commute (UniversalEnvelopingAlgebra.ι ℚ z) u := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle c)) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | ι x =>
    have h := (UniversalEnvelopingAlgebra.ι ℚ).map_lie z x
    rw [hz, map_zero, Ring.lie_def] at h
    exact sub_eq_zero.mp h.symm
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `𝟏` acts on `π_χ` by `1`. -/
theorem act_central_eq_one : act c χ (central c) = 1 := by
  have hz : ∀ x : ofTwoCocycle c, ⁅central c, x⁆ = 0 := fun x => by
    rw [bracket_ofTwoCocycle]
    simp [central, trivial_lie_zero]
    exact of_zero c
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | H u =>
    change UniversalEnvelopingAlgebra.ι ℚ (central c) • (Submodule.Quotient.mk u : FockModule c χ) =
      Submodule.Quotient.mk u
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero, (commute_ι_of_lie_eq_zero c _ hz u).eq, ← mul_sub_one,
      ← smul_eq_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

/-- At level one, `[b_n, x] = 0` as soon as `x` has no `t^{-n}` component. -/
theorem lie_mode_eq_zero (n : ℤ) (x : ofTwoCocycle Sanity.c₁)
    (hx : LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₁).symm x).1 (-n) = 0) :
    ⁅mode Sanity.c₁ 1 n, x⁆ = 0 := by
  rw [bracket_ofTwoCocycle]
  simp only [mode, Equiv.symm_apply_apply]
  refine (congrArg (ofProd Sanity.c₁) (Prod.ext (Sanity.loop_lie_eq_zero _ _) ?_)).trans
    (of_zero _)
  simp only [sub_zero, trivial_lie_zero, add_zero, Prod.snd_zero]
  change (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm
    (LoopAlgebra.residuePairing ℚ ℤ ℚ (-LinearMap.mul ℚ ℚ) (AddMonoidAlgebra.single n 1 ⊗ₜ 1)
      ((ofProd Sanity.c₁).symm x).1) = 0
  rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul]
  refine (congrArg _ (Finset.sum_eq_zero fun a ha => ?_)).trans (map_zero _)
  rw [Finsupp.mem_support_iff] at ha
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact absurd (by rw [show a = -n by omega]; exact hx) ha
  · simp

/-- At level one, `b_n` commutes in `U(ĥ)` with any given `u` for all large `n`. -/
theorem eventually_commute (u : UniversalEnvelopingAlgebra ℚ (ofTwoCocycle Sanity.c₁)) :
    ∃ N : ℤ, ∀ n, N ≤ n → Commute (UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₁ 1 n)) u := by
  have hs : Function.Surjective
      (UniversalEnvelopingAlgebra.mkAlgHom ℚ (ofTwoCocycle Sanity.c₁)) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, fun n _ => ?_⟩
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | ι x =>
    obtain ⟨B, hB⟩ := ((LoopAlgebra.toFinsupp ℚ ℤ ℚ
      ((ofProd Sanity.c₁).symm x).1).support.image (fun a => -a)).bddAbove
    refine ⟨B + 1, fun n hn => ?_⟩
    have hx : LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₁).symm x).1 (-n) = 0 := by
      by_contra h
      have := hB (Finset.mem_image.2 ⟨-n, Finsupp.mem_support_iff.2 h, neg_neg n⟩)
      omega
    have h := (UniversalEnvelopingAlgebra.ι ℚ).map_lie (mode Sanity.c₁ 1 n) x
    rw [lie_mode_eq_zero n x hx, map_zero, Ring.lie_def] at h
    exact sub_eq_zero.mp h.symm
  | mul a b ha hb =>
    obtain ⟨Na, ha⟩ := ha
    obtain ⟨Nb, hb⟩ := hb
    refine ⟨max Na Nb, fun n hn => ?_⟩
    rw [map_mul]
    exact (ha n (le_of_max_le_left hn)).mul_right (hb n (le_of_max_le_right hn))
  | add a b ha hb =>
    obtain ⟨Na, ha⟩ := ha
    obtain ⟨Nb, hb⟩ := hb
    refine ⟨max Na Nb, fun n hn => ?_⟩
    rw [map_add]
    exact (ha n (le_of_max_le_left hn)).add_right (hb n (le_of_max_le_right hn))

/-- `b_{a,n} = a b_{1,n}` on `π_χ`. -/
theorem act_mode_eq_smul (a : ℚ) (n : ℤ) :
    act c χ (mode c a n) = a • act c χ (mode c 1 n) := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, ← Sanity.act_mode_smul, smul_eq_mul, mul_one]

/-- Smoothness of `π_0` at level one: `b_{a,n} v = 0` for `n ≫ 0`. -/
theorem act_mode_eventually_zero (a : ℚ) (v : FockModule Sanity.c₁ 0) :
    ∃ N : ℤ, ∀ n, N ≤ n → act Sanity.c₁ 0 (mode Sanity.c₁ a n) v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H u =>
    obtain ⟨N, hN⟩ := eventually_commute u
    refine ⟨max N 1, fun n hn => ?_⟩
    rw [act_mode_eq_smul, LinearMap.smul_apply]
    change a • (UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₁ 1 n) •
      (Submodule.Quotient.mk u : FockModule Sanity.c₁ 0)) = 0
    have hmem : u * UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₁ 1 n) ∈
        Submodule.span (UniversalEnvelopingAlgebra ℚ (ofTwoCocycle Sanity.c₁))
          (relations Sanity.c₁ 0) := by
      rw [← smul_eq_mul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inl ⟨1, n, by omega, rfl⟩)))
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, (hN n (le_of_max_le_left hn)).eq,
      (Submodule.Quotient.mk_eq_zero _).2 hmem, smul_zero]

/-- `[b_m, b_n] = m δ_{m+n,0} 𝟏` in `ĥ` at level one. -/
theorem lie_mode_mode (m n : ℤ) :
    ⁅mode Sanity.c₁ 1 m, mode Sanity.c₁ 1 n⁆ =
      (if m + n = 0 then (m : ℚ) else 0) • central Sanity.c₁ := by
  rw [bracket_ofTwoCocycle]
  simp only [mode, central, Equiv.symm_apply_apply]
  rw [← of_smul]
  refine congrArg (ofProd Sanity.c₁) (Prod.ext ?_ ?_)
  · rw [Sanity.loop_lie_eq_zero, Prod.smul_fst, smul_zero]
  · simp only [lie_zero, add_zero, sub_zero, Prod.smul_snd]
    change (TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm
      (LoopAlgebra.residuePairing ℚ ℤ ℚ (-LinearMap.mul ℚ ℚ) (AddMonoidAlgebra.single m 1 ⊗ₜ 1)
        (AddMonoidAlgebra.single n 1 ⊗ₜ 1)) = _
    rw [← map_smul, smul_eq_mul, mul_one]
    congr 1
    rw [LoopAlgebra.residuePairing_apply_apply, LoopAlgebra.toFinsupp_single_tmul,
      LoopAlgebra.toFinsupp_single_tmul, Finsupp.sum_single_index (by simp),
      Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · simp only [LinearMap.neg_apply, LinearMap.mul_apply', mul_one, smul_neg, zsmul_eq_mul]
      have : (n : ℚ) = -m := by exact_mod_cast (show n = -m by omega)
      rw [this]
      ring
    · omega
    · omega
    · simp

/-- `(r x)· = r (x·)` on `π_χ`. -/
theorem act_smul (r : ℚ) (x : ofTwoCocycle c) : act c χ (r • x) = r • act c χ x := by
  refine LinearMap.ext fun v => ?_
  change UniversalEnvelopingAlgebra.ι ℚ (r • x) • v = r • (UniversalEnvelopingAlgebra.ι ℚ x • v)
  rw [map_smul, smul_assoc]

/-- `[b_{a,m}, b_{a',n}] = m a a' δ_{m+n,0}` on `π_0` at level one. -/
theorem lie_act_mode (a a' : ℚ) (m n : ℤ) :
    ⁅act Sanity.c₁ 0 (mode Sanity.c₁ a m), act Sanity.c₁ 0 (mode Sanity.c₁ a' n)⁆ =
      (if m + n = 0 then (m : ℚ) * a * a' else 0) • 1 := by
  rw [act_mode_eq_smul, act_mode_eq_smul Sanity.c₁ 0 a', smul_lie, lie_smul, lie_act,
    lie_mode_mode, act_smul, act_central_eq_one, smul_smul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem currentOne_bddBelow (a : ℚ) (v : FockModule Sanity.c₁ 0) :
    BddBelow (Function.support fun k : ℤ =>
      act Sanity.c₁ 0 (mode Sanity.c₁ a (-k - 1)) v) := by
  obtain ⟨N, hN⟩ := act_mode_eventually_zero a v
  refine ⟨-N - 1, fun k hk => ?_⟩
  by_contra h
  exact hk (hN _ (by omega))

/-- The current `b_a(z) = ∑ b_{a,n} z^{-n-1}` of the level-one Heisenberg algebra on `π_0`. -/
def currentOne (a : ℚ) : VertexOperator ℚ (FockModule Sanity.c₁ 0) :=
  VertexOperator.of_coeff (fun k => act Sanity.c₁ 0 (mode Sanity.c₁ a (-k - 1)))
    (currentOne_bddBelow a)

theorem currentOne_ncoeff (a : ℚ) (n : ℤ) :
    (currentOne a)[[n]] = act Sanity.c₁ 0 (mode Sanity.c₁ a n) := by
  rw [currentOne, VertexOperator.ncoeff_of_coeff, show -(-n - 1) - 1 = n by ring]

/-- Locality of the level-one currents, `(z - w)² [b_a(z), b_{a'}(w)] = 0`, on modes. -/
theorem currentOne_local (a a' : ℚ) (m n : ℤ) :
    ∑ i ∈ Finset.range (2 + 1), ((-1 : ℤ) ^ i * (Nat.choose 2 i)) •
      ⁅(currentOne a)[[m + (2 : ℕ) - i]], (currentOne a')[[n + i]]⁆ = 0 := by
  have key : ∀ (k : ℤ) (q : ℚ), k • (q • (1 : Module.End ℚ (FockModule Sanity.c₁ 0))) =
      ((k : ℚ) * q) • 1 := fun k q => by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  simp only [currentOne_ncoeff, lie_act_mode, Finset.sum_range_succ, Finset.sum_range_zero, key,
    zero_add, ← add_smul]
  refine (congrArg (· • (1 : Module.End ℚ (FockModule Sanity.c₁ 0))) ?_).trans (zero_smul ℚ _)
  by_cases h : m + n + 2 = 0
  · obtain rfl : n = -m - 2 := by omega
    rw [if_pos (by push_cast; omega), if_pos (by push_cast; omega), if_pos (by push_cast; omega)]
    norm_num [Nat.choose]
    ring
  · rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_neg (by push_cast; omega)]
    simp

end LevelOne

section LevelZero

open VertexOperator HVertexOperator

/-- `ĥ` at level `0`, `h = ℚ`. -/
abbrev L0 : Type := ofTwoCocycle Sanity.c₀

/-- `U(ĥ)` at level `0`. -/
abbrev U0 : Type := UniversalEnvelopingAlgebra ℚ L0

/-- `π_0` at level `0`. -/
abbrev F0 : Type := FockModule Sanity.c₀ 0

/-- The left ideal of the relations of `|0⟩`. -/
abbrev I0 : Submodule U0 U0 := Submodule.span U0 (relations Sanity.c₀ 0)

theorem lie_L0 (x y : L0) : ⁅x, y⁆ = 0 := by
  rw [bracket_ofTwoCocycle]
  simp only [Sanity.loop_lie_eq_zero, trivial_lie_zero, sub_zero, add_zero]
  exact of_zero _

theorem U0_induction {P : U0 → Prop} (alg : ∀ r : ℚ, P (algebraMap ℚ U0 r))
    (hι : ∀ x : L0, P (UniversalEnvelopingAlgebra.ι ℚ x)) (mul : ∀ a b, P a → P b → P (a * b))
    (add : ∀ a b, P a → P b → P (a + b)) (u : U0) : P u := by
  have hs : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ L0) :=
    RingCon.mkₐ_surjective _
  obtain ⟨t, rfl⟩ := hs u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact alg r
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- `U(ĥ)` is commutative at level `0`. -/
theorem U0_comm (u v : U0) : u * v = v * u := by
  have hι : ∀ (x : L0) (w : U0), Commute (UniversalEnvelopingAlgebra.ι ℚ x) w := fun x w =>
    commute_ι_of_lie_eq_zero Sanity.c₀ x (lie_L0 x) w
  exact (U0_induction (P := fun u => ∀ v : U0, Commute u v)
    (fun r v => Algebra.commute_algebraMap_left r v) hι
    (fun a b ha hb v => (ha v).mul_left (hb v)) (fun a b ha hb v => (ha v).add_left (hb v))
    u v).eq

theorem powerSeries_comm (f g : PowerSeries U0) : f * g = g * f := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => U0_comm _ _

/-- `dc k n = C(k - n - 1, k)`: `T^{(k)} b_n = dc k n b_{n-k}`. -/
def dc : ℕ → ℤ → ℚ
  | 0, _ => 1
  | k + 1, n => ((k : ℚ) - n) / (k + 1) * dc k n

theorem dc_eq_zero (n : ℕ) : ∀ j : ℕ, n < j → dc j n = 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [dc, dc_eq_zero n j h', mul_zero]
    · rw [dc]
      simp

theorem dc_neg (k : ℕ) : ∀ i : ℕ, dc i (-(k : ℤ) - 1) = ((i + k).choose k : ℚ)
  | 0 => by simp [dc]
  | i + 1 => by
    rw [dc, dc_neg k i]
    have h := Nat.add_one_mul_choose_eq (i + k) i
    rw [Nat.choose_symm_add] at h
    have h2 : (i + 1 + k).choose k = (i + k + 1).choose (i + 1) := by
      rw [← Nat.choose_symm_add, show i + 1 + k = i + k + 1 by omega]
    rw [h2]
    have hq : ((i + k + 1 : ℕ) : ℚ) * ((i + k).choose k : ℚ) =
        ((i + k + 1).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    field_simp
    linear_combination hq

/-- `T^{(k)}` on the loop part `ℤ →₀ ℚ`: `tⁿ ↦ dc k n t^{n-k}`. -/
def Dfin (k : ℕ) : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) :=
  Finsupp.lsum ℚ fun n => dc k n • Finsupp.lsingle (n - k)

theorem Dfin_single (k : ℕ) (n : ℤ) (r : ℚ) :
    Dfin k (Finsupp.single n r) = dc k n • Finsupp.single (n - k) r := by
  rw [Dfin, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply]

theorem Dfin_zero : Dfin 0 = LinearMap.id :=
  Finsupp.lhom_ext fun n r => by
    rw [Dfin_single, LinearMap.id_apply, dc, one_smul, Nat.cast_zero, sub_zero]

theorem Dfin_one_comp (k : ℕ) : Dfin 1 ∘ₗ Dfin k = (k + 1 : ℚ) • Dfin (k + 1) :=
  Finsupp.lhom_ext fun n r => by
    rw [LinearMap.comp_apply, LinearMap.smul_apply, Dfin_single, map_smul, Dfin_single,
      Dfin_single, smul_smul, smul_smul]
    congr 1
    · simp only [dc]
      push_cast
      field_simp
      ring
    · congr 1
      push_cast
      ring

/-- `T^{(k)}` on `ĥ`: `b_{a,n} ↦ dc k n b_{a,n-k}`, `𝟏 ↦ δ_{k,0} 𝟏`. -/
def D (k : ℕ) : L0 →ₗ[ℚ] L0 where
  toFun x := ofProd Sanity.c₀ ((LoopAlgebra.toFinsupp ℚ ℤ ℚ).symm
      (Dfin k (LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₀).symm x).1)),
    if k = 0 then ((ofProd Sanity.c₀).symm x).2 else 0)
  map_add' x y := by
    rw [← of_add]
    congr 1
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    split_ifs <;> simp
  map_smul' r x := by
    rw [RingHom.id_apply, ← of_smul]
    congr 1
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk]
    split_ifs <;> simp

theorem D_fst (k : ℕ) (x : L0) : ((ofProd Sanity.c₀).symm (D k x)).1 =
    (LoopAlgebra.toFinsupp ℚ ℤ ℚ).symm
      (Dfin k (LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₀).symm x).1)) :=
  rfl

theorem D_snd (k : ℕ) (x : L0) : ((ofProd Sanity.c₀).symm (D k x)).2 =
    if k = 0 then ((ofProd Sanity.c₀).symm x).2 else 0 :=
  rfl

theorem D_zero (x : L0) : D 0 x = x := by
  change ofProd Sanity.c₀ _ = _
  simp [Dfin_zero]

theorem D_one_D (k : ℕ) (x : L0) : D 1 (D k x) = (k + 1 : ℚ) • D (k + 1) x := by
  change ofProd Sanity.c₀ _ = _ • ofProd Sanity.c₀ _
  rw [← of_smul]
  congr 1
  simp only [D_fst, D_snd, LinearEquiv.apply_symm_apply, one_ne_zero, if_false,
    Nat.succ_ne_zero, Prod.smul_mk, smul_zero]
  congr 1
  rw [← map_smul, ← LinearMap.smul_apply, ← Dfin_one_comp, LinearMap.comp_apply]

theorem D_mode (k : ℕ) (a : ℚ) (n : ℤ) :
    D k (mode Sanity.c₀ a n) = dc k n • mode Sanity.c₀ a (n - k) := by
  change ofProd Sanity.c₀ _ = _ • ofProd Sanity.c₀ _
  rw [← of_smul]
  congr 1
  simp only [mode, Equiv.symm_apply_apply, LoopAlgebra.toFinsupp_single_tmul, Dfin_single,
    Finsupp.smul_single, LoopAlgebra.toFinsupp_symm_single, Prod.smul_mk, smul_zero, ite_self,
    tmul_smul]

theorem D_central (k : ℕ) : D k (central Sanity.c₀) = if k = 0 then central Sanity.c₀ else 0 := by
  change ofProd Sanity.c₀ _ = _
  split_ifs with hk
  · subst hk
    simp [central, Dfin_zero]
  · simp only [central, Equiv.symm_apply_apply]
    exact of_zero _

/-- `e^{zT}` on generators: `x ↦ ∑_k T^{(k)} x z^k`. -/
def expT : L0 →ₗ⁅ℚ⁆ PowerSeries U0 where
  toFun x := PowerSeries.mk fun k => UniversalEnvelopingAlgebra.ι ℚ (D k x)
  map_add' x y := by
    ext k
    simp [map_add]
  map_smul' r x := by
    ext k
    simp [map_smul]
  map_lie' {x y} := by
    rw [lie_L0, Ring.lie_def, powerSeries_comm, sub_self]
    ext k
    simp

theorem expT_apply (x : L0) :
    expT x = PowerSeries.mk fun k => UniversalEnvelopingAlgebra.ι ℚ (D k x) :=
  rfl

/-- `e^{zT} : U(ĥ) → U(ĥ)[[z]]`. -/
def expTU : U0 →ₐ[ℚ] PowerSeries U0 :=
  UniversalEnvelopingAlgebra.lift ℚ expT

/-- `T^{(k)} = ∂^k / k!` on `U(ĥ)`, the `z^k`-coefficient of `e^{zT}`. -/
def Tu (k : ℕ) : U0 →ₗ[ℚ] U0 where
  toFun u := PowerSeries.coeff k (expTU u)
  map_add' u v := by rw [map_add, map_add]
  map_smul' r u := by rw [map_smul, PowerSeries.coeff_smul, RingHom.id_apply]

theorem Tu_apply (k : ℕ) (u : U0) : Tu k u = PowerSeries.coeff k (expTU u) :=
  rfl

theorem Tu_ι (k : ℕ) (x : L0) :
    Tu k (UniversalEnvelopingAlgebra.ι ℚ x) = UniversalEnvelopingAlgebra.ι ℚ (D k x) := by
  rw [Tu_apply, expTU, UniversalEnvelopingAlgebra.lift_ι_apply, expT_apply, PowerSeries.coeff_mk]

theorem Tu_one (k : ℕ) : Tu k 1 = if k = 0 then 1 else 0 := by
  rw [Tu_apply, map_one, PowerSeries.coeff_one]

theorem Tu_mul (k : ℕ) (u v : U0) :
    Tu k (u * v) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, Tu p.1 u * Tu p.2 v := by
  rw [Tu_apply, map_mul, PowerSeries.coeff_mul]
  rfl

theorem Tu_algebraMap (k : ℕ) (r : ℚ) :
    Tu k (algebraMap ℚ U0 r) = if k = 0 then algebraMap ℚ U0 r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Tu_one]
  split_ifs <;> simp

theorem Tu_zero_apply (u : U0) : Tu 0 u = u := by
  induction u using U0_induction with
  | alg r => rw [Tu_algebraMap, if_pos rfl]
  | hι x => rw [Tu_ι, D_zero]
  | mul a b ha hb => rw [Tu_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]

theorem Tu_one_mul (u v : U0) : Tu 1 (u * v) = Tu 1 u * v + u * Tu 1 v := by
  rw [Tu_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Tu_zero_apply, Tu_zero_apply, add_comm]

theorem Tu_one_Tu (u : U0) : ∀ k : ℕ, Tu 1 (Tu k u) = (k + 1 : ℚ) • Tu (k + 1) u := by
  induction u using U0_induction with
  | alg r =>
    intro k
    rw [Tu_algebraMap, Tu_algebraMap, if_neg (Nat.succ_ne_zero k)]
    split_ifs <;> simp [Tu_algebraMap]
  | hι x => intro k; rw [Tu_ι, Tu_ι, D_one_D, map_smul, Tu_ι]
  | add a b ha hb => intro k; rw [map_add, map_add, ha, hb, map_add, smul_add]
  | mul a b ha hb =>
    intro k
    rw [Tu_mul, map_sum]
    simp only [Tu_one_mul, ha, hb]
    have key : (k + 1 : ℚ) •
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), Tu p.1 a * Tu p.2 b =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          ((p.1 : ℚ) • (Tu p.1 a * Tu p.2 b) + (p.2 : ℚ) • (Tu p.1 a * Tu p.2 b)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← add_smul]
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      congr 1
      exact_mod_cast this.symm
    rw [Tu_mul, key]
    conv_rhs => rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ']
    rw [Finset.sum_add_distrib]
    simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_succ, smul_mul_assoc,
      mul_smul_comm]

/-- `mk : U(ĥ) → π_0` as a `ℚ`-linear map. -/
abbrev mkq : U0 →ₗ[ℚ] F0 := I0.mkQ.restrictScalars ℚ

/-- A `ℚ`-linear map on `U(ĥ)` vanishing on the relations ideal, as a map on `π_0`. -/
def liftF {M : Type*} [AddCommGroup M] [Module ℚ M] (f : U0 →ₗ[ℚ] M)
    (hf : ∀ u ∈ I0, f u = 0) : F0 →ₗ[ℚ] M :=
  (Submodule.liftQ (I0.restrictScalars ℚ) f fun u hu => LinearMap.mem_ker.2 (hf u hu)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℚ I0).symm.toLinearMap

theorem liftF_mk {M : Type*} [AddCommGroup M] [Module ℚ M] (f : U0 →ₗ[ℚ] M)
    (hf : ∀ u ∈ I0, f u = 0) (u : U0) : liftF f hf (Submodule.Quotient.mk u) = f u :=
  rfl

theorem mode_mem (a : ℚ) (n : ℤ) (hn : 0 ≤ n) :
    UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ a n) ∈ I0 := by
  rcases hn.lt_or_eq with h | rfl
  · exact Submodule.subset_span (Or.inl (Or.inl ⟨a, n, h, rfl⟩))
  · have e : UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ a 0) =
        UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ a 0) -
          algebraMap ℚ U0 ((0 : Module.Dual ℚ ℚ) a) := by simp
    rw [e]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩))

theorem Tu_ι_mode_mem (a : ℚ) (n : ℤ) (hn : 0 ≤ n) (k : ℕ) :
    Tu k (UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ a n)) ∈ I0 := by
  rw [Tu_ι, D_mode, map_smul]
  by_cases hlt : n - k < 0
  · have h0 : dc k n = 0 := by
      have := dc_eq_zero n.toNat k (by omega)
      rwa [Int.toNat_of_nonneg hn] at this
    rw [h0, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_of_tower_mem _ _ (mode_mem a _ (by omega))

theorem Tu_rel (k : ℕ) {r : U0} (hr : r ∈ relations Sanity.c₀ 0) : Tu k r ∈ I0 := by
  rcases hr with ((⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩) | rfl)
  · exact Tu_ι_mode_mem a n hn.le k
  · rw [LinearMap.zero_apply, map_zero, sub_zero]
    exact Tu_ι_mode_mem a 0 le_rfl k
  · rw [map_sub, Tu_ι, D_central, Tu_one]
    split_ifs
    · exact Submodule.subset_span (Or.inr rfl)
    · rw [map_zero, sub_zero]
      exact zero_mem _

theorem Tu_mem {u : U0} (hu : u ∈ I0) : ∀ k, Tu k u ∈ I0 := by
  induction hu using Submodule.span_induction with
  | mem r hr => exact fun k => Tu_rel k hr
  | zero => exact fun k => by rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => exact fun k => by rw [map_add]; exact add_mem (hx k) (hy k)
  | smul w x _ hx =>
    exact fun k => by
      rw [smul_eq_mul, Tu_mul]
      exact Submodule.sum_mem _ fun p _ => by
        rw [← smul_eq_mul]
        exact Submodule.smul_mem _ _ (hx p.2)

/-- `T^{(k)}` on `π_0`. -/
def Tbar (k : ℕ) : Module.End ℚ F0 :=
  liftF (mkq ∘ₗ Tu k) fun _ hu => (Submodule.Quotient.mk_eq_zero _).2 (Tu_mem hu k)

theorem Tbar_mk (k : ℕ) (u : U0) :
    Tbar k (Submodule.Quotient.mk u) = Submodule.Quotient.mk (Tu k u) :=
  rfl

/-- Left multiplication `U(ĥ) → End(π_0)`. -/
def Mu : U0 →ₗ[ℚ] Module.End ℚ F0 where
  toFun u :=
    { toFun := fun v => u • v
      map_add' := smul_add u
      map_smul' := fun r v => by
        rw [RingHom.id_apply, ← algebraMap_smul U0 r v, ← algebraMap_smul U0 r (u • v),
          smul_smul, smul_smul, Algebra.commutes] }
  map_add' u u' := LinearMap.ext fun v => add_smul u u' v
  map_smul' r u := LinearMap.ext fun v => smul_assoc r u v

theorem Mu_eq_zero {u : U0} (hu : u ∈ I0) : Mu u = 0 := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    change u • (Submodule.Quotient.mk w : F0) = 0
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, U0_comm, Submodule.Quotient.mk_eq_zero,
      ← smul_eq_mul]
    exact Submodule.smul_mem _ _ hu

/-- The multiplication of the commutative algebra `π_0`, `A ↦ (B ↦ A·B)`. -/
def Mbar : F0 →ₗ[ℚ] Module.End ℚ F0 :=
  liftF Mu fun _ hu => Mu_eq_zero hu

theorem Mbar_mk (u : U0) (v : F0) : Mbar (Submodule.Quotient.mk u) v = u • v :=
  rfl

theorem mk_mul (u w : U0) :
    (Submodule.Quotient.mk (u * w) : F0) = u • Submodule.Quotient.mk w :=
  (Submodule.Quotient.mk_smul _ u w)

theorem Mbar_comm (p q : F0) : Commute (Mbar p) (Mbar q) := by
  induction p using Submodule.Quotient.induction_on with
  | H u =>
    induction q using Submodule.Quotient.induction_on with
    | H u' =>
      refine LinearMap.ext fun v => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, Mbar_mk, Mbar_mk, Mbar_mk, Mbar_mk,
        smul_smul, smul_smul, U0_comm]

theorem Mbar_one : Mbar (Submodule.Quotient.mk 1) = 1 :=
  LinearMap.ext fun v => one_smul U0 v

theorem Mbar_apply_one (B : F0) : Mbar B (Submodule.Quotient.mk 1) = B := by
  induction B using Submodule.Quotient.induction_on with
  | H u => rw [Mbar_mk, ← mk_mul, mul_one]

theorem Tbar_one_mk (k : ℕ) :
    Tbar k (Submodule.Quotient.mk 1) = if k = 0 then Submodule.Quotient.mk 1 else 0 := by
  rw [Tbar_mk, Tu_one]
  split_ifs <;> rfl

theorem Tbar_zero (B : F0) : Tbar 0 B = B := by
  induction B using Submodule.Quotient.induction_on with
  | H u => rw [Tbar_mk, Tu_zero_apply]

theorem lie_Tbar_Mbar (B : F0) : ⁅Tbar 1, Mbar B⁆ = Mbar (Tbar 1 B) := by
  induction B using Submodule.Quotient.induction_on with
  | H u =>
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with
    | H w =>
      change Tbar 1 (u • Submodule.Quotient.mk w) - u • Tbar 1 (Submodule.Quotient.mk w) =
        Mbar (Tbar 1 (Submodule.Quotient.mk u)) (Submodule.Quotient.mk w)
      rw [← mk_mul, Tbar_mk, Tbar_mk, ← mk_mul, Tbar_mk, Mbar_mk, ← mk_mul, Tu_one_mul,
        ← Submodule.Quotient.mk_sub, add_sub_cancel_right]

theorem Tbar_one_Tbar (k : ℕ) (B : F0) : Tbar 1 (Tbar k B) = (k + 1 : ℚ) • Tbar (k + 1) B := by
  induction B using Submodule.Quotient.induction_on with
  | H u => rw [Tbar_mk, Tbar_mk, Tbar_mk, Tu_one_Tu, Submodule.Quotient.mk_smul]

/-- The `z^j`-coefficient of `Y(A, z) = e^{zT}A · ` : `T^{(j)}A · ` for `j ≥ 0`, else `0`. -/
def Yc (A : F0) (j : ℤ) : Module.End ℚ F0 :=
  if 0 ≤ j then Mbar (Tbar j.toNat A) else 0

theorem Yc_add (A B : F0) (j : ℤ) : Yc (A + B) j = Yc A j + Yc B j := by
  simp only [Yc]
  split_ifs
  · rw [map_add, map_add]
  · rw [add_zero]

theorem Yc_bddBelow (A v : F0) : BddBelow (Function.support fun j => Yc A j v) :=
  ⟨0, fun j hj => by
    by_contra h
    exact hj (by simp only [Yc, if_neg (show ¬ 0 ≤ j by omega), LinearMap.zero_apply])⟩

/-- `Y(A, z)` for one `A`. -/
def Yop (A : F0) : VertexOperator ℚ F0 :=
  VertexOperator.of_coeff (Yc A) (Yc_bddBelow A)

theorem coeff_Yop (A : F0) : HVertexOperator.coeff (Yop A) = Yc A :=
  HVertexOperator.coeff_of_coeff _ _

/-- The state-field correspondence `Y(A, z)B = (e^{zT}A)·B` of `π_0` at level `0`. -/
def Y0 : F0 →ₗ[ℚ] VertexOperator ℚ F0 :=
  AddMonoidHom.toRatLinearMap
    { toFun := Yop
      map_zero' := by
        refine HVertexOperator.coeff_inj ?_
        rw [map_zero, coeff_Yop]
        funext j
        simp only [Yc, map_zero, ite_self, Pi.zero_apply]
      map_add' := fun A B => by
        refine HVertexOperator.coeff_inj ?_
        rw [map_add, coeff_Yop, coeff_Yop, coeff_Yop]
        funext j
        exact Yc_add A B j }

theorem ncoeff_Y0 (A : F0) (n : ℤ) : (Y0 A)[[n]] = Yc A (-n - 1) := by
  rw [ncoeff_apply]
  exact congrFun (coeff_Yop A) _

theorem lie_Yc_Yc (A B : F0) (j j' : ℤ) : ⁅Yc A j, Yc B j'⁆ = 0 := by
  simp only [Yc]
  split_ifs
  · rw [Ring.lie_def, (Mbar_comm _ _).eq, sub_self]
  · rw [lie_zero]
  · rw [zero_lie]
  · rw [zero_lie]

theorem highestWeight_c₀ : highestWeight Sanity.c₀ 0 = Submodule.Quotient.mk 1 :=
  rfl

theorem lie_Tbar_Y0 (a : F0) (n : ℤ) : ⁅Tbar 1, (Y0 a)[[n]]⁆ = -n • (Y0 a)[[n - 1]] := by
  rw [ncoeff_Y0, ncoeff_Y0]
  unfold Yc
  split_ifs with h1 h2 h2
  · rw [lie_Tbar_Mbar, Tbar_one_Tbar, map_smul,
      show (-(n - 1) - 1).toNat = (-n - 1).toNat + 1 by omega, ← Int.cast_smul_eq_zsmul ℚ]
    congr 1
    have e : (((-n - 1).toNat : ℤ) : ℚ) = ((-n - 1 : ℤ) : ℚ) := by rw [Int.toNat_of_nonneg h1]
    push_cast at e ⊢
    linarith
  · omega
  · rw [lie_zero, show n = 0 by omega, neg_zero, zero_smul]
  · rw [lie_zero, smul_zero]

theorem locality_Y0 (a b : F0) (m n : ℤ) :
    ∑ i ∈ Finset.range (0 + 1), ((-1 : ℤ) ^ i * (Nat.choose 0 i)) •
      ⁅(Y0 a)[[m + (0 : ℕ) - i]], (Y0 b)[[n + i]]⁆ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ncoeff_Y0, ncoeff_Y0, lie_Yc_Yc, smul_zero]

/-- The commutative vertex algebra `π_0` at level `0`: `|0⟩`, `T`, `Y(A, z)B = (e^{zT}A)·B`. -/
def vertexAlgebraZero : VertexAlgebra ℚ F0 where
  vacuum := highestWeight Sanity.c₀ 0
  translation := Tbar 1
  Y := Y0
  Y_vacuum n := by
    rw [ncoeff_Y0, Yc, highestWeight_c₀]
    split_ifs with h1 h2 h2
    · rw [show (-n - 1).toNat = 0 by omega, Tbar_one_mk, if_pos rfl, Mbar_one]
    · rw [Tbar_one_mk, if_neg (by omega), map_zero]
    · omega
    · rfl
  ncoeff_vacuum a n hn := by
    rw [ncoeff_Y0, Yc, if_neg (by omega), LinearMap.zero_apply]
  ncoeff_neg_one_vacuum a := by
    rw [ncoeff_Y0, Yc, if_pos (by omega), show (-(-1 : ℤ) - 1).toNat = 0 by rfl, Tbar_zero,
      highestWeight_c₀, Mbar_apply_one]
  translation_vacuum := by
    rw [highestWeight_c₀, Tbar_one_mk, if_neg one_ne_zero]
  lie_translation := lie_Tbar_Y0
  locality a b := ⟨0, fun m n => locality_Y0 a b m n⟩

theorem act_mk (x : L0) (u : U0) :
    act Sanity.c₀ 0 x (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι ℚ x * u) :=
  (mk_mul _ _).symm

/-- At level `0` the modes `b_{a,n}`, `n ≥ 0`, act by `0` on `π_0`. -/
theorem act_mode_nonneg (a : ℚ) (n : ℤ) (hn : 0 ≤ n) :
    act Sanity.c₀ 0 (mode Sanity.c₀ a n) = 0 := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | H u =>
    rw [act_mk, U0_comm, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, ← smul_eq_mul]
    exact Submodule.smul_mem _ _ (mode_mem a n hn)

theorem currentZero_bddBelow (a : ℚ) (v : F0) :
    BddBelow (Function.support fun k : ℤ => act Sanity.c₀ 0 (mode Sanity.c₀ a (-k - 1)) v) :=
  ⟨0, fun k hk => by
    by_contra h
    exact hk (show act Sanity.c₀ 0 (mode Sanity.c₀ a (-k - 1)) v = 0 by
      rw [act_mode_nonneg a _ (by omega), LinearMap.zero_apply])⟩

/-- The current `b_a(z) = ∑ b_{a,n} z^{-n-1}` on `π_0` at level `0`. -/
def currentZero (a : ℚ) : VertexOperator ℚ F0 :=
  VertexOperator.of_coeff (fun k => act Sanity.c₀ 0 (mode Sanity.c₀ a (-k - 1)))
    (currentZero_bddBelow a)

theorem currentZero_ncoeff (a : ℚ) (n : ℤ) :
    (currentZero a)[[n]] = act Sanity.c₀ 0 (mode Sanity.c₀ a n) := by
  rw [currentZero, VertexOperator.ncoeff_of_coeff, show -(-n - 1) - 1 = n by ring]

theorem coeff_hasseDeriv_currentZero (a : ℚ) (k : ℕ) (p : ℤ) :
    HVertexOperator.coeff (VertexOperator.hasseDeriv k (currentZero a)) p =
      Ring.choose (p + k) k • act Sanity.c₀ 0 (mode Sanity.c₀ a (-(p + k) - 1)) :=
  rfl

theorem coeff_hasseDeriv_currentZero_neg (a : ℚ) (k : ℕ) {p : ℤ} (hp : p < 0) :
    HVertexOperator.coeff (VertexOperator.hasseDeriv k (currentZero a)) p = 0 := by
  rw [coeff_hasseDeriv_currentZero]
  by_cases h : 0 ≤ p + k
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  · rw [act_mode_nonneg a _ (by omega), smul_zero]

theorem coeff_normalOrder_apply (A B : VertexOperator ℚ F0) (j : ℤ) (x : F0) :
    HVertexOperator.coeff (normalOrder A B) j x = ∑ᶠ p, normalOrderTerm A B j p x :=
  rfl

theorem coeff_Y0 (A : F0) : HVertexOperator.coeff (Y0 A) = Yc A :=
  coeff_Yop A

theorem normalOrderTerm_eq_zero (a : ℚ) (k : ℕ) (v : F0) (j p : ℤ) (h : p < 0 ∨ j < p) :
    normalOrderTerm (VertexOperator.hasseDeriv k (currentZero a)) (Y0 v) j p = 0 := by
  unfold normalOrderTerm
  split_ifs with hp
  · rw [coeff_Y0, Yc, if_neg (by omega), mul_zero]
  · rw [coeff_hasseDeriv_currentZero_neg a k (by omega), mul_zero]

theorem normalOrderTerm_eq (a : ℚ) (k : ℕ) (v : F0) (j : ℤ) (i : ℕ) (hi : (i : ℤ) ≤ j) :
    normalOrderTerm (VertexOperator.hasseDeriv k (currentZero a)) (Y0 v) j i =
      (Ring.choose ((i : ℤ) + k) k • act Sanity.c₀ 0 (mode Sanity.c₀ a (-(i + k) - 1))) *
        Mbar (Tbar (j - i).toNat v) := by
  unfold normalOrderTerm
  rw [if_pos (Nat.cast_nonneg i), coeff_hasseDeriv_currentZero, coeff_Y0, Yc, if_pos (by omega)]

theorem term_mk (a : ℚ) (k i l : ℕ) (u w : U0) :
    ((Ring.choose ((i : ℤ) + k) k • act Sanity.c₀ 0 (mode Sanity.c₀ a (-(i + k) - 1))) *
        Mbar (Tbar l (Submodule.Quotient.mk u))) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (Tu i (UniversalEnvelopingAlgebra.ι ℚ
        (mode Sanity.c₀ a (-(k : ℤ) - 1))) * Tu l u * w) := by
  rw [Module.End.mul_apply, Tbar_mk, Mbar_mk, ← mk_mul, LinearMap.smul_apply, act_mk, Tu_ι,
    D_mode, dc_neg, ← Nat.cast_add, Ring.choose_natCast, map_smul, smul_mul_assoc,
    smul_mul_assoc, Submodule.Quotient.mk_smul, mul_assoc,
    show (-((i + k : ℕ) : ℤ) - 1) = -(k : ℤ) - 1 - i by push_cast; ring,
    ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

theorem lhs_mk (a : ℚ) (k J : ℕ) (u w : U0) :
    Mbar (Tbar J (act Sanity.c₀ 0 (mode Sanity.c₀ a (-(k : ℤ) - 1)) (Submodule.Quotient.mk u)))
        (Submodule.Quotient.mk w) =
      ∑ i ∈ Finset.range (J + 1), (Submodule.Quotient.mk (Tu i (UniversalEnvelopingAlgebra.ι ℚ
        (mode Sanity.c₀ a (-(k : ℤ) - 1))) * Tu (J - i) u * w) : F0) := by
  rw [act_mk, Tbar_mk, Mbar_mk, ← mk_mul, Tu_mul, Finset.sum_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact map_sum I0.mkQ _ _

theorem lhs_eq (a : ℚ) (k J : ℕ) (v x : F0) :
    Mbar (Tbar J (act Sanity.c₀ 0 (mode Sanity.c₀ a (-(k : ℤ) - 1)) v)) x =
      ∑ i ∈ Finset.range (J + 1),
        ((Ring.choose ((i : ℤ) + k) k • act Sanity.c₀ 0 (mode Sanity.c₀ a (-(i + k) - 1))) *
          Mbar (Tbar (J - i) v)) x := by
  induction v using Submodule.Quotient.induction_on with
  | H u =>
  induction x using Submodule.Quotient.induction_on with
  | H w =>
  rw [lhs_mk]
  exact Finset.sum_congr rfl fun i _ => (term_mk a k i (J - i) u w).symm

theorem Yc_act_mode (a : ℚ) (k : ℕ) (v : F0) (j : ℤ) (x : F0) :
    Yc (act Sanity.c₀ 0 (mode Sanity.c₀ a (-(k : ℤ) - 1)) v) j x =
      ∑ᶠ p, normalOrderTerm (VertexOperator.hasseDeriv k (currentZero a)) (Y0 v) j p x := by
  by_cases hj : 0 ≤ j
  swap
  · rw [Yc, if_neg hj, LinearMap.zero_apply]
    refine (finsum_eq_zero_of_forall_eq_zero fun p => ?_).symm
    by_cases hp : p < 0
    · rw [normalOrderTerm_eq_zero a k v j p (Or.inl hp), LinearMap.zero_apply]
    · rw [normalOrderTerm_eq_zero a k v j p (Or.inr (by omega)), LinearMap.zero_apply]
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, j.toNat = J := ⟨_, rfl⟩
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (J + 1)).map Nat.castEmbedding)]
  swap
  · intro p hp
    rw [Function.mem_support] at hp
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
      Nat.castEmbedding_apply]
    by_contra hne
    apply hp
    rw [normalOrderTerm_eq_zero a k v j p ?_, LinearMap.zero_apply]
    by_contra hlt
    exact hne ⟨p.toNat, by omega, by omega⟩
  simp only [Finset.sum_map, Yc, if_pos hj, hJ]
  refine Eq.trans (lhs_eq a k J v x) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e := normalOrderTerm_eq a k v j i (by omega)
  rw [show (j - i).toNat = J - i by omega] at e
  exact (LinearMap.congr_fun e x).symm

/-- Formula (2.2-8) at level `0`: `Y(b_{a,-k-1} v, z) = :∂_z^{(k)} b_a(z) Y(v, z):`. -/
theorem Y0_act_mode (a : ℚ) (k : ℕ) (v : F0) :
    Y0 (act Sanity.c₀ 0 (mode Sanity.c₀ a (-(k : ℤ) - 1)) v) =
      normalOrder (VertexOperator.hasseDeriv k (currentZero a)) (Y0 v) :=
  HVertexOperator.coeff_inj (funext fun j => LinearMap.ext fun x => by
    rw [coeff_normalOrder_apply, coeff_Y0]
    exact Yc_act_mode a k v j x)

/-- The PBW word `b_{n₁} ⋯ b_{nₖ} ∈ U(ĥ)`. -/
def P (l : List (Unit × ℤ)) : U0 :=
  (l.map fun p => UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ (1 : ℚ) p.2)).prod

/-- Its degree `∑ (1 - nⱼ - 1)`. -/
def deg (l : List (Unit × ℤ)) : ℤ :=
  (l.map fun p : Unit × ℤ => (1 : ℤ) - p.2 - 1).sum

theorem monomial_eq (l : List (Unit × ℤ)) :
    monomial Sanity.c₀ (fun _ : Unit => (1 : ℚ)) l = Submodule.Quotient.mk (P l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change act Sanity.c₀ 0 (mode Sanity.c₀ 1 p.2) (monomial Sanity.c₀ (fun _ => 1) l) = _
    rw [ih, act_mk]
    rfl

/-- The span of the PBW words of degree `d`. -/
def S (d : ℤ) : Submodule ℚ U0 :=
  Submodule.span ℚ {u | ∃ l, deg l = d ∧ u = P l}

theorem ι_mode_mul_mem (n d d' : ℤ) (hd : d' = 1 - n - 1 + d) {u : U0} (hu : u ∈ S d) :
    UniversalEnvelopingAlgebra.ι ℚ (mode Sanity.c₀ (1 : ℚ) n) * u ∈ S d' := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    refine Submodule.subset_span ⟨((), n) :: l, ?_, rfl⟩
    rw [deg, List.map_cons, List.sum_cons, ← deg, hl, hd]
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem Tu_P_mem (l : List (Unit × ℤ)) : ∀ k : ℕ, Tu k (P l) ∈ S (deg l + k) := by
  induction l with
  | nil =>
    intro k
    rw [P, List.map_nil, List.prod_nil, Tu_one]
    split_ifs with hk
    · exact Submodule.subset_span ⟨[], by simp [deg, hk], rfl⟩
    · exact zero_mem _
  | cons p l ih =>
    intro k
    rw [P, List.map_cons, List.prod_cons, ← P, Tu_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [Tu_ι, D_mode, map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ _ (ι_mode_mul_mem _ _ _ ?_ (ih q.2))
    rw [deg, List.map_cons, List.sum_cons, ← deg]
    push_cast [← hq']
    ring

theorem P_append (l l' : List (Unit × ℤ)) : P (l ++ l') = P l * P l' := by
  rw [P, List.map_append, List.prod_append]
  rfl

theorem mk_mul_P_mem {d : ℤ} {u : U0} (hu : u ∈ S d) (l' : List (Unit × ℤ)) :
    (Submodule.Quotient.mk (u * P l') : F0) ∈
      degree Sanity.c₀ (fun _ : Unit => (1 : ℚ)) (fun _ => 1) (d + deg l') := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    refine Submodule.subset_span ⟨l ++ l', ?_, ?_⟩
    · change deg (l ++ l') = _
      rw [deg, List.map_append, List.sum_append, ← deg, ← deg, hl]
    · rw [monomial_eq, P_append]
  | zero => rw [zero_mul, Submodule.Quotient.mk_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul, Submodule.Quotient.mk_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_mul_assoc, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ r hx

theorem Y0_mem_degree (d m n : ℤ) (A v : F0)
    (hA : A ∈ degree Sanity.c₀ (fun _ : Unit => (1 : ℚ)) (fun _ => 1) d)
    (hv : v ∈ degree Sanity.c₀ (fun _ : Unit => (1 : ℚ)) (fun _ => 1) m) :
    ((Y0 A)[[n]]) v ∈ degree Sanity.c₀ (fun _ : Unit => (1 : ℚ)) (fun _ => 1) (m + d - n - 1) := by
  rw [ncoeff_Y0, Yc]
  split_ifs with hn
  swap
  · rw [LinearMap.zero_apply]
    exact zero_mem _
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨l, hl, rfl⟩ := hA
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l', hl', rfl⟩ := hv
      rw [monomial_eq, monomial_eq, Tbar_mk, Mbar_mk, ← mk_mul]
      have h := mk_mul_P_mem (Tu_P_mem l (-n - 1).toNat) l'
      have e : deg l + ((-n - 1).toNat : ℤ) + deg l' = m + d - n - 1 := by
        have hl1 : deg l = d := hl
        have hl2 : deg l' = m := hl'
        rw [hl1, hl2]
        omega
      rwa [e] at h
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

/-- The Heisenberg vertex algebra `π_0` of `h = ℚ` at level `0` (cocycle `c₀ = 0`): the
commutative vertex algebra `Y(A, z)B = (e^{zT}A)·B` on `π_0 = U(ĥ)/I ≅ ℚ[b_{-1}, b_{-2}, …]`, with
vacuum `|0⟩`, translation `T b_n = -n b_{n-1}`, current `b(z) = ∑ b_n z^{-n-1}`, formula (2.2-8),
and the grading of the single generator `b = 1` of conformal weight `Δ = 1`.
See more: Frenkel, Langlands correspondence for loop groups, §5.4.1, p. 142, prose; §2.2.2, p. 42.
Non-degenerate: `b_{-1}|0⟩ ∉ ℚ|0⟩` (`mode_neg_one_ne_smul_vacuum` below). -/
def hva :
    HeisenbergVertexAlgebra Sanity.c₀ (fun _ : Unit => (1 : ℚ)) (fun _ => (1 : ℤ)) where
  toVertexAlgebra := vertexAlgebraZero
  current := currentZero
  ncoeff_current := currentZero_ncoeff
  vacuum_eq := rfl
  isPBWStateField := ⟨vertexAlgebraZero.Y_vacuum, fun a k v => by
    rw [currentZero_ncoeff]
    exact Y0_act_mode a k v⟩
  ncoeff_Y_mem_degree := Y0_mem_degree

/-- The character `x ↦ η + s x_{-1}` of the abelian `ĥ`, `x = (∑ xₙ tⁿ, η)`. -/
def charS (s : ℚ) : L0 →ₗ⁅ℚ⁆ ℚ where
  toFun x := TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ ((ofProd Sanity.c₀).symm x).2 +
    s * LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₀).symm x).1 (-1)
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, Finsupp.add_apply]
    ring
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Finsupp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring
  map_lie' {x y} := by
    rw [lie_L0, Ring.lie_def, sub_eq_zero.2 (mul_comm _ _)]
    simp

theorem charS_mode (s a : ℚ) (n : ℤ) :
    charS s (mode Sanity.c₀ a n) = if n = -1 then s * a else 0 := by
  change TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ
      ((ofProd Sanity.c₀).symm (mode Sanity.c₀ a n)).2 +
    s * LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₀).symm (mode Sanity.c₀ a n)).1 (-1) = _
  simp only [mode, Equiv.symm_apply_apply, LoopAlgebra.toFinsupp_single_tmul, map_zero,
    zero_add, Finsupp.single_apply]
  split_ifs <;> simp

theorem charS_central (s : ℚ) : charS s (central Sanity.c₀) = 1 := by
  change TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ
      ((ofProd Sanity.c₀).symm (central Sanity.c₀)).2 +
    s * LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd Sanity.c₀).symm (central Sanity.c₀)).1 (-1) = _
  simp [central]

/-- The algebra map `U(ĥ) → ℚ` of `charS s`. -/
def epsS (s : ℚ) : U0 →ₐ[ℚ] ℚ :=
  UniversalEnvelopingAlgebra.lift ℚ (charS s)

theorem epsS_ι (s : ℚ) (x : L0) : epsS s (UniversalEnvelopingAlgebra.ι ℚ x) = charS s x :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℚ (charS s) x

theorem epsS_vanish (s : ℚ) {u : U0} (hu : u ∈ I0) : epsS s u = 0 := by
  induction hu using Submodule.span_induction with
  | mem r hr =>
    rcases hr with ((⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩) | rfl)
    · rw [epsS_ι, charS_mode, if_neg (by omega)]
    · rw [map_sub, epsS_ι, charS_mode, if_neg (by omega), AlgHom.commutes,
        LinearMap.zero_apply, map_zero, sub_zero]
    · rw [map_sub, epsS_ι, charS_central, map_one, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul w x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- The functional `π_0 → ℚ` induced by `epsS s`. -/
def evS (s : ℚ) : F0 →ₗ[ℚ] ℚ :=
  liftF (epsS s).toLinearMap fun _ hu => epsS_vanish s hu

theorem evS_mk (s : ℚ) (u : U0) : evS s (Submodule.Quotient.mk u) = epsS s u :=
  rfl

theorem evS_vacuum (s : ℚ) : evS s (highestWeight Sanity.c₀ 0) = 1 :=
  map_one (epsS s)

theorem evS_mode_neg_one (s : ℚ) :
    evS s (act Sanity.c₀ 0 (mode Sanity.c₀ 1 (-1)) (highestWeight Sanity.c₀ 0)) = s := by
  rw [highestWeight_c₀, act_mk, evS_mk, map_mul, map_one,
    mul_one, epsS_ι, charS_mode, if_pos rfl, mul_one]

/-- Non-degeneracy of `π_0`: `b_{-1}|0⟩` is not a multiple of `|0⟩`, so `π_0 ≠ ℚ|0⟩`. -/
theorem mode_neg_one_ne_smul_vacuum (r : ℚ) :
    act Sanity.c₀ 0 (mode Sanity.c₀ 1 (-1)) (highestWeight Sanity.c₀ 0) ≠
      r • highestWeight Sanity.c₀ 0 := by
  intro h
  have h0 := congrArg (evS 0) h
  have h1 := congrArg (evS 1) h
  rw [evS_mode_neg_one, map_smul, evS_vacuum, smul_eq_mul, mul_one] at h0 h1
  rw [← h0] at h1
  exact one_ne_zero h1

end LevelZero

end RT.Witnesses.Algebra.Vertex.Heisenberg.Fock

