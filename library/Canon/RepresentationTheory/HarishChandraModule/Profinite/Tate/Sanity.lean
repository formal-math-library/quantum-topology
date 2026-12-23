import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.LoopModule
import Canon.RepresentationTheory.HarishChandraModule.Profinite.Sanity
import Canon.RepresentationTheory.HarishChandraModule.Profinite.Tate

namespace TateHarishChandraSanity

noncomputable section

open LieAlgebra HopfAlgebra PowerSeries ComplementaryLemmas ProfiniteHarishChandraSanity

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {k h H₀ V ι : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group H₀] [AddCommGroup V]
  [Module k V] [LieRingModule h V] [LieModule k h V] [Preorder ι] [IsDirected ι (· ≤ ·)]
  [Nonempty ι] (D : TateHarishChandraDatum k h H₀ ι)

/-- The Lie algebra `h_i` of `H_i` is an ideal of `h₀`. -/
theorem lie_mem_ideal (i : ι) {x y : h} (hx : x ∈ D.pair.lieAlgebra) (hy : y ∈ D.ideal i) :
    ⁅x, y⁆ ∈ D.ideal i :=
  have := D.normal i
  HarishChandraPair.lie_mem_lieAlgebra_ofSubgroup hx hy

/-- The group `H_i` acts trivially on `h₀/h_i`. -/
theorem Ad_sub_mem_ideal (i : ι) {κ : H₀} (hκ : κ ∈ D.subgroup i) {x : h}
    (hx : x ∈ D.pair.lieAlgebra) : (D.pair.Ad κ : Module.End k h) x - x ∈ D.ideal i :=
  have := D.normal i
  HarishChandraPair.Ad_sub_mem_lieAlgebra_ofSubgroup hκ hx

/-- The subalgebras `h_i` have intersection `0`. -/
theorem eq_zero_of_forall_mem_ideal {x : h} (hx : ∀ i, x ∈ D.ideal i) : x = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨ξ, rfl, -⟩ := (HarishChandraPair.mem_lieAlgebra_ofSubgroup D.pair).1 (hx i₀)
  have h0 : ξ = 0 := PointDerivation.ext fun f => by
    obtain ⟨i, hi⟩ := D.exists_forall_mul_eq f.1 f.2
    obtain ⟨ζ, hζ, hζ'⟩ := (HarishChandraPair.mem_lieAlgebra_ofSubgroup D.pair).1 (hx i)
    obtain rfl : ζ = ξ := D.pair.lieEquiv.injective (Subtype.ext hζ)
    have h1 := hζ' (f - D.pair.regular.eval 1 f • 1) fun κ hκ => by
      rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, sub_eq_zero]
      exact (congrArg f.1 (one_mul κ)).symm.trans (hi κ hκ 1)
    rw [map_sub, map_smul, PointDerivation.toForm_one, smul_zero, sub_zero] at h1
    rw [h1, map_zero]
    rfl
  rw [h0, map_zero]
  rfl

/-- The action of the groups `H_i K₀` makes an object of `Fil C^{K₀}` discrete. -/
theorem exists_forall_lie_eq_zero {K₀ : Subgroup H₀}
    (R : RestrictedModule D.pair D.subgroup K₀ V) (v : V) : ∃ i, ∀ x ∈ D.ideal i, ⁅x, v⁆ = 0 := by
  obtain ⟨i, W, M, hv, -⟩ := R.exists_stage v
  obtain ⟨n, f, w, hf, -⟩ :=
    RegularFunctions.isAlgebraic_iff_forall_exists_sum.1 M.isAlgebraic ⟨v, hv⟩
  classical
  choose g hg hg' using fun j => (f j).2
  choose l hl using fun j => D.exists_forall_mul_eq _ (hg j)
  obtain ⟨m, hm⟩ := (insert i (Finset.univ.image l)).exists_le
  have hmi : D.subgroup m ≤ D.subgroup i ⊔ K₀ :=
    (D.antitone (hm i (Finset.mem_insert_self _ _))).trans le_sup_left
  refine ⟨m, fun x hx => ?_⟩
  have e (κ : D.subgroup m) : M.rep (Subgroup.inclusion hmi κ) ⟨v, hv⟩ = ⟨v, hv⟩ := by
    have e₁ := hf 1
    rw [map_one, Module.End.one_apply] at e₁
    refine (hf _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (· • w j) ?_) e₁.symm)
    have hj := hl j κ (D.antitone (hm _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem l (Finset.mem_univ j)))) κ.2) 1
    rw [one_mul] at hj
    exact (congrFun (hg' j) _).symm.trans (hj.trans (congrFun (hg' j) 1))
  have h := (HarishChandraPair.restrictOfLe hmi M.toGKModule).isAlgebraic.derivative_eq_zero e
    ((HarishChandraPair.ofSubgroup D.pair (D.subgroup m)).lieEquiv.symm ⟨x, hx⟩)
  rw [LieEquiv.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- At `K₀ = H₀` the objects of `Fil C^{K₀}` are the filtered `(h, H₀)`-modules. -/
def tateTopEquiv : D.RestrictedFilteredModule V ⊤ ≃ D.pair.FilteredGKModule V where
  toFun R := restrictedTopEquiv R.toRestrictedModule
  invFun M :=
    { toRestrictedModule := restrictedTopEquiv.symm M
      discrete := exists_forall_lie_eq_zero D (restrictedTopEquiv.symm M) }
  left_inv _ := rfl
  right_inv _ := rfl

end General

section Loop

open RegularFunctions (congruenceSubgroup)

variable (k : Type*) [Field k] [Infinite k]

/-- The Tate datum of the loop algebra `k((t))` of the multiplicative group: `h = k((t))`,
`H₀ = 𝔾ₘ(k⟦t⟧)` and `H_i = 1 + tⁱ k⟦t⟧`. -/
def loopDatum : TateHarishChandraDatum k (LoopLie k) k⟦X⟧ˣ ℕ where
  pair := loopPair k
  subgroup := congruenceSubgroup
  normal _ := inferInstance
  antitone := RegularFunctions.congruenceSubgroup_antitone
  exists_forall_mul_eq _ := RegularFunctions.exists_congruenceSubgroup_invariant
  finiteCodim := loopPair.finiteDimensional_quotient
  complete f hf := by
    simp only [loopPair.mem_lieAlgebra_ofSubgroup] at hf ⊢
    exact LoopLie.exists_forall_dvd_sub hf
  exists_lie_mem x i := ⟨0, fun y _ => by
    rw [LoopLie.lie_eq_zero]
    exact zero_mem _⟩

/-- The pair `(k((t)), 𝔾ₘ(k⟦t⟧))` belongs to a Tate datum. -/
theorem exists_datum_pair_eq_loopPair :
    ∃ D : TateHarishChandraDatum k (LoopLie k) k⟦X⟧ˣ ℕ, D.pair = loopPair k :=
  ⟨loopDatum k, rfl⟩

/-- It belongs to no profinite datum with `𝔨` open, as `k((t))/k⟦t⟧` is infinite-dimensional. -/
theorem not_ideal_le_loopPair {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (S : ProfiniteStructure k (LoopLie k) ι) (i : ι) :
    ¬ (S.ideal i : LieSubalgebra k (LoopLie k)) ≤ (loopPair k).lieAlgebra := fun h => by
  have := S.finiteCodim i
  exact loopPair.not_finiteDimensional_quotient (k := k) (Module.Finite.of_surjective
    (Submodule.factor (show (S.ideal i : Submodule k (LoopLie k)) ≤ _ from h))
    (Submodule.factor_surjective _))

variable (M : Type*) [AddCommGroup M] [Module k M] [Module k⟦X⟧ M] [IsScalarTower k k⟦X⟧ M]

/-- The filtration `0 ⊆ M × 0 ⊆ M × M` in degrees `-1, 0, 1`. -/
def loopFilt (p : ℤ) : Submodule k (LoopModule M) :=
  if p < 0 then ⊥ else if p = 0 then LinearMap.ker (LinearMap.snd k M M) else ⊤

/-- The module `M × M` with this filtration, over the pair of the loop algebra: a Laurent series
with power series part `p` and residue `r` acts by `(v, w) ↦ (p v, p w + r v)`. -/
def loopFiltered (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    (loopDatum k).pair.FilteredGKModule (LoopModule M) where
  toGKModule := loopModule hM
  filt := loopFilt k M
  mono p q hpq := by
    unfold loopFilt
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  exists_mem_filt v := ⟨1, by
    rw [loopFilt, if_neg (by omega), if_neg (by omega)]; exact Submodule.mem_top⟩
  lie_mem x p v hv := by
    by_cases hp : p < 0
    · rw [loopFilt, if_pos hp] at hv
      rw [(Submodule.mem_bot k).1 hv, lie_zero]
      exact zero_mem _
    · rw [loopFilt, if_neg (by omega), if_neg (by omega)]
      exact Submodule.mem_top
  rep_mem u p v hv := by
    unfold loopFilt at hv ⊢
    split_ifs at hv ⊢ with h0 h1
    · rw [(Submodule.mem_bot k).1 hv]
      exact zero_mem _
    · have hv' : v.2 = 0 := hv
      change (u : k⟦X⟧) • v.2 = 0
      rw [hv', smul_zero]
    · exact Submodule.mem_top

/-- The Laurent series `t⁻¹` raises the degree: it does not preserve the step of degree `0`. -/
theorem loopFiltered_shift [Nontrivial M] (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    ∃ (x : LoopLie k) (v : LoopModule M), v ∈ (loopFiltered k M hM).filt 0 ∧
      ⁅x, v⁆ ∉ (loopFiltered k M hM).filt 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : M)
  have e (v : LoopModule M) : v ∈ (loopFiltered k M hM).filt 0 ↔ v.2 = 0 := by
    change v ∈ loopFilt k M 0 ↔ _
    rw [loopFilt, if_neg (lt_irrefl 0), if_pos rfl]
    exact LinearMap.mem_ker
  let x : LoopLie k := HahnSeries.single (-1) (1 : k)
  have hx : LoopLie.coefficient k (-1) x = 1 := HahnSeries.coeff_single_same _ _
  refine ⟨x, (w, 0), (e _).2 rfl, fun h => hw ?_⟩
  have h' := (e _).1 h
  change LoopLie.powerPart k x • (0 : M) + LoopLie.coefficient k (-1) x • w = 0 at h'
  rwa [hx, smul_zero, zero_add, one_smul] at h'

/-- The module over the direct sum of all `k⟦t⟧/tⁿ` is an object of `Fil C^{H₀}`, although none of
the `h_i` kills all of it. -/
theorem nonempty_restricted_jetSum : Nonempty
    ((loopDatum k).RestrictedFilteredModule (LoopModule (JetSum k)) ⊤) :=
  ⟨(tateTopEquiv (loopDatum k)).symm (loopFiltered k _ JetSum.exists_pow_smul_eq_zero)⟩

/-- On the module over `k = k⟦t⟧/t` the group `H₀` cannot act trivially: its Lie algebra acts by the
derivative, and the constant `1` in it does not act by zero. -/
theorem not_exists_trivial_rep : ¬ ∃ R : (loopDatum k).RestrictedFilteredModule
    (LoopModule (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)})) ⊤, ∀ κ v, R.rep κ v = v := by
  rintro ⟨R, hR⟩
  have h := congrArg Prod.fst (restricted_lie_eq_zero R.toRestrictedModule hR
    (LoopLie.ofPowerSeries k 1) (by
      rw [HarishChandraPair.lieAlgebra_ofSubgroup_top]
      exact loopPair.mem_lieAlgebra.2 ⟨1, rfl⟩)
    ((Submodule.Quotient.mk 1, 0) : (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)}) × _))
  change LoopLie.powerPart k (LoopLie.ofPowerSeries k 1) • Submodule.Quotient.mk 1 = 0 at h
  rw [LoopLie.powerPart_ofPowerSeries, one_smul, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton, X_dvd_iff] at h
  exact one_ne_zero ((map_one constantCoeff).symm.trans h)

end Loop

section ToTate

variable {k h K : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K]

/-- Every Harish-Chandra pair `(h, K)` with `h` finite-dimensional belongs to a Tate datum with a
single stage. -/
theorem exists_tate_pair_eq [FiniteDimensional k h] (P : HarishChandraPair k h K) :
    ∃ D : TateHarishChandraDatum k h K Unit, D.pair = P :=
  ⟨(HarishChandraPair.finiteDatum P).toTate ⟨(), fun x hx => by
    have hx' : x ∈ (⊥ : LieIdeal k h) := hx
    rw [(LieSubmodule.mem_bot x).1 hx']
    exact zero_mem _⟩, rfl⟩

variable (k) [Infinite k]

/-- In the affine transformations of `O = k⟦t⟧` the Lie algebra of `𝔾ₘ(O)` is not open, so their
profinite datum has no Tate datum. -/
theorem arcDatum_not_open :
    ¬ ∃ i, ((arcDatum k).profinite.ideal i : LieSubalgebra k (AffineLie k⟦X⟧)) ≤
      (arcDatum k).pair.lieAlgebra := by
  rintro ⟨i, hi⟩
  have h : (X ^ i : k⟦X⟧) = 0 :=
    hi (show ((0, X ^ i) : k⟦X⟧ × k⟦X⟧) ∈ arcIdeal k i from ⟨dvd_zero _, dvd_rfl⟩)
  exact pow_ne_zero i X_ne_zero h

end ToTate


section SlTwo

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- `sl₂(F)` as a Lie algebra over `k`: the trace-zero `2 × 2` matrices over `F`. -/
def slTwo : LieSubalgebra k (Matrix (Fin 2) (Fin 2) F) where
  carrier := {A | A.trace = 0}
  add_mem' {A B} hA hB := by
    change Matrix.trace (A + B) = 0
    have hA' : A.trace = 0 := hA
    have hB' : B.trace = 0 := hB
    rw [Matrix.trace_add, hA', hB', add_zero]
  zero_mem' := by
    change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) F) = 0
    exact Matrix.trace_zero _ _
  smul_mem' c A hA := by
    change Matrix.trace (c • A) = 0
    have hA' : A.trace = 0 := hA
    rw [Matrix.trace_smul, hA', smul_zero]
  lie_mem' {A B} _ _ := by
    change Matrix.trace ⁅A, B⁆ = 0
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `e(u) = !![0, u; 0, 0]`. -/
def eM (u : F) : slTwo k F := ⟨!![0, u; 0, 0], by simp [slTwo, Matrix.trace_fin_two]⟩

/-- `h(s) = !![s, 0; 0, -s]`. -/
def hM (s : F) : slTwo k F := ⟨!![s, 0; 0, -s], by simp [slTwo, Matrix.trace_fin_two]⟩

/-- `f(v) = !![0, 0; v, 0]`. -/
def fM (v : F) : slTwo k F := ⟨!![0, 0; v, 0], by simp [slTwo, Matrix.trace_fin_two]⟩

variable {k F}

/-- `⁅h(s), e(u)⁆ = e(2su)`. -/
theorem lie_hM_eM (s u : F) : ⁅hM k F s, eM k F u⁆ = eM k F (2 * s * u) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, eM]
  all_goals ring

/-- `⁅f(v), e(u)⁆ = h(-uv)`. -/
theorem lie_fM_eM (v u : F) : ⁅fM k F v, eM k F u⁆ = hM k F (-(u * v)) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, eM, fM]
  all_goals ring

/-- `⁅f(v), h(s)⁆ = f(2sv)`. -/
theorem lie_fM_hM (v s : F) : ⁅fM k F v, hM k F s⁆ = fM k F (2 * s * v) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, fM]
  all_goals ring

/-- Every `x ∈ sl₂(F)` is `h(x₀₀) + e(x₀₁) + f(x₁₀)`. -/
theorem eq_hM_add_eM_add_fM (x : slTwo k F) :
    x = hM k F ((x : Matrix (Fin 2) (Fin 2) F) 0 0) + eM k F ((x : Matrix (Fin 2) (Fin 2) F) 0 1)
      + fM k F ((x : Matrix (Fin 2) (Fin 2) F) 1 0) := by
  have hx : Matrix.trace (x : Matrix (Fin 2) (Fin 2) F) = 0 := x.2
  rw [Matrix.trace_fin_two] at hx
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hM, eM, fM]
  linear_combination hx

/-- `u ↦ e(u)`, a `k`-linear map `F → sl₂(F)`. -/
def eLin : F →ₗ[k] slTwo k F where
  toFun := eM k F
  map_add' u v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eM]
  map_smul' c u := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eM]

/-- For `2 ≠ 0` in `F` and `F` infinite-dimensional over `k`, a `k`-Lie ideal of `sl₂(F)` of
finite codimension is everything: `{u | e(u) ∈ I}` is an `F`-ideal of finite codimension, so `F`. -/
theorem eq_top_of_finiteCodim (h2 : (2 : F) ≠ 0) (hinf : ¬ FiniteDimensional k F)
    (I : LieIdeal k (slTwo k F))
    (hI : FiniteDimensional k (slTwo k F ⧸ (I : Submodule k (slTwo k F)))) : I = ⊤ := by
  let q := (I : Submodule k (slTwo k F)).mkQ ∘ₗ eLin (k := k) (F := F)
  have hJ : FiniteDimensional k (F ⧸ LinearMap.ker q) :=
    LinearEquiv.finiteDimensional q.quotKerEquivRange.symm
  have hne : LinearMap.ker q ≠ ⊥ := by
    intro h
    rw [h] at hJ
    exact hinf (LinearEquiv.finiteDimensional (Submodule.quotEquivOfEqBot ⊥ rfl))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu' : eM k F u ∈ I := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hu
    exact hu
  have hE : ∀ v, eM k F v ∈ I := fun v => by
    have := LieSubmodule.lie_mem I (x := hM k F (v / (2 * u))) hu'
    rwa [lie_hM_eM, show 2 * (v / (2 * u)) * u = v by field_simp] at this
  have hH : ∀ s, hM k F s ∈ I := fun s => by
    have := LieSubmodule.lie_mem I (x := fM k F (-1)) (hE s)
    rwa [lie_fM_eM, show -(s * -1) = s by ring] at this
  have hF : ∀ v, fM k F v ∈ I := fun v => by
    have := LieSubmodule.lie_mem I (x := fM k F (v / 2)) (hH 1)
    rwa [lie_fM_hM, show 2 * 1 * (v / 2) = v by field_simp] at this
  rw [eq_top_iff]
  intro x _
  rw [eq_hM_add_eM_add_fM x]
  exact add_mem (add_mem (hH _) (hE _)) (hF _)

/-- For `ringChar k ≠ 2` and `F ⊇ k` infinite-dimensional, `sl₂(F)` has no profinite structure over
`k`: every `h_i` would be `⊤`, and `⋂ h_i = ⊤ ≠ 0`. -/
theorem isEmpty_profiniteStructure_slTwo (hk : ringChar k ≠ 2) (hinf : ¬ FiniteDimensional k F)
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] :
    IsEmpty (ProfiniteStructure k (slTwo k F) ι) := by
  have h2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap k F 2 := (map_ofNat (algebraMap k F) 2).symm
    rw [e, ← map_zero (algebraMap k F)]
    exact (algebraMap k F).injective.ne (Ring.two_ne_zero hk)
  constructor
  intro P
  have htop : ∀ i, P.ideal i = ⊤ := fun i => eq_top_of_finiteCodim h2 hinf _ (P.finiteCodim i)
  have hbot := P.iInf_eq_bot
  simp only [htop, iInf_const] at hbot
  have hmem : eM k F 1 ∈ (⊤ : LieIdeal k (slTwo k F)) := LieSubmodule.mem_top _
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have := congrArg (fun x : slTwo k F => (x : Matrix (Fin 2) (Fin 2) F) 0 1) hmem
  simp [eM] at this

variable (k) [Infinite k]

omit [Infinite k] in
/-- On `k((t))` the `k`-module structure of its `k`-algebra structure is the coefficientwise one. -/
theorem laurent_algebra_module_eq :
    (Algebra.toModule : Module k (LaurentSeries k)) = HahnSeries.instModule := by
  refine Module.ext' _ _ fun c x => ?_
  change algebraMap k (LaurentSeries k) c * x = _
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]
  simp

/-- `k((t))` is infinite-dimensional over `k` (as a `k`-algebra). -/
theorem laurent_not_finiteDimensional :
    ¬ @FiniteDimensional k (LaurentSeries k) _ _ Algebra.toModule := by
  intro hfin
  rw [laurent_algebra_module_eq] at hfin
  have hL : Module.Finite k (LoopLie k) := hfin
  exact loopPair.not_finiteDimensional_quotient (k := k) inferInstance

/-- For `ringChar k ≠ 2` the Lie algebra `sl₂(k((t)))` has no profinite structure over `k`, so it
belongs to no profinite datum. -/
theorem isEmpty_profiniteStructure_slTwo_laurent (hk : ringChar k ≠ 2) :
    IsEmpty (ProfiniteStructure k (slTwo k (LaurentSeries k)) ℕ) :=
  isEmpty_profiniteStructure_slTwo hk (laurent_not_finiteDimensional k)

end SlTwo

end

end TateHarishChandraSanity
