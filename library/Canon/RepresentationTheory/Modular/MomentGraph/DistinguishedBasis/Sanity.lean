import Canon.RepresentationTheory.Modular.MomentGraph.DistinguishedBasis
import Canon.RepresentationTheory.GroupAlgebra.Wedderburn

noncomputable section

namespace BottSamelson

variable {T V W B : Type*} [CommRing T] [AddCommGroup V] [Module T V] [Group W]
variable (ρ : Representation T W V) (r : B → W) (α : B → V)

/-- Unfolding `E_T(s)` one letter. -/
theorem distinguishedBasisE_succ_apply {l : ℕ} (s : Fin (l + 1) → B) (τ σ : Fin (l + 1) → Bool) :
    distinguishedBasisE ρ r α s τ σ =
      (if τ (Fin.last l) then weightCoord ρ r s (α (s (Fin.last l))) σ else 1) *
        distinguishedBasisE ρ r α (Fin.init s) (Fin.init τ) (Fin.init σ) := by
  rw [distinguishedBasisE]
  cases τ (Fin.last l) <;> rfl

/-- Unfolding `F_T(s)` one letter. -/
theorem distinguishedBasisF_succ_apply {l : ℕ} (s : Fin (l + 1) → B) (τ σ : Fin (l + 1) → Bool) :
    distinguishedBasisF ρ r α s τ σ =
      (if τ (Fin.last l) then lastRootCoordInv ρ r α s σ else 1) *
        distinguishedBasisF ρ r α (Fin.init s) (Fin.init τ) (Fin.init σ) := by
  rw [distinguishedBasisF]
  cases τ (Fin.last l) <;> rfl

/-- Unfolding `P(s)` one letter. -/
theorem rootProductEnd_succ_apply {l : ℕ} (s : Fin (l + 1) → B)
    (z : (Fin (l + 1) → Bool) → Localization (rootSubmonoid ρ α)) (σ : Fin (l + 1) → Bool) :
    rootProductEnd ρ r α s z σ =
      algebraMap _ _ (weightCoord ρ r s (α (s (Fin.last l))) σ) *
        rootProductEnd ρ r α (Fin.init s)
          (fun γ => z (Fin.snoc γ (σ (Fin.last l)) : Fin (l + 1) → Bool)) (Fin.init σ) :=
  rfl

/-- `P(∅) = id`. -/
theorem rootProductEnd_zero (s : Fin 0 → B) : rootProductEnd ρ r α s = LinearMap.id :=
  rfl

/-- `E_{(0,…,0)} = Δ⋯Δ(1)` is the all-ones tuple, for every `l`. -/
theorem distinguishedBasisE_false {l : ℕ} (s : Fin l → B) :
    distinguishedBasisE ρ r α s (fun _ => false) = 1 := by
  induction l with
  | zero => rfl
  | succ n ih =>
    funext σ
    rw [distinguishedBasisE_succ_apply]
    simp only [Bool.false_eq_true, if_false, one_mul, Pi.one_apply]
    exact congrFun (ih (Fin.init s)) (Fin.init σ)

/-- `F_{(0,…,0)} = Δ⋯Δ(1)` is the all-ones tuple, for every `l`. -/
theorem distinguishedBasisF_false {l : ℕ} (s : Fin l → B) :
    distinguishedBasisF ρ r α s (fun _ => false) = 1 := by
  induction l with
  | zero => rfl
  | succ n ih =>
    funext σ
    rw [distinguishedBasisF_succ_apply]
    simp only [Bool.false_eq_true, if_false, one_mul, Pi.one_apply]
    exact congrFun (ih (Fin.init s)) (Fin.init σ)

/-- `c^{α_l} · (c^{α_l})^{-1} = 1` in `Q_T`. -/
theorem algebraMap_weightCoord_mul_lastRootCoordInv {l : ℕ} (s : Fin (l + 1) → B)
    (σ : Fin (l + 1) → Bool) :
    algebraMap _ (Localization (rootSubmonoid ρ α)) (weightCoord ρ r s (α (s (Fin.last l))) σ) *
      lastRootCoordInv ρ r α s σ = 1 := by
  have h := IsLocalization.mk'_spec' (Localization (rootSubmonoid ρ α)) (1 : SymmetricAlgebra T V)
    (⟨weightCoord ρ r s (α (s (Fin.last l))) σ,
      Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨(_, _), rfl⟩)⟩ : rootSubmonoid ρ α)
  rw [map_one] at h
  exact h

/-- For one letter `b` with `s_b(α_b) = -α_b`, the basis vector `c^{α}Δ(1)` of `E_T((b))` is
`(α, -α)` (`ι`-anti-invariant), not `c^{α}Δ^-(1) = (α, α)`. -/
theorem distinguishedBasisE_single_top (s : Fin 1 → B) (h : ρ (r (s 0)) (α (s 0)) = -α (s 0)) :
    distinguishedBasisE ρ r α s (fun _ => true) (fun _ => false) =
        SymmetricAlgebra.ι T V (α (s 0)) ∧
      distinguishedBasisE ρ r α s (fun _ => true) (fun _ => true) =
        -SymmetricAlgebra.ι T V (α (s 0)) := by
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  constructor <;>
    simp [distinguishedBasisE, weightCoord, subwordEval, h0, h]

/-- For two letters, the top coordinate of the top vector of `E_T((b₀, b₁))` is
`α_{b₀}(s_{b₀}) · (s_{b₀} s_{b₁})(α_{b₁})`: `ev` multiplies the letters left to right. -/
theorem distinguishedBasisE_pair_top (s : Fin 2 → B) :
    distinguishedBasisE ρ r α s (fun _ => true) (fun _ => true) =
      SymmetricAlgebra.ι T V (ρ (r (s 0) * r (s 1)) (α (s 1))) *
        SymmetricAlgebra.ι T V (ρ (r (s 0)) (α (s 0))) := by
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  simp [distinguishedBasisE, weightCoord, subwordEval, Fin.init, h0, h1]

/-- For one letter, `P((b))` is diagonal: multiplication by `ev(σ)(α_b)` on the `σ`-summand. -/
theorem rootProductEnd_single_apply (s : Fin 1 → B)
    (z : (Fin 1 → Bool) → Localization (rootSubmonoid ρ α)) (σ : Fin 1 → Bool) :
    rootProductEnd ρ r α s z σ =
      algebraMap _ _ (SymmetricAlgebra.ι T V (ρ (if σ 0 then r (s 0) else 1) (α (s 0)))) *
        z σ := by
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [rootProductEnd_succ_apply, rootProductEnd_zero, LinearMap.id_apply, Fin.snoc_init_self]
  simp [weightCoord, subwordEval, h0]

/-- For two letters, `P((b₀, b₁))` multiplies the top summand by the product of two roots. -/
theorem rootProductEnd_pair_top (s : Fin 2 → B)
    (z : (Fin 2 → Bool) → Localization (rootSubmonoid ρ α)) :
    rootProductEnd ρ r α s z (fun _ => true) =
      algebraMap _ _ (SymmetricAlgebra.ι T V (ρ (r (s 0) * r (s 1)) (α (s 1))) *
        SymmetricAlgebra.ι T V (ρ (r (s 0)) (α (s 0)))) * z (fun _ => true) := by
  have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [rootProductEnd_succ_apply, rootProductEnd_succ_apply, rootProductEnd_zero,
    LinearMap.id_apply, Fin.snoc_init_self, Fin.snoc_init_self]
  simp [weightCoord, subwordEval, Fin.init, h0, h1, mul_assoc]

/-- Lemma 6.13 for one letter: `P((b))` carries `F_τ` to `E_{¬τ}`, so `P(F_T(s)) = E_T(s)`. -/
theorem rootProductEnd_distinguishedBasisF_single (s : Fin 1 → B) (τ : Fin 1 → Bool) :
    rootProductEnd ρ r α s (distinguishedBasisF ρ r α s τ) =
      fun σ => algebraMap _ _ (distinguishedBasisE ρ r α s (fun k => !τ k) σ) := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = fun _ => t := ⟨τ 0, funext fun i => by fin_cases i; rfl⟩
  funext σ
  rw [rootProductEnd_succ_apply, rootProductEnd_zero, LinearMap.id_apply, Fin.snoc_init_self,
    distinguishedBasisF_succ_apply, distinguishedBasisE_succ_apply]
  cases t
  · simp [distinguishedBasisE, distinguishedBasisF]
  · simpa [distinguishedBasisE, distinguishedBasisF] using
      algebraMap_weightCoord_mul_lastRootCoordInv ρ r α s σ

/-- For one letter, the standard pairing of `c^{α}Δ(1) ∈ E_T` with `(c^{α})^{-1}Δ(1) ∈ F_T` is `2`
(no `2`-torsion is killed and no power of `α` is left over). -/
theorem sum_distinguishedBasisE_mul_distinguishedBasisF_single (s : Fin 1 → B) :
    ∑ σ : Fin 1 → Bool, algebraMap _ (Localization (rootSubmonoid ρ α))
      (distinguishedBasisE ρ r α s (fun _ => true) σ) *
        distinguishedBasisF ρ r α s (fun _ => true) σ = 2 := by
  have key : ∀ σ, algebraMap _ (Localization (rootSubmonoid ρ α))
      (distinguishedBasisE ρ r α s (fun _ => true) σ) *
        distinguishedBasisF ρ r α s (fun _ => true) σ = 1 := by
    intro σ
    rw [distinguishedBasisE_succ_apply, distinguishedBasisF_succ_apply]
    simpa [distinguishedBasisE, distinguishedBasisF] using
      algebraMap_weightCoord_mul_lastRootCoordInv ρ r α s σ
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  norm_num [Fintype.card_fun]

/-- `F_T(s) ⊆ Y_T(s)` for every sequence `s`. -/
theorem distinguishedBasisF_mem_dualSubmodule :
    ∀ {l : ℕ} (s : Fin l → B) (τ : Fin l → Bool),
      distinguishedBasisF ρ r α s τ ∈ dualSubmodule ρ r α s
  | 0, s, τ => by
    rw [distinguishedBasisF, dualSubmodule]
    exact Submodule.subset_span (Set.mem_singleton _)
  | l + 1, s, τ => by
    have ih := distinguishedBasisF_mem_dualSubmodule (Fin.init s) (Fin.init τ)
    simp only [dualSubmodule]
    cases h : τ (Fin.last l)
    · refine Submodule.mem_sup_left (Submodule.mem_map.2 ⟨_, ih, funext fun σ => ?_⟩)
      rw [distinguishedBasisF_succ_apply, h]
      simp
    · refine Submodule.mem_sup_right (Submodule.mem_map.2 ⟨_, ih, funext fun σ => ?_⟩)
      rw [distinguishedBasisF_succ_apply, h]
      simp

/-- `Y_T(∅)` is `S_T ⊆ Q_T`: its elements are the images of `S_T`. -/
theorem mem_dualSubmodule_zero_iff (s : Fin 0 → B)
    (z : (Fin 0 → Bool) → Localization (rootSubmonoid ρ α)) :
    z ∈ dualSubmodule ρ r α s ↔ ∃ a : SymmetricAlgebra T V, ∀ σ, z σ = algebraMap _ _ a := by
  rw [dualSubmodule, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun σ => by simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext fun σ => by simp [Algebra.algebraMap_eq_smul_one, ha]⟩

/-- `ev(σ)` is the ordered product of the letters of `σ`, left to right. -/
theorem subwordEval_eq_prod_ofFn {l : ℕ} (s : Fin l → B) (σ : Fin l → Bool) :
    subwordEval r s σ = (List.ofFn fun k => if σ k then r (s k) else 1).prod := by
  induction l with
  | zero => rfl
  | succ n ih =>
    rw [subwordEval, ih (Fin.init s) (Fin.init σ), List.ofFn_succ', List.prod_concat]
    rfl

/-- On the simple reflections of a Coxeter system, `ev` is the library's endpoint of a
subexpression, `w_e = s_1^{e_1} ⋯ s_m^{e_m}`. -/
theorem subwordEval_eq_subexpressionEndpoint {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (ω : List B) (e : Fin ω.length → Bool) :
    subwordEval cs.simple ω.get e = cs.subexpressionEndpoint ω e := by
  rw [subwordEval_eq_prod_ofFn, CoxeterSystem.subexpressionEndpoint,
    CoxeterSystem.bruhatStroll]
  rw [Fin.val_last, List.take_of_length_le (by simp)]

/-- `I(s) ≃ I(s') ⊕ I(s')`, `σ ↦ inl σ'` if `σ_l = false` and `inr σ'` if `σ_l = true`. -/
def lastSplit (l : ℕ) : (Fin (l + 1) → Bool) ≃ (Fin l → Bool) ⊕ (Fin l → Bool) :=
  (Fin.snocEquiv fun _ => Bool).symm.trans (Equiv.boolProdEquivSum _)

/-- When `2` is invertible, `diagonalEnd f` is the source's `Δf` as the library realises it:
`f` on the invariant and on the anti-invariant half of `⊕_{I(s')} R ⊕ ⊕_{I(s')} R`. -/
theorem diagonalEnd_eq_diagEndo {R : Type*} [CommRing R] [Invertible (2 : R)] {l : ℕ}
    (f : Module.End R ((Fin l → Bool) → R)) :
    diagonalEnd f = SumSwap.diagEndo R R (lastSplit l) f := by
  apply LinearMap.ext; intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := (SumSwap.decomposition R R (lastSplit l)).symm.surjective z
  simp only [SumSwap.diagEndo, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
  funext σ
  have hσ : σ = Fin.snoc (Fin.init σ) (σ (Fin.last l)) := (Fin.snoc_init_self σ).symm
  generalize Fin.init σ = γ, σ (Fin.last l) = b at hσ
  subst hσ
  have key : ∀ (u v : (Fin l → Bool) → R) (c : Bool),
      (fun γ' => (SumSwap.decomposition R R (lastSplit l)).symm (u, v)
        (Fin.snoc γ' c : Fin (l + 1) → Bool)) = if c then u - v else u + v := by
    intro u v c
    funext γ'
    cases c <;>
      simp [SumSwap.decomposition, LinearEquiv.ofLinearMap, lastSplit, Fin.snocEquiv,
        Fin.init_snoc, Fin.snoc_last, sub_eq_add_neg]
  simp only [diagonalEnd, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.coe_proj,
    Function.eval, Fin.init_snoc, Fin.snoc_last]
  have hk : (LinearMap.funLeft R R fun γ' : Fin l → Bool => (Fin.snoc γ' b : Fin (l + 1) → Bool))
      ((SumSwap.decomposition R R (lastSplit l)).symm (x, y)) = if b then x - y else x + y :=
    key x y b
  rw [hk]
  have h2 := congrFun (key (f x) (f y) b) γ
  rw [h2]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false, map_add, map_sub, Pi.add_apply,
    Pi.sub_apply]

/-- Helper datum: the trivial group acting trivially on `V = ℤ`. -/
abbrev exRep : Representation ℤ Unit ℤ := 1

/-- Helper datum: the single simple root `1 ∈ ℤ`. -/
def exRoot : Unit → ℤ := fun _ => 1

/-- `1/α ∈ Q_ℤ` for the root `α = 1`. -/
def exRootInv : Localization (rootSubmonoid exRep exRoot) :=
  IsLocalization.mk' _ (1 : SymmetricAlgebra ℤ ℤ)
    (⟨SymmetricAlgebra.ι ℤ ℤ 1, Submonoid.subset_closure
      (Set.mem_insert_of_mem _ ⟨((), ()), by simp [exRoot]⟩)⟩ : rootSubmonoid exRep exRoot)

/-- The evaluation `S_ℤ → ℚ`, `λ ↦ 3λ`. -/
def exEval : SymmetricAlgebra ℤ ℤ →+* ℚ :=
  (Int.castRingHom ℚ).comp (SymmetricAlgebra.lift ((3 : ℤ) • LinearMap.id)).toRingHom

/-- Over `ℤ`, `1/α ∉ Y_ℤ(∅)`: `Y_T(∅)` is `S_T`, not the whole of `Q_T`. -/
theorem exRootInv_not_mem_dualSubmodule :
    (fun _ => exRootInv) ∉ dualSubmodule exRep (fun _ : Unit => ()) exRoot ![] := by
  intro hmem
  obtain ⟨a, ha⟩ := (mem_dualSubmodule_zero_iff _ _ _ _ _).1 hmem
  have key : exRootInv = algebraMap _ _ a := ha ![]
  have hM : rootSubmonoid exRep exRoot ≤ (IsUnit.submonoid ℚ).comap exEval := by
    rw [rootSubmonoid, Submonoid.closure_le]
    rintro x (rfl | ⟨⟨w, b⟩, rfl⟩)
    · show IsUnit (exEval 2)
      rw [← one_add_one_eq_two, map_add, map_one]
      norm_num
    · simp [IsUnit.mem_submonoid_iff, exEval, exRoot, SymmetricAlgebra.lift_ι_apply]
  have hg : ∀ y : rootSubmonoid exRep exRoot, IsUnit (exEval y) := fun y => hM y.2
  have h2 : IsLocalization.lift hg exRootInv = exEval a := by
    rw [key, IsLocalization.lift_eq]
  have hk : exEval a = ((SymmetricAlgebra.lift ((3 : ℤ) • LinearMap.id) a : ℤ) : ℚ) := rfl
  generalize (SymmetricAlgebra.lift ((3 : ℤ) • LinearMap.id) a : ℤ) = k at hk
  rw [exRootInv, IsLocalization.lift_mk'_spec, hk] at h2
  simp [exEval, SymmetricAlgebra.lift_ι_apply] at h2
  have h3 : ((3 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    try simp only [eq_intCast, Int.coe_castRingHom] at h2
    push_cast
    exact h2.symm
  have h4 : 3 * k = 1 := Int.cast_injective h3
  omega

end BottSamelson
