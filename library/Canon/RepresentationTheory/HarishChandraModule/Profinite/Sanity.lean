import Canon.Lemmas.ComplementaryLemmas.HarishChandraDatum
import Canon.Lemmas.ComplementaryLemmas.HarishChandraInduction
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Adjoint
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Affine
import Canon.Lemmas.ComplementaryLemmas.PBWFiltered
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Congruence
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Existence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

namespace ProfiniteHarishChandraSanity

open LieAlgebra LieModule TensorProduct HopfAlgebra ComplementaryLemmas

attribute [local instance 100] LieRing.ofAssociativeRing

section Profinite

variable (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]

/-- A finite-dimensional Lie algebra with the two stages `h_false = h ⊇ h_true = 0`. -/
def twoStepStructure [FiniteDimensional k h] : ProfiniteStructure k h Bool where
  ideal b := if b then ⊥ else ⊤
  antitone a b hab := by
    cases a <;> cases b <;> first | exact absurd hab (by decide) | simp
  finiteCodim _ := inferInstance
  iInf_eq_bot := eq_bot_iff.2 (iInf_le_of_le true (by simp))
  complete f _ := ⟨f true, fun i => by cases i <;> simp⟩

/-- The tail ideal `{f | f j = 0 for j < n}` of the abelian Lie algebra `ℕ → k`. -/
def tail (n : ℕ) : LieIdeal k (ℕ → k) where
  carrier := {f | ∀ j < n, f j = 0}
  add_mem' {f g} hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' _ _ := rfl
  smul_mem' c f hf j hj := by simp [hf j hj]
  lie_mem {x m} hm j hj := by
    change x j * m j - m j * x j = 0
    rw [hm j hj, mul_zero, zero_mul, sub_zero]

/-- The profinite structure of `∏_{n ∈ ℕ} k` by its tail ideals (infinite-dimensional). -/
def seqStructure : ProfiniteStructure k (ℕ → k) ℕ where
  ideal := tail k
  antitone _ _ hmn _ hf j hj := hf j (lt_of_lt_of_le hj hmn)
  finiteCodim n := by
    let r : (ℕ → k) →ₗ[k] (Fin n → k) :=
      { toFun := fun f j => f j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hr : ((tail k n : LieIdeal k (ℕ → k)) : Submodule k (ℕ → k)) = LinearMap.ker r := by
      ext f
      change (∀ j < n, f j = 0) ↔ _
      simp [r, funext_iff, Fin.forall_iff]
    rw [hr]
    exact Module.Finite.equiv r.quotKerEquivRange.symm
  iInf_eq_bot := eq_bot_iff.2 fun f hf => (LieSubmodule.mem_bot f).2 <| funext fun j =>
    (LieSubmodule.mem_iInf _).1 hf (j + 1) j j.lt_succ_self
  complete f hf := ⟨fun j => f (j + 1) j, fun i j hj => by
    have := hf (j + 1) i hj j j.lt_succ_self
    simp only [Pi.sub_apply, sub_eq_zero] at this ⊢
    exact this.symm⟩

/-- `∏_{n ∈ ℕ} k` as a module over `U(∏ k)`, the abelian `∏ k` acting coordinatewise. -/
noncomputable def seqModule : ModuleCat (UniversalEnvelopingAlgebra k (ℕ → k)) :=
  (ModuleCat.restrictScalars
    (UniversalEnvelopingAlgebra.lift k (LieHom.id : (ℕ → k) →ₗ⁅k⁆ (ℕ → k))).toRingHom).obj
    (ModuleCat.of (ℕ → k) (ℕ → k))

variable {k h}

/-- On a nonzero Lie algebra the single stage `h_i = h` is not a profinite structure: a profinite
Lie algebra is separated. -/
theorem not_exists_profiniteStructure_top [Nontrivial h] :
    ¬ ∃ P : ProfiniteStructure k h Unit, P.ideal () = ⊤ := by
  rintro ⟨P, hP⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : h)
  have h1 : x ∈ ⨅ i, P.ideal i := by
    rw [LieSubmodule.mem_iInf]; intro i; cases i; rw [hP]; exact LieSubmodule.mem_top x
  rw [P.iInf_eq_bot, LieSubmodule.mem_bot] at h1
  exact hx h1

/-- The polynomials are not complete for the ideals of the multiples of `Xⁱ`, so these are no
profinite structure on them. -/
theorem not_exists_profiniteStructure_polynomial (k : Type*) [Field k] :
    ¬ ∃ P : ProfiniteStructure k (Polynomial k) ℕ,
      ∀ i p, p ∈ P.ideal i ↔ (Polynomial.X : Polynomial k) ^ i ∣ p := by
  rintro ⟨P, hP⟩
  obtain ⟨x, hx⟩ := P.complete (fun i => ∑ m ∈ Finset.range i, Polynomial.X ^ m) fun i j hij => by
    rw [hP, Finset.sum_range_sub_sum_range hij]
    exact Finset.dvd_sum fun m hm => pow_dvd_pow _ (Finset.mem_filter.1 hm).2
  have h1 := (Polynomial.X_pow_dvd_iff.1 ((hP _ _).1 (hx (x.natDegree + 2)))) (x.natDegree + 1)
    (Nat.lt_succ_self _)
  rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_sub,
    neg_eq_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single (x.natDegree + 1)] at h1
  · exact one_ne_zero ((Polynomial.coeff_X_pow_self _).symm.trans h1)
  · intro m _ hm
    rw [Polynomial.coeff_X_pow, if_neg (Ne.symm hm)]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

/-- The infinite-dimensional Lie algebra `∏_{n ∈ ℕ} k` acts coordinatewise on `∏_{n ∈ ℕ} k`. This
module is not in `h-mod`: the constant sequence `1` is moved by the basis vector `e_n ∈ h_n` for
every `n`. -/
theorem not_moduleCat_seqModule : ¬ (seqStructure k).moduleCat (seqModule k) := by
  intro H
  obtain ⟨i, hi⟩ := H (show (seqModule k : Type _) from fun _ => (1 : k))
  have hmem : (Pi.single i 1 : ℕ → k) ∈ (seqStructure k).ideal i := fun j hj => by
    simp [hj.ne]
  have h0 := hi _ hmem
  change UniversalEnvelopingAlgebra.lift k (LieHom.id : (ℕ → k) →ₗ⁅k⁆ (ℕ → k))
    (UniversalEnvelopingAlgebra.ι k (Pi.single i 1)) * (fun _ => (1 : k)) = 0 at h0
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h0
  have h1 := congrFun h0 i
  change (Pi.single i 1 : ℕ → k) i * 1 = 0 at h1
  rw [Pi.single_eq_same, mul_one] at h1
  exact one_ne_zero h1

/-- For `h` finite-dimensional, with the single stage `0`, every `U(h)`-module is in `h-mod`. -/
theorem moduleCat_finiteStructure [FiniteDimensional k h]
    (M : ModuleCat (UniversalEnvelopingAlgebra k h)) :
    (HarishChandraPair.finiteStructure k h).moduleCat M :=
  fun m => ⟨(), fun x hx => by
    rw [(LieSubmodule.mem_bot x).1 hx, map_zero, zero_smul]⟩

/-- With the two stages `h ⊇ 0`, too, every `U(h)`-module is in `h-mod`: it is enough that some
stage kills a vector. -/
theorem moduleCat_twoStepStructure [FiniteDimensional k h]
    (M : ModuleCat (UniversalEnvelopingAlgebra k h)) : (twoStepStructure k h).moduleCat M :=
  fun m => ⟨true, fun x hx => by
    have hx0 : x = 0 := by simpa [twoStepStructure] using hx
    rw [hx0, map_zero, zero_smul]⟩

end Profinite

section Filtered

variable (k : Type*) [Field k]

/-- The filtration `0 ⊆ k e₀ ⊆ k²` in degrees `-1, 0, 1` of `k²`. -/
def twoStep (p : ℤ) : Submodule k (Fin 2 → k) :=
  if p < 0 then ⊥ else if p = 0 then k ∙ Pi.single 0 1 else ⊤

/-- `twoStep` is increasing. -/
theorem twoStep_mono : Monotone (twoStep k) := by
  intro p q hpq
  unfold twoStep
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The steps of `twoStep` fill up `k²`. -/
theorem exists_mem_twoStep (v : Fin 2 → k) : ∃ p, v ∈ twoStep k p :=
  ⟨1, by rw [twoStep, if_neg (by omega), if_neg (by omega)]; exact Submodule.mem_top⟩

/-- `𝔤𝔩(k²)` raises `twoStep` by one degree. -/
theorem twoStep_lie_mem (x : Module.End k (Fin 2 → k)) (p : ℤ) (v : Fin 2 → k)
    (hv : v ∈ twoStep k p) : ⁅x, v⁆ ∈ twoStep k (p + 1) := by
  by_cases hp : p < 0
  · rw [twoStep, if_pos hp] at hv
    rw [(Submodule.mem_bot k).1 hv, lie_zero]
    exact zero_mem _
  · rw [twoStep, if_neg (by omega), if_neg (by omega)]
    exact Submodule.mem_top

/-- The filtration `0 ⊆ k e₀ ⊆ k²` of the `𝔤𝔩(k²)`-module `k²` is an object of `Fil h-mod`, though
`k e₀` is not a submodule. -/
theorem exists_filteredModule_twoStep :
    ∃ F : (HarishChandraPair.finiteStructure k (Module.End k (Fin 2 → k))).FilteredModule
      (Fin 2 → k), F.filt = twoStep k :=
  ⟨{ filt := twoStep k, mono := twoStep_mono k, exists_mem_filt := exists_mem_twoStep k
     lie_mem := twoStep_lie_mem k
     discrete := fun v => ⟨(), fun x hx => by rw [(LieSubmodule.mem_bot x).1 hx, zero_lie]⟩ },
    rfl⟩

/-- The constant filtration `F_p = k e₀` is not one: `𝔤𝔩(k²)` maps `e₀` to vectors outside `F_1`. -/
theorem not_exists_filteredModule_const :
    ¬ ∃ F : (HarishChandraPair.finiteStructure k (Module.End k (Fin 2 → k))).FilteredModule
      (Fin 2 → k), ∀ p, F.filt p = k ∙ Pi.single 0 1 := by
  rintro ⟨F, hF⟩
  have h1 := F.lie_mem (LinearMap.smulRight (LinearMap.proj 0 : (Fin 2 → k) →ₗ[k] k)
    (Pi.single 1 1)) 0 (Pi.single 0 1) (by rw [hF]; exact Submodule.mem_span_singleton_self _)
  rw [hF, Module.End.lie_apply, Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have h2 := congrFun ha 1
  simp at h2

/-- The group `S₂` acting on the abelian Lie algebra `k²` by permutation of the coordinates. -/
noncomputable def swapPair (k : Type*) [Field k] :
    HarishChandraPair k (Fin 2 → k) (Equiv.Perm (Fin 2)) :=
  ComplementaryLemmas.HarishChandraPair.ofFinite (MonoidHom.toHomUnits
    { toFun := fun σ => LinearMap.funLeft k k ⇑σ⁻¹
      map_one' := rfl
      map_mul' := fun σ τ => by
        refine LinearMap.ext fun x => funext fun i => ?_
        simp [LinearMap.funLeft_apply] }) fun σ x y => by
      simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]

/-- For `K = 1` the filtration `0 ⊆ k e₀ ⊆ k²` makes `k²` a filtered `(𝔤𝔩(k²), K)`-module. -/
theorem exists_filteredGKModule_twoStep :
    ∃ F : (HarishChandraPair.trivial k (Module.End k (Fin 2 → k))).FilteredGKModule (Fin 2 → k),
      F.filt = twoStep k :=
  ⟨{ toGKModule := HarishChandraPair.gkModuleOfFinite 1 fun _ _ _ => rfl
     filt := twoStep k
     mono := twoStep_mono k
     exists_mem_filt := exists_mem_twoStep k
     rep_mem := fun _ _ _ hv => hv
     lie_mem := twoStep_lie_mem k }, rfl⟩

/-- The steps `0 ⊆ k e₀ ⊆ k²` are not stable under the group `S₂`, which exchanges the basis
vectors. -/
theorem not_exists_filteredGKModule_twoStep :
    ¬ ∃ F : (swapPair k).FilteredGKModule (Fin 2 → k),
      F.toGKModule = HarishChandraPair.adjointModule (swapPair k) ∧
        F.filt = twoStep k := by
  rintro ⟨F, hr, hf⟩
  have h0 := F.rep_mem (Equiv.swap 0 1) 0 (show (Pi.single 0 1 : Fin 2 → k) ∈ F.filt 0 by
    rw [hf, twoStep, if_neg (by omega), if_pos rfl]
    exact Submodule.mem_span_singleton_self _)
  rw [hr, hf, twoStep, if_neg (by omega), if_pos rfl, Submodule.mem_comap] at h0
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrFun ha 1
  simp [HarishChandraPair.adjointModule, swapPair, HarishChandraPair.ofFinite,
    LinearMap.funLeft_apply] at h1

variable {k} {h : Type*} [LieRing h] [LieAlgebra k h]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- A filtered module is the union of its steps, so it is `0` if all of them are `0`. -/
theorem filteredModule_subsingleton_of_filt_eq_bot {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] (P : ProfiniteStructure k h ι) (M : P.FilteredModule V)
    (hM : ∀ p, M.filt p = ⊥) : Subsingleton V :=
  subsingleton_of_forall_eq 0 fun v => by
    obtain ⟨p, hv⟩ := M.exists_mem_filt v
    rwa [hM, Submodule.mem_bot] at hv

/-- A filtered `(h, K)`-module is the union of its steps, so it is `0` if all of them are `0`. -/
theorem filteredGKModule_subsingleton_of_filt_eq_bot {K : Type*} [Group K]
    (P : LieAlgebra.HarishChandraPair k h K) (M : P.FilteredGKModule V) (hM : ∀ p, M.filt p = ⊥) :
    Subsingleton V :=
  subsingleton_of_forall_eq 0 fun v => by
    obtain ⟨p, hv⟩ := M.exists_mem_filt v
    rwa [hM, Submodule.mem_bot] at hv

/-- In a filtered `(h, K)`-module the subalgebra `𝔨` acts in degree `0`: it preserves the steps,
because `K` does. -/
theorem filteredGKModule_lieAlgebra_mem {K : Type*} [Group K]
    {P : LieAlgebra.HarishChandraPair k h K} (M : P.FilteredGKModule V) (x : h)
    (hx : x ∈ P.lieAlgebra) (p : ℤ) (v : V) (hv : v ∈ M.filt p) : ⁅x, v⁆ ∈ M.filt p := by
  have h := M.isAlgebraic.derivative_mem (fun κ => M.rep_mem κ p) (P.lieEquiv.symm ⟨x, hx⟩) hv
  rwa [LieEquiv.apply_symm_apply] at h

end Filtered

section Enveloping

variable (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]

/-- `U(h)` as a left module over `h`. -/
def LeftEnveloping : Type _ := UniversalEnvelopingAlgebra k h

instance : AddCommGroup (LeftEnveloping k h) :=
  inferInstanceAs (AddCommGroup (UniversalEnvelopingAlgebra k h))

instance : Module k (LeftEnveloping k h) :=
  inferInstanceAs (Module k (UniversalEnvelopingAlgebra k h))

instance : Module (UniversalEnvelopingAlgebra k h) (LeftEnveloping k h) :=
  inferInstanceAs (Module (UniversalEnvelopingAlgebra k h) (UniversalEnvelopingAlgebra k h))

instance : IsScalarTower k (UniversalEnvelopingAlgebra k h) (LeftEnveloping k h) :=
  inferInstanceAs
    (IsScalarTower k (UniversalEnvelopingAlgebra k h) (UniversalEnvelopingAlgebra k h))

attribute [local instance] LieRingModule.ofAssociativeModule LieModule.ofAssociativeModule in
/-- `x ∈ h` acts on `U(h)` by `u ↦ x u`. -/
instance : LieRingModule h (LeftEnveloping k h) :=
  LieRingModule.compLieHom _ (UniversalEnvelopingAlgebra.ι k)

attribute [local instance] LieRingModule.ofAssociativeModule LieModule.ofAssociativeModule in
instance : LieModule k h (LeftEnveloping k h) :=
  LieModule.compLieHom _ (UniversalEnvelopingAlgebra.ι k)

/-- `U(h)` with its PBW filtration is an object of `Fil h-mod`, for `h` finite-dimensional. -/
def envelopingFilteredModule [FiniteDimensional k h] :
    (HarishChandraPair.finiteStructure k h).FilteredModule (LeftEnveloping k h) where
  filt := Published2.PBWFiltration.filtration k h
  mono := PBWFiltered.monotone
  exists_mem_filt := PBWFiltered.exists_mem
  lie_mem x _ _ hu := PBWFiltered.ι_mul_mem x hu
  discrete u := ⟨(), fun x hx => by rw [(LieSubmodule.mem_bot x).1 hx, zero_lie]⟩

/-- The filtration of `U(h)` is not constant for `h ≠ 0`: the step `F_0 U(h)` is not all of `U(h)`.
-/
theorem envelopingFilteredModule_filt_zero_ne_top [FiniteDimensional k h] [Nontrivial h] :
    (envelopingFilteredModule k h).filt 0 ≠ ⊤ :=
  PBWFiltered.filtration_zero_ne_top k h

end Enveloping

section Restricted

variable {k h K V ι : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K] [AddCommGroup V]
  [Module k V] [LieRingModule h V] [LieModule k h V] {P : HarishChandraPair k h K}

/-- The restriction of a filtered module to the pair of a subgroup. -/
def filteredRestrict (M : P.FilteredGKModule V) (H : Subgroup K) :
    (HarishChandraPair.ofSubgroup P H).FilteredGKModule V where
  toGKModule := HarishChandraPair.restrict M.toGKModule H
  toFilteredLieModule := M.toFilteredLieModule
  rep_mem κ := M.rep_mem κ

/-- A submodule that `K` keeps, with the induced filtration. -/
def filteredSubmodule (M : P.FilteredGKModule V) (W : LieSubmodule k h V)
    (hW : ∀ κ, ∀ w ∈ W, M.rep κ w ∈ W) : P.FilteredGKModule W where
  toGKModule := HarishChandraPair.restrictToSubmodule M.toGKModule W hW
  filt p := (M.filt p).comap W.toSubmodule.subtype
  mono _ _ hpq := Submodule.comap_mono (M.mono hpq)
  exists_mem_filt w := M.exists_mem_filt w
  lie_mem x p w := M.lie_mem x p w
  rep_mem κ p _ hw := M.rep_mem κ p hw

variable {H : ι → Subgroup K} {K₀ : Subgroup K} (R : RestrictedModule P H K₀ V)

/-- Strong invariants: the Lie algebra of `K₀` acts on an object of `Fil C^{K₀}` by the derivative
of the action of `K₀`, so the object is a filtered module over the pair `(h, K₀)`. -/
noncomputable def restrictedToFiltered :
    (HarishChandraPair.ofSubgroup P K₀).FilteredGKModule V :=
  have h : (HarishChandraPair.ofSubgroup P K₀).regular.IsAlgebraic R.rep fun ξ =>
      toEnd k h V ((HarishChandraPair.ofSubgroup P K₀).lieEquiv ξ) :=
    RegularFunctions.isAlgebraic_of_forall_exists fun v => by
      obtain ⟨i, W, M, hv, -, hM⟩ := R.exists_stage v
      obtain ⟨t, ht⟩ := (HarishChandraPair.restrictOfLe (le_sup_right : K₀ ≤ H i ⊔ K₀)
        M.toGKModule).isAlgebraic.exists_isExpansion ⟨v, hv⟩
      exact ⟨_, ht.map W.toSubmodule.subtype hM fun _ _ => rfl⟩
  { rep := R.rep
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie := fun κ x v => by
      obtain ⟨i, W, M, hv, -, hM⟩ := R.exists_stage v
      have e := congrArg Subtype.val (M.rep_lie ⟨κ, Subgroup.mem_sup_right κ.2⟩ x ⟨v, hv⟩)
      rw [hM] at e
      exact e.trans (congrArg _ (hM κ ⟨v, hv⟩))
    toFilteredLieModule := R.toFilteredLieModule
    rep_mem := fun κ p v hp => by
      obtain ⟨i, W, M, hv, hf, hM⟩ := R.exists_stage v
      have e := (hf p _).1 (M.rep_mem ⟨κ, Subgroup.mem_sup_right κ.2⟩ p ((hf p ⟨v, hv⟩).2 hp))
      rwa [hM] at e }

variable (H K₀) in
/-- A filtered `(h, K)`-module as an object of `Fil C^{K₀}`: the action outside `K₀` is forgotten.
-/
def toRestricted [Nonempty ι] (M : P.FilteredGKModule V) : RestrictedModule P H K₀ V where
  toFilteredLieModule := M.toFilteredLieModule
  rep := M.rep.comp K₀.subtype
  exists_stage _ := ⟨Classical.arbitrary ι, ⊤,
    filteredRestrict (filteredSubmodule M ⊤ fun _ _ _ => trivial) _, trivial, fun _ _ => Iff.rfl,
    fun _ _ => rfl⟩

/-- For `K₀ = K` the objects of `Fil C^{K₀}` are the filtered `(h, K)`-modules. -/
noncomputable def restrictedTopEquiv [Nonempty ι] :
    RestrictedModule P H ⊤ V ≃ P.FilteredGKModule V where
  toFun R :=
    { toGKModule := HarishChandraPair.restrictOfTop (restrictedToFiltered R).toGKModule
      toFilteredLieModule := R.toFilteredLieModule
      rep_mem := fun κ => (restrictedToFiltered R).rep_mem ⟨κ, trivial⟩ }
  invFun := toRestricted H ⊤
  left_inv _ := rfl
  right_inv _ := rfl

/-- Where `K₀` acts trivially, its Lie algebra acts by zero. -/
theorem restricted_lie_eq_zero (hR : ∀ κ v, R.rep κ v = v) (x : h)
    (hx : x ∈ (HarishChandraPair.ofSubgroup P K₀).lieAlgebra) (v : V) : ⁅x, v⁆ = 0 := by
  have h := (restrictedToFiltered R).isAlgebraic.derivative_eq_zero (fun κ => hR κ v)
    ((HarishChandraPair.ofSubgroup P K₀).lieEquiv.symm ⟨x, hx⟩)
  rwa [LieEquiv.apply_symm_apply] at h

end Restricted

section Datum

variable {k h K V ι : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K] [AddCommGroup V]
  [Module k V] [LieRingModule h V] [LieModule k h V] [Preorder ι] [IsDirected ι (· ≤ ·)]
  [Nonempty ι] (D : ProfiniteHarishChandraDatum k h K ι)

/-- The subgroups `K_i` have intersection `1`, as the functions of the `K/K_i` separate the elements
of `K`. -/
theorem iInf_subgroup_eq_bot : ⨅ i, D.subgroup i = ⊥ := by
  rw [eq_bot_iff]
  intro κ hκ
  rw [Subgroup.mem_iInf] at hκ
  refine D.pair.regular.separates _ _ fun f hf => ?_
  obtain ⟨i, hi⟩ := D.exists_forall_mul_eq f hf
  rw [← hi κ (hκ i) 1, one_mul]

/-- The action of `K` on an algebraic module is smooth: every vector is fixed by some `K_i`. -/
theorem exists_forall_rep_eq (M : D.pair.GKModule V) (v : V) :
    ∃ i, ∀ κ ∈ D.subgroup i, M.rep κ v = v := by
  obtain ⟨n, f, w, hf, -⟩ := RegularFunctions.isAlgebraic_iff_forall_exists_sum.1 M.isAlgebraic v
  classical
  choose i hi using fun j => D.exists_forall_mul_eq _ (f j).2
  obtain ⟨l, hl⟩ := (Finset.univ.image i).exists_le
  refine ⟨l, fun κ hκ => ?_⟩
  have e := hf 1
  rw [map_one, Module.End.one_apply] at e
  refine (hf κ).trans (Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (· • w j) ?_) e.symm)
  have h := hi j κ (D.antitone (hl _ (Finset.mem_image_of_mem i (Finset.mem_univ j))) hκ) 1
  rwa [one_mul] at h

/-- An object of `Fil h-mod^K` is a filtered `(h, K)`-module that is discrete over `h`. -/
def filteredModuleOfDiscrete (M : D.pair.FilteredGKModule V)
    (hM : ∀ v : V, ∃ i, ∀ x ∈ D.profinite.ideal i, ⁅x, v⁆ = 0) : D.FilteredModule V where
  toFilteredGKModule := M
  discrete v := by
    obtain ⟨i, hi⟩ := hM v
    obtain ⟨j, hj⟩ := exists_forall_rep_eq D M.toGKModule v
    obtain ⟨l, hil, hjl⟩ := directed_of (· ≤ ·) i j
    exact ⟨l, fun x hx => hi x (D.profinite.antitone hil hx), fun κ hκ => hj κ (D.antitone hjl hκ)⟩

/-- The functor `Fil h-mod^K → Fil C^{K₀}` that forgets the action outside `K₀`. -/
def restrictedOfFiltered (M : D.FilteredModule V) (K₀ : Subgroup K) :
    D.RestrictedFilteredModule V K₀ where
  toRestrictedModule := toRestricted D.subgroup K₀ M.toFilteredGKModule
  discrete v := (M.discrete v).imp fun _ hi => hi.1

/-- At `K₀ = K` the two notions are the same: `Fil C^K = Fil h-mod^K`. -/
noncomputable def datumTopEquiv : D.RestrictedFilteredModule V ⊤ ≃ D.FilteredModule V where
  toFun R := filteredModuleOfDiscrete D (restrictedTopEquiv R.toRestrictedModule) R.discrete
  invFun M := restrictedOfFiltered D M ⊤
  left_inv _ := rfl
  right_inv _ := rfl

variable (V) in
/-- The vectors that an ideal kills. -/
def killedBy (I : LieIdeal k h) : LieSubmodule k h V where
  carrier := {v | ∀ x ∈ I, ⁅x, v⁆ = 0}
  add_mem' hv hw x hx := by rw [lie_add, hv x hx, hw x hx, add_zero]
  zero_mem' x _ := lie_zero x
  smul_mem' c v hv x hx := by rw [lie_smul, hv x hx, smul_zero]
  lie_mem {y v} hv x hx := by
    rw [leibniz_lie, hv x hx, lie_zero, add_zero]
    exact hv _ (lie_mem_left k h I x y hx)

/-- At `K₀ = 1` there is no condition: the group `K_i` may act trivially on the vectors that `h_i`
kills. -/
noncomputable def restrictedOfFilteredBot (F : D.profinite.FilteredModule V) :
    D.RestrictedFilteredModule V ⊥ where
  toFilteredLieModule := F.toFilteredLieModule
  rep := Representation.trivial k _ V
  exists_stage v := by
    obtain ⟨i, hi⟩ := F.discrete v
    have hle : D.subgroup i ⊔ ⊥ ≤ D.subgroup i := sup_bot_eq _ |>.le
    refine ⟨i, killedBy V (D.profinite.ideal i),
      { toGKModule := HarishChandraPair.trivialModule _ _ (fun x hx w => ?_)
          fun κ x w => ?_
        filt := fun p => (F.filt p).comap (killedBy V (D.profinite.ideal i)).toSubmodule.subtype
        mono := fun _ _ hpq => Submodule.comap_mono (F.mono hpq)
        exists_mem_filt := fun w => F.exists_mem_filt w
        lie_mem := fun x p w => F.lie_mem x p w
        rep_mem := fun _ _ _ hw => hw }, hi, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
    · have hx' := HarishChandraPair.lieAlgebra_ofSubgroup_mono hle hx
      rw [D.lieAlgebra_subgroup] at hx'
      exact Subtype.ext (w.2 x hx'.2)
    · refine Subtype.ext (sub_eq_zero.1 ?_)
      exact (sub_lie _ _ _).symm.trans (w.2 _ (D.Ad_sub_mem i κ (hle κ.2) x))
  discrete := F.discrete

/-- At `K₀ = 1` the objects of `Fil C^{K₀}` are those of `Fil h-mod`. -/
noncomputable def datumBotEquiv :
    D.RestrictedFilteredModule V ⊥ ≃ D.profinite.FilteredModule V where
  toFun R := { toFilteredLieModule := R.toFilteredLieModule, discrete := R.discrete }
  invFun := restrictedOfFilteredBot D
  left_inv R := by
    have h : R.rep = Representation.trivial k _ V :=
      MonoidHom.ext fun κ => (congrArg R.rep (Subsingleton.elim κ 1)).trans (map_one R.rep)
    obtain ⟨⟨_, ρ, _⟩, _⟩ := R
    subst h
    rfl
  right_inv _ := rfl

/-- Every Harish-Chandra pair `(h, K)` with `h` finite-dimensional belongs to a profinite datum with
a single stage. -/
theorem exists_datum_pair_eq [FiniteDimensional k h] (P : HarishChandraPair k h K) :
    ∃ D : ProfiniteHarishChandraDatum k h K Unit, D.pair = P :=
  ⟨HarishChandraPair.finiteDatum P, rfl⟩

end Datum

section NonExamples

variable (k : Type*) [Field k]

/-- The subgroup `K_i` is normal: in the symmetric group `S₃` it cannot be generated by a
transposition. -/
theorem not_exists_datum_zpowers_swap :
    ¬ ∃ D : ProfiniteHarishChandraDatum k (Fin 0 → k) (Equiv.Perm (Fin 3)) Bool,
      D.subgroup false = Subgroup.zpowers (Equiv.swap 0 1) := by
  rintro ⟨D, hD⟩
  have h := (hD ▸ D.normal false).conj_mem (Equiv.swap 0 1) (Subgroup.mem_zpowers _)
    (Equiv.swap 1 2)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
  have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ n = 1 ∨
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ n = Equiv.swap 0 1 := by
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact Or.inl (by rw [zpow_mul, zpow_ofNat, sq, Equiv.swap_mul_self, one_zpow])
    · refine Or.inr ?_
      rw [zpow_add_one, zpow_mul, zpow_ofNat, sq, Equiv.swap_mul_self, one_zpow, one_mul]
  rcases h2 with h2 | h2 <;> rw [h2] at hn <;> exact absurd hn (by decide)

/-- The subgroup `K_i` acts trivially on `h/h_i`: for the group `S₂` acting on `k²` by permutation
of the coordinates, it cannot be all of `S₂` when `h_i = 0`. -/
theorem not_exists_datum_swapPair :
    ¬ ∃ D : ProfiniteHarishChandraDatum k (Fin 2 → k) (Equiv.Perm (Fin 2)) Bool,
      D.pair = swapPair k ∧ D.subgroup false = ⊤ ∧ D.profinite.ideal false = ⊥ := by
  rintro ⟨D, hP, hK, h0⟩
  have h := D.Ad_sub_mem false (Equiv.swap 0 1) (hK ▸ Subgroup.mem_top _) (Pi.single 0 1)
  rw [h0, LieSubmodule.mem_bot, hP] at h
  have h1 := congrFun h 1
  simp [swapPair, HarishChandraPair.ofFinite, LinearMap.funLeft_apply] at h1

end NonExamples


noncomputable section Arc

open PowerSeries

variable (k : Type*) [Field k]

/-- The affine transformations of `O = lim O/tⁱ`, `O = k⟦t⟧`, have a profinite-dimensional Lie
algebra, with the ideals `tⁱ O × tⁱ O`. -/
def arcStructure : ProfiniteStructure k (AffineLie k⟦X⟧) ℕ where
  ideal := arcIdeal k
  antitone := arcIdeal_antitone
  finiteCodim := finiteDimensional_quotient_arcIdeal
  iInf_eq_bot := iInf_arcIdeal
  complete _ := exists_forall_sub_mem_arcIdeal

/-- The column vectors over `O` are no object of `Fil h-mod`, whatever the filtration: the vector
`(0, 1)` is moved by the element `(0, tⁱ)` of every `h_i`. -/
theorem isEmpty_arcStructure_filteredModule :
    IsEmpty ((arcStructure k).FilteredModule (AffineModule k⟦X⟧)) := by
  refine ⟨fun M => ?_⟩
  obtain ⟨i, hi⟩ := M.discrete ((0, 1) : k⟦X⟧ × k⟦X⟧)
  have h := congrArg Prod.fst (hi ((0, X ^ i) : k⟦X⟧ × k⟦X⟧) ⟨dvd_zero _, dvd_rfl⟩)
  change (0 : k⟦X⟧) • (0 : k⟦X⟧) + (X ^ i : k⟦X⟧) • (1 : k⟦X⟧) = 0 at h
  rw [zero_smul, zero_add, smul_eq_mul, mul_one] at h
  exact pow_ne_zero i X_ne_zero h

/-- The same over the datum with `K = 1`. -/
theorem isEmpty_trivialDatum_filteredModule :
    IsEmpty ((HarishChandraPair.trivialDatum (arcStructure k)).FilteredModule
      (AffineModule k⟦X⟧)) :=
  ⟨fun M => (isEmpty_arcStructure_filteredModule k).false
    { toFilteredLieModule := M.toFilteredLieModule
      discrete := fun v => (M.discrete v).imp fun _ hi => hi.1 }⟩

/-- The same for `Fil C^{K₀}`. -/
theorem isEmpty_trivialDatum_restrictedFilteredModule :
    IsEmpty ((HarishChandraPair.trivialDatum (arcStructure k)).RestrictedFilteredModule
      (AffineModule k⟦X⟧) ⊥) :=
  ⟨fun M => (isEmpty_arcStructure_filteredModule k).false (datumBotEquiv _ M)⟩

variable [Infinite k]

/-- The datum of the group `𝔾ₘ(O) = lim 𝔾ₘ(O/tⁱ)` in the affine transformations of `O = k⟦t⟧`, with
`h_i = tⁱ O × tⁱ O` and `K_i = 1 + tⁱ O`. -/
def arcDatum : ProfiniteHarishChandraDatum k (AffineLie k⟦X⟧) k⟦X⟧ˣ ℕ where
  pair := affineArcPair k
  profinite := arcStructure k
  subgroup := RegularFunctions.congruenceSubgroup
  normal _ := inferInstance
  antitone := RegularFunctions.congruenceSubgroup_antitone
  exists_forall_mul_eq _ hf := RegularFunctions.exists_congruenceSubgroup_invariant hf
  Ad_mem_ideal _ u _ hx := ⟨hx.1, dvd_mul_of_dvd_right hx.2 _⟩
  Ad_sub_mem i u hu x := by
    refine ⟨?_, ?_⟩
    · change X ^ i ∣ x.1 - x.1
      rw [sub_self]
      exact dvd_zero _
    · change X ^ i ∣ (u : k⟦X⟧) * x.2 - x.2
      rw [← sub_one_mul]
      exact dvd_mul_of_dvd_left hu _
  lieAlgebra_subgroup i := by
    ext x
    rw [HarishChandraPair.mem_lieAlgebra_ofSubgroup]
    constructor
    · rintro ⟨ξ, rfl, hξ⟩
      exact ⟨rfl, (RegularFunctions.forall_toForm_eq_zero_iff_dvd i ξ).1 hξ, dvd_zero _⟩
    · rintro ⟨hx, hx1, -⟩
      refine ⟨RegularFunctions.powerSeriesUnitsLieEquiv.symm x.1, ?_,
        (RegularFunctions.forall_toForm_eq_zero_iff_dvd i _).2 ?_⟩
      · exact Prod.ext (LieEquiv.apply_symm_apply _ _) (Eq.symm hx)
      · rw [LieEquiv.apply_symm_apply]
        exact hx1

variable (M : Type*) [AddCommGroup M] [Module k M] [Module k⟦X⟧ M] [IsScalarTower k k⟦X⟧ M]

/-- The filtration `0 ⊆ 0 × M ⊆ M × M` in degrees `-1, 0, 1`. -/
def columnFilt (p : ℤ) : Submodule k (AffineModule M) :=
  if p < 0 then ⊥ else if p = 0 then LinearMap.ker (LinearMap.fst k M M) else ⊤

omit [Infinite k] [Module k⟦X⟧ M] [IsScalarTower k k⟦X⟧ M] in
/-- The members of the step of degree `0` are the vectors `(0, w)`. -/
theorem mem_columnFilt_zero {v : AffineModule M} : v ∈ columnFilt k M 0 ↔ v.1 = 0 := by
  rw [columnFilt, if_neg (lt_irrefl 0), if_pos rfl]
  exact LinearMap.mem_ker

/-- The column vectors over a module on which `t` is locally nilpotent, with `columnFilt`, over the
datum of `𝔾ₘ(O)`. -/
def columnModule (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    (arcDatum k).FilteredModule (AffineModule M) :=
  filteredModuleOfDiscrete (arcDatum k)
    { toGKModule := affineArcModule hM
      filt := columnFilt k M
      mono := fun p q hpq => by
        unfold columnFilt
        split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
      exists_mem_filt := fun v => ⟨1, by
        rw [columnFilt, if_neg (by omega), if_neg (by omega)]; exact Submodule.mem_top⟩
      lie_mem := fun x p v hv => by
        by_cases hp : p < 0
        · rw [columnFilt, if_pos hp] at hv
          rw [(Submodule.mem_bot k).1 hv, lie_zero]
          exact zero_mem _
        · rw [columnFilt, if_neg (by omega), if_neg (by omega)]
          exact Submodule.mem_top
      rep_mem := fun u p v hv => by
        unfold columnFilt at hv ⊢
        split_ifs at hv ⊢ with h0 h1
        · rw [(Submodule.mem_bot k).1 hv]
          exact zero_mem _
        · have hv' : v.1 = 0 := hv
          change (u : k⟦X⟧) • v.1 = 0
          rw [hv', smul_zero]
        · exact Submodule.mem_top }
    fun v => by
      obtain ⟨n, hn⟩ := hM v.1
      obtain ⟨m, hm⟩ := hM v.2
      refine ⟨n + m, fun x hx => ?_⟩
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hx
      refine Prod.ext ?_ rfl
      change x.1 • v.1 + x.2 • v.2 = 0
      rw [ha, hb, pow_add, mul_assoc, mul_comm (X ^ n), mul_smul, hn, smul_zero, mul_assoc (X ^ n),
        mul_comm (X ^ m), ← mul_assoc, mul_smul _ (X ^ m), hm, smul_zero, add_zero]

/-- In `columnModule` the Lie algebra raises the degree: it does not preserve the step of degree
`0`. -/
theorem columnModule_shift [Nontrivial M] (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    ∃ (x : AffineLie k⟦X⟧) (v : AffineModule M), v ∈ (columnModule k M hM).filt 0 ∧
      ⁅x, v⁆ ∉ (columnModule k M hM).filt 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : M)
  refine ⟨(0, 1), (0, w), (mem_columnFilt_zero k M).2 rfl, fun h => hw ?_⟩
  have h' := (mem_columnFilt_zero k M).1 h
  change (0 : k⟦X⟧) • (0 : M) + (1 : k⟦X⟧) • w = 0 at h'
  rwa [smul_zero, zero_add, one_smul] at h'

end Arc

section KModule

variable {k h K V : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K] [AddCommGroup V]
  [Module k V] (P : HarishChandraPair k h K)

/-- `𝔨-mod^K = Rep(K)`: every algebraic representation of `K` is an object, with some action of `𝔨`.
-/
theorem exists_kModule_rep_eq (ρ : Representation k K V)
    (hlf : ∀ v : V, ∃ W : Submodule k V, v ∈ W ∧ FiniteDimensional k W ∧ ∀ κ, W ≤ W.comap (ρ κ))
    (hreg : ∀ (ℓ : Module.Dual k V) (v : V), (fun κ => ℓ (ρ κ v)) ∈ P.regular.toSubalgebra) :
    ∃ (_ : LieRingModule P.lieAlgebra V) (_ : LieModule k P.lieAlgebra V) (G : P.KModule V),
      G.rep = ρ := by
  obtain ⟨a, ha⟩ := RegularFunctions.exists_isAlgebraic hlf hreg
  let i : LieRingModule P.lieAlgebra V :=
    { bracket := fun x v => a (P.lieEquiv.symm x) v
      add_lie := fun x y v => by
        change a (P.lieEquiv.symm (x + y)) v = a _ v + a _ v
        rw [map_add, ha.map_add, LinearMap.add_apply]
      lie_add := fun x => map_add _
      leibniz_lie := fun x y v => by
        change a _ (a _ v) = a (P.lieEquiv.symm ⁅x, y⁆) v + a _ (a _ v)
        rw [LieEquiv.map_lie, ha.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, sub_add_cancel] }
  let j : LieModule k P.lieAlgebra V :=
    { smul_lie := fun c x v => by
        change a (P.lieEquiv.symm (c • x)) v = c • a _ v
        rw [map_smul, ha.map_smul, LinearMap.smul_apply]
      lie_smul := fun c x => map_smul _ c }
  refine ⟨i, j,
    { rep := ρ
      locallyFinite := hlf
      hasDerivative := fun ℓ v => ?_
      rep_lie := fun κ x v => ?_ }, rfl⟩
  · obtain ⟨f, hf, hf'⟩ := ha.hasDerivative ℓ v
    exact ⟨f, hf, fun ξ => (hf' ξ).trans
      (congrArg (fun η => ℓ (a η v)) (P.lieEquiv.symm_apply_apply ξ).symm)⟩
  · obtain ⟨ξ, rfl⟩ := P.lieEquiv.surjective x
    change ρ κ (a (P.lieEquiv.symm (P.lieEquiv ξ)) v) = a (P.lieEquiv.symm _) (ρ κ v)
    rw [LieEquiv.symm_apply_apply, ha.apply_derivative]
    congr 2
    refine (P.lieEquiv.symm_apply_apply _).symm.trans (congrArg P.lieEquiv.symm (Subtype.ext ?_))
    exact P.lieEquiv_adjoint κ ξ

variable [LieRingModule P.lieAlgebra V] [LieModule k P.lieAlgebra V] (G : P.KModule V)

/-- The action of `𝔨` on an object of `Rep(K)` is determined by the action of `K`: it is its
derivative. -/
theorem kModule_lie_eq {a : PointDerivation k P.regular.Ring → Module.End k V}
    (ha : P.regular.IsAlgebraic G.rep a) (ξ : PointDerivation k P.regular.Ring) (v : V) :
    ⁅P.lieEquiv ξ, v⁆ = a ξ v :=
  LinearMap.congr_fun (congrFun (G.isAlgebraic.derivative_unique ha) ξ) v

/-- If `K` acts trivially, then `𝔨` acts by zero. -/
theorem kModule_lie_eq_zero (hG : ∀ κ v, G.rep κ v = v) (x : P.lieAlgebra) (v : V) :
    ⁅x, v⁆ = 0 := by
  obtain ⟨ξ, rfl⟩ := P.lieEquiv.surjective x
  exact G.isAlgebraic.derivative_eq_zero (fun κ => hG κ v) ξ

/-- The Lie algebra of the multiplicative group acts on the vectors of weight `n` by `n`. -/
theorem kModule_lie_of_weight {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [LieRingModule (torusPair k).lieAlgebra V] [LieModule k (torusPair k).lieAlgebra V]
    (G : (torusPair k).KModule V) (n : ℤ) (hG : ∀ (u : kˣ) v, G.rep u v = ((u ^ n : kˣ) : k) • v)
    (x : (torusPair k).lieAlgebra) (v : V) : ⁅x, v⁆ = (n * (x : k)) • v := by
  obtain ⟨ξ, rfl⟩ := (torusPair k).lieEquiv.surjective x
  refine kModule_lie_eq (torusPair k) G (a := fun ξ =>
    (n * RegularFunctions.unitsLieEquiv k ξ) • LinearMap.id) ?_ ξ v
  refine RegularFunctions.isAlgebraic_iff_forall_exists_sum.2 fun v => ⟨1, fun _ =>
    ((RegularFunctions.unitsCoordinate k ^ n : (RegularFunctions.units k).Ringˣ) :
      (RegularFunctions.units k).Ring), fun _ => v, fun u => ?_, fun ξ => ?_⟩
  · rw [hG, Fin.sum_univ_one]
    exact congrArg (· • v) (RegularFunctions.eval_unitsCoordinate_zpow u n).symm
  · rw [Fin.sum_univ_one]
    exact congrArg (· • v) (RegularFunctions.toForm_units_zpow ξ n).symm

end KModule

section Hom

variable {k h₁ h₂ K : Type*} [Field k] [LieRing h₁] [LieAlgebra k h₁] [LieRing h₂] [LieAlgebra k h₂]
  [Group K] {P₁ : HarishChandraPair k h₁ K} {P₂ : HarishChandraPair k h₂ K} (φ : P₁.Hom P₂)

/-- A morphism maps `𝔨₁` onto `𝔨₂`. -/
theorem hom_map_lieAlgebra : P₁.lieAlgebra.map φ.toLieHom = P₂.lieAlgebra := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ξ, hξ⟩ := P₁.lieEquiv.surjective ⟨x, hx⟩
    have h := φ.map_lieEquiv
      (RegularFunctions.differential (MonoidHom.id K) (fun _ hf => φ.regular_eq.symm ▸ hf) ξ)
    have hξ' : (P₁.lieEquiv ξ : h₁) = x := congrArg Subtype.val hξ
    exact hξ' ▸ h ▸ (P₂.lieEquiv _).2
  · intro hy
    obtain ⟨ξ, hξ⟩ := P₂.lieEquiv.surjective ⟨y, hy⟩
    exact ⟨_, (P₁.lieEquiv _).2, (φ.map_lieEquiv ξ).trans (congrArg Subtype.val hξ)⟩

/-- A morphism is injective on `𝔨₁`. -/
theorem hom_injOn_lieAlgebra : Set.InjOn φ.toLieHom P₁.lieAlgebra := by
  suffices h : ∀ x ∈ P₁.lieAlgebra, φ.toLieHom x = 0 → x = 0 from fun x hx y hy hxy =>
    sub_eq_zero.1 (h _ (sub_mem hx hy) (by rw [map_sub, hxy, sub_self]))
  intro x hx h0
  obtain ⟨ξ, hξ⟩ := P₁.lieEquiv.surjective ⟨x, hx⟩
  have hξ' : (P₁.lieEquiv ξ : h₁) = x := congrArg Subtype.val hξ
  let η := RegularFunctions.differential (MonoidHom.id K) (S' := P₂.regular)
    (fun _ hf => φ.regular_eq.symm ▸ hf) ξ
  have h : φ.toLieHom (P₁.lieEquiv ξ) = P₂.lieEquiv η := φ.map_lieEquiv η
  rw [hξ', h0] at h
  have hη : η = 0 := P₂.lieEquiv.injective (Subtype.ext (h.symm.trans (by rw [map_zero]; rfl)))
  have h1 : ξ = 0 := PointDerivation.ext fun f => congrArg (fun ζ =>
    PointDerivation.toForm k P₂.regular.Ring ζ ⟨f.1, φ.regular_eq ▸ f.2⟩) hη
  rw [← hξ', h1, map_zero]
  rfl

/-- A morphism from a pair to itself is the identity on `𝔨`: it is given to be the identity on `K`.
-/
theorem hom_apply_eq_self {P : HarishChandraPair k h₁ K} (φ : P.Hom P) (x : h₁)
    (hx : x ∈ P.lieAlgebra) : φ.toLieHom x = x := by
  obtain ⟨ξ, hξ⟩ := P.lieEquiv.surjective ⟨x, hx⟩
  have h : φ.toLieHom (P.lieEquiv ξ) = P.lieEquiv ξ := φ.map_lieEquiv ξ
  have hξ' : (P.lieEquiv ξ : h₁) = x := congrArg Subtype.val hξ
  rwa [hξ'] at h

/-- For `K = 1` the morphisms are all homomorphisms `h₁ → h₂` of Lie algebras. -/
theorem exists_hom_trivial (f : h₁ →ₗ⁅k⁆ h₂) : ∃ φ : (HarishChandraPair.trivial k h₁).Hom
    (HarishChandraPair.trivial k h₂), φ.toLieHom = f :=
  ⟨{ toLieHom := f
     map_Ad := fun _ _ => rfl
     regular_eq := rfl
     map_lieEquiv := fun _ => map_zero f }, rfl⟩

/-- The identity of `h` is a morphism. -/
def homId (P : HarishChandraPair k h₁ K) : P.Hom P where
  toLieHom := LieHom.id
  map_Ad _ _ := rfl
  regular_eq := rfl
  map_lieEquiv _ := rfl

/-- The map `x ↦ c x` of the abelian Lie algebra of the multiplicative group is a Lie algebra map
that commutes with `Ad` and maps `𝔨` onto `𝔨` for `c ≠ 0`; it is a morphism for `c = 1` alone. -/
theorem exists_hom_smul_iff {k : Type*} [Field k] [Infinite k] (c : k) :
    (∃ φ : (torusPair k).Hom (torusPair k), ∀ x, φ.toLieHom x = c * x) ↔ c = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h := hom_apply_eq_self φ 1 (LieSubalgebra.mem_top _)
    rwa [hφ, mul_one] at h
  · rintro rfl
    exact ⟨homId _, fun x => (one_mul x).symm⟩

/-- The projection `x ↦ (x₀, 0)` of `k²` is a Lie algebra map and the identity on `𝔨 = 0`, but no
morphism: it does not commute with the permutation of the coordinates. -/
theorem not_exists_hom_swapPair (k : Type*) [Field k] :
    ¬ ∃ φ : (swapPair k).Hom (swapPair k), ∀ x, φ.toLieHom x = Pi.single 0 (x 0) := by
  rintro ⟨φ, hφ⟩
  have h := φ.map_Ad (Equiv.swap 0 1) (Pi.single 0 1)
  rw [hφ, hφ] at h
  have h1 := congrFun h 1
  simp [swapPair, HarishChandraPair.ofFinite, LinearMap.funLeft_apply] at h1

end Hom

section Induction

variable {k h K V W : Type*} [Field k] [LieRing h] [LieAlgebra k h] [Group K]
  {P : HarishChandraPair k h K} [AddCommGroup V] [Module k V] [LieRingModule P.lieAlgebra V]

/-- For `𝔨 = 0` induction is free: `ind V = U(h) ⊗_k V`. -/
theorem induction_mk_eq_zero_iff (hP : P.lieAlgebra = ⊥)
    (t : UniversalEnvelopingAlgebra k h ⊗[k] V) :
    (Submodule.Quotient.mk t : P.Induction V) = 0 ↔ t = 0 := by
  have h0 : inductionRelations k P.lieAlgebra.incl V = ⊥ := by
    rw [inductionRelations, Submodule.span_eq_bot]
    rintro _ ⟨y, v, rfl⟩
    obtain rfl : y = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).1 (hP.le y.2))
    rw [map_zero, map_zero, zero_tmul, zero_lie, tmul_zero, sub_zero]
  rw [Submodule.Quotient.mk_eq_zero, h0, Submodule.mem_bot]

variable [LieModule k P.lieAlgebra V] [AddCommGroup W] [Module k W] [LieRingModule h W]
  [LieModule k h W] (hAd : ∀ x : h, ∃ U : Submodule k h, x ∈ U ∧ FiniteDimensional k U ∧
    ∀ κ, U ≤ U.comap (P.Ad κ : Module.End k h)) (G : P.KModule V)

/-- The group acts on `ind V` diagonally: `κ (u ⊗ v) = Ad(κ) u ⊗ κ v`, where `Ad(κ)` is extended
from `h` to `U(h)` as a homomorphism of algebras. -/
theorem induction_rep_mk_tmul (κ : K) (x : h) (u : UniversalEnvelopingAlgebra k h) (v : V) :
    (G.induction hAd).rep κ
        (Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι k x * u) ⊗ₜ[k] v) : P.Induction V) =
      Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι k ((P.Ad κ : Module.End k h) x) *
        P.envelopingAd κ u) ⊗ₜ[k] G.rep κ v) := by
  change Submodule.Quotient.mk (P.envelopingAd κ (UniversalEnvelopingAlgebra.ι k x * u) ⊗ₜ[k]
    G.rep κ v) = _
  rw [map_mul, LieAlgebra.HarishChandraPair.envelopingAd_ι]
  rfl

/-- The map `v ↦ 1 ⊗ v` is a morphism `V → Oblv(ind V)` of `Rep(K)`. -/
theorem isHom_induction_unit : G.IsHom (G.induction hAd).oblv
    (HarishChandraInduction.unit k P.lieAlgebra.incl) :=
  ⟨HarishChandraInduction.unit_lie k P.lieAlgebra.incl, HarishChandraInduction.unit_rep
    (HarishChandraPair.incl P P.lieAlgebra le_rfl P.Ad_mem) G⟩

/-- `ind` is left adjoint to `Oblv`: every morphism `V → Oblv(N)` of `Rep(K)` extends to exactly one
morphism `ind V → N` of `h-mod^K`. -/
theorem existsUnique_isHom_induction (N : P.GKModule W) (g : V →ₗ[k] W) (hg : G.IsHom N.oblv g) :
    ∃! φ : P.Induction V →ₗ[k] W, (G.induction hAd).IsHom N φ ∧
      ∀ v, φ (Submodule.Quotient.mk (1 ⊗ₜ[k] v)) = g v := by
  let e := HarishChandraInduction.inductionHomEquiv hAd G N
  refine ⟨(e.symm ⟨g, hg⟩).1, ⟨(e.symm ⟨g, hg⟩).2, fun v => ?_⟩, fun φ hφ => ?_⟩
  · exact LinearMap.congr_fun (congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)) v
  · exact congrArg Subtype.val (e.injective ((e.apply_symm_apply _).trans
      (Subtype.ext (LinearMap.ext fun v => (hφ.2 v).symm))).symm : (⟨φ, hφ.1⟩ : {φ // _}) = _)

variable {h₁ M : Type*} [LieRing h₁] [LieAlgebra k h₁] {P₁ : HarishChandraPair k h₁ K}
  [AddCommGroup M] [Module k M] [LieRingModule h₁ M] [LieModule k h₁ M]

/-- The same for the induction along a morphism of Harish-Chandra pairs. -/
theorem existsUnique_isHom_inducedGKModule (φ : P₁.Hom P) (G : P₁.GKModule M) (N : P.GKModule W)
    (g : M →ₗ[k] W) (hg : ∀ y m, g ⁅y, m⁆ = ⁅φ.toLieHom y, g m⁆)
    (hK : ∀ κ m, g (G.rep κ m) = N.rep κ (g m)) :
    ∃! f : Induced k φ.toLieHom M →ₗ[k] W, (φ.inducedGKModule hAd G).IsHom N f ∧
      ∀ m, f (Submodule.Quotient.mk (1 ⊗ₜ[k] m)) = g m := by
  let e := HarishChandraInduction.inducedHomEquiv φ hAd G N
  refine ⟨(e.symm ⟨g, hg, hK⟩).1, ⟨(e.symm ⟨g, hg, hK⟩).2, fun m => ?_⟩, fun f hf => ?_⟩
  · exact LinearMap.congr_fun (congrArg Subtype.val (e.apply_symm_apply ⟨g, hg, hK⟩)) m
  · exact congrArg Subtype.val (e.injective ((e.apply_symm_apply _).trans
      (Subtype.ext (LinearMap.ext fun m => (hf.2 m).symm))).symm : (⟨f, hf.1⟩ : {f // _}) = _)

end Induction

noncomputable section Examples

open PowerSeries

/-- The ideals `h_i` decrease strictly, and the action of `K` is not trivial: the constant `2` lies
in `K_0`, but not in `K_1`, and `Ad 2 ≠ 1`. -/
theorem arcDatum_nondegenerate :
    StrictAnti (arcDatum ℚ).profinite.ideal ∧ ∃ κ ∈ (arcDatum ℚ).subgroup 0,
      κ ∉ (arcDatum ℚ).subgroup 1 ∧ (arcDatum ℚ).pair.Ad κ ≠ 1 := by
  let two : ℚ⟦X⟧ˣ := Units.map (algebraMap ℚ ℚ⟦X⟧).toMonoidHom (Units.mk0 2 two_ne_zero)
  have h2 : coeff 0 (two : ℚ⟦X⟧) = 2 := coeff_zero_C 2
  refine ⟨strictAnti_nat_of_succ_lt fun n => lt_of_le_of_ne ((arcStructure ℚ).antitone n.le_succ)
    fun h => ?_, two, one_dvd _, fun h => ?_, fun h => ?_⟩
  · let x : AffineLie ℚ⟦X⟧ := (X ^ n, 0)
    have hx : x ∈ arcIdeal ℚ n := ⟨dvd_rfl, dvd_zero _⟩
    have h1 := (mem_arcIdeal.1 ((show arcIdeal ℚ (n + 1) = arcIdeal ℚ n from h) ▸ hx)
      n n.lt_succ_self).1
    exact one_ne_zero ((coeff_X_pow_self n).symm.trans h1)
  · have h1 := RegularFunctions.coeff_eq_of_mem_congruenceSubgroup zero_lt_one h
    rw [h2, coeff_zero_one] at h1
    exact absurd h1 (by norm_num)
  · let x : AffineLie ℚ⟦X⟧ := (0, 1)
    have h1 := congrArg Prod.snd (LinearMap.congr_fun (congrArg Units.val h) x)
    have h3 : (two : ℚ⟦X⟧) * 1 = 1 := h1
    rw [mul_one] at h3
    rw [h3, coeff_zero_one] at h2
    exact absurd h2 (by norm_num)

/-- The column vectors over the `2`-jets `O/t²`, an object of `Fil h-mod^K` for the affine
transformations of `O = ℚ⟦t⟧` and `K = 𝔾ₘ(O)`. -/
def jetModule : (arcDatum ℚ).FilteredModule (AffineModule (ℚ⟦X⟧ ⧸ Ideal.span {(X ^ 2 : ℚ⟦X⟧)})) :=
  columnModule ℚ _ fun v => ⟨2, by
    induction v using Submodule.Quotient.induction_on with | _ w => ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩

/-- The same module as an object of `Fil C^{K₀}` for `K₀ = 1 + t O`. -/
def jetRestricted : (arcDatum ℚ).RestrictedFilteredModule
    (AffineModule (ℚ⟦X⟧ ⧸ Ideal.span {(X ^ 2 : ℚ⟦X⟧)})) (RegularFunctions.congruenceSubgroup 1) :=
  restrictedOfFiltered _ jetModule _

/-- On this module `K` cannot act trivially, as its Lie algebra acts by the derivative and
`(1, 0) ∈ 𝔨` does not act by zero. -/
theorem not_exists_trivial_rep : ¬ ∃ R : (arcDatum ℚ).RestrictedFilteredModule
    (AffineModule (ℚ⟦X⟧ ⧸ Ideal.span {(X ^ 2 : ℚ⟦X⟧)})) ⊤, ∀ κ v, R.rep κ v = v := by
  rintro ⟨R, hR⟩
  have h := congrArg Prod.fst (restricted_lie_eq_zero R.toRestrictedModule hR
    ((1, 0) : ℚ⟦X⟧ × ℚ⟦X⟧) (by rw [HarishChandraPair.lieAlgebra_ofSubgroup_top]; rfl)
    ((Submodule.Quotient.mk 1, 0) : (ℚ⟦X⟧ ⧸ Ideal.span {(X ^ 2 : ℚ⟦X⟧)}) × _))
  change (1 : ℚ⟦X⟧) • Submodule.Quotient.mk 1 + (0 : ℚ⟦X⟧) • 0 = 0 at h
  rw [one_smul, zero_smul, add_zero, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
    X_pow_dvd_iff] at h
  exact one_ne_zero (coeff_zero_one.symm.trans (h 0 two_pos))

/-- The pairs `(a, b)` with `b` divisible by `t`. -/
def congruenceSubalgebra : LieSubalgebra ℚ (AffineLie ℚ⟦X⟧) where
  carrier := {x | X ∣ x.2}
  add_mem' := dvd_add
  zero_mem' := dvd_zero _
  smul_mem' c _ hx := dvd_smul_of_dvd c hx
  lie_mem' hx hy := dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

/-- The inclusion of the affine transformations `x ↦ u x + c` with `c` divisible by `t` is a
morphism of Harish-Chandra pairs for the group `𝔾ₘ(O)`. -/
def congruenceIncl : (HarishChandraPair.ofSubalgebra (affineArcPair ℚ)
    congruenceSubalgebra (fun _ hx => Dvd.intro 0 ((mul_zero X).trans (Eq.symm hx)))
    fun _ _ hx => dvd_mul_of_dvd_right hx _).Hom (affineArcPair ℚ) :=
  HarishChandraPair.incl _ _ _ _

end Examples

end ProfiniteHarishChandraSanity
