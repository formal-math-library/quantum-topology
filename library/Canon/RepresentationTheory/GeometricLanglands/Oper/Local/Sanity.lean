import Canon.RepresentationTheory.GeometricLanglands.Oper.Local
import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

noncomputable section

namespace OperLocalSanity

open scoped TensorProduct

section TopModule

variable (A V : Type*) [CommRing A] [TopologicalSpace A] [AddCommGroup V] [Module A V]
  [TopologicalSpace V]

/-- Characterisation (§19.1): a discrete `A`-module is a topological `A`-module iff `A` acts
through a discrete quotient `A / I`, `I` open.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem isCompleteTopModule_iff_of_discrete [DiscreteTopology V] :
    IsCompleteTopModule A V ↔ ∃ I : Ideal A, IsOpen (I : Set A) ∧ ∀ a ∈ I, ∀ v : V, a • v = 0 := by
  constructor
  · intro h
    obtain ⟨I, hI, hle⟩ := h.exists_ideal_smul_le ⊥ (isOpen_discrete _)
    exact ⟨I, hI, fun a ha v =>
      (Submodule.mem_bot A).1 (hle (Submodule.smul_mem_smul ha Submodule.mem_top))⟩
  · rintro ⟨I, hI, h0⟩
    refine ⟨inferInstance, inferInstance,
      fun U _ => ⟨I, hI, Submodule.smul_le.2 fun a ha v _ => ?_⟩,
      fun v hv => (Submodule.mem_bot A).1 (hv ⊥ (isOpen_discrete _)), fun x hx => ?_⟩
    · rw [h0 a ha v]; exact U.zero_mem
    · obtain ⟨v, hv⟩ := (⊥ : Submodule A V).mkQ_surjective (x ⟨⊥, isOpen_discrete _⟩)
      exact ⟨v, fun U => by rw [← hx ⟨⊥, isOpen_discrete _⟩ U bot_le, ← hv]; rfl⟩

/-- `ℤ` with the indiscrete topology. -/
def IndiscreteInt : Type := ℤ

instance : CommRing IndiscreteInt := inferInstanceAs (CommRing ℤ)

instance : Nontrivial IndiscreteInt := inferInstanceAs (Nontrivial ℤ)

instance : TopologicalSpace IndiscreteInt := ⊤

/-- Non-instance: `ℤ` with the indiscrete topology is not a topological `ℤ`-module; its only open
submodule is `ℤ`, so it is not separated.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem not_isCompleteTopModule_indiscrete : ¬ IsCompleteTopModule ℤ IndiscreteInt := by
  intro h
  refine one_ne_zero (h.separated 1 fun U hU => ?_)
  rcases (TopologicalSpace.isOpen_top_iff _).1 hU with hU | hU
  · have h0 := U.zero_mem
    rw [← SetLike.mem_coe, hU] at h0
    exact ((Set.mem_empty_iff_false _).1 h0).elim
  · rw [← SetLike.mem_coe, hU]; exact Set.mem_univ _

omit [TopologicalSpace A] in
/-- Characterisation 3 (injectivity): for discrete `V` (`0` open) a point of
`f*(V) = lim_{U,J} (B ⧸ J) ⊗_A V/U` is determined by its components `(B ⧸ J) ⊗_A V` at the pairs
`(0, J)`.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem completedBaseChange_eq_zero [DiscreteTopology V] (B : Type*) [CommRing B] [Algebra A B]
    [TopologicalSpace B] {x : ∀ i : {U : Submodule A V // IsOpen (U : Set V)} ×
      {J : Ideal B // IsOpen (J : Set B)}, (B ⧸ i.2.1) ⊗[A] (V ⧸ i.1.1)}
    (hx : x ∈ Module.completedBaseChange A V B)
    (h0 : ∀ J : {J : Ideal B // IsOpen (J : Set B)}, x (⟨⊥, isOpen_discrete _⟩, J) = 0) :
    x = 0 := by
  funext i
  rw [Pi.zero_apply, ← hx (⟨⊥, isOpen_discrete _⟩, i.2) i bot_le le_rfl, h0, map_zero]

omit [TopologicalSpace A] in
/-- Characterisation 3 (surjectivity): for discrete `V` every compatible family
`(t_J) ∈ lim_J (B ⧸ J) ⊗_A V/0` is the family of components at the pairs `(0, J)` of a point of
`f*(V)`; so `f*(V) = lim_J (B ⧸ J) ⊗_A V`, the `J`-adic completion of `B ⊗_A V`.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem exists_completedBaseChange_eval_bot [DiscreteTopology V] (B : Type*) [CommRing B]
    [Algebra A B] [TopologicalSpace B]
    (t : ∀ J : {J : Ideal B // IsOpen (J : Set B)}, (B ⧸ J.1) ⊗[A] (V ⧸ (⊥ : Submodule A V)))
    (ht : ∀ J J' : {J : Ideal B // IsOpen (J : Set B)}, ∀ h : J.1 ≤ J'.1,
      TensorProduct.AlgebraTensorModule.map (R := A) (A := B)
        (Ideal.Quotient.factorₐ B h).toLinearMap LinearMap.id (t J) = t J') :
    ∃ x ∈ Module.completedBaseChange A V B, ∀ J, x (⟨⊥, isOpen_discrete _⟩, J) = t J := by
  refine ⟨fun i => TensorProduct.AlgebraTensorModule.map (R := A) (A := B) LinearMap.id
    ((⊥ : Submodule A V).mapQ i.1.1 LinearMap.id bot_le) (t i.2), fun i i' hU hJ => ?_,
    fun J => ?_⟩
  · show TensorProduct.AlgebraTensorModule.map _ _
      (TensorProduct.AlgebraTensorModule.map _ _ (t i.2)) =
      TensorProduct.AlgebraTensorModule.map _ _ (t i'.2)
    rw [← ht i.2 i'.2 hJ, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← TensorProduct.AlgebraTensorModule.map_comp, ← TensorProduct.AlgebraTensorModule.map_comp]
    congr 2
    exact Submodule.linearMap_qext _ rfl
  · show TensorProduct.AlgebraTensorModule.map _ _ (t J) = t J
    rw [Submodule.mapQ_id, TensorProduct.AlgebraTensorModule.map_id, LinearMap.id_apply]

omit [TopologicalSpace A] in
/-- Characterisation (functoriality of `f*`): `f*(id_V) = id_{f*(V)}`.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem completedBaseChange_map_id (B : Type*) [CommRing B] [Algebra A B] [TopologicalSpace B] :
    Module.completedBaseChange.map B (LinearMap.id : V →ₗ[A] V) continuous_id = LinearMap.id := by
  refine LinearMap.ext fun x => Subtype.ext <| funext fun i => ?_
  have h := x.2 (⟨i.1.1.comap LinearMap.id, i.1.2.preimage continuous_id⟩, i.2) i
    (fun _ h => h) le_rfl
  rw [Ideal.Quotient.factorₐ_refl, AlgHom.toLinearMap_id] at h
  exact h

end TopModule

section AdicDisc

open PowerSeries

/-- `ℚ⟦t⟧`, to be given its `t`-adic topology. -/
def AdicPowerSeries : Type := ℚ⟦X⟧

instance : CommRing AdicPowerSeries := inferInstanceAs (CommRing ℚ⟦X⟧)

/-- The ideal `(t)` defining the topology. -/
instance : WithIdeal AdicPowerSeries := ⟨Ideal.span {(X : ℚ⟦X⟧)}⟩

/-- The `n`-th basic open ideal `(t)^n`. -/
def basicOpen (n : ℕ) :
    {U : Submodule AdicPowerSeries AdicPowerSeries // IsOpen (U : Set AdicPowerSeries)} :=
  ⟨(WithIdeal.i : Ideal AdicPowerSeries) ^ n, (Ideal.openAddSubgroup _ n).isOpen'⟩

/-- `f ∈ (t)^n` iff the first `n` coefficients of `f` vanish. -/
theorem mem_span_X_pow_iff (n : ℕ) (f : ℚ⟦X⟧) :
    f ∈ (Ideal.span {(X : ℚ⟦X⟧)}) ^ n ↔ ∀ m < n, coeff m f = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact X_pow_dvd_iff

/-- Membership in `(t)^n` is divisibility by `t^n`, i.e. the first `n` coefficients vanish. -/
theorem mem_basicOpen_iff (n : ℕ) (f : AdicPowerSeries) :
    f ∈ (basicOpen n).1 ↔ ∀ m < n, coeff (R := ℚ) m f = 0 :=
  mem_span_X_pow_iff n f

/-- Every open submodule contains some `(t)^n`. -/
theorem exists_basicOpen_le (U : {U : Submodule AdicPowerSeries AdicPowerSeries //
    IsOpen (U : Set AdicPowerSeries)}) : ∃ n, (basicOpen n).1 ≤ U.1 := by
  have hU : (U.1 : Set AdicPowerSeries) ∈ nhds (0 : AdicPowerSeries) :=
    U.2.mem_nhds U.1.zero_mem
  obtain ⟨n, -, hn⟩ :=
    (Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal AdicPowerSeries)).mem_iff.1 hU
  exact ⟨n, hn⟩

/-- Two power series with the same class modulo `(t)^(m+1)` have the same `m`-th coefficient. -/
theorem coeff_eq_of_mk_eq {m : ℕ} {f g : AdicPowerSeries}
    (h : (Submodule.Quotient.mk f : _ ⧸ (basicOpen (m + 1)).1) = Submodule.Quotient.mk g) :
    coeff (R := ℚ) m f = coeff (R := ℚ) m g := by
  rw [Submodule.Quotient.eq, mem_basicOpen_iff] at h
  have := h m (Nat.lt_succ_self m)
  rw [show coeff (R := ℚ) m (f - g) = coeff m f - coeff m g from map_sub _ _ _] at this
  exact sub_eq_zero.1 this

/-- Model: `O = ℚ⟦t⟧` with the `t`-adic topology is a topological `O`-module (Frenkel–Gaitsgory
§19.1: the ring of the formal disc, separated and complete in the topology of its open ideals).
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem isCompleteTopModule_adicPowerSeries :
    IsCompleteTopModule AdicPowerSeries AdicPowerSeries where
  isTopologicalAddGroup := inferInstance
  isLinearTopology := inferInstance
  exists_ideal_smul_le U hU := ⟨U, hU, Submodule.smul_le.2 fun a ha v _ => by
    rw [smul_eq_mul, mul_comm]; exact U.smul_mem v ha⟩
  separated v hv := by
    refine PowerSeries.ext (R := ℚ) fun n => ?_
    exact (mem_basicOpen_iff (n + 1) v).1 (hv _ (basicOpen (n + 1)).2) n (Nat.lt_succ_self n)
  complete x hx := by
    choose y hy using fun n => Submodule.mkQ_surjective _ (x (basicOpen n))
    have hcompat (n m : ℕ) (h : m < n) :
        coeff (R := ℚ) m (y n) = coeff (R := ℚ) m (y (m + 1)) := by
      refine coeff_eq_of_mk_eq ?_
      have hle : (basicOpen n).1 ≤ (basicOpen (m + 1)).1 :=
        Ideal.pow_le_pow_right (Nat.succ_le_of_lt h)
      have := hx (basicOpen n) (basicOpen (m + 1)) hle
      rw [← hy n, ← hy (m + 1)] at this
      exact this
    let v : AdicPowerSeries := PowerSeries.mk fun m => coeff (R := ℚ) m (y (m + 1))
    have hv (n : ℕ) :
        (Submodule.Quotient.mk v : _ ⧸ (basicOpen n).1) = x (basicOpen n) := by
      rw [← hy n, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_basicOpen_iff]
      intro m hm
      rw [show coeff (R := ℚ) m (v - y n) = coeff m v - coeff m (y n) from map_sub _ _ _,
        hcompat n m hm, sub_eq_zero]
      exact coeff_mk _ _
    refine ⟨v, fun U => ?_⟩
    obtain ⟨n, hn⟩ := exists_basicOpen_le U
    rw [← hx (basicOpen n) U hn, ← hv n]
    rfl

end AdicDisc

section PullbackDisc

variable (A V B : Type*) [CommRing A] [AddCommGroup V] [Module A V] [TopologicalSpace V]
  [CommRing B] [Algebra A B] [TopologicalSpace B]

/-- The index pairs `(U, J)`, `U` open in `V`, `J` an open ideal of `B`. -/
abbrev PullbackIdx : Type _ :=
  {U : Submodule A V // IsOpen (U : Set V)} × {J : Ideal B // IsOpen (J : Set B)}

set_option quotPrecheck false in
local notation "Pb" => ↥(Module.completedBaseChange A V B)

/-- The discrete topology on the factors `(B ⧸ J) ⊗_A V/U`. -/
abbrev factorTop (J : Ideal B) (U : Submodule A V) : TopologicalSpace ((B ⧸ J) ⊗[A] (V ⧸ U)) :=
  ⊥

attribute [local instance] factorTop

instance (J : Ideal B) (U : Submodule A V) : DiscreteTopology ((B ⧸ J) ⊗[A] (V ⧸ U)) :=
  ⟨rfl⟩

/-- The topology of `f*(V)` is induced by the inclusion into the product. -/
theorem isInducing_completedBaseChange_val :
    Topology.IsInducing (Subtype.val : Pb → ∀ i : PullbackIdx A V B,
      (B ⧸ i.2.1) ⊗[A] (V ⧸ i.1.1)) :=
  ⟨rfl⟩

/-- The submodule of the families in `f*(V)` vanishing at the pairs in `S` (on the
additive-group path of `f*(V)`, the one `IsCompleteTopModule` uses). -/
def pullbackKer (S : Finset (PullbackIdx A V B)) :
    @Submodule B Pb _ AddCommGroup.toAddCommMonoid _ where
  carrier := {x | ∀ i ∈ S, x.1 i = 0}
  add_mem' {x y} hx hy i hi := by
    show x.1 i + y.1 i = 0
    rw [hx i hi, hy i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c x hx i hi := by
    show c • x.1 i = 0
    rw [hx i hi, smul_zero]

/-- `pullbackKer S` is open. -/
theorem isOpen_pullbackKer (S : Finset (PullbackIdx A V B)) :
    IsOpen (pullbackKer A V B S : Set Pb) := by
  rw [(isInducing_completedBaseChange_val A V B).isOpen_iff]
  refine ⟨(S : Set (PullbackIdx A V B)).pi fun _ => {0},
    isOpen_set_pi S.finite_toSet fun _ _ => isOpen_discrete _, ?_⟩
  ext x
  exact ⟨fun hx i hi => hx i hi, fun hx i hi => hx i hi⟩

/-- Every neighbourhood of `0` in `f*(V)` contains some `pullbackKer S`. -/
theorem exists_pullbackKer_subset {s : Set Pb} (hs : s ∈ nhds (0 : Pb)) :
    ∃ S, (pullbackKer A V B S : Set Pb) ⊆ s := by
  rw [(isInducing_completedBaseChange_val A V B).nhds_eq_comap, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, t', ht', hIt⟩ := ht
  refine ⟨I, fun x hx => hts (hIt fun i hi => ?_)⟩
  show x.1 i ∈ t' i
  rw [hx i hi]
  exact mem_of_mem_nhds (ht' i)

/-- The `pullbackKer S` are a basis of neighbourhoods of `0`. -/
theorem hasBasis_nhds_zero_pullbackKer :
    (nhds (0 : Pb)).HasBasis (fun _ : Finset (PullbackIdx A V B) => True)
      fun S => (pullbackKer A V B S : Set Pb) :=
  ⟨fun _ => ⟨fun hs => (exists_pullbackKer_subset A V B hs).imp fun _ h => ⟨trivial, h⟩,
    fun ⟨S, _, h⟩ => Filter.mem_of_superset
      ((isOpen_pullbackKer A V B S).mem_nhds (zero_mem _)) h⟩⟩

omit [TopologicalSpace V] [TopologicalSpace B] in
/-- `J` kills `(B ⧸ J) ⊗_A M`. -/
theorem smul_tensor_eq_zero {M : Type*} [AddCommGroup M] [Module A M] {J : Ideal B} {a : B}
    (ha : a ∈ J) (t : (B ⧸ J) ⊗[A] M) : a • t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact smul_zero a
  | tmul q m =>
    rw [TensorProduct.smul_tmul', Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul, TensorProduct.zero_tmul]
  | add s t hs ht => rw [smul_add, hs, ht, add_zero]

/-- A finite intersection of open ideals is open. -/
theorem isOpen_finsetInf {ι : Type*} (S : Finset ι) (J : ι → Ideal B)
    (hJ : ∀ i, IsOpen (J i : Set B)) : IsOpen ((S.inf J : Ideal B) : Set B) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Submodule.top_coe]; exact isOpen_univ
  | insert i S _ hS => rw [Finset.inf_insert, Submodule.coe_inf]; exact (hJ i).inter hS

/-- Characterisation 2 (§19.1) in general: for any `V` and any `f : A → B`,
`f*(V) = lim_{U,J} (B ⧸ J) ⊗_A V/U` with its inverse-limit topology is a topological `B`-module
(linear, `⊗^!`-continuous, separated and complete).
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem isCompleteTopModule_completedBaseChange :
    IsCompleteTopModule B (Module.completedBaseChange A V B) := by
  have hind := isInducing_completedBaseChange_val A V B
  refine ⟨hind.topologicalAddGroup (Module.completedBaseChange A V B).subtype,
    IsLinearTopology.mk_of_hasBasis B (hasBasis_nhds_zero_pullbackKer A V B),
    fun W hW => ?_, fun v hv => ?_, fun x hx => ?_⟩
  · obtain ⟨S, hS⟩ := exists_pullbackKer_subset A V B (hW.mem_nhds W.zero_mem)
    refine ⟨S.inf fun i => i.2.1, isOpen_finsetInf B S _ fun i => i.2.2,
      Submodule.smul_le.2 fun a ha x _ => hS fun i hi => ?_⟩
    have haJ : a ∈ i.2.1 := Finset.inf_le (f := fun i : PullbackIdx A V B => i.2.1) hi ha
    exact smul_tensor_eq_zero A B haJ (x.1 i)
  · exact Subtype.ext (funext fun i => hv (pullbackKer A V B {i}) (isOpen_pullbackKer A V B {i})
      i (Finset.mem_singleton_self i))
  · choose m hm using fun W => Quot.exists_rep (x W)
    have hm' : ∀ W, Submodule.Quotient.mk (p := W.1) (m W) = x W := hm
    have hsub : ∀ W W', W.1 ≤ W'.1 → m W - m W' ∈ W'.1 := by
      intro W W' h
      have h1 := hx W W' h
      rw [← hm' W, ← hm' W', Submodule.mapQ_apply, LinearMap.id_apply,
        Submodule.Quotient.eq] at h1
      exact h1
    let K (S : Finset (PullbackIdx A V B)) : {W : @Submodule B Pb _ AddCommGroup.toAddCommMonoid _
        // IsOpen (W : Set Pb)} :=
      ⟨pullbackKer A V B S, isOpen_pullbackKer A V B S⟩
    have hK (S : Finset (PullbackIdx A V B)) (i : PullbackIdx A V B) (hi : i ∈ S) :
        (m (K S)).1 i = (m (K {i})).1 i := by
      have h1 := hsub (K S) (K {i}) (fun z hz j hj => hz j (Finset.mem_singleton.1 hj ▸ hi)) i
        (Finset.mem_singleton_self i)
      exact sub_eq_zero.1 h1
    let y : Pb := ⟨fun i => (m (K {i})).1 i, fun i i' hU hJ => by
      show TensorProduct.AlgebraTensorModule.map _ _ ((m (K {i})).1 i) = (m (K {i'})).1 i'
      rw [(m (K {i})).2 i i' hU hJ]
      have hle : (K {i}).1 ≤ (K {i'}).1 := fun z hz j hj => by
        show z.1 j = 0
        rw [Finset.mem_singleton.1 hj, ← z.2 i i' hU hJ, hz i (Finset.mem_singleton_self i),
          map_zero]
      exact sub_eq_zero.1 (hsub (K {i}) (K {i'}) hle i' (Finset.mem_singleton_self i'))⟩
    refine ⟨y, fun W => ?_⟩
    obtain ⟨S, hS⟩ := exists_pullbackKer_subset A V B (W.2.mem_nhds W.1.zero_mem)
    have h1 : m (K S) - m W ∈ W.1 := hsub (K S) W fun z hz => hS hz
    have h2 : y - m (K S) ∈ W.1 := hS fun i hi => by
      show (m (K {i})).1 i - (m (K S)).1 i = 0
      rw [hK S i hi, sub_self]
    rw [← hm' W, Submodule.Quotient.eq]
    rw [← sub_add_sub_cancel y (m (K S)) (m W)]
    exact add_mem h2 h1

/-- Characterisation 2 (§19.1) in the source's own case: along `ℤ → ℚ⟦t⟧`, `ℚ⟦t⟧` with its
`t`-adic topology, `f*(ℤ)` with its inverse-limit topology is a topological `ℚ⟦t⟧`-module (the
topology of `ℚ⟦t⟧` enters: were `f*(ℤ)` discrete, no open ideal would kill its open
submodule `0`).
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem isCompleteTopModule_completedBaseChange_int :
    IsCompleteTopModule AdicPowerSeries (Module.completedBaseChange ℤ ℤ AdicPowerSeries) :=
  isCompleteTopModule_completedBaseChange ℤ ℤ AdicPowerSeries

/-- `⊕_ℕ ℤ`, to be given the discrete topology. -/
def DSum : Type := ℕ →₀ ℤ

instance : AddCommGroup DSum := inferInstanceAs (AddCommGroup (ℕ →₀ ℤ))

instance : Module ℤ DSum := inferInstanceAs (Module ℤ (ℕ →₀ ℤ))

instance : TopologicalSpace DSum := ⊥

instance : DiscreteTopology DSum := ⟨rfl⟩

/-- Characterisation 2 (§19.1) at a `V` whose quotients are not finitely presented: `⊕_ℕ ℤ`
(discrete) is a topological `ℤ`-module, and its pullback along `ℤ → ℚ⟦t⟧`, `ℚ⟦t⟧` with its
`t`-adic topology, is a topological `ℚ⟦t⟧`-module (false for `lim_U (B ⊗_A V/U) = ⊕_ℕ ℚ⟦t⟧`,
in which the Cauchy family `Σ_{i<n} tⁱ eᵢ` has no limit).
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem isCompleteTopModule_completedBaseChange_dSum :
    IsCompleteTopModule ℤ DSum ∧
      IsCompleteTopModule AdicPowerSeries (Module.completedBaseChange ℤ DSum AdicPowerSeries) :=
  ⟨(isCompleteTopModule_iff_of_discrete ℤ DSum).2
    ⟨⊥, isOpen_discrete _, fun a ha v => by rw [(Submodule.mem_bot ℤ).1 ha, zero_smul]⟩,
    isCompleteTopModule_completedBaseChange ℤ DSum AdicPowerSeries⟩

end PullbackDisc

section PullbackInt

set_option quotPrecheck false in
local notation "Pz" => ↥(Module.completedBaseChange ℤ ℤ AdicPowerSeries)

/-- The open submodule `0` of the discrete `ℤ`. -/
def botInt : {U : Submodule ℤ ℤ // IsOpen (U : Set ℤ)} := ⟨⊥, isOpen_discrete _⟩

/-- `(ℚ⟦t⟧ ⧸ J) ⊗_ℤ ℤ/0 ≅ ℚ⟦t⟧ ⧸ J`. -/
def tensorBotEquiv (J : Ideal AdicPowerSeries) :
    (AdicPowerSeries ⧸ J) ⊗[ℤ] (ℤ ⧸ (⊥ : Submodule ℤ ℤ)) ≃ₗ[AdicPowerSeries]
      AdicPowerSeries ⧸ J :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
    (Submodule.quotEquivOfEqBot ⊥ rfl) ≪≫ₗ TensorProduct.AlgebraTensorModule.rid ℤ _ _

/-- `tensorBotEquiv` on pure tensors. -/
theorem tensorBotEquiv_tmul (J : Ideal AdicPowerSeries) (q : AdicPowerSeries ⧸ J) (n : ℤ) :
    tensorBotEquiv J (q ⊗ₜ Submodule.Quotient.mk n) = n • q := by
  simp [tensorBotEquiv]
  rfl

/-- The map `ℚ⟦t⟧ → f*(ℤ)`, `b ↦ (b ⊗ 1)_{U,J}`. -/
def toCompletedBaseChangeInt : AdicPowerSeries →ₗ[AdicPowerSeries] Pz where
  toFun b := ⟨fun i => Ideal.Quotient.mk i.2.1 b ⊗ₜ Submodule.Quotient.mk 1,
    fun i i' hU hJ => by simp⟩
  map_add' b c := Subtype.ext <| funext fun i => by
    show Ideal.Quotient.mk i.2.1 (b + c) ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1) =
      Ideal.Quotient.mk i.2.1 b ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1) +
        Ideal.Quotient.mk i.2.1 c ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1)
    rw [map_add, TensorProduct.add_tmul]
  map_smul' c b := Subtype.ext <| funext fun i => by
    show Ideal.Quotient.mk i.2.1 (c * b) ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1) =
      c • (Ideal.Quotient.mk i.2.1 b ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1))
    rw [TensorProduct.smul_tmul', map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- The component of `b ↦ (b ⊗ 1)` at `(0, J)` is `b mod J`. -/
theorem tensorBotEquiv_toCompletedBaseChangeInt (J : Ideal AdicPowerSeries)
    (hJ : IsOpen (J : Set AdicPowerSeries)) (b : AdicPowerSeries) :
    tensorBotEquiv J ((toCompletedBaseChangeInt b).1 (botInt, ⟨J, hJ⟩)) =
      Ideal.Quotient.mk J b := by
  show tensorBotEquiv J (Ideal.Quotient.mk J b ⊗ₜ Submodule.Quotient.mk 1) = _
  rw [tensorBotEquiv_tmul, one_smul]

/-- `tensorBotEquiv` intertwines the transition maps with `B ⧸ J → B ⧸ J'`. -/
theorem tensorBotEquiv_map {J J' : Ideal AdicPowerSeries} (h : J ≤ J')
    (t : (AdicPowerSeries ⧸ J) ⊗[ℤ] (ℤ ⧸ (⊥ : Submodule ℤ ℤ))) :
    tensorBotEquiv J' (TensorProduct.AlgebraTensorModule.map (R := ℤ) (A := AdicPowerSeries)
      (Ideal.Quotient.factorₐ AdicPowerSeries h).toLinearMap
      ((⊥ : Submodule ℤ ℤ).mapQ ⊥ LinearMap.id le_rfl) t) =
      Ideal.Quotient.factor h (tensorBotEquiv J t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul q m =>
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [TensorProduct.AlgebraTensorModule.map_tmul, Submodule.mapQ_apply, LinearMap.id_apply,
      tensorBotEquiv_tmul, tensorBotEquiv_tmul, map_zsmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The components of a point of `f*(ℤ)` at the pairs `(0, J)` are compatible. -/
theorem tensorBotEquiv_compat (x : Pz)
    (J J' : {J : Ideal AdicPowerSeries // IsOpen (J : Set AdicPowerSeries)}) (h : J.1 ≤ J'.1) :
    tensorBotEquiv J'.1 (x.1 (botInt, J')) =
      Ideal.Quotient.factor h (tensorBotEquiv J.1 (x.1 (botInt, J))) := by
  rw [← x.2 (botInt, J) (botInt, J') le_rfl h]
  exact tensorBotEquiv_map h _

/-- `b ↦ (b ⊗ 1)` is a bijection `ℚ⟦t⟧ → f*(ℤ)` (injective as `ℚ⟦t⟧` is separated,
surjective as it is complete, through characterisation 3). -/
theorem toCompletedBaseChangeInt_bijective : Function.Bijective toCompletedBaseChangeInt := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun p => ?_⟩
  · refine isCompleteTopModule_adicPowerSeries.separated b fun U hU => ?_
    have := tensorBotEquiv_toCompletedBaseChangeInt U hU b
    rw [hb] at this
    exact (Ideal.Quotient.eq_zero_iff_mem).1 (this.symm.trans (map_zero _))
  · obtain ⟨v, hv⟩ := isCompleteTopModule_adicPowerSeries.complete
      (fun U => tensorBotEquiv U.1 (p.1 (botInt, U))) fun U U' h => by
        rw [tensorBotEquiv_compat p U U' h]
        generalize tensorBotEquiv U.1 (p.1 (botInt, U)) = q
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        rfl
    refine ⟨v, Subtype.ext ?_⟩
    rw [← sub_eq_zero]
    refine completedBaseChange_eq_zero ℤ ℤ AdicPowerSeries
      (sub_mem (toCompletedBaseChangeInt v).2 p.2) fun J => ?_
    refine (tensorBotEquiv J.1).injective ?_
    rw [Pi.sub_apply, map_sub, map_zero, sub_eq_zero]
    exact (tensorBotEquiv_toCompletedBaseChangeInt J.1 J.2 v).trans (hv J)

/-- Test (ii) (§19.1): for `f : k → k⟦t⟧` and `V = k`, `f*(V) = k⟦t⟧` with its `t`-adic
topology; here along `ℤ → ℚ⟦t⟧` with `V = ℤ` discrete: `f*(ℤ) ≅ ℚ⟦t⟧` as `ℚ⟦t⟧`-modules by a
homeomorphism, the inverse-limit topology of `f*(ℤ)` corresponding to the `t`-adic one.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
theorem exists_completedBaseChange_int_linearEquiv :
    ∃ e : Module.completedBaseChange ℤ ℤ AdicPowerSeries ≃ₗ[AdicPowerSeries] AdicPowerSeries,
      IsHomeomorph e := by
  have hG := isCompleteTopModule_completedBaseChange_int.isTopologicalAddGroup
  have : ContinuousAdd Pz := ⟨hG.toContinuousAdd.continuous_add⟩
  let f := LinearEquiv.ofBijective _ toCompletedBaseChangeInt_bijective
  have hf (p : Pz) : toCompletedBaseChangeInt (f.symm p) = p := f.apply_symm_apply p
  refine ⟨f.symm, isHomeomorph_iff_exists_inverse.2 ⟨?_, toCompletedBaseChangeInt, hf,
    f.symm_apply_apply, ?_⟩⟩
  · refine continuous_of_tendsto_nhds_zero f.symm <|
      ((hasBasis_nhds_zero_pullbackKer ℤ ℤ AdicPowerSeries).tendsto_iff
        (Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal AdicPowerSeries))).2 fun n _ => ?_
    refine ⟨{(botInt, basicOpen n)}, trivial, fun p hp => ?_⟩
    have h0 : p.1 (botInt, basicOpen n) = 0 := hp _ (Finset.mem_singleton_self _)
    have h1 := tensorBotEquiv_toCompletedBaseChangeInt _ (basicOpen n).2 (f.symm p)
    rw [hf p] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))
  · refine continuous_of_tendsto_nhds_zero toCompletedBaseChangeInt <|
      ((Ideal.hasBasis_nhds_zero_adic (WithIdeal.i : Ideal AdicPowerSeries)).tendsto_iff
        (hasBasis_nhds_zero_pullbackKer ℤ ℤ AdicPowerSeries)).2 fun S _ => ?_
    obtain ⟨n, hn⟩ := exists_basicOpen_le
      ⟨S.inf fun i => i.2.1, isOpen_finsetInf AdicPowerSeries S _ fun i => i.2.2⟩
    refine ⟨n, trivial, fun b hb i hi => ?_⟩
    have hbi : b ∈ i.2.1 :=
      Finset.inf_le (f := fun i : PullbackIdx ℤ ℤ AdicPowerSeries => i.2.1) hi (hn hb)
    show Ideal.Quotient.mk i.2.1 b ⊗ₜ[ℤ] (Submodule.Quotient.mk 1 : ℤ ⧸ i.1.1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hbi, TensorProduct.zero_tmul]

end PullbackInt

section Disc

open scoped PowerSeries Polynomial

variable (k : Type*) [Field k]

/-- `dt ≠ 0` in `Ω = Ω̂_{k⟦t⟧/k}` (`dt ↦ 1` under `Ω → k⟦t⟧ / (t)`, `f dt ↦ f(0)`).
Catalogue: rt-def-topological-module-differentials-disc. -/
theorem d_X_ne_zero : CompletedKaehlerDifferential.d k k⟦X⟧ PowerSeries.X ≠ 0 := by
  intro h
  have h1 := congrArg (AdicCompletion.eval (IsLocalRing.maximalIdeal k⟦X⟧) Ω[k⟦X⟧⁄k] 1) h
  rw [CompletedKaehlerDifferential.d, AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, pow_one] at h1
  have hle : IsLocalRing.maximalIdeal k⟦X⟧ • (⊤ : Submodule k⟦X⟧ Ω[k⟦X⟧⁄k]) ≤
      Submodule.comap (PowerSeries.derivative k).liftKaehlerDifferential
        (IsLocalRing.maximalIdeal k⟦X⟧) :=
    Submodule.smul_le.2 fun r hr n _ => by
      rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
  have h2 := hle h1
  rw [Submodule.mem_comap, Derivation.liftKaehlerDifferential_comp_D,
    PowerSeries.derivative_X] at h2
  exact (IsLocalRing.maximalIdeal.isMaximal k⟦X⟧).ne_top ((Ideal.eq_top_iff_one _).2 h2)

/-- Characterisation: `d : O → Ω` is a derivation, `d(fg) = f dg + g df` (so `Ω` records
differentials, not functions).
Catalogue: rt-def-topological-module-differentials-disc. -/
theorem d_mul (f g : k⟦X⟧) : CompletedKaehlerDifferential.d k k⟦X⟧ (f * g) =
    f • CompletedKaehlerDifferential.d k k⟦X⟧ g + g • CompletedKaehlerDifferential.d k k⟦X⟧ f := by
  simp only [CompletedKaehlerDifferential.d, Derivation.leibniz, map_add, map_smul]

/-- `θ = d − (d/dt)(·) dt : k⟦t⟧ → Ω_{k⟦t⟧/k}`, a derivation. -/
def thetaDer : Derivation k k⟦X⟧ Ω[k⟦X⟧⁄k] :=
  KaehlerDifferential.D k k⟦X⟧ - (LinearMap.toSpanSingleton k⟦X⟧ _
    (KaehlerDifferential.D k k⟦X⟧ PowerSeries.X)).compDer (PowerSeries.derivative k)

/-- `θ f = df − f' dt`. -/
theorem thetaDer_apply (f : k⟦X⟧) : thetaDer k f = KaehlerDifferential.D k k⟦X⟧ f -
    PowerSeries.derivative k f • KaehlerDifferential.D k k⟦X⟧ PowerSeries.X :=
  rfl

/-- `θ` kills the polynomials (it kills `t`). -/
theorem thetaDer_coe (p : k[X]) : thetaDer k (p : k⟦X⟧) = 0 := by
  have hp : (p : k⟦X⟧) = Polynomial.aeval PowerSeries.X p := by
    rw [Polynomial.aeval_def, ← Polynomial.eval₂_C_X_eq_coe]
    rfl
  rw [hp, Derivation.map_aeval, thetaDer_apply, PowerSeries.derivative_X, one_smul, sub_self,
    smul_zero]

/-- Test (the source's `Ω = k⟦t⟧ dt`): `d f = f' dt` in `Ω̂_{k⟦t⟧/k}` (false in the bare
`Ω_{k⟦t⟧/k}` in characteristic `0`).
Catalogue: rt-def-topological-module-differentials-disc. -/
theorem d_eq_derivative_smul_d_X (f : k⟦X⟧) :
    CompletedKaehlerDifferential.d k k⟦X⟧ f =
      PowerSeries.derivative k f • CompletedKaehlerDifferential.d k k⟦X⟧ PowerSeries.X := by
  rw [CompletedKaehlerDifferential.d, CompletedKaehlerDifferential.d, ← map_smul, ← sub_eq_zero,
    ← map_sub, ← thetaDer_apply]
  refine AdicCompletion.ext fun n => ?_
  simp only [AdicCompletion.of_apply, AdicCompletion.val_zero, Pi.zero_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ : PowerSeries.X ^ n ∣ f - (PowerSeries.trunc n f : k⟦X⟧) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
  rw [sub_eq_iff_eq_add'] at hg
  rw [hg, map_add, thetaDer_coe, zero_add, Derivation.leibniz, Derivation.leibniz_pow,
    ← Polynomial.coe_X, thetaDer_coe, smul_zero, smul_zero, smul_zero, add_zero]
  refine Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ n) Submodule.mem_top
  rw [PowerSeries.maximalIdeal_eq_span_X, Polynomial.coe_X]
  exact Ideal.mem_span_singleton_self _

/-- Degenerate disc: for `O = k`, `Ω̂_{k/k} = 0`.
Catalogue: rt-def-topological-module-differentials-disc. -/
theorem subsingleton_completedKaehlerDifferential_self :
    Subsingleton (CompletedKaehlerDifferential k k) := by
  have : Subsingleton Ω[k⁄k] := KaehlerDifferential.subsingleton_of_surjective k k
    fun x => ⟨x, rfl⟩
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  have : Subsingleton (Ω[k⁄k] ⧸ (IsLocalRing.maximalIdeal k ^ n • ⊤ : Submodule k Ω[k⁄k])) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact Subsingleton.elim _ _

/-- `Ω` is complete: `Ω̂_{k⟦t⟧/k}` is `𝔪`-adically complete (the bare `Ω_{k⟦t⟧/k}` is not).
Catalogue: rt-def-topological-module-differentials-disc. -/
theorem isAdicComplete_completedKaehlerDifferential :
    IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) (CompletedKaehlerDifferential k k⟦X⟧) :=
  AdicCompletion.isAdicComplete
    (by rw [PowerSeries.maximalIdeal_eq_span_X]; exact ⟨{PowerSeries.X},
      by simp only [Finset.coe_singleton]⟩)

end Disc

section Symbol

section General

variable {R A Λ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]
  {ι : A →ₐ[R] Λ} {Λ₁ : Submodule R Λ}
  (hc : ∀ v ∈ Λ₁, ∀ a : A, ι a * v - v * ι a ∈ LinearMap.range ι.toLinearMap)

/-- `[v, a]` lifted to `Λ` is the commutator `v ι(a) − ι(a) v`. -/
theorem kerLiftAlg_commutatorDerivation (v : Λ₁) (x : A ⧸ RingHom.ker ι) :
    Ideal.kerLiftAlg ι (Algebra.commutatorDerivation hc v x) =
      v * Ideal.kerLiftAlg ι x - Ideal.kerLiftAlg ι x * v := by
  show Ideal.kerLiftAlg ι (Function.invFun (Ideal.kerLiftAlg ι)
    (v * Ideal.kerLiftAlg ι x - Ideal.kerLiftAlg ι x * v)) = _
  refine Function.invFun_eq ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := hc v v.2 a
  refine ⟨Ideal.Quotient.mk _ (-b), ?_⟩
  rw [AlgHom.toLinearMap_apply] at hb
  rw [Ideal.kerLiftAlg_mk, Ideal.kerLiftAlg_mk, map_neg, hb, neg_sub]

/-- Characterisation (the defining formula): `σ([v])(da) = [v, a]`, lifted to `O_{X_0}`.
Catalogue: rt-def-symbol-map-2. -/
theorem firstOrderSymbol_mk_D (v : Λ₁) (x : A ⧸ RingHom.ker ι) :
    Algebra.firstOrderSymbol hc (Submodule.Quotient.mk v)
      (KaehlerDifferential.D R (A ⧸ RingHom.ker ι) x) = Algebra.commutatorDerivation hc v x :=
  Derivation.liftKaehlerDifferential_comp_D (Algebra.commutatorDerivation hc v) x

end General

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- `ι a` acts on `O_X` as `x ↦ a x`. -/
theorem lmul_apply' (a x : A) : Algebra.lmul k A a x = a * x :=
  rfl

/-- `Λ_1 = D_X^{≤ 1}`, the operators of order `≤ 1`, inside `Λ = End_k(O_X) ⊇ D_X` (the
symbol only sees `Λ_0 ⊆ Λ_1`). -/
abbrev orderLEOne : Submodule k (Module.End k A) :=
  (Algebra.diffOpOrderLT (AlgHom.id k A) 2).restrictScalars k

/-- Condition 2.1.4 in degree one for `D_X`: `[ι a, v] = ι c` with `c = a v(1) − v(a)`. -/
theorem lmul_commutator_mem : ∀ v ∈ orderLEOne k A, ∀ a : A,
    Algebra.lmul k A a * v - v * Algebra.lmul k A a ∈
      LinearMap.range (Algebra.lmul k A).toLinearMap := by
  intro v hv a
  refine ⟨a * v 1 - v a, LinearMap.ext fun x => ?_⟩
  have h2 := (show v ∈ Algebra.diffOpOrderLT (AlgHom.id k A) 2 from hv) a x
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at h2
  have h := LinearMap.congr_fun h2 1
  simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_one,
    LinearMap.zero_apply] at h
  simp only [AlgHom.toLinearMap_apply, LinearMap.sub_apply, Module.End.mul_apply, lmul_apply']
  linear_combination h

/-- A vector field has order `≤ 1`. -/
theorem derivation_mem_orderLT_two (ξ : Derivation k A A) :
    (ξ.toLinearMap : Module.End k A) ∈ Algebra.diffOpOrderLT (AlgHom.id k A) 2 := by
  intro a b
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  ext x
  simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul, LinearMap.zero_apply]
  ring

/-- A vector field `ξ` as an element of `D_X^{≤ 1}`. -/
def vectorField (ξ : Derivation k A A) : orderLEOne k A :=
  ⟨ξ.toLinearMap, derivation_mem_orderLT_two k A ξ⟩

/-- For `Λ = D_X` (`Λ_1` the operators of order `≤ 1`), the symbol of a vector field
`ξ ∈ Gr_1` is the pairing with `1`-forms, `σ(ξ)(da) = ξ(a)`.
Catalogue: rt-def-symbol-map-2. -/
theorem firstOrderSymbol_vectorField (ξ : Derivation k A A) (a : A) :
    Algebra.firstOrderSymbol (lmul_commutator_mem k A)
      (Submodule.Quotient.mk (vectorField k A ξ))
      (KaehlerDifferential.D k _ (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ (ξ a) := by
  have key : (ξ.toLinearMap : Module.End k A) * Algebra.lmul k A a -
      Algebra.lmul k A a * ξ.toLinearMap = Algebra.lmul k A (ξ a) :=
    LinearMap.ext fun x => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, lmul_apply', Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul]
      ring
  rw [firstOrderSymbol_mk_D]
  apply Ideal.kerLiftAlg_injective (Algebra.lmul k A)
  rw [kerLiftAlg_commutatorDerivation, Ideal.kerLiftAlg_mk, Ideal.kerLiftAlg_mk]
  exact key

/-- Condition 2.1.4 for the commutative `Λ = O_X`. -/
theorem id_commutator_mem : ∀ v ∈ (⊤ : Submodule k A), ∀ a : A,
    AlgHom.id k A a * v - v * AlgHom.id k A a ∈ LinearMap.range (AlgHom.id k A).toLinearMap :=
  fun v _ a => by rw [mul_comm, sub_self]; exact zero_mem _

/-- Degenerate: for the commutative ring `Λ = O_X` (all of `Λ` in `Λ_1`) the symbol vanishes.
Catalogue: rt-def-symbol-map-2. -/
theorem firstOrderSymbol_comm : Algebra.firstOrderSymbol (id_commutator_mem k A) = 0 := by
  refine LinearMap.ext fun v => Submodule.Quotient.induction_on _ v fun v => ?_
  have h0 : Algebra.commutatorDerivation (id_commutator_mem k A) v = 0 :=
    Derivation.ext fun x => Ideal.kerLiftAlg_injective (AlgHom.id k A) (by
      show Ideal.kerLiftAlg _ (Function.invFun (Ideal.kerLiftAlg (AlgHom.id k A))
        ((v : A) * Ideal.kerLiftAlg _ x - Ideal.kerLiftAlg _ x * v)) = Ideal.kerLiftAlg _ 0
      rw [mul_comm, sub_self, map_zero]
      exact Function.invFun_eq ⟨0, map_zero _⟩)
  simp only [Algebra.firstOrderSymbol, LinearMap.coe_comp, Function.comp_apply,
    Submodule.liftQ_apply, h0, map_zero, LinearMap.zero_apply]

end Symbol

section SturmLiouville

open Polynomial

/-- `A^{-1} ⊗ ω` on `𝔸¹ = Spec ℚ[z]` with `A = O`. -/
abbrev SLTarget : Type := Module.Dual ℚ[X] ℚ[X] ⊗[ℚ[X]] Ω[ℚ[X]⁄ℚ]

/-- The generator `e^∨ ⊗ dz`. -/
def dz : SLTarget := (LinearMap.id : Module.Dual ℚ[X] ℚ[X]) ⊗ₜ KaehlerDifferential.D ℚ ℚ[X] X

/-- `f ↦ f dz`. -/
abbrev toDz : ℚ[X] →ₗ[ℚ] SLTarget := (LinearMap.toSpanSingleton ℚ[X] SLTarget dz).restrictScalars ℚ

/-- `d²/dz²`, `∂ f = f'' e^∨ ⊗ dz`. -/
def secondDeriv : ℚ[X] →ₗ[ℚ] SLTarget := toDz ∘ₗ (derivative ∘ₗ derivative)

/-- `df = f' dz` in `Ω_{ℚ[z]/ℚ}`. -/
theorem kaehlerD_eq (p : ℚ[X]) :
    KaehlerDifferential.D ℚ ℚ[X] p = derivative p • KaehlerDifferential.D ℚ ℚ[X] X := by
  simpa only [aeval_X_left, AlgHom.coe_id, id_eq] using
    (KaehlerDifferential.D ℚ ℚ[X]).map_aeval p X

/-- `[P, r] m = P (r m) − r P(m)`. -/
theorem smulCommutator_apply {M N : Type*} [AddCommMonoid M] [Module ℚ M] [Module ℚ[X] M]
    [IsScalarTower ℚ ℚ[X] M] [AddCommMonoid N] [Module ℚ N] [Module ℚ[X] N]
    [IsScalarTower ℚ ℚ[X] N] (P : M →ₗ[ℚ] N) (r : ℚ[X]) (m : M) :
    P.smulCommutator r m = P (r • m) + (-r) • P m :=
  rfl

/-- Commutators pass through `f ↦ f dz`. -/
theorem smulCommutator_toDz (P : ℚ[X] →ₗ[ℚ] ℚ[X]) (r : ℚ[X]) :
    (toDz ∘ₗ P).smulCommutator r = toDz ∘ₗ P.smulCommutator r := by
  refine LinearMap.ext fun f => ?_
  simp only [smulCommutator_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  module

/-- `[[∂, r], s] f = 2 r' s' f dz`. -/
theorem secondDeriv_comm (r s f : ℚ[X]) : (secondDeriv.smulCommutator r).smulCommutator s f =
    (2 * derivative r * derivative s * f) • dz := by
  rw [secondDeriv, smulCommutator_toDz, smulCommutator_toDz]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.toSpanSingleton_apply, smulCommutator_apply, smul_eq_mul, map_add]
  simp only [derivative_mul, map_add]
  module

/-- `e^∨ ⊗ dz` generates `A^{-1} ⊗ ω`. -/
theorem mem_span_dz (n : SLTarget) : n ∈ Submodule.span ℚ[X] {dz} := by
  induction n using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul φ w =>
    have hφ : φ = φ 1 • LinearMap.id := LinearMap.ext_ring (by
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one])
    rw [hφ, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ _ ?_
    have hw : w ∈ Submodule.span ℚ[X] (Set.range (KaehlerDifferential.D ℚ ℚ[X])) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [kaehlerD_eq, TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton_iff.2 rfl))
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ hx
  | add x y hx hy => exact add_mem hx hy

/-- The concomitant `B(f, g) = f' g − g' f` of `d²/dz²`. -/
def concomitant : ℚ[X] →ₗ[ℚ] ℚ[X] →ₗ[ℚ] ℚ[X] :=
  LinearMap.mk₂ ℚ (fun f g => derivative f * g - derivative g * f)
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun _ _ _ => by simp only [map_add]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])

/-- Model (BD Example 3.1.6, Remark 3.1.7): on the affine chart `𝔸¹ = Spec ℚ[z]` of `ℙ¹`
(`ω^{-1} = O(2)`, `A = O(1)` trivialised), the Sturm–Liouville operator `d²/dz²` with concomitant
`B(f, g) = f' g − g' f`.
Catalogue: rt-def-sturm-liouville-operator. -/
def sturmLiouvilleSecondDeriv : AlgebraicGeometry.SturmLiouvilleOperator ℚ ℚ[X] ℚ[X] :=
  { toLinearMap := secondDeriv
    order_le_two := fun r s t => LinearMap.ext fun f => by
      rw [smulCommutator_apply, secondDeriv_comm, secondDeriv_comm, smul_smul, ← add_smul,
        LinearMap.zero_apply]
      convert zero_smul ℚ[X] dz using 2
      rw [smul_eq_mul]
      ring
    isSelfAdjoint := ⟨concomitant,
      fun b r s => LinearMap.ext fun f => by
        simp only [smulCommutator_apply, LinearMap.flip_apply, concomitant, LinearMap.mk₂_apply,
          smul_eq_mul, derivative_mul, LinearMap.zero_apply]
        ring,
      fun a r s => LinearMap.ext fun f => by
        simp only [smulCommutator_apply, concomitant, LinearMap.mk₂_apply, smul_eq_mul,
          derivative_mul, LinearMap.zero_apply]
        ring,
      fun a b => by
        have hL (f g : ℚ[X]) : dualTensorHom ℚ[X] ℚ[X] Ω[ℚ[X]⁄ℚ] (secondDeriv f) g =
            (derivative (derivative f) * g) • KaehlerDifferential.D ℚ ℚ[X] X := by
          simp only [secondDeriv, dz, LinearMap.coe_comp, Function.comp_apply,
            LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, map_smul,
            LinearMap.smul_apply, dualTensorHom_apply, LinearMap.id_apply, smul_smul]
        rw [hL, hL, ← sub_smul, concomitant, LinearMap.mk₂_apply,
          kaehlerD_eq (derivative a * b - derivative b * a)]
        congr 1
        simp only [map_sub, derivative_mul]
        ring⟩
    symbol_span := by
      refine eq_top_iff.2 fun n _ => Submodule.span_mono ?_ (mem_span_dz n)
      refine Set.singleton_subset_iff.2 ⟨X, X, C (1 / 2), ?_⟩
      rw [secondDeriv_comm, derivative_X, mul_one, mul_one, ← map_ofNat C 2, ← C_mul]
      norm_num }

/-- Test (BD Remark 3.1.7): on the affine chart of `ℙ¹` (`ω^{-1} = O(2)`, `A = O(1)`
trivialised), `d²/dz²` is a Sturm–Liouville operator.
Catalogue: rt-def-sturm-liouville-operator. -/
theorem exists_sturmLiouville_secondDeriv :
    ∃ L : AlgebraicGeometry.SturmLiouvilleOperator ℚ ℚ[X] ℚ[X], L.toLinearMap = secondDeriv :=
  ⟨sturmLiouvilleSecondDeriv, rfl⟩

/-- Non-instance: the zero operator (of order `≤ 2`, self-adjoint) is not Sturm–Liouville: its
symbol vanishes.
Catalogue: rt-def-sturm-liouville-operator. -/
theorem not_sturmLiouville_zero :
    ¬ ∃ L : AlgebraicGeometry.SturmLiouvilleOperator ℚ ℚ[X] ℚ[X], L.toLinearMap = 0 := by
  rintro ⟨L, hL⟩
  have hdz : dz = 0 := by
    have hmem : dz ∈ (⊤ : Submodule ℚ[X] SLTarget) := Submodule.mem_top
    rw [← L.symbol_span] at hmem
    refine (Submodule.mem_bot ℚ[X]).1 (Submodule.span_le.2 ?_ hmem)
    rintro n ⟨r, s, a, rfl⟩
    simp only [Submodule.bot_coe, LinearMap.smulCommutator, hL, LinearMap.zero_comp,
      LinearMap.comp_zero, add_zero, LinearMap.zero_apply, Set.mem_singleton_iff]
  have h1 := congrArg (fun n => (derivative' : Derivation ℚ ℚ[X] ℚ[X]).liftKaehlerDifferential
    (dualTensorHom ℚ[X] ℚ[X] Ω[ℚ[X]⁄ℚ] n 1)) hdz
  simp only [dz, dualTensorHom_apply, LinearMap.id_coe, id_eq, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, derivative'_apply, derivative_X, map_zero,
    LinearMap.zero_apply, one_ne_zero] at h1

/-- Degenerate: over a nontrivial `R` no Sturm–Liouville operator lives on a zero module `A`:
such an `A` is not invertible (an invertible module is faithful), so the structure's
`Module.Invertible R A` binder cannot be met.
Catalogue: rt-def-sturm-liouville-operator. -/
theorem not_exists_sturmLiouville_of_subsingleton (k R A : Type*) [CommRing k] [CommRing R]
    [Algebra k R] [AddCommGroup A] [Module k A] [Module R A] [IsScalarTower k R A]
    [Nontrivial R] [Subsingleton A] :
    ¬ ∃ _ : Module.Invertible R A, Nonempty (AlgebraicGeometry.SturmLiouvilleOperator k R A) := by
  rintro ⟨_, -⟩
  exact zero_ne_one
    (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := A) fun _ => Subsingleton.elim _ _)

end SturmLiouville

end OperLocalSanity
