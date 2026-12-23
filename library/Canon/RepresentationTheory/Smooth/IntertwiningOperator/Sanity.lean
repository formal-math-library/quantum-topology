import Canon.RepresentationTheory.Smooth.IntertwiningOperator
import Mathlib.Topology.Instances.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open MeasureTheory MeasureTheory.Measure Representation
open scoped NNReal

noncomputable section

namespace IntertwiningOperatorSanity

/-- The group `C₂ = Multiplicative (ZMod 2)`. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The generator of `C₂`. -/
abbrev gen : C₂ := Multiplicative.ofAdd 1

/-- Every subset of `C₂` is measurable. -/
instance : MeasurableSpace C₂ := ⊤

instance : MeasurableSingletonClass C₂ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The group `C₃ = Multiplicative (ZMod 3)`. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- Every subset of `C₃` is measurable. -/
instance : MeasurableSpace C₃ := ⊤

instance : MeasurableSingletonClass C₃ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The character `a ↦ ω^a`, `ω = e^{2πi/3}`, of `C₃`. -/
def χ₃ : C₃ →* ℂˣ := Circle.toUnits.comp ZMod.toCircle.toMonoidHom

/-- The character `χ₃` as a representation of `C₃ ⧸ 1` on `ℂ` (`P = C₃`, `N = 1`). -/
def σ₃ : Representation ℂ ((⊤ : Subgroup C₃) ⧸ (⊥ : Subgroup (⊤ : Subgroup C₃))) ℂ :=
  twist (trivial ℂ _ ℂ) (QuotientGroup.lift ⊥ (χ₃.comp (⊤ : Subgroup C₃).subtype) fun p hp => by
    rw [Subgroup.mem_bot.1 hp]; exact one_mem _)

/-- The symmetric group `S₃ = Equiv.Perm (Fin 3)`. -/
abbrev S₃ := Equiv.Perm (Fin 3)

/-- `S₃` is discrete. -/
instance : TopologicalSpace S₃ := ⊥

instance : DiscreteTopology S₃ := ⟨rfl⟩

/-- Every subset of `S₃` is measurable. -/
instance : MeasurableSpace S₃ := ⊤

instance : MeasurableSingletonClass S₃ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `P = Q = N' = {1, (0 1)} ≤ S₃`. -/
abbrev H₂ : Subgroup S₃ := Subgroup.zpowers (Equiv.swap 0 1)

/-- The trivial representation of `H₂ ⧸ H₂` on `ℂ` (`N = ⊤`, `σ = τ = 1`). -/
abbrev σS : Representation ℂ (H₂ ⧸ (⊤ : Subgroup H₂)) ℂ := trivial ℂ _ ℂ

/-- The representative `x = (1 2)` of the cell `PxQ`. -/
abbrev xS : S₃ := Equiv.swap 1 2

/-- `1 ≠ gen` in `C₂`. -/
theorem one_ne_gen : (1 : C₂) ≠ gen := by decide

/-- Every element of `C₂` is `1` or `gen`. -/
theorem C₂_cases (g : C₂) : g = 1 ∨ g = gen := by revert g; decide

/-- For `P = Q = ⊥` the double cosets are the points of `G`. -/
theorem mk_bot_bot_eq_iff {G : Type*} [Group G] (a b : G) :
    DoubleCoset.mk (⊥ : Subgroup G) ⊥ a = DoubleCoset.mk ⊥ ⊥ b ↔ a = b := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k, hk, e⟩
    rw [Subgroup.mem_bot] at hh hk
    subst hh hk
    simpa using e.symm
  · rintro rfl
    exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp only [one_mul, mul_one]⟩

/-- For `P = Q = ⊤` the only double coset is `G`. -/
theorem setOf_mk_top_top {G : Type*} [Group G]
    (w : DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) ⊤) :
    {g : G | DoubleCoset.mk ⊤ ⊤ g = w} = Set.univ := by
  induction w using Quotient.inductionOn' with
  | h a =>
    refine Set.eq_univ_of_forall fun g => (DoubleCoset.eq _ _ g a).2
      ⟨a * g⁻¹, Subgroup.mem_top _, 1, Subgroup.mem_top _, by group⟩

/-- A finitely-valued integral against `c · δ_a` is `c` times the value at `a`. -/
theorem finsum_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℝ≥0) (a : α) (F : α → V) :
    ∑ᶠ u : V, (((c • dirac a : Measure α).real (F ⁻¹' {u}) : ℝ) : ℂ) • u =
      ((c : ℝ) : ℂ) • F a := by
  rw [finsum_eq_single _ (F a)]
  · simp [Measure.real]
  · intro u hu
    have : a ∉ F ⁻¹' {u} := fun h => hu h.symm
    simp [Measure.real, dirac_apply, this]

/-- A finitely-valued integral against `count` on a finite type is the sum of the values. -/
theorem finsum_smul_count {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (F : α → V) :
    ∑ᶠ u : V, (((count : Measure α).real (F ⁻¹' {u}) : ℝ) : ℂ) • u = ∑ᶠ a, F a := by
  have := Fintype.ofFinite α
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image F), finsum_eq_sum_of_fintype,
    Finset.sum_comp (fun u => u) F]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hF : F ⁻¹' {u} = ↑(Finset.univ.filter (F · = u)) := by ext; simp
    rw [← Nat.cast_smul_eq_nsmul ℂ, Measure.real, hF, count_apply_finset]
    simp
  · intro u hu
    rw [Function.mem_support] at hu
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    by_contra h
    refine hu ?_
    have : F ⁻¹' {u} = ∅ := Set.eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩
    simp [this]

/-- On a finite group `δ^{1/2} = 1`. -/
theorem sqrtModularCharacter_of_finite {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [Finite H] (h : H) :
    Measure.sqrtModularCharacter H h = 1 := by
  have h1 : Measure.modularCharacter h = 1 := by
    have := congrArg Measure.modularCharacter (pow_card_eq_one' (x := h))
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (by positivity) Nat.card_pos.ne').1 this
  ext
  simp [Measure.sqrtModularCharacter, h1]

/-- `σ₃(pN) v = χ₃(p) v`. -/
theorem σ₃_apply (p : (⊤ : Subgroup C₃)) (v : ℂ) : σ₃ (QuotientGroup.mk p) v = χ₃ p * v := rfl

/-- A representation of the trivial subgroup acts trivially. -/
theorem rep_bot_apply {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (⊥ : Subgroup G) V) (p : (⊥ : Subgroup G)) (v : V) : ρ p v = v := by
  rw [show p = 1 from Subtype.ext (Subgroup.mem_bot.1 p.2), map_one, Module.End.one_apply]

/-- The indicator of `a` is smooth and left-invariant under a subgroup `H ≤ 1` of `C₂`. -/
theorem indicator_mem {H : Subgroup C₂} (hH : ∀ p ∈ H, p = 1) (ρ : Representation ℂ H ℂ)
    (hρ : ∀ p v, ρ p v = v) (a : C₂) :
    (fun g => if g = a then (1 : ℂ) else 0) ∈ H.smoothInductionSpace ρ :=
  Submodule.mem_iSup_of_mem ⟨⊥, (Set.toFinite _).isCompact, isOpen_discrete _⟩
    ⟨fun p g => by rw [hρ, hH p p.2, one_mul], fun g k hk => by
      rw [Subgroup.mem_bot.1 hk, mul_one]⟩

/-- Constants are smooth and left-invariant under any `H ≤ C₂`. -/
theorem const_mem (H : Subgroup C₂) :
    (fun _ => (1 : ℂ)) ∈ H.smoothInductionSpace (trivial ℂ H ℂ) :=
  Submodule.mem_iSup_of_mem ⟨⊥, (Set.toFinite _).isCompact, isOpen_discrete _⟩
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Elements of `Ind_P^G 1` are left `P`-invariant. -/
theorem left_inv_of_mem {G : Type*} [Group G] [TopologicalSpace G] (P : Subgroup G)
    {f : G → ℂ} (hf : f ∈ P.smoothInductionSpace (trivial ℂ P ℂ)) (p : P) (z : G) :
    f (p * z) = f z := by
  refine Submodule.iSup_induction _ (motive := fun f => f (p * z) = f z) hf
    (fun K f hf => hf.1 p z) rfl fun a b ha hb => ?_
  show a (p * z) + b (p * z) = a z + b z
  rw [ha, hb]

section Sets

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Degenerate: for `P = Q = G` the one double coset is dense, so `G_w^{**} = ∅`. -/
theorem awayFromClosure_top (w : DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) ⊤) :
    DoubleCoset.awayFromClosure (⊤ : Subgroup G) ⊤ w = ∅ := by
  rw [DoubleCoset.awayFromClosure, setOf_mk_top_top, closure_univ, Set.compl_univ]

/-- Degenerate: for `P = Q = G`, `G_w^* = G`. -/
theorem awayFromClosureWithCell_top (w : DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) ⊤) :
    DoubleCoset.awayFromClosureWithCell (⊤ : Subgroup G) ⊤ w = Set.univ := by
  rw [DoubleCoset.awayFromClosureWithCell, awayFromClosure_top, setOf_mk_top_top,
    Set.empty_union]

/-- Characterisation: in a discrete group with `P = Q = 1`, `G_a^{**} = G ∖ {a}`. -/
theorem mem_awayFromClosure_bot [DiscreteTopology G] (a g : G) :
    g ∈ DoubleCoset.awayFromClosure (⊥ : Subgroup G) ⊥ (DoubleCoset.mk ⊥ ⊥ a) ↔ g ≠ a := by
  rw [DoubleCoset.awayFromClosure, closure_discrete, Set.mem_compl_iff, Set.mem_ofPred_eq,
    mk_bot_bot_eq_iff]

/-- Characterisation: in a discrete group with `P = Q = 1`, `G_w^* = G` for every `w`. -/
theorem awayFromClosureWithCell_bot [DiscreteTopology G]
    (w : DoubleCoset.Quotient ((⊥ : Subgroup G) : Set G) ((⊥ : Subgroup G) : Set G)) :
    DoubleCoset.awayFromClosureWithCell (⊥ : Subgroup G) ⊥ w = Set.univ := by
  rw [DoubleCoset.awayFromClosureWithCell, DoubleCoset.awayFromClosure, closure_discrete,
    Set.compl_union_self]

/-- In `C₂` with `P = Q = 1`, `gen ∈ G_1^{**}` and `1 ∉ G_1^{**}`. -/
theorem gen_mem_awayFromClosure_C₂ :
    gen ∈ DoubleCoset.awayFromClosure (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) ∧
      (1 : C₂) ∉ DoubleCoset.awayFromClosure (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) := by
  rw [mem_awayFromClosure_bot, mem_awayFromClosure_bot]
  exact ⟨one_ne_gen.symm, fun h => h rfl⟩

/-- In `C₂` with `P = Q = 1`, both `1` (the cell) and `gen` (off its closure) lie in
`G_1^*`. -/
theorem mem_awayFromClosureWithCell_C₂ :
    (1 : C₂) ∈ DoubleCoset.awayFromClosureWithCell (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) ∧
      gen ∈ DoubleCoset.awayFromClosureWithCell (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) :=
  ⟨Or.inr rfl, Or.inl gen_mem_awayFromClosure_C₂.1⟩

end Sets

section Subspaces

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [LocallyCompactSpace (⊤ : Subgroup G)]
  (N : Subgroup (⊤ : Subgroup G)) [N.Normal] (σ : Representation ℂ ((⊤ : Subgroup G) ⧸ N) U)

/-- Degenerate: for `P = Q = G`, `I_w^{**} = 0`. -/
theorem awayFromClosureSubspace_top (w : DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) ⊤) :
    (⊤ : Subgroup G).awayFromClosureSubspace N ⊤ σ w = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 (Subtype.ext (funext fun g => ?_))
  have hs : Function.support f.1 ⊆ ∅ := awayFromClosure_top w ▸ hf
  by_contra hne
  exact hs hne

/-- Degenerate: for `P = Q = G`, `I_w^* = I(σ)`. -/
theorem awayFromClosureWithCellSubspace_top
    (w : DoubleCoset.Quotient ((⊤ : Subgroup G) : Set G) ⊤) :
    (⊤ : Subgroup G).awayFromClosureWithCellSubspace N ⊤ σ w = ⊤ :=
  eq_top_iff.2 fun f _ => by
    show Function.support f.1 ⊆ DoubleCoset.awayFromClosureWithCell ⊤ ⊤ w
    rw [awayFromClosureWithCell_top]
    exact Set.subset_univ _

end Subspaces

/-- The trivial representation of `1 ⧸ 1` on `ℂ`, the `σ` of the `C₂` examples. -/
abbrev σ₁ : Representation ℂ ((⊥ : Subgroup C₂) ⧸ (⊥ : Subgroup (⊥ : Subgroup C₂))) ℂ :=
  trivial ℂ _ ℂ

/-- The indicator of `a` as an element of `i_1^{C₂} σ₁`. -/
def indicatorInd (a : C₂) :
    (⊥ : Subgroup C₂).smoothInductionSpace ((⊥ : Subgroup C₂).normalizedInducingRep ⊥ σ₁) :=
  ⟨_, indicator_mem (fun _ => Subgroup.mem_bot.1) _ (rep_bot_apply _) a⟩

instance : Nontrivial
    ((⊥ : Subgroup C₂).smoothInductionSpace ((⊥ : Subgroup C₂).normalizedInducingRep ⊥ σ₁)) :=
  nontrivial_of_ne (indicatorInd 1) 0 fun h => by
    have := congrFun (congrArg Subtype.val h) 1
    simp [indicatorInd] at this

/-- In `C₂` with `P = Q = 1`, the indicator of `gen` lies in `I_1^{**}`. -/
theorem indicatorInd_gen_mem_awayFromClosureSubspace :
    indicatorInd gen ∈ (⊥ : Subgroup C₂).awayFromClosureSubspace ⊥ ⊥ σ₁ (DoubleCoset.mk ⊥ ⊥ 1) :=
  fun g hg => (mem_awayFromClosure_bot 1 g).2 fun h => by
    subst h
    exact hg (by simp [indicatorInd, one_ne_gen])

/-- Non-instance: the indicator of `1` is not in `I_1^{**}` (its support meets the cell). -/
theorem indicatorInd_one_not_mem_awayFromClosureSubspace :
    indicatorInd 1 ∉ (⊥ : Subgroup C₂).awayFromClosureSubspace ⊥ ⊥ σ₁ (DoubleCoset.mk ⊥ ⊥ 1) :=
  fun h => ((mem_awayFromClosure_bot 1 1).1 (h (by simp [indicatorInd]))) rfl

/-- The indicator of `1` lies in `I_1^*` (supported on the cell). -/
theorem indicatorInd_one_mem_awayFromClosureWithCellSubspace :
    indicatorInd 1 ∈
      (⊥ : Subgroup C₂).awayFromClosureWithCellSubspace ⊥ ⊥ σ₁ (DoubleCoset.mk ⊥ ⊥ 1) :=
  fun g hg => Or.inr (by
    obtain rfl : g = 1 := by
      by_contra hne
      exact hg (by simp [indicatorInd, hne])
    rfl)

section Integrals

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [MeasurableSingletonClass G] {U : Type*} [AddCommGroup U] [Module ℂ U]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Against `c · δ_{n₀}`, `Λ_{x⁻¹}(f) = c · f(x n₀)`. -/
theorem intertwiningFunctional_smul_dirac (N' : Subgroup G) (c : ℝ≥0) (n₀ : N') (x : G)
    (f : G → U) :
    Subgroup.intertwiningFunctional N' (c • dirac n₀) x f = ((c : ℝ) : ℂ) • f (x * n₀) :=
  finsum_smul_dirac c n₀ fun n : N' => f (x * n)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Characterisation: against `δ_{n₀}`, `Λ_{x⁻¹}(f) = f(x n₀)`. -/
theorem intertwiningFunctional_dirac (N' : Subgroup G) (n₀ : N') (x : G) (f : G → U) :
    Subgroup.intertwiningFunctional N' (dirac n₀) x f = f (x * n₀) := by
  simpa using intertwiningFunctional_smul_dirac N' 1 n₀ x f

/-- Against `c · δ_{p₀}`, `P_σ f(g) = c · δ_P(p₀)^{1/2} σ(p₀⁻¹) f(p₀ g)`. -/
theorem inductionAverage_smul_dirac (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) (c : ℝ≥0) (p₀ : P) (f : G → U) (g : G) :
    P.inductionAverage N σ (c • dirac p₀) f g = ((c : ℝ) : ℂ) •
      (((sqrtModularCharacter P p₀ : ℂˣ) : ℂ) • σ (QuotientGroup.mk p₀⁻¹) (f (p₀ * g))) :=
  finsum_smul_dirac c p₀ _

/-- Degenerate: for `P = 1` (and `dp = δ_1`, its Haar measure), `P_σ f = f`. -/
theorem inductionAverage_bot [LocallyCompactSpace (⊥ : Subgroup G)]
    (N : Subgroup (⊥ : Subgroup G)) [N.Normal] (σ : Representation ℂ ((⊥ : Subgroup G) ⧸ N) U)
    (f : G → U) : (⊥ : Subgroup G).inductionAverage N σ (dirac 1) f = f := by
  funext g
  have := inductionAverage_smul_dirac (⊥ : Subgroup G) N σ 1 1 f g
  rw [one_smul] at this
  rw [this]
  simp

end Integrals

/-- `Λ_{x⁻¹}` over `N' = C₂` with `dn = count` adds the two fibres: if
`f(x) = f(x·gen) = u` then `Λ f = 2u`. -/
theorem intertwiningFunctional_top_count_C₂ {U : Type*} [AddCommGroup U] [Module ℂ U] (x : C₂)
    (f : C₂ → U) (u : U) (h₁ : f x = u) (h₂ : f (x * gen) = u) :
    Subgroup.intertwiningFunctional (⊤ : Subgroup C₂) count x f = (2 : ℂ) • u := by
  rw [Subgroup.intertwiningFunctional, finsum_smul_count,
    ← finsum_comp_equiv Subgroup.topEquiv.symm.toEquiv, finsum_eq_sum_of_fintype,
    Fintype.sum_eq_add 1 gen one_ne_gen fun n hn => ?_]
  · show f (x * 1) + f (x * gen) = (2 : ℂ) • u
    rw [mul_one, h₁, h₂, two_smul]
  · rcases C₂_cases n with h | h
    exacts [absurd h hn.1, absurd h hn.2]

/-- Characterisation: the law of `i_P^G σ`, `P_σ f(p'g) = σ(p') P_σ f(g)`, for `P = C₃`,
`dp = count` and `σ = χ₃`, whose values `σ(gen) ≠ σ(gen⁻¹)` tell the integrand's `σ(p⁻¹)` from
`σ(p)`. -/
theorem inductionAverage_mul_C₃ :
    χ₃ (Multiplicative.ofAdd 1) ≠ χ₃ (Multiplicative.ofAdd 1)⁻¹ ∧
      ∀ (f : C₃ → ℂ) (p : (⊤ : Subgroup C₃)) (g : C₃),
        (⊤ : Subgroup C₃).inductionAverage ⊥ σ₃ count f (p * g) =
          σ₃ (QuotientGroup.mk p) ((⊤ : Subgroup C₃).inductionAverage ⊥ σ₃ count f g) := by
  refine ⟨fun h => ?_, fun f p g => ?_⟩
  · have h' := congrArg Units.val h
    simp only [χ₃, MonoidHom.comp_apply, AddChar.toMonoidHom_apply, Circle.toUnits_apply,
      Units.val_mk0, toAdd_ofAdd, toAdd_inv] at h'
    exact absurd (ZMod.injective_toCircle (Circle.ext h')) (by decide)
  · simp only [Subgroup.inductionAverage, finsum_smul_count, sqrtModularCharacter_of_finite,
      Units.val_one, one_smul, σ₃_apply]
    rw [mul_finsum, ← finsum_comp_equiv (Equiv.mulRight p⁻¹)]
    refine finsum_congr fun r => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_assoc, inv_mul_cancel_left, map_mul, map_inv, Units.val_mul]

section Operator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [MeasurableSingletonClass G] {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- For `P = Q = 1`, `N' = 1`, `dn = c δ_1`: the operator `T f(g) = c f(xg)` (`w = [x]`). -/
def leftTranslationOperator [LocallyCompactSpace (⊥ : Subgroup G)]
    (N : Subgroup (⊥ : Subgroup G)) [N.Normal] (σ τ : Representation ℂ ((⊥ : Subgroup G) ⧸ N) U)
    (c : ℝ≥0) (x : G) :
    (⊥ : Subgroup G).StandardIntertwiningOperator N σ ⊥ N τ x ⊥ (c • dirac 1) where
  toIntertwiningMap :=
    { toLinearMap := ((c : ℝ) : ℂ) • (LinearMap.funLeft ℂ U (x * ·)).restrict fun f hf => by
        refine Submodule.iSup_induction _ (motive := fun f => LinearMap.funLeft ℂ U (x * ·) f ∈
          (⊥ : Subgroup G).smoothInductionSpace ((⊥ : Subgroup G).normalizedInducingRep N τ)) hf
          (fun K f hf => Submodule.mem_iSup_of_mem K ⟨fun p g => ?_, fun g k hk => ?_⟩)
          (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => by
            rw [map_add]; exact add_mem h₁ h₂
        · show f (x * (p * g)) = (⊥ : Subgroup G).normalizedInducingRep N τ p (f (x * g))
          rw [rep_bot_apply, show (p : G) = 1 from Subgroup.mem_bot.1 p.2, one_mul]
        · show f (x * (g * k)) = f (x * g)
          rw [← mul_assoc, hf.2 _ k hk]
      isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext (funext fun y => by
        show ((c : ℝ) : ℂ) • f.1 (x * y * g) = ((c : ℝ) : ℂ) • f.1 (x * (y * g))
        rw [mul_assoc]) }
  apply_one f _ := by
    rw [intertwiningFunctional_smul_dirac]
    rfl

/-- Test (`w = 1`): for `P = Q = G`, `x = 1`, `N' = 1`, `dn = δ_1`, every standard operator
`i(σ) → i(σ)` is the identity. -/
theorem StandardIntertwiningOperator.eq_id_of_top [LocallyCompactSpace (⊤ : Subgroup G)]
    (N : Subgroup (⊤ : Subgroup G)) [N.Normal] (σ : Representation ℂ ((⊤ : Subgroup G) ⧸ N) U)
    (T : (⊤ : Subgroup G).StandardIntertwiningOperator N σ ⊤ N σ 1 ⊥ (dirac 1))
    (f : (⊤ : Subgroup G).smoothInductionSpace ((⊤ : Subgroup G).normalizedInducingRep N σ)) :
    T.toIntertwiningMap f = f := by
  refine Subtype.ext (funext fun g => ?_)
  have h := T.apply_one ((⊤ : Subgroup G).normalizedInduction N σ g f)
    (by rw [awayFromClosureWithCellSubspace_top]; trivial)
  rw [T.toIntertwiningMap.isIntertwining, intertwiningFunctional_dirac] at h
  have h' : (T.toIntertwiningMap f).1 (1 * g) = f.1 (1 * ((1 : (⊥ : Subgroup G)) : G) * g) := h
  simpa only [one_mul, OneMemClass.coe_one] using h'

end Operator

/-- The standard operator `T f(g) = c f(xg)` on `i_1^{C₂} σ₁`. -/
abbrev leftTranslationC₂ (c : ℝ≥0) (x : C₂) :=
  leftTranslationOperator (⊥ : Subgroup (⊥ : Subgroup C₂)) σ₁ σ₁ c x

/-- `T f(g) = 2 f(gen g)` on `C₂`, evaluated at the indicator of `1`: `(T 1_1)(gen) = 2`. -/
theorem leftTranslationC₂_apply :
    ((leftTranslationC₂ 2 gen).toIntertwiningMap (indicatorInd 1)).1 gen = 2 := by
  show ((2 : ℝ≥0) : ℝ) • (if gen * gen = 1 then (1 : ℂ) else 0) = 2
  simp [show gen * gen = 1 by decide]

/-- Characterisation (uniqueness on the cell `[x]`): every standard operator
`i_1^{C₂} σ₁ → i_1^{C₂} σ₁` with representative `x`, `N' = 1` and `dn = c δ_1` is
`T f(g) = c f(xg)`, because `I_x^*` is all of `i(σ₁)`. -/
theorem StandardIntertwiningOperator.eq_leftTranslationC₂ (c : ℝ≥0) (x : C₂)
    (T : (⊥ : Subgroup C₂).StandardIntertwiningOperator ⊥ σ₁ ⊥ ⊥ σ₁ x ⊥ (c • dirac 1))
    (f : (⊥ : Subgroup C₂).smoothInductionSpace ((⊥ : Subgroup C₂).normalizedInducingRep ⊥ σ₁)) :
    T.toIntertwiningMap f = (leftTranslationC₂ c x).toIntertwiningMap f := by
  refine Subtype.ext (funext fun g => ?_)
  have h := T.apply_one ((⊥ : Subgroup C₂).normalizedInduction ⊥ σ₁ g f) fun y _ => by
    rw [awayFromClosureWithCell_bot]; trivial
  rw [T.toIntertwiningMap.isIntertwining, intertwiningFunctional_smul_dirac] at h
  have h' : (T.toIntertwiningMap f).1 (1 * g) =
      ((c : ℝ) : ℂ) • f.1 (x * ((1 : (⊥ : Subgroup C₂)) : C₂) * g) := h
  rw [one_mul, OneMemClass.coe_one, mul_one] at h'
  exact h'

/-- The finite Harish-Chandra operator
`T f(g) = Σ_{n ∈ N'} f(x n g)` on `S₃` for `P = Q = N' = {1, (0 1)}`, `N = P`, `σ = τ = 1`,
`x = (1 2)`, `dn = count`; the cell `PxQ` has four of the six elements. -/
def harishChandraS₃ :
    H₂.StandardIntertwiningOperator ⊤ σS H₂ ⊤ σS xS H₂ count where
  toIntertwiningMap :=
    { toFun := fun f => ⟨fun g => ∑ᶠ n : H₂, f.1 (xS * (n : S₃) * g),
        Submodule.mem_iSup_of_mem ⟨⊥, (Set.toFinite _).isCompact, isOpen_discrete _⟩
          ⟨fun q g => by
            show _ = ((Measure.sqrtModularCharacter H₂ q : ℂˣ) : ℂ) •
              ∑ᶠ n : H₂, f.1 (xS * (n : S₃) * g)
            rw [sqrtModularCharacter_of_finite, Units.val_one, one_smul,
              ← finsum_comp_equiv (Equiv.mulRight q)]
            refine finsum_congr fun r => ?_
            simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc],
          fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩⟩
      map_add' := fun f f' => Subtype.ext (funext fun g =>
        finsum_add_distrib (Set.toFinite _) (Set.toFinite _))
      map_smul' := fun c f => Subtype.ext (funext fun g => (smul_finsum c _).symm)
      isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext (funext fun y => by
        show ∑ᶠ n : H₂, f.1 (xS * (n : S₃) * y * g) =
          ∑ᶠ n : H₂, f.1 (xS * (n : S₃) * (y * g))
        simp only [mul_assoc]) }
  apply_one f _ := by
    show ∑ᶠ n : H₂, f.1 (xS * (n : S₃) * 1) = Subgroup.intertwiningFunctional H₂ count xS f.1
    rw [Subgroup.intertwiningFunctional, finsum_smul_count]
    simp only [mul_one]

section Gamma

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {U : Type*} [AddCommGroup U] [Module ℂ U] {P : Subgroup G} [LocallyCompactSpace P]
  {N : Subgroup P} [N.Normal] {σ : Representation ℂ (P ⧸ N) U} {Q : Subgroup G}
  [LocallyCompactSpace Q] {NQ : Subgroup Q} [NQ.Normal] {τ : Representation ℂ (Q ⧸ NQ) U} {x : G}
  {N₁ N₂ : Subgroup G} {μ₁ : Measure N₁} {μ₂ : Measure N₂}
  (T : P.StandardIntertwiningOperator N σ Q NQ τ x⁻¹ N₁ μ₁)
  (T' : Q.StandardIntertwiningOperator NQ τ P N σ x N₂ μ₂)
  [Nontrivial (P.smoothInductionSpace (P.normalizedInducingRep N σ))]

/-- Guard: on `i(σ) ≠ 0`, a scalar `c` with `T' T = c · id` is unique when it exists. -/
theorem reducibilityScalar_existsUnique
    (h : ∃ c : ℂ, ∀ f, T'.toIntertwiningMap (T.toIntertwiningMap f) = c • f) :
    ∃! c : ℂ, ∀ f, T'.toIntertwiningMap (T.toIntertwiningMap f) = c • f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc, fun c' hc' => ?_⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : P.smoothInductionSpace (P.normalizedInducingRep N σ))
  exact smul_left_injective ℂ hf ((hc' f).symm.trans (hc f))

/-- Characterisation: `γ(σ)` is the scalar `c` with `T' T = c · id`. -/
theorem reducibilityScalar_eq
    (h : ∃ c : ℂ, ∀ f, T'.toIntertwiningMap (T.toIntertwiningMap f) = c • f) {c : ℂ}
    (hc : ∀ f, T'.toIntertwiningMap (T.toIntertwiningMap f) = c • f) :
    Subgroup.reducibilityScalar T T' h = c :=
  (reducibilityScalar_existsUnique T T' h).unique h.choose_spec hc

end Gamma

/-- The composite `T_{gen}(σ₁) = 3 λ(gen)` after `T_{gen⁻¹}(σ₁) = 2 λ(gen⁻¹)` is `6 · id`. -/
theorem leftTranslationC₂_comp (f : (⊥ : Subgroup C₂).smoothInductionSpace
    ((⊥ : Subgroup C₂).normalizedInducingRep ⊥ σ₁)) :
    (leftTranslationC₂ 3 gen).toIntertwiningMap
      ((leftTranslationC₂ 2 gen⁻¹).toIntertwiningMap f) = (6 : ℂ) • f :=
  Subtype.ext (funext fun g => by
    show ((3 : ℝ≥0) : ℝ) • (((2 : ℝ≥0) : ℝ) • f.1 (gen⁻¹ * (gen * g)) : ℂ) = (6 : ℂ) • f.1 g
    rw [inv_mul_cancel_left, smul_smul]
    norm_num)

/-- For `dn = 2δ_1`, `3δ_1` the scalar of `T_{gen}(σ₁) T_{gen⁻¹}(σ₁)` on `C₂` is
`γ = 2 · 3 = 6` (the measures enter multiplicatively). -/
theorem reducibilityScalar_C₂ :
    Subgroup.reducibilityScalar (leftTranslationC₂ 2 gen⁻¹) (leftTranslationC₂ 3 gen)
      ⟨6, leftTranslationC₂_comp⟩ = 6 :=
  reducibilityScalar_eq _ _ _ leftTranslationC₂_comp

section PiTheta

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `π_Δ` for `P_Δ = G` is the trivial representation. -/
theorem trivialInduction_top_apply (g : G)
    (f : (⊤ : Subgroup G).smoothInductionSpace (trivial ℂ (⊤ : Subgroup G) ℂ)) :
    (⊤ : Subgroup G).trivialInduction g f = f := by
  refine Subtype.ext (funext fun y => ?_)
  show f.1 (y * g) = f.1 y
  have h₁ := left_inv_of_mem ⊤ f.2 ⟨y * g, Subgroup.mem_top _⟩ 1
  have h₂ := left_inv_of_mem ⊤ f.2 ⟨y, Subgroup.mem_top _⟩ 1
  simp only [mul_one] at h₁ h₂
  rw [h₁, h₂]

omit [IsTopologicalGroup G] in
/-- Degenerate: with no simple roots (`Δ = ∅`), `Σ_{Θ ≠ ∅} π_Θ = 0` and `St = π_∅`. -/
theorem steinbergSubspace_of_isEmpty {Δ : Type*} [IsEmpty Δ] (P : Set Δ → Subgroup G) :
    Subgroup.steinbergSubspace P = ⊥ := by
  have : IsEmpty {Θ : Set Δ // Θ.Nonempty} := ⟨fun Θ => by
    obtain ⟨a, -⟩ := Θ.2
    exact isEmptyElim a⟩
  rw [Subgroup.steinbergSubspace, iSup_of_empty, Submodule.comap_bot, Submodule.ker_subtype]

end PiTheta

/-- Non-instance: `π_∅` for `P_∅ = 1 ≤ C₂` is not trivial: `gen` moves the indicator of `1`. -/
theorem trivialInduction_bot_C₂ :
    (⊥ : Subgroup C₂).trivialInduction gen
      ⟨_, indicator_mem (fun _ => Subgroup.mem_bot.1) _ (fun _ _ => rfl) 1⟩ ≠
      ⟨_, indicator_mem (fun _ => Subgroup.mem_bot.1) _ (fun _ _ => rfl) 1⟩ := fun h => by
  have := congrFun (congrArg Subtype.val h) 1
  simp [Subgroup.trivialInduction, Subgroup.smoothInducedRep, one_ne_gen.symm] at this

/-- The rank-one family in `C₂`: `P_∅ = 1`, `P_Θ = C₂` for `Θ ≠ ∅`. -/
def rankOne (Θ : Set Unit) : Subgroup C₂ where
  carrier := {g | Θ.Nonempty ∨ g = 1}
  mul_mem' := by
    rintro a b (h | rfl) (h' | rfl)
    exacts [Or.inl h, Or.inl h, Or.inl h', Or.inr (one_mul 1)]
  one_mem' := Or.inr rfl
  inv_mem' := by
    rintro a (h | rfl)
    exacts [Or.inl h, Or.inr inv_one]

/-- The indicator of `1` in `π_∅` of the rank-one family. -/
def indicatorRankOne : (rankOne ∅).smoothInductionSpace (trivial ℂ (rankOne ∅) ℂ) :=
  ⟨_, indicator_mem
    (fun p hp => (hp : (∅ : Set Unit).Nonempty ∨ p = 1).resolve_left Set.not_nonempty_empty) _
    (fun _ _ => rfl) 1⟩

/-- The constant `1` (spanning the trivial `π_Δ`) lies in `Σ_{Θ ≠ ∅} π_Θ`. -/
theorem const_mem_steinbergSubspace :
    (⟨_, const_mem (rankOne ∅)⟩ : (rankOne ∅).smoothInductionSpace (trivial ℂ (rankOne ∅) ℂ)) ∈
      Subgroup.steinbergSubspace rankOne :=
  Submodule.mem_iSup_of_mem ⟨Set.univ, Set.univ_nonempty⟩ (const_mem _)

/-- Non-instance: the indicator of `1` is not in `Σ_{Θ ≠ ∅} π_Θ` (it is not `C₂`-invariant). -/
theorem indicatorRankOne_not_mem_steinbergSubspace :
    indicatorRankOne ∉ Subgroup.steinbergSubspace rankOne := fun h => by
  have key : indicatorRankOne.1 (gen * 1) = indicatorRankOne.1 1 :=
    Submodule.iSup_induction _ (motive := fun f => f (gen * 1) = f 1) h
      (fun Θ f hf => left_inv_of_mem (rankOne Θ.1) hf ⟨gen, Or.inl Θ.2⟩ 1) rfl
      fun a b ha hb => by
        show a (gen * 1) + b (gen * 1) = a 1 + b 1
        rw [ha, hb]
  simp [indicatorRankOne, one_ne_gen.symm] at key

/-- The Steinberg representation of the rank-one family of `C₂ ≅ S₂` is the sign
character: `St(gen) [1_1] = -[1_1]`, with `[1_1] ≠ 0`. -/
theorem steinbergRep_C₂_gen :
    Subgroup.steinbergRep rankOne gen (Submodule.Quotient.mk indicatorRankOne) =
        -Submodule.Quotient.mk indicatorRankOne ∧
      (Submodule.Quotient.mk indicatorRankOne : _ ⧸ Subgroup.steinbergSubspace rankOne) ≠ 0 := by
  refine ⟨?_, fun h => indicatorRankOne_not_mem_steinbergSubspace
    ((Submodule.Quotient.mk_eq_zero _).1 h)⟩
  rw [Subgroup.steinbergRep, Representation.quotient_apply, Submodule.mapQ_apply,
    ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, sub_neg_eq_add]
  convert const_mem_steinbergSubspace using 1
  refine Subtype.ext (funext fun y => ?_)
  show (if y * gen = 1 then (1 : ℂ) else 0) + (if y = 1 then 1 else 0) = 1
  rcases C₂_cases y with rfl | rfl <;> simp [one_ne_gen.symm, show gen * gen = 1 by decide]

end IntertwiningOperatorSanity
