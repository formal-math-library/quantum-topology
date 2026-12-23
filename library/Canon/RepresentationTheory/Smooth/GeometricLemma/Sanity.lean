import Canon.RepresentationTheory.Smooth.GeometricLemma
import Mathlib.Topology.Instances.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open MeasureTheory MeasureTheory.Measure Representation
open scoped Pointwise NNReal

noncomputable section

namespace GeometricLemmaSanity

/-- The group `C₂ = Multiplicative (ZMod 2)`. -/
abbrev C₂ := Multiplicative (ZMod 2)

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

/-- The double coset of `1` is the set `PQ`. -/
theorem setOf_mk_eq_mk_one {G : Type*} [Group G] (P Q : Subgroup G) :
    {g | DoubleCoset.mk P Q g = DoubleCoset.mk P Q 1} = (P : Set G) * Q := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_mul, SetLike.mem_coe]
  rw [eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, k, hk, by rw [mul_one]⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨h, hh, k, hk, by rw [mul_one]⟩

/-- Right multiplication by an element of `Q` preserves the double coset. -/
theorem mk_mul_right {G : Type*} [Group G] (P Q : Subgroup G) (g : G) {q : G} (hq : q ∈ Q) :
    DoubleCoset.mk P Q (g * q) = DoubleCoset.mk P Q g :=
  (DoubleCoset.eq P Q (g * q) g).2 ⟨1, P.one_mem, q⁻¹, Q.inv_mem hq,
    by rw [one_mul, mul_inv_cancel_right]⟩

/-- The generator of `C₂` is not `1`. -/
theorem one_ne_gen : (1 : C₂) ≠ Multiplicative.ofAdd 1 := by decide

/-- A continuous automorphism fixing every point has identity inverse. -/
theorem symm_eq_id_of {A : Type*} [Mul A] [TopologicalSpace A] (e : A ≃ₜ* A)
    (h : ∀ a, e a = a) : ⇑e.symm = id :=
  funext fun a => (ContinuousMulEquiv.symm_apply_eq e).2 (h a).symm

/-- Pulling a Haar measure back along a continuous automorphism fixing every point changes
nothing. -/
theorem haarScalarFactor_map_of_eq_id {A : Type*} [Group A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [IsTopologicalGroup A] (e : A ≃ₜ* A) (h : ∀ a, e a = a)
    (μ ν : Measure A) [IsHaarMeasure μ] [IsHaarMeasure ν] :
    haarScalarFactor (ν.map e.symm) μ = haarScalarFactor ν μ := by
  simp only [symm_eq_id_of e h, Measure.map_id]

/-- The generator of `Q = ⊤ ≤ C₂`. -/
def genTop : (⊤ : Subgroup C₂) := ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩

/-- The rotations `i ↦ r i` of `D₃ = DihedralGroup 3`. -/
def rotD₃ : Multiplicative (ZMod 3) →* DihedralGroup 3 where
  toFun i := DihedralGroup.r i.toAdd
  map_one' := rfl
  map_mul' _ _ := (DihedralGroup.r_mul_r _ _).symm

/-- `i ↦ r i` is injective. -/
theorem rotD₃_injective : Function.Injective rotD₃ := fun _ _ h => DihedralGroup.r.inj h

/-- The faithful character `r i ↦ e^{2πi i/3}` of the rotation subgroup `C₃ ≤ D₃` on `ℂ`. -/
def chiD₃ : Representation ℂ rotD₃.range ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (ZMod.stdAddChar.toMonoidHom.comp (MonoidHom.ofInjective rotD₃_injective).symm.toMonoidHom)

/-- `r i` acts in `chiD₃` by `e^{2πi i/3}`. -/
theorem chiD₃_apply (i : ZMod 3) (v : ℂ) :
    chiD₃ ⟨DihedralGroup.r i, Multiplicative.ofAdd i, rfl⟩ v = ZMod.stdAddChar i * v := by
  have : (MonoidHom.ofInjective rotD₃_injective).symm
      ⟨DihedralGroup.r i, Multiplicative.ofAdd i, rfl⟩ = Multiplicative.ofAdd i :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  simp only [chiD₃, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, this,
    AddChar.toMonoidHom_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    Module.algebraMap_end_apply, smul_eq_mul]
  rfl

/-- `chiD₃_apply` for any element whose value is `r i`. -/
theorem chiD₃_apply' (g : rotD₃.range) (i : ZMod 3) (hg : g.1 = DihedralGroup.r i) (v : ℂ) :
    chiD₃ g v = ZMod.stdAddChar i * v := by
  obtain rfl : g = ⟨DihedralGroup.r i, Multiplicative.ofAdd i, rfl⟩ := Subtype.ext hg
  exact chiD₃_apply i v

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- For the trivial group `H`, `I_c^∞(σ|H, X)` is the space of compactly supported
locally constant functions on `X`. -/
theorem mem_compactSections_of_subsingleton {H X : Type*} [Group H] [Subsingleton H]
    [TopologicalSpace X] [MulAction H X] (σ : Representation ℂ H U) (f : X → U) :
    f ∈ σ.compactSections X ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  have hH : ∀ h : H, h = 1 := fun h => Subsingleton.elim h 1
  constructor
  · rintro ⟨hf, -, C, hC, hfC⟩
    have hcl : IsClosed (Function.support f) := (hf.isOpen_fiber 0).isClosed_compl
    refine ⟨hf, ?_⟩
    show IsCompact (closure (Function.support f))
    rw [hcl.closure_eq]
    refine hC.of_isClosed_subset hcl (hfC.trans (Set.iUnion_subset fun h => ?_))
    rw [hH h, one_smul]
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun h x => by rw [hH h, one_smul, map_one, Module.End.one_apply], tsupport f, hc,
      fun x hx => Set.mem_iUnion.2 ⟨1, ?_⟩⟩
    rw [one_smul]
    exact subset_tsupport f hx

/-- Support compact modulo `H`, not compact: a constant is a section of the trivial
representation on `X = H`, `H` acting by left translation. -/
theorem const_mem_compactSections_self {H : Type*} [Group H] [TopologicalSpace H] (v : U) :
    Function.const H v ∈ (Representation.trivial ℂ H U).compactSections H :=
  ⟨IsLocallyConstant.const v, fun _ _ => by
      simp only [smul_eq_mul, Function.const_apply, isTrivial_def, LinearMap.id_coe, id_eq],
    {1}, isCompact_singleton, fun x _ => Set.mem_iUnion.2 ⟨x, by
      simp only [Set.smul_set_singleton, smul_eq_mul, mul_one, Set.mem_singleton_iff]⟩⟩

/-- The constant `1` on `C₂` lies in `I_c^∞(1|C₂, C₂)`. -/
theorem const_mem_compactSections_C₂ :
    Function.const C₂ (1 : ℂ) ∈ (Representation.trivial ℂ C₂ ℂ).compactSections C₂ :=
  const_mem_compactSections_self 1

section Order

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The closure order is reflexive (the source's `x < y` includes `x = y`). -/
theorem closureLE_refl (P Q : Subgroup G) (c : DoubleCoset.Quotient (P : Set G) Q) :
    DoubleCoset.ClosureLE P Q c c :=
  subset_closure

/-- When `C(1) = PQ` is closed, `1` is minimal: `d ≤ 1` only for `d = 1`. -/
theorem closureLE_one_iff (P Q : Subgroup G) (hPQ : IsClosed ((P : Set G) * (Q : Set G)))
    (d : DoubleCoset.Quotient (P : Set G) Q) :
    DoubleCoset.ClosureLE P Q d (DoubleCoset.mk P Q 1) ↔ d = DoubleCoset.mk P Q 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ closureLE_refl P Q _⟩
  have hg := h (DoubleCoset.out_eq' P Q d)
  rw [setOf_mk_eq_mk_one, hPQ.closure_eq] at hg
  rw [← DoubleCoset.out_eq' P Q d]
  exact (Set.ext_iff.1 (setOf_mk_eq_mk_one P Q) _).2 hg

/-- In a discrete group the closure order is equality. -/
theorem closureLE_iff_of_discrete [DiscreteTopology G] (P Q : Subgroup G)
    (c d : DoubleCoset.Quotient (P : Set G) Q) : DoubleCoset.ClosureLE P Q c d ↔ c = d := by
  unfold DoubleCoset.ClosureLE
  rw [closure_discrete]
  refine ⟨fun h => ?_, fun h => h ▸ subset_rfl⟩
  exact (DoubleCoset.out_eq' P Q c).symm.trans (h (DoubleCoset.out_eq' P Q c))

/-- Non-instance: in `C₂` with `P = Q = ⊥`, `[1] ≤ [g]` fails for the generator `g`. -/
theorem not_closureLE_C₂ : ¬ DoubleCoset.ClosureLE (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1)
    (DoubleCoset.mk ⊥ ⊥ (Multiplicative.ofAdd 1)) := by
  rw [closureLE_iff_of_discrete, mk_bot_bot_eq_iff]
  exact one_ne_gen

/-- `C(w) ⊆ G_w`. -/
theorem mem_openAbove_self (P Q : Subgroup G) (g : G) :
    g ∈ DoubleCoset.openAbove P Q (DoubleCoset.mk P Q g) :=
  closureLE_refl P Q _

/-- `x ≤ y` implies `G_y ⊆ G_x` (the source: `x > y` implies `G_x ⊆ G_y`). -/
theorem openAbove_antitone (P Q : Subgroup G) {x y : DoubleCoset.Quotient (P : Set G) Q}
    (hxy : DoubleCoset.ClosureLE P Q x y) :
    DoubleCoset.openAbove P Q y ⊆ DoubleCoset.openAbove P Q x := by
  intro g hg
  simp only [DoubleCoset.openAbove, DoubleCoset.ClosureLE, Set.mem_ofPred_eq] at hg hxy ⊢
  exact hxy.trans ((closure_mono hg).trans_eq closure_closure)

/-- In `C₂` with `P = Q = ⊥`, `G_{[1]} = {1}`. -/
theorem openAbove_C₂ :
    DoubleCoset.openAbove (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) = {1} := by
  ext g
  show DoubleCoset.ClosureLE _ _ (DoubleCoset.mk ⊥ ⊥ 1) (DoubleCoset.mk ⊥ ⊥ g) ↔ g = 1
  rw [closureLE_iff_of_discrete, mk_bot_bot_eq_iff, eq_comm]

/-- `G_R = G` for `R` everything. -/
theorem openAboveUnion_univ (P Q : Subgroup G) :
    DoubleCoset.openAboveUnion P Q Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun g => Set.mem_biUnion (Set.mem_univ _) (mem_openAbove_self P Q g)

/-- `G_∅ = ∅`. -/
theorem openAboveUnion_empty (P Q : Subgroup G) : DoubleCoset.openAboveUnion P Q ∅ = ∅ := by
  simp only [DoubleCoset.openAboveUnion, Set.mem_empty_iff_false, Set.iUnion_of_empty,
    Set.iUnion_empty]

/-- `G_0 = G`, every `w` having `d(w) ≥ 0`. -/
theorem dimensionStratum_zero (P Q : Subgroup G) (d : DoubleCoset.Quotient (P : Set G) Q → ℕ) :
    DoubleCoset.dimensionStratum P Q d 0 = Set.univ :=
  Set.eq_univ_of_forall fun g =>
    Set.mem_biUnion (Nat.zero_le (d (DoubleCoset.mk P Q g))) (mem_openAbove_self P Q g)

/-- `G_{n+1} ⊆ G_n`: the `G_n` decrease. -/
theorem dimensionStratum_antitone (P Q : Subgroup G) (d : DoubleCoset.Quotient (P : Set G) Q → ℕ)
    {n m : ℕ} (h : n ≤ m) :
    DoubleCoset.dimensionStratum P Q d m ⊆ DoubleCoset.dimensionStratum P Q d n :=
  Set.biUnion_subset_biUnion_left fun _ hw => h.trans hw

omit [TopologicalSpace G] in
/-- `C(w)` contains `pgq` for `w = [g]`. -/
theorem mul_mem_toSubMulAction (P Q : Subgroup G) (g : G) {p q : G} (hp : p ∈ P) (hq : q ∈ Q) :
    p * g * q ∈ DoubleCoset.toSubMulAction P Q (DoubleCoset.mk P Q g) :=
  show DoubleCoset.mk P Q (p * g * q) = DoubleCoset.mk P Q g from
    ((DoubleCoset.eq P Q g (p * g * q)).2 ⟨p, hp, q, hq, rfl⟩).symm

/-- Non-instance: the generator of `C₂` is not in `C([1])` for `P = Q = ⊥`. -/
theorem gen_not_mem_toSubMulAction_C₂ : (Multiplicative.ofAdd 1 : C₂) ∉
    DoubleCoset.toSubMulAction (⊥ : Subgroup C₂) ⊥ (DoubleCoset.mk ⊥ ⊥ 1) := fun h =>
  one_ne_gen ((mk_bot_bot_eq_iff _ _).1 (h : DoubleCoset.mk (⊥ : Subgroup C₂) ⊥
    (Multiplicative.ofAdd 1) = DoubleCoset.mk ⊥ ⊥ 1).symm)

end Order

section Induced

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal] (Q : Subgroup G)
  (σ : Representation ℂ (P ⧸ N) U)

/-- `I_G = I`: with `R` everything, every induced function is supported in `G_R = G`. -/
theorem bruhatFiltration_univ : P.bruhatFiltration N Q σ Set.univ = ⊤ :=
  eq_top_iff.2 fun f _ => by
    show Function.support f.1 ⊆ DoubleCoset.openAboveUnion P Q Set.univ
    rw [openAboveUnion_univ]
    exact Set.subset_univ _

/-- `I_∅ = 0`. -/
theorem bruhatFiltration_empty : P.bruhatFiltration N Q σ ∅ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => Subtype.ext ?_
  have hf' : Function.support f.1 ⊆ DoubleCoset.openAboveUnion P Q ∅ := hf
  rw [openAboveUnion_empty] at hf'
  exact Function.support_eq_empty_iff.1 (Set.subset_empty_iff.1 hf')

/-- Each `I_R` is stable under `Q` acting by right translation. -/
theorem bruhatFiltration_stable {R : Set (DoubleCoset.Quotient (P : Set G) Q)}
    {f : P.smoothInductionSpace (P.normalizedInducingRep N σ)}
    (hf : f ∈ P.bruhatFiltration N Q σ R) {q : G} (hq : q ∈ Q) :
    P.normalizedInduction N σ q f ∈ P.bruhatFiltration N Q σ R := by
  show Function.support ((P.normalizedInduction N σ q f : G → U)) ⊆
    DoubleCoset.openAboveUnion P Q R
  intro x hx
  have hxq : x * q ∈ DoubleCoset.openAboveUnion P Q R := hf hx
  simp only [DoubleCoset.openAboveUnion, DoubleCoset.openAbove, Set.mem_iUnion, Set.mem_ofPred_eq,
    mk_mul_right P Q x hq] at hxq ⊢
  exact hxq

/-- `x⁻¹px ∈ x⁻¹Px` acts in `ˣ⁻¹(σδ^{1/2})` as `p` acts in `σδ_P^{1/2}`. -/
theorem conjugateInducingRep_apply (x : G) (p : P) (q : P.map (MulAut.conj x⁻¹ : G →* G))
    (hq : (q : G) = x⁻¹ * p * x) :
    P.conjugateInducingRep N σ x q = P.normalizedInducingRep N σ p := by
  have h : (MulEquiv.subgroupMap (MulAut.conj x⁻¹) P).symm q = p := by
    rw [MulEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [hq, MulEquiv.coe_subgroupMap_apply, map_inv, MulAut.inv_apply,
      MulAut.conj_symm_apply]
  simp only [Subgroup.conjugateInducingRep, Representation.conjugate, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, h]

/-- `x⁻¹px ∈ x⁻¹Px` acts in `ˣ⁻¹(σδ^{1/2})` by `δ_P^{1/2}(p) σ(pN)`. -/
theorem conjugateInducingRep_apply_twist (x : G) (p : P) :
    P.conjugateInducingRep N σ x ⟨x⁻¹ * p * x, p, p.2, by
      simp only [map_inv, MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply]⟩ =
      ((MeasureTheory.Measure.sqrtModularCharacter P p : ℂˣ) : ℂ) • σ (QuotientGroup.mk p) := by
  rw [conjugateInducingRep_apply P N σ x p _ rfl]
  rfl

/-- `ˣ⁻¹(σδ^{1/2})` is the conjugate representation `Representation.conjugate x⁻¹` of
`σδ_P^{1/2}` (one carrier for the notion). -/
theorem conjugateInducingRep_eq_conjugate (x : G) :
    P.conjugateInducingRep N σ x = Representation.conjugate x⁻¹ (P.normalizedInducingRep N σ) :=
  rfl

/-- For `x ∈ P`, `σδ^{1/2}(x⁻¹)` intertwines `ˣ⁻¹(σδ^{1/2})` with `σδ^{1/2}` on
`x⁻¹Px = P`. -/
theorem conjugateInducingRep_of_mem (x : G) (hx : x ∈ P) (p : P) :
    P.normalizedInducingRep N σ ⟨x⁻¹, P.inv_mem hx⟩ ∘ₗ
        P.conjugateInducingRep N σ x ⟨x⁻¹ * p * x, p, p.2, by
          simp only [map_inv, MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply]⟩ =
      P.normalizedInducingRep N σ ⟨x⁻¹ * p * x, P.mul_mem (P.mul_mem (P.inv_mem hx) p.2) hx⟩ ∘ₗ
        P.normalizedInducingRep N σ ⟨x⁻¹, P.inv_mem hx⟩ := by
  rw [conjugateInducingRep_apply P N σ x p _ rfl, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  group

/-- `P` acts on the sections in `J_w` through `σδ_P^{1/2}`, `p ↦ δ_P^{1/2}(p) σ(pN)`. -/
theorem bruhatCellRep_twist (w : DoubleCoset.Quotient (P : Set G) Q)
    (f : (P.normalizedInducingRep N σ).compactSections (DoubleCoset.toSubMulAction P Q w))
    (q : Q) (p : P) (y : DoubleCoset.toSubMulAction P Q w) :
    (P.bruhatCellRep N Q σ w q f).1 (p • y) =
      ((MeasureTheory.Measure.sqrtModularCharacter P p : ℂˣ) : ℂ) •
        σ (QuotientGroup.mk p) ((P.bruhatCellRep N Q σ w q f).1 y) :=
  (P.bruhatCellRep N Q σ w q f).2.2.1 p y

/-- `Q` acts on `J_w` by right translation: `(q·f)(y) = f(yq)`. -/
theorem bruhatCellRep_apply (w : DoubleCoset.Quotient (P : Set G) Q) (q : Q)
    (f : (P.normalizedInducingRep N σ).compactSections (DoubleCoset.toSubMulAction P Q w))
    (y : DoubleCoset.toSubMulAction P Q w) (hy : y.1 * q ∈ DoubleCoset.toSubMulAction P Q w) :
    (P.bruhatCellRep N Q σ w q f).1 y = f.1 ⟨y.1 * q, hy⟩ :=
  rfl

/-- In `J_x`, the element `x⁻¹px ∈ x⁻¹Px ∩ Q` acts on the left through `σδ_P^{1/2}(p)`. -/
theorem bruhatCellInducedRep_law (x : G) (f : _) (q₀ : Q) (p : P) (q : Q)
    (hq : (q : G) = x⁻¹ * p * x) (y : Q) :
    (P.bruhatCellInducedRep N Q σ x q₀ f).1 (q * y) =
      P.normalizedInducingRep N σ p ((P.bruhatCellInducedRep N Q σ x q₀ f).1 y) := by
  have mem : q ∈ (P.map (MulAut.conj x⁻¹ : G →* G)).subgroupOf Q :=
    Subgroup.mem_subgroupOf.2 ⟨p, p.2, by
      simp only [map_inv, MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply, hq]⟩
  refine ((P.bruhatCellInducedRep N Q σ x q₀ f).2.1 ⟨q, mem⟩ y).trans ?_
  show P.conjugateInducingRep N σ x ⟨(q : G), mem⟩ _ = _
  rw [conjugateInducingRep_apply P N σ x p ⟨(q : G), mem⟩ hq]

/-- `Q` acts on `J_x` by right translation: `(q·f)(y) = f(yq)`. -/
theorem bruhatCellInducedRep_apply (x : G) (q y : Q) (f : _) :
    (P.bruhatCellInducedRep N Q σ x q f).1 y = f.1 (y * q) :=
  rfl

end Induced

/-- For `Q = ⊤`, the cell `C([1])` is all of `C₂`. -/
theorem mem_cellC₂ (g : C₂) :
    g ∈ DoubleCoset.toSubMulAction (⊥ : Subgroup C₂) ⊤ (DoubleCoset.mk ⊥ ⊤ 1) :=
  show DoubleCoset.mk (⊥ : Subgroup C₂) ⊤ g = DoubleCoset.mk ⊥ ⊤ 1 from
    (DoubleCoset.eq _ _ _ _).2 ⟨1, Subgroup.one_mem _, g⁻¹, Subgroup.mem_top _,
      by rw [one_mul, mul_inv_cancel]⟩

/-- The indicator of `1` on the cell `C([1]) = C₂`. -/
def deltaOneC₂ : DoubleCoset.toSubMulAction (⊥ : Subgroup C₂) ⊤ (DoubleCoset.mk ⊥ ⊤ 1) → ℂ :=
  fun y => if y.1 = 1 then 1 else 0

/-- The indicator of `1` is a section in `J_{[1]}`. -/
theorem deltaOneC₂_mem : deltaOneC₂ ∈ ((⊥ : Subgroup C₂).normalizedInducingRep ⊥
    (Representation.trivial ℂ _ ℂ)).compactSections
      (DoubleCoset.toSubMulAction (⊥ : Subgroup C₂) ⊤ (DoubleCoset.mk ⊥ ⊤ 1)) := by
  refine ⟨IsLocallyConstant.of_discrete _, fun p y => ?_, Set.univ,
    (Set.toFinite _).isCompact, fun y _ => Set.mem_iUnion.2 ⟨1, ?_⟩⟩
  · rw [Subsingleton.elim p 1, one_smul, map_one, Module.End.one_apply]
  · rw [one_smul]; exact Set.mem_univ _

/-- In `J_{[1]}` the generator `g` of `Q = ⊤` moves the indicator of `1` to the indicator
of `g`, which vanishes at `1` (the trivial action would give `1`). -/
theorem bruhatCellRep_C₂_apply :
    ((⊥ : Subgroup C₂).bruhatCellRep ⊥ ⊤ (Representation.trivial ℂ _ ℂ)
      (DoubleCoset.mk ⊥ ⊤ 1) genTop ⟨deltaOneC₂, deltaOneC₂_mem⟩).1 ⟨1, mem_cellC₂ 1⟩ = 0 := by
  show (if (1 : C₂) * Multiplicative.ofAdd 1 = 1 then (1 : ℂ) else 0) = 0
  exact if_neg (by decide)

/-- The `Q`-action on `J_{[1]}` is not trivial: `g` does not fix the indicator of `1`. -/
theorem bruhatCellRep_C₂_ne :
    (⊥ : Subgroup C₂).bruhatCellRep ⊥ ⊤ (Representation.trivial ℂ _ ℂ)
      (DoubleCoset.mk ⊥ ⊤ 1) genTop ⟨deltaOneC₂, deltaOneC₂_mem⟩ ≠
      ⟨deltaOneC₂, deltaOneC₂_mem⟩ := fun h => by
  have := congrArg (fun f => f.1 ⟨1, mem_cellC₂ 1⟩) h
  simp only at this
  rw [bruhatCellRep_C₂_apply] at this
  exact zero_ne_one (this.trans (if_pos rfl))

/-- The indicator of `1` on `Q = ⊤ ≤ C₂`. -/
def deltaOneTop : (⊤ : Subgroup C₂) → ℂ := fun y => if y.1 = 1 then 1 else 0

/-- The indicator of `1` lies in `J_1 = c-Ind_{⊥}^{Q} 1` (degenerate case `P = N = ⊥`, `x = 1`:
the compactly supported functions on `Q`). -/
theorem deltaOneTop_mem : deltaOneTop ∈ (((⊥ : Subgroup C₂).map
    (MulAut.conj (1 : C₂)⁻¹ : C₂ →* C₂)).subgroupOf ⊤).inducedSpace
    (((⊥ : Subgroup C₂).conjugateInducingRep ⊥ (Representation.trivial ℂ _ ℂ) 1).comp
      ((Subgroup.subtype ⊤ |>.comp (((⊥ : Subgroup C₂).map
        (MulAut.conj (1 : C₂)⁻¹ : C₂ →* C₂)).subgroupOf ⊤).subtype).codRestrict
        _ fun h => h.2)) := by
  refine ⟨fun ⟨p, hp⟩ y => ?_, ⟨⊥, isOpen_discrete _, fun y k hk => ?_⟩, Set.univ,
    (Set.toFinite _).isCompact, fun y _ => ⟨1, Subgroup.one_mem _, y, Set.mem_univ _, one_mul y⟩⟩
  · obtain rfl : p = 1 := by
      rw [Subgroup.mem_subgroupOf, Subgroup.map_bot, Subgroup.mem_bot] at hp
      exact Subtype.ext hp
    rw [show (⟨1, hp⟩ : ((⊥ : Subgroup C₂).map
      (MulAut.conj (1 : C₂)⁻¹ : C₂ →* C₂)).subgroupOf ⊤) = 1 from rfl, map_one,
      Subgroup.coe_one, one_mul, Module.End.one_apply]
  · rw [Subgroup.mem_bot] at hk
    rw [hk, mul_one]

/-- In `J_1` for `P = N = ⊥`, `Q = ⊤ ≤ C₂`, the generator `g` moves the indicator of `1`
to the indicator of `g`, which vanishes at `1` (the trivial action would give `1`). -/
theorem bruhatCellInducedRep_C₂_apply :
    ((⊥ : Subgroup C₂).bruhatCellInducedRep ⊥ ⊤ (Representation.trivial ℂ _ ℂ) 1 genTop
      ⟨deltaOneTop, deltaOneTop_mem⟩).1 1 = 0 := by
  show (if (1 : C₂) * Multiplicative.ofAdd 1 = 1 then (1 : ℂ) else 0) = 0
  exact if_neg (by decide)

section Modulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- Agreement with `haarScalarFactor`: when `x` centralises `N_α` (`β = α`), `δ_α(x)` is the
scalar relating the two measures, `haarScalarFactor μ_β μ_α`. -/
theorem conjModulus_eq_haarScalarFactor (Nα : Subgroup G) (x : G)
    (hx : Nα.map (MulAut.conj x : G →* G) = Nα) (hcomm : ∀ n ∈ Nα, x * n = n * x)
    (μ ν : Measure Nα) [IsHaarMeasure μ] [IsHaarMeasure ν] :
    Nα.conjModulus Nα x hx μ ν = haarScalarFactor ν μ := by
  unfold Subgroup.conjModulus
  exact haarScalarFactor_map_of_eq_id _ (fun n => Subtype.ext (by
    show x * (n : G) * x⁻¹ = (n : G)
    rw [hcomm n n.2, mul_inv_cancel_right])) μ ν

/-- If `wα = α` and `Ad x` is trivial on `N_α`, then `δ_α(x) = 1`. -/
theorem conjModulus_of_commute (Nα : Subgroup G) (x : G)
    (hx : Nα.map (MulAut.conj x : G →* G) = Nα) (hcomm : ∀ n ∈ Nα, x * n = n * x)
    (μ : Measure Nα) [IsHaarMeasure μ] : Nα.conjModulus Nα x hx μ μ = 1 := by
  rw [conjModulus_eq_haarScalarFactor Nα x hx hcomm, haarScalarFactor_self]

/-- Normalisation: for central `x` and `μ_β = c μ_α`, `δ_α(x) = c` (`d(xnx⁻¹) = c dn`). -/
theorem conjModulus_smul (Nα : Subgroup G) (x : G) (hx : Nα.map (MulAut.conj x : G →* G) = Nα)
    (hcomm : ∀ n ∈ Nα, x * n = n * x) (μ : Measure Nα) [IsHaarMeasure μ] [LocallyCompactSpace Nα]
    (c : ℝ≥0) [IsHaarMeasure (c • μ)] : Nα.conjModulus Nα x hx μ (c • μ) = c := by
  rw [conjModulus_eq_haarScalarFactor Nα x hx hcomm, haarScalarFactor_smul, haarScalarFactor_self,
    smul_eq_mul, mul_one]

end Modulus

section Weyl

variable {G : Type*} [Group G]

/-- `M ⊆ W(σ)`'s preimage: `m ∈ M` gives `mσ ≅ σ` via `σ(m)` (so `W(σ)` is taken up to `M`). -/
theorem mem_weylStabilizer_of_mem (M : Subgroup G) (σ : Representation ℂ M U) {m : G}
    (hm : m ∈ M) : m ∈ M.weylStabilizer σ := by
  refine ⟨Subgroup.le_normalizer hm, ⟨Representation.Equiv.mk (LinearEquiv.ofLinearMap
    (σ ⟨m, hm⟩) (σ ⟨m, hm⟩⁻¹) ?_ ?_) fun g => ?_⟩⟩
  · rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id]
  · rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id]
  · show σ ⟨m, hm⟩ ∘ₗ σ _ = σ g ∘ₗ σ ⟨m, hm⟩
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    show m * (m⁻¹ * (g : G) * m⁻¹⁻¹) = (g : G) * m
    group

/-- If `W(Θ,Θ) = N_G(M)/M` is trivial, every `σ` is regular. -/
theorem isWeylRegular_of_normalizer_le (M : Subgroup G) (σ : Representation ℂ M U)
    (h : Subgroup.normalizer (M : Set G) ≤ M) : M.IsWeylRegular σ := by
  intro n hn
  obtain ⟨hn', -⟩ := hn
  exact h hn'

/-- In `C₂` with `M = ⊥`, the generator stabilises the trivial representation. -/
theorem gen_mem_weylStabilizer_C₂ : (Multiplicative.ofAdd 1 : C₂) ∈
    (⊥ : Subgroup C₂).weylStabilizer (Representation.trivial ℂ (⊥ : Subgroup C₂) ℂ) := by
  refine ⟨Subgroup.mem_normalizer_iff''.2 fun h => ?_,
    ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun g => ?_⟩⟩
  · rw [mul_comm _ h, inv_mul_cancel_right]
  · ext
    simp only [LinearEquiv.refl_toLinearMap, map_inv, MonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.codRestrict_apply, MonoidHom.coe_coe, MulAut.coe_inv, Subgroup.coe_subtype,
      MulAut.conj_symm_apply, inv_mul_cancel_comm, Subtype.coe_eta, isTrivial_def,
      LinearMap.comp_id, LinearMap.id_coe, id_eq]

/-- Non-instance: the trivial representation of `⊥ ≤ C₂` is not regular (`W(σ) = C₂ ≠ 1`). -/
theorem not_isWeylRegular_C₂ :
    ¬ (⊥ : Subgroup C₂).IsWeylRegular (Representation.trivial ℂ (⊥ : Subgroup C₂) ℂ) :=
  fun h => one_ne_gen (Subgroup.mem_bot.1 (h _ gen_mem_weylStabilizer_C₂)).symm

/-- Test, non-instance: in `D₃ ≅ S₃` with `M = C₃` its rotations and `σ` the faithful character,
the reflection `s` normalises `M` but is not in `W(σ)`'s preimage: `sσ = σ⁻¹ ≇ σ`
(`s⁻¹ r s = r⁻¹`). -/
theorem sr_not_mem_weylStabilizer_D₃ :
    DihedralGroup.sr 0 ∉ rotD₃.range.weylStabilizer chiD₃ := by
  rintro ⟨hn, ⟨e⟩⟩
  have h := IntertwiningMap.isIntertwining (f := e.toIntertwiningMap)
    (g := ⟨DihedralGroup.r 1, Multiplicative.ofAdd 1, rfl⟩) (v := 1)
  rw [MonoidHom.comp_apply, chiD₃_apply' _ (-1) rfl, chiD₃_apply' _ 1 rfl] at h
  rw [mul_one, ← mul_one (ZMod.stdAddChar (-1 : ZMod 3)), ← smul_eq_mul, map_smul,
    smul_eq_mul] at h
  have he : e.toIntertwiningMap 1 ≠ 0 := fun h0 =>
    one_ne_zero (e.toLinearEquiv.injective (h0.trans (map_zero e.toLinearEquiv).symm))
  exact absurd (ZMod.injective_stdAddChar (mul_right_cancel₀ he h)) (by decide)

/-- `s` does normalise the rotations, so `sr_not_mem_weylStabilizer_D₃` is the isomorphism
condition failing, not the normaliser condition. -/
theorem sr_mem_normalizer_D₃ :
    DihedralGroup.sr 0 ∈ Subgroup.normalizer (rotD₃.range : Set (DihedralGroup 3)) := by
  refine Subgroup.mem_normalizer_iff''.2 fun h => ?_
  rw [DihedralGroup.inv_sr]
  rcases h with i | i
  · refine iff_of_true ⟨Multiplicative.ofAdd i, rfl⟩ ⟨Multiplicative.ofAdd (-i), ?_⟩
    show DihedralGroup.r (-i) = DihedralGroup.sr 0 * DihedralGroup.r i * DihedralGroup.sr 0
    rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, zero_add, zero_sub]
  · refine iff_of_false (fun ⟨j, hj⟩ => ?_) fun ⟨j, hj⟩ => ?_
    · cases (show DihedralGroup.r j.toAdd = _ from hj)
    · rw [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr] at hj
      cases (show DihedralGroup.r j.toAdd = _ from hj)

end Weyl

end GeometricLemmaSanity
