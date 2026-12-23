import Canon.RepresentationTheory.Smooth.IwahoriHecke
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Module

namespace IwahoriHeckeSanity

/-- `dim Q/(P ∩ Q) + dim P = dim Q` for `P ≤ Q`. -/
theorem finrank_quotient_comap_subtype_add {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {P Q : Submodule K W} (h : P ≤ Q) :
    finrank K (Q ⧸ P.comap Q.subtype) + finrank K P = finrank K Q := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- In `G ⧸ ⊥` the representative of `g` is `g`. -/
theorem out_mk_bot {G : Type*} [Group G] (g : G) :
    (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)).out = g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (s := (⊥ : Subgroup G)) g
  have h1 : (h : G) = 1 := Subgroup.mem_bot.1 h.2
  rw [e, h1, mul_one]

/-- `G → G ⧸ ⊥` is injective. -/
theorem mk_injective_bot {G : Type*} [Group G] :
    Function.Injective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) := fun a b h => by
  rw [← out_mk_bot a, ← out_mk_bot b]; exact congrArg Quotient.out h

/-- `G → G ⧸ ⊥` is bijective. -/
theorem mk_bijective_bot {G : Type*} [Group G] :
    Function.Bijective (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) :=
  ⟨mk_injective_bot, QuotientGroup.mk_surjective⟩

/-- `⊥ t ⊥ = {t}`. -/
theorem doubleCoset_bot {G : Type*} [Group G] (t : G) :
    DoubleCoset.doubleCoset t ((⊥ : Subgroup G) : Set G) ((⊥ : Subgroup G) : Set G) = {t} := by
  simp [DoubleCoset.doubleCoset, Subgroup.coe_bot]

/-- A sum over `β` of a function vanishing off the range of an injective `g` is the sum over the
source of `g`. -/
theorem finsum_eq_finsum_comp_of_support_subset {α β M : Type*} [AddCommMonoid M] {g : α → β}
    (hg : Function.Injective g) (F : β → M) (h : Function.support F ⊆ Set.range g) :
    ∑ᶠ y, F y = ∑ᶠ u, F (g u) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

/-- A function vanishing off two distinct points sums to its two values. -/
theorem finsum_eq_add_of_support_pair {α M : Type*} [AddCommMonoid M] [DecidableEq α] {a b : α}
    (hab : a ≠ b) (F : α → M) (h : ∀ y, y ≠ a → y ≠ b → F y = 0) : ∑ᶠ y, F y = F a + F b := by
  rw [finsum_eq_sum_of_support_subset (s := {a, b}) F fun y hy => by
    by_contra h'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h'
    exact hy (h y h'.1 h'.2), Finset.sum_pair hab]

/-- `⊤ t ⊤ = G`. -/
theorem mem_doubleCoset_top {G : Type*} [Group G] (t x : G) :
    x ∈ DoubleCoset.doubleCoset t ((⊤ : Subgroup G) : Set G) ((⊤ : Subgroup G) : Set G) :=
  DoubleCoset.mem_doubleCoset.2 ⟨x * t⁻¹, Subgroup.mem_top _, 1, Subgroup.mem_top _, by group⟩

section Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] {Ω : Type*} [CommRing Ω]

omit [TopologicalSpace G] in
/-- For `I = ⊥` on a finite group, `(f * g)(x) = Σ_y f(y) g(y⁻¹x)`. -/
theorem conv_bot [Fintype G] (f g : G → Ω) (x : G) :
    (⊥ : Subgroup G).sphericalConvolution f g x = ∑ y, f y * g (y⁻¹ * x) := by
  rw [Subgroup.sphericalConvolution, ← finsum_comp_equiv (Equiv.ofBijective
    (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) mk_bijective_bot), finsum_eq_sum_of_fintype]
  simp only [Equiv.ofBijective_apply, out_mk_bot]

omit [TopologicalSpace G] in
/-- For `K = ⊤`, the convolution of two constant functions is their product. -/
theorem conv_top (f g : G → Ω) (hf : ∀ a b, f a = f b) (hg : ∀ a b, g a = g b) (x : G) :
    (⊤ : Subgroup G).sphericalConvolution f g x = f x * g x := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : Unique (G ⧸ (⊤ : Subgroup G)) := uniqueOfSubsingleton (QuotientGroup.mk 1)
  rw [Subgroup.sphericalConvolution, finsum_unique, hf _ x, hg _ x]

/-- A `⊤`-bi-invariant function is constant. -/
theorem const_of_mem_top (f : G → Ω) (hf : f ∈ (⊤ : Subgroup G).sphericalHeckeAlgebra Ω)
    (a b : G) : f a = f b := by
  simpa using hf.2.1 (a * b⁻¹) (Subgroup.mem_top _) b

/-- On a finite discrete group every `K`-bi-invariant function lies in `H_K`. -/
theorem mem_sphericalHeckeAlgebra_of_finite [DiscreteTopology G] [Finite G] (K : Subgroup G)
    (f : G → Ω) (hl : ∀ k ∈ K, ∀ g, f (k * g) = f g) (hr : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    f ∈ K.sphericalHeckeAlgebra Ω :=
  ⟨⟨IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _), ⊥,
    isOpen_discrete _, fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩, hl, hr⟩

/-- On a finite discrete commutative group every function is central in `H_⊥`. -/
theorem mem_heckeCenter_bot_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype G] (z : G → Ω) : z ∈ (⊥ : Subgroup G).heckeCenter Ω := by
  refine ⟨mem_sphericalHeckeAlgebra_of_finite ⊥ z (fun k hk g => by rw [Subgroup.mem_bot.1 hk,
    one_mul]) (fun k hk g => by rw [Subgroup.mem_bot.1 hk, mul_one]), fun f _ => funext fun x => ?_⟩
  rw [conv_bot, conv_bot]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun y => ?_
  show z y * f (y⁻¹ * x) = f (y⁻¹ * x) * z ((y⁻¹ * x)⁻¹ * x)
  rw [show (y⁻¹ * x)⁻¹ * x = y by rw [mul_inv_rev, inv_inv, mul_assoc, mul_comm y x,
    inv_mul_cancel_left]]
  exact mul_comm _ _

omit [TopologicalSpace G] in
/-- `z ∗ 1_⊥ = z` for `I = K = ⊥`. -/
theorem bernsteinMap_bot_bot [Fintype G] (z : G → Ω) : (⊥ : Subgroup G).bernsteinMap ⊥ z = z := by
  funext x
  rw [Subgroup.bernsteinMap, conv_bot, Finset.sum_eq_single x]
  · simp [Subgroup.coe_bot]
  · intro y _ hy
    simp [Subgroup.coe_bot, inv_mul_eq_one, hy]
  · simp

omit [TopologicalSpace G] in
/-- For `I = ⊥ ≤ K = ⊤` on a finite group, the Bernstein map is the total mass: `z ∗ 1_G = Σ z`. -/
theorem bernsteinMap_bot_top_apply [Fintype G] (z : G → Ω) (x : G) :
    (⊥ : Subgroup G).bernsteinMap ⊤ z x = ∑ y, z y := by
  rw [Subgroup.bernsteinMap, conv_bot]
  simp only [Subgroup.coe_top, Set.indicator_univ, Pi.one_apply, mul_one]

omit [TopologicalSpace G] in
/-- For `I = K = ⊤`, the Bernstein map fixes constant functions. -/
theorem bernsteinMap_top_top (f : G → Ω) (hf : ∀ a b, f a = f b) (x : G) :
    (⊤ : Subgroup G).bernsteinMap ⊤ f x = f x := by
  rw [Subgroup.bernsteinMap, conv_top _ _ hf (fun a b => by simp [Subgroup.coe_top]) x]
  simp [Subgroup.coe_top]

omit [TopologicalSpace G] in
/-- For `I = ⊥` on any group, `(f * g)(x) = Σᶠ_y f(y) g(y⁻¹x)`. -/
theorem conv_bot' (f g : G → Ω) (x : G) :
    (⊥ : Subgroup G).sphericalConvolution f g x = ∑ᶠ y, f y * g (y⁻¹ * x) := by
  rw [Subgroup.sphericalConvolution, ← finsum_comp_equiv (Equiv.ofBijective
    (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) mk_bijective_bot)]
  simp only [Equiv.ofBijective_apply, out_mk_bot]

omit [TopologicalSpace G] in
/-- For `I = ⊥` on any group, `(f * g)(x) = Σᶠ_u f(xu⁻¹) g(u)`. -/
theorem conv_bot_right (f g : G → Ω) (x : G) :
    (⊥ : Subgroup G).sphericalConvolution f g x = ∑ᶠ u, f (x * u⁻¹) * g u := by
  rw [conv_bot']
  refine (finsum_comp_equiv ((Equiv.inv G).trans (Equiv.mulLeft x))).symm.trans
    (finsum_congr fun u => ?_)
  change f (x * u⁻¹) * g ((x * u⁻¹)⁻¹ * x) = _
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

omit [TopologicalSpace G] in
/-- `z ∗ 1_⊥ = z` for `I = K = ⊥`, on any group. -/
theorem bernsteinMap_bot_bot' (z : G → Ω) : (⊥ : Subgroup G).bernsteinMap ⊥ z = z := by
  funext x
  rw [Subgroup.bernsteinMap, conv_bot', finsum_eq_single _ x fun y hy => by
    simp [Subgroup.coe_bot, inv_mul_eq_one, hy]]
  simp [Subgroup.coe_bot]

/-- On a discrete group every compactly supported function lies in `H_⊥`. -/
theorem mem_sphericalHeckeAlgebra_bot [DiscreteTopology G] (f : G → Ω) (hf : HasCompactSupport f) :
    f ∈ (⊥ : Subgroup G).sphericalHeckeAlgebra Ω :=
  ⟨⟨hf, ⊥, isOpen_discrete _, fun g k hk => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩,
    fun k hk g => by rw [Subgroup.mem_bot.1 hk, one_mul],
    fun k hk g => by rw [Subgroup.mem_bot.1 hk, mul_one]⟩

/-- On a commutative group every element of `H_⊥` is central in `H_⊥`. -/
theorem mem_heckeCenter_bot_of_comm {G : Type*} [CommGroup G] [TopologicalSpace G] (z : G → Ω)
    (hz : z ∈ (⊥ : Subgroup G).sphericalHeckeAlgebra Ω) : z ∈ (⊥ : Subgroup G).heckeCenter Ω := by
  refine ⟨hz, fun f _ => funext fun x => ?_⟩
  rw [conv_bot', conv_bot_right]
  refine finsum_congr fun y => ?_
  rw [mul_comm (z y), mul_comm x]

end Convolution

/-- `C₂ = ℤ/2`, multiplicatively, discrete. -/
abbrev C2 := Multiplicative (ZMod 2)

instance : DiscreteTopology C2 := ⟨rfl⟩

/-- The generator of `C₂`, playing `λ(p)`. -/
def tC2 : C2 := Multiplicative.ofAdd 1

/-- `S₃`, discrete. -/
abbrev S3 := Equiv.Perm (Fin 3)

instance : TopologicalSpace S3 := ⊥

instance : DiscreteTopology S3 := ⟨rfl⟩

/-- `C₃ = ℤ/3`, multiplicatively, and its generator. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- The generator of `ℤ/3`. -/
def t3 : Z3 := Multiplicative.ofAdd 1

section Trace

variable {Λ Γ W : Type*} [Field Λ] [Group Γ] [AddCommGroup W] [Module Λ W]
  {ρ : Representation Λ Γ W} {I : Subgroup Γ}

/-- If `g` acts on `V` by a scalar `c`, it acts on every `gr_k` by `c`. -/
theorem graded_eq_of_eq_smul (F : ρ.AdmissibleFiltration I) (k : Fin F.length) (g : Γ) (c : Λ)
    (h : ρ g = c • 1) : F.graded k g = c • 1 := by
  apply Submodule.linearMap_qext
  ext w
  change Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype)
      ((Representation.subrepresentation ρ (F.step k.succ) (F.le_comap k.succ) g) w) =
    c • Submodule.Quotient.mk (p := (F.step k.castSucc).comap (F.step k.succ).subtype) w
  rw [← Submodule.Quotient.mk_smul]
  congr 1
  ext
  simp [h]

/-- If `Φ` acts by a scalar `c` then `Tr^ss(Φ) = Σ_k c · dim gr_k^I`. -/
theorem semisimpleTrace_eq_of_eq_smul [CharZero Λ] [FiniteDimensional Λ W] [I.Normal]
    (F : ρ.AdmissibleFiltration I) (Φ : Γ) (c : Λ) (h : ρ Φ = c • 1) :
    F.semisimpleTrace Φ =
      ∑ k, c * finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hg := graded_eq_of_eq_smul F k Φ c h
  have hi : (F.graded k).toInvariants I Φ = c • 1 := by
    ext ⟨x, hx⟩
    simp [hg]
  rw [hi, map_smul, LinearMap.trace_one, smul_eq_mul]

/-- On the zero space every semi-simple trace vanishes. -/
theorem semisimpleTrace_of_subsingleton [CharZero Λ] [Subsingleton W] [I.Normal]
    (F : ρ.AdmissibleFiltration I) (Φ : Γ) : F.semisimpleTrace Φ = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∀ {P Q : Submodule Λ W} (x y : Q ⧸ P.comap Q.subtype), x = y := fun x y =>
    Submodule.Quotient.induction_on _ x fun a => Submodule.Quotient.induction_on _ y fun b =>
      congrArg _ (Subsingleton.elim a b)
  have hz : (F.graded k).toInvariants I Φ = 0 := LinearMap.ext fun x => Subtype.ext (this _ _)
  rw [hz, map_zero]

/-- If `I` acts trivially on `gr_k`, then `dim gr_k^I + dim V_k = dim V_{k+1}`. -/
theorem finrank_invariants_of_trivial [FiniteDimensional Λ W] (F : ρ.AdmissibleFiltration I)
    (k : Fin F.length) (h : ∀ g ∈ I, F.graded k g = 1) :
    finrank Λ (Representation.invariants ((F.graded k).comp I.subtype)) +
      finrank Λ (F.step k.castSucc) = finrank Λ (F.step k.succ) := by
  have htop : Representation.invariants ((F.graded k).comp I.subtype) = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true, Representation.mem_invariants]
    rintro ⟨g, hg⟩
    simp [h g hg]
  rw [htop, finrank_top]
  exact finrank_quotient_comap_subtype_add (F.monotone (Fin.castSucc_le_succ k))

/-- The filtration `0 ⊂ W` with trivial inertia `⊥`. -/
def oneStep (σ : Representation Λ Γ W) : σ.AdmissibleFiltration ⊥ where
  length := 1
  step := ![⊥, ⊤]
  monotone := Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; simp
  step_zero := rfl
  step_last := rfl
  le_comap k g := by fin_cases k <;> simp
  finite_quotient := ⟨⊥, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
    fun n hn k v _ => by simp [Subgroup.mem_bot.1 hn]⟩

/-- `Tr^ss(Φ) = c · dim W` for the one-step filtration and `Φ` acting by `c`. -/
theorem oneStep_semisimpleTrace [CharZero Λ] [FiniteDimensional Λ W] (σ : Representation Λ Γ W)
    (Φ : Γ) (c : Λ) (h : σ Φ = c • 1) : (oneStep σ).semisimpleTrace Φ = c * finrank Λ W := by
  rw [semisimpleTrace_eq_of_eq_smul _ Φ c h]
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  have hq := finrank_invariants_of_trivial (oneStep σ) (0 : Fin 1) fun g hg => by
    rw [Subgroup.mem_bot.1 hg]; exact map_one _
  rw [show finrank Λ ((oneStep σ).step (Fin.castSucc (0 : Fin 1))) = 0 from finrank_bot Λ W,
    show finrank Λ ((oneStep σ).step (Fin.succ (0 : Fin 1))) = finrank Λ W from finrank_top Λ W,
    add_zero] at hq
  rw [hq]

end Trace

/-- The group `ℤ`, multiplicatively, with `Φ = 1` acting on `ℚ` by `2`. -/
def twoRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun g := ((2 : ℚ) ^ Multiplicative.toAdd g) • 1
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [zpow_add₀ (two_ne_zero' ℚ)]; ring

/-- The stalk `ℚ(2)[-j]`: `ℚ` with `Φ = 2`, concentrated in degree `j`. -/
noncomputable def stalk (j : ℤ) : CochainComplex (Rep.{0} ℚ (Multiplicative ℤ)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj (Rep.of twoRep)

theorem subsingleton_homology {j i : ℤ} (h : i ≠ j) : Subsingleton ((stalk j).homology i).V := by
  have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) j
    (Rep.of twoRep) i h
  refine ⟨fun a b => ?_⟩
  have e := hz.eq_of_src (𝟙 _) 0
  have ha := congr(Rep.Hom.hom $e a)
  have hb := congr(Rep.Hom.hom $e b)
  simp only [Rep.hom_id, Rep.zero_hom] at ha hb
  exact ha.trans hb.symm

/-- `Σ_i (-1)^i Tr^ss(Φ; H^i(ℚ(2)[-j])) = (-1)^j · 2`. -/
theorem stalkTrace_of_eq (C : CochainComplex (Rep.{0} ℚ (Multiplicative ℤ)) ℤ) (j : ℤ)
    (hC : C = stalk j) : ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
      (oneStep (C.homology i).ρ).semisimpleTrace (Multiplicative.ofAdd 1) =
      (j.negOnePow : ℤ) • (2 : ℚ) := by
  subst hC
  rw [finsum_eq_single _ j fun i hi => by
    have := subsingleton_homology hi
    rw [semisimpleTrace_of_subsingleton, smul_zero]]
  let e : (stalk j).homology j ≅ Rep.of twoRep :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) j (Rep.of twoRep)
  let l := (Representation.equivOfIso e).toLinearEquiv
  have : FiniteDimensional ℚ ((stalk j).homology j).V := LinearEquiv.finiteDimensional l.symm
  have h2 : ((stalk j).homology j).ρ (Multiplicative.ofAdd 1) = (2 : ℚ) • 1 := by
    refine LinearMap.ext fun v => l.injective ?_
    have hi := Representation.IntertwiningMap.isIntertwining _ _ e.hom.hom
      (Multiplicative.ofAdd 1) v
    change e.hom.hom _ = e.hom.hom ((2 : ℚ) • v)
    rw [hi, map_smul]
    simp [twoRep]
  have hf : finrank ℚ (Rep.of twoRep).V = 1 := Module.finrank_self ℚ
  rw [oneStep_semisimpleTrace _ _ 2 h2, l.finrank_eq, hf]
  simp

open Classical in
/-- `Ψ` on the Iwahori orbits of `ℤ/3` (`I = ⊥`): `ℚ(2)` in degree `0` at the orbit of `t⁻¹`,
`ℚ(2)[-1]` at every other orbit. -/
noncomputable def stalkAt (v : DoubleCoset.Quotient ((⊥ : Subgroup Z3) : Set Z3)
    ((⊥ : Subgroup Z3) : Set Z3)) : CochainComplex (Rep.{0} ℚ (Multiplicative ℤ)) ℤ :=
  stalk (if v = DoubleCoset.mk ⊥ ⊥ t3⁻¹ then 0 else 1)

/-- The spherical base change used in the test: `f ↦ (x ↦ f(1))`. -/
def evalOne : (C2 → ℚ) → C2 → ℚ := fun f _ => f 1

/-- The spherical base change of the split-place model: `bK(f)(x) = f(1, x)`. -/
def evalFst : (C2 × C2 → ℚ) → C2 → ℚ := fun f x => f (1, x)

/-- The infinite dihedral group `D∞ = DihedralGroup 0`, discrete: the affine Weyl group of `PGL_2`
(the Iwahori–Hecke algebra of `PGL_2` at `q = 1`). -/
abbrev DInf := DihedralGroup 0

instance : TopologicalSpace DInf := ⊥

instance : DiscreteTopology DInf := ⟨rfl⟩

open DihedralGroup

/-- The finite Weyl group `K = {1, sr 0}` of `D∞`, playing the hyperspecial `K ⊇ I = ⊥`. -/
def KInf : Subgroup DInf where
  carrier := {1, sr 0}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [sr_mul_sr]
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp [inv_sr]

/-- `GL_1(F)/𝒪_F^× ≅ ℤ` (the valuation), multiplicatively, discrete. -/
abbrev TZ := Multiplicative ℤ

/-- The norm of the unramified extension of degree 2 on valuations: `n ↦ 2n`. -/
def dbl (u : TZ) : TZ := u ^ 2

/-- The unramified base change of degree 2 for `GL_1` (`H_K = H_I = ℚ[ℤ]`): pushforward along the
norm `n ↦ 2n`, `b(z)(x) = z(x/2)` for `x` even and `0` for `x` odd. -/
noncomputable def normPush (z : TZ → ℚ) : TZ → ℚ := Function.extend dbl z 0

/-- `x ∈ K` iff `x = 1` or `x = sr 0`. -/
theorem mem_KInf (x : DInf) : x ∈ KInf ↔ x = 1 ∨ x = sr 0 := Iff.rfl

/-- `K r(1) K = {r 1, r (-1), sr 1, sr (-1)}` in `D∞`. -/
theorem mem_doubleCoset_KInf (x : DInf) :
    x ∈ DoubleCoset.doubleCoset (r 1) (KInf : Set DInf) KInf ↔
      x = r 1 ∨ x = r (-1) ∨ x = sr 1 ∨ x = sr (-1) := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases (mem_KInf a).1 ha with rfl | rfl <;> rcases (mem_KInf b).1 hb with rfl | rfl <;>
      simp [r_mul_sr, sr_mul_r, sr_mul_sr]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp⟩
    · exact ⟨sr 0, Or.inr rfl, sr 0, Or.inr rfl, by simp [sr_mul_r, sr_mul_sr]⟩
    · exact ⟨sr 0, Or.inr rfl, 1, Or.inl rfl, by simp [sr_mul_r]⟩
    · exact ⟨1, Or.inl rfl, sr 0, Or.inr rfl, by simp [r_mul_sr]⟩

/-- `r 1 ≠ r (-1)` in `D∞`. -/
theorem r_one_ne_r_neg_one : (r 1 : DInf) ≠ r (-1) := by decide

/-- `n ↦ 2n` is injective. -/
theorem dbl_injective : Function.Injective dbl := fun u v h => by
  have h' := congrArg Multiplicative.toAdd h
  simp only [dbl, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h'
  exact Multiplicative.toAdd.injective (by omega)

/-- `n ↦ 2n` is a homomorphism: `-2u + 2v = 2(-u + v)`. -/
theorem dbl_inv_mul (u v : TZ) : (dbl u)⁻¹ * dbl v = dbl (u⁻¹ * v) := by
  simp only [dbl, mul_pow, inv_pow]

/-- `b(z)(2u) = z(u)`. -/
theorem normPush_dbl (z : TZ → ℚ) (u : TZ) : normPush z (dbl u) = z u :=
  dbl_injective.extend_apply z 0 u

/-- `b(z)(x) = 0` for `x` odd. -/
theorem normPush_of_not {x : TZ} (hx : ∀ u, dbl u ≠ x) (z : TZ → ℚ) : normPush z x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hx u hu

/-- `b` preserves compact support. -/
theorem hasCompactSupport_normPush {z : TZ → ℚ} (hz : HasCompactSupport z) :
    HasCompactSupport (normPush z) :=
  HasCompactSupport.intro (hz.isCompact.image continuous_of_discreteTopology) fun x hx => by
    by_cases h : ∃ u, dbl u = x
    · obtain ⟨u, rfl⟩ := h
      rw [normPush_dbl]
      exact image_eq_zero_of_notMem_tsupport fun hu => hx ⟨u, hu, rfl⟩
    · simp only [not_exists] at h
      exact normPush_of_not h z

/-- Non-instance: in `H_⊥(S₃)` the indicator of the transposition `(0 1)` is not central: it does
not commute with the indicator of `(1 2)`. -/
theorem not_mem_heckeCenter_swap :
    (fun y : S3 => if y = Equiv.swap 0 1 then (1 : ℚ) else 0) ∉
      (⊥ : Subgroup S3).heckeCenter ℚ := by
  rintro ⟨-, h⟩
  have key := congrFun (h (fun y => if y = Equiv.swap 1 2 then 1 else 0)
    (mem_sphericalHeckeAlgebra_of_finite ⊥ _ (fun k hk g => by rw [Subgroup.mem_bot.1 hk, one_mul])
      (fun k hk g => by rw [Subgroup.mem_bot.1 hk, mul_one]))) (Equiv.swap 0 1 * Equiv.swap 1 2)
  rw [conv_bot, conv_bot] at key
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at key
  split_ifs at key with h1 h2 <;>
    first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | norm_num at key

/-- Instance: on the commutative group `C₂` every function is central in `H_⊥`. -/
theorem mem_heckeCenter_C2 (z : C2 → ℚ) : z ∈ (⊥ : Subgroup C2).heckeCenter ℚ :=
  mem_heckeCenter_bot_comm z

/-- Normalisation `vol(I) = 1`: for `⊥ ≤ ⊤` in `C₂`, `1_K ∗ 1_K = [K : I] 1_K = 2`. -/
theorem bernsteinMap_bot_top_one (x : C2) :
    (⊥ : Subgroup C2).bernsteinMap ⊤ (fun _ => (1 : ℚ)) x = 2 := by
  norm_num [Subgroup.bernsteinMap, conv_bot, Subgroup.coe_top]

/-- The Bernstein map sends the unit `1_I` of `H_I` to the unit `1_K` of `H_K` (`⊥ ≤ ⊤` in `C₂`). -/
theorem bernsteinMap_bot_top_unit :
    (⊥ : Subgroup C2).bernsteinMap ⊤ (((⊥ : Subgroup C2) : Set C2).indicator 1) =
      ((⊤ : Subgroup C2) : Set C2).indicator (1 : C2 → ℚ) := by
  funext x
  simp [Subgroup.bernsteinMap, conv_bot, Subgroup.coe_bot, Subgroup.coe_top]

/-- The central element `z = 1_{r 1} + 1_{r (-1)}` of `H_⊥(D∞)`. -/
def zInf (y : DInf) : ℚ := if y = r 1 ∨ y = r (-1) then 1 else 0

/-- ⸤Model: nt-def-bernstein-function#1⸥. The Bernstein function of `PGL_2` at `q = 1`: on the
affine Weyl group `D∞` (discrete), `I = ⊥`, `K = {1, sr 0}`, `t = λ(p) = r 1 ∉ K`, `s = 1`, `d = 1`,
`z = 1_{r 1} + 1_{r (-1)}`, central in the non-commutative `H_⊥`, with
`z ∗ 1_K = 1_{K r(1) K} = 1_{{r 1, r (-1), sr 1, sr (-1)}}`. -/
def bernsteinDInf : BernsteinFunction (⊥ : Subgroup DInf) KInf ℚ (r 1) 1 1 where
  toFun := zInf
  mem_heckeCenter := by
    refine ⟨mem_sphericalHeckeAlgebra_bot _ ?_, fun f _ => funext fun x => ?_⟩
    · refine HasCompactSupport.intro (K := {r 1, r (-1)}) (Set.toFinite _).isCompact
        fun y hy => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      simp [zInf, hy]
    rw [conv_bot', conv_bot_right,
      finsum_eq_add_of_support_pair r_one_ne_r_neg_one _ fun y h1 h2 => by simp [zInf, h1, h2],
      finsum_eq_add_of_support_pair r_one_ne_r_neg_one _ fun y h1 h2 => by simp [zInf, h1, h2]]
    simp only [zInf, true_or, or_true, if_true, one_mul, mul_one, inv_r, neg_neg]
    cases x <;> simp only [r_mul_r, r_mul_sr, sr_mul_r] <;> ring_nf
  bernsteinMap_eq := by
    classical
    funext x
    rw [one_pow, one_smul, Subgroup.bernsteinMap, conv_bot',
      finsum_eq_add_of_support_pair r_one_ne_r_neg_one _ fun y h1 h2 => by simp [zInf, h1, h2]]
    simp only [zInf, true_or, or_true, if_true, one_mul, inv_r, neg_neg]
    cases x with
    | r k | sr k =>
      simp only [r_mul_r, r_mul_sr, Set.indicator_apply, SetLike.mem_coe, mem_KInf,
        mem_doubleCoset_KInf, Pi.one_apply, ← r_zero, r.injEq, sr.injEq, reduceCtorEq, or_false,
        false_or, add_eq_zero_iff_neg_eq, sub_neg_eq_add, sub_eq_zero, neg_neg, neg_eq_iff_eq_neg]
      rcases eq_or_ne k 1 with rfl | h1
      · norm_num
      rcases eq_or_ne k (-1) with rfl | h2
      · norm_num
      have h3 : (1 : ZMod 0) ≠ -k := fun h => h2 (by rw [h, neg_neg])
      simp [h1, h2, h1.symm, h3]

/-- Uniqueness at the model's parameters: every Bernstein function at
`(D∞, ⊥, {1, sr 0}, r 1, s = 1, d = 1)` is `1_{r 1} + 1_{r (-1)}`. The Bernstein map is injective on
the centre of `H_⊥(D∞)`: a central `z` is a class function of finite support, so it vanishes on the
infinite classes `{sr (j + 2m)}`, and then `(z ∗ 1_K)(r k) = z(r k)`. -/
theorem bernsteinFunction_dInf_eq
    (z : BernsteinFunction (⊥ : Subgroup DInf) KInf ℚ (r 1) 1 1) : z.toFun = zInf := by
  classical
  obtain ⟨⟨⟨hcs, -⟩, -⟩, hc⟩ := z.mem_heckeCenter
  have hcl : ∀ g x, z.toFun (x * g⁻¹) = z.toFun (g⁻¹ * x) := fun g x => by
    have hδ : (fun y => if y = g then (1 : ℚ) else 0) ∈
        (⊥ : Subgroup DInf).sphericalHeckeAlgebra ℚ :=
      mem_sphericalHeckeAlgebra_bot _ (HasCompactSupport.intro (K := {g}) isCompact_singleton
        fun y hy => if_neg hy)
    have h := congrFun (hc _ hδ) x
    rw [conv_bot_right, conv_bot', finsum_eq_single _ g fun u hu => by simp [hu],
      finsum_eq_single _ g fun u hu => by simp [hu]] at h
    simpa using h
  have hfin : (Function.support z.toFun).Finite :=
    hcs.isCompact.finite_of_discrete.subset (subset_tsupport _)
  have hsr : ∀ j, z.toFun (sr j) = 0 := fun j => by
    by_contra hj
    have hstep : ∀ m : ℕ, z.toFun (sr (j + 2 * m)) = z.toFun (sr j) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih]
        have h := hcl (r 1) (sr (j + 2 * m + 1))
        rw [inv_r, sr_mul_r, r_mul_sr] at h
        have e1 : j + 2 * ((m + 1 : ℕ) : ZMod 0) = j + 2 * m + 1 - -1 := by push_cast; ring
        have e2 : j + 2 * (m : ZMod 0) = j + 2 * m + 1 + -1 := by ring
        have h' := h.symm
        rwa [← e1, ← e2] at h'
    refine hfin.not_infinite (Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => sr (j + 2 * m)) (fun m m' h => ?_) fun m => ?_)
    · simp only [sr.injEq, add_right_inj] at h
      exact Nat.cast_injective (mul_left_cancel₀ two_ne_zero h)
    · simpa only [Function.mem_support, hstep m] using hj
  funext x
  have hb := congrFun z.bernsteinMap_eq x
  rw [one_pow, one_smul, Subgroup.bernsteinMap, conv_bot_right,
    finsum_eq_add_of_support_pair (show (1 : DInf) ≠ sr 0 by decide) _ fun u h1 h2 => by
      rw [Set.indicator_of_notMem fun h => ((mem_KInf u).1 h).elim h1 h2, mul_zero]] at hb
  cases x with
  | r k =>
    simp only [inv_one, mul_one, inv_sr, r_mul_sr, hsr, Set.indicator_apply, SetLike.mem_coe,
      mem_KInf, mem_doubleCoset_KInf, true_or, or_true, if_true, Pi.one_apply,
      add_zero] at hb
    rw [hb, zInf]
    simp
  | sr j => simp [hsr, zInf]

/-- Normalisation `vol(I) = 1`: every Bernstein function on `C₂` for `I = ⊥ < K = ⊤`, `t` the
generator, `s = 2`, `d = 1` has total mass `Σ_y z(y) = 1/2` (`z ∗ 1_K = Σ z`; a Bernstein map
for `vol(K) = 1` would force `Σ z = 1`, and `z ∗ 1_K = s^d 1_{KtK}` would force `Σ z = 2`). -/
theorem bernsteinFunction_sum (z : BernsteinFunction (⊥ : Subgroup C2) ⊤ ℚ tC2 2 1) :
    ∑ y, z.toFun y = 1 / 2 := by
  have h := congrFun z.bernsteinMap_eq 1
  rw [Set.indicator_of_mem (mem_doubleCoset_top tC2 1), Pi.smul_apply,
    bernsteinMap_bot_top_apply, pow_one, smul_eq_mul, Pi.one_apply] at h
  linarith

/-- Every Bernstein function on `C₂` for `I = K = ⊥`, `t` the generator, `s = 2`, `d = 1` is
`½ 1_t`: `z(t) = 1/2` and `z(1) = 0` (`p^{⟨ρ,λ⟩} z ∗ 1_K = 1_{KtK}`, not
`z ∗ 1_K = p^{⟨ρ,λ⟩} 1_{KtK}`). -/
theorem bernsteinFunction_apply (z : BernsteinFunction (⊥ : Subgroup C2) ⊥ ℚ tC2 2 1) :
    z.toFun tC2 = 1 / 2 ∧ z.toFun 1 = 0 := by
  have h := z.bernsteinMap_eq
  rw [bernsteinMap_bot_bot, doubleCoset_bot] at h
  have h1 : (2 : ℚ) * z.toFun tC2 = 1 := by simpa using congrFun h tC2
  have h2 : z.toFun 1 = 0 := by
    simpa [show (1 : C2) ≠ tC2 by decide] using congrFun h 1
  exact ⟨by linarith, h2⟩

/-- `φ_r(t) = Tr^ss(Φ; RΨ_{t⁻¹}) = Tr^ss(Φ; ℚ(2)) = 2` on `ℤ/3` (`I = ⊥`, `Adm = {t}`), whereas the
stalk at `t` itself, `ℚ(2)[-1]`, would give `-2`. -/
theorem iwahoriTestFunction_apply :
    Subgroup.iwahoriTestFunction (⊥ : Subgroup Z3) {DoubleCoset.mk ⊥ ⊥ t3} (J := ⊥) stalkAt
      (fun v i => oneStep ((stalkAt v).homology i).ρ) (Multiplicative.ofAdd 1) t3 = 2 := by
  rw [Subgroup.iwahoriTestFunction, if_pos (Set.mem_singleton _)]
  exact (stalkTrace_of_eq _ 0 (by simp [stalkAt])).trans (by simp)

/-- `φ_r` vanishes off `Adm(μ)`: `φ_r(1) = 0` although the stalk at the orbit of `1` is not zero. -/
theorem iwahoriTestFunction_one :
    Subgroup.iwahoriTestFunction (⊥ : Subgroup Z3) {DoubleCoset.mk ⊥ ⊥ t3} (J := ⊥) stalkAt
      (fun v i => oneStep ((stalkAt v).homology i).ρ) (Multiplicative.ofAdd 1) 1 = 0 := by
  rw [Subgroup.iwahoriTestFunction, if_neg]
  rw [Set.mem_singleton_iff, DoubleCoset.eq]
  rintro ⟨a, ha, b, hb, e⟩
  rw [Subgroup.mem_bot.1 ha, Subgroup.mem_bot.1 hb] at e
  exact absurd e (by decide)

/-- ⸤Model: nt-def-base-change-homomorphism-hecke-algebra#1⸥. The unramified base change of degree 2
for `GL_1`: `G_r = G = ℤ` (the valuation group, discrete), `I_r = K_r = I = K = ⊥` (for a torus the
Iwahori and the hyperspecial coincide and both Bernstein maps are the identity), and
`bK = b = ` pushforward along the norm `n ↦ 2n`, which is not the identity on `H_{K_r}`. -/
noncomputable def unramifiedBaseChange :
    IwahoriBaseChange (⊥ : Subgroup TZ) ⊥ (⊥ : Subgroup TZ) ⊥ ℚ normPush where
  toFun := normPush
  mapsTo_heckeCenter z hz :=
    mem_heckeCenter_bot_of_comm _
      (mem_sphericalHeckeAlgebra_bot _ (hasCompactSupport_normPush hz.1.1.1))
  map_add z _ z' _ := funext fun x => by
    by_cases h : ∃ u, dbl u = x
    · obtain ⟨u, rfl⟩ := h
      simp only [normPush_dbl, Pi.add_apply]
    · simp only [not_exists] at h
      simp only [normPush_of_not h, Pi.add_apply, add_zero]
  map_smul c z _ := funext fun x => by
    by_cases h : ∃ u, dbl u = x
    · obtain ⟨u, rfl⟩ := h
      simp only [normPush_dbl, Pi.smul_apply]
    · simp only [not_exists] at h
      simp only [normPush_of_not h, Pi.smul_apply, smul_zero]
  map_one := funext fun x => by
    by_cases h : ∃ u, dbl u = x
    · obtain ⟨u, rfl⟩ := h
      have h1 : dbl 1 = 1 := one_pow 2
      simp only [normPush_dbl, Set.indicator_apply, Subgroup.coe_bot, Set.mem_singleton_iff,
        dbl_injective.eq_iff' h1, Pi.one_apply]
    · simp only [not_exists] at h
      rw [normPush_of_not h, Set.indicator_of_notMem]
      rw [Subgroup.coe_bot, Set.mem_singleton_iff]
      exact fun h1 => h 1 (by rw [h1]; exact one_pow 2)
  map_mul z _ z' _ := funext fun x => by
    rw [conv_bot', finsum_eq_finsum_comp_of_support_subset dbl_injective _ fun y hy => ?_]
    · simp only [normPush_dbl]
      by_cases h : ∃ v, dbl v = x
      · obtain ⟨v, rfl⟩ := h
        simp only [normPush_dbl, dbl_inv_mul, conv_bot']
      · simp only [not_exists] at h
        rw [normPush_of_not h]
        refine (finsum_eq_zero_of_forall_eq_zero fun u => ?_).symm
        rw [normPush_of_not (fun w hw => h (u * w) ?_), mul_zero]
        rw [← mul_inv_cancel_left (dbl u) x, ← hw]
        exact mul_pow u w 2
    · by_contra h
      refine hy ?_
      change normPush z y * _ = 0
      rw [normPush_of_not (fun u hu => h ⟨u, hu⟩), zero_mul]
  bernsteinMap_comp z _ := by rw [bernsteinMap_bot_bot', bernsteinMap_bot_bot']

/-- Uniqueness on the centre: at the model's parameters (`GL_1`, unramified of degree 2, both
Bernstein maps the identity, so injective on the centres), every base change agrees on `Z(H_{I_r})`
with `b = ` pushforward along `n ↦ 2n`; in particular `b(1_t) = 1_{t²}`, not `1_t`. -/
theorem iwahoriBaseChange_eqOn_normPush
    (b : IwahoriBaseChange (⊥ : Subgroup TZ) ⊥ (⊥ : Subgroup TZ) ⊥ ℚ normPush) :
    Set.EqOn b.toFun normPush ((⊥ : Subgroup TZ).heckeCenter ℚ) := fun z hz => by
  have h := b.bernsteinMap_comp z hz
  rwa [bernsteinMap_bot_bot', bernsteinMap_bot_bot'] at h

/-- Total mass: every base change from `(C₂ × C₂, ⊥, ⊤)` to `(C₂, ⊥, ⊤)` over `bK(f)(x) = f(1, x)`
preserves `Σ`, because both Bernstein maps are `z ↦ Σ z` for `vol(I) = 1` (with `vol(K) = 1` on
both sides the indices `[K_r : I_r] = 4`, `[K : I] = 2` would give `Σ b(z) = ½ Σ z`). -/
theorem iwahoriBaseChange_sum
    (b : IwahoriBaseChange (⊥ : Subgroup (C2 × C2)) ⊤ (⊥ : Subgroup C2) ⊤ ℚ evalFst)
    (z : C2 × C2 → ℚ) : ∑ x, b.toFun z x = ∑ q, z q := by
  have h := congrFun (b.bernsteinMap_comp z (mem_heckeCenter_bot_comm z)) 1
  rwa [bernsteinMap_bot_top_apply, evalFst, bernsteinMap_bot_top_apply] at h

/-- Every base change from `(C₂, ⊥, ⊤)` to `(C₂, ⊤, ⊤)` over `f ↦ f(1)` sends `1` to `2`: the
compatibility passes through the Bernstein maps (`1 ∗ 1_{K_r} = 2`), not through `b(z) = bK(z)`. -/
theorem iwahoriBaseChange_apply_one
    (b : IwahoriBaseChange (⊥ : Subgroup C2) ⊤ (⊤ : Subgroup C2) ⊤ ℚ evalOne) (x : C2) :
    b.toFun (fun _ => 1) x = 2 := by
  have hz := mem_heckeCenter_bot_comm (G := C2) (Ω := ℚ) (fun _ => 1)
  have h := congrFun (b.bernsteinMap_comp _ hz) x
  rw [bernsteinMap_top_top _ (const_of_mem_top _ (b.mapsTo_heckeCenter _ hz).1)] at h
  rw [h]
  exact bernsteinMap_bot_top_one 1

end IwahoriHeckeSanity
