import Canon.RingTheory.FormalGroup.GaloisDescent
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

namespace FormalGroup.GaloisDescentSanity

open groupCohomology PowerSeries CategoryTheory

section Cocycles

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A]

/-- Test (nt node, trivial action): a 1-cocycle for the trivial action is a homomorphism,
`z(στ) = z(σ) z(τ)` in this order. -/
theorem cocycle_hom_of_trivial (h : ∀ (σ : Γ) (a : A), σ • a = a) (z : ContinuousCocycle₁ Γ A)
    (σ τ : Γ) : z (σ * τ) = z σ * z τ := by
  have := z.map_mul' σ τ
  rw [h] at this
  exact this

/-- Characterisation, easiest instance: for a continuous action every coboundary
`σ ↦ a⁻¹ · σ(a)` is a 1-cocycle. -/
theorem coboundary_isCocycle [ContinuousSMul Γ A] [ContinuousMul A] (a : A) :
    ∃ z : ContinuousCocycle₁ Γ A, ∀ σ, z σ = a⁻¹ * σ • a :=
  ⟨⟨fun σ ↦ a⁻¹ * σ • a, continuous_const.mul (continuous_id.smul continuous_const),
    fun σ τ ↦ by rw [smul_mul', smul_inv', mul_smul]; group⟩, fun _ ↦ rfl⟩

/-- Test (nt node): the class of a cocycle is the base point of `H¹` iff it is a coboundary
`σ ↦ a⁻¹ · σ(a)`. -/
theorem mk_eq_one_iff (z : ContinuousCocycle₁ Γ A) :
    (Quotient.mk _ z : ContinuousH1 Γ A) = (1 : ContinuousH1 Γ A) ↔
      ∃ a : A, ∀ σ, z σ = a⁻¹ * σ • a := by
  constructor
  · intro he
    obtain ⟨a, h⟩ := Quotient.exact he
    refine ⟨a⁻¹, fun σ ↦ ?_⟩
    have h' : (1 : A) = a⁻¹ * z σ * σ • a := h σ
    rw [smul_inv', inv_inv]
    calc z σ = a * (a⁻¹ * z σ * σ • a) * (σ • a)⁻¹ := by group
      _ = a * (σ • a)⁻¹ := by rw [← h', mul_one]
  · rintro ⟨a, h⟩
    have hc : ∃ b : A, ∀ σ, (1 : ContinuousCocycle₁ Γ A) σ = b⁻¹ * z σ * σ • b :=
      ⟨a⁻¹, fun σ ↦ by
        show (1 : A) = a⁻¹⁻¹ * z σ * σ • a⁻¹
        rw [h σ, smul_inv']; group⟩
    exact Quotient.sound hc

/-- Test (nt node): for the trivial action two cocycles have the same class in `H¹` iff they
are conjugate by an element of `A`. -/
theorem mk_eq_mk_iff_of_trivial (h : ∀ (σ : Γ) (a : A), σ • a = a)
    (z z' : ContinuousCocycle₁ Γ A) : (Quotient.mk _ z : ContinuousH1 Γ A) = Quotient.mk _ z' ↔
      ∃ a : A, ∀ σ, z' σ = a⁻¹ * z σ * a := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := Quotient.exact he
    exact ⟨a, fun σ ↦ by rw [ha σ, h]⟩
  · rintro ⟨a, ha⟩
    have hc : ∃ b : A, ∀ σ, z' σ = b⁻¹ * z σ * σ • b := ⟨a, fun σ ↦ by rw [ha σ, h]⟩
    exact Quotient.sound hc

end Cocycles

/-- `ℤ/2` (multiplicatively) with the discrete topology, as coefficients. -/
def A2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `A2`. -/
instance : CommGroup A2 := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))

/-- The discrete topology on `A2`. -/
instance : TopologicalSpace A2 := ⊥

/-- `A2` is discrete. -/
instance : DiscreteTopology A2 := ⟨rfl⟩

/-- `ℤ/2` with the discrete topology, acting. -/
def G2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `G2`. -/
instance : Group G2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- The discrete topology on `G2`. -/
instance : TopologicalSpace G2 := ⊥

/-- `G2` is discrete. -/
instance : DiscreteTopology G2 := ⟨rfl⟩

/-- `ℤ/2` with the indiscrete topology, acting. -/
def G2i : Type := Multiplicative (ZMod 2)

/-- The group structure of `G2i`. -/
instance : Group G2i := inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- The indiscrete topology on `G2i`. -/
instance : TopologicalSpace G2i := ⊤

/-- The trivial action of `G2` on `A2`. -/
instance : MulDistribMulAction G2 A2 where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- The trivial action of `G2i` on `A2`. -/
instance : MulDistribMulAction G2i A2 where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- Non-instance: the identity of `ℤ/2`, a homomorphism and so a cocycle for the trivial action
as an abstract map, is not a 1-cocycle from the indiscrete to the discrete `ℤ/2`: cocycles must be
continuous. -/
theorem id_not_cocycle_indiscrete :
    ¬ ∃ z : ContinuousCocycle₁ G2i A2, ∀ σ : G2i, z σ = (σ : A2) := by
  rintro ⟨z, hz⟩
  have ho := z.continuous_toFun.isOpen_preimage {(1 : A2)} (isOpen_discrete _)
  rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h | h
  · have h1 : (1 : G2i) ∈ z.toFun ⁻¹' {(1 : A2)} := by
      show z.toFun 1 = 1
      exact hz 1
    rw [h] at h1
    simp at h1
  · have h1 : (Multiplicative.ofAdd (1 : ZMod 2) : G2i) ∈ z.toFun ⁻¹' {(1 : A2)} := by
      rw [h]; trivial
    have h2 : z.toFun (Multiplicative.ofAdd (1 : ZMod 2) : G2i) = 1 := h1
    have h3 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) = 1 :=
      (hz _).symm.trans h2
    exact absurd h3 (by decide)

/-- The identity of `ℤ/2` as a 1-cocycle for the trivial action. -/
def idCocycle : ContinuousCocycle₁ G2 A2 :=
  ⟨fun σ ↦ (σ : A2), continuous_of_discreteTopology, fun _ _ ↦ rfl⟩

/-- Non-instance: `H¹(ℤ/2, ℤ/2)` for the trivial action is not a point: the class of the identity
is not the base point (so cohomology is not the total relation). -/
theorem idCocycle_ne_one :
    (Quotient.mk _ idCocycle : ContinuousH1 G2 A2) ≠ (1 : ContinuousH1 G2 A2) := by
  intro he
  obtain ⟨a, h⟩ := (mk_eq_one_iff _).mp he
  have h1 : ((Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) : A2) = a⁻¹ * a :=
    h (Multiplicative.ofAdd (1 : ZMod 2) : G2)
  rw [inv_mul_cancel] at h1
  have h3 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) = 1 := h1
  exact absurd h3 (by decide)

/-- `ℤ` (multiplicatively) with the discrete topology, as coefficients. -/
def AZ : Type := Multiplicative ℤ

/-- The group structure of `AZ`. -/
instance : CommGroup AZ := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- The discrete topology on `AZ`. -/
instance : TopologicalSpace AZ := ⊥

/-- `AZ` is discrete. -/
instance : DiscreteTopology AZ := ⟨rfl⟩

/-- Decidable equality on `G2`. -/
instance : DecidableEq G2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

/-- The generator `s` of `G2 = ℤ/2`. -/
def sG2 : G2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- `G2 = {1, s}`. -/
theorem G2_cases (σ : G2) : σ = 1 ∨ σ = sG2 := by
  revert σ
  show ∀ σ : Multiplicative (ZMod 2), σ = 1 ∨ σ = Multiplicative.ofAdd 1
  decide

/-- `s ≠ 1` in `G2`. -/
theorem sG2_ne_one : sG2 ≠ 1 := by decide

/-- `s² = 1` in `G2`. -/
theorem sG2_mul_self : sG2 * sG2 = 1 := by decide

/-- The action of `G2 = ℤ/2` on `AZ = ℤ` by inversion, `s • a = a⁻¹` (a non-trivial
action by group automorphisms). -/
instance : MulDistribMulAction G2 AZ where
  smul σ a := if σ = 1 then a else a⁻¹
  one_smul _ := if_pos rfl
  mul_smul σ τ a := by
    show (if σ * τ = 1 then a else a⁻¹) =
      if σ = 1 then (if τ = 1 then a else a⁻¹) else (if τ = 1 then a else a⁻¹)⁻¹
    rcases G2_cases σ with rfl | rfl <;> rcases G2_cases τ with rfl | rfl <;>
      simp [sG2_ne_one, sG2_mul_self]
  smul_mul σ a b := by
    show (if σ = 1 then a * b else (a * b)⁻¹) =
      (if σ = 1 then a else a⁻¹) * if σ = 1 then b else b⁻¹
    split_ifs
    · rfl
    · exact mul_inv a b
  smul_one σ := by
    show (if σ = 1 then (1 : AZ) else 1⁻¹) = 1
    split_ifs
    · rfl
    · exact inv_one

/-- The generator `g` of `AZ = ℤ`. -/
def gZ : AZ := Multiplicative.ofAdd (1 : ℤ)

/-- `s` acts on `AZ` by inversion. -/
theorem sG2_smul (a : AZ) : sG2 • a = a⁻¹ := if_neg sG2_ne_one

/-- Instance: the 1-cocycle `z(1) = 1`, `z(s) = g` of `ℤ/2` with values in `ℤ` (generator `g`)
for the action by inversion; the relation at `(s, s)` is `z(1) = g · g⁻¹`. -/
def invCocycle : ContinuousCocycle₁ G2 AZ :=
  ⟨fun σ ↦ if σ = 1 then 1 else gZ, continuous_of_discreteTopology, fun σ τ ↦ by
    rcases G2_cases σ with rfl | rfl <;> rcases G2_cases τ with rfl | rfl <;>
      simp only [one_mul, mul_one, sG2_mul_self, if_pos, if_neg sG2_ne_one, one_smul, smul_one,
        sG2_smul, mul_inv_cancel]⟩

/-- Non-instance: for `ℤ/2` acting on `ℤ` by inversion, the class of `invCocycle` is not the base
point of `H¹`: a coboundary has `z(s) = a⁻¹ · s(a) = a⁻²`, an even element, while `z(s) = g`. -/
theorem invCocycle_ne_one :
    (Quotient.mk _ invCocycle : ContinuousH1 G2 AZ) ≠ (1 : ContinuousH1 G2 AZ) := by
  intro he
  obtain ⟨a, h⟩ := (mk_eq_one_iff _).mp he
  have h0 : invCocycle sG2 = gZ := by
    show (if sG2 = 1 then (1 : AZ) else gZ) = gZ
    exact if_neg sG2_ne_one
  have h1 : gZ = a⁻¹ * a⁻¹ := by
    rw [← h0, h sG2, sG2_smul]
  have h2 : (1 : ℤ) = -Multiplicative.toAdd (a : Multiplicative ℤ) +
      -Multiplicative.toAdd (a : Multiplicative ℤ) := congrArg Multiplicative.toAdd h1
  omega

/-- Test (Hazewinkel (24.1.8), `α · β = α(β(X))`): `(X + X²) · 2X = 2X + 4X²` (the opposite
order would give `2X + 2X²`). -/
theorem mul_order :
    ((⟨X + X ^ 2, by simp⟩ : SubstMonoid ℚ) * ⟨C (2 : ℚ) * X, by simp⟩).toPowerSeries =
      C (2 : ℚ) * X + C 4 * X ^ 2 := by
  have ha : HasSubst (C (2 : ℚ) * X : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' (by simp)
  show (X + X ^ 2 : PowerSeries ℚ).subst (C (2 : ℚ) * X : PowerSeries ℚ) = _
  rw [subst_add ha, subst_pow ha, subst_X ha, mul_pow, ← map_pow]
  norm_num

/-- Non-instance (Hazewinkel (24.1.8), `a₁ ≠ 0`): `X²` is not invertible under composition. -/
theorem not_isUnit_X_sq : ¬ IsUnit (⟨X ^ 2, by simp⟩ : SubstMonoid ℚ) := by
  rintro ⟨u, hu⟩
  have h : (X ^ 2 : PowerSeries ℚ).subst u.inv.toPowerSeries = X := by
    have := congrArg SubstMonoid.toPowerSeries u.val_inv
    rw [hu] at this
    exact this
  have ha := HasSubst.of_constantCoeff_zero' u.inv.constantCoeff_eq_zero
  rw [subst_pow ha, subst_X ha] at h
  have hd : (X : PowerSeries ℚ) ^ 2 ∣ u.inv.toPowerSeries ^ 2 :=
    pow_dvd_pow_of_dvd (X_dvd_iff.mpr u.inv.constantCoeff_eq_zero) 2
  rw [h, X_pow_dvd_iff] at hd
  simpa using hd 1 one_lt_two

/-- Instance: the series `exp(X) - 1 = X + X²/2 + ⋯` over `ℚ`, without constant term, an element
of the substitution monoid (the isomorphism `𝔾ₐ → 𝔾ₘ` over `ℚ`). -/
def expSubOne : SubstMonoid ℚ := ⟨exp ℚ - 1, by simp⟩

/-- Characterisation (Hazewinkel (24.1.8), topology inherited from `K⟦X⟧` with `K` discrete): a
map into `𝔐` is continuous iff each of its coefficients is locally constant. -/
theorem continuous_iff {R T : Type*} [CommRing R] [TopologicalSpace T] (f : T → SubstGroup R) :
    Continuous f ↔ ∀ n, IsLocallyConstant fun t ↦ coeff n (f t).toPowerSeries := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact continuous_iInf_rng.trans (forall_congr' fun n ↦
    continuous_induced_rng.trans (IsLocallyConstant.iff_continuous _).symm)

/-- Agreement (Hazewinkel (24.1.8)): `Γ` acts on `𝔐` through the coefficients,
`(σ*α)ₙ = σ(αₙ)`. -/
theorem coeff_smul {R G : Type*} [CommRing R] [Monoid G] [MulSemiringAction G R] (σ : G)
    (α : SubstGroup R) (n : ℕ) : coeff n (σ • α).toPowerSeries = σ • coeff n α.toPowerSeries := by
  show coeff n (PowerSeries.map (MulSemiringAction.toRingHom G R σ) α.toPowerSeries) = _
  rw [coeff_map]
  rfl

/-- Test (Hazewinkel (24.1.8), `𝔐 / 𝔐₁ ≅ K^*`): `𝔐₁` consists of the series `X + a₂X² + ⋯`. -/
theorem mem_filtration_one {R : Type*} [CommRing R] (α : SubstGroup R) :
    α ∈ SubstGroup.filtration 1 ↔ coeff 1 α.toPowerSeries = 1 := by
  change X ^ (1 + 1) ∣ α.toPowerSeries - X ↔ _
  rw [X_pow_dvd_iff]
  have h0 : constantCoeff α.toPowerSeries = 0 := (Units.val (α : (SubstMonoid R)ˣ)).2
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    rw [map_sub, coeff_one_X] at h1
    exact sub_eq_zero.mp h1
  · intro h m hm
    obtain _ | _ | m := m
    · simp [h0]
    · simp [h]
    · exact absurd hm (by omega)

/-- `-X ∈ 𝔐(ℤ)`, its own inverse. -/
def negX : SubstGroup ℤ :=
  have hn : (-X : PowerSeries ℤ).subst (-X : PowerSeries ℤ) = X := by
    have hs : HasSubst (-X : PowerSeries ℤ) := HasSubst.of_constantCoeff_zero' (by simp)
    rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom hs, subst_X hs, neg_neg]
  ⟨⟨-X, by simp⟩, ⟨-X, by simp⟩, SubstMonoid.ext hn, SubstMonoid.ext hn⟩

/-- Non-instance: `-X` is invertible but not an automorphism of `𝔾ₘ` over `ℤ`
(`-(x + y + xy) ≠ -x - y + xy`), so `Aut(F)` is a proper subgroup of `𝔐`. -/
theorem negX_not_mem_autGroup : negX ∉ autGroup (𝔾ₘ (R := ℤ)) := by
  rintro ⟨⟨f, hf⟩, -⟩
  have hf' : f.toPowerSeries = -X := hf
  have h := f.map_add
  rw [hf'] at h
  have sneg {σ : Type} (a : MvPowerSeries σ ℤ) (ha : HasSubst a) (g : PowerSeries ℤ) :
      (-g).subst a = -(g.subst a) := by
    rw [← coe_substAlgHom ha, map_neg]
  have hX (i : Fin 2) : HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) := HasSubst.X i
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      (-X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
      constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ (by simp)
  have hG := HasSubst.of_constantCoeff_zero (𝔾ₘ (R := ℤ)).zero_constantCoeff
  simp only [𝔾ₘ_toPowerSeries] at hG h
  rw [sneg _ hG, subst_X hG, MvPowerSeries.subst_add hv, MvPowerSeries.subst_add hv,
    MvPowerSeries.subst_mul hv, MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv,
    sneg _ (hX 0), sneg _ (hX 1), subst_X (hX 0), subst_X (hX 1)] at h
  have h3 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial] at h3

/-- Degenerate case: over the zero ring all laws coincide, so `𝔾ₘ` is a `0/ℤ`-form of `𝔾ₐ`,
although `𝔾ₐ ≇ 𝔾ₘ` over `ℤ`. -/
theorem Gm_isForm_Ga_zero_ring :
    FGL.IsForm PUnit.{1} ({ toFormalGroup := 𝔾ₐ } : FGL ℤ) { toFormalGroup := 𝔾ₘ } := by
  have : Subsingleton (FGL PUnit.{1}) := ⟨fun F G ↦ by
    have h : F.toFormalGroup = G.toFormalGroup := by
      ext1; exact MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _
    cases F; cases G; cases h; rfl⟩
  exact Nonempty.intro (eqToIso (Subsingleton.elim _ _))

/-- Characterisation, easiest instance: laws isomorphic over `k` are `L/k`-forms of each other. -/
theorem isForm_of_iso {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] {Φ Ψ : FGL k}
    (e : Φ ≅ Ψ) : FGL.IsForm L Φ Ψ :=
  Nonempty.intro ((FGL.baseChange (algebraMap k L)).mapIso e)

/-- Degenerate case: for the trivial extension `k/k` there is one form, `Iso_{k/k}(F) = {[F]}`. -/
theorem forms_self_subsingleton {k : Type*} [CommRing k] (F : FGL k) :
    Subsingleton (F.Forms k) := by
  have hext (F G : FGL k) (h : F.toFormalGroup = G.toFormalGroup) : F = G := by
    cases F; cases G; cases h; rfl
  have hbc (G : FGL k) : (FGL.baseChange (algebraMap k k)).obj G = G := by
    refine hext _ _ ?_
    ext1
    show MvPowerSeries.map (algebraMap k k) G.toFormalGroup.toPowerSeries = _
    rw [Algebra.algebraMap_self, MvPowerSeries.map_id]
    rfl
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun G₁ G₂ ↦ Quotient.sound ?_⟩
  obtain ⟨e₁⟩ := G₁.2
  obtain ⟨e₂⟩ := G₂.2
  rw [hbc, hbc] at e₁ e₂
  exact Nonempty.intro (e₁.symm ≪≫ e₂)

/-- Characterisation: two forms give the same element of `Iso_{L/k}(F)` iff they are isomorphic
over `k`. -/
theorem forms_mk_eq_iff {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] (F : FGL k)
    (G₁ G₂ : {G : FGL k // F.IsForm L G}) :
    (Quotient.mk _ G₁ : F.Forms L) = Quotient.mk _ G₂ ↔ IsIsomorphic G₁.1 G₂.1 :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Characterisation (Hazewinkel (24.1.11)): `σ ↦ α⁻¹ · σ*α` satisfies the cocycle relation
`z(στ) = z(σ) · σ(z(τ))` in `𝔐`. -/
theorem descentCocycle_mul {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R]
    (α : SubstGroup R) (σ τ : G) :
    α.descentCocycle (σ * τ) = α.descentCocycle σ * σ • α.descentCocycle τ := by
  simp only [SubstGroup.descentCocycle, smul_mul', smul_inv', mul_smul]
  group

/-- Characterisation (Hazewinkel (24.1.11)): the classifying map only relates a form `G` to a
class whose descent cocycle `σ ↦ α⁻¹ · σ*α` takes values in `Aut_K(F)`. -/
theorem classifyingRel_mem {k K : Type*} [Field k] [Field K] [Algebra k K] {F : FGL k}
    {c : F.Forms K} {h : ContinuousH1 (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup)}
    (hr : F.ClassifyingRel K c h) :
    ∃ (G : FGL k) (e : FormalGroup.Iso (F.toFormalGroup.map (algebraMap k K))
      (G.toFormalGroup.map (algebraMap k K))),
      ∀ σ : K ≃ₐ[k] K, e.toSubstGroup.descentCocycle σ ∈ galoisAut K F.toFormalGroup := by
  obtain ⟨G, e, z, -, -, hz⟩ := hr
  refine ⟨G.1, e, fun σ ↦ ?_⟩
  rw [← hz σ]
  exact (z σ).2

/-- Degenerate case (Hazewinkel (24.1.11)): the trivial form `[F]` is sent to the base point of
`H¹(Γ, Aut_K(F))`. -/
theorem classifyingRel_base {k K : Type*} [Field k] [Field K] [Algebra k K] (F : FGL k) :
    F.ClassifyingRel K (Quotient.mk _ ⟨F, Nonempty.intro (CategoryTheory.Iso.refl _)⟩) 1 := by
  refine ⟨⟨F, Nonempty.intro (CategoryTheory.Iso.refl _)⟩, FormalGroup.Iso.refl _, 1, rfl, rfl,
    fun σ ↦ ?_⟩
  show (1 : SubstGroup K) = (1 : SubstGroup K)⁻¹ * σ • (1 : SubstGroup K)
  rw [smul_one, inv_one, one_mul]

/-- Characterisation (Hazewinkel (24.1.11)): `FGL.ClassifyingRel` is the graph of the classifying
map, `c` is related to `h` iff `classifyingMap c = h`; the class of `σ ↦ α⁻¹ · σ*α` does not depend
on the isomorphism `α : F → G` over `K`. -/
theorem classifyingRel_iff_classifyingMap {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (F : FGL k) (c : F.Forms K)
    (h : ContinuousH1 (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup)) :
    F.ClassifyingRel K c h ↔ F.classifyingMap K c = h := by
  have hsymm {A B : FormalGroup K} (e : FormalGroup.Iso A B) :
      e.symm.toSubstGroup = e.toSubstGroup⁻¹ := Units.ext rfl
  have htrans {A B C : FormalGroup K} (e₁ : FormalGroup.Iso A B) (e₂ : FormalGroup.Iso B C) :
      (e₁.trans e₂).toSubstGroup = e₂.toSubstGroup * e₁.toSubstGroup := Units.ext rfl
  constructor
  · rintro ⟨G, e, z, rfl, rfl, hz⟩
    let e₀ : FormalGroup.Iso (F.toFormalGroup.map (algebraMap k K))
        (G.1.toFormalGroup.map (algebraMap k K)) := (Classical.choice G.2).hom
    let a := e.trans e₀.symm
    refine Quotient.sound ⟨⟨a.toSubstGroup, ⟨⟨a.hom, a.constantCoeff_hom, a.map_hom⟩, rfl⟩,
      ⟨⟨a.inv, a.constantCoeff_inv, a.map_inv⟩, rfl⟩⟩, fun σ ↦ Subtype.ext ?_⟩
    show (z σ : SubstGroup K) =
      a.toSubstGroup⁻¹ * e₀.toSubstGroup.descentCocycle σ * σ • a.toSubstGroup
    rw [hz σ]
    simp only [a, htrans, hsymm, SubstGroup.descentCocycle, smul_mul', smul_inv']
    group
  · intro hc
    subst hc
    induction c using Quotient.inductionOn with
    | h G => exact ⟨G, (Classical.choice G.2).hom, _, rfl, rfl, fun σ ↦ rfl⟩

/-- Degenerate case (Hazewinkel (24.1.11)): the classifying map sends the trivial form `[F]` to the
base point of `H¹(Γ, Aut_K(F))`. -/
theorem classifyingMap_base {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (F : FGL k) :
    F.classifyingMap K (Quotient.mk _ ⟨F, Nonempty.intro (CategoryTheory.Iso.refl _)⟩) = 1 :=
  (classifyingRel_iff_classifyingMap F _ _).1 (classifyingRel_base F)

end FormalGroup.GaloisDescentSanity
