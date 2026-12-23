import Canon.RepresentationTheory.Endoscopy.OrbitalIntegral
import Canon.RepresentationTheory.Endoscopy.StableConjugacy.Sanity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Pointwise

noncomputable section

namespace Endoscopy.OrbitalIntegralSanity

/-- A subtype of a subsingleton is a subsingleton. -/
theorem subsingleton_subtype {α : Type*} [Subsingleton α] (p : α → Prop) :
    Subsingleton (Subtype p) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

attribute [local instance] subsingleton_subtype

/-- A quotient of a subsingleton is a subsingleton. -/
theorem subsingleton_quotient {α : Type*} [Subsingleton α] (s : Setoid α) :
    Subsingleton (Quotient s) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => congrArg (Quotient.mk s) (Subsingleton.elim _ _)⟩

attribute [local instance] subsingleton_quotient

/-- On a trivial group, the Dirac mass at `1` is a Haar measure. -/
instance isHaarMeasure_dirac_one {H : Type*} [Group H] [Subsingleton H] [TopologicalSpace H]
    [MeasurableSpace H] : (Measure.dirac (1 : H)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [Subsingleton.elim g 1]; simp only [one_mul]; exact Measure.map_id'
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Subsingleton.elim x 1] at hx
    rw [Measure.dirac_apply_of_mem hx]; exact one_ne_zero

/-- The trivial group acts trivially. -/
theorem smul_of_unit {Z : Type*} (g : Unit) (z : Z) : g • z = z := rfl

/-- Integration against a Dirac mass on a subsingleton. -/
theorem integral_dirac_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α] (a : α)
    (φ : α → ℂ) : ∫ x, φ x ∂(Measure.dirac a) = φ a := by
  rw [show φ = fun _ => φ a from funext fun x => by rw [Subsingleton.elim x a], integral_const]
  simp

/-- Degenerate case (trivial group `G = G(O_v) = 1`): `O_γ(f, dt) · vol(dt) = f(γ)`, i.e.
`O_γ(f, dt) = f(γ) / vol(I_γ, dt)` with `vol(G, dg) = 1`.
Catalogue: nt-def-orbital-integral-11. -/
theorem orbitalIntegral_mul_dt_of_unit {Y : Type*} {I : Subgroup Unit}
    (D : MulAction.OrbitalMeasure (⊤ : Subgroup Unit) I) (γ : Y) (f : Y → ℂ) :
    D.orbitalIntegral γ f * (D.dt.real Set.univ : ℂ) = f γ := by
  have hw := D.weil (fun _ => 1) continuous_const (HasCompactSupport.of_compactSpace _)
  have hK := D.dg_K
  rw [Subgroup.coe_top] at hK
  have hdg : D.dh.real Set.univ = 1 := by rw [measureReal_def, hK, ENNReal.toReal_one]
  simp only [integral_const, hdg, Complex.real_smul, Complex.ofReal_one, mul_one] at hw
  have hO : D.orbitalIntegral γ f = ∫ _q, f γ ∂D.quot := rfl
  rw [hO, integral_const, Complex.real_smul]
  linear_combination (-f γ) * hw

/-- Over the trivial group, `dg = dt = dg/dt = δ` is an orbital measure. -/
def unitOrbitalMeasure (I : Subgroup Unit) : MulAction.OrbitalMeasure (⊤ : Subgroup Unit) I where
  dh := Measure.dirac 1
  isHaarMeasure_dh := inferInstance
  dt := Measure.dirac 1
  isHaarMeasure_dt := inferInstance
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    rw [integral_dirac_of_subsingleton, integral_dirac_of_subsingleton,
      integral_dirac_of_subsingleton]
  dg_K := Measure.dirac_apply_of_mem (Subgroup.mem_top 1)

/-- Non-vacuity: over the trivial group there is an orbital measure with `O_γ(f) = f(γ)`.
Catalogue: nt-def-orbital-integral-11. -/
theorem exists_orbitalMeasure_of_unit {Y : Type*} (γ : Y) (f : Y → ℂ) :
    ∃ D : MulAction.OrbitalMeasure (⊤ : Subgroup Unit) (MulAction.stabilizer Unit γ),
      D.orbitalIntegral γ f = f γ :=
  ⟨unitOrbitalMeasure _, integral_dirac_of_subsingleton _ _⟩

section Finite

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- A Haar measure on a finite discrete group with `vol(G) = 1` is `|G|⁻¹ · count`. -/
theorem integral_of_finite (μ : Measure G) [μ.IsHaarMeasure] (hμ : μ Set.univ = 1)
    (φ : G → ℂ) : ∫ g, φ g ∂μ = (Fintype.card G : ℂ)⁻¹ * ∑ g, φ g := by
  have key : ∀ ψ : G → ℂ, ∫ g, ψ g ∂μ = (μ.real {1} : ℂ) * ∑ g, ψ g := fun ψ => by
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h : μ {g} = μ {1} := by
      rw [← measure_preimage_mul μ g⁻¹ {1}]
      congr 1; ext h; simp [eq_comm]
    rw [measureReal_def, h, Complex.real_smul, measureReal_def]
  have h1 := key fun _ => 1
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [key, show (μ.real {1} : ℂ) = (Fintype.card G : ℂ)⁻¹ by
    exact eq_inv_of_mul_eq_one_left h1.symm]

variable {X : Type*} [MulAction G X]

/-- Characterisation (finite discrete `G`, `vol(G, dg) = 1`, `I ≤ I_γ`):
`O_γ(f, dt) · vol(I, dt) = |G|⁻¹ Σ_{g ∈ G} f(g⁻¹ γ)`, whatever the Haar measure `dt`.
Catalogue: nt-def-orbital-integral-11. -/
theorem orbitalIntegral_mul_dt_of_finite {I : Subgroup G}
    (D : MulAction.OrbitalMeasure (⊤ : Subgroup G) I) (γ : X)
    (hI : I ≤ MulAction.stabilizer G γ) (f : X → ℂ) :
    D.orbitalIntegral γ f * (D.dt.real Set.univ : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g⁻¹ • γ) := by
  have := D.isHaarMeasure_dh
  have hw := D.weil (fun g => f (g⁻¹ • γ)) continuous_of_discreteTopology
    (HasCompactSupport.of_compactSpace _)
  have hK := D.dg_K
  rw [Subgroup.coe_top] at hK
  rw [integral_of_finite D.dh hK] at hw
  have hin : ∀ q : Quotient (QuotientGroup.rightRel I),
      ∫ t, f ((↑t * q.out)⁻¹ • γ) ∂D.dt = (D.dt.real Set.univ : ℂ) * f (q.out⁻¹ • γ) := fun q => by
    have ht : ∀ t : I, f ((↑t * q.out)⁻¹ • γ) = f (q.out⁻¹ • γ) := fun t => by
      rw [mul_inv_rev, mul_smul, show (↑t)⁻¹ • γ = γ from hI (I.inv_mem t.2)]
    simp only [ht, integral_const, Complex.real_smul]
  simp only [hin, integral_const_mul] at hw
  rw [hw, MulAction.OrbitalMeasure.orbitalIntegral, mul_comm]

/-- A Haar measure on a finite discrete subgroup has finite nonzero total mass. -/
theorem dt_real_univ_ne_zero {I : Subgroup G} (D : MulAction.OrbitalMeasure (⊤ : Subgroup G) I) :
    D.dt.real Set.univ ≠ 0 := by
  have := D.isHaarMeasure_dt
  exact (ENNReal.toReal_pos (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
    (measure_ne_top _ _)).ne'

end Finite

/-- For the trivial group, classes are points. -/
def quotEquivOfUnit (Z : Type*) : Z ≃ MulAction.orbitRel.Quotient Unit Z :=
  Equiv.ofBijective (Quotient.mk _) ⟨fun x y h => by
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact hg.symm, Quotient.mk_surjective⟩

/-- For the trivial group, `⟦y⟧.out = y`. -/
theorem out_mk_of_unit {Z : Type*} (y : Z) :
    (Quotient.mk _ y : MulAction.orbitRel.Quotient Unit Z).out = y := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel Unit Z) y
  exact hg.symm

/-- For the trivial group, the κ-orbital integral is a sum over points. -/
theorem kappaOrbitalIntegral_of_unit {Y : Type*} {S : SubMulAction Unit Y}
    {J : Type*} [Group J] [MeasurableSpace J] {dt : Measure J} {A : Type*} [CommGroup A]
    (D : KappaOrbitalData (⊤ : Subgroup Unit) S dt A) (κ : A →* ℂˣ) (f : Y → ℂ) :
    D.kappaOrbitalIntegral κ f =
      ∑ᶠ y : S, (κ (D.inv y) : ℂ) * (D.meas y).orbitalIntegral (y : Y) f := by
  unfold KappaOrbitalData.kappaOrbitalIntegral
  rw [← finsum_comp_equiv (quotEquivOfUnit S)]
  congr 1; funext y
  rw [show ((quotEquivOfUnit S) y).out = y from out_mk_of_unit y]

/-- For `κ = 1` the pairing is identically `1` and `O_a^κ` is the stable orbital
integral `Σ_γ O_γ(f, dt_v)`.
Catalogue: nt-def-orbital-integral-9. -/
theorem kappaOrbitalIntegral_one {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G X] {K : Subgroup G} {S : SubMulAction G X} {J : Type*} [Group J]
    [MeasurableSpace J] {dt : Measure J} {A : Type*} [CommGroup A]
    (D : KappaOrbitalData K S dt A) (f : X → ℂ) :
    D.kappaOrbitalIntegral 1 f =
      ∑ᶠ c : MulAction.orbitRel.Quotient G S, (D.meas c.out).orbitalIntegral (c.out : X) f := by
  simp only [KappaOrbitalData.kappaOrbitalIntegral, MonoidHom.one_apply, Units.val_one, one_mul]

/-- Characterisation (easiest case): on a stable class that is a single `G(F_v)`-class, every
κ-orbital integral is the stable one (`inv(γ₀, γ) = 1` for `γ` conjugate to `γ₀`).
Catalogue: nt-def-orbital-integral-9. -/
theorem kappaOrbitalIntegral_of_single_class {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G X] {K : Subgroup G} {S : SubMulAction G X} {J : Type*}
    [Group J] [MeasurableSpace J] {dt : Measure J} {A : Type*} [CommGroup A]
    (D : KappaOrbitalData K S dt A) (hS : ∀ γ : S, ∃ g : G, g • D.basepoint = γ) (κ : A →* ℂˣ)
    (f : X → ℂ) : D.kappaOrbitalIntegral κ f = D.kappaOrbitalIntegral 1 f := by
  have h : ∀ γ : S, D.inv γ = 1 := fun γ => by
    obtain ⟨g, rfl⟩ := hS γ; rw [D.inv_smul, D.inv_basepoint]
  simp only [KappaOrbitalData.kappaOrbitalIntegral, h, map_one]

/-- The unit `2 ∈ ℂˣ`. -/
def u2 : ℂˣ := Units.mk0 2 two_ne_zero

/-- The stable class `Bool` (two classes under the trivial group). -/
abbrev boolClass : SubMulAction Unit Bool := ⊤

/-- Concrete computation: on `Bool` with `γ₀ = false`, `inv(γ₀, true) = 1 ∈ ℤ` and `κ = (n ↦ 2ⁿ)`,
`O^κ(f) · vol(dt) = f(false) + 2 f(true)`.
Catalogue: nt-def-orbital-integral-9. -/
theorem kappaOrbitalIntegral_bool (dt : Measure Unit)
    (D : KappaOrbitalData (⊤ : Subgroup Unit) boolClass dt (Multiplicative ℤ))
    (hbase : D.basepoint = ⟨false, trivial⟩) (hinv : D.inv ⟨true, trivial⟩ = .ofAdd 1)
    (f : Bool → ℂ) :
    D.kappaOrbitalIntegral (zpowersHom ℂˣ u2) f * (dt.real Set.univ : ℂ) =
      f false + 2 * f true := by
  have hd : ∀ y, (D.meas y).dt.real Set.univ = dt.real Set.univ := fun y => by
    rw [D.dt_eq, measureReal_def, measureReal_def,
      Measure.map_apply Subsingleton.measurable MeasurableSet.univ, Set.preimage_univ]
  have h0 : D.inv ⟨false, trivial⟩ = 1 := hbase ▸ D.inv_basepoint
  have hf := orbitalIntegral_mul_dt_of_unit (D.meas ⟨false, trivial⟩) false f
  have ht := orbitalIntegral_mul_dt_of_unit (D.meas ⟨true, trivial⟩) true f
  rw [hd] at hf ht
  have e1 : (Equiv.subtypeUnivEquiv (p := (· ∈ boolClass)) fun _ => trivial).symm true =
      ⟨true, trivial⟩ := rfl
  have e2 : (Equiv.subtypeUnivEquiv (p := (· ∈ boolClass)) fun _ => trivial).symm false =
      ⟨false, trivial⟩ := rfl
  have h2 : ((zpowersHom ℂˣ u2 (.ofAdd 1) : ℂˣ) : ℂ) = 2 := by
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one, u2, Units.val_mk0]
  have h1 : ((zpowersHom ℂˣ u2 (D.inv ⟨false, trivial⟩) : ℂˣ) : ℂ) = 1 := by rw [h0]; simp
  have h2' : ((zpowersHom ℂˣ u2 (D.inv ⟨true, trivial⟩) : ℂˣ) : ℂ) = 2 := by rw [hinv]; exact h2
  rw [kappaOrbitalIntegral_of_unit,
    ← finsum_comp_equiv (Equiv.subtypeUnivEquiv (p := (· ∈ boolClass)) fun _ => trivial).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_bool, e1, e2, h1, h2']
  linear_combination 2 * ht + hf

/-- `ℤ/3` with the indiscrete topology, a toy dual torus `T̂`. -/
def I3 : Type := Multiplicative (ZMod 3)

/-- The group structure of `I3`. -/
instance : CommGroup I3 := inferInstanceAs (CommGroup (Multiplicative (ZMod 3)))

/-- Decidable equality on `I3`. -/
instance : DecidableEq I3 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

/-- The indiscrete topology on `I3`. -/
instance : TopologicalSpace I3 := ⊤

/-- `I3` is indiscrete. -/
instance : IndiscreteTopology I3 := ⟨rfl⟩

/-- Every automorphism of the indiscrete `I3` is continuous. -/
instance : ContinuousConstSMul (MulAut I3) I3 := ⟨fun _ => continuous_top⟩

/-- The generator of `I3`. -/
def g3 : I3 := Multiplicative.ofAdd (1 : ZMod 3)

/-- `g3 ≠ 1`. -/
theorem g3_ne_one : g3 ≠ 1 := by decide

/-- The pointed datum `(g3, 1)` over the split form (trivial monodromy). -/
def datumG3 : PointedEndoscopicDatum (MulAut I3) (⊤ : Subgroup I3) (1 : Unit →* MulAut I3) :=
  ⟨g3, Subgroup.mem_top _, 1, isOpen_discrete _, MonoidHom.comp_one _⟩

/-- A Tate–Nakayama map, trivial at `1` and `n ↦ 2ⁿ` elsewhere. -/
def tnToy (t : (⊤ : Subgroup I3)) : Multiplicative ℤ →* ℂˣ :=
  if t.1 = 1 then 1 else zpowersHom ℂˣ u2

/-- Concrete computation: the datum's `κ = g3` enters through `⟨-, g3⟩ = (n ↦ 2ⁿ)`:
`O^κ(f) · vol(dt) = f(false) + 2 f(true)` on the stable class `Bool`.
Catalogue: nt-def-orbital-integral-10. -/
theorem datumG3_kappaOrbitalIntegral (dt : Measure Unit)
    (D : KappaOrbitalData (⊤ : Subgroup Unit) boolClass dt (Multiplicative ℤ))
    (hbase : D.basepoint = ⟨false, trivial⟩) (hinv : D.inv ⟨true, trivial⟩ = .ofAdd 1)
    (f : Bool → ℂ) :
    datumG3.kappaOrbitalIntegral tnToy D f * (dt.real Set.univ : ℂ) = f false + 2 * f true := by
  have h : tnToy ⟨datumG3.κ, datumG3.mem_torus⟩ = zpowersHom ℂˣ u2 := if_neg g3_ne_one
  rw [PointedEndoscopicDatum.kappaOrbitalIntegral, h]
  exact kappaOrbitalIntegral_bool dt D hbase hinv f

/-- Characterisation (finite discrete `G`): each term `O_γ(f, dt_v)` of the κ-orbital integral
depends only on the `G(F_v)`-class of `γ`, so the choice of representatives `c.out` is immaterial.
Catalogue: nt-def-orbital-integral-9. -/
theorem orbitalIntegral_smul_of_finite {G X : Type*} [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G] [MulAction G X]
    {S : SubMulAction G X} {J : Type*} [Group J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    {dt : Measure J} {A : Type*} [CommGroup A] (D : KappaOrbitalData (⊤ : Subgroup G) S dt A)
    (h : G) (γ : S) (f : X → ℂ) :
    (D.meas (h • γ)).orbitalIntegral ((h • γ : S) : X) f =
      (D.meas γ).orbitalIntegral (γ : X) f := by
  have hv : ∀ γ : S, (D.meas γ).dt.real Set.univ = dt.real Set.univ := fun γ => by
    rw [D.dt_eq, measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ]
  have h1 := orbitalIntegral_mul_dt_of_finite (D.meas (h • γ)) _ le_rfl f
  have h2 := orbitalIntegral_mul_dt_of_finite (D.meas γ) _ le_rfl f
  have hs : ∑ g : G, f (g⁻¹ • ((h • γ : S) : X)) = ∑ g : G, f (g⁻¹ • (γ : X)) :=
    Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => by
      simp [smul_smul, mul_inv_rev]
  rw [hs, ← h2, hv, hv] at h1
  have h0 : (dt.real Set.univ : ℂ) ≠ 0 := by
    rw [← hv γ]; exact_mod_cast dt_real_univ_ne_zero (D.meas γ)
  exact mul_right_cancel₀ h0 h1

/-- `ℤ/2`, discrete. -/
def Z2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `Z2`. -/
instance : CommGroup Z2 := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))

/-- `Z2` is finite. -/
instance : Fintype Z2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- Decidable equality on `Z2`. -/
instance : DecidableEq Z2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

/-- The discrete topology on `Z2`. -/
instance : TopologicalSpace Z2 := ⊥

/-- `Z2` is discrete. -/
instance : DiscreteTopology Z2 := ⟨rfl⟩

/-- The discrete σ-algebra on `Z2` (the Borel σ-algebra of the discrete topology). -/
instance : MeasurableSpace Z2 := ⊤

/-- `Z2` is measurably discrete. -/
instance : DiscreteMeasurableSpace Z2 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The generator of `Z2`. -/
def a2 : Z2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- `a2 ≠ 1`. -/
theorem a2_ne_one : a2 ≠ 1 := by decide

/-- Concrete computation (non-trivial finite group `G = ℤ/2` acting on itself, `I = I_1 = 1`,
`vol(G, dg) = 1`): `O_1(1_{1}, dt) · vol(dt) = 1/2`.
Catalogue: nt-def-orbital-integral-11. -/
theorem orbitalIntegral_indicator_z2 (D : MulAction.OrbitalMeasure (⊤ : Subgroup Z2) ⊥) :
    D.orbitalIntegral (1 : Z2) (Set.indicator {1} 1) * (D.dt.real Set.univ : ℂ) = 1 / 2 := by
  rw [orbitalIntegral_mul_dt_of_finite D _ bot_le,
    Finset.sum_eq_single (1 : Z2) (fun g _ hg => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [show Fintype.card Z2 = 2 from rfl]
  · rw [Set.indicator_of_notMem]
    simpa [smul_eq_mul] using hg

/-- The stable class `Z2 × Z2` of the diagonal action, two classes `{(1,1), (a,a)}` and
`{(1,a), (a,1)}` (all centralisers trivial). -/
abbrev pairClass : SubMulAction Z2 (Z2 × Z2) := ⊤

/-- The two classes of `pairClass`, indexed by `Bool`. -/
def pairRep (b : Bool) : pairClass := ⟨(1, if b then a2 else 1), trivial⟩

/-- The classes of `pairClass` are those of `pairRep false` and `pairRep true`. -/
def pairQuotEquiv : Bool ≃ MulAction.orbitRel.Quotient Z2 pairClass :=
  Equiv.ofBijective (fun b => Quotient.mk _ (pairRep b)) ⟨fun b b' h => by
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h1 := congrArg (fun x : pairClass => (x : Z2 × Z2).1) hg
    have h2 := congrArg (fun x : pairClass => (x : Z2 × Z2).2) hg
    simp only [pairRep, SubMulAction.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one] at h1 h2
    subst h1
    cases b <;> cases b' <;> simp_all [a2_ne_one, a2_ne_one.symm], fun c => by
    induction c using Quotient.inductionOn with
    | h x =>
      refine ⟨decide ((x : Z2 × Z2).1 ≠ (x : Z2 × Z2).2), Quotient.sound ⟨(x : Z2 × Z2).1⁻¹, ?_⟩⟩
      obtain ⟨⟨u, v⟩, hx⟩ := x
      apply Subtype.ext
      simp only [SubMulAction.val_smul, pairRep]
      exact (show ∀ u v : Z2, u⁻¹ • (u, v) = (1, if decide (u ≠ v) = true then a2 else 1) by
        decide) u v⟩

/-- The sign character `ℤˣ →* ℂˣ`, `⟨-, κ⟩` for `κ ≠ 1` on `H¹ = ℤˣ`. -/
def signChar : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom

/-- A Tate–Nakayama map, trivial at `1` and the sign character elsewhere. -/
def tnSign (t : (⊤ : Subgroup I3)) : ℤˣ →* ℂˣ :=
  if t.1 = 1 then 1 else signChar

/-- Concrete computation (`G = ℤ/2` acting diagonally on `Z2 × Z2`, `κ = g3 ≠ 1` paired with
`inv ∈ ℤˣ` by the sign): `O^κ(f) = O_{(1,1)}(f) − O_{(1,a)}(f)`, the analogue of `O_e − O_{−e}`.
The class of `(1,a)` has `inv = -1` by injectivity of `inv(γ₀, -)`.
Catalogue: nt-def-orbital-integral-10. -/
theorem datumG3_kappaOrbitalIntegral_sign (dt : Measure Unit)
    (D : KappaOrbitalData (⊤ : Subgroup Z2) pairClass dt ℤˣ)
    (hbase : D.basepoint = pairRep false) (f : Z2 × Z2 → ℂ) :
    datumG3.kappaOrbitalIntegral tnSign D f =
      (D.meas (pairRep false)).orbitalIntegral (1, 1) f -
        (D.meas (pairRep true)).orbitalIntegral (1, a2) f := by
  have hκ : tnSign ⟨datumG3.κ, datumG3.mem_torus⟩ = signChar := if_neg g3_ne_one
  have hterm : ∀ b, (signChar (D.inv (pairQuotEquiv b).out) : ℂ) *
      (D.meas (pairQuotEquiv b).out).orbitalIntegral ((pairQuotEquiv b).out : Z2 × Z2) f =
      (signChar (D.inv (pairRep b)) : ℂ) *
        (D.meas (pairRep b)).orbitalIntegral (pairRep b : Z2 × Z2) f := fun b => by
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel Z2 pairClass) (pairRep b)
    rw [show (pairQuotEquiv b).out = g • pairRep b from hg.symm, D.inv_smul,
      orbitalIntegral_smul_of_finite]
  have h0 : D.inv (pairRep false) = 1 := hbase ▸ D.inv_basepoint
  have h1 : D.inv (pairRep true) = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h => ?_
    obtain ⟨g, hg⟩ := D.inv_injective _ _ (h.trans (hbase ▸ D.inv_basepoint).symm)
    have h1 := congrArg (fun x : pairClass => (x : Z2 × Z2).1) hg
    have h2 := congrArg (fun x : pairClass => (x : Z2 × Z2).2) hg
    simp only [pairRep, SubMulAction.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one] at h1 h2
    subst h1
    simp at h2
    exact a2_ne_one h2
  rw [PointedEndoscopicDatum.kappaOrbitalIntegral, hκ, KappaOrbitalData.kappaOrbitalIntegral,
    ← finsum_comp_equiv pairQuotEquiv, finsum_eq_sum_of_fintype, Fintype.sum_bool, hterm, hterm,
    h0, h1]
  simp [signChar, pairRep]
  ring

/-- Degenerate case (trivial group `G(𝔸) = 1`): `O_γ(1_D) = 1_D(γ)`, the counting measure on
`G_γ(F)` and `vol(G(O_𝔸)) = 1` leaving no normalising constant.
Catalogue: nt-def-global-orbital-integral-2. -/
theorem globalOrbitalIntegral_of_unit {Y : Type*} {I : Subgroup Unit} {γ : Y}
    (D : GlobalOrbitalMeasure (⊤ : Subgroup Unit) I γ) {V : Type*} {F 𝔤 : V → Type*}
    [∀ v, Field (F v)] [∀ v, AddCommGroup (𝔤 v)] [∀ v, Module (F v) (𝔤 v)] (comp : ∀ v, Y → 𝔤 v)
    (ϖ : ∀ v, F v) (L : ∀ v, Set (𝔤 v)) (d : {d : V →₀ ℤ // ∀ v, Even (d v)}) :
    D.globalOrbitalIntegral comp ϖ L d = divisorIndicator comp ϖ L d.1 γ := by
  have h := orbitalIntegral_mul_dt_of_unit D.toOrbitalMeasure γ (divisorIndicator comp ϖ L d.1)
  have hu : (Set.univ : Set I) = {1} := Set.ext fun x => by simp [Subsingleton.elim x 1]
  rw [D.dt_eq_count, measureReal_def, hu, Measure.count_singleton, ENNReal.toReal_one,
    Complex.ofReal_one, mul_one] at h
  exact h

/-- Concrete computation: for `D = 2 · v` over `ℚ` with `ϖ = 2` and `𝔤(O_v) = ℤ`,
`1_D(1/4) = 1`, as `1/4 ∈ 2⁻² ℤ` (not in `2² ℤ`).
Catalogue: nt-def-global-orbital-integral-2. -/
theorem divisorIndicator_quarter :
    divisorIndicator (F := fun _ : Unit => ℚ) (𝔤 := fun _ => ℚ) (fun _ (x : ℚ) => x) (fun _ => 2)
      (fun _ => Set.range (Int.cast : ℤ → ℚ)) (Finsupp.single () 2) (1 / 4) = 1 := by
  rw [divisorIndicator, Set.indicator_of_mem]
  · rfl
  · intro v
    show (1 / 4 : ℚ) ∈ (2 : ℚ) ^ (-(Finsupp.single () (2 : ℤ) v)) • Set.range (Int.cast : ℤ → ℚ)
    rw [Finsupp.single_eq_same]
    exact Set.mem_smul_set.mpr ⟨1, ⟨1, Int.cast_one⟩, by norm_num⟩

/-- Degenerate case: with no places, the global κ-orbital integral is the empty product `1`.
Catalogue: nt-def-global-orbital-integral. -/
theorem globalKappaOrbitalIntegral_of_isEmpty {G X J A : Empty → Type*} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, MulAction (G v) (X v)]
    [∀ v, Group (J v)] [∀ v, MeasurableSpace (J v)] [∀ v, CommGroup (A v)]
    {K : ∀ v, Subgroup (G v)} {S : ∀ v, SubMulAction (G v) (X v)} {dt : ∀ v, Measure (J v)}
    (D : ∀ v, KappaOrbitalData (K v) (S v) (dt v) (A v)) {Jhat : Type*} [CommGroup Jhat]
    [TopologicalSpace Jhat] (pair : ∀ v, A v →* PontryaginDual Jhat) (κ : Jhat)
    (f : ∀ v, X v → ℂ) : globalKappaOrbitalIntegral D pair κ f = 1 := by
  unfold globalKappaOrbitalIntegral
  have : Unique {c : ∀ v, MulAction.orbitRel.Quotient (G v) (S v) //
      {v | (D v).inv (c v).out ≠ 1}.Finite} :=
    ⟨⟨⟨fun v => v.elim, Set.toFinite _⟩⟩, fun c => Subtype.ext (funext fun v => v.elim)⟩
  rw [finsum_unique, finprod_of_isEmpty]

/-- Agreement: at a single place the global κ-orbital integral is the local κ-sum
`Σ_γ ⟨inv(γ₀, γ), κ⟩ O_γ(f)`, every class admissible (no almost-all condition bites).
Catalogue: nt-def-global-orbital-integral. -/
theorem globalKappaOrbitalIntegral_of_unique {G X J A : Unit → Type*} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, MulAction (G v) (X v)]
    [∀ v, Group (J v)] [∀ v, MeasurableSpace (J v)] [∀ v, CommGroup (A v)]
    {K : ∀ v, Subgroup (G v)} {S : ∀ v, SubMulAction (G v) (X v)} {dt : ∀ v, Measure (J v)}
    (D : ∀ v, KappaOrbitalData (K v) (S v) (dt v) (A v)) {Jhat : Type*} [CommGroup Jhat]
    [TopologicalSpace Jhat] (pair : ∀ v, A v →* PontryaginDual Jhat) (κ : Jhat)
    (f : ∀ v, X v → ℂ) :
    globalKappaOrbitalIntegral D pair κ f =
      ∑ᶠ c : MulAction.orbitRel.Quotient (G ()) (S ()),
        Circle.coeHom (pair () ((D ()).inv c.out) κ) *
          ((D ()).meas c.out).orbitalIntegral (c.out : X ()) (f ()) := by
  let e : MulAction.orbitRel.Quotient (G ()) (S ()) ≃
      {c : ∀ v, MulAction.orbitRel.Quotient (G v) (S v) // {v | (D v).inv (c v).out ≠ 1}.Finite} :=
    { toFun := fun q => ⟨fun _ => q, Set.toFinite _⟩
      invFun := fun c => c.1 ()
      left_inv := fun _ => rfl
      right_inv := fun c => Subtype.ext (funext fun u => by cases u; rfl) }
  unfold globalKappaOrbitalIntegral
  rw [← finsum_comp_equiv e]
  simp only [finprod_unique]
  rfl

end Endoscopy.OrbitalIntegralSanity

namespace RefinedNotions.KappaOrbitalData

open Endoscopy GaloisCohomology OrbitalIntegralSanity

section Unique

variable {Γ 𝒢 𝒳 S A A' : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] [MulAction 𝒢 𝒳]
  [CommGroup A] [CommGroup A'] {ρ : Γ →* MulAut 𝒢} {γ₀ : 𝒳}
  {θ : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A} {θ' : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A'}
  {e : S → 𝒳} {inv : S → A} {inv' : S → A'}

/-- The Galois group carries the values of a cocycle to its group of coefficients. -/
theorem apply_mem_of_mem_cocycles {I : Subgroup 𝒢} {c : Γ → 𝒢} (hc : c ∈ cocycles ρ I) (σ τ : Γ) :
    ρ σ (c τ) ∈ I := by
  have h := I.mul_mem (I.inv_mem (hc.2.1 σ)) (hc.2.1 (σ * τ))
  rwa [hc.2.2 σ τ, inv_mul_cancel_left] at h

/-- The product of two cocycles with values in a commutative group is a cocycle. -/
theorem mul_mem_cocycles {I : Subgroup 𝒢} (hI : ∀ a ∈ I, ∀ b ∈ I, a * b = b * a) {c c' : Γ → 𝒢}
    (hc : c ∈ cocycles ρ I) (hc' : c' ∈ cocycles ρ I) : c * c' ∈ cocycles ρ I := by
  refine ⟨hc.1.mul hc'.1, fun σ => I.mul_mem (hc.2.1 σ) (hc'.2.1 σ), fun σ τ => ?_⟩
  change c (σ * τ) * c' (σ * τ) = c σ * c' σ * ρ σ (c τ * c' τ)
  rw [hc.2.2, hc'.2.2, map_mul, mul_assoc, mul_assoc, ← mul_assoc (ρ σ (c τ)),
    hI _ (apply_mem_of_mem_cocycles hc σ τ) _ (hc'.2.1 σ), mul_assoc]

/-- The invariants are unique up to an automorphism of the group of labels. -/
theorem _root_.RefinedNotions.IsGaloisInvariant.exists_mulEquiv
    (hI : ∀ a ∈ MulAction.stabilizer 𝒢 γ₀, ∀ b ∈ MulAction.stabilizer 𝒢 γ₀, a * b = b * a)
    (h : IsGaloisInvariant ρ γ₀ θ e inv) (h' : IsGaloisInvariant ρ γ₀ θ' e inv') :
    ∃ α : A ≃* A', ∀ γ, inv' γ = α (inv γ) := by
  refine ⟨{ θ.symm.trans θ' with
    map_mul' := fun a b => ?_ }, fun γ => ?_⟩
  · obtain ⟨c, hc⟩ := Quotient.exists_rep (θ.symm a)
    obtain ⟨c', hc'⟩ := Quotient.exists_rep (θ.symm b)
    have key := (h.map_mul c c' ⟨_, mul_mem_cocycles hI c.2 c'.2⟩ rfl).trans (congrArg₂ (· * ·)
      ((congrArg θ hc).trans (θ.apply_symm_apply a))
      ((congrArg θ hc').trans (θ.apply_symm_apply b)))
    exact (congrArg θ' (θ.symm_apply_eq.2 key.symm)).trans ((h'.map_mul c c' _ rfl).trans
      (congrArg₂ (· * ·) (congrArg θ' hc) (congrArg θ' hc')))
  · exact θ'.symm_apply_eq.1 (StableConjugacySanity.stableInv_subsingleton ρ γ₀ (e γ)
      (h'.symm_inv_mem γ) (h.symm_inv_mem γ))

/-- The invariant of `γ₀` is trivial. -/
theorem invariant_eq_one {Γ 𝒢 𝒳 S A : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢]
    [MulAction 𝒢 𝒳] [CommGroup A] {ρ : Γ →* MulAut 𝒢} {γ₀ : 𝒳}
    {θ : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A} {e : S → 𝒳} {inv : S → A}
    (h : IsGaloisInvariant ρ γ₀ θ e inv) (γ : S) (hγ : e γ = γ₀) : inv γ = 1 := by
  subst hγ
  have h1 := h.map_mul (StableConjugacySanity.oneCocycle ρ _)
    (StableConjugacySanity.oneCocycle ρ _) (StableConjugacySanity.oneCocycle ρ _) (mul_one _).symm
  exact (θ.symm_apply_eq.1 (StableConjugacySanity.stableInv_subsingleton ρ _ _ (h.symm_inv_mem γ)
    (StableConjugacySanity.one_mem_stableInv_self ρ _))).trans (left_eq_mul.1 h1)

end Unique


section Kappa

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {X : Type*} [MulAction G X] {K : Subgroup G}
  {S : SubMulAction G X} {J : Type*} [Group J] [MeasurableSpace J] {dt : Measure J}
  {A A' : Type*} [CommGroup A] [CommGroup A']
  {Γ 𝒢 𝒳 : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] [MulAction 𝒢 𝒳] {ρ : Γ →* MulAut 𝒢}
  {γ₀ : 𝒳} {θ : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A} {θ' : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A'}

/-- With the invariants of the source as labels, the measures determine the κ-orbital integrals up
to the identification of `H¹(F_v, I_{γ₀})` with the group of labels. -/
theorem exists_kappaOrbitalIntegral_eq
    (hI : ∀ a ∈ MulAction.stabilizer 𝒢 γ₀, ∀ b ∈ MulAction.stabilizer 𝒢 γ₀, a * b = b * a)
    (D : KappaOrbitalData K S dt A) (D' : KappaOrbitalData K S dt A') (hD : D.meas = D'.meas)
    {e : S → 𝒳} (h : IsGaloisInvariant ρ γ₀ θ e D.inv) (h' : IsGaloisInvariant ρ γ₀ θ' e D'.inv) :
    ∃ α : A ≃* A', ∀ (κ : A' →* ℂˣ) (f : X → ℂ),
      D'.kappaOrbitalIntegral κ f = D.kappaOrbitalIntegral (κ.comp α) f := by
  obtain ⟨α, hα⟩ := h.exists_mulEquiv hI h'
  refine ⟨α, fun κ f => ?_⟩
  simp only [KappaOrbitalData.kappaOrbitalIntegral, hD, hα]
  rfl

/-- The labels of the source cannot be permuted: if four classes have the invariants `0, 1, 2, 3` in
`ℤ/4`, they do not have the invariants `0, 2, 1, 3`. -/
theorem not_isGaloisInvariant_swap {γ₀ : 𝒳}
    {θ θ' : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ Multiplicative (ZMod 4)} {e : ZMod 4 → 𝒳}
    (hI : ∀ a ∈ MulAction.stabilizer 𝒢 γ₀, ∀ b ∈ MulAction.stabilizer 𝒢 γ₀, a * b = b * a)
    (h : IsGaloisInvariant ρ γ₀ θ e Multiplicative.ofAdd) :
    ¬ IsGaloisInvariant ρ γ₀ θ' e fun γ => .ofAdd (Equiv.swap 1 2 γ) := by
  intro h'
  obtain ⟨α, hα⟩ := h.exists_mulEquiv hI h'
  have h1 : α (.ofAdd 1) = .ofAdd 2 := (hα 1).symm
  have h2 : α (.ofAdd 2) = .ofAdd 1 := (hα 2).symm
  have h3 : α (.ofAdd 2) = α (.ofAdd 1) * α (.ofAdd 1) := by rw [← map_mul]; rfl
  rw [h1, h2] at h3
  exact absurd h3 (by decide)

end Kappa

section Existence

/-- The group `G` consists of the rational points of `𝒢`, and `X` of rational points of a space `𝒳`
with an action of `𝒢`. The Galois group is `Γ`. -/
structure IsRational {Γ 𝒢 𝒳 G X : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] [MulAction 𝒢 𝒳]
    [Group G] [MulAction G X] (ρ : Γ →* MulAut 𝒢) (ρX : Γ →* Equiv.Perm 𝒳) (j : G →* 𝒢)
    (e : X → 𝒳) : Prop where
  isLocallyConstant : ∀ g, IsLocallyConstant fun σ => ρ σ g
  apply_smul : ∀ σ (g : 𝒢) (x : 𝒳), ρX σ (g • x) = ρ σ g • ρX σ x
  injective_group : Function.Injective j
  injective_point : Function.Injective e
  smul_point : ∀ (g : G) (x : X), e (g • x) = j g • e x
  mem_range_iff : ∀ g, g ∈ j.range ↔ ∀ σ, ρ σ g = g
  map_point : ∀ σ x, ρX σ (e x) = e x

variable {Γ 𝒢 𝒳 G X : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] [MulAction 𝒢 𝒳]
    [Group G] [MulAction G X] {ρ : Γ →* MulAut 𝒢} {ρX : Γ →* Equiv.Perm 𝒳} {j : G →* 𝒢}
    {e : X → 𝒳}

/-- The stable class of `γ₀`: the rational points that are conjugate to it over the closure. -/
def IsRational.stableClass (R : IsRational ρ ρX j e) (γ₀ : X) : SubMulAction G X where
  carrier := {γ | ∃ g : 𝒢, g • e γ₀ = e γ}
  smul_mem' := by
    rintro h γ ⟨g, hg⟩
    exact ⟨j h * g, by rw [mul_smul, hg, R.smul_point]⟩

namespace IsRational

variable (R : IsRational ρ ρX j e) {γ₀ γ γ' : X} {g g' : 𝒢}

include R in
/-- The difference `g⁻¹ σ(g)` of a transporter between rational points fixes the first one. -/
theorem inv_mul_apply_mem (hg : g • e γ₀ = e γ) (σ : Γ) :
    g⁻¹ * ρ σ g ∈ MulAction.stabilizer 𝒢 (e γ₀) := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, ← R.map_point σ γ₀, ← R.apply_smul, hg,
    R.map_point, R.map_point, ← hg, inv_smul_smul]

include R in
/-- The cocycle of a stably conjugate element. -/
theorem mem_cocycles (hg : g • e γ₀ = e γ) :
    (fun σ => g⁻¹ * ρ σ g) ∈ cocycles ρ (MulAction.stabilizer 𝒢 (e γ₀)) := by
  refine ⟨(R.isLocallyConstant g).comp fun x => g⁻¹ * x, R.inv_mul_apply_mem hg, fun σ τ => ?_⟩
  change g⁻¹ * ρ (σ * τ) g = g⁻¹ * ρ σ g * ρ σ (g⁻¹ * ρ τ g)
  rw [map_mul ρ, map_mul (ρ σ), map_inv, mul_assoc, mul_inv_cancel_left]
  rfl

include R in
/-- The conjugation by a transporter carries rational elements of the centraliser to such. -/
theorem exists_conj (hI : ∀ a ∈ MulAction.stabilizer 𝒢 (e γ₀),
      ∀ b ∈ MulAction.stabilizer 𝒢 (e γ₀), a * b = b * a) (hg : g • e γ₀ = e γ)
    (t : MulAction.stabilizer G γ₀) :
    ∃ s : MulAction.stabilizer G γ, j s = g * j t * g⁻¹ := by
  have ht : j t ∈ MulAction.stabilizer 𝒢 (e γ₀) := by
    rw [MulAction.mem_stabilizer_iff, ← R.smul_point, t.2]
  obtain ⟨s, hs⟩ := (R.mem_range_iff (g * j t * g⁻¹)).2 fun σ => by
    have h := hI _ (R.inv_mul_apply_mem hg σ) _ ht
    rw [map_mul, map_mul, map_inv, (R.mem_range_iff _).1 ⟨t, rfl⟩ σ]
    calc ρ σ g * j t * (ρ σ g)⁻¹ = g * (g⁻¹ * ρ σ g * j t) * (ρ σ g)⁻¹ := by group
      _ = g * j t * g⁻¹ := by rw [h]; group
  refine ⟨⟨s, R.injective_point ?_⟩, hs⟩
  rw [R.smul_point, hs, ← hg, ← mul_smul, inv_mul_cancel_right, mul_smul,
    MulAction.mem_stabilizer_iff.1 ht]

include R in
/-- The canonical isomorphism between the centralisers of stably conjugate elements. -/
theorem exists_iso (hI : ∀ a ∈ MulAction.stabilizer 𝒢 (e γ₀),
      ∀ b ∈ MulAction.stabilizer 𝒢 (e γ₀), a * b = b * a) (hg : g • e γ₀ = e γ) :
    ∃ φ : MulAction.stabilizer G γ₀ ≃* MulAction.stabilizer G γ,
      ∀ t, j (φ t) = g * j t * g⁻¹ := by
  have hg' : g⁻¹ • e γ = e γ₀ := by rw [← hg, inv_smul_smul]
  have hI' : ∀ a ∈ MulAction.stabilizer 𝒢 (e γ), ∀ b ∈ MulAction.stabilizer 𝒢 (e γ),
      a * b = b * a := by
    have key : ∀ a ∈ MulAction.stabilizer 𝒢 (e γ), g⁻¹ * a * g ∈ MulAction.stabilizer 𝒢 (e γ₀) :=
      fun a ha => by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hg, mul_smul, MulAction.mem_stabilizer_iff.1 ha,
          hg']
    intro a ha b hb
    have h := hI _ (key a ha) _ (key b hb)
    calc a * b = g * (g⁻¹ * a * g * (g⁻¹ * b * g)) * g⁻¹ := by group
      _ = b * a := by rw [h]; group
  choose f hf using R.exists_conj hI hg
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f fun a b => Subtype.ext (R.injective_group ?_))
    ⟨fun a b h => Subtype.ext (R.injective_group ?_), fun s => ?_⟩, hf⟩
  · rw [hf, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hf, hf]
    group
  · have h' := congrArg (fun x : MulAction.stabilizer G γ => j x) h
    change j (f a) = j (f b) at h'
    rw [hf, hf] at h'
    exact mul_left_cancel (mul_right_cancel h')
  · obtain ⟨t, ht⟩ := R.exists_conj hI' hg' s
    refine ⟨t, Subtype.ext (R.injective_group ?_)⟩
    change j (f t) = j s
    rw [hf, ht]
    group

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {A : Type*} [CommGroup A]

/-- The invariants of the source are labels: a stable class with commutative centralisers has
κ-orbital data with these labels as soon as it has compatible orbital measures. -/
theorem exists_kappaOrbitalData (γ₀ : X) (K : Subgroup G) (hI : ∀ a ∈ MulAction.stabilizer 𝒢 (e γ₀),
      ∀ b ∈ MulAction.stabilizer 𝒢 (e γ₀), a * b = b * a)
    (θ : H1 ρ (MulAction.stabilizer 𝒢 (e γ₀)) ≃ A)
    (hθ : ∀ c c' c'' : cocycles ρ (MulAction.stabilizer 𝒢 (e γ₀)), c''.1 = c.1 * c'.1 →
      θ (Quotient.mk _ c'') = θ (Quotient.mk _ c) * θ (Quotient.mk _ c'))
    (dg : Measure G) (dt : Measure (MulAction.stabilizer G γ₀))
    (hμ : ∀ (γ : R.stableClass γ₀)
      (φ : MulAction.stabilizer G γ₀ ≃* MulAction.stabilizer G (γ : X)),
      ∃ m : MulAction.OrbitalMeasure K (MulAction.stabilizer G (γ : X)),
        m.dh = dg ∧ m.dt = dt.map φ) :
    ∃ D : KappaOrbitalData K (R.stableClass γ₀) dt A,
      IsGaloisInvariant ρ (e γ₀) θ (fun γ : R.stableClass γ₀ => e γ) D.inv := by
  choose g hg using fun γ : R.stableClass γ₀ => γ.2
  choose φ hφ using fun γ : R.stableClass γ₀ => R.exists_iso hI (hg γ)
  choose m hm hm' using fun γ : R.stableClass γ₀ => hμ γ (φ γ)
  let inv (γ : R.stableClass γ₀) : A := θ (Quotient.mk _ ⟨_, R.mem_cocycles (hg γ)⟩)
  have hinv (γ : R.stableClass γ₀) : θ.symm (inv γ) ∈ stableInv ρ (e γ₀) (e γ) := by
    refine ⟨⟨_, R.mem_cocycles (hg γ)⟩, (θ.symm_apply_apply _).symm, g γ, hg γ, fun σ => rfl⟩
  have hsub (γ : X) := StableConjugacySanity.stableInv_subsingleton ρ (e γ₀) (e γ)
  refine ⟨{
    basepoint := ⟨γ₀, 1, one_smul _ _⟩
    iso := φ
    iso_smul := fun h γ t => R.injective_group ?_
    meas := m
    dg_eq := fun γ γ' => (hm γ).trans (hm γ').symm
    dt_eq := hm'
    inv := inv
    inv_basepoint := ?_
    inv_smul := fun h γ => θ.symm.injective ?_
    inv_injective := fun γ γ' h => ?_ }, ⟨hθ, hinv⟩⟩
  · have ht : j t ∈ MulAction.stabilizer 𝒢 (e γ₀) := by
      rw [MulAction.mem_stabilizer_iff, ← R.smul_point, t.2]
    have hc : (j h * g γ)⁻¹ * g (h • γ) ∈ MulAction.stabilizer 𝒢 (e γ₀) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, hg, SubMulAction.val_smul, R.smul_point, ← hg γ,
        mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_smul]
    rw [map_mul, map_mul, map_inv, hφ, hφ]
    calc g (h • γ) * j t * (g (h • γ))⁻¹
        = j h * g γ * ((j h * g γ)⁻¹ * g (h • γ) * j t) * (g (h • γ))⁻¹ := by group
      _ = j h * (g γ * j t * (g γ)⁻¹) * (j h)⁻¹ := by rw [hI _ hc _ ht]; group
  · have h1 := hθ (StableConjugacySanity.oneCocycle ρ _) (StableConjugacySanity.oneCocycle ρ _)
      (StableConjugacySanity.oneCocycle ρ _) (mul_one _).symm
    exact (θ.symm_apply_eq.1 (hsub γ₀ (hinv _)
      (StableConjugacySanity.one_mem_stableInv_self ρ (e γ₀)))).trans (left_eq_mul.1 h1)
  · refine hsub _ (hinv (h • γ)) ?_
    obtain ⟨c, hc, k, hk, hck⟩ := hinv γ
    refine ⟨c, hc, j h * k, ?_, fun σ => ?_⟩
    · rw [mul_smul, hk, SubMulAction.val_smul, R.smul_point]
    · rw [hck, map_mul, (R.mem_range_iff _).1 ⟨h, rfl⟩ σ]
      group
  · obtain ⟨a, ha, h'⟩ := Quotient.exact (θ.injective h)
    obtain ⟨k, hk⟩ := (R.mem_range_iff (g γ' * (g γ * a)⁻¹)).2 fun σ => by
      have h2 : (g γ')⁻¹ * ρ σ (g γ') = a⁻¹ * ((g γ)⁻¹ * ρ σ (g γ)) * ρ σ a := h' σ
      rw [map_mul, map_inv, map_mul, eq_mul_of_inv_mul_eq h2]
      group
    refine ⟨k, Subtype.ext (R.injective_point ?_)⟩
    rw [SubMulAction.val_smul, R.smul_point, hk, ← hg γ, mul_smul, mul_inv_rev, mul_smul,
      inv_smul_smul, ← hg γ']
    congr 1
    rw [inv_smul_eq_iff, MulAction.mem_stabilizer_iff.1 ha]

end IsRational

end Existence

section Example

/-- The integers act on two points, the odd ones by the exchange. -/
local instance : MulAction (Multiplicative ℤ) Bool :=
  MulAction.compHom Bool (zpowersHom (Equiv.Perm Bool) (Equiv.swap false true))

/-- The group `{±1}` acts on the integers by the sign. -/
def signAction : ℤˣ →* MulAut (Multiplicative ℤ) :=
  (MulAutMultiplicative ℤ).symm.toMonoidHom.comp (DistribMulAction.toAddAut ℤˣ ℤ)

theorem signAction_apply (u : ℤˣ) (n : Multiplicative ℤ) :
    signAction u n = .ofAdd (u * n.toAdd) := rfl

theorem smul_bool (n : Multiplicative ℤ) (b : Bool) :
    n • b = if Even n.toAdd then b else !b := by
  change ((Equiv.swap false true : Equiv.Perm Bool) ^ n.toAdd) b = _
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [hk, ← two_mul, _root_.zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow,
      Equiv.Perm.one_apply]
  · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 h
    rw [hk, zpow_add_one, _root_.zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul]
    cases b <;> rfl

/-- The stabiliser of a point consists of the even integers. -/
theorem mem_stabilizer_false (n : Multiplicative ℤ) :
    n ∈ MulAction.stabilizer (Multiplicative ℤ) false ↔ Even n.toAdd := by
  rw [MulAction.mem_stabilizer_iff, smul_bool]
  split_ifs with h <;> simp [h]


theorem isRational_bool :
    IsRational signAction (1 : ℤˣ →* Equiv.Perm Bool) (1 : Unit →* Multiplicative ℤ)
      (id : Bool → Bool) where
  isLocallyConstant _ := IsLocallyConstant.of_discrete _
  apply_smul u n b := by
    change n • b = signAction u n • b
    rw [smul_bool, smul_bool, signAction_apply, toAdd_ofAdd]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  injective_group _ _ _ := rfl
  injective_point := Function.injective_id
  smul_point _ b := (one_smul (Multiplicative ℤ) b).symm
  mem_range_iff n := by
    constructor
    · rintro ⟨_, rfl⟩ u
      exact map_one _
    · intro h
      have h1 : -n.toAdd = n.toAdd := by
        simpa [signAction_apply] using congrArg Multiplicative.toAdd (h (-1))
      exact ⟨(), (toAdd_eq_zero.1 (by omega)).symm⟩
  map_point _ _ := rfl

/-- The cocycles of `{±1}` with values in the even integers. -/
abbrev evenCocycles : Set (ℤˣ → Multiplicative ℤ) :=
  cocycles signAction (MulAction.stabilizer (Multiplicative ℤ) false)

theorem even_of_mem_evenCocycles (c : evenCocycles) (u : ℤˣ) : Even (c.1 u).toAdd :=
  (mem_stabilizer_false _).1 (c.2.2.1 u)

theorem apply_one_of_mem_evenCocycles (c : evenCocycles) : c.1 1 = 1 := by
  have h := c.2.2.2 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact left_eq_mul.1 h

/-- The class of a cocycle: whether its value at `-1` is divisible by four. -/
def cocycleSign (c : evenCocycles) : ℤˣ := if 4 ∣ (c.1 (-1)).toAdd then 1 else -1

theorem cocycleSign_eq_iff (c c' : evenCocycles) :
    cocycleSign c = cocycleSign c' ↔ (cohomologous signAction _).r c c' := by
  obtain ⟨a, ha⟩ := even_of_mem_evenCocycles c (-1)
  obtain ⟨a', ha'⟩ := even_of_mem_evenCocycles c' (-1)
  have h1 : cocycleSign c = cocycleSign c' ↔ (4 ∣ a + a ↔ 4 ∣ a' + a') := by
    rw [cocycleSign, cocycleSign, ha, ha']
    split_ifs with h h' h' <;> simp [h, h']
  rw [h1]
  constructor
  · intro h
    refine ⟨.ofAdd (a - a'), (mem_stabilizer_false _).2 ?_, fun u => ?_⟩
    · rw [toAdd_ofAdd, Int.even_iff]
      omega
    · rcases Int.units_eq_one_or u with rfl | rfl
      · rw [apply_one_of_mem_evenCocycles, apply_one_of_mem_evenCocycles]
        simp
      · refine Multiplicative.toAdd.injective ?_
        rw [signAction_apply, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, ha, ha']
        simp
  · rintro ⟨b, hb, h⟩
    have h2 := congrArg Multiplicative.toAdd (h (-1))
    rw [signAction_apply, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_ofAdd, ha, ha'] at h2
    obtain ⟨k, hk⟩ := (mem_stabilizer_false _).1 hb
    simp at h2
    omega

/-- The first cohomology of `{±1}` with values in the even integers has two elements. -/
def evenH1Equiv : H1 signAction (MulAction.stabilizer (Multiplicative ℤ) false) ≃ ℤˣ :=
  Equiv.ofBijective (Quotient.lift cocycleSign fun c c' h => (cocycleSign_eq_iff c c').2 h) <| by
    constructor
    · intro x y
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact fun h => Quotient.sound ((cocycleSign_eq_iff _ _).1 h)
    · intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨Quotient.mk _ (StableConjugacySanity.oneCocycle _ _), if_pos (dvd_zero _)⟩
      · refine ⟨Quotient.mk _ ⟨fun u => if u = 1 then 1 else .ofAdd 2,
          IsLocallyConstant.of_discrete _, fun u => (mem_stabilizer_false _).2 ?_,
          fun u v => ?_⟩, if_neg ?_⟩
        · dsimp only
          split_ifs <;> decide
        · rcases Int.units_eq_one_or u with rfl | rfl <;>
            rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        · decide

theorem evenH1Equiv_mul (c c' c'' : evenCocycles) (h : c''.1 = c.1 * c'.1) :
    evenH1Equiv (Quotient.mk _ c'') =
      evenH1Equiv (Quotient.mk _ c) * evenH1Equiv (Quotient.mk _ c') := by
  change cocycleSign c'' = cocycleSign c * cocycleSign c'
  obtain ⟨a, ha⟩ := even_of_mem_evenCocycles c (-1)
  obtain ⟨a', ha'⟩ := even_of_mem_evenCocycles c' (-1)
  rw [cocycleSign, cocycleSign, cocycleSign, h, Pi.mul_apply, toAdd_mul, ha, ha']
  split_ifs <;> first | rfl | omega

/-- Two points, conjugate over the closure but not over the base, with their invariants. The
κ-orbital integral of the sign is the difference of the values. -/
theorem exists_kappaOrbitalIntegral_bool :
    ∃ D : KappaOrbitalData (⊤ : Subgroup Unit) (isRational_bool.stableClass false)
        (Measure.dirac (1 : MulAction.stabilizer Unit false)) ℤˣ,
      IsGaloisInvariant signAction false evenH1Equiv
        (fun γ : isRational_bool.stableClass false => (γ : Bool)) D.inv ∧
        ∀ f : Bool → ℂ, D.kappaOrbitalIntegral signChar f = f false - f true := by
  have hμ (γ : isRational_bool.stableClass false)
      (φ : MulAction.stabilizer Unit false ≃* MulAction.stabilizer Unit (γ : Bool)) :
      (unitOrbitalMeasure (MulAction.stabilizer Unit (γ : Bool))).dt =
        (Measure.dirac 1).map φ := by
    rw [Measure.map_dirac' Subsingleton.measurable, map_one]
    rfl
  obtain ⟨D, hD⟩ := isRational_bool.exists_kappaOrbitalData false ⊤
    (fun a _ b _ => mul_comm a b) evenH1Equiv evenH1Equiv_mul (Measure.dirac 1)
    (Measure.dirac (1 : MulAction.stabilizer Unit false))
    (fun γ φ => ⟨unitOrbitalMeasure _, rfl, hμ γ φ⟩)
  have hmem (b : Bool) : b ∈ isRational_bool.stableClass false := by
    cases b
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨.ofAdd 1, smul_bool _ _⟩
  have h0 : D.inv ⟨false, hmem false⟩ = 1 :=
    (evenH1Equiv.symm_apply_eq.1 (StableConjugacySanity.stableInv_subsingleton _ _ _
      (hD.symm_inv_mem _) (StableConjugacySanity.one_mem_stableInv_self signAction false))).trans
      (show cocycleSign (StableConjugacySanity.oneCocycle _ _) = 1 from if_pos (dvd_zero 4))
  have h1 : D.inv ⟨true, hmem true⟩ = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h => ?_
    obtain ⟨g, hg⟩ := D.inv_injective _ _ (h.trans h0.symm)
    exact Bool.noConfusion (show true = false from congrArg Subtype.val hg)
  have hint (γ : isRational_bool.stableClass false) (f : Bool → ℂ) :
      (D.meas γ).orbitalIntegral (γ : Bool) f = f γ := by
    have h := orbitalIntegral_mul_dt_of_unit (D.meas γ) (γ : Bool) f
    have h2 : (D.meas γ).dt.real Set.univ = 1 := by
      rw [D.dt_eq, measureReal_def, Measure.map_apply Subsingleton.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ, ENNReal.toReal_one]
    rwa [h2, Complex.ofReal_one, mul_one] at h
  refine ⟨D, hD, fun f => ?_⟩
  rw [kappaOrbitalIntegral_of_unit, ← finsum_comp_equiv (Equiv.subtypeUnivEquiv hmem).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_bool]
  change (signChar (D.inv ⟨true, hmem true⟩) : ℂ) *
    (D.meas ⟨true, hmem true⟩).orbitalIntegral (true : Bool) f +
    (signChar (D.inv ⟨false, hmem false⟩) : ℂ) *
    (D.meas ⟨false, hmem false⟩).orbitalIntegral (false : Bool) f = _
  rw [h0, h1, hint ⟨true, hmem true⟩, hint ⟨false, hmem false⟩]
  simp [signChar]
  ring

end Example

end RefinedNotions.KappaOrbitalData
