import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Canon.RepresentationTheory.HarishChandraModule.Profinite.Sanity
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open LieAlgebra PowerSeries ProfiniteHarishChandraSanity

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.RepresentationTheory.HarishChandraModule.Profinite

variable (k : Type*) [Field k]




/-- The ideal `tⁱ O` of `O = k⟦t⟧`. -/
def tIdeal (i : ℕ) : Ideal k⟦X⟧ := Ideal.span {(PowerSeries.X : k⟦X⟧) ^ i}

variable {k} in
theorem mem_tIdeal {i : ℕ} {f : k⟦X⟧} :
    f ∈ tIdeal k i ↔ ∀ m, m < i → PowerSeries.coeff (R := k) m f = 0 :=
  Ideal.mem_span_singleton.trans PowerSeries.X_pow_dvd_iff

/-- The first `i` coefficients of a power series. -/
def truncation (i : ℕ) : k⟦X⟧ →ₗ[k] (Fin i → k) :=
  LinearMap.pi fun j => PowerSeries.coeff (R := k) (j : ℕ)

theorem ker_truncation (i : ℕ) :
    LinearMap.ker (truncation k i) = (tIdeal k i).restrictScalars k := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_tIdeal]
  exact ⟨fun h m hm => congrFun h ⟨m, hm⟩, fun h => funext fun j => h j j.2⟩

/-- `O/tⁱ O` is finite-dimensional. -/
theorem finiteDimensional_tQuotient (i : ℕ) :
    FiniteDimensional k (k⟦X⟧ ⧸ (tIdeal k i).restrictScalars k) :=
  LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ (ker_truncation k i)).symm.trans
      (truncation k i).quotKerEquivRange).symm

/-- The Lie ideal `tⁱ O` of the abelian Lie algebra `O`. -/
def arcIdeal (i : ℕ) : LieIdeal k k⟦X⟧ :=
  { (tIdeal k i).restrictScalars k with
    lie_mem := fun {x m} _ => by
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]; exact zero_mem _ }

variable {k} in
theorem mem_arcIdeal {i : ℕ} {f : k⟦X⟧} : f ∈ arcIdeal k i ↔ f ∈ tIdeal k i := Iff.rfl

variable {k} in
theorem sub_mem_arcIdeal {i : ℕ} {f g : k⟦X⟧} : f - g ∈ arcIdeal k i ↔
    ∀ m, m < i → PowerSeries.coeff (R := k) m f = PowerSeries.coeff (R := k) m g := by
  simp only [mem_arcIdeal, mem_tIdeal, map_sub, sub_eq_zero]

/-- `O = k⟦t⟧ = lim O/tⁱ`, with `h_i = tⁱ O`. -/
def arcStructure : ProfiniteStructure k k⟦X⟧ ℕ where
  ideal := arcIdeal k
  antitone := by
    intro i j hij f hf
    exact mem_arcIdeal.2 (mem_tIdeal.2 fun m hm =>
      mem_tIdeal.1 (mem_arcIdeal.1 hf) m (lt_of_lt_of_le hm hij))
  finiteCodim i := finiteDimensional_tQuotient k i
  iInf_eq_bot := by
    refine eq_bot_iff.2 fun f hf => ?_
    refine (LieSubmodule.mem_bot f).2 (PowerSeries.ext fun n => ?_)
    have h : f ∈ arcIdeal k (n + 1) := iInf_le (arcIdeal k) (n + 1) hf
    exact (mem_tIdeal.1 (mem_arcIdeal.1 h) n (Nat.lt_add_one n)).trans (map_zero _).symm
  complete f hf := by
    have key : ∀ i j : ℕ, i ≤ j → ∀ m, m < i →
        PowerSeries.coeff (R := k) m (f i) = PowerSeries.coeff (R := k) m (f j) := by
      intro i j hij m hm
      first
        | exact (sub_mem_arcIdeal.1 (hf i j hij) m hm).symm
        | exact sub_mem_arcIdeal.1 (hf i j hij) m hm
        | exact (sub_mem_arcIdeal.1 (hf hij) m hm).symm
        | exact sub_mem_arcIdeal.1 (hf hij) m hm
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (R := k) n (f (n + 1)), fun i => ?_⟩
    have hx : ∀ m, m < i → PowerSeries.coeff (R := k) m
        (PowerSeries.mk fun n => PowerSeries.coeff (R := k) n (f (n + 1))) =
          PowerSeries.coeff (R := k) m (f i) := fun m hm =>
      (PowerSeries.coeff_mk _ _).trans (key (m + 1) i hm m (Nat.lt_add_one m))
    first
      | exact sub_mem_arcIdeal.2 hx
      | exact sub_mem_arcIdeal.2 fun m hm => (hx m hm).symm

/-- The `O`-module `O/t²`. -/
abbrev Jet := k⟦X⟧ ⧸ tIdeal k 2

/-- The abelian Lie algebra `O` acts on `O/t²` by multiplication. -/
instance : LieRingModule k⟦X⟧ (Jet k) := LieRingModule.ofAssociativeModule

instance : LieModule k k⟦X⟧ (Jet k) := LieModule.ofAssociativeModule

variable {k} in
theorem jet_lie (x : k⟦X⟧) (v : Jet k) : ⁅x, v⁆ = x • v := rfl

/-- `O/t²` is finite-dimensional. -/
instance : FiniteDimensional k (Jet k) :=
  haveI := finiteDimensional_tQuotient k 2
  LinearEquiv.finiteDimensional (Submodule.Quotient.restrictScalarsEquiv k (tIdeal k 2))

/-- `𝔾ₘ(O)` acts on `O/t²` by multiplication. -/
def jetRep : Representation k k⟦X⟧ˣ (Jet k) :=
  (Module.toModuleEnd k (S := k⟦X⟧) (Jet k)).toMonoidHom.comp (Units.coeHom k⟦X⟧)

variable {k} in
theorem jetRep_apply (u : k⟦X⟧ˣ) (v : Jet k) : jetRep k u v = (u : k⟦X⟧) • v := rfl

variable {k} in
theorem smul_jet_eq_zero {x : k⟦X⟧} (hx : x ∈ tIdeal k 2) (v : Jet k) : x • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hx

/-- The `t`-adic filtration of `O/t²` by `O`-submodules: `0`, `t O/t²`, `O/t²` in degrees
`≤ -2`, `-1`, `≥ 0`. -/
def jetFiltO (p : ℤ) : Submodule k⟦X⟧ (Jet k) :=
  if p < -1 then ⊥ else if p = -1 then Submodule.map (tIdeal k 2).mkQ (tIdeal k 1) else ⊤

theorem jetFiltO_mono : Monotone (jetFiltO k) := by
  intro p q hpq
  unfold jetFiltO
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The `t`-adic filtration as `k`-subspaces. -/
def jetFilt (p : ℤ) : Submodule k (Jet k) := (jetFiltO k p).restrictScalars k

theorem jetFilt_mono : Monotone (jetFilt k) := fun _ _ hpq _ hv => jetFiltO_mono k hpq hv

variable {k} in
theorem smul_mem_jetFilt (x : k⟦X⟧) {p : ℤ} {v : Jet k} (hv : v ∈ jetFilt k p) :
    x • v ∈ jetFilt k p :=
  (jetFiltO k p).smul_mem x hv

variable {k} in
theorem jetRep_lie (u : k⟦X⟧ˣ) (x : k⟦X⟧) (v : Jet k) :
    jetRep k u ⁅x, v⁆ = ⁅x, jetRep k u v⁆ := by
  rw [jetRep_apply, jetRep_apply, jet_lie, jet_lie, smul_smul, smul_smul, mul_comm]

/-- Non-degeneracy: the middle step `t O/t²` of the filtration is neither `0` nor everything
(`t ∈ F_{-1}` is nonzero, `1 ∉ F_{-1}`). -/
theorem jetFilt_neg_one_ne :
    (Submodule.Quotient.mk X : Jet k) ∈ jetFilt k (-1) ∧ (Submodule.Quotient.mk X : Jet k) ≠ 0 ∧
      (Submodule.Quotient.mk 1 : Jet k) ∉ jetFilt k (-1) := by
  have h1 : jetFilt k (-1) = (Submodule.map (tIdeal k 2).mkQ (tIdeal k 1)).restrictScalars k := by
    simp [jetFilt, jetFiltO]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Submodule.restrictScalars_mem]
    exact ⟨X, mem_tIdeal.2 fun m hm => by simp [coeff_X, show m = 0 by omega], rfl⟩
  · rw [Ne, Submodule.Quotient.mk_eq_zero, mem_tIdeal]
    intro h
    simpa using h 1 (by omega)
  · rw [h1, Submodule.restrictScalars_mem]
    rintro ⟨y, hy, hy'⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, mem_tIdeal] at hy'
    have := hy' 0 (by omega)
    rw [map_sub, mem_tIdeal.1 hy 0 (by omega), coeff_one] at this
    simp at this

/-- `O/t²` with its `t`-adic filtration, an object of `Fil O-mod` (killed by `h_2 = t² O`). -/
def jetProfiniteFilteredModule : (arcStructure k).FilteredModule (Jet k) where
  filt := jetFilt k
  exists_mem_filt v := ⟨0, by simp [jetFilt, jetFiltO]⟩
  mono := jetFilt_mono k
  lie_mem x p _ hv := jetFilt_mono k (by omega : p ≤ p + 1) (smul_mem_jetFilt x hv)
  discrete v := ⟨2, fun x hx => smul_jet_eq_zero (mem_arcIdeal.1 hx) v⟩

/-- The Lie algebra of `𝔾ₘ(O)`, as it lies in the affine Lie algebra of `arcDatum`, is `O`. -/
def arcLieEquiv [Infinite k] : (arcDatum k).pair.lieAlgebra ≃ₗ⁅k⁆ k⟦X⟧ := by
  first
    | exact (arcDatum k).pair.lieEquiv.symm.trans
        ComplementaryLemmas.RegularFunctions.powerSeriesUnitsLieEquiv.symm
    | exact (arcDatum k).pair.lieEquiv.symm.trans
        ComplementaryLemmas.RegularFunctions.powerSeriesUnitsLieEquiv

/-- `𝔾ₘ(O)` is commutative, so it acts trivially on its Lie algebra. -/
theorem arc_adjoint [Infinite k] (κ : k⟦X⟧ˣ)
    (ξ : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring) :
    HopfAlgebra.PointDerivation.adjoint ((arcDatum k).pair.regular.eval κ) ξ = ξ := by
  have h : ∀ y ∈ (arcDatum k).pair.lieAlgebra,
      ((arcDatum k).pair.Ad κ : Module.End k (ComplementaryLemmas.AffineLie k⟦X⟧)) y = y := by
    intro y hy
    first
      | obtain ⟨c, rfl⟩ := hy
        exact Prod.ext rfl (mul_zero (κ : k⟦X⟧))
      | obtain ⟨a, b⟩ := y
        obtain rfl : b = 0 := hy
        exact Prod.ext rfl (mul_zero (κ : k⟦X⟧))
      | obtain ⟨a, b⟩ := y
        simp_all [arcDatum, ComplementaryLemmas.affineArcPair, ComplementaryLemmas.affinePair]
  refine (arcDatum k).pair.lieEquiv.injective (Subtype.ext ?_)
  refine ((arcDatum k).pair.lieEquiv_adjoint κ ξ).trans ?_
  exact h _ ((arcDatum k).pair.lieEquiv ξ).2

/-- The trivial action of `𝔾ₘ(O)` has derivative `0`. -/
theorem hasDerivative_of_trivial [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    {D : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring → Module.End k V}
    (hD : ∀ ξ, D ξ = 0) (ℓ : Module.Dual k V) :
    (arcDatum k).pair.regular.HasDerivative (fun _ => (1 : Module.End k V)) D ℓ := by
  intro v
  refine ⟨algebraMap k _ (ℓ v),
    fun x => AlgHom.commutes ((arcDatum k).pair.regular.eval x) _, fun ξ => ?_⟩
  rw [hD, LinearMap.zero_apply, map_zero]
  have h1 : ξ.1.ofConv 1 = 0 := by
    have h := ξ.2 1 1
    simpa using h
  have h2 : ξ.1.ofConv (algebraMap k _ (ℓ v)) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  exact h2

/-- On a Lie algebra with trivial action of `𝔾ₘ(O)`, the linear forms along which the action has
derivative `0` separate the points. -/
theorem exists_hasDerivative_of_trivial [Infinite k] {h : Type*} [LieRing h] [LieAlgebra k h]
    {D : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring → Module.End k h}
    (hD : ∀ ξ y, D ξ y = 0) {x : h} (hx : x ≠ 0) :
    ∃ ℓ : Module.Dual k h, ℓ x ≠ 0 ∧
      (arcDatum k).pair.regular.HasDerivative (fun _ => (1 : Module.End k h)) D ℓ := by
  obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
  exact ⟨ℓ, hℓ, hasDerivative_of_trivial k (fun ξ => LinearMap.ext (hD ξ)) ℓ⟩

/-- The Harish-Chandra pair `(O, 𝔾ₘ(O))`: `𝔾ₘ(O)` is commutative, so `Ad` is trivial, and `𝔨 = O`. -/
def arcPair [Infinite k] : HarishChandraPair k k⟦X⟧ k⟦X⟧ˣ where
  Ad := 1
  map_lie _ _ _ := rfl
  lieAlgebra := ⊤
  regular := (arcDatum k).pair.regular
  lieEquiv := ((arcDatum k).pair.lieEquiv.trans (arcLieEquiv k)).trans LieSubalgebra.topEquiv.symm
  lieEquiv_adjoint κ ξ := by
    rw [arc_adjoint]
    rfl
  exists_hasDerivative x hx := by
    obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact ⟨ℓ, hℓ, hasDerivative_of_trivial k (fun ξ => LinearMap.ext fun y => by
      rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self,
        LinearMap.zero_apply]) ℓ⟩

/-- The Lie algebra of `𝔾ₘ(O)` is identified with `O` by `powerSeriesUnitsLieEquiv`. -/
theorem arcLieEquiv_lieEquiv [Infinite k]
    (ξ : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring) :
    arcLieEquiv k ((arcDatum k).pair.lieEquiv ξ) =
      (ComplementaryLemmas.RegularFunctions.powerSeriesUnitsLieEquiv :
        HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring ≃ₗ⁅k⁆ k⟦X⟧) ξ := by
  have h := (arcDatum k).pair.lieEquiv.symm_apply_apply ξ
  exact congrArg (fun η => (ComplementaryLemmas.RegularFunctions.powerSeriesUnitsLieEquiv :
    HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring ≃ₗ⁅k⁆ k⟦X⟧) η) h

theorem coeff_mem_adjoin [Infinite k] (n : ℕ) :
    (fun u : k⟦X⟧ˣ => PowerSeries.coeff (R := k) n (u : k⟦X⟧)) ∈
      Algebra.adjoin k (ComplementaryLemmas.RegularFunctions.powerSeriesGenerators k) := by
  apply Algebra.subset_adjoin
  unfold ComplementaryLemmas.RegularFunctions.powerSeriesGenerators
  exact Set.mem_insert_of_mem _ (Set.mem_range.2 ⟨n, rfl⟩)

/-- The `n`-th coefficient as a regular function on `𝔾ₘ(O)`. -/
def coeffRegular [Infinite k] (n : ℕ) :
    (ComplementaryLemmas.RegularFunctions.powerSeriesUnits k).Ring :=
  ⟨fun u : k⟦X⟧ˣ => PowerSeries.coeff (R := k) n (u : k⟦X⟧), coeff_mem_adjoin k n⟩

theorem eval_coeffRegular [Infinite k] (n : ℕ) (u : k⟦X⟧ˣ) :
    (ComplementaryLemmas.RegularFunctions.powerSeriesUnits k).eval u (coeffRegular k n) =
      PowerSeries.coeff (R := k) n (u : k⟦X⟧) := rfl

/-- The derivative of the `n`-th coefficient is the `n`-th coefficient on the Lie algebra `O`. -/
theorem ofConv_coeffRegular [Infinite k] (n : ℕ)
    (ξ : HopfAlgebra.PointDerivation k (ComplementaryLemmas.RegularFunctions.powerSeriesUnits k).Ring) :
    ξ.1.ofConv (coeffRegular k n) = PowerSeries.coeff (R := k) n
      ((ComplementaryLemmas.RegularFunctions.powerSeriesUnitsLieEquiv :
        HopfAlgebra.PointDerivation k
          (ComplementaryLemmas.RegularFunctions.powerSeriesUnits k).Ring ≃ₗ⁅k⁆ k⟦X⟧) ξ) := by
  first
    | exact (PowerSeries.coeff_mk n (fun m => ξ.1.ofConv (coeffRegular k m))).symm
    | rfl
    | (change _ = PowerSeries.coeff (R := k) n
        (ComplementaryLemmas.RegularFunctions.powerSeriesUnitsDifferential ξ)
       unfold ComplementaryLemmas.RegularFunctions.powerSeriesUnitsDifferential
       exact (PowerSeries.coeff_mk n (fun m => ξ.1.ofConv (coeffRegular k m))).symm)
    | (set_option backward.isDefEq.respectTransparency false in
        exact (PowerSeries.coeff_mk n (fun m => ξ.1.ofConv (coeffRegular k m))).symm)
    | (obtain ⟨D, hD⟩ : ∃ D : HopfAlgebra.PointDerivation k
          (ComplementaryLemmas.RegularFunctions.powerSeriesUnits k).Ring →ₗ⁅k⁆ k⟦X⟧,
          D = ComplementaryLemmas.RegularFunctions.powerSeriesUnitsDifferential := ⟨_, rfl⟩
       unfold ComplementaryLemmas.RegularFunctions.powerSeriesUnitsDifferential at hD)

/-- The coefficients of a unit of `O` are regular functions on `𝔾ₘ(O)`, and their derivatives are the
coefficients on the Lie algebra `O`. -/
theorem exists_coeff_regular [Infinite k] (n : ℕ) :
    ∃ f : (arcDatum k).pair.regular.Ring,
      (∀ u : k⟦X⟧ˣ, (arcDatum k).pair.regular.eval u f =
        PowerSeries.coeff (R := k) n (u : k⟦X⟧)) ∧
      ∀ ξ : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring,
        ξ.1.ofConv f =
          PowerSeries.coeff (R := k) n (arcLieEquiv k ((arcDatum k).pair.lieEquiv ξ)) := by
  refine ⟨coeffRegular k n, fun u => eval_coeffRegular k n u, fun ξ => ?_⟩
  have h := congrArg (fun g : k⟦X⟧ => PowerSeries.coeff (R := k) n g) (arcLieEquiv_lieEquiv k ξ)
  first
    | exact (ofConv_coeffRegular k n ξ).trans h.symm
    | (set_option backward.isDefEq.respectTransparency false in
        exact (ofConv_coeffRegular k n ξ).trans h.symm)

/-- `𝔾ₘ(O)` acts on `O/t²` by multiplication, as `O` does. -/
theorem jetRep_eq_lie (u : k⟦X⟧ˣ) (v : Jet k) : jetRep k u v = ⁅(u : k⟦X⟧), v⁆ := rfl

/-- On `O/t²` a power series acts through its first two coefficients. -/
theorem jet_lie_eq (f : k⟦X⟧) (v : Jet k) :
    ⁅f, v⁆ = PowerSeries.coeff (R := k) 0 f • v +
      PowerSeries.coeff (R := k) 1 f • ⁅(PowerSeries.X : k⟦X⟧), v⁆ := by
  have hf : f - (PowerSeries.coeff (R := k) 0 f • (1 : k⟦X⟧) +
      PowerSeries.coeff (R := k) 1 f • (PowerSeries.X : k⟦X⟧)) ∈ tIdeal k 2 := by
    refine mem_tIdeal.2 fun m hm => ?_
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp only [map_sub, map_add, map_smul, PowerSeries.coeff_one, PowerSeries.coeff_X,
        smul_eq_mul]
      simp
    · simp only [map_sub, map_add, map_smul, PowerSeries.coeff_one, PowerSeries.coeff_X,
        smul_eq_mul]
      simp
  obtain ⟨g⟩ := v
  have h : f * g - (PowerSeries.coeff (R := k) 0 f • g +
      PowerSeries.coeff (R := k) 1 f • ((PowerSeries.X : k⟦X⟧) * g)) ∈ tIdeal k 2 := by
    have h' := Ideal.mul_mem_right g _ hf
    rwa [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at h'
  first
    | exact (Submodule.Quotient.eq (tIdeal k 2)).2 h
    | exact (Submodule.Quotient.eq ((tIdeal k 2).restrictScalars k)).2 h
    | exact Ideal.Quotient.eq.2 h

theorem jet_form_lie (ℓ : Module.Dual k (Jet k)) (f : k⟦X⟧) (v : Jet k) :
    ℓ ⁅f, v⁆ = PowerSeries.coeff (R := k) 0 f * ℓ v +
      PowerSeries.coeff (R := k) 1 f * ℓ ⁅(PowerSeries.X : k⟦X⟧), v⁆ := by
  rw [jet_lie_eq k f v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The matrix coefficients of `O/t²` are regular functions on `𝔾ₘ(O)`, and their derivatives are the
matrix coefficients of the action of `O`. -/
theorem exists_jet_regular [Infinite k] (ℓ : Module.Dual k (Jet k)) (v : Jet k) :
    ∃ f : (arcDatum k).pair.regular.Ring,
      (∀ u : k⟦X⟧ˣ, (arcDatum k).pair.regular.eval u f = ℓ (jetRep k u v)) ∧
      ∀ ξ : HopfAlgebra.PointDerivation k (arcDatum k).pair.regular.Ring,
        ξ.1.ofConv f = ℓ ⁅arcLieEquiv k ((arcDatum k).pair.lieEquiv ξ), v⁆ := by
  obtain ⟨f₀, h₀, d₀⟩ := exists_coeff_regular k 0
  obtain ⟨f₁, h₁, d₁⟩ := exists_coeff_regular k 1
  refine ⟨ℓ v • f₀ + ℓ ⁅(PowerSeries.X : k⟦X⟧), v⁆ • f₁, fun u => ?_, fun ξ => ?_⟩
  · rw [map_add, map_smul, map_smul, h₀, h₁, jetRep_eq_lie, jet_form_lie k ℓ (u : k⟦X⟧) v,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_add, map_smul, map_smul, d₀, d₁,
      jet_form_lie k ℓ (arcLieEquiv k ((arcDatum k).pair.lieEquiv ξ)) v,
      smul_eq_mul, smul_eq_mul]
    ring

/-- `O/t²` with `𝔾ₘ(O)` and `𝔨 = O` acting by multiplication, an object of `Rep(𝔾ₘ(O))` (with its
`𝔨`-action). -/
def jetKModule [Infinite k] : (arcPair k).KModule (Jet k) where
  rep := jetRep k
  hasDerivative := by
    unfold ComplementaryLemmas.ActsByDerivative
    intro ℓ v
    exact exists_jet_regular k ℓ v
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ => le_top⟩
  rep_lie κ y v := jetRep_lie κ (y : k⟦X⟧) v

/-- The inclusion `O = k⟦t⟧ ↪ k((t))` of arcs into loops, a map of abelian Lie algebras. -/
def arcToLoop : k⟦X⟧ →ₗ⁅k⁆ LaurentSeries k :=
  AlgHom.toLieHom { HahnSeries.ofPowerSeries ℤ k with commutes' := fun _ => rfl }

theorem arcToLoop_injective : Function.Injective (arcToLoop k) :=
  HahnSeries.ofPowerSeries_injective

/-- The Harish-Chandra pair `(k((t)), 𝔾ₘ(O))` of the loop algebra of `𝔾ₘ` with the arc group:
`𝔾ₘ(O)` is commutative, so `Ad` is trivial, and `𝔨 = O ⊆ k((t))`. -/
def loopPair [Infinite k] : HarishChandraPair k (LaurentSeries k) k⟦X⟧ˣ where
  Ad := 1
  map_lie _ _ _ := rfl
  lieAlgebra := (arcToLoop k).range
  regular := (arcDatum k).pair.regular
  lieEquiv := ((arcDatum k).pair.lieEquiv.trans (arcLieEquiv k)).trans
    (LieEquiv.ofInjective (arcToLoop k) (arcToLoop_injective k))
  lieEquiv_adjoint κ ξ := by
    rw [arc_adjoint]
    rfl
  exists_hasDerivative x hx := by
    exact exists_hasDerivative_of_trivial k (fun ξ y => by
      rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
      exact sub_eq_zero.2 (mul_comm _ _)) hx

/-- The morphism of Harish-Chandra pairs `(O, 𝔾ₘ(O)) → (k((t)), 𝔾ₘ(O))`, identity on `𝔾ₘ(O)`. -/
def arcToLoopHom [Infinite k] : (arcPair k).Hom (loopPair k) where
  toLieHom := arcToLoop k
  map_Ad _ _ := rfl
  regular_eq := rfl
  map_lieEquiv _ := rfl

/-- Non-degeneracy: `t⁻¹ ∈ k((t))` is not an arc, so `𝔨 = O` is a proper subalgebra of `k((t))`. -/
theorem single_neg_one_not_mem_loopPair [Infinite k] :
    HahnSeries.single (-1 : ℤ) (1 : k) ∉ (loopPair k).lieAlgebra := by
  rintro ⟨f, hf⟩
  have := congrArg (fun g : LaurentSeries k => g.coeff (-1)) hf
  change ((f : k⟦X⟧) : LaurentSeries k).coeff (-1) = _ at this
  rw [PowerSeries.coeff_coe, if_pos (by omega), HahnSeries.coeff_single_same] at this
  exact zero_ne_one this

/-- `ℚ⟦t⟧ = lim ℚ[t]/tⁱ` (`h_i = tⁱ ℚ⟦t⟧`), the Lie algebra of the arc group `𝔾ₘ(O)`. -/
def ratArcStructure : ProfiniteStructure ℚ ℚ⟦X⟧ ℕ := arcStructure ℚ

/-- The profinite datum `arcDatum` over `ℚ`, with the group `ℚ⟦t⟧ˣ` and the Lie algebra
`AffineLie ℚ⟦t⟧`. -/
def ratArcDatum : ProfiniteHarishChandraDatum ℚ (ComplementaryLemmas.AffineLie ℚ⟦X⟧) ℚ⟦X⟧ˣ ℕ :=
  arcDatum ℚ

/-- `ℚ[t]/t²` with its `t`-adic filtration in `Fil h-mod` for `h = ℚ⟦t⟧`. -/
def ratJetProfiniteFilteredModule : (arcStructure ℚ).FilteredModule (Jet ℚ) :=
  jetProfiniteFilteredModule ℚ

/-- The morphism of Harish-Chandra pairs `(ℚ⟦t⟧, ℚ⟦t⟧ˣ) → (ℚ((t)), ℚ⟦t⟧ˣ)` (arcs into loops). -/
def ratArcToLoopHom : (arcPair ℚ).Hom (loopPair ℚ) := arcToLoopHom ℚ

/-- `ℚ[t]/t²` in `Rep(ℚ⟦t⟧ˣ)`, `ℚ⟦t⟧ˣ` and `𝔨 = ℚ⟦t⟧` acting by multiplication. -/
def ratJetKModule : (arcPair ℚ).KModule (Jet ℚ) := jetKModule ℚ

end RT.Witnesses.RepresentationTheory.HarishChandraModule.Profinite
