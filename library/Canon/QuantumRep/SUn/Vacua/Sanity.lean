/-
Tests of the vacua over marked Fuchsian curves and their connection.
-/
import Canon.Algebra.Vertex.SlVacua.Sanity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.SlModule
import Canon.Lemmas.FurtherNotions.VacuumConnection
import Canon.Lemmas.FurtherNotions.VacuumTransport
import Canon.Lemmas.FurtherNotions.VacuumVerlinde
import Canon.Lemmas.FurtherNotions.VacuumVerlinde.RankOne
import Canon.Lemmas.FurtherProofs.LaszloRoute.CurveVacua
import Canon.QuantumRep.SUn.Teichmuller.Sanity
import Canon.QuantumRep.SUn.Vacua

/-!
# Tests of the vacua over marked curves

* Constant loops kill vacua; at level zero every form is a vacuum; with the trivial homomorphism
  at positive level none but zero is; with any homomorphism at positive level some form is none.
* Verlinde's formula gives the dimension of the vacua of a point of Teichmüller space: for a curve
  of genus two and `sl(2)` it is `4` at level one and `10` at level two.  Curves of one genus have
  isomorphic vacua.
* The integrable module is unique up to a unique isomorphism, which carries vacua to vacua.
* The operator of a vector field differentiates loops along it and sends `d/ds` to `-L (-1)`.
* The vacua of a marked curve are those of any surface that `ℍ` covers with the orbits as fibres,
  and those of the pointed curves of the modular functor.
* Exponential curves along a constant path are horizontal at level zero; zero and a curve with a
  corner are not.
* Along a smooth path of marked curves the vacua are transported by linear isomorphisms, and the
  horizontal curves are the multiples of the transported vacua; along a resting curve they are the
  multiples of one vacuum.  The transport is projectively flat.
* The horizontal curves depend neither on the marking, nor on the fields, nor on the module and
  Sugawara's operators.
* A moving point: its horizontal curves satisfy `Φ' = -Φ ∘ L (-1)` up to a multiple of `Φ`.
* The horizontal curves are the multiples of the covariantly constant paths of vacua of the
  quotients, as pointed curves on one surface.
-/

noncomputable section

open scoped TensorProduct MatrixGroups Manifold ContDiff Topology
open CFT FlatConnection LieAlgebra QuantumGroup UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumRep.SUn.VacuaSanity

variable {g N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- The constant functions kill the vacua: they are invariant under `sl(N)`. -/
theorem vacuaFibre_constant (h : SurfaceGroupExtension g →* SL(2, ℝ))
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K h)
    (x : SpecialLinear.sl (Fin N) ℂ) (u : vacuumModule hN K) :
    φ ((vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x)) u) = 0 :=
  (Submodule.mem_dualAnnihilator φ).1 hφ _ <| Submodule.subset_span
    ⟨x, fun _ => 1, 1, u, ⟨differentiableOn_const 1, fun _ _ _ => rfl⟩,
      Filter.Eventually.of_forall fun s => by
        simpa using hasSum_single (f := fun n : ℤ => (1 : LaurentSeries ℂ).coeff n * s ^ n) 0
          fun n hn => by simp [HahnSeries.coeff_one, hn], rfl⟩

/-- At level zero the affine Lie algebra acts by zero. -/
theorem vacuumRep_level_zero (z) (u : vacuumModule hN 0) :
    (vacuumRep hN 0).toLieHom z u = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant (n + 2))
    (slTraceForm_isSymm (n + 2)) ((0 : ℕ) : ℂ) ℂ := ⟨0, by simp⟩
  obtain ⟨-, hv₀, hp₀, hu₀, hH₀, hS₀⟩ :=
    isIntegrableHighestWeight_slRep hN (vacuumWeight hN 0)
  obtain ⟨e, he, -⟩ := AffineLaurent.exists_linearEquiv_highestWeight_sl (vacuumRep hN 0) ρ
    (fun _ _ => rfl) (by exact_mod_cast Nat.succ_ne_zero (0 + (n + 1))) (fun _ => (0 : ℂ))
    hv₀ one_ne_zero (fun f x hf => hp₀ f hf x) (fun _ _ _ => rfl) (fun i j _ h => hu₀ i j h)
    (fun _ _ _ _ => rfl) (fun i => (hH₀ i).trans (congrArg (· • _) (Int.cast_zero (R := ℂ))))
    (fun i => by simp [ρ, AffineLaurent.LevelModule.toLieHom]) hS₀ (fun S _ => eq_bot_or_eq_top S)
  exact e.injective (by rw [he, map_zero]; rfl)

/-- At level zero every form is a vacuum, and one of them is not zero on the highest vector. -/
theorem vacuaFibre_level_zero (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    vacuaFibre hN 0 h = ⊤ ∧ ∃ φ ∈ vacuaFibre hN 0 h,
      φ (slHighestVector hN (vacuumWeight hN 0)) ≠ 0 := by
  have htop : vacuaFibre hN 0 h = ⊤ := by
    refine eq_top_iff.2 fun φ _ => (Submodule.mem_dualAnnihilator φ).2 fun w hw => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, f, c, u, -, -, rfl⟩ := hw
      rw [vacuumRep_level_zero, map_zero]
    | zero => exact map_zero φ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
  refine ⟨htop, ?_⟩
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    (isIntegrableHighestWeight_slRep hN (vacuumWeight hN 0)).2.1)
  exact ⟨φ, htop ▸ Submodule.mem_top, hφ⟩

/-- The powers of `z - i` are regular off `i` for the trivial homomorphism. -/
theorem isRegularOffOrbit_zpow (m : ℤ) :
    IsRegularOffOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ))
      fun z => (z - Complex.I) ^ m := by
  have horb : markedOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ)) = {Complex.I} := by
    ext z
    simp [markedOrbit]
  refine ⟨fun z hz => ?_, fun x z _ => by simp [markedGenerator]⟩
  rw [horb] at hz
  exact ((differentiableAt_id.sub_const Complex.I).zpow (m := m)
    (Or.inl (sub_ne_zero.2 hz.2))).differentiableWithinAt

/-- The images of the monomial loops lie in the relations of the trivial homomorphism. -/
theorem monomial_mem_vacuumRelations (m : ℤ) (x : SpecialLinear.sl (Fin N) ℂ)
    (u : vacuumModule hN K) :
    (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _
        (HahnSeries.single m (1 : ℂ) ⊗ₜ x)) u ∈
      vacuumRelations hN K (1 : SurfaceGroupExtension g →* SL(2, ℝ)) :=
  Submodule.subset_span ⟨x, fun z => (z - Complex.I) ^ m, HahnSeries.single m 1, u,
    isRegularOffOrbit_zpow m, Filter.Eventually.of_forall fun s => by
      simpa using hasSum_single (f := fun n : ℤ =>
        (HahnSeries.single m (1 : ℂ)).coeff n * s ^ n) m
        fun n hn => by simp [HahnSeries.coeff_single_of_ne hn], rfl⟩

/-- **Something that fails**: for the trivial homomorphism, all the Laurent monomials are regular
and at positive level no form but zero is a vacuum. -/
theorem vacuaFibre_one (hK : K ≠ 0) :
    vacuaFibre hN K (1 : SurfaceGroupExtension g →* SL(2, ℝ)) = ⊥ := by
  set R := vacuumRelations hN K (1 : SurfaceGroupExtension g →* SL(2, ℝ))
  set v := slHighestVector hN (vacuumWeight hN K)
  have hstab : ∀ (f : LaurentSeries ℂ) (y : SpecialLinear.sl (Fin N) ℂ) (w : vacuumModule hN K),
      (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ y)) w ∈ R := fun f y w => by
    obtain ⟨M, hM⟩ := isSmoothModule_slRep hN (vacuumWeight hN K) w
    rw [AffineLaurent.loop_apply_eq_sum (vacuumRep hN K) (x := y) (fun d hd => hM d y hd)
      (lo := f.order) (hi := M) (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) (by omega)]
    exact sum_mem fun k _ => R.smul_mem _ (monomial_mem_vacuumRelations hN K k y w)
  have hv : v ∈ R := by
    let x : SpecialLinear.sl (Fin N) ℂ :=
      SpecialLinear.single (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (by simp) (1 : ℂ)
    let y : SpecialLinear.sl (Fin N) ℂ :=
      SpecialLinear.single (⟨1, by omega⟩ : Fin N) ⟨0, by omega⟩ (by simp) (1 : ℂ)
    have hxy : slTraceForm N x y = 1 := by
      rw [slTraceForm, LieSubalgebra.matrixTraceForm_apply]
      rw [SpecialLinear.val_single, SpecialLinear.val_single]
      simp
    have key := congrArg (fun z => (vacuumRep hN K).toLieHom z v)
      (AffineLaurent.loop_lie_loop (hκ := slTraceForm_lieInvariant N)
        (hκs := slTraceForm_isSymm N) (HahnSeries.single 1 (1 : ℂ))
        (HahnSeries.single (-1) (1 : ℂ)) x y)
    simp only [AffineLaurent.residuePairing_single_single, hxy, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.rep_lie_apply] at key
    rw [(vacuumRep hN K).map_center, if_pos (by norm_num)] at key
    simp only [LinearMap.smul_apply, Module.End.one_apply, Int.cast_one, mul_one, one_smul] at key
    have hK' : (K : ℂ) • v ∈ R := by
      rw [← sub_eq_iff_eq_add'.2 key]
      exact sub_mem (sub_mem (hstab _ _ _) (hstab _ _ _)) (hstab _ _ _)
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK
    simpa [smul_smul, inv_mul_cancel₀ hKc] using R.smul_mem (K : ℂ)⁻¹ hK'
  have htop : R = ⊤ := by
    obtain ⟨-, hv0, -, -, -, hS⟩ := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
    exact (hS R fun z u hu => AffineLaurent.apply_mem_of_loop_apply_mem (vacuumRep hN K)
      (fun f y w _ => hstab f y w) z hu).resolve_left fun h => hv0
        ((Submodule.mem_bot ℂ).1 (h ▸ hv))
  exact (congrArg Submodule.dualAnnihilator htop).trans Submodule.dualAnnihilator_top

/-- **The operator of a vector field differentiates loops along it**: its bracket with `f ⊗ x` is
`ℓ f' ⊗ x`. -/
theorem vectorFieldOperator_loop (ℓ f : LaurentSeries ℂ) (x : SpecialLinear.sl (Fin N) ℂ) :
    vectorFieldOperator hN K ℓ *
          (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) -
        (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) *
          vectorFieldOperator hN K ℓ =
      (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _
        ((ℓ * (HahnSeries.single (-1) 1 * LaurentSeries.eulerDerivation ℂ f)) ⊗ₜ x)) := by
  have : NeZero N := ⟨by omega⟩
  have h := AffineLaurent.seriesOperator_commutator_loop (vacuumRep hN K)
    (isSmoothModule_slRep hN _) (exists_vacuumSugawara_apply_eq_zero hN K)
    (fun n f x => AffineLaurent.sugawara_commutator_loop SpecialLinear.traceForm_nondegenerate
      (slBasis N) (vacuumRep hN K) (isSmoothModule_slRep hN _)
      (SpecialLinear.sum_lie_lie_dualBasis_trace (slBasis N))
      (by exact_mod_cast (show K + N ≠ 0 by omega)) n f x)
    (HahnSeries.single (-1) 1 * ℓ) f x
  rw [show ℓ * (HahnSeries.single (-1) 1 * LaurentSeries.eulerDerivation ℂ f) =
    HahnSeries.single (-1) 1 * ℓ * LaurentSeries.eulerDerivation ℂ f by ring]
  simp only [vectorFieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  abel

/-- The vector field `d/ds` acts by `-L (-1)` and `s d/ds` by `-L 0`. -/
theorem vectorFieldOperator_single (m : ℤ) :
    vectorFieldOperator hN K (HahnSeries.single m 1) = -vacuumSugawara hN K (m - 1) := by
  rw [vectorFieldOperator, HahnSeries.single_mul_single, one_mul,
    show -1 + m = m - 1 by ring, LaurentSeries.seriesOperator_single]

/-- At level zero the vector fields act by zero, as Sugawara's operators do. -/
theorem vectorFieldOperator_level_zero (ℓ : LaurentSeries ℂ) :
    vectorFieldOperator hN 0 ℓ = 0 := by
  have hmode : ∀ n, vacuumSugawara hN 0 n = 0 := fun n => LinearMap.ext fun u => by
    have hm : ∀ m x w, (AffineLaurent.currents (vacuumRep hN 0)
        (isSmoothModule_slRep hN _)).mode m x w = 0 := fun m x w => vacuumRep_level_zero hN _ w
    change (2 * (((0 : ℕ) : ℂ) + (N : ℂ)))⁻¹ • _ = (0 : vacuumModule hN 0)
    refine smul_eq_zero.2 (Or.inr ?_)
    exact finsum_eq_zero_of_forall_eq_zero fun p => by
      simp [Currents.orderedPair, Currents.pairMode, Currents.orderConstant, hm]
  ext u
  simp [vectorFieldOperator, LaurentSeries.seriesOperator, hmode]

/-- The zero vector field moves a constant path. -/
theorem isVectorFieldLift_const (h : SurfaceGroupExtension g →* SL(2, ℝ)) (t : ℝ) :
    IsVectorFieldLift (fun _ => h) t (fun _ => 0) :=
  ⟨differentiableOn_const 0, fun x z _ => by
    simpa using hasDerivAt_const t ((markedGenerator h x • z : ℍ) : ℂ)⟩

/-- **A horizontal curve**: at level zero, along a constant path a form times an exponential. -/
theorem isWZWHorizontal_const (h : SurfaceGroupExtension g →* SL(2, ℝ))
    {φ : Module.Dual ℂ (vacuumModule hN 0)} (h0 : φ ≠ 0) :
    IsWZWHorizontal hN 0 (fun _ => h) fun t => Complex.exp t • φ := by
  refine ⟨fun t => ⟨(vacuaFibre_level_zero hN h).1 ▸ Submodule.mem_top,
    smul_ne_zero (Complex.exp_ne_zero _) h0⟩, fun t => ⟨⟨fun _ => 0, 0,
      isVectorFieldLift_const h t, Filter.Eventually.of_forall fun s => by simp⟩,
      fun v ℓ _ _ => ⟨1, fun u => ?_⟩⟩⟩
  have h1 : HasDerivAt (fun τ : ℝ => Complex.exp τ) (Complex.exp t) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).cexp
  simpa [vectorFieldOperator_level_zero] using h1.mul_const (φ u)

/-- The zero curve is not horizontal. -/
theorem not_isWZWHorizontal_zero (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) :
    ¬ IsWZWHorizontal hN K c fun _ => 0 :=
  fun h => (h.1 0).2 rfl

/-- **A curve of vacua that is not horizontal**: one with a corner. -/
theorem not_isWZWHorizontal_corner (h : SurfaceGroupExtension g →* SL(2, ℝ))
    {φ : Module.Dual ℂ (vacuumModule hN K)} (h0 : φ ≠ 0) :
    ¬ IsWZWHorizontal hN K (fun _ => h) fun t => ((|t| + 1 : ℝ) : ℂ) • φ := by
  intro hh
  obtain ⟨⟨v, ℓ, hv, hℓ⟩, hall⟩ := hh.2 0
  obtain ⟨a, hd⟩ := hall v ℓ hv hℓ
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h0
  have h1 : DifferentiableAt ℝ (fun t : ℝ => ((|t| + 1 : ℝ) : ℂ)) 0 := by
    have h2 := ((hd u).div_const (φ u)).differentiableAt
    simpa [LinearMap.smul_apply, mul_div_assoc, div_self hu] using h2
  have h3 : DifferentiableAt ℝ (Complex.reCLM ∘ fun t : ℝ => ((|t| + 1 : ℝ) : ℂ)) 0 :=
    Complex.reCLM.differentiableAt.comp (0 : ℝ) h1
  exact not_differentiableAt_abs_zero ((differentiableAt_add_const_iff (c := (1 : ℝ))).1 (by
    simpa [Function.comp_def] using h3))

/-- A function invariant under the generators off the orbit of `i` is invariant under the image. -/
theorem IsRegularOffOrbit.invariant {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) {f : ℂ → ℂ} (hf : IsRegularOffOrbit h f)
    (y : SurfaceGroupExtension g) :
    ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → f ((h y • z : ℍ) : ℂ) = f z := by
  have horb : ∀ (y : SurfaceGroupExtension g) (z : ℍ),
      ((h y • z : ℍ) : ℂ) ∈ markedOrbit h → (z : ℂ) ∈ markedOrbit h := by
    rintro y z ⟨y', hy'⟩
    refine ⟨y⁻¹ * y', ?_⟩
    simp only [map_mul, map_inv, mul_smul, UpperHalfPlane.ext hy', inv_smul_smul]
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → f ((h y • z : ℍ) : ℂ) = f z}
      one_mem' := fun z _ => by simp
      mul_mem' := fun {a b} ha hb z hz => by
        rw [map_mul, mul_smul, ha _ fun hm => hz (horb b z hm), hb z hz]
      inv_mem' := fun {a} ha z hz => by
        simpa [map_inv] using
          (ha ((h a)⁻¹ • z) fun hm => hz (horb a⁻¹ z (by simpa [map_inv] using hm))).symm }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩
  · intro z _
    rw [show h (PresentedGroup.of none) = 1 from hc, one_smul]
  · exact hf.2 x

/-- **The vacua of the marked curve are those of a covered surface.** -/
theorem mem_vacuaFibre_iff_mem_slVacua {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    (P : InsertionData X Unit) (π : ℂ → X)
    (hd : ∀ z : ℂ, 0 < z.im → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π z)
    (hfib : ∀ z z' : ℍ, π z = π z' ↔ ∃ y, h y • z = z')
    (hpt : π Complex.I = P.point ())
    (hcoord : ∀ᶠ s in 𝓝 (0 : ℂ), π (Complex.I + s) = (P.coord ()).symm s)
    (hsec : ∀ p ≠ P.point (), ∃ σ : X → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) σ p ∧
      ∀ᶠ q in 𝓝 p, 0 < (σ q).im ∧ π (σ q) = q)
    (φ : Module.Dual ℂ (vacuumModule hN K)) :
    φ ∈ vacuaFibre hN K h ↔
      φ ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) ()).toLinearMap ∈
        slVacua hN P fun _ => vacuumWeight hN K := by
  have horb : ∀ z : ℍ, π z = P.point () ↔ (z : ℂ) ∈ markedOrbit h := fun z => by
    rw [← hpt, show Complex.I = ((UpperHalfPlane.I : ℍ) : ℂ) from rfl, eq_comm, hfib]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg UpperHalfPlane.coe hy⟩,
      fun ⟨y, hy⟩ => ⟨y, UpperHalfPlane.ext hy⟩⟩
  have hmap : ∀ (a : Module.End ℂ (vacuumModule hN K))
      (v : ⨂[ℂ] _i : Unit, vacuumModule hN K),
      (PiTensorProduct.subsingletonEquiv (R := ℂ) ())
          (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) () a) v) =
        a (PiTensorProduct.subsingletonEquiv (R := ℂ) () v) := fun a v => by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod,
        Function.update_self]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (Submodule.mem_dualAnnihilator φ).trans
    (Iff.trans ?_ (Submodule.mem_dualAnnihilator _).symm)
  constructor
  · intro hφ w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, f, c, v, hf, hexp, rfl⟩ := hw
      rw [Fintype.sum_unique, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show (default : Unit) = () from rfl, hmap]
      refine hφ _ (Submodule.subset_span ⟨x, f ∘ π, c (), _, ⟨fun z hz => ?_, fun x' z _ => ?_⟩,
        ?_, rfl⟩)
      · have hne : π z ∉ Set.range P.point := by
          rintro ⟨⟨⟩, hp⟩
          exact hz.2 ((horb ⟨z, hz.1⟩).1 hp.symm)
        exact ((hf _ hne).comp z (hd z hz.1)).differentiableAt.differentiableWithinAt
      · exact congrArg f ((hfib _ _).2 ⟨PresentedGroup.of (some x'), rfl⟩).symm
      · filter_upwards [hexp (), hcoord.filter_mono nhdsWithin_le_nhds] with s hs hs'
        simpa [hs'] using hs
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]
  · intro hφ w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, f, c, u, hf, hexp, rfl⟩ := hw
      classical
      let F : X → ℂ := fun p =>
        if hp : ∃ z : ℂ, 0 < z.im ∧ π z = p then f hp.choose else 0
      have hF : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → F (π z) = f z := fun z hz => by
        have hp : ∃ w : ℂ, 0 < w.im ∧ π w = π z := ⟨z, z.im_pos, rfl⟩
        simp only [F, dif_pos hp]
        obtain ⟨y, hy⟩ := (hfib z ⟨hp.choose, hp.choose_spec.1⟩).1 hp.choose_spec.2.symm
        rw [show hp.choose = ((h y • z : ℍ) : ℂ) from (congrArg UpperHalfPlane.coe hy).symm]
        exact IsRegularOffOrbit.invariant hc hf y z hz
      have h0 := hφ (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) ()
          ((vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x))))
          ((PiTensorProduct.subsingletonEquiv (R := ℂ) ()).symm u))
        (Submodule.subset_span ⟨x, F, fun _ => c,
          (PiTensorProduct.subsingletonEquiv (R := ℂ) ()).symm u, fun p hp => ?_, fun _ => ?_, ?_⟩)
      · rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, hmap, LinearEquiv.apply_symm_apply] at h0
      · have hne : p ≠ P.point () := fun e => hp ⟨(), e.symm⟩
        obtain ⟨σ, hσ, hev⟩ := hsec p hne
        obtain ⟨him, hπ⟩ := hev.self_of_nhds
        have hoff : σ p ∉ markedOrbit h := fun e =>
          hne (hπ.symm.trans ((horb ⟨σ p, him⟩).2 e))
        have hnear : ∀ᶠ q in 𝓝 p, q ≠ P.point () :=
          eventually_ne_nhds hne
        have heq : F =ᶠ[𝓝 p] f ∘ σ := by
          filter_upwards [hev, hnear] with q hq hqn
          refine (congrArg F hq.2).symm.trans (hF ⟨σ q, hq.1⟩ fun e => hqn ?_)
          exact hq.2.symm.trans ((horb ⟨σ q, hq.1⟩).2 e)
        have hfd : DifferentiableAt ℂ f (σ p) := by
          refine hf.1.differentiableAt ?_
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him,
            (hd _ him).continuousAt.eventually_ne (hπ.trans_ne hne)] with z hz hz'
          exact ⟨hz, fun e => hz' ((horb ⟨z, hz⟩).2 e)⟩
        exact (hfd.mdifferentiableAt.comp p hσ).congr_of_eventuallyEq heq
      · have htgt : (0 : ℂ) ∈ (P.coord ()).target :=
          (P.2 ()).2.2 ▸ (P.coord ()).map_source (P.2 ()).2.1
        have him : ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (Complex.I + s).im :=
          (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.add
            continuous_id))).mem_nhds (by simp)
        filter_upwards [hexp, hcoord.filter_mono nhdsWithin_le_nhds,
          him.filter_mono nhdsWithin_le_nhds,
          ((P.coord ()).open_target.eventually_mem htgt).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with s hs hπs hims hst hs0
        have hval : F ((P.coord ()).symm s) = f (Complex.I + s) :=
          (congrArg F hπs).symm.trans (hF ⟨_, hims⟩ fun e => hs0 (by
            rw [← (P.coord ()).right_inv hst, show (P.coord ()).symm s = P.point () from
              hπs.symm.trans ((horb ⟨_, hims⟩).2 e)]
            exact (P.2 ()).2.2))
        simpa [hval] using hs
      · simp
    | zero => exact map_zero φ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The space of vacua is that of the forms killing the relations. -/
theorem mem_range_vacuaForm (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (φ : Module.Dual ℂ (vacuumModule hN K)) :
    (∃ x, vacuaForm hN K h x = φ) ↔ ∀ w ∈ vacuumRelations hN K h, φ w = 0 :=
  ⟨fun ⟨x, hx⟩ => (Submodule.mem_dualAnnihilator φ).1 (hx ▸ x.2),
    fun hφ => ⟨⟨φ, (Submodule.mem_dualAnnihilator φ).2 hφ⟩, rfl⟩⟩

/-- **The vacua of a pointed curve on a surface**, as for the modular functor of conformal blocks:
if the half-plane uniformises the curve by the marking, they are those of the marking. -/
theorem mem_range_vacuaForm_iff_mem_vacua {M : BordismB.MarkedSurface} [IsEmpty M.points]
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → M.surface.carrier}
    {c : FarTopology.ConformalBlocks.PointedCurve M 1} (hc : LaszloRoute.IsUniformisedBy c P)
    (hP : LaszloRoute.IsSmoothUniformisation M.surface h.range P)
    (hcen : h (SurfaceGroupExtension.centre g) = 1)
    (l : M.points → FarTopology.ConformalBlocks.Weight N K)
    (φ : Module.Dual ℂ (vacuumModule hN K)) :
    φ ∈ LinearMap.range (vacuaForm hN K h) ↔ φ ∘ₗ (LaszloRoute.stateEquiv hN l).toLinearMap ∈
      FarTopology.ConformalBlocks.vacua hN c l :=
  (Submodule.range_subtype (vacuaFibre hN K h)).symm ▸ hc.mem_vacuaFibre_iff hN l hP hcen φ

/-- **The integrable module is chosen up to a unique isomorphism**: every integrable module of
weight zero is the chosen one, by exactly one isomorphism that matches the actions and the highest
weight vectors. -/
theorem existsUnique_linearEquiv_vacuumModule {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (hv : IsIntegrableHighestWeight N K 0 ρ v) :
    ∃! e : vacuumModule hN K ≃ₗ[ℂ] M,
      (∀ z u, e ((vacuumRep hN K).toLieHom z u) = ρ.toLieHom z (e u)) ∧
        e (slHighestVector hN (vacuumWeight hN K)) = v := by
  obtain ⟨e, he, hev⟩ := SlVacuaSanity.exists_linearEquiv_slRep hN (vacuumWeight hN K) hv
  refine ⟨e, ⟨he, hev⟩, fun e' ⟨he', hev'⟩ => ?_⟩
  obtain ⟨-, hv0, -, -, -, hS⟩ := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  have key : LinearMap.eqLocus e'.toLinearMap e.toLinearMap = ⊤ :=
    (hS _ fun z u (hu : e' u = e u) => show e' _ = e _ by rw [he', he, hu]).resolve_left fun h =>
      hv0 ((Submodule.mem_bot ℂ).1 (h ▸ (hev'.trans hev.symm :
        slHighestVector hN (vacuumWeight hN K) ∈ LinearMap.eqLocus e'.toLinearMap e.toLinearMap)))
  exact LinearEquiv.ext fun u => (key ▸ Submodule.mem_top :
    u ∈ LinearMap.eqLocus e'.toLinearMap e.toLinearMap)

/-- **The choice of the integrable module is harmless**: on every module with the same action the
vacua are the linear forms which vanish on the images of the functions regular off the point. -/
theorem comp_mem_vacuaFibre_iff (h : SurfaceGroupExtension g →* SL(2, ℝ)) {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {e : vacuumModule hN K ≃ₗ[ℂ] M}
    (he : ∀ z u, e ((vacuumRep hN K).toLieHom z u) = ρ.toLieHom z (e u)) (φ : Module.Dual ℂ M) :
    φ ∘ₗ e.toLinearMap ∈ vacuaFibre hN K h ↔
      ∀ (x : SpecialLinear.sl (Fin N) ℂ) (f : ℂ → ℂ) (c : LaurentSeries ℂ), IsRegularOffOrbit h f →
        c.IsExpansionAtZero (fun s => f (Complex.I + s)) →
          ∀ u, φ (ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) u) = 0 := by
  refine (Submodule.mem_dualAnnihilator _).trans ⟨fun hφ x f c hf hc u => ?_, fun hφ w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective u
    rw [← he]
    exact hφ _ (Submodule.subset_span ⟨x, f, c, u, hf, hc, rfl⟩)
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, f, c, u, hf, hc, rfl⟩ := hw
      exact (congrArg φ (he _ _)).trans (hφ x f c hf hc _)
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- **Every integrable module of weight zero has the same vacua**: it is the chosen one by exactly
one isomorphism that matches the actions and the highest weight vectors, and this carries the vacua
to the linear forms which vanish on the images of the functions regular off the point. -/
theorem existsUnique_linearEquiv_vacuaForm {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {v : M} (hv : IsIntegrableHighestWeight N K 0 ρ v) :
    ∃! e : vacuumModule hN K ≃ₗ[ℂ] M,
      (∀ z u, e ((vacuumRep hN K).toLieHom z u) = ρ.toLieHom z (e u)) ∧
      e (slHighestVector hN (vacuumWeight hN K)) = v ∧
      ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (φ : Module.Dual ℂ M),
        φ ∘ₗ e.toLinearMap ∈ LinearMap.range (vacuaForm hN K h) ↔
          ∀ (x : SpecialLinear.sl (Fin N) ℂ) (f : ℂ → ℂ) (c : LaurentSeries ℂ),
            IsRegularOffOrbit h f → c.IsExpansionAtZero (fun s => f (Complex.I + s)) →
              ∀ u, φ (ρ.toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) u) = 0 := by
  obtain ⟨e, ⟨he, hev⟩, huniq⟩ := existsUnique_linearEquiv_vacuumModule hN K hv
  exact ⟨e, ⟨he, hev, fun h φ => (Submodule.range_subtype (vacuaFibre hN K h)).symm ▸
    comp_mem_vacuaFibre_iff hN K h he φ⟩, fun e' h' => huniq e' ⟨h'.1, h'.2.1⟩⟩

/-- At positive level not every linear form is a vacuum, on any curve. -/
theorem range_vacuaForm_ne_top (hK : K ≠ 0) (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    LinearMap.range (vacuaForm hN K h) ≠ ⊤ := fun hrange => by
  have htop : vacuaFibre hN K h = ⊤ := (Submodule.range_subtype _).symm.trans hrange
  set ρ := vacuumRep hN K
  set v := slHighestVector hN (vacuumWeight hN K)
  have h1 : ∀ (x : SpecialLinear.sl (Fin N) ℂ) u,
      ρ.toLieHom (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ x)) u = 0 := fun x u =>
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ =>
      vacuaFibre_constant hN K h (htop ▸ Submodule.mem_top) x u
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have h2 : ρ.toLieHom (AffineLaurent.loop _ _ (HahnSeries.single (-1) (1 : ℂ) ⊗ₜ
      SpecialLinear.single i j hij (1 : ℂ))) v = 0 := by
    have h3 := LieAlgebra.rep_lie_apply ρ.toLieHom
      (AffineLaurent.loop _ _ ((1 : LaurentSeries ℂ) ⊗ₜ
        SpecialLinear.singleSubSingle i j (1 : ℂ)))
      (AffineLaurent.loop _ _ (HahnSeries.single (-1) (1 : ℂ) ⊗ₜ
        SpecialLinear.single i j hij (1 : ℂ))) v
    rw [AffineLaurent.loop_one_lie_loop, AffineLaurent.singleSubSingle_lie_single, h1, h1,
      map_zero, sub_zero, TensorProduct.tmul_smul, map_smul, map_smul, LinearMap.smul_apply] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h4 := LieAlgebra.rep_lie_apply ρ.toLieHom
    (AffineLaurent.loop _ _ (HahnSeries.single 1 (1 : ℂ) ⊗ₜ
      SpecialLinear.single j i hij.symm (1 : ℂ)))
    (AffineLaurent.loop _ _ (HahnSeries.single (-1) (1 : ℂ) ⊗ₜ
      SpecialLinear.single i j hij (1 : ℂ))) v
  obtain ⟨-, hv, hpos, -⟩ := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  have h5 : ρ.toLieHom (AffineLaurent.loop _ _ (HahnSeries.single 1 (1 : ℂ) ⊗ₜ
      SpecialLinear.single j i hij.symm (1 : ℂ))) v = 0 :=
    hpos _ (fun n hn => HahnSeries.coeff_single_of_ne (by omega)) _
  have h6 := AffineLaurent.monomial_lie_monomial (hκ := slTraceForm_lieInvariant N)
    (hκs := slTraceForm_isSymm N) 1 (-1) (SpecialLinear.single j i hij.symm (1 : ℂ))
    (SpecialLinear.single i j hij (1 : ℂ))
  rw [add_neg_cancel, AffineLaurent.form_single_symm fun _ _ => rfl, if_pos rfl, Int.cast_one,
    one_mul, one_smul] at h6
  rw [h6, h2, h5, map_zero, map_zero, sub_zero, map_add, LinearMap.add_apply,
    AffineLaurent.LevelModule.map_center, HahnSeries.single_zero_one, h1, zero_add] at h4
  have h7 : (K : ℂ) • v = 0 := h4
  exact hv ((smul_eq_zero.1 h7).resolve_left (Nat.cast_ne_zero.2 hK))

/-- **Verlinde's formula**: over a point of Teichmüller space of genus `g ≥ 2` the vacua are finite
dimensional, and their dimension is the Verlinde number of `sl(N)` at the level `K`. -/
theorem finrank_vacua (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : Module.Finite ℂ (vacua hN K h) ∧
      (Module.finrank ℂ (vacua hN K h) : ℂ) = Verlinde.number (CartanDatum.typeA (N - 1)) K g :=
  FurtherNotions.finrank_vacua hg hh hN K

/-- The marking from the right-angled hexagon, a curve of genus two, has four vacua of `sl(2)` at
level one and ten at level two. -/
theorem finrank_vacua_extensionRep :
    Module.finrank ℂ (vacua le_rfl 1 Hexagon.extensionRep) = 4 ∧
      Module.finrank ℂ (vacua le_rfl 2 Hexagon.extensionRep) = 10 := by
  have hh : IsTeichmullerPoint Hexagon.extensionRep :=
    Teichmuller.Sanity.isTeichmullerPoint_hexagonMarking
  refine ⟨Nat.cast_injective (R := ℂ) ?_, Nat.cast_injective (R := ℂ) ?_⟩
  · rw [(finrank_vacua le_rfl 1 le_rfl hh).2, FurtherNotions.number_typeA_one_level_one]
    norm_num
  · exact (finrank_vacua le_rfl 2 le_rfl hh).2.trans FurtherNotions.number_typeA_one_level_two

/-- **All curves of one genus have isomorphic vacua**, so that up to isomorphism neither the point
nor the coordinate matters. -/
theorem nonempty_linearEquiv_vacua (hg : 2 ≤ g) {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') :
    Nonempty (vacua hN K h ≃ₗ[ℂ] vacua hN K h') := by
  obtain ⟨_, h1⟩ := finrank_vacua hN K hg hh
  obtain ⟨_, h2⟩ := finrank_vacua hN K hg hh'
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by exact_mod_cast h1.trans h2.symm)⟩

/-- **The vacua of a marking are those of a compact Riemann surface** of the same genus, which the
half-plane covers with the orbits as fibres, with one point, the image of `i`, of weight zero. -/
theorem exists_mem_range_vacuaForm_iff_mem_slVacua (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (π : ℂ → X) (P : InsertionData X Unit),
      Surface.IsOfType X g 0 0 ∧ (∀ z : ℍ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π z) ∧
      (∀ p, ∃ z : ℍ, π z = p) ∧ (∀ z z' : ℍ, π z = π z' ↔ ∃ y, h y • z = z') ∧
      π Complex.I = P.point () ∧ (∀ s, π (Complex.I + s) = (P.coord ()).symm s) ∧
      ∀ φ : Module.Dual ℂ (vacuumModule hN K), φ ∈ LinearMap.range (vacuaForm hN K h) ↔
        φ ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) ()).toLinearMap ∈
          slVacua hN P fun _ => vacuumWeight hN K := by
  obtain ⟨hfree, C, hC, hcov⟩ := LaszloRoute.isTeichmullerPoint_action hg hh
  have := hh.2.2.1
  obtain ⟨X, _, _, π, _, _, _, hπ⟩ := LaszloLoops.exists_isUniformisation hfree hC hcov
  obtain ⟨P, hP, hPs⟩ := hπ.exists_insertionData Unit
  exact ⟨X, _, _, ‹_›, ‹_›, ‹_›, π, P, FurtherNotions.isOfType_of_isUniformisation hg hh hπ,
    hπ.mdifferentiableAt, hπ.surjective, hπ.eq_iff, hP.symm, fun s => (hPs s).symm, fun φ =>
    (Submodule.range_subtype (vacuaFibre hN K h)).symm ▸
      hπ.mem_vacuaFibre_iff hh.1 hP (.of_forall hPs) hN K φ⟩

/-- The trivial homomorphism gives the whole half-plane, which is not compact: there at positive
level only zero is a vacuum. -/
theorem subsingleton_vacua_one (hK : K ≠ 0) :
    Subsingleton (vacua hN K (1 : SurfaceGroupExtension g →* SL(2, ℝ))) :=
  ⟨fun φ ψ => Subtype.ext (((Submodule.mem_bot ℂ).1 (vacuaFibre_one hN K hK ▸ φ.2)).trans
    ((Submodule.mem_bot ℂ).1 (vacuaFibre_one hN K hK ▸ ψ.2)).symm)⟩

/-- A function conjugate linear on the upper half-plane and zero below. -/
def conjAbove (z : ℂ) : ℂ :=
  if 0 < z.im then (starRingEnd ℂ) z else 0

/-- `conjAbove` is not holomorphic off the orbit of `i` for the trivial homomorphism. -/
theorem not_differentiableOn_conjAbove :
    ¬ DifferentiableOn ℂ conjAbove
      ({z | 0 < z.im} \ markedOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ))) := fun hd => by
  have horb : markedOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ)) = {Complex.I} := by
    ext z
    simp [markedOrbit]
  rw [horb] at hd
  have hopen : IsOpen ({z : ℂ | 0 < z.im} \ {Complex.I}) :=
    (isOpen_lt continuous_const Complex.continuous_im).sdiff isClosed_singleton
  have hmem : 2 * Complex.I ∈ {z : ℂ | 0 < z.im} \ {Complex.I} := by
    refine ⟨by simp, fun e => ?_⟩
    simpa using congrArg Complex.im e
  have hc : DifferentiableAt ℂ (fun w : ℂ => (starRingEnd ℂ) w) (2 * Complex.I) := by
    refine (hd.differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact (if_pos hw.1).symm
  have h1 := (hc.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := 2 * Complex.I))
  have hI := ContinuousLinearMap.ext_iff.1 h1 Complex.I
  have hone := ContinuousLinearMap.ext_iff.1 h1 1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at hI hone
  have h2 := ContinuousLinearMap.map_smul (fderiv ℂ (fun w : ℂ => (starRingEnd ℂ) w)
    (2 * Complex.I)) Complex.I 1
  rw [smul_eq_mul, mul_one, hI, hone, smul_eq_mul, mul_one, Complex.ext_iff] at h2
  norm_num at h2

/-- A function that is not holomorphic is not regular, and moves no curve. -/
theorem not_isRegularOffOrbit_conjAbove :
    ¬ IsRegularOffOrbit (1 : SurfaceGroupExtension g →* SL(2, ℝ)) conjAbove ∧
      ¬ IsVectorFieldLift (fun _ => (1 : SurfaceGroupExtension g →* SL(2, ℝ))) 0 conjAbove :=
  ⟨fun h => not_differentiableOn_conjAbove h.1, fun h => not_differentiableOn_conjAbove h.1⟩

/-- The field `z d/dz` is invariant under dilations, so it moves a constant path of dilations. -/
theorem isVectorFieldLift_dilation (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hdiag : ∀ x, (markedGenerator h x).1 0 1 = 0 ∧ (markedGenerator h x).1 1 0 = 0) (t : ℝ) :
    IsVectorFieldLift (fun _ => h) t id := by
  refine ⟨differentiableOn_id, fun x z _ => ?_⟩
  have hdet := (markedGenerator h x).2
  obtain ⟨h01, h10⟩ := hdiag x
  rw [Matrix.det_fin_two, h01, h10] at hdet
  simp only [mul_zero, sub_zero] at hdet
  have hd : ((markedGenerator h x).1 1 1 : ℂ) ≠ 0 := by
    exact_mod_cast fun e => zero_ne_one (α := ℝ) (by rw [← hdet, e, mul_zero])
  have had : ((markedGenerator h x).1 0 0 : ℂ) * (markedGenerator h x).1 1 1 = 1 := by
    exact_mod_cast hdet
  refine (hasDerivAt_const t ((markedGenerator h x • z : ℍ) : ℂ)).congr_deriv ?_
  simp only [id_eq]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, automorphyFactor]
  simp only [h01, h10, Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, zero_add,
    add_zero]
  field_simp
  linear_combination -(z : ℂ) * had

/-- A lift only feels the path near the time, and a horizontal curve stays one shifted in time. -/
theorem isVectorFieldLift_congr {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}
    {v : ℂ → ℂ} (hcc : c =ᶠ[𝓝 t] c') (hv : IsVectorFieldLift c t v) :
    IsVectorFieldLift c' t v := by
  have e : c t = c' t := hcc.self_of_nhds
  refine ⟨e ▸ hv.1, fun x z hz => ?_⟩
  rw [← e] at hz ⊢
  exact (hv.2 x z hz).congr_of_eventuallyEq (hcc.mono fun τ hτ => by simp only [hτ])

/-- A horizontal curve shifted in time is horizontal. -/
theorem isWZWHorizontal_shift {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)} (hΦ : IsWZWHorizontal hN K c Φ) (b : ℝ) :
    IsWZWHorizontal hN K (fun t => c (t + b)) fun t => Φ (t + b) :=
  ⟨fun t => hΦ.1 (t + b), fun t => by
    obtain ⟨⟨v, ℓ, hv, hℓ⟩, hall⟩ := hΦ.2 (t + b)
    refine ⟨⟨v, ℓ, ⟨hv.1, fun x z hz => (hv.2 x z hz).comp_add_const t b⟩, hℓ⟩,
      fun v ℓ hv hℓ => ?_⟩
    have hv' : IsVectorFieldLift c (t + b) v := ⟨hv.1, fun x z hz => by
      have h1 := HasDerivAt.comp_add_const (t + b) (-b)
        (by simpa using hv.2 x z hz)
      simpa [add_assoc] using h1⟩
    obtain ⟨a, hd⟩ := hall v ℓ hv' hℓ
    exact ⟨a, fun u => (hd u).comp_add_const t b⟩⟩

/-- The fibre is that of the point at the same time: values on the moving axes of the plane. -/
theorem isInFibres_axes :
    IsInFibres (α := ℝ) (fun x => Submodule.span ℂ {((1, (x : ℂ)) : ℂ × ℂ)}) id
      fun t => (1, (t : ℂ)) :=
  fun _ => ⟨Submodule.mem_span_singleton_self _, fun h => one_ne_zero (congrArg Prod.fst h)⟩

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The translates of a point by differentiable matrices are differentiable. -/
theorem differentiableAt_smul {A : ℝ → SL(2, ℝ)} {t : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun τ => (A τ).1 i j) t) (z : ℍ) :
    DifferentiableAt ℝ (fun τ => ((A τ • z : ℍ) : ℂ)) t := by
  have hA' (i j) : DifferentiableAt ℝ (fun τ => ((A τ).1 i j : ℂ)) t :=
    (hA i j).hasDerivAt.ofReal_comp.differentiableAt
  simp only [coe_specialLinearGroup_apply]
  exact (((hA' 0 0).mul_const _).add (hA' 0 1)).div (((hA' 1 0).mul_const _).add (hA' 1 1))
    (LowDimensionalTopology.TwistedHodge.denom_moebius_ne_zero (A t) z.im_pos)

/-- The velocity of the translates of a moving point by moving matrices. -/
theorem hasDerivAt_smul {A : ℝ → SL(2, ℝ)} {w : ℝ → ℍ} {t : ℝ} {D w' : ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun τ => (A τ).1 i j) t)
    (hD : HasDerivAt (fun τ => ((A τ • w t : ℍ) : ℂ)) D t)
    (hw : HasDerivAt (fun τ => (w τ : ℂ)) w' t) :
    HasDerivAt (fun τ => ((A τ • w τ : ℍ) : ℂ))
      (D + w' / automorphyFactor (A t) (w t) ^ 2) t := by
  have hA' (i j) : HasDerivAt (fun τ => ((A τ).1 i j : ℂ))
      ((deriv (fun τ => (A τ).1 i j) t : ℝ) : ℂ) t := (hA i j).hasDerivAt.ofReal_comp
  have h0 : automorphyFactor (A t) (w t) ≠ 0 :=
    LowDimensionalTopology.TwistedHodge.denom_moebius_ne_zero _ (w t).im_pos
  have h1 {u : ℝ → ℍ} {u' : ℂ} (hu : HasDerivAt (fun τ => (u τ : ℂ)) u' t) (hut : u t = w t) :=
    (((hA' 0 0).mul hu).add (hA' 0 1)).div (((hA' 1 0).mul hu).add (hA' 1 1))
      (by simpa [automorphyFactor, hut] using h0)
  have h2 := h1 (hasDerivAt_const t (w t : ℂ)) rfl
  have h3 := h1 hw rfl
  simp only [coe_specialLinearGroup_apply] at hD ⊢
  have h4 := hD.unique h2
  have hdet : ((A t).1 0 0 : ℂ) * (A t).1 1 1 - (A t).1 0 1 * (A t).1 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two (A t).1).symm.trans (A t).2
  refine h3.congr_deriv ((Eq.trans ?_ (add_div _ _ _)).trans
    (congrArg (· + w' / automorphyFactor (A t) (w t) ^ 2) h4.symm))
  refine congrArg (· / automorphyFactor (A t) (w t) ^ 2) ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  linear_combination w' * hdet

/-- The entries of the matrices of all elements are differentiable when those of the generators
are. -/
theorem differentiableAt_apply {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}
    (hcen : ∀ τ, c τ (SurfaceGroupExtension.centre g) = 1)
    (hc : ∀ x i j, DifferentiableAt ℝ (fun τ => (markedGenerator (c τ) x).1 i j) t)
    (y : SurfaceGroupExtension g) (i j : Fin 2) :
    DifferentiableAt ℝ (fun τ => (c τ y).1 i j) t := by
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ i j, DifferentiableAt ℝ (fun τ => (c τ y).1 i j) t}
      one_mem' := fun i j => by simp
      mul_mem' := fun {a b} ha hb i j => by
        simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))
      inv_mem' := fun {a} ha i j => by
        simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        fin_cases i <;> fin_cases j
        · exact ha 1 1
        · exact (ha 0 1).neg
        · exact (ha 1 0).neg
        · exact ha 0 0 }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S) i j
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩ i j
  · exact (differentiableAt_const ((1 : SL(2, ℝ)).1 i j)).congr_of_eventuallyEq
      (.of_forall fun τ => congrArg (fun a : SL(2, ℝ) => a.1 i j) (hcen τ))
  · exact hc x i j

/-- A field that differentiates the translates by the generators differentiates all translates. -/
theorem IsVectorFieldLift.hasDerivAt_apply {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}
    {v : ℂ → ℂ} (hcen : ∀ τ, c τ (SurfaceGroupExtension.centre g) = 1)
    (hc : ∀ x i j, DifferentiableAt ℝ (fun τ => (markedGenerator (c τ) x).1 i j) t)
    (hv : IsVectorFieldLift c t v) (y : SurfaceGroupExtension g) :
    ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (c t) → HasDerivAt (fun τ => ((c τ y • z : ℍ) : ℂ))
      (v ((c t y • z : ℍ) : ℂ) - v z / automorphyFactor (c t y) z ^ 2) t := by
  have horb (y : SurfaceGroupExtension g) (z : ℍ) (hz : (z : ℂ) ∉ markedOrbit (c t)) :
      ((c t y • z : ℍ) : ℂ) ∉ markedOrbit (c t) := by
    rintro ⟨y', hy'⟩
    refine hz ⟨y⁻¹ * y', ?_⟩
    simp only [map_mul, map_inv, mul_smul, UpperHalfPlane.ext hy', inv_smul_smul]
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (c t) →
        HasDerivAt (fun τ => ((c τ y • z : ℍ) : ℂ))
          (v ((c t y • z : ℍ) : ℂ) - v z / automorphyFactor (c t y) z ^ 2) t}
      one_mem' := fun z _ => by simpa [automorphyFactor] using hasDerivAt_const t (z : ℂ)
      mul_mem' := fun {a b} ha hb z hz => by
        have h1 := hasDerivAt_smul (differentiableAt_apply hcen hc a) (ha _ (horb b z hz)) (hb z hz)
        simp only [map_mul, mul_smul]
        refine h1.congr_deriv ?_
        rw [Teichmuller.Sanity.automorphyFactor_mul, mul_pow]
        ring
      inv_mem' := fun {a} ha z hz => by
        have h1 := (differentiableAt_smul (differentiableAt_apply hcen hc a⁻¹) z).hasDerivAt
        have h2 : c t a • c t a⁻¹ • z = z := by rw [map_inv, smul_inv_smul]
        have h3 := hasDerivAt_smul (w := fun τ => c τ a • c t a⁻¹ • z)
          (differentiableAt_apply hcen hc a⁻¹) (by rwa [h2]) (ha _ (horb a⁻¹ z hz))
        have h4 : (fun τ => ((c τ a⁻¹ • c τ a • c t a⁻¹ • z : ℍ) : ℂ)) =
            fun _ => ((c t a⁻¹ • z : ℍ) : ℂ) := funext fun τ => by rw [map_inv, inv_smul_smul]
        have h5 := (h4 ▸ h3).unique (hasDerivAt_const t _)
        have h6 := Teichmuller.Sanity.automorphyFactor_mul (c t a) (c t a⁻¹) z
        rw [← map_mul, mul_inv_cancel, map_one] at h6
        have h7 : automorphyFactor 1 z = 1 := by simp [automorphyFactor]
        have h8 := eq_inv_of_mul_eq_one_left (h6.symm.trans h7)
        have h9 := right_ne_zero_of_mul_eq_one (h6.symm.trans h7)
        rw [h2, h8] at h5
        refine h1.congr_deriv ((eq_neg_of_add_eq_zero_left h5).trans ?_)
        field_simp
        ring }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩ z hz
  · have h1 (τ) : c τ (PresentedGroup.of none) = 1 := hcen τ
    simpa [h1, automorphyFactor] using hasDerivAt_const t (z : ℂ)
  · exact hv.2 x z hz

/-- The orbit of the marked point does not depend on the marking. -/
theorem markedOrbit_comp (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g) :
    markedOrbit (h.comp α.toMonoidHom) = markedOrbit h :=
  α.surjective.range_comp fun y => ((h y • UpperHalfPlane.I : ℍ) : ℂ)

/-- **The vacua do not depend on the marking**: an automorphism of the surface group keeps them. -/
theorem vacuaFibre_comp (hcen : h (SurfaceGroupExtension.centre g) = 1)
    (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g)
    (hα : α (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g) :
    vacuaFibre hN K (h.comp α.toMonoidHom) = vacuaFibre hN K h := by
  have key {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hcen : h (SurfaceGroupExtension.centre g) = 1)
      (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g) {f : ℂ → ℂ}
      (hf : IsRegularOffOrbit h f) : IsRegularOffOrbit (h.comp α.toMonoidHom) f := by
    refine ⟨?_, fun x z hz => ?_⟩
    · rw [IsHolomorphicOffOrbit, markedOrbit_comp]
      exact hf.1
    · exact IsRegularOffOrbit.invariant hcen hf (α (PresentedGroup.of (some x))) z
        (markedOrbit_comp h α ▸ hz)
  have hiff (f : ℂ → ℂ) : IsRegularOffOrbit (h.comp α.toMonoidHom) f ↔ IsRegularOffOrbit h f := by
    refine ⟨fun hf => ?_, key hcen α⟩
    have h1 := key (h := h.comp α.toMonoidHom) ((congrArg h hα).trans hcen) α.symm hf
    rwa [show (h.comp α.toMonoidHom).comp α.symm.toMonoidHom = h from
      MonoidHom.ext fun y => congrArg h (α.apply_symm_apply y)] at h1
  simp only [vacuaFibre, vacuumRelations, hiff]

/-- **The vacua do not depend on the marking** as a space of linear forms. -/
theorem range_vacuaForm_comp (hcen : h (SurfaceGroupExtension.centre g) = 1)
    (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g)
    (hα : α (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g) :
    LinearMap.range (vacuaForm hN K (h.comp α.toMonoidHom)) =
      LinearMap.range (vacuaForm hN K h) :=
  (Submodule.range_subtype _).trans
    ((vacuaFibre_comp hN K hcen α hα).trans (Submodule.range_subtype _).symm)

/-- A field that moves a path moves it with every marking. -/
theorem isVectorFieldLift_comp_iff {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}
    (hcen : ∀ τ, c τ (SurfaceGroupExtension.centre g) = 1)
    (hc : ∀ x i j, DifferentiableAt ℝ (fun τ => (markedGenerator (c τ) x).1 i j) t)
    (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g)
    (hα : α (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g) (v : ℂ → ℂ) :
    IsVectorFieldLift (fun τ => (c τ).comp α.toMonoidHom) t v ↔ IsVectorFieldLift c t v := by
  have key {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
      (hcen : ∀ τ, c τ (SurfaceGroupExtension.centre g) = 1)
      (hc : ∀ x i j, DifferentiableAt ℝ (fun τ => (markedGenerator (c τ) x).1 i j) t)
      (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g) (hv : IsVectorFieldLift c t v) :
      IsVectorFieldLift (fun τ => (c τ).comp α.toMonoidHom) t v := by
    refine ⟨?_, fun x z hz => ?_⟩
    · rw [IsHolomorphicOffOrbit, markedOrbit_comp]
      exact hv.1
    · exact IsVectorFieldLift.hasDerivAt_apply hcen hc hv (α (PresentedGroup.of (some x))) z
        (markedOrbit_comp (c t) α ▸ hz)
  refine ⟨fun hv => ?_, key hcen hc α⟩
  have h1 := key (c := fun τ => (c τ).comp α.toMonoidHom)
    (fun τ => (congrArg (c τ) hα).trans (hcen τ))
    (fun x => differentiableAt_apply hcen hc (α (PresentedGroup.of (some x)))) α.symm hv
  rwa [show (fun τ => ((c τ).comp α.toMonoidHom).comp α.symm.toMonoidHom) = c from
    funext fun τ => MonoidHom.ext fun y => congrArg (c τ) (α.apply_symm_apply y)] at h1

/-- **The mapping class group keeps the connection**: the horizontal curves do not depend on the
marking of the curves. -/
theorem isWZWHorizontal_comp_iff {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (α : SurfaceGroupExtension g ≃* SurfaceGroupExtension g)
    (hα : α (SurfaceGroupExtension.centre g) = SurfaceGroupExtension.centre g)
    (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) :
    IsWZWHorizontal hN K (fun t => (c t).comp α.toMonoidHom) Φ ↔ IsWZWHorizontal hN K c Φ := by
  simp only [IsWZWHorizontal, IsInFibres, vacuaFibre_comp hN K (hc.1 _).1 α hα,
    isVectorFieldLift_comp_iff (fun τ => (hc.1 τ).1) (fun x i j =>
      ((hc.2 x i j).differentiable (by simp)).differentiableAt) α hα]

/-- **A path that jumps has no horizontal curves**: no field moves it. -/
theorem not_isWZWHorizontal_of_not_differentiableAt
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ} {x : Fin g × Fin 2} {z : ℍ}
    (hz : (z : ℂ) ∉ markedOrbit (c t))
    (hc : ¬ DifferentiableAt ℝ (fun τ => ((markedGenerator (c τ) x • z : ℍ) : ℂ)) t)
    (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) : ¬ IsWZWHorizontal hN K c Φ := fun hΦ => by
  obtain ⟨v, -, hv, -⟩ := (hΦ.2 t).1
  exact hc (hv.2 x z hz).differentiableAt

/-- **Locality in time**: the fields that move a path, and so the horizontal curves, depend on the
path near each time. -/
theorem isWZWHorizontal_of_local :
    (∀ {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ} {v : ℂ → ℂ}, c =ᶠ[𝓝 t] c' →
      IsVectorFieldLift c t v → IsVectorFieldLift c' t v) ∧
    ∀ {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)},
      (∀ t, ∃ c' Φ', c' =ᶠ[𝓝 t] c ∧ Φ' =ᶠ[𝓝 t] Φ ∧ IsWZWHorizontal hN K c' Φ') →
        IsWZWHorizontal hN K c Φ := by
  refine ⟨isVectorFieldLift_congr, fun {c Φ} h => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c', Φ', hc, hΦ, h'⟩ := h t
    rw [← hc.self_of_nhds, ← hΦ.self_of_nhds]
    exact h'.1 t
  · obtain ⟨c', Φ', hc, hΦ, h'⟩ := h t
    obtain ⟨⟨v, ℓ, hv, hℓ⟩, hall⟩ := h'.2 t
    refine ⟨⟨v, ℓ, isVectorFieldLift_congr hc hv, hℓ⟩, fun v ℓ hv hℓ => ?_⟩
    obtain ⟨a, ha⟩ := hall v ℓ (isVectorFieldLift_congr hc.symm hv) hℓ
    refine ⟨a, fun u => ?_⟩
    rw [← hΦ.self_of_nhds]
    exact (ha u).congr_of_eventuallyEq (hΦ.symm.mono fun τ hτ => by simp only [hτ])

/-- The translation `z ↦ z + t`. -/
def translation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The matrix of a translation. -/
theorem coe_translation (t : ℝ) :
    (translation t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] := rfl

/-- Translates by the translations. -/
theorem coe_translation_smul (t : ℝ) (z : ℍ) : ((translation t • z : ℍ) : ℂ) = z + t := by
  exact (coe_specialLinearGroup_apply _ _).trans (by simp [translation])

/-- The field `d/dz` moves a curve that is carried along by the translations. -/
theorem isVectorFieldLift_translation (h : SurfaceGroupExtension g →* SL(2, ℝ)) (t : ℝ) :
    IsVectorFieldLift (fun τ => (MulAut.conj (translation τ)).toMonoidHom.comp h) t fun _ => 1 := by
  refine ⟨differentiableOn_const 1, fun x z _ => ?_⟩
  let a := markedGenerator h x
  have hinv (τ : ℝ) : (translation τ)⁻¹ = translation (-τ) := Subtype.ext <|
    (Matrix.SpecialLinearGroup.coe_inv _).trans (by simp [translation, Matrix.adjugate_fin_two_of])
  have h1 (τ : ℝ) : ((markedGenerator ((MulAut.conj (translation τ)).toMonoidHom.comp h) x • z :
      ℍ) : ℂ) = ((a • translation (-τ) • z : ℍ) : ℂ) + τ := by
    rw [← coe_translation_smul, ← hinv, ← mul_smul, ← mul_smul]
    rfl
  have h2 : HasDerivAt (fun τ : ℝ => ((translation (-τ) • z : ℍ) : ℂ)) (-1) t := by
    simp only [coe_translation_smul, Complex.ofReal_neg]
    exact (Complex.ofRealCLM.hasDerivAt (x := t)).neg.const_add (z : ℂ)
  have h3 := (hasDerivAt_smul (A := fun _ => a) (fun i j => differentiableAt_const _)
    (hasDerivAt_const t _) h2).add (Complex.ofRealCLM.hasDerivAt (x := t))
  refine (h3.congr_of_eventuallyEq (.of_forall h1)).congr_deriv ?_
  have h4 : automorphyFactor
      (markedGenerator ((MulAut.conj (translation t)).toMonoidHom.comp h) x) z =
        automorphyFactor a (translation (-t) • z : ℍ) := by
    have h5 : markedGenerator ((MulAut.conj (translation t)).toMonoidHom.comp h) x =
        translation t * a * translation (-t) := hinv t ▸ rfl
    rw [h5, coe_translation_smul]
    simp only [automorphyFactor, Matrix.SpecialLinearGroup.coe_mul, coe_translation,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  rw [h4]
  simp
  ring

/-- **Moving the marked point** on a fixed curve with velocity `-1`: the field `d/dz` moves the
markings, so that horizontal curves satisfy `Φ' = -Φ ∘ L (-1)` up to a multiple of `Φ`, and at level
zero all constant forms are horizontal. -/
theorem isWZWHorizontal_translation (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    (∀ t, IsVectorFieldLift (fun τ => (MulAut.conj (translation τ)).toMonoidHom.comp h) t
      fun _ => 1) ∧
    (∀ Φ, IsWZWHorizontal hN K (fun τ => (MulAut.conj (translation τ)).toMonoidHom.comp h) Φ →
      ∀ t, ∃ a : ℂ, ∀ u, HasDerivAt (fun τ => Φ τ u)
        (-Φ t (vacuumSugawara hN K (-1) u) + a * Φ t u) t) ∧
    ∀ φ ≠ 0, IsWZWHorizontal hN 0 (fun τ => (MulAut.conj (translation τ)).toMonoidHom.comp h)
      fun _ => φ := by
  have hone : LaurentSeries.IsExpansionAtZero (HahnSeries.single 0 1) fun _ => 1 :=
    Filter.Eventually.of_forall fun s => by
      simpa using hasSum_single (f := fun n : ℤ => (HahnSeries.single 0 (1 : ℂ)).coeff n * s ^ n) 0
        fun n hn => by rw [HahnSeries.coeff_single_of_ne hn, zero_mul]
  refine ⟨isVectorFieldLift_translation h, fun Φ hΦ t => ?_, fun φ h0 =>
    ⟨fun t => ⟨(vacuaFibre_level_zero hN _).1 ▸ Submodule.mem_top, h0⟩, fun t =>
      ⟨⟨_, _, isVectorFieldLift_translation h t, hone⟩, fun v ℓ _ _ => ⟨0, fun u => ?_⟩⟩⟩⟩
  · obtain ⟨a, ha⟩ := (hΦ.2 t).2 _ _ (isVectorFieldLift_translation h t) hone
    refine ⟨a, fun u => ?_⟩
    have h1 := ha u
    rwa [vectorFieldOperator_single, zero_sub, LinearMap.neg_apply, map_neg] at h1
  · simpa [vectorFieldOperator_level_zero] using hasDerivAt_const t (φ u)

/-- The operator `D` on a module of the affine algebra differentiates the loops along the field
`ℓ(s) d/ds`: its bracket with `f ⊗ x` is `ℓ f' ⊗ x`. -/
def DifferentiatesLoops {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M)
    (ℓ : LaurentSeries ℂ) (D : Module.End ℂ M) : Prop :=
  ∀ (f : LaurentSeries ℂ) (x : SpecialLinear.sl (Fin N) ℂ),
    D * ρ.toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) -
        ρ.toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) * D =
      ρ.toLieHom (AffineLaurent.loop _ _
        ((ℓ * (HahnSeries.single (-1) 1 * LaurentSeries.eulerDerivation ℂ f)) ⊗ₜ x))

/-- The zero field acts by zero. -/
theorem vectorFieldOperator_zero : vectorFieldOperator hN K 0 = 0 := by
  ext u
  simp [vectorFieldOperator, LaurentSeries.seriesOperator]

/-- **Parallel transport**: along a smooth path of marked curves there are linear isomorphisms
between the vacua, and the horizontal curves are the multiples of the transported vacua. -/
theorem exists_parallelTransport (hg : 2 ≤ g) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t₀ : ℝ) :
    ∃ P : ∀ t, vacua hN K (c t₀) ≃ₗ[ℂ] vacua hN K (c t), P t₀ = LinearEquiv.refl ℂ _ ∧
      ∀ Φ : ℝ → Module.Dual ℂ (vacuumModule hN K), IsWZWHorizontal hN K c Φ ↔
        ∃ (φ : vacua hN K (c t₀)) (b : ℝ → ℂ), φ ≠ 0 ∧ Differentiable ℝ b ∧ (∀ t, b t ≠ 0) ∧
          ∀ t, Φ t = b t • vacuaForm hN K (c t) (P t φ) :=
  FurtherNotions.exists_parallelTransport hg hN K hc t₀

/-- **Through every vacuum there is a horizontal curve**, over every smooth path. -/
theorem exists_isWZWHorizontal (hg : 2 ≤ g) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {φ : Module.Dual ℂ (vacuumModule hN K)}
    (hφ : φ ∈ vacuaFibre hN K (c t)) (h0 : φ ≠ 0) : ∃ Φ, IsWZWHorizontal hN K c Φ ∧ Φ t = φ := by
  obtain ⟨P, hP0, hP⟩ := FurtherNotions.exists_parallelTransport hg hN K hc t
  let φ' : vacua hN K (c t) := ⟨φ, hφ⟩
  refine ⟨fun s => vacuaForm hN K (c s) (P s φ'), (hP _).2 ⟨φ', 1, fun h1 => h0 ?_,
    differentiable_const 1, fun _ => one_ne_zero, fun s => (one_smul ℂ _).symm⟩, ?_⟩
  · exact congrArg (vacuaForm hN K (c t)) h1
  · exact congrArg (vacuaForm hN K (c t)) (DFunLike.congr_fun hP0 φ')

/-- **The meromorphic vector fields of a marked curve act on each of its vacua by a number.** -/
theorem exists_comp_vectorFieldOperator_eq_smul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {t : ℝ} {v : ℂ → ℂ} {ℓ : LaurentSeries ℂ} (hv : IsVectorFieldLift (fun _ => h) t v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) (φ : vacua hN K h) :
    ∃ a : ℂ, ∀ u, vacuaForm hN K h φ (vectorFieldOperator hN K ℓ u) = a * vacuaForm hN K h φ u := by
  obtain h0 | h0 := eq_or_ne (vacuaForm hN K h φ) 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨Φ, hΦ, h1⟩ := exists_isWZWHorizontal hN K hg (c := fun _ => h)
    ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩ t φ.2 h0
  obtain ⟨a, ha⟩ := (hΦ.2 t).2 v ℓ hv hℓ
  obtain ⟨b, hb⟩ := (hΦ.2 t).2 (fun _ => 0) 0 (isVectorFieldLift_const h t)
    (Filter.Eventually.of_forall fun s => by simp)
  refine ⟨b - a, fun u => ?_⟩
  have h2 := (ha u).unique (hb u)
  rw [vectorFieldOperator_zero, LinearMap.zero_apply, map_zero, zero_add] at h2
  rw [← show Φ t = vacuaForm hN K h φ from h1, sub_mul, ← h2, add_sub_cancel_right]

/-- **The operators of the connection**: they differentiate the loops along their fields, and the
meromorphic fields of a marked curve act on each of its vacua by a number. -/
theorem vectorFieldOperator_vacua :
    (∀ ℓ, DifferentiatesLoops K (vacuumRep hN K) ℓ (vectorFieldOperator hN K ℓ)) ∧
    ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), 2 ≤ g →
      IsTeichmullerPoint h → IsVectorFieldLift (fun _ => h) 0 v →
      ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) → ∀ φ : vacua hN K h, ∃ a : ℂ, ∀ u,
        vacuaForm hN K h φ (vectorFieldOperator hN K ℓ u) = a * vacuaForm hN K h φ u :=
  ⟨vectorFieldOperator_loop hN K, fun _ _ _ hg hh hv hℓ φ =>
    exists_comp_vectorFieldOperator_eq_smul hN K hg hh hv hℓ φ⟩

/-- **Along a resting curve** the horizontal curves are the multiples of one vacuum. -/
theorem isWZWHorizontal_const_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) :
    IsWZWHorizontal hN K (fun _ => h) Φ ↔ ∃ (φ : vacua hN K h) (b : ℝ → ℂ), φ ≠ 0 ∧
      Differentiable ℝ b ∧ (∀ t, b t ≠ 0) ∧ ∀ t, Φ t = b t • vacuaForm hN K h φ := by
  have hc : IsSmoothMarkingCurve fun _ : ℝ => h := ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩
  have key (φ : vacua hN K h) (h0 : φ ≠ 0) :
      IsWZWHorizontal hN K (fun _ => h) fun _ => vacuaForm hN K h φ :=
    ⟨fun _ => ⟨φ.2, fun h1 => h0 (Subtype.ext h1)⟩, fun t => ⟨⟨fun _ => 0, 0,
      isVectorFieldLift_const h t, Filter.Eventually.of_forall fun s => by simp⟩,
      fun v ℓ hv hℓ => by
        obtain ⟨a, ha⟩ := exists_comp_vectorFieldOperator_eq_smul hN K hg hh hv hℓ φ
        refine ⟨-a, fun u => (hasDerivAt_const t _).congr_deriv ?_⟩
        rw [ha, neg_mul, add_neg_cancel]⟩⟩
  obtain ⟨P, hP0, hP⟩ := FurtherNotions.exists_parallelTransport hg hN K hc 0
  have hP' (φ : vacua hN K h) (h0 : φ ≠ 0) : ∃ b : ℝ → ℂ, Differentiable ℝ b ∧ (∀ t, b t ≠ 0) ∧
      ∀ t, vacuaForm hN K h φ = b t • vacuaForm hN K h (P t φ) := by
    obtain ⟨φ', b, -, hb, hb0, h1⟩ := (hP _).1 (key φ h0)
    have h2 : φ = b 0 • φ' := by
      have h3 := h1 0
      rw [hP0] at h3
      exact Subtype.ext h3
    refine ⟨fun t => b t / b 0, hb.div_const _, fun t => div_ne_zero (hb0 t) (hb0 0), fun t => ?_⟩
    conv_rhs => rw [h2]
    rw [map_smul, map_smul, smul_smul, div_mul_cancel₀ _ (hb0 0), h1 t]
  constructor
  · intro hΦ
    obtain ⟨φ, b, h0, hb, hb0, h1⟩ := (hP Φ).1 hΦ
    obtain ⟨b', hb', hb0', h2⟩ := hP' φ h0
    refine ⟨φ, b / b', h0, hb.div hb' hb0', fun t => div_ne_zero (hb0 t) (hb0' t), fun t => ?_⟩
    rw [h1, h2 t, smul_smul, Pi.div_apply, div_mul_cancel₀ _ (hb0' t)]
  · rintro ⟨φ, b, h0, hb, hb0, h1⟩
    obtain ⟨b', hb', hb0', h2⟩ := hP' φ h0
    refine (hP Φ).2 ⟨φ, b * b', h0, hb.mul hb', fun t => mul_ne_zero (hb0 t) (hb0' t), fun t => ?_⟩
    rw [h1, h2 t, smul_smul, Pi.mul_apply]

/-- **A curve of vacua that is not horizontal**: along a resting curve a sum `φ + tψ` of two
independent vacua. -/
theorem not_isWZWHorizontal_add_smul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {φ ψ : vacua hN K h}
    (hi : LinearIndependent ℂ ![φ, ψ]) :
    ¬ IsWZWHorizontal hN K (fun _ => h) fun t => vacuaForm hN K h (φ + (t : ℂ) • ψ) := by
  intro hΦ
  obtain ⟨χ, b, -, -, hb, h1⟩ := (isWZWHorizontal_const_iff hN K hg hh _).1 hΦ
  have h2 (t : ℝ) : φ + (t : ℂ) • ψ = b t • χ := Subtype.ext (h1 t)
  have h3 : (b 1 - b 0) • φ + (-b 0) • ψ = 0 := by
    have h4 := h2 0
    have h5 := h2 1
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one, one_smul] at h4 h5
    have h6 : ψ = (b 1 - b 0) • χ := by rw [sub_smul, ← h5, ← h4, add_sub_cancel_left]
    rw [h6, h4, smul_smul, smul_smul, ← add_smul]
    ring_nf
    exact zero_smul _ _
  exact hb 0 (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hi _ _ h3).2)

/-- **An example in genus two**: on the curve of the right-angled hexagon there are vacua `φ` and
`ψ` of `sl(2)` at level one for which `φ + tψ` is a curve of non-zero vacua that is not
horizontal. -/
theorem exists_not_isWZWHorizontal_hexagonMarking :
    ∃ φ ψ : vacua le_rfl 1 Teichmuller.Sanity.hexagonMarking, (∀ t : ℝ, φ + (t : ℂ) • ψ ≠ 0) ∧
      ¬ IsWZWHorizontal le_rfl 1 (fun _ => Teichmuller.Sanity.hexagonMarking) fun t =>
        vacuaForm le_rfl 1 Teichmuller.Sanity.hexagonMarking (φ + (t : ℂ) • ψ) := by
  have hh := Teichmuller.Sanity.isTeichmullerPoint_hexagonMarking
  have h1 := (FurtherNotions.finrank_vacua le_rfl hh (le_refl 2) 1).2
  rw [FurtherNotions.number_typeA_one_level_one] at h1
  have h2 : 1 < Module.finrank ℂ (vacua le_rfl 1 Teichmuller.Sanity.hexagonMarking) := by
    rw [show Module.finrank ℂ _ = 2 ^ 2 by exact_mod_cast h1]
    norm_num
  have := Module.nontrivial_of_finrank_pos (one_pos.trans h2)
  obtain ⟨φ, hφ⟩ := exists_ne (0 : vacua le_rfl 1 Teichmuller.Sanity.hexagonMarking)
  obtain ⟨ψ, hi⟩ := exists_linearIndependent_pair_of_one_lt_finrank h2 hφ
  refine ⟨φ, ψ, fun t h3 => one_ne_zero (α := ℂ) ?_,
    not_isWZWHorizontal_add_smul le_rfl 1 le_rfl hh hi⟩
  exact (LinearIndependent.pair_iff.1 hi 1 t ((congrArg (· + _) (one_smul ℂ φ)).trans h3)).1

/-- **The connection is projectively flat**: near a point of a family of marked curves the vacua
extend to families that are horizontal along all paths, so that the transport does not depend on the
path, up to a number. -/
theorem exists_forall_isWZWHorizontal (hg : 2 ≤ g) {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [FiniteDimensional ℝ T] {c : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : ∀ t, IsTeichmullerPoint (c t))
    (hcs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j) (t₀ : T) :
    ∃ U ∈ 𝓝 t₀, ∀ φ : vacua hN K (c t₀), φ ≠ 0 →
      ∃ F : T → Module.Dual ℂ (vacuumModule hN K), F t₀ = vacuaForm hN K (c t₀) φ ∧
        ∀ γ : ℝ → T, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ U) →
          IsWZWHorizontal hN K (fun t => c (γ t)) fun t => F (γ t) := by
  obtain ⟨U, d, F, ht₀, hF⟩ := FurtherNotions.exists_isVacuumFrame hg hN K (t₀ := t₀) (.of_forall hc)
    (.of_forall fun t x i j => (hcs x i j).contDiffAt)
  refine ⟨U, hF.isOpen.mem_nhds ht₀, fun φ h0 => ?_⟩
  have h1 : vacuaForm hN K (c t₀) φ ∈ Submodule.span ℂ (Set.range fun i => F i t₀) :=
    hF.span_eq t₀ ht₀ ▸ φ.2
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  have hy0 : y ≠ 0 := fun h => h0 (Subtype.ext (hy.symm.trans
    (Finset.sum_eq_zero fun i _ => by rw [h, Pi.zero_apply, zero_smul])))
  refine ⟨fun t => ∑ i, y i • F i t, hy, fun γ hγ hγU => ⟨fun t => ⟨?_, fun h => hy0 ?_⟩,
    fun t => ⟨?_, fun v ℓ hv hℓ => ?_⟩⟩⟩
  · rw [← hF.span_eq _ (hγU t)]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact funext (Fintype.linearIndependent_iff.1 (hF.linearIndependent _ (hγU t)) y h)
  · obtain ⟨U', d', F', ht, hF'⟩ := FurtherNotions.exists_isVacuumFrame hg hN K (t₀ := t)
      (c := fun t => c (γ t)) (.of_forall fun t => hc _)
      (.of_forall fun t x i j => ((hcs x i j).comp hγ).contDiffAt)
    exact hF'.exists_isVectorFieldLift ht
  · obtain ⟨a, ha⟩ := hF.hasDerivAt γ hγ t (hγU t) v ℓ hv hℓ
    refine ⟨a, fun u => ?_⟩
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha i u).const_mul (y i)
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, id,
      Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a] using h1

/-- **The operator of a field is determined by its brackets** with the loops, up to a number. -/
theorem exists_eq_vectorFieldOperator_add {ℓ : LaurentSeries ℂ}
    {D : Module.End ℂ (vacuumModule hN K)}
    (hD : DifferentiatesLoops K (vacuumRep hN K) ℓ D) :
    ∃ b : ℂ, D = vectorFieldOperator hN K ℓ + b • 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let S : Submodule ℂ (AffineLaurent (slTraceForm (n + 2)) (slTraceForm_lieInvariant _)
      (slTraceForm_isSymm _)) := LinearMap.ker
    ((LinearMap.mulLeft ℂ (D - vectorFieldOperator hN K ℓ) -
      LinearMap.mulRight ℂ (D - vectorFieldOperator hN K ℓ)) ∘ₗ
        (vacuumRep hN K).toLieHom.toLinearMap)
  have hS : S = ⊤ := by
    refine AffineLaurent.eq_top_of_loop_mem (fun f x => ?_) ?_
    · have h1 := (hD f x).trans (vectorFieldOperator_loop hN K ℓ f x).symm
      refine LinearMap.mem_ker.2 (Eq.trans ?_ (sub_eq_zero.2 h1))
      change (D - vectorFieldOperator hN K ℓ) * (vacuumRep hN K).toLieHom _ -
        (vacuumRep hN K).toLieHom _ * (D - vectorFieldOperator hN K ℓ) = _
      rw [sub_mul, mul_sub]
      abel
    · refine LinearMap.mem_ker.2 ?_
      change (D - vectorFieldOperator hN K ℓ) * (vacuumRep hN K).toLieHom _ -
        (vacuumRep hN K).toLieHom _ * (D - vectorFieldOperator hN K ℓ) = 0
      rw [(vacuumRep hN K).map_center]
      simp
  obtain ⟨b, hb⟩ := FarTopology.ConformalBlocks.exists_eq_smul_of_intertwines hN
    (vacuumWeight hN K) (ρ := vacuumRep hN K) (D - vectorFieldOperator hN K ℓ)
    (LinearEquiv.refl ℂ _) (fun z u => LinearMap.congr_fun (sub_eq_zero.1 (LinearMap.mem_ker.1
      (hS ▸ Submodule.mem_top : z ∈ S))) u) fun _ _ => rfl
  exact ⟨b, eq_add_of_sub_eq' hb⟩

/-- **One field at each time suffices**, with any operator that differentiates the loops along it:
neither Sugawara's operators nor the scalar term nor the choice of the fields matters. -/
theorem isWZWHorizontal_iff_exists (hg : 2 ≤ g) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) :
    IsWZWHorizontal hN K c Φ ↔ ∀ t, Φ t ∈ vacuaFibre hN K (c t) ∧ Φ t ≠ 0 ∧
      ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (D : Module.End ℂ (vacuumModule hN K)),
        IsVectorFieldLift c t v ∧ ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) ∧
        DifferentiatesLoops K (vacuumRep hN K) ℓ D ∧
        ∀ u, HasDerivAt (fun τ => Φ τ u) (Φ t (D u)) t := by
  constructor
  · intro hΦ t
    obtain ⟨⟨v, ℓ, hv, hℓ⟩, hall⟩ := hΦ.2 t
    obtain ⟨a, ha⟩ := hall v ℓ hv hℓ
    refine ⟨(hΦ.1 t).1, (hΦ.1 t).2, v, ℓ, vectorFieldOperator hN K ℓ + a • 1, hv, hℓ,
      fun f x => ?_, fun u => (ha u).congr_deriv ?_⟩
    · rw [← vectorFieldOperator_loop hN K ℓ f x]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      abel
    · simp
  · intro h
    refine ⟨fun t => ⟨(h t).1, (h t).2.1⟩, fun t => ?_⟩
    obtain ⟨hm, -, v, ℓ, D, hv, hℓ, hD, hΦ⟩ := h t
    obtain ⟨b, rfl⟩ := exists_eq_vectorFieldOperator_add hN K hD
    refine ⟨⟨v, ℓ, hv, hℓ⟩, fun v' ℓ' hv' hℓ' => ?_⟩
    have hw : IsVectorFieldLift (fun _ => c t) t (v' - v) := by
      refine ⟨hv'.1.sub hv.1, fun x z hz => (hasDerivAt_const t _).congr_deriv ?_⟩
      have h1 := (hv'.2 x z hz).unique (hv.2 x z hz)
      rw [Pi.sub_apply, Pi.sub_apply, sub_div]
      linear_combination -h1
    have hℓw : (ℓ' - ℓ).IsExpansionAtZero fun s => (v' - v) (Complex.I + s) := by
      filter_upwards [hℓ, hℓ'] with s hs hs'
      simpa [sub_mul] using hs'.sub hs
    obtain ⟨a, ha⟩ := exists_comp_vectorFieldOperator_eq_smul hN K hg (hc.1 t) hw hℓw ⟨Φ t, hm⟩
    refine ⟨b - a, fun u => (hΦ u).congr_deriv ?_⟩
    have h1 : Φ t (vectorFieldOperator hN K (ℓ' - ℓ) u) = a * Φ t u := ha u
    have h2 : vectorFieldOperator hN K (ℓ' - ℓ) =
        vectorFieldOperator hN K ℓ' - vectorFieldOperator hN K ℓ := by
      simp only [vectorFieldOperator, mul_sub, map_sub]
      abel
    rw [h2, LinearMap.sub_apply, map_sub] at h1
    rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      smul_eq_mul]
    linear_combination -h1

/-- **The connection does not depend on the choices**: for any module `M` isomorphic to the chosen
one, and at each time one field that moves the curves and one operator `D` on `M` that
differentiates the loops along it, the horizontal curves are the curves of non-zero vacua on `M`
that move by `D`. -/
theorem isWZWHorizontal_iff_of_module (hg : 2 ≤ g) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}
    {e : vacuumModule hN K ≃ₗ[ℂ] M}
    (he : ∀ z u, e ((vacuumRep hN K).toLieHom z u) = ρ.toLieHom z (e u))
    (Ψ : ℝ → Module.Dual ℂ M) :
    IsWZWHorizontal hN K c (fun t => Ψ t ∘ₗ e.toLinearMap) ↔ ∀ t, Ψ t ≠ 0 ∧
      (∀ (x : SpecialLinear.sl (Fin N) ℂ) (f : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (u : M),
        IsRegularOffOrbit (c t) f → ℓ.IsExpansionAtZero (fun s => f (Complex.I + s)) →
          Ψ t (ρ.toLieHom (AffineLaurent.loop _ _ (ℓ ⊗ₜ x)) u) = 0) ∧
      ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (D : Module.End ℂ M),
        IsVectorFieldLift c t v ∧ ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) ∧
        DifferentiatesLoops K ρ ℓ D ∧
        ∀ u, HasDerivAt (fun τ => Ψ τ u) (Ψ t (D u)) t := by
  have he' (z u) : (vacuumRep hN K).toLieHom z (e.symm u) = e.symm (ρ.toLieHom z u) :=
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  refine (isWZWHorizontal_iff_exists hN K hg hc _).trans (forall_congr' fun t => ?_)
  rw [← and_assoc, ← and_assoc]
  refine and_congr (and_comm.trans (and_congr (not_congr ⟨fun h => ?_, fun h => ?_⟩)
    ⟨fun h x f ℓ u hf hℓ => ?_, fun h => ?_⟩)) (exists_congr fun v => exists_congr fun ℓ =>
      ⟨fun ⟨D, hv, hℓ, hD, h⟩ => ⟨e.conj D, hv, hℓ, fun f x => ?_, fun u => ?_⟩,
        fun ⟨D, hv, hℓ, hD, h⟩ => ⟨e.symm.conj D, hv, hℓ, fun f x => ?_, fun u => ?_⟩⟩)
  · exact LinearMap.ext fun u => by simpa using LinearMap.congr_fun h (e.symm u)
  · rw [h, LinearMap.zero_comp]
  · have h1 := (Submodule.mem_dualAnnihilator _).1 h _
      (Submodule.subset_span ⟨x, f, ℓ, e.symm u, hf, hℓ, rfl⟩)
    rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, he, e.apply_symm_apply] at h1
  · have h1 : vacuumRelations hN K (c t) ≤ LinearMap.ker (Ψ t ∘ₗ e.toLinearMap) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, f, ℓ, u, hf, hℓ, rfl⟩
      exact (congrArg (Ψ t) (he _ u)).trans (h x f ℓ (e u) hf hℓ)
    exact (Submodule.mem_dualAnnihilator _).2 fun w hw => h1 hw
  · refine LinearMap.ext fun u => ?_
    have h1 := congrArg e (LinearMap.congr_fun (hD f x) (e.symm u))
    simpa [he, he'] using h1
  · simpa using h (e.symm u)
  · refine LinearMap.ext fun u => ?_
    have h1 := congrArg e.symm (LinearMap.congr_fun (hD f x) (e u))
    simpa [he, ← he'] using h1
  · simpa using h (e u)

open FarTopology.ConformalBlocks in
/-- **The connection of Tsuchiya, Ueno and Yamada**: a curve of vacua is horizontal exactly when
near every time it is a multiple of a covariantly constant path of vacua of the quotients, which are
a path of pointed curves on one surface. -/
theorem isWZWHorizontal_iff_isHorizontal (hg : 2 ≤ g) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)} :
    IsWZWHorizontal hN K c Φ ↔ ∀ t₀, ∃ (M : BordismB.MarkedSurface) (_ : IsEmpty M.points)
      (l : M.points → Weight N K) (C : ℝ → PointedCurve M 1)
      (Ψ : ℝ → Module.Dual ℂ (StateSpace hN l 1)) (b : ℝ → ℂ),
      FurtherNotions.IsQuotientPath c t₀ C ∧ IsHorizontal hN C l Ψ ∧
      Ψ t₀ ∈ FarTopology.ConformalBlocks.vacua hN (C t₀) l ∧ Ψ t₀ ≠ 0 ∧
      DifferentiableAt ℝ b t₀ ∧ b t₀ ≠ 0 ∧
      ∀ᶠ t in 𝓝 t₀, Φ t = b t • (Ψ t ∘ₗ (LaszloRoute.stateEquiv hN l).symm.toLinearMap) :=
  FurtherNotions.isWZWHorizontal_iff_isHorizontal hg hc

end QuantumRep.SUn.VacuaSanity

end
