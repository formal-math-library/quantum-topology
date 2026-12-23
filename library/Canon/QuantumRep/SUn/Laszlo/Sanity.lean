/-
Tests of the comparison of two connections by their horizontal lines.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Points
import Canon.Lemmas.FurtherNotions.HorizontalCurves
import Canon.Lemmas.FurtherNotions.ThetaIdentification
import Canon.Lemmas.FurtherNotions.VacuumTransport
import Canon.Lemmas.QuantisationTheory.SmoothSlices
import Canon.Lemmas.FurtherProofs.LaszloRoute.HorizontalLines
import Canon.Lemmas.FurtherProofs.LaszloTransport.ProjectiveSections
import Canon.QuantumRep.SUn.Laszlo
import Canon.QuantumRep.SUn.Vacua.Sanity

/-!
# Tests of the comparison of connections

In `ℂ²` the constant curves give the horizontal lines of the trivial connection, whatever the
scaling; the curves in one axis do not, nor does a frame that turns, and a curve of lines has no
zero.  A comparison of Hitchin's connection with the WZW connection carries covariantly constant
sections to flat ones, has one through every horizontal curve, is blind to scalars in the fibres,
and is lost when one fibre is changed by a map that is not a scalar.

An isomorphism of projective bundles with connection

* carries parallel transport to parallel transport, which characterises it;
* carries horizontal curves to horizontal curves, and no others;
* gives Hitchin's connection flat sections through every vector;
* is known along a path, up to numbers, from its value at one time;
* is one whatever integrable module of weight zero the vacua are read on;
* is more than a family of isomorphisms of the fibres: in rank and genus two some family does not
  carry the one connection to the other.
-/

noncomputable section

open CFT FlatConnection LieAlgebra QuantumRep.SUn
open QuantumRep.SUn.VacuaSanity (DifferentiatesLoops)
open scoped ContDiff MatrixGroups TensorProduct

namespace QuantisationTheory.Laszlo.Sanity

/-- The curves in `ℂ²` that are constant and non-zero. -/
def isConstantCurve (Φ : ℝ → ℂ × ℂ) : Prop :=
  ∃ v : ℂ × ℂ, v ≠ 0 ∧ Φ = fun _ => v

/-- The constant curves on the first axis. -/
def isAxisCurve (Φ : ℝ → ℂ × ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ Φ = fun _ => (z, 0)

/-- The constant curves give the horizontal lines of the trivial connection. -/
theorem hasHorizontalLines_constant : HasHorizontalLines isConstantCurve isConstantCurve := by
  intro Φ
  constructor
  · rintro ⟨a, ha, v, hv, h⟩
    refine ⟨fun _ => v, ⟨v, hv, rfl⟩, fun t => ⟨(a t)⁻¹, inv_ne_zero (ha t), ?_⟩⟩
    rw [← congrFun h t, smul_smul, inv_mul_cancel₀ (ha t), one_smul]
  · rintro ⟨Ψ, ⟨v, hv, rfl⟩, h⟩
    choose b hb hΦ using h
    refine ⟨fun t => (b t)⁻¹, fun t => inv_ne_zero (hb t), v, hv, funext fun t => ?_⟩
    rw [hΦ t, smul_smul, inv_mul_cancel₀ (hb t), one_smul]

/-- The lines of one axis are not all horizontal lines: the other axis is missing. -/
theorem not_hasHorizontalLines_axis : ¬ HasHorizontalLines isConstantCurve isAxisCurve := by
  intro h
  obtain ⟨Ψ, ⟨z, _, rfl⟩, hb⟩ := (h fun _ => ((0 : ℂ), (1 : ℂ))).1
    ⟨1, fun _ => one_ne_zero, (0, 1), by simp, by simp⟩
  obtain ⟨b, _, he⟩ := hb 0
  simpa using congrArg Prod.snd he

/-- Curves that are horizontal for no connection cannot stand for those of the trivial one. -/
theorem not_hasHorizontalLines_extra : ¬ HasHorizontalLines isAxisCurve isConstantCurve := by
  intro h
  obtain ⟨a, ha, z, _, he⟩ := (h fun _ => ((0 : ℂ), (1 : ℂ))).2
    ⟨fun _ => (0, 1), ⟨(0, 1), by simp, rfl⟩, fun _ => ⟨1, one_ne_zero, by simp⟩⟩
  exact ha 0 (by simpa using congrArg Prod.snd (congrFun he 0))

/-- A curve through zero is no horizontal curve of lines. -/
theorem ne_zero_of_hasHorizontalLines {V : Type*} [AddCommGroup V] [Module ℂ V]
    {horizontal images : (ℝ → V) → Prop} (h : HasHorizontalLines horizontal images)
    (hz : ∀ Φ, horizontal Φ → ∀ t, Φ t ≠ 0) {Ψ : ℝ → V} (hΨ : images Ψ) (t : ℝ) : Ψ t ≠ 0 := by
  obtain ⟨a, _, ha⟩ := (h Ψ).2 ⟨Ψ, hΨ, fun _ => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩
  exact fun h0 => hz _ ha t (by simp [h0])

/-- A marking by a representation of the extended surface group. -/
abbrev Marking (g : ℕ) : Type :=
  SurfaceGroupExtension g →* SL(2, ℝ)

/-- The functions on the prequantum bundle over the irreducible classes, among them the sections of
its powers. -/
abbrev BundleFunction {g N : ℕ} (Q : QuantumModuli g N 0) : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ

/-- The families of operators on these functions, one for every marking and velocity of markings:
Hitchin's connection has one. -/
abbrev OperatorFamily {g N : ℕ} (Q : QuantumModuli g N 0) : Type :=
  Marking g → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → BundleFunction Q →ₗ[ℂ] BundleFunction Q

/-- The families of linear isomorphisms from the fibres of the Verlinde bundle to the vacua. -/
abbrev FibreIsomorphisms {g N : ℕ} (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+) : Type :=
  ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+} {u : OperatorFamily Q}
  {hu : Q.IsProjectiveHitchinConnection k u} {e : FibreIsomorphisms Q hN k}

/-- Covariantly constant sections are carried to flat sections of the projectivised vacua. -/
theorem carriesToWZWFlatSection_of_carries (h : CarriesHitchinToWZW Q hN k u hu e)
    {S : Marking g → BundleFunction Q} {s : ∀ h hh, Q.verlindeFibre k h hh}
    (hs : ∀ h hh, (s h hh).1 = S h)
    (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S) :
    Q.CarriesToWZWFlatSection hN k e s := fun c hc =>
  let ⟨a, _, ha⟩ := (h c hc _).2
    ⟨_, ⟨S, s, hs, hS, rfl⟩, fun _ => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩
  ⟨a, ha⟩

/-- Every horizontal curve of vacua comes from a covariantly constant section, and is a non-zero
multiple of its image at each time. -/
theorem exists_section_of_horizontal (h : CarriesHitchinToWZW Q hN k u hu e)
    {c : ℝ → Marking g} (hc : IsSmoothMarkingCurve c)
    {Φ : ℝ → Module.Dual ℂ (vacuumModule hN k)}
    (hΦ : IsWZWHorizontal hN k (fun t => mirrorMarking (c t)) Φ) :
    ∃ (S : Marking g → BundleFunction Q) (s : ∀ h hh, Q.verlindeFibre k h hh),
      (∀ h hh, (s h hh).1 = S h) ∧ Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧
      ∀ t, ∃ b : ℂ, b ≠ 0 ∧
        Φ t = b • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t))) := by
  obtain ⟨Ψ, ⟨S, s, hs, hS, rfl⟩, hb⟩ :=
    (h c hc Φ).1 ⟨1, fun _ => one_ne_zero, by simpa using hΦ⟩
  exact ⟨S, s, hs, hS, hb⟩

/-- The comparison does not see non-zero scalars in the fibres, up to which the identification of
theta functions with vacua is fixed. -/
theorem carriesHitchinToWZW_smul (h : CarriesHitchinToWZW Q hN k u hu e)
    (r : Marking g → ℂˣ) :
    CarriesHitchinToWZW Q hN k u hu fun x hx =>
      (e x hx).trans (LinearEquiv.smulOfUnit (r x)) := by
  intro c hc Φ
  rw [h c hc Φ]
  constructor
  · rintro ⟨Ψ, ⟨S, s, hs, hS, rfl⟩, hb⟩
    refine ⟨_, ⟨S, s, hs, hS, rfl⟩, fun t => ?_⟩
    obtain ⟨b, hb0, he⟩ := hb t
    refine ⟨b * (r (c t) : ℂ)⁻¹, mul_ne_zero hb0 (inv_ne_zero (r (c t)).ne_zero), ?_⟩
    rw [he]
    change b • _ = (b * (r (c t) : ℂ)⁻¹) • vacuaForm hN k _ ((r (c t) : ℂ) • _)
    rw [map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (r (c t)).ne_zero, mul_one]
    rfl
  · rintro ⟨Ψ, ⟨S, s, hs, hS, rfl⟩, hb⟩
    refine ⟨_, ⟨S, s, hs, hS, rfl⟩, fun t => ?_⟩
    obtain ⟨b, hb0, he⟩ := hb t
    refine ⟨b * (r (c t) : ℂ), mul_ne_zero hb0 (r (c t)).ne_zero, ?_⟩
    rw [he]
    change b • vacuaForm hN k _ ((r (c t) : ℂ) • _) = (b * (r (c t) : ℂ)) • _
    rw [map_smul, smul_smul]
    rfl

/-- Two curves with continuous values at each vector that are proportional at every time but one
are proportional at that time as well. -/
theorem mul_eq_mul_of_continuous {M : Type*} [AddCommGroup M] [Module ℂ M]
    {Φ Ψ : ℝ → Module.Dual ℂ M} (hΦ : ∀ v, Continuous fun t => Φ t v)
    (hΨ : ∀ v, Continuous fun t => Ψ t v) (h : ∀ t, t ≠ 0 → ∃ b : ℂ, Φ t = b • Ψ t) (v w : M) :
    Φ 0 v * Ψ 0 w = Φ 0 w * Ψ 0 v := by
  have he : (fun t => Φ t v * Ψ t w) = fun t => Φ t w * Ψ t v :=
    Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ((hΦ v).mul (hΨ w)) ((hΦ w).mul (hΨ v))
      fun t ht => by
        obtain ⟨b, hb⟩ := h t ht
        simp only [hb, LinearMap.smul_apply, smul_eq_mul]
        ring
  exact congrFun he 0

/-- Changing the identification at one point of a path by a map that moves the line of a
covariantly constant section loses the comparison. -/
theorem not_carries_of_changed_fibre (h : CarriesHitchinToWZW Q hN k u hu e)
    {e' : FibreIsomorphisms Q hN k} {S : Marking g → BundleFunction Q}
    {s : ∀ h hh, Q.verlindeFibre k h hh} (hs : ∀ h hh, (s h hh).1 = S h)
    (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S)
    {c : ℝ → Marking g} (hc : IsSmoothMarkingCurve c)
    (hoff : ∀ t, t ≠ 0 → e' (c t) (hc.1 t) (s _ (hc.1 t)) = e (c t) (hc.1 t) (s _ (hc.1 t)))
    (hat : ∀ b : ℂ, e' (c 0) (hc.1 0) (s _ (hc.1 0)) ≠ b • e (c 0) (hc.1 0) (s _ (hc.1 0))) :
    ¬ CarriesHitchinToWZW Q hN k u hu e' := by
  intro h'
  obtain ⟨a, ha, hA⟩ := (h c hc _).2
    ⟨_, ⟨S, s, hs, hS, rfl⟩, fun _ => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩
  obtain ⟨a', ha', hA'⟩ := (h' c hc _).2
    ⟨_, ⟨S, s, hs, hS, rfl⟩, fun _ => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩
  have hcont : ∀ {Φ}, IsWZWHorizontal hN k (fun t => mirrorMarking (c t)) Φ →
      ∀ v, Continuous fun t => Φ t v := fun {Φ} hΦ v =>
    continuous_iff_continuousAt.2 fun t => by
      obtain ⟨x, ℓ, hx, hℓ⟩ := (hΦ.2 t).1
      obtain ⟨α, hα⟩ := (hΦ.2 t).2 x ℓ hx hℓ
      exact (hα v).continuousAt
  set X := vacuaForm hN k (mirrorMarking (c 0)) (e (c 0) (hc.1 0) (s _ (hc.1 0)))
  set Y := vacuaForm hN k (mirrorMarking (c 0)) (e' (c 0) (hc.1 0) (s _ (hc.1 0)))
  have key := fun v w => mul_eq_mul_of_continuous (hcont hA') (hcont hA)
    (fun t ht => ⟨a' t / a t, by simp [hoff t ht, smul_smul, ha t]⟩) v w
  obtain ⟨w, hw⟩ : ∃ w, X w ≠ 0 := by
    by_contra hX
    push Not at hX
    exact (hA.1 0).2 (by
      change a 0 • X = 0
      rw [LinearMap.ext hX (g := 0), smul_zero])
  refine hat (Y w / X w) (Subtype.ext ?_)
  change Y = (Y w / X w) • X
  ext v
  have := key v w
  simp only [LinearMap.smul_apply, smul_eq_mul] at this
  have h2 : Y v * X w = Y w * X v :=
    mul_left_cancel₀ (mul_ne_zero (ha' 0) (ha 0)) (by linear_combination this)
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h2

/-- Near every time the vacua of the conjugate curves of a path have a frame that the WZW connection
moves by one number. -/
theorem exists_isFrameAt (hg : 2 ≤ g) {c : ℝ → Marking g}
    (hc : IsSmoothMarkingCurve c) (t₀ : ℝ) :
    ∃ (d : ℕ) (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN k)),
      ∀ᶠ t in nhds t₀, LaszloRoute.IsFrameAt hN k (fun t => mirrorMarking (c t)) F t := by
  obtain ⟨U, d, F, ht, hF⟩ := LaszloRoute.exists_isVacuumFrame hg hN k (c := c)
    (t₀ := t₀) (.of_forall hc.1) (.of_forall fun t x i j => (hc.2 x i j).contDiffAt)
  exact ⟨d, F, (hF.isOpen.eventually_mem ht).mono fun t ht => hF.isFrameAt ht⟩

/-- **The isomorphism brings flatness**: through every vector passes a flat section of Hitchin's
connection. -/
theorem hasFlatSections_of_carries (h : CarriesHitchinToWZW Q hN k u hu e) :
    Q.HasFlatSections k u hu.toIsHitchinOperator := fun x hx s hs hs0 => by
  have hc : IsSmoothMarkingCurve fun _ : ℝ => x := ⟨fun _ => hx, fun _ _ _ => contDiff_const⟩
  obtain ⟨P, hP₀, hP⟩ :=
    FurtherNotions.exists_parallelTransport_mirrorMarking Q.two_le_genus hN k hc 0
  have hφ : e x hx ⟨s, hs⟩ ≠ 0 := fun h0 =>
    hs0 (congrArg Subtype.val ((e x hx).map_eq_zero_iff.1 h0))
  obtain ⟨S, s', hs', hS, hb⟩ := exists_section_of_horizontal h hc ((hP _).2
    ⟨_, 1, hφ, differentiable_const 1, fun _ => one_ne_zero, fun _ => rfl⟩)
  obtain ⟨b, hb0, hb⟩ := hb 0
  refine ⟨b • S, LaszloTransport.isCovariantConstant_smul hS hb0, ?_⟩
  have h1 : vacuaForm hN k _ (e x hx ⟨s, hs⟩) = b • vacuaForm hN k _ (e x hx (s' x hx)) := by
    simpa [hP₀] using hb
  have h2 : e x hx ⟨s, hs⟩ = e x hx (b • s' x hx) := Subtype.ext (by rw [map_smul]; exact h1)
  rw [Pi.smul_apply, ← hs' x hx]
  exact (congrArg Subtype.val ((e x hx).injective h2)).symm

/-- **Parallel transport is carried to parallel transport**: `e` carries the one connection to the
other exactly when Hitchin's has a flat section through every vector and, along every path, `e`
takes the values of the flat sections to vacua which the parallel transport `P` of the WZW
connection moves into each other, up to numbers. -/
theorem carriesHitchinToWZW_iff :
    CarriesHitchinToWZW Q hN k u hu e ↔ Q.HasFlatSections k u hu.toIsHitchinOperator ∧
      ∀ (c : ℝ → Marking g) (hc : IsSmoothMarkingCurve c),
        ∃ P : ∀ t, vacua hN k (mirrorMarking (c 0)) ≃ₗ[ℂ] vacua hN k (mirrorMarking (c t)),
          (∀ φ ≠ 0, IsWZWHorizontal hN k (fun t => mirrorMarking (c t))
            fun t => vacuaForm hN k (mirrorMarking (c t)) (P t φ)) ∧
          ∀ (S : Marking g → BundleFunction Q)
            (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S) (t : ℝ), ∃ a : ℂ,
            e (c t) (hc.1 t) ⟨S (c t), (hS.1 _ (hc.1 t)).1⟩ =
              a • P t (e (c 0) (hc.1 0) ⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩) := by
  refine ⟨fun h => ⟨hasFlatSections_of_carries h, fun c hc => ?_⟩, fun ⟨hflat, hP⟩ => ?_⟩
  · obtain ⟨P, hP₀, hP⟩ :=
      FurtherNotions.exists_parallelTransport_mirrorMarking Q.two_le_genus hN k hc 0
    refine ⟨P, fun φ hφ => (hP _).2 ⟨φ, 1, hφ, differentiable_const 1, fun _ => one_ne_zero,
      fun t => (one_smul ℂ _).symm⟩, fun S hS t => ?_⟩
    obtain ⟨a, ha, hA⟩ := (h c hc _).2 ⟨_, ⟨S, fun h hh => ⟨S h, (hS.1 h hh).1⟩, fun _ _ => rfl,
      hS, rfl⟩, fun _ => ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩⟩
    obtain ⟨φ, b, hφ, -, hb, hΦ⟩ := (hP _).1 hA
    have h1 : ∀ t, a t • e (c t) (hc.1 t) ⟨S (c t), (hS.1 _ (hc.1 t)).1⟩ = b t • P t φ :=
      fun t => Subtype.ext (hΦ t)
    have h0 : φ = ((b 0)⁻¹ * a 0) • e (c 0) (hc.1 0) ⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩ := by
      rw [mul_smul, h1, hP₀, LinearEquiv.refl_apply, inv_smul_smul₀ (hb 0)]
    refine ⟨(a t)⁻¹ * (b t * ((b 0)⁻¹ * a 0)), ?_⟩
    rw [mul_smul, mul_smul, ← map_smul, ← h0, ← h1, inv_smul_smul₀ (ha t)]
  · refine LaszloRoute.carriesHitchinToWZW_of (fun _ hc => exists_isFrameAt Q.two_le_genus hc)
      (fun S s hs hS c hc t₀ => ?_) fun x hx v hv => ?_
    · obtain ⟨P, hP, hPS⟩ := hP c hc
      choose a ha using hPS S hS
      obtain rfl : s = fun h hh => ⟨S h, (hS.1 h hh).1⟩ :=
        funext fun h => funext fun hh => Subtype.ext (hs h hh)
      have hne : ∀ t, e (c t) (hc.1 t) ⟨S (c t), (hS.1 _ (hc.1 t)).1⟩ ≠ 0 := fun t h0 =>
        (hS.1 _ (hc.1 t)).2 (congrArg Subtype.val ((e _ _).map_eq_zero_iff.1 h0))
      refine ⟨fun t => (a t)⁻¹, .of_forall fun t => ?_⟩
      convert LaszloRoute.isWZWHorizontal_iff.1 (hP _ (hne 0)) t using 2 with τ
      rw [ha, map_smul, inv_smul_smul₀ fun h0 => hne τ (by rw [ha, h0, zero_smul])]
    · obtain ⟨S, hS, hSx⟩ := hflat x hx v.1 v.2 fun h0 => hv (Subtype.ext h0)
      exact ⟨S, fun h hh => ⟨S h, (hS.1 h hh).1⟩, fun _ _ => rfl, hS, Subtype.ext hSx⟩

/-- Along the path `c` the curve `s` of non-zero sections is horizontal for the connection of the
projectivised bundle with the operators `u`: its covariant derivative is a multiple of itself. -/
def IsHitchinHorizontal (u : OperatorFamily Q) (c : ℝ → Marking g) (s : ℝ → BundleFunction Q) :
    Prop :=
  ∀ t, s t ≠ 0 ∧ ∃ a : ℂ, ∀ p,
    HasDerivAt (fun τ => s τ p) (u (c t) (markingVelocity c t) (s t) p + a * s t p) t

/-- **Horizontal curves are carried to horizontal curves**, and no others, where a curve of lines
is horizontal when a multiple of the curve of vectors is. -/
theorem isHitchinHorizontal_iff (h : CarriesHitchinToWZW Q hN k u hu e)
    {c : ℝ → Marking g} (hc : IsSmoothMarkingCurve c)
    (s : ∀ t, Q.verlindeFibre k (c t) (hc.1 t)) :
    (∃ b : ℝ → ℂ, (∀ t, b t ≠ 0) ∧ IsHitchinHorizontal u c fun t => b t • (s t).1) ↔
      ∃ b : ℝ → ℂ, (∀ t, b t ≠ 0) ∧ IsWZWHorizontal hN k (fun t => mirrorMarking (c t))
        fun t => b t • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s t)) := by
  constructor
  · rintro ⟨b, hb, hs⟩
    obtain ⟨hflat, hP⟩ := carriesHitchinToWZW_iff.1 h
    obtain ⟨P, hPh, hPS⟩ := hP c hc
    have := FurtherNotions.ThetaIdentification.finiteDimensional_vacua Q.two_le_genus hN k (hc.1 0)
    have : FiniteDimensional ℂ (Q.verlindeFibre k (c 0) (hc.1 0)) :=
      (e (c 0) (hc.1 0)).symm.finiteDimensional
    let x := Module.finBasis ℂ (Q.verlindeFibre k (c 0) (hc.1 0))
    let L (t : ℝ) : Q.verlindeFibre k (c 0) (hc.1 0) ≃ₗ[ℂ] Q.verlindeFibre k (c t) (hc.1 t) :=
      (e (c 0) (hc.1 0)).trans ((P t).trans (e (c t) (hc.1 t)).symm)
    have hL {S : _} (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S) (t : ℝ) :
        ∃ a : ℂ, a ≠ 0 ∧ S (c t) = a • (L t ⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩).1 := by
      obtain ⟨a, ha⟩ := hPS S hS t
      have h1 : (⟨S (c t), (hS.1 _ (hc.1 t)).1⟩ : Q.verlindeFibre k (c t) (hc.1 t)) =
          a • L t ⟨S (c 0), (hS.1 _ (hc.1 0)).1⟩ := (e (c t) (hc.1 t)).injective (by
        simp [ha, L])
      have h2 := congrArg Subtype.val h1
      exact ⟨a, fun h0 => (hS.1 _ (hc.1 t)).2 (by simpa [h0] using h2), h2⟩
    have hx₀ (i) : (x i).1 ≠ 0 := fun h0 => x.ne_zero i (Subtype.ext h0)
    choose S hS hS₀ using fun i => hflat (c 0) (hc.1 0) (x i).1 (x i).2 (hx₀ i)
    have hx : (∑ i, x i).1 ≠ 0 := fun h0 => by
      have h1 : ∑ i, (1 : ℂ) • x i = 0 := by simpa using Subtype.ext h0
      have : IsEmpty (Fin (Module.finrank ℂ (Q.verlindeFibre k (c 0) (hc.1 0)))) :=
        ⟨fun i => one_ne_zero (Fintype.linearIndependent_iff.1 x.linearIndependent _ h1 i)⟩
      have h2 := x.sum_repr (b 0 • s 0)
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h2
      exact (hs 0).1 (congrArg Subtype.val h2.symm)
    obtain ⟨G, hG, hG₀⟩ := hflat (c 0) (hc.1 0) (∑ i, x i).1 (∑ i, x i).2 hx
    choose σ hσ₀ hσ using fun i t => hL (hS i) t
    choose γ hγ₀ hγ using hL hG
    simp only [hS₀, hG₀] at hσ hγ
    let v (t : ℝ) := (L t).symm (b t • s t)
    have hS₁ (t : ℝ) : LinearIndependent ℂ fun i => S i (c t) := by
      simp only [hσ]
      exact (x.linearIndependent.map' ((Submodule.subtype _).comp (L t).toLinearMap)
        (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp (L t).injective))).units_smul
        fun i => Units.mk0 (σ i t) (hσ₀ i t)
    have hz (t : ℝ) : b t • (s t).1 = ∑ i, (x.repr (v t) i / σ i t) • S i (c t) := by
      have h1 : b t • s t = ∑ i, x.repr (v t) i • L t (x i) := by
        simp only [← map_smul, ← map_sum, x.sum_repr, v, LinearEquiv.apply_symm_apply]
      have h2 := congrArg Subtype.val h1
      simp only [Submodule.coe_smul, Submodule.coe_sum] at h2
      simp only [h2, hσ, smul_smul, div_mul_cancel₀ _ (hσ₀ _ t)]
    have hw (t : ℝ) : G (c t) = ∑ i, (γ t / σ i t) • S i (c t) := by
      have h1 : (L t (∑ i, x i)).1 = ∑ i, (L t (x i)).1 := by rw [map_sum, Submodule.coe_sum]
      simp only [hσ, smul_smul, div_mul_cancel₀ _ (hσ₀ _ t), ← Finset.smul_sum]
      exact (hγ t).trans (congrArg (γ t • ·) h1)
    choose r hr using FurtherNotions.exists_div_eq_mul_div (F := fun i t => S i (c t))
      (φ := fun t => b t • (s t).1) (G := fun t => G (c t))
      (A := fun t => u (c t) (markingVelocity c t)) (z := fun t i => x.repr (v t) i / σ i t)
      (w := fun t i => γ t / σ i t) hS₁ (fun i t => (hS i).2.2 c hc t)
      (fun t => (hs t).2) (fun t => hG.2.2 c hc t) hz hw
      (fun t => (hs t).1) (fun t i => div_ne_zero (hγ₀ t) (hσ₀ i t))
    have h1 (t : ℝ) : v t = (r t * γ t / γ 0) • v 0 := x.repr.injective (Finsupp.ext fun i => by
      have h2 := hr t i
      rw [div_div_div_cancel_right₀ (hσ₀ i t), div_div_div_cancel_right₀ (hσ₀ i 0),
        div_eq_iff (hγ₀ t)] at h2
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, h2]
      ring)
    have hv (t : ℝ) : v t ≠ 0 := fun h0 =>
      (hs t).1 (congrArg Subtype.val ((L t).symm.map_eq_zero_iff.1 h0))
    have hr₀ (t : ℝ) : r t * γ t / γ 0 ≠ 0 := fun h0 => hv t (by rw [h1, h0, zero_smul])
    refine ⟨fun t => (r t * γ t / γ 0)⁻¹ * b t, fun t => mul_ne_zero (inv_ne_zero (hr₀ t)) (hb t),
      ?_⟩
    convert hPh (e (c 0) (hc.1 0) (v 0)) ((e (c 0) (hc.1 0)).map_ne_zero_iff.2 (hv 0))
      using 2 with t
    have h2 : b t • e (c t) (hc.1 t) (s t) = P t (e (c 0) (hc.1 0) (v t)) := by simp [v, L]
    rw [mul_smul, ← map_smul, h2, h1, map_smul, map_smul, map_smul, inv_smul_smul₀ (hr₀ t)]
  · rintro ⟨b, hb, hs⟩
    obtain ⟨S, s', hs', hS, hβ⟩ := exists_section_of_horizontal h hc hs
    choose β hβ₀ hβ using hβ
    have h1 (t : ℝ) : (b t * (β t)⁻¹) • (s t).1 = S (c t) := by
      have h2 : b t • s t = β t • s' (c t) (hc.1 t) := (e (c t) (hc.1 t)).injective
        (Subtype.ext (by rw [map_smul, map_smul]; exact hβ t))
      rw [mul_comm, mul_smul, ← hs' _ (hc.1 t), inv_smul_eq_iff₀ (hβ₀ t)]
      exact congrArg Subtype.val h2
    exact ⟨fun t => b t * (β t)⁻¹, fun t => mul_ne_zero (hb t) (inv_ne_zero (hβ₀ t)), fun t => by
      simp only [h1]
      exact ⟨(hS.1 _ (hc.1 t)).2, by simpa only [← h1] using hS.2.2 c hc t⟩⟩

/-- **Uniqueness**: two isomorphisms that agree up to a number at one time of a path do so at all
times. -/
theorem exists_smul_of_carries
    {e' : FibreIsomorphisms Q hN k}
    (h : CarriesHitchinToWZW Q hN k u hu e) (h' : CarriesHitchinToWZW Q hN k u hu e')
    {c : ℝ → Marking g} (hc : IsSmoothMarkingCurve c) {t₀ : ℝ}
    (h₀ : ∃ b : ℂ, ∀ s, e' (c t₀) (hc.1 t₀) s = b • e (c t₀) (hc.1 t₀) s) (t : ℝ) :
    ∃ b : ℂ, ∀ s, e' (c t) (hc.1 t) s = b • e (c t) (hc.1 t) s := by
  obtain ⟨b₀, hb₀⟩ := h₀
  obtain ⟨b, hb⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := ((e' (c t) (hc.1 t)).trans (e (c t) (hc.1 t)).symm).toLinearMap) fun v hv => by
      obtain ⟨S, hS, hSv⟩ := hasFlatSections_of_carries h _ (hc.1 t) v.1 v.2
        fun h0 => hv.ne_zero 0 (Subtype.ext h0)
      let s : ∀ h hh, Q.verlindeFibre k h hh := fun h hh => ⟨S h, (hS.1 h hh).1⟩
      obtain rfl : s _ (hc.1 t) = v := Subtype.ext hSv
      obtain ⟨a, hA⟩ := carriesToWZWFlatSection_of_carries h (s := s) (fun _ _ => rfl) hS c hc
      obtain ⟨a', hA'⟩ := carriesToWZWFlatSection_of_carries h' (s := s) (fun _ _ => rfl) hS c hc
      have ha : a t₀ ≠ 0 := fun h0 => (hA.1 t₀).2 (by simp [h0])
      have ha' : a' t ≠ 0 := fun h0 => (hA'.1 t).2 (by simp [h0])
      obtain ⟨b, -, hb⟩ := LaszloRoute.exists_eq_smul (exists_isFrameAt Q.two_le_genus hc) hA' hA
        (t₀ := t₀) ⟨a' t₀ * b₀ * (a t₀)⁻¹, by
          rw [hb₀, map_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ ha]⟩ t
      have h1 : e' (c t) (hc.1 t) (s _ (hc.1 t)) =
          ((a' t)⁻¹ * (b * a t)) • e (c t) (hc.1 t) (s _ (hc.1 t)) := Subtype.ext (by
        change vacuaForm hN k _ _ = _ • vacuaForm hN k _ _
        rw [mul_smul, mul_smul, ← hb, inv_smul_smul₀ ha'])
      refine one_ne_zero (α := ℂ) (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hv
        ((a' t)⁻¹ * (b * a t)) (-1) ?_).2)
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, h1, map_smul, LinearEquiv.symm_apply_apply,
        neg_one_smul, add_neg_cancel]
  refine ⟨b, fun s => ?_⟩
  have h1 : (e (c t) (hc.1 t)).symm (e' (c t) (hc.1 t) s) = b • s := LinearMap.congr_fun hb s
  rw [← map_smul, ← h1, LinearEquiv.apply_symm_apply]

section Choice

variable {K : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M}

/-- The connection of the vacua on any module `M` of the affine algebra: along the path `c` a curve
of non-zero vacua is horizontal if every operator that differentiates the loops along a field which
moves the curves moves it, up to a number. -/
def IsHorizontalOn
    (ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) (K : ℂ) M)
    (c : ℝ → Marking g) (Ψ : ℝ → Module.Dual ℂ M) : Prop :=
  ∀ t, Ψ t ≠ 0 ∧
    (∀ (x : SpecialLinear.sl (Fin N) ℂ) (f : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (v : M),
      IsRegularOffOrbit (c t) f → ℓ.IsExpansionAtZero (fun s => f (Complex.I + s)) →
        Ψ t (ρ.toLieHom (AffineLaurent.loop _ _ (ℓ ⊗ₜ x)) v) = 0) ∧
    (∃ (w : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t w ∧
      ℓ.IsExpansionAtZero fun s => w (Complex.I + s)) ∧
    ∀ (w : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (D : Module.End ℂ M), IsVectorFieldLift c t w →
      ℓ.IsExpansionAtZero (fun s => w (Complex.I + s)) → DifferentiatesLoops K ρ ℓ D →
        ∃ a : ℂ, ∀ v, HasDerivAt (fun τ => Ψ τ v) (Ψ t (D v) + a * Ψ t v) t

/-- On a module isomorphic to the chosen one the horizontal curves are those of the WZW
connection. -/
theorem isHorizontalOn_iff {f : vacuumModule hN K ≃ₗ[ℂ] M}
    (hf : ∀ z v, f ((vacuumRep hN K).toLieHom z v) = ρ.toLieHom z (f v))
    (c : ℝ → Marking g) (Ψ : ℝ → Module.Dual ℂ M) :
    IsHorizontalOn ρ c Ψ ↔ IsWZWHorizontal hN K c fun t => f.dualMap (Ψ t) := by
  have hf' (z v) : (vacuumRep hN K).toLieHom z (f.symm v) = f.symm (ρ.toLieHom z v) :=
    f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])
  constructor
  · intro h
    refine ⟨fun t => ⟨?_, fun h0 => (h t).1 (f.dualMap.map_eq_zero_iff.1 h0)⟩,
      fun t => ⟨(h t).2.2.1, fun w ℓ hw hℓ => ?_⟩⟩
    · have h1 : vacuumRelations hN K (c t) ≤ LinearMap.ker (f.dualMap (Ψ t)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨x, F, ℓ, v, hF, hℓ, rfl⟩
        exact (congrArg (Ψ t) (hf _ v)).trans ((h t).2.1 x F ℓ (f v) hF hℓ)
      exact (Submodule.mem_dualAnnihilator _).2 fun w hw => h1 hw
    · obtain ⟨a, ha⟩ := (h t).2.2.2 w ℓ (f.conj (vectorFieldOperator hN K ℓ)) hw hℓ fun F x =>
        LinearMap.ext fun v => by
          simpa [hf, hf'] using congrArg f
            (LinearMap.congr_fun (VacuaSanity.vectorFieldOperator_loop hN K ℓ F x) (f.symm v))
      exact ⟨a, fun v => by simpa using ha (f v)⟩
  · intro h t
    refine ⟨fun h0 => (h.1 t).2 (by simp [h0]), fun x F ℓ v hF hℓ => ?_, (h.2 t).1,
      fun w ℓ D hw hℓ hD => ?_⟩
    · simpa [hf] using (Submodule.mem_dualAnnihilator _).1 (h.1 t).1 _
        (Submodule.subset_span ⟨x, F, ℓ, f.symm v, hF, hℓ, rfl⟩)
    · obtain ⟨b, hb⟩ := VacuaSanity.exists_eq_vectorFieldOperator_add hN K (ℓ := ℓ)
        (D := f.symm.conj D) fun F x => LinearMap.ext fun v => by
          simpa [hf, ← hf'] using congrArg f.symm (LinearMap.congr_fun (hD F x) (f v))
      obtain ⟨a, ha⟩ := (h.2 t).2 w ℓ hw hℓ
      refine ⟨a - b, fun v => ?_⟩
      have h1 : D v = f (vectorFieldOperator hN K ℓ (f.symm v)) + b • v := by
        simpa using congrArg f (LinearMap.congr_fun hb (f.symm v))
      have h2 := ha (f.symm v)
      simp only [LinearEquiv.dualMap_apply, f.apply_symm_apply] at h2
      refine h2.congr_deriv ?_
      rw [h1, map_add, map_smul, smul_eq_mul]
      ring

/-- The horizontal curves of lines do not depend on the coordinates in the fibres. -/
theorem hasHorizontalLines_iff_of_equiv {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (F : V' ≃ₗ[ℂ] V) {horizontal images : (ℝ → V) → Prop} :
    HasHorizontalLines horizontal images ↔
      HasHorizontalLines (fun Ψ => horizontal fun t => F (Ψ t)) fun Ψ =>
        images fun t => F (Ψ t) := by
  refine ⟨fun h Φ => ?_, fun h Φ => ?_⟩
  · simp only [map_smul]
    refine (h _).trans ⟨fun ⟨Ψ, hΨ, hb⟩ => ⟨fun t => F.symm (Ψ t), by simpa using hΨ, fun t =>
      (hb t).imp fun b hb => ⟨hb.1, F.injective (by simp [hb.2])⟩⟩, fun ⟨Ψ, hΨ, hb⟩ =>
        ⟨_, hΨ, fun t => (hb t).imp fun b hb => ⟨hb.1, by simp [hb.2]⟩⟩⟩
  · have h1 := h fun t => F.symm (Φ t)
    simp only [map_smul, F.apply_symm_apply] at h1
    exact h1.trans ⟨fun ⟨Ψ, hΨ, hb⟩ => ⟨_, hΨ, fun t =>
      (hb t).imp fun b hb => ⟨hb.1, F.symm.injective (by simp [hb.2])⟩⟩, fun ⟨Ψ, hΨ, hb⟩ =>
        ⟨fun t => F.symm (Ψ t), by simpa using hΨ, fun t =>
          (hb t).imp fun b hb => ⟨hb.1, by simp [hb.2]⟩⟩⟩

/-- **The choice of the module is harmless**: every integrable module `M` of weight zero is the
chosen one by an equivariant map `f`, and isomorphisms of the fibres carry Hitchin's connection to
the WZW connection exactly when they have this property for `M`, the vacua being read on `M`. -/
theorem exists_linearEquiv_carriesHitchinToWZW_iff
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
      ((k : ℕ) : ℂ) M} {v : M} (hM : IsIntegrableHighestWeight N k 0 ρ v) :
    ∃ f : vacuumModule hN k ≃ₗ[ℂ] M,
      (∀ z v, f ((vacuumRep hN k).toLieHom z v) = ρ.toLieHom z (f v)) ∧
      ∀ e : FibreIsomorphisms Q hN k, CarriesHitchinToWZW Q hN k u hu e ↔
        ∀ (c : ℝ → Marking g) (hc : IsSmoothMarkingCurve c),
          HasHorizontalLines (IsHorizontalOn ρ fun t => mirrorMarking (c t)) fun Ψ =>
            ∃ (S : Marking g → BundleFunction Q)
              (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S), ∀ t, f.dualMap (Ψ t) =
                vacuaForm hN k _ (e (c t) (hc.1 t) ⟨S (c t), (hS.1 _ (hc.1 t)).1⟩) := by
  obtain ⟨f, hf, -⟩ := SlVacuaSanity.exists_linearEquiv_slRep hN (vacuumWeight hN k) hM
  refine ⟨f, hf, fun e => forall_congr' fun c => forall_congr' fun hc => ?_⟩
  rw [hasHorizontalLines_iff_of_equiv f.dualMap]
  refine iff_of_eq (congrArg₂ HasHorizontalLines
    (funext fun Ψ => propext (isHorizontalOn_iff hf _ Ψ).symm)
    (funext fun Ψ => propext ⟨fun ⟨S, s, hs, hS, h⟩ => ⟨S, hS, fun t => ?_⟩, fun ⟨S, hS, h⟩ =>
      ⟨S, fun h hh => ⟨S h, (hS.1 h hh).1⟩, fun _ _ => rfl, hS, funext h⟩⟩))
  obtain rfl : s = fun h hh => ⟨S h, (hS.1 h hh).1⟩ :=
    funext fun h => funext fun hh => Subtype.ext (hs h hh)
  exact congrFun h t

end Choice

/-- In genus two some smooth path of markings does not rest: it conjugates a marking by the
translations. -/
theorem exists_isSmoothMarkingCurve_ne :
    ∃ c : ℝ → Marking 2, IsSmoothMarkingCurve c ∧ c 1 ≠ c 0 := by
  refine ⟨fun t => (MulAut.conj (translation t)).toMonoidHom.comp Hexagon.extensionRep,
    ⟨fun t => (FurtherTheory.Faithful.Marking.sameMarkedStructure_conj
      FurtherNotions.ThetaIdentification.isTeichmullerPoint_extensionRep _).2.1, fun x i j => ?_⟩,
    fun h => ?_⟩
  · change ContDiff ℝ ∞ fun t =>
      (translation t * markedGenerator Hexagon.extensionRep x * (translation t)⁻¹).1 i j
    simp only [translation_conj_apply]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · have h1 := congrArg (fun f => (markedGenerator f (0, 0)).1 0 0) h
    change (translation 1 * markedGenerator Hexagon.extensionRep (0, 0) * _⁻¹).1 0 0 =
      (translation 0 * markedGenerator Hexagon.extensionRep (0, 0) * _⁻¹).1 0 0 at h1
    rw [translation_conj_apply, translation_conj_apply] at h1
    simp [markedGenerator, Hexagon.extensionRep_of, Hexagon.genMatrix] at h1

/-- **A non-example**: in rank and genus two, whatever the level, some family of isomorphisms of
the fibres does not carry Hitchin's connection to the WZW connection. -/
theorem exists_not_carriesHitchinToWZW {Q : QuantumModuli 2 2 0} {k : ℕ+} {u : OperatorFamily Q}
    (hu : Q.IsProjectiveHitchinConnection k u) :
    ∃ e, ¬ CarriesHitchinToWZW Q le_rfl k u hu e := by
  classical
  by_contra! H
  let e h hh := (FurtherNotions.ThetaIdentification.exists_forall_iff Q le_rfl k (h := h) hh).choose
  obtain ⟨c, hc, hne⟩ := exists_isSmoothMarkingCurve_ne
  obtain ⟨T, -, hT⟩ := FurtherNotions.ThetaIdentification.exists_linearEquiv_ne_smul
    (FurtherNotions.ThetaIdentification.two_le_finrank_verlindeFibre Q k (hc.1 0)) 0
  obtain ⟨b, hb⟩ := exists_smul_of_carries (H e)
    (H (Function.update e (c 0) fun hh => T.trans (e (c 0) hh))) hc (t₀ := 1)
    ⟨1, fun s => by rw [Function.update_of_ne hne, one_smul]⟩ 0
  obtain ⟨s, hs⟩ := hT b
  refine hs ((e (c 0) (hc.1 0)).injective ?_)
  rw [map_smul, ← hb, Function.update_self]
  rfl

/-- **Scalings are harmless**: the constant curves in `ℂ²` give the horizontal lines of the trivial
connection, however their vectors are scaled, and an isomorphism of projective bundles with
connection stays one after scaling it in every fibre. -/
theorem hasHorizontalLines_constant_and_carries_smul :
    HasHorizontalLines isConstantCurve isConstantCurve ∧
      ∀ {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+} {u : OperatorFamily Q}
        {hu : Q.IsProjectiveHitchinConnection k u} {e : FibreIsomorphisms Q hN k},
        CarriesHitchinToWZW Q hN k u hu e → ∀ r : Marking g → ℂˣ,
          CarriesHitchinToWZW Q hN k u hu fun x hx =>
            (e x hx).trans (LinearEquiv.smulOfUnit (r x)) :=
  ⟨hasHorizontalLines_constant, fun h r => carriesHitchinToWZW_smul h r⟩

/-- **No horizontal line is missing**: the lines of one axis of `ℂ²` are not all horizontal lines of
the trivial connection, and an isomorphism of projective bundles with connection has every
horizontal curve of vacua, up to numbers, as the image of a covariantly constant section. -/
theorem not_hasHorizontalLines_axis_and_exists_section :
    ¬ HasHorizontalLines isConstantCurve isAxisCurve ∧
      ∀ {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+} {u : OperatorFamily Q}
        {hu : Q.IsProjectiveHitchinConnection k u} {e : FibreIsomorphisms Q hN k},
        CarriesHitchinToWZW Q hN k u hu e → ∀ {c : ℝ → Marking g} (hc : IsSmoothMarkingCurve c)
          {Φ : ℝ → Module.Dual ℂ (vacuumModule hN k)},
          IsWZWHorizontal hN k (fun t => mirrorMarking (c t)) Φ →
            ∃ (S : Marking g → BundleFunction Q) (s : ∀ h hh, Q.verlindeFibre k h hh),
              (∀ h hh, (s h hh).1 = S h) ∧
              Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧
              ∀ t, ∃ b : ℂ, b ≠ 0 ∧ Φ t = b •
                vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t))) :=
  ⟨not_hasHorizontalLines_axis, fun h _ hc _ hΦ => exists_section_of_horizontal h hc hΦ⟩

end QuantisationTheory.Laszlo.Sanity

end
