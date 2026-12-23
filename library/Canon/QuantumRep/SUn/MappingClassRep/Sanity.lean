/-
Tests for the quantum SU(n) representations and asymptotic faithfulness.
-/
import Canon.Lemmas.SharedLemmasB.ForgottenPoint
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Action
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherNotions.HexagonFamily.ScalarForm
import Canon.Lemmas.FurtherNotions.ParallelLines
import Canon.Lemmas.QuantisationTheory.ClosedSurfaceKernel
import Canon.Lemmas.QuantisationTheory.FlatLines
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.FlatSections
import Canon.Lemmas.FurtherProofs.LaszloTransport.ProjectiveSections
import Canon.Lemmas.Surface.PunctureOrientation
import Canon.Lemmas.Surface.PunctureTorusMarking
import Canon.Lemmas.Surface.PunctureTorusSign
import Canon.QuantumRep.SUn.MappingClassRep
import Canon.QuantumRep.SUn.MappingClassRep.Witnesses.RankOne
import Canon.QuantumRep.SUn.Representation.Sanity
import Canon.Surface.Hyperelliptic.Sanity
import Canon.Surface.PuncturedExtension.Sanity
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Center
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Push
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.QuantisationTheory.ModuliPush.Moves

/-!
# Tests for `QuantumRep.SUn.QuantumModuli.IsQuantumRepresentation` and asymptotic faithfulness

Where translations keep families flat exactly one homomorphism is the representation.  It is
multiplicative through translations, it keeps cross ratios of lines, and its kernel consists of the
classes whose translations fix every flat line.  Where the mapping class group of the closed surface
has a quantum representation, that of the classes fixing `p` is its composite with forgetting `p`,
so that the pushes of `p` fix every flat line; for `d = 0` it has one.  For every `d` exactly one
homomorphism of that group acts as the classes fixing `p` do, up to the pushes of `p`, and these
homomorphisms decide asymptotic faithfulness: their kernels have to meet in the identity.

For representations of the mapping class group of the closed surface asymptotic faithfulness says
that their kernels meet in the identity, and where these exist the classes fixing `p` give the same
property; in general it says so of the kernels read on the closed surface.  One level that keeps the
classes apart is enough, the level may depend on the class, and a class is not detected when one
class over it is in all kernels.

Proportional families are one flat section, whose values at a point are the non-zero vectors of one
line, and each line of a fibre is that of one flat section; complex conjugation of lines is not
projectively linear.  Markings that preserve the orientation exist, whatever the coordinates about
the puncture, and composing one with a reversal of the standard extension gives one that does not;
on the flat torus they are exactly those for which the curves of `a₁` and `b₁` cross with sign `+1`.
On the standard surface, where the Verlinde fibre is more than a line, some homomorphism fails to be
the representation.  For `n = 1` the trivial action on the one flat line is the quantum
representation, so in genus two the hyperelliptic involution makes asymptotic faithfulness fail for
the model built on the circle; for `(g, n, d) = (2, 2, 0)` it makes it fail for every model.
-/

noncomputable section

namespace QuantumRep.SUn.MappingClassRep.Sanity

open AdditionalLemmas FlatConnection FurtherNotions.ClosedSurface
open scoped Manifold ContDiff MatrixGroups

/-- The functions on the part of the bundle over the irreducible classes, among them the sections
of the powers of the line bundle. -/
abbrev BundleFunction {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ

/-- The families of operators on these functions, one for every marking and velocity of markings:
Hitchin's connection has one. -/
abbrev OperatorFamily {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) : Type :=
  (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    BundleFunction Q →ₗ[ℂ] BundleFunction Q

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {u : OperatorFamily Q}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {hu : Q.IsProjectiveHitchinConnection k u}

/-- Families that differ by a non-zero constant are one flat section of the projectivised
bundle. -/
theorem mk_eq_mk_of_smul
    (T T' : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T}) (a : ℂ)
    (h : T'.1 = fun τ => a • T.1 τ) :
    (Quotient.mk _ T : Q.FlatProjectiveSection k u hu) = Quotient.mk _ T' :=
  Quotient.sound fun τ _ => ⟨a, congrFun h τ⟩

/-- Two flat sections are equal exactly when their lines agree at every point. -/
theorem mk_eq_mk_iff (T T' : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T}) :
    (Quotient.mk _ T : Q.FlatProjectiveSection k u hu) = Quotient.mk _ T' ↔
      ∀ h, IsTeichmullerPoint h → ∃ a : ℂ, T'.1 h = a • T.1 h :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- Every representative gives a value of its section at every point. -/
theorem isValueAt_mk (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (T : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T}) :
    Q.IsValueAt k u hu h (Quotient.mk _ T) (T.1 h) :=
  ⟨T, rfl, rfl⟩

/-- A value of a flat section at a point of Teichmüller space is a non-zero holomorphic section,
and any two values there span one line. -/
theorem isValueAt_line {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {x : Q.FlatProjectiveSection k u hu}
    {v w : BundleFunction Q} (hv : Q.IsValueAt k u hu h x v) (hw : Q.IsValueAt k u hu h x w) :
    v ∈ Q.verlindeFibre k h hh ∧ v ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ w = a • v := by
  obtain ⟨T, rfl, rfl⟩ := hv
  obtain ⟨T', e, rfl⟩ := hw
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff (hu := hu) T T').1 e.symm h hh
  exact ⟨(T.2.1 h hh).1, (T.2.1 h hh).2, a,
    fun h0 => (T'.2.1 h hh).2 (by rw [ha, h0, zero_smul]), ha⟩

/-- A section is determined by its values: two that share one at every point are equal. -/
theorem eq_of_forall_isValueAt {x y : Q.FlatProjectiveSection k u hu}
    (e : ∀ h, IsTeichmullerPoint h → ∃ v, Q.IsValueAt k u hu h x v ∧ Q.IsValueAt k u hu h y v) :
    x = y := by
  induction x using Quotient.inductionOn with
  | _ T =>
    induction y using Quotient.inductionOn with
    | _ T' =>
      refine (mk_eq_mk_iff (hu := hu) T T').2 fun h hh => ?_
      obtain ⟨v, hv, hv'⟩ := e h hh
      obtain ⟨-, -, a, ha, e₁⟩ := isValueAt_line hh (isValueAt_mk (hu := hu) h T) hv
      obtain ⟨-, -, b, hb, e₂⟩ := isValueAt_line hh hv' (isValueAt_mk (hu := hu) h T')
      exact ⟨b * a, by rw [e₂, e₁, smul_smul]⟩

section Lines

open QuantisationTheory

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {x : Q.FlatProjectiveSection k u hu}
  {v w : BundleFunction Q}

/-- The factor may change from point to point: families with the same lines everywhere are one
flat section. -/
theorem mk_eq_mk_of_pointwise (T T' : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T})
    (f : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ) (e : T'.1 = fun τ => f τ • T.1 τ) :
    (Quotient.mk _ T : Q.FlatProjectiveSection k u hu) = Quotient.mk _ T' :=
  Quotient.sound fun τ _ => ⟨f τ, congrFun e τ⟩

/-- Every non-zero multiple of a value of a flat section is a value of it. -/
theorem isValueAt_smul (hv : Q.IsValueAt k u hu h x v) {a : ℂ} (ha : a ≠ 0) :
    Q.IsValueAt k u hu h x (a • v) := by
  obtain ⟨T, rfl, rfl⟩ := hv
  let T' : {T // Q.IsCovariantConstant k u hu.toIsHitchinOperator T} :=
    ⟨a • T.1, LaszloTransport.isCovariantConstant_smul T.2 ha⟩
  exact ⟨T', (mk_eq_mk_of_smul (hu := hu) T T' a rfl).symm, rfl⟩

/-- The values of a flat section at a point of Teichmüller space are exactly the non-zero vectors
of one line. -/
theorem isValueAt_iff_exists_smul (hh : IsTeichmullerPoint h) (hv : Q.IsValueAt k u hu h x v) :
    Q.IsValueAt k u hu h x w ↔ ∃ a : ℂ, a ≠ 0 ∧ w = a • v :=
  ⟨fun hw => (isValueAt_line hh hv hw).2.2, fun ⟨_, ha, e⟩ => e ▸ isValueAt_smul hv ha⟩

/-- Evaluation speaks of points of Teichmüller space only: at any other marking no function is told
from another, as each is a value of each flat section. -/
theorem isValueAt_of_not_isTeichmullerPoint (hh : ¬ IsTeichmullerPoint h)
    (x : Q.FlatProjectiveSection k u hu) (v : BundleFunction Q) : Q.IsValueAt k u hu h x v := by
  classical
  induction x using Quotient.inductionOn with
  | _ T =>
    have e : ∀ h', IsTeichmullerPoint h' → Function.update T.1 h v h' = T.1 h' := fun h' hh' =>
      Function.update_of_ne (fun e : h' = h => hh (e ▸ hh')) _ _
    have hT : Q.IsCovariantConstant k u hu.toIsHitchinOperator (Function.update T.1 h v) := by
      refine ⟨fun h' hh' => ?_, fun a b ha hb s => ?_, fun c hc t => ?_⟩
      · rw [e h' hh']
        exact T.2.1 h' hh'
      · rw [e a ha, e b hb]
        exact T.2.2.1 a b ha hb s
      · simp only [e _ (hc.1 _)]
        exact T.2.2.2 c hc t
    exact ⟨⟨_, hT⟩, Quotient.sound fun h' hh' => ⟨1, (e h' hh').symm.trans (one_smul ..).symm⟩,
      Function.update_self h v T.1⟩

/-- Where the connection is projectively flat, and flat families that are proportional at `h` are
so everywhere, each line of the fibre over `h` is that of exactly one flat section. -/
theorem existsUnique_isValueAt (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    (hh : IsTeichmullerPoint h)
    (hprop : ∀ T T', Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator T' → (∃ a : ℂ, T' h = a • T h) →
        ∀ h', IsTeichmullerPoint h' → ∃ a : ℂ, T' h' = a • T h')
    (hv : v ∈ Q.verlindeFibre k h hh) (hne : v ≠ 0) :
    ∃! x : Q.FlatProjectiveSection k u hu, Q.IsValueAt k u hu h x v := by
  obtain ⟨x, hx⟩ := FlatLines.exists_isValueAt (hu := hu) hflat hh hv hne
  have hne' : (⟨v, hv⟩ : Q.verlindeFibre k h hh) ≠ 0 := fun e => hne (congrArg Subtype.val e)
  refine ⟨x, hx, fun y hy => (FlatLines.bijective_line hflat hh hprop).1 ?_⟩
  rw [FlatLines.line_eq_of_isValueAt hh hne' hx, FlatLines.line_eq_of_isValueAt hh hne' hy]

/-- A concrete section: on the model of `SU(1)` in genus two, where Teichmüller space has a point,
there is one flat section of the first level, and its values at every point of Teichmüller space
are the non-zero multiples of the conjugate coordinate of the circle. -/
theorem existsUnique_flatProjectiveSection_rankOne :
    (∃ h : SurfaceGroupExtension 2 →* SL(2, ℝ), IsTeichmullerPoint h) ∧
      ∃! x : RankOne.quantumModuli.FlatProjectiveSection 1
          (RankOne.zeroOperator RankOne.quantumModuli)
          (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli 1),
        ∀ h, IsTeichmullerPoint h → ∀ v, RankOne.quantumModuli.IsValueAt 1 _ _ h x v ↔
          ∃ a : ℂ, a ≠ 0 ∧ v = fun r : RankOne.overIrreducible =>
            a * (starRingEnd ℂ) (RankOne.coordinate r) := by
  obtain ⟨hh, ⟨hu⟩⟩ := FlatLines.nonempty_unique_rankOne
  refine ⟨⟨_, hh⟩, hu.default, fun h hh v => ?_, fun y _ => hu.uniq y⟩
  have hne : (fun r : RankOne.overIrreducible => (starRingEnd ℂ) (RankOne.coordinate r)) ≠ 0 :=
    fun e => (map_ne_zero (starRingEnd ℂ)).2 (Circle.coe_ne_zero 1)
      (congrFun e ⟨1, RankOne.mem_overIrreducible 1⟩)
  obtain ⟨x, hx⟩ := FlatLines.exists_isValueAt
    (hu := RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli 1)
    (RankOne.hasFlatSections_zero _ 1) hh (RankOne.conjCoordinate_mem_verlindeFibre _ hh) hne
  rw [hu.uniq x] at hx
  exact isValueAt_iff_exists_smul hh hx

/-- A flat section is determined by its line at one time of a path: where flat sections pass through
every vector and the Verlinde spaces have one finite dimension, two that share a value at one time
share values at all times. -/
theorem isValueAt_path (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hfd : ∀ t, FiniteDimensional ℂ (Q.verlindeFibre k (c t) (hc.1 t))) {N : ℕ}
    (hN : ∀ t, Module.finrank ℂ (Q.verlindeFibre k (c t) (hc.1 t)) = N)
    {x y : Q.FlatProjectiveSection k u hu} {t₀ : ℝ}
    (h₀ : ∃ v, Q.IsValueAt k u hu (c t₀) x v ∧ Q.IsValueAt k u hu (c t₀) y v) (t : ℝ) :
    ∃ v, Q.IsValueAt k u hu (c t) x v ∧ Q.IsValueAt k u hu (c t) y v := by
  obtain ⟨v, ⟨T, rfl, rfl⟩, T', rfl, e⟩ := h₀
  have hpar : ∀ {T}, Q.IsCovariantConstant k u hu.toIsHitchinOperator T →
      FurtherNotions.ParallelLines.IsParallelLine (fun t => Q.verlindeFibre k (c t) (hc.1 t))
        (fun t => u (c t) (markingVelocity c t)) fun t => T (c t) :=
    fun hT => ⟨fun t => hT.1 _ (hc.1 t), hT.2.2 c hc⟩
  obtain ⟨a, ha⟩ := FurtherNotions.ParallelLines.eq_smul (fun t s hs hne =>
    let ⟨T, hT, e⟩ := hflat _ (hc.1 t) s hs hne
    ⟨_, hpar hT, e⟩) hfd hN (hpar T.2) (hpar T'.2) ⟨1, by rw [one_smul, e]⟩ t
  have ha0 : a ≠ 0 := fun h0 => (T'.2.1 _ (hc.1 t)).2 (by rw [ha, h0, zero_smul])
  exact ⟨_, (isValueAt_iff_exists_smul (hc.1 t) (isValueAt_mk _ T)).2 ⟨a, ha0, ha⟩,
    isValueAt_mk _ T'⟩

/-- So the flat sections are the lines of one fibre where Hitchin's connection is projectively flat,
the Verlinde spaces have one finite dimension and paths join the points of Teichmüller space. -/
theorem existsUnique_isValueAt_of_rank (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    (hfd : ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) {N : ℕ}
    (hN : ∀ h hh, Module.finrank ℂ (Q.verlindeFibre k h hh) = N)
    (hpath : ∀ h h' : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h →
      IsTeichmullerPoint h' → ∃ c t t', IsSmoothMarkingCurve c ∧ SameMarkedStructure h (c t) ∧
        SameMarkedStructure (c t') h')
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {v : BundleFunction Q} (hv : v ∈ Q.verlindeFibre k h hh) (hne : v ≠ 0) :
    ∃! x : Q.FlatProjectiveSection k u hu, Q.IsValueAt k u hu h x v := by
  have hsame : ∀ {a b} (x y : Q.FlatProjectiveSection k u hu), SameMarkedStructure a b →
      (∃ v, Q.IsValueAt k u hu a x v ∧ Q.IsValueAt k u hu a y v) →
        ∃ v, Q.IsValueAt k u hu b x v ∧ Q.IsValueAt k u hu b y v := by
    rintro a b x y hab ⟨v, ⟨T, rfl, rfl⟩, T', rfl, e⟩
    obtain ⟨r, hr⟩ := T.2.2.1 a b hab.1 hab.2.1 hab
    obtain ⟨r', hr'⟩ := T'.2.2.1 a b hab.1 hab.2.1 hab
    have h0 : r ≠ 0 := fun h0 => (T.2.1 b hab.2.1).2 (by rw [hr, h0, zero_smul])
    have h0' : r' ≠ 0 := fun h0 => (T'.2.1 b hab.2.1).2 (by rw [hr', h0, zero_smul])
    refine ⟨_, (isValueAt_iff_exists_smul hab.2.1 (isValueAt_mk b T)).2
      ⟨r' * r⁻¹, by simp [h0, h0'], ?_⟩, isValueAt_mk b T'⟩
    rw [hr', e, hr, smul_smul, inv_mul_cancel_right₀ h0]
  obtain ⟨T, hT, e⟩ := hflat h hh v hv hne
  refine ⟨Quotient.mk _ ⟨T, hT⟩, ⟨⟨T, hT⟩, rfl, e⟩, fun y hy => eq_of_forall_isValueAt ?_⟩
  intro h' hh'
  obtain ⟨c, t, t', hc, h1, h2⟩ := hpath h h' hh hh'
  exact hsame _ _ h2 (isValueAt_path hflat hc (fun s => hfd _ (hc.1 s)) (fun s => hN _ (hc.1 s))
    (hsame _ _ h1 ⟨v, hy, ⟨T, hT⟩, rfl, e⟩) t')

/-- Example: for `n = 1` exactly one flat section passes through every non-zero vector, on every
model, at every level and for all operators `u` of the connection: these are one-forms on
Teichmüller space times the identity, which sections of the projectivised bundle do not see. -/
theorem existsUnique_isValueAt_one {g : ℕ} {d : ZMod 1} (Q : QuantumModuli g 1 d) (k : ℕ+)
    {u : OperatorFamily Q} (hu : Q.IsProjectiveHitchinConnection k u)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {v : BundleFunction Q} (hv : v ∈ Q.verlindeFibre k h hh) (hne : v ≠ 0) :
    ∃! x : Q.FlatProjectiveSection k u hu, Q.IsValueAt k u hu h x v := by
  have hT : Q.IsCovariantConstant k u hu.toIsHitchinOperator fun _ => v := by
    refine ⟨fun _ hh' => ⟨RankOne.mem_verlindeFibre_of_mem Q hh' hv, hne⟩,
      fun _ _ _ _ _ => ⟨1, (one_smul _ _).symm⟩, fun c hc t => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a : ℂ, u (c t) (markingVelocity c t) v = a • v := by
      by_cases h0 : u (c t) (markingVelocity c t) v = 0
      · exact ⟨0, by rw [h0, zero_smul]⟩
      · obtain ⟨a, -, ha⟩ := RankOne.exists_eq_smul Q hv.1
          (hu.mem_smoothSections c hc t v hv.1) hne h0
        exact ⟨a, ha⟩
    refine ⟨-a, fun p => ?_⟩
    simpa [ha] using hasDerivAt_const t (v p)
  refine ⟨Quotient.mk _ ⟨_, hT⟩, ⟨⟨_, hT⟩, rfl, rfl⟩, fun y _ => ?_⟩
  induction y using Quotient.inductionOn with
  | _ T' => exact Quotient.sound fun h hh => RankOne.flatSections_proportional Q T'.2 hT h hh

/-- The bundle is projectivised for a reason: on the model of `SU(1)` in genus two there are
operators of the connection with a flat section of the projectivised bundle that no covariantly
constant section of the Verlinde bundle itself represents. -/
theorem exists_flatProjectiveSection_not_hasDerivAt :
    ∃ (u : OperatorFamily RankOne.quantumModuli)
      (hu : RankOne.quantumModuli.IsProjectiveHitchinConnection 1 u),
      Nonempty (RankOne.quantumModuli.FlatProjectiveSection 1 u hu) ∧
        ∀ T, RankOne.quantumModuli.IsCovariantConstant 1 u hu.toIsHitchinOperator T →
          ∃ c t r, IsSmoothMarkingCurve c ∧
            ¬ HasDerivAt (fun τ => T (c τ) r) (u (c t) (markingVelocity c t) (T (c t)) r) t := by
  have hh := FurtherNotions.HexagonFamily.isTeichmullerPoint_family 0
  have hu := FurtherNotions.HexagonFamily.isProjectiveHitchinConnection_formOperator
    RankOne.quantumModuli 1
  obtain ⟨x, -, -⟩ := existsUnique_isValueAt_one _ 1 hu hh
    (RankOne.conjCoordinate_mem_verlindeFibre _ hh) fun e =>
      (map_ne_zero (starRingEnd ℂ)).2 (Circle.coe_ne_zero 1)
        (congrFun e ⟨1, RankOne.mem_overIrreducible 1⟩)
  refine ⟨_, hu, ⟨x⟩, fun T hT => ?_⟩
  by_contra! H
  exact FurtherNotions.HexagonFamily.not_hasDerivAt_formOperator _ hT.1 fun c hc t r => H c t r hc

/-- Value: on the model of `SU(1)` in genus two, whose bundle is the circle, the values of every
flat section of level `k` at every point of Teichmüller space are the functions `z ↦ a z̄ᵏ` for
`a ≠ 0`. -/
theorem isValueAt_rankOne_iff (k : ℕ+) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h)
    (x : RankOne.quantumModuli.FlatProjectiveSection k (RankOne.zeroOperator RankOne.quantumModuli)
      (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli k))
    (v : BundleFunction RankOne.quantumModuli) :
    RankOne.quantumModuli.IsValueAt k _ _ h x v ↔
      ∃ a : ℂ, a ≠ 0 ∧ ∀ z : Circle,
        v ⟨z, RankOne.mem_overIrreducible z⟩ = a * (starRingEnd ℂ) (z : ℂ) ^ (k : ℕ) := by
  obtain ⟨f, hf, hfz⟩ : ∃ f ∈ RankOne.quantumModuli.verlindeFibre k h hh, ∀ z : Circle,
      f ⟨z, RankOne.mem_overIrreducible z⟩ = (starRingEnd ℂ) (z : ℂ) ^ (k : ℕ) := by
    clear x
    induction k using PNat.recOn with
    | one => exact ⟨_, RankOne.conjCoordinate_mem_verlindeFibre h hh, fun z => (pow_one _).symm⟩
    | succ k ih =>
      obtain ⟨f, hf, hfz⟩ := ih
      exact ⟨_, FurtherTheory.Faithful.mul_mem_verlindeFibre hf
        (RankOne.conjCoordinate_mem_verlindeFibre h hh), fun z =>
          (congrArg (· * (starRingEnd ℂ) (z : ℂ)) (hfz z)).trans (pow_succ _ _).symm⟩
  have hne : f ≠ 0 := fun e => pow_ne_zero (k : ℕ)
    ((map_ne_zero (starRingEnd ℂ)).2 (Circle.coe_ne_zero 1)) ((hfz 1).symm.trans (congrFun e _))
  have hiff : ∀ a : ℂ, v = a • f ↔ ∀ z : Circle,
      v ⟨z, RankOne.mem_overIrreducible z⟩ = a * (starRingEnd ℂ) (z : ℂ) ^ (k : ℕ) := fun a =>
    ⟨fun e z => by rw [e, Pi.smul_apply, smul_eq_mul, hfz], fun e => funext fun r =>
      (e r.1).trans (congrArg (a * ·) (hfz r.1).symm)⟩
  simp only [← hiff]
  induction x using Quotient.inductionOn with
  | _ T =>
    obtain ⟨b, hb, e⟩ := RankOne.exists_eq_smul _ hf.1 (T.2.1 h hh).1.1 hne (T.2.1 h hh).2
    rw [isValueAt_iff_exists_smul hh (isValueAt_mk h T), e]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * b, mul_ne_zero ha hb, by rw [smul_smul]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), by rw [smul_smul, inv_mul_cancel_right₀ hb]⟩

end Lines

section Level

variable {hg : 2 ≤ g} {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ}
  {hc : Q.IsProjectiveHitchinConnection k u} {P : Set S} {hP : P ⊆ {p}}
  [Fact (MarksPuncture p P d)]

/-- Every class of the surface with marked points in `P`, be it none or `p`, contains
diffeomorphisms that fix `p`. -/
theorem exists_fixing (hP : P ⊆ {p}) (φ : Surface.Mod Sg.orientation P) :
    ∃ (f : Surface.diffeoGroup Sg.orientation ({p} : Set S))
      (hf : f.1 ∈ Surface.diffeoGroup Sg.orientation P), QuotientGroup.mk ⟨f.1, hf⟩ = φ := by
  obtain rfl | rfl := Set.subset_singleton_iff_eq.1 hP
  · obtain ⟨_, f, f₀, e, -, rfl⟩ := exists_forgetsTo Sg p φ
    exact ⟨f, e ▸ f₀.2, congrArg _ (Subtype.ext e.symm)⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, f.2, rfl⟩

/-- The representation is unique, for the closed surface and for the classes fixing `p`. -/
theorem isQuantumRepresentation_unique
    {ρ ρ' : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}
    (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ hP)
    (h' : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ' hP) : ρ = ρ' := by
  refine MonoidHom.ext fun φ => Equiv.ext fun x => ?_
  obtain ⟨f, hf, rfl⟩ := exists_fixing hP φ
  induction x using Quotient.inductionOn with
  | _ T =>
    obtain ⟨α, hα, ⟨Ψ⟩⟩ := h.2.1 (QuotientGroup.mk f)
    obtain ⟨_, e⟩ := h.2.2.1 f hf α hα Ψ T
    obtain ⟨_, e'⟩ := h'.2.2.1 f hf α hα Ψ T
    exact e.trans e'.symm

variable {ρ : Surface.Mod Sg.orientation ({p} : Set S) →*
  Equiv.Perm (Q.FlatProjectiveSection k u hc)}

/-- Parallel transport between the holomorphic sections at two points of Teichmüller space is linear
up to scalars. -/
def TransportsLinearly (hu : Q.IsHitchinOperator k u) : Prop :=
  ∀ h h' hh hh', ∃ P : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h' hh',
    ∀ T (hT : Q.IsCovariantConstant k u hu T),
      ∃ a : ℂ, T h' = a • (P ⟨T h, (hT.1 h hh).1⟩ : BundleFunction Q)

/-- Every automorphism of the extension lifts to the line bundle. -/
def HasLifts (Q : QuantumModuli g n d) : Prop :=
  ∀ α : SurfaceGroupExtension.centreAut g, Nonempty (Q.BundleLift fun m m' => m' = α • m)

/-- Translation by `α`, with one of its lifts to the line bundle, fixes the lines of all flat
families. -/
def FixesFlatLines (hu : Q.IsHitchinOperator k u) (α : SurfaceGroupExtension.centreAut g) : Prop :=
  ∃ Ψ : Q.BundleLift fun m m' => m' = α • m, ∀ T, Q.IsCovariantConstant k u hu T →
    ∀ τ, IsTeichmullerPoint τ → ∃ a : ℂ, a ≠ 0 ∧ Q.translate α Ψ T τ = a • T τ

/-- An automorphism fixes the flat lines if it fixes the moduli space and carries each point of
Teichmüller space to another marking of it. -/
theorem fixesFlatLines_of_smul_eq {hu : Q.IsHitchinOperator k u}
    {α : SurfaceGroupExtension.centreAut g} (hM : ∀ x : SpecialUnitaryModuli g n d, α • x = x)
    (hT : ∀ τ, IsTeichmullerPoint τ → SameMarkedStructure τ (τ.comp α.1.toMonoidHom)) :
    FixesFlatLines hu α := by
  refine ⟨{ FurtherTheory.Faithful.idLift Q with rel_proj := fun r => (hM _).symm },
    fun T hT' τ hτ => ?_⟩
  have e := hT τ hτ
  obtain ⟨a, ha⟩ := hT'.2.1 _ _ hτ e.2.1 e
  exact ⟨a, fun h0 => (hT'.1 _ e.2.1).2 (by rw [ha, h0, zero_smul]), ha⟩

/-- Translations keep families flat. -/
def TranslationsKeepFlat (hu : Q.IsHitchinOperator k u) : Prop :=
  ∀ α (Ψ : Q.BundleLift fun m m' => m' = α • m) T,
    Q.IsCovariantConstant k u hu T → Q.IsCovariantConstant k u hu (Q.translate α Ψ T)

/-- Existence, for every `n`: where the classes fixing `p` lift to the line bundle, flat sections
pass through every vector, parallel transport between the finite dimensional Verlinde spaces is
linear up to scalars and translations keep families flat, exactly one homomorphism is the quantum
representation. -/
theorem existsUnique_isQuantumRepresentation
    [PreconnectedSpace {r : Q.Total // Q.proj r ∈ irreducibleModuli g n d}]
    (hind : ∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
      ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hlift : HasLifts Q) (hflat : Q.HasFlatSections k u hc.toIsHitchinOperator)
    (hfd : ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh))
    (hpar : TransportsLinearly hc.toIsHitchinOperator)
    (htr : TranslationsKeepFlat hc.toIsHitchinOperator) :
    ∃! ρ, Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ := by
  obtain ⟨ρ, hρ⟩ := FurtherTheory.Faithful.exists_action (Sg := Sg) (μ := μ) hc htr hlift hind
  have H : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ := by
    refine isQuantumRepresentation_singleton_iff.2 ⟨hflat,
      fun φ => (hind φ).imp fun α hα => ⟨hα, hlift α⟩,
      fun φ α hα Ψ T => ⟨htr α Ψ T.1 T.2, hρ φ α hα Ψ _⟩, fun φ h hh => ?_⟩
    obtain ⟨α, hα⟩ := hind φ
    obtain ⟨Ψ⟩ := hlift α
    have hh' := FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp hh α
    obtain ⟨P, hP⟩ := hpar h _ hh hh'
    have hmem : ∀ s ∈ Q.verlindeFibre k _ hh', s ∘ Ψ.restrict.symm ∈ Q.verlindeFibre k h hh := by
      intro s hs
      rcases eq_or_ne s 0 with rfl | h0
      · exact zero_mem _
      · obtain ⟨T, hT, rfl⟩ := hflat _ hh' s hs h0
        exact ((htr α Ψ T hT).1 h hh).1
    let L : Q.verlindeFibre k h hh →ₗ[ℂ] Q.verlindeFibre k h hh := LinearMap.codRestrict _
      ((LinearMap.funLeft ℂ ℂ Ψ.restrict.symm).comp ((Submodule.subtype _).comp P.toLinearMap))
      fun s => hmem _ (P s).2
    have hL : Function.Injective L := (LinearMap.injective_codRestrict_iff _).2 <|
      (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ Ψ.restrict.symm.surjective).comp
        (Subtype.val_injective.comp P.injective)
    have := hfd h hh
    refine ⟨LinearEquiv.ofInjectiveEndo L hL, fun x v w hv hw => ?_⟩
    obtain ⟨T, rfl, hT⟩ := hv
    obtain ⟨T', hT', rfl⟩ := hw
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff (hu := hc) _ _).1 ((hρ φ α hα Ψ _).symm.trans hT'.symm) h hh
    obtain ⟨b, hb⟩ := hP T.1 T.2
    obtain rfl : (⟨T.1 h, (T.2.1 h hh).1⟩ : Q.verlindeFibre k h hh) = v := Subtype.ext hT
    refine ⟨a * b, ha.trans ?_⟩
    rw [mul_smul]
    exact congrArg (a • ·) (congrArg (· ∘ Ψ.restrict.symm) hb)
  exact ⟨ρ, H, fun _ h' => isQuantumRepresentation_unique h' H⟩

/-- A class fixing `p` acts as the translation by every automorphism that it induces, with any
lift. -/
theorem descends_apply (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    Descends (Q.proportional k u hc.toIsHitchinOperator) (Q.translate α Ψ) (ρ φ) :=
  (isQuantumRepresentation_singleton_iff.1 h).2.2.1 φ α hα Ψ

/-- A class is trivial exactly when translation by the automorphism that it induces fixes every
flat line. -/
theorem apply_eq_one_iff (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    ρ φ = 1 ↔ FixesFlatLines hc.toIsHitchinOperator α := by
  constructor
  · intro hx
    refine ⟨Ψ, fun T hT τ hτ => ?_⟩
    obtain ⟨hT', e⟩ := descends_apply h hα Ψ ⟨T, hT⟩
    rw [hx, Equiv.Perm.one_apply] at e
    obtain ⟨a, ha⟩ := Quotient.exact e τ hτ
    exact ⟨a, fun h0 => (hT'.1 τ hτ).2 (ha.trans (by rw [h0, zero_smul])), ha⟩
  · rintro ⟨Ψ, hΨ⟩
    refine Equiv.ext fun P => ?_
    induction P using Quotient.inductionOn with
    | _ T =>
      obtain ⟨_, e⟩ := descends_apply h hα Ψ T
      rw [Equiv.Perm.one_apply, e]
      exact (Quotient.sound fun τ hτ => (hΨ T.1 T.2 τ hτ).imp fun _ ha => ha.2).symm

/-- An inner automorphism carries a point of Teichmüller space to another marking of it. -/
private theorem sameMarkedStructure_innerAut (x : SurfaceGroupExtension g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    SameMarkedStructure h
      (h.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g x).1.toMonoidHom) := by
  have e : h.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g x).1.toMonoidHom =
      (MulAut.conj (h x)).toMonoidHom.comp h :=
    MonoidHom.ext fun y => by simp [FlatConnection.SUnModuli.Sanity.innerCentreAut]
  rw [e]
  exact Teichmuller.Sanity.sameMarkedStructure_conj hh (h x)

/-- Inner automorphisms of the central extension fix every flat line. -/
private theorem fixesFlatLines_innerAut (hu' : Q.IsHitchinOperator k u)
    (x : SurfaceGroupExtension g) :
    Q.FixesFlatLines k u hu' (FlatConnection.SUnModuli.Sanity.innerCentreAut g x) := by
  refine ⟨
    { toHomeomorph := Homeomorph.refl _
      map_smul := fun _ _ => rfl
      rel_proj := fun p =>
        (FlatConnection.SUnModuli.Sanity.innerCentreAut_smul_moduli g n d x (Q.proj p)).symm
      restrict := Equiv.refl _
      restrict_apply := fun _ => rfl
      contMDiff_restrict := contMDiff_id
      contMDiff_restrict_symm := contMDiff_id
      map_θ := by
        simp
        first
        | exact fun r v => congrArg (Q.θ r) (DFunLike.congr_fun mfderiv_id v)
        | (intro r v; erw [mfderiv_id] <;> rfl)
        | (intro r; erw [mfderiv_id] <;> rfl)
        | (intro r; ext v; erw [mfderiv_id] <;> rfl)
        | (intro r v; simp [mfderiv_id]; done)
        | simp [PreservesForm] }, fun S hS h hh => ?_⟩
  have e := sameMarkedStructure_innerAut x hh
  obtain ⟨a, ha⟩ := hS.2.1 _ _ hh e.2.1 e
  exact ⟨a, fun h0 => (hS.1 _ e.2.1).2 (by rw [ha, h0, zero_smul]), ha⟩

/-- A class that induces an inner automorphism, as the pushes of the puncture do up to twists,
acts trivially. -/
theorem apply_eq_one_of_inner (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (x : SurfaceGroupExtension g)
    (hφ : Surface.Mod.InducesExtensionAut Sg μ φ
      (FlatConnection.SUnModuli.Sanity.innerCentreAut g x)) : ρ φ = 1 :=
  let ⟨Ψ, hΨ⟩ := fixesFlatLines_innerAut hc.toIsHitchinOperator x
  (apply_eq_one_iff h hφ Ψ).2 ⟨Ψ, hΨ⟩

/-- The translates of a covariantly constant family by the automorphisms that mapping classes induce
are covariantly constant. -/
theorem isCovariantConstant_translate (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → BundleFunction Q}
    (hT : Q.IsCovariantConstant k u hc.toIsHitchinOperator T) :
    Q.IsCovariantConstant k u hc.toIsHitchinOperator (Q.translate α Ψ T) :=
  (descends_apply h hα Ψ ⟨T, hT⟩).1

/-- A product acts by translating with the automorphisms of its factors one after the other. -/
theorem apply_mul_eq (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ ψ : Surface.Mod Sg.orientation ({p} : Set S)} {α β : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hβ : Surface.Mod.InducesExtensionAut Sg μ ψ β)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    {T T' : {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → BundleFunction Q //
      Q.IsCovariantConstant k u hc.toIsHitchinOperator T}}
    (e : T'.1 = Q.translate α Ψ (Q.translate β Ψ' T.1)) :
    ρ (φ * ψ) (Quotient.mk _ T) = Quotient.mk _ T' := by
  obtain ⟨hT, e₁⟩ := descends_apply h hβ Ψ' T
  obtain ⟨_, e₂⟩ := descends_apply h hα Ψ ⟨_, hT⟩
  rw [map_mul, Equiv.Perm.mul_apply, e₁, e₂]
  exact congrArg (Quotient.mk _) (Subtype.ext e.symm)

/-- A class keeps cross ratios: if it carries the lines of `v`, `w` and `v + w` at a point to those
of `v'`, `w'` and `v' + w'`, then it carries that of `v + t w` to that of `v' + t w'`. -/
theorem isValueAt_apply_add_smul (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    (φ : Surface.Mod Sg.orientation ({p} : Set S)) {τ : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hτ : IsTeichmullerPoint τ) {x : Fin 4 → Q.FlatProjectiveSection k u hc}
    {v w v' w' : BundleFunction Q} (hvw : LinearIndependent ℂ ![v, w]) (t : ℂ)
    (hx : ∀ i, Q.IsValueAt k u hc τ (x i) (![v, w, v + w, v + t • w] i))
    (hx' : ∀ i : Fin 3, Q.IsValueAt k u hc τ (ρ φ (x i.castSucc)) (![v', w', v' + w'] i)) :
    Q.IsValueAt k u hc τ (ρ φ (x 3)) (v' + t • w') := by
  obtain ⟨L, hL⟩ := h.2.2.2 φ τ hτ
  have hv := (isValueAt_line hτ (hx 0) (hx 0)).1
  have hw := (isValueAt_line hτ (hx 1) (hx 1)).1
  let v₁ : Q.verlindeFibre k τ hτ := ⟨v, hv⟩
  let w₁ : Q.verlindeFibre k τ hτ := ⟨w, hw⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, v' = a • (L v₁ : BundleFunction Q) := hL _ v₁ _ (hx 0) (hx' 0)
  obtain ⟨b, hb⟩ : ∃ b : ℂ, w' = b • (L w₁ : BundleFunction Q) := hL _ w₁ _ (hx 1) (hx' 1)
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, v' + w' = c • (L (v₁ + w₁) : BundleFunction Q) :=
    hL _ (v₁ + w₁) _ (hx 2) (hx' 2)
  have e : L ((a - c) • v₁ + (b - c) • w₁) = 0 := Subtype.ext (by
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero,
      ha, hb] at hc' ⊢
    linear_combination (norm := module) hc')
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hvw _ _
    (congrArg Subtype.val (L.map_eq_zero_iff.1 e))
  obtain rfl := sub_eq_zero.1 h1
  obtain rfl := (sub_eq_zero.1 h2).symm
  obtain ⟨T, hT⟩ := Quotient.exists_rep (ρ φ (x 3))
  obtain ⟨r, hr⟩ : ∃ r : ℂ, T.1 τ = r • (L (v₁ + t • w₁) : BundleFunction Q) :=
    hL _ (v₁ + t • w₁) _ (hx 3) (hT ▸ isValueAt_mk τ T)
  have hr0 : r ≠ 0 := fun h0 => (T.2.1 τ hτ).2 (by rw [hr, h0, zero_smul])
  have ha0 : a ≠ 0 := fun h0 => (isValueAt_line hτ (hx' 0) (hx' 0)).2.1 (by
    change v' = 0
    rw [ha, h0, zero_smul])
  have e' : v' + t • w' = (a / r) • T.1 τ := by
    rw [hr, smul_smul, div_mul_cancel₀ a hr0, ha, hb]
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    module
  rw [e', ← hT]
  exact isValueAt_smul (isValueAt_mk τ T) (div_ne_zero ha0 hr0)

/-- The representation exists only where the connection is projectively flat: through every non-zero
holomorphic section at a point of Teichmüller space passes a flat section. -/
theorem exists_isValueAt
    {ρ : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}
    (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ hP)
    {τ : SurfaceGroupExtension g →* SL(2, ℝ)} (hτ : IsTeichmullerPoint τ) {v : BundleFunction Q}
    (hv : v ∈ Q.verlindeFibre k τ hτ) (hne : v ≠ 0) :
    ∃ x : Q.FlatProjectiveSection k u hc, Q.IsValueAt k u hc τ x v :=
  QuantisationTheory.FlatLines.exists_isValueAt h.1 hτ hv hne

/-- Non-example: where two holomorphic sections at a point of Teichmüller space are independent,
so that there are infinitely many flat lines, not every homomorphism to their permutations is the
quantum representation, as soon as one class induces an automorphism that is not inner: the outer
action, made regular, embeds. -/
theorem exists_not_isQuantumRepresentation
    {φ₀ : Surface.Mod Sg.orientation ({p} : Set S)} {α₀ : SurfaceGroupExtension.centreAut g}
    (hα₀ : Surface.Mod.InducesExtensionAut Sg μ φ₀ α₀)
    (hni : ∀ x, (α₀ : MulAut (SurfaceGroupExtension g)) ≠ MulAut.conj x)
    {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} {hh₀ : IsTeichmullerPoint h₀}
    {v w : Q.verlindeFibre k h₀ hh₀} (hvw : LinearIndependent ℂ ![v, w]) :
    ∃ ρ, ¬ Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ := by
  by_contra! hall
  have hflat := (hall 1).1
  rw [LinearIndependent.pair_iff] at hvw
  have hne (t : ℂ) : ((v + t • w : Q.verlindeFibre k h₀ hh₀) : BundleFunction Q) ≠ 0 := fun e =>
    one_ne_zero (hvw 1 t (Subtype.ext (by simpa using e))).1
  choose T hT hTv using fun t : ℂ => hflat h₀ hh₀ _ (v + t • w).2 (hne t)
  let F : ℂ → Q.FlatProjectiveSection k u hc :=
    fun t => Quotient.mk _ ⟨T t, hT t⟩
  have hF : Function.Injective F := fun s t e => by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff (hu := hc) _ _).1 e h₀ hh₀
    simp only [hTv] at ha
    have e' := sub_eq_zero.2 (Subtype.ext ha : v + t • w = a • (v + s • w))
    obtain ⟨e1, e2⟩ := hvw (1 - a) (t - a * s) (by rw [← e']; module)
    obtain rfl : a = 1 := (sub_eq_zero.1 e1).symm
    linear_combination -e2
  have : Countable (SurfaceGroupExtension g) := by
    have : Countable (FreeGroup (Option (Fin g × Fin 2))) :=
      (Quot.mk_surjective (r := FreeGroup.Red.Step)).countable
    exact (PresentedGroup.mk_surjective _).countable
  have : Countable (MulAut (SurfaceGroupExtension g)) :=
    Function.Injective.countable (f := fun σ o => σ (PresentedGroup.of o)) fun σ τ e =>
      MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun o => congrFun e o)
  have : Countable (OuterMulAut (SurfaceGroupExtension g)) :=
    Quotient.mk''_surjective.countable
  obtain ⟨ι, hι⟩ := exists_injective_nat (OuterMulAut (SurfaceGroupExtension g))
  let emb : OuterMulAut (SurfaceGroupExtension g) ↪ Q.FlatProjectiveSection k u hc :=
    ⟨fun x => F (ι x : ℂ), hF.comp (Nat.cast_injective.comp hι)⟩
  let ρ' : Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k u hc) :=
    (Equiv.Perm.viaEmbeddingHom emb).comp ((MulAction.toPermHom _ _).comp
      (Surface.Mod.extensionOuterAction Sg μ))
  have h1 := DFunLike.congr_fun (isQuantumRepresentation_unique (hall ρ') (hall 1)) φ₀
  rw [MonoidHom.one_apply, ← (Equiv.Perm.viaEmbeddingHom emb).map_one] at h1
  have h2 := DFunLike.congr_fun (Equiv.Perm.viaEmbeddingHom_injective emb h1) 1
  simp only [MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul,
    mul_one, Equiv.Perm.one_apply] at h2
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1 (hα₀.symm.trans h2)
  exact hni x hx.symm

end Level

section ClosedSurface

open SharedLemmasB.ForgottenPoint StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S} {G : Type*} [Group G]

/-- With no marked point the classes that one diffeomorphism represents are the equal ones. -/
theorem exists_diffeoGroup_empty_iff {φ φ₀ : Surface.Mod Sg.orientation (∅ : Set S)} :
    (∃ f f₀ : Surface.diffeoGroup Sg.orientation (∅ : Set S),
      (f₀ : S ≃ₜ S) = f ∧ QuotientGroup.mk f = φ ∧ QuotientGroup.mk f₀ = φ₀) ↔ φ = φ₀ := by
  refine ⟨fun ⟨f, f₀, e, hf, hf₀⟩ => ?_, fun h => ?_⟩
  · rw [← hf, ← hf₀, Subtype.ext e]
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, f, rfl, rfl, h⟩

/-- One level that keeps the classes of the closed surface apart is enough, also when all classes
are trivial at the other levels. -/
theorem detectsNontrivial_one_level (p : S) (i : ℕ+) :
    DetectsNontrivial ForgetsTo
      (fun k => if k = i then forgetMarked Sg.orientation {p} else 1) := fun φ₀ h =>
  ⟨i, fun φ hφ => by
    dsimp only
    rwa [if_pos rfl, (forgetsTo_iff φ φ₀).1 hφ]⟩

/-- The level may depend on the element: the two coordinates of a pair detect every pair but
`(1, 1)`, and the first alone does not. -/
theorem detectsNontrivial_coordinates (C : Type*) [Group C] [Nontrivial C] (i : ℕ+) :
    DetectsNontrivial (fun x y : C × C => x = y)
        (fun k => if k = i then MonoidHom.fst C C else MonoidHom.snd C C) ∧
      ¬ DetectsNontrivial (fun x y : C × C => x = y) (fun _ => MonoidHom.fst C C) := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · have h1 : MonoidHom.fst C C x ≠ 1 ∨ MonoidHom.snd C C x ≠ 1 :=
      not_and_or.1 fun h => hx (Prod.ext h.1 h.2)
    obtain h1 | h1 := h1
    · exact ⟨i, by rintro _ rfl; simpa using h1⟩
    · exact ⟨i + 1, by rintro _ rfl; simpa [(PNat.lt_add_right i 1).ne'] using h1⟩
  · obtain ⟨c, hc⟩ := exists_ne (1 : C)
    obtain ⟨_, hk⟩ := h (1, c) fun h => hc (congrArg Prod.snd h)
    exact hk _ rfl rfl

/-- An element is not detected if one element over it is in all kernels, even if others are not. -/
theorem not_detectsNontrivial_snd (C : Type*) [Group C] [Nontrivial C] :
    ¬ DetectsNontrivial (fun (x : C × C) y => x.1 = y) (fun _ => MonoidHom.snd C C) := fun h => by
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  obtain ⟨_, hk⟩ := h c hc
  exact hk (c, 1) rfl rfl

end ClosedSurface

section AllLevels

variable {hg : 2 ≤ g} {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ}
  {v : ℕ+ → OperatorFamily Q}
  {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}
  {ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
    Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
  {hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k)}

/-- Asymptotic faithfulness says that the kernels, read on the closed surface, have only the
identity in common. -/
theorem isAsymptoticallyFaithful_iff :
    Q.IsAsymptoticallyFaithful Sg μ hρ ↔
      ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) | ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} =
        {1} := by
  rw [Set.eq_singleton_iff_unique_mem, and_iff_right]
  · refine forall_congr' fun φ₀ => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, MonoidHom.mem_ker]
    refine ⟨fun h h1 => by_contra fun h₀ => ?_, fun h h₀ => by_contra fun h1 => h₀ (h fun k => ?_)⟩
    · obtain ⟨k, hk⟩ := h h₀
      obtain ⟨φ, hφ, e⟩ := h1 k
      exact hk φ e hφ
    · push Not at h1
      obtain ⟨φ, e, hφ⟩ := h1 k
      exact ⟨φ, hφ, e⟩
  · exact Set.mem_iInter.2 fun k => ⟨1, one_mem _, 1, 1, rfl, rfl, rfl⟩

/-- One level at which only classes over the identity are scalars is enough, whatever happens at the
others. -/
theorem isAsymptoticallyFaithful_of_level
    (h : ∃ k, ∀ φ φ₀, ForgetsTo φ φ₀ → ρ k φ = 1 → φ₀ = 1) : Q.IsAsymptoticallyFaithful Sg μ hρ :=
  let ⟨k, hk⟩ := h
  fun φ₀ h₀ => ⟨k, fun φ hφ h1 => h₀ (hk φ φ₀ hφ h1)⟩

/-- A mapping class other than the identity that is a scalar at every level, as the hyperelliptic
involution for `(g, n, d) = (2, 2, 0)`, excludes asymptotic faithfulness.  The classes over it need
not be one for all levels. -/
theorem not_isAsymptoticallyFaithful {H : Surface.Mod Sg.orientation (∅ : Set S)} (hH : H ≠ 1)
    (φ : ℕ+ → Surface.Mod Sg.orientation ({p} : Set S)) (hφ : ∀ k, ForgetsTo (φ k) H)
    (htriv : ∀ k, ρ k (φ k) = 1) : ¬ Q.IsAsymptoticallyFaithful Sg μ hρ := fun h =>
  let ⟨k, hk⟩ := h H hH
  hk (φ k) (hφ k) (htriv k)

/-- Non-example: for `(g, n, d) = (2, 2, 0)`, the exception of the theorem, asymptotic faithfulness
fails, as some class over a hyperelliptic involution is a scalar at every level. -/
theorem not_isAsymptoticallyFaithful_genusTwo {Sg : Surface.ClosedOriented S 2}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    {Q : QuantumModuli 2 2 (0 : ZMod 2)} {hg : 2 ≤ 2} {hn : 1 ≤ 2}
    {hμ : MarkingPreservesOrientation Sg.orientation μ} {v : ℕ+ → OperatorFamily Q}
    {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}
    {ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k) subset_rfl) :
    ¬ Q.IsAsymptoticallyFaithful Sg μ hρ :=
  let ⟨_, φ, _, hH, hφ, hk⟩ :=
    QuantisationTheory.HyperellipticKernel.exists_isHyperellipticInvolution_forall_mem_ker hρ
  not_isAsymptoticallyFaithful hH (fun _ => φ) (fun _ => hφ) hk

/-- Under asymptotic faithfulness every class over another class than the identity fails to be a
scalar at some level. -/
theorem exists_not_trivial_of_faithful (h : Q.IsAsymptoticallyFaithful Sg μ hρ)
    {φ₀ : Surface.Mod Sg.orientation (∅ : Set S)} (h₀ : φ₀ ≠ 1)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ φ₀) : ∃ k, ρ k φ ≠ 1 :=
  let ⟨k, hk⟩ := h φ₀ h₀
  ⟨k, hk φ hφ⟩

end AllLevels

/-- Scaling a basis gives a projectively linear transformation of the lines of the plane. -/
theorem isProjectivelyLinear_double :
    IsProjectivelyLinear (⊤ : Submodule ℂ (ℂ × ℂ))
      (fun (x : ℂ × ℂ) v => x = v) (fun x => (2 : ℂ) • x) :=
  ⟨LinearEquiv.refl ℂ _, fun x v w hx hw => ⟨2, by simp [← hw, hx]⟩⟩

/-- A linear automorphism of `ℂ²` descends to its projective transformation of the lines and,
unless its square is a scalar, not to that of its inverse: the transformation pushes forward. -/
theorem descends_projectivizationMap :
    (∀ L : (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ,
      Descends (projectivizationSetoid ℂ (ℂ × ℂ)) (fun v => L v)
        (Projectivization.map L.toLinearMap L.injective)) ∧
      ¬ Descends (projectivizationSetoid ℂ (ℂ × ℂ))
        (fun v => ((LinearEquiv.refl ℂ ℂ).prodCongr
          (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero)).symm v)
        (Projectivization.map ((LinearEquiv.refl ℂ ℂ).prodCongr
          (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero)).toLinearMap
          (LinearEquiv.injective _)) := by
  refine ⟨fun L v => ⟨L.map_ne_zero_iff.2 v.2, rfl⟩, fun h => ?_⟩
  obtain ⟨h0, e⟩ := h ⟨(1, 1), by simp⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1
    ((Projectivization.map_mk _ _ _ _).symm.trans e)
  have e1 := congrArg Prod.fst ha
  have e2 := congrArg Prod.snd ha
  simp at e1
  subst e1
  simp [Units.smul_def] at e2
  norm_num at e2

/-- The projective transformation of a linear automorphism of `ℂ²` is projectively linear on
the lines, the vectors on a line being free up to a scalar. -/
theorem isProjectivelyLinear_projectivizationMap (L : (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ) :
    IsProjectivelyLinear (⊤ : Submodule ℂ (ℂ × ℂ))
      (fun (x : Projectivization ℂ (ℂ × ℂ)) v => ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv = x)
      (Projectivization.map L.toLinearMap L.injective) := by
  refine ⟨Submodule.topEquiv.trans (L.trans Submodule.topEquiv.symm), fun x v w hv hw => ?_⟩
  obtain ⟨hv0, rfl⟩ := hv
  obtain ⟨hw0, hw⟩ := hw
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at hw
  obtain ⟨a, ha⟩ := hw
  exact ⟨a, ha.symm⟩

/-- Complex conjugation of the lines of the plane is not projectively linear. -/
theorem not_isProjectivelyLinear_conj :
    ¬ IsProjectivelyLinear (⊤ : Submodule ℂ (ℂ × ℂ))
      (fun (x : ℂ × ℂ) v => x = v) (fun x => (starRingEnd ℂ x.1, starRingEnd ℂ x.2)) := by
  rintro ⟨L, hL⟩
  obtain ⟨A, hA⟩ : ∃ A : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ), ∀ x, A x = (L ⟨x, trivial⟩ : ℂ × ℂ) :=
    ⟨(Submodule.subtype _).comp (L.toLinearMap.comp
      (LinearMap.id.codRestrict ⊤ fun _ => trivial)), fun _ => rfl⟩
  have h : ∀ x : ℂ × ℂ, ∃ a : ℂ, (starRingEnd ℂ x.1, starRingEnd ℂ x.2) = a • A x := fun x =>
    (hL x ⟨x, trivial⟩ _ rfl rfl).imp fun a ha => ha.trans (by rw [hA])
  obtain ⟨a, ha⟩ := h (1, 0)
  obtain ⟨b, hb⟩ := h (0, 1)
  obtain ⟨c, hc⟩ := h (1, 1)
  obtain ⟨e, he⟩ := h (1, Complex.I)
  have h11 : A (1, 1) = A (1, 0) + A (0, 1) := by rw [← map_add]; simp
  have h1I : A (1, Complex.I) = A (1, 0) + Complex.I • A (0, 1) := by
    rw [← map_smul, ← map_add]; simp
  rw [h11] at hc
  rw [h1I] at he
  simp only [Prod.ext_iff, map_one, map_zero, Complex.conj_I, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at ha hb hc he
  have h2 : (A (1, 0)).2 = 0 := by
    rcases mul_eq_zero.1 ha.2.symm with rfl | h2
    · simp at ha
    · exact h2
  have h3 : (A (0, 1)).1 = 0 := by
    rcases mul_eq_zero.1 hb.1.symm with rfl | h3
    · simp at hb
    · exact h3
  rw [h2, h3] at hc he
  simp only [add_zero, zero_add, mul_zero] at hc he
  have h4 : (A (1, 0)).1 = (A (0, 1)).2 := by
    refine mul_left_cancel₀ (a := c) ?_ (hc.1.symm.trans hc.2)
    rintro rfl
    simp at hc
  rw [h4] at he
  have h5 : -Complex.I = Complex.I := by linear_combination he.2 - Complex.I * he.1
  have h6 := congrArg Complex.im h5
  norm_num at h6

/-- Complex conjugation of the lines of the plane is not linear up to scalars, as the action of each
class on the lines of a fibre is. -/
theorem isProjectivelyLinear_apply :
    ¬ IsProjectivelyLinear (⊤ : Submodule ℂ (ℂ × ℂ))
        (fun (x : ℂ × ℂ) v => x = v) (fun x => (starRingEnd ℂ x.1, starRingEnd ℂ x.2)) ∧
      ∀ {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {u : OperatorFamily Q}
        {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
        {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
        {hμ : MarkingPreservesOrientation Sg.orientation μ}
        {hu : Q.IsProjectiveHitchinConnection k u} {P : Set S} {hP : P ⊆ {p}}
        [Fact (MarksPuncture p P d)]
        {ρ : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hu)},
        Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ hP → ∀ φ h hh,
          IsProjectivelyLinear (Q.verlindeFibre k h hh) (Q.IsValueAt k u hu h) (ρ φ) :=
  ⟨not_isProjectivelyLinear_conj, fun h => h.2.2.2⟩

/-- A linear automorphism of the plane descends to its transformation of the lines and not to the
inverse of that, and likewise each class pushes flat sections forward by the translations with the
automorphisms that it induces. -/
theorem descends_translate :
    ¬ Descends (projectivizationSetoid ℂ (ℂ × ℂ))
        (fun v => ((LinearEquiv.refl ℂ ℂ).prodCongr
          (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero)).symm v)
        (Projectivization.map ((LinearEquiv.refl ℂ ℂ).prodCongr
          (LinearEquiv.smulOfNeZero ℂ ℂ 2 two_ne_zero)).toLinearMap
          (LinearEquiv.injective _)) ∧
      ∀ {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {u : OperatorFamily Q}
        {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
        {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
        {hμ : MarkingPreservesOrientation Sg.orientation μ}
        {hu : Q.IsProjectiveHitchinConnection k u}
        {ρ : Surface.Mod Sg.orientation ({p} : Set S) →*
          Equiv.Perm (Q.FlatProjectiveSection k u hu)},
        Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ → ∀ φ α,
          Surface.Mod.InducesExtensionAut Sg μ φ α → ∀ Ψ : Q.BundleLift fun m m' => m' = α • m,
            Descends (Q.proportional k u hu.toIsHitchinOperator) (Q.translate α Ψ) (ρ φ) :=
  ⟨descends_projectivizationMap.2, fun h _ _ hα Ψ => descends_apply h hα Ψ⟩

/-- Translating by `α` and then by `β` is translating by `β * α` with the composite lift, so that
the translations form a left action. -/
theorem translate_translate (α β : SurfaceGroupExtension.centreAut g)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    (Ψ'' : Q.BundleLift fun m m' => m' = (β * α) • m)
    (h : Ψ''.restrict = Ψ.restrict.trans Ψ'.restrict)
    (T : (SurfaceGroupExtension g →* SL(2, ℝ)) → BundleFunction Q) :
    Q.translate β Ψ' (Q.translate α Ψ T) = Q.translate (β * α) Ψ'' T := by
  funext τ p
  show T ((τ.comp β.1.toMonoidHom).comp α.1.toMonoidHom)
    (Ψ.restrict.symm (Ψ'.restrict.symm p)) = T (τ.comp (β * α).1.toMonoidHom)
      (Ψ''.restrict.symm p)
  rw [h]
  rfl

section Marking

open Surface.PunctureMarking Topology

variable {o : Manifold.Orientation (𝓡 2) S}

/-- Such a marking sends the anticlockwise circle of every oriented disc about the puncture to
`J`. -/
theorem apply_disc_of_preservesOrientation [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)]
    (hμ : MarkingPreservesOrientation o μ) {D : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt o D 0) {c : C(Circle, ({p}ᶜ : Set S))}
    (hc : ∀ z, (c z : S) = D (Surface.circlePlane z)) (δ : Path (c 1) q) :
    μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g := by
  obtain ⟨D', c', δ', hD', h0', ho', hc', e⟩ := hμ
  rw [← e, mk_loopClass_eq_of_preservesAt hD h0 ho hD' h0' ho' hc hc' δ δ']

variable (Sg : Surface.ClosedOriented S g)

/-- Every closed oriented surface of positive genus has a marking that preserves its orientation. -/
theorem exists_preservesOrientation (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ := by
  obtain ⟨μ, hμ⟩ := RankOne.exists_marking_disc Sg hg p q
  exact ⟨μ, hμ⟩

/-- Composed with an automorphism that inverts `J`, as the reversal of the generators does, a
marking that preserves the orientation stops doing so. -/
theorem not_preservesOrientation_trans (hg : 0 < g)
    (hμ : MarkingPreservesOrientation Sg.orientation μ) {τ : MulAut (SurfaceGroupExtension g)}
    (hτ : τ (SurfaceGroupExtension.centre g) = (SurfaceGroupExtension.centre g)⁻¹) :
    ¬ MarkingPreservesOrientation Sg.orientation (μ.trans τ) := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  rintro ⟨D, c, δ, hD, h0, ho, hc, e⟩
  rw [MulEquiv.trans_apply, apply_disc_of_preservesOrientation hμ hD h0 ho hc δ, hτ] at e
  have := FlatConnection.SUnModuli.Sanity.centre_zpow_injective g hg (a₁ := -1) (a₂ := 1)
    (by simpa only [zpow_neg_one, zpow_one] using e)
  omega

/-- Non-example: every punctured closed oriented surface of positive genus has a marking that
does not preserve the orientation. -/
theorem exists_not_preservesOrientation (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      ¬ MarkingPreservesOrientation Sg.orientation μ := by
  obtain ⟨μ, hμ⟩ := exists_preservesOrientation Sg hg p q
  obtain ⟨τ, hτ, -⟩ := FlatConnection.SUnModuli.Sanity.exists_centre_inv g
  exact ⟨μ.trans τ, not_preservesOrientation_trans Sg hg hμ hτ⟩

end Marking

section RankOne

open Surface.PunctureMarking

variable (Sg : Surface.ClosedOriented S g)

/-- Some marking preserves the orientation and lets every mapping class induce an automorphism
fixing the central generator. -/
theorem exists_preservesOrientation_induces (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ ∧
        ∀ φ, ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α := by
  obtain ⟨μ, hμ, hind⟩ := RankOne.exists_marking_disc_induces Sg hg p q
  exact ⟨μ, hμ, hind⟩

/-- Example: for `n = 1` the trivial action on the one flat line is the quantum representation of
the closed surface and of the classes fixing `p`. -/
theorem isQuantumRepresentation_one (hg : 2 ≤ g) {d : ZMod 1} (Q : QuantumModuli g 1 d) (k : ℕ+)
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation Sg.orientation μ)
    (hind : ∀ φ, ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) {P : Set S}
    [Fact (MarksPuncture p P d)] (hP : P ⊆ {p}) :
    Q.IsQuantumRepresentation k (RankOne.zeroOperator Q) Sg μ hg le_rfl hμ
        (RankOne.isProjectiveHitchinConnection_zero Q k) 1 hP ∧
      ∀ ρ, Q.IsQuantumRepresentation k (RankOne.zeroOperator Q) Sg μ hg le_rfl hμ
        (RankOne.isProjectiveHitchinConnection_zero Q k) ρ hP → ∀ φ, ρ φ = 1 := by
  have h1 : Q.IsQuantumRepresentation k (RankOne.zeroOperator Q) Sg μ hg le_rfl hμ
      (RankOne.isProjectiveHitchinConnection_zero Q k) 1 hP := by
    refine ⟨RankOne.hasFlatSections_zero Q k, fun φ => ?_, fun f _ α _ Ψ T => ?_, fun φ h hh => ?_⟩
    · obtain ⟨α, hα⟩ := hind φ
      exact ⟨α, hα, ⟨RankOne.identityLift Q α⟩⟩
    · refine ⟨RankOne.isCovariantConstant_translate Q T.2 α Ψ, ?_⟩
      exact Quotient.sound fun h hh => RankOne.flatSections_proportional Q T.2
        (RankOne.isCovariantConstant_translate Q T.2 α Ψ) h hh
    · refine ⟨LinearEquiv.refl ℂ _, fun x v w hv hw => ?_⟩
      obtain ⟨T, rfl, hT⟩ := hv
      obtain ⟨T', -, hT'⟩ := hw
      obtain ⟨a, ha⟩ := RankOne.flatSections_proportional Q T.2 T'.2 h hh
      exact ⟨a, by rw [← hT', ha, hT, LinearEquiv.refl_apply]⟩
  exact ⟨h1, fun ρ hρ φ => by rw [isQuantumRepresentation_unique hρ h1, MonoidHom.one_apply]⟩

/-- For `n = 1` asymptotic faithfulness fails: every class is a scalar at every level, also the
hyperelliptic involution, which is not the identity. -/
theorem exists_not_isAsymptoticallyFaithful_one (hg : 2 ≤ g) {d : ZMod 1}
    (Q : QuantumModuli g 1 d) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (hμ : MarkingPreservesOrientation Sg.orientation μ)
      (hρ : ∀ k, Q.IsQuantumRepresentation k (RankOne.zeroOperator Q) Sg μ hg le_rfl hμ
        (RankOne.isProjectiveHitchinConnection_zero Q k) 1 subset_rfl),
      ¬ Q.IsAsymptoticallyFaithful Sg μ hρ := by
  obtain ⟨H, -, hH⟩ := Surface.exists_isHyperellipticInvolution_orderOf_eq_two_of_one_le Sg
    (one_le_two.trans hg)
  obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p H
  obtain ⟨μ, hμ, hind⟩ := exists_preservesOrientation_induces Sg (two_pos.trans_le hg) p q
  refine ⟨μ, hμ, fun k => (isQuantumRepresentation_one Sg hg Q k hμ hind _).1,
    not_isAsymptoticallyFaithful ?_ (fun _ => φ) (fun _ => hφ) fun _ => rfl⟩
  rintro rfl
  norm_num at hH

/-- Example: on a closed oriented surface of genus two every marked puncture has a marking for
which the trivial action of its mapping class group is the quantum representation of the `SU(1)`
model at every level. -/
theorem exists_isQuantumRepresentation (Sg : Surface.ClosedOriented S 2) (p : S)
    (q : ({p}ᶜ : Set S)) :
    ∃ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2)
      (hμ : MarkingPreservesOrientation Sg.orientation μ), ∀ k,
      RankOne.quantumModuli.IsQuantumRepresentation k (RankOne.zeroOperator RankOne.quantumModuli)
        Sg μ le_rfl le_rfl hμ
        (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli k) 1
        (Set.empty_subset {p}) := by
  obtain ⟨μ, hμ, hind⟩ := exists_preservesOrientation_induces Sg Nat.two_pos p q
  exact ⟨μ, hμ, fun k => (isQuantumRepresentation_one Sg le_rfl _ k hμ hind _).1⟩

/-- Non-example: the model of `SU(1)` on the circle over a point, whose Verlinde fibres are not
zero, is not asymptotically faithful on a closed oriented surface of genus two. -/
theorem exists_not_isAsymptoticallyFaithful (Sg : Surface.ClosedOriented S 2) (p : S)
    (q : ({p}ᶜ : Set S)) :
    (∀ k h hh, RankOne.quantumModuli.verlindeFibre k h hh ≠ ⊥) ∧
      ∃ (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension 2)
        (hμ : MarkingPreservesOrientation Sg.orientation μ)
        (hρ : ∀ k, RankOne.quantumModuli.IsQuantumRepresentation k
          (RankOne.zeroOperator RankOne.quantumModuli) Sg μ le_rfl le_rfl hμ
          (RankOne.isProjectiveHitchinConnection_zero RankOne.quantumModuli k) 1 subset_rfl),
        ¬ RankOne.quantumModuli.IsAsymptoticallyFaithful Sg μ hρ :=
  ⟨RankOne.verlindeFibre_ne_bot, exists_not_isAsymptoticallyFaithful_one Sg le_rfl _ p q⟩

end RankOne

section Tracks

variable {X : Type*} [TopologicalSpace X]

/-- Homotopic paths stay so when their ends are renamed. -/
private theorem homotopic_cast {a b a' b' : X} (ha : a' = a) (hb : b' = b) {r s : Path a b}
    (h : r.Homotopic s) : (r.cast ha hb).Homotopic (s.cast ha hb) := by
  subst ha hb
  exact h

/-- An isotopy from `f` to the identity moves a loop to its image along the track of the base
point. -/
private theorem exists_track {F : ℝ → X ≃ₜ X} (hF : Continuous fun z : ℝ × X => F z.1 z.2)
    (f : X ≃ₜ X) (h0 : F 0 = f) (h1 : F 1 = 1) (x : X) :
    ∃ τ : Path (f x) x, ∀ γ : Path x x,
      ((γ.map f.continuous).trans τ).Homotopic (τ.trans γ) := by
  subst h0
  have hx : ∀ y, F 1 y = y := fun y => by rw [h1]; rfl
  let τ : Path (F 0 x) x :=
    { toFun := fun t => F (t : ℝ) x
      continuous_toFun := hF.comp (continuous_subtype_val.prodMk continuous_const)
      source' := rfl
      target' := hx x }
  refine ⟨τ, fun γ => ?_⟩
  let K : ℝ × ℝ → X := fun z => F z.1 (γ (Set.projIcc (0 : ℝ) 1 zero_le_one z.2))
  have hK : Continuous K := hF.comp
    (continuous_fst.prodMk (γ.continuous.comp (continuous_projIcc.comp continuous_snd)))
  have p0 : γ (Set.projIcc (0 : ℝ) 1 zero_le_one 0) = x := by
    rw [Set.projIcc_left]
    exact γ.source
  have p1 : γ (Set.projIcc (0 : ℝ) 1 zero_le_one 1) = x := by
    rw [Set.projIcc_right]
    exact γ.target
  let l1 : Path ((0, 0) : ℝ × ℝ) (0, 1) :=
    { toFun := fun t => (0, (t : ℝ))
      continuous_toFun := continuous_const.prodMk continuous_subtype_val
      source' := rfl
      target' := rfl }
  let l2 : Path ((0, 1) : ℝ × ℝ) (1, 1) :=
    { toFun := fun t => ((t : ℝ), 1)
      continuous_toFun := continuous_subtype_val.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let l3 : Path ((0, 0) : ℝ × ℝ) (1, 0) :=
    { toFun := fun t => ((t : ℝ), 0)
      continuous_toFun := continuous_subtype_val.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let l4 : Path ((1, 0) : ℝ × ℝ) (1, 1) :=
    { toFun := fun t => (1, (t : ℝ))
      continuous_toFun := continuous_const.prodMk continuous_subtype_val
      source' := rfl
      target' := rfl }
  have h := (SimplyConnectedSpace.paths_homotopic (l1.trans l2) (l3.trans l4)).map ⟨K, hK⟩
  have ha : F 0 x = K (0, 0) := congrArg (fun z => F 0 z) p0.symm
  have hb : x = K (1, 1) := ((hx _).trans p1).symm
  have e1 : (γ.map (F 0).continuous).trans τ = ((l1.trans l2).map hK).cast ha hb := by
    ext t
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact congrArg (fun z => F 0 (γ z)) (Set.projIcc_val zero_le_one _).symm
    · exact congrArg (fun z => F _ z) p1.symm
  have e2 : τ.trans γ = ((l3.trans l4).map hK).cast ha hb := by
    ext t
    simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact congrArg (fun z => F _ z) p0.symm
    · exact ((hx _).trans (congrArg (fun z => γ z) (Set.projIcc_val zero_le_one _))).symm
  rw [e1, e2]
  exact homotopic_cast ha hb h

/-- Changing the base point along another path conjugates by a loop. -/
private theorem homotopic_conj {a x : X} (δ τ : Path a x) (β : Path a a) (γ : Path x x)
    (h : (β.trans τ).Homotopic (τ.trans γ)) :
    (((δ.symm.trans β).trans δ).trans (δ.symm.trans τ)).Homotopic
      ((δ.symm.trans τ).trans γ) := by
  have s1 : (δ.trans (δ.symm.trans τ)).Homotopic τ :=
    (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc δ δ.symm τ⟩).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm δ⟩)
        (Path.Homotopic.refl τ)).trans ⟨Path.Homotopy.reflTrans τ⟩)
  exact Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
    ((Path.Homotopic.hcomp (Path.Homotopic.refl _) s1).trans
      (Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩
        ((Path.Homotopic.hcomp (Path.Homotopic.refl _) h).trans
          (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩))))

private theorem quotient_mk_eq {a b : X} {r s : Path a b} (h : r.Homotopic s) :
    Path.Homotopic.Quotient.mk r = Path.Homotopic.Quotient.mk s := by
  first
  | exact Quotient.sound (s := Path.Homotopic.setoid a b) h
  | exact Path.Homotopic.Quotient.eq.2 h
  | exact Quotient.sound h

private theorem concat_mk_eq {x : X} {r s : Path x x} (h : r.Homotopic s) :
    FundamentalGroup.Concat.mk r = FundamentalGroup.Concat.mk s :=
  congrArg (fun z => MulOpposite.op (FundamentalGroup.fromPath z)) (quotient_mk_eq h)

private theorem exists_concat_mk {x : X} (y : FundamentalGroup.Concat X x) :
    ∃ γ : Path x x, FundamentalGroup.Concat.mk γ = y := by
  first
  | exact FundamentalGroup.Concat.mk_surjective y
  | (obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath (MulOpposite.unop y))
     exact ⟨γ, congrArg (fun z => MulOpposite.op (FundamentalGroup.fromPath z)) hγ⟩)
  | (obtain ⟨γ, hγ⟩ := Quot.exists_rep (FundamentalGroup.toPath (MulOpposite.unop y))
     exact ⟨γ, congrArg MulOpposite.op hγ⟩)

private theorem concat_mk_mul {x : X} (r s : Path x x) :
    FundamentalGroup.Concat.mk r * FundamentalGroup.Concat.mk s =
      FundamentalGroup.Concat.mk (r.trans s) := by
  first
  | rfl
  | exact (FundamentalGroup.Concat.mk_trans r s).symm
  | exact FundamentalGroup.Concat.mk_mul_mk r s
  | (simp [FundamentalGroup.Concat.mk]; done)

/-- A homeomorphism acts on loops by its images, brought back along the path `δ`. -/
private theorem mulAut_concat_mk (f : X ≃ₜ X) {x : X} (δ : Path (f x) x) (γ : Path x x) :
    f.mulAutFundamentalGroup δ (FundamentalGroup.Concat.mk γ) =
      FundamentalGroup.Concat.mk ((δ.symm.trans (γ.map f.continuous)).trans δ) := by
  have h : (δ.symm.trans ((γ.map f.continuous).trans δ)).Homotopic
      ((δ.symm.trans (γ.map f.continuous)).trans δ) :=
    Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩
  first
  | rfl
  | exact concat_mk_eq h
  | (let D : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk x :=
       Path.Homotopic.Quotient.mk δ
     let G : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f x) :=
       Path.Homotopic.Quotient.mk (γ.map f.continuous)
     have h1 := congrArg (fun z => CategoryTheory.CategoryStruct.comp z
       (CategoryTheory.CategoryStruct.comp G D)) (CategoryTheory.Groupoid.inv_eq_inv D).symm
     exact (congrArg MulOpposite.op h1).trans (concat_mk_eq h))
  | exact Homeomorph.mulAutFundamentalGroup_mk f δ γ
  | (simp [Homeomorph.mulAutFundamentalGroup]; done)
  | (unfold Homeomorph.mulAutFundamentalGroup
     try unfold FundamentalGroup.fundamentalGroupMulEquivOfPath)

/-- A continuous map sends the class of a loop to that of its image. -/
private theorem mapOfEq_mk {A : Set X} (f : C(A, X)) {x : A} (r : Path x x) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (r.map f.continuous)) := by
  first
  | rfl
  | exact FundamentalGroup.mapOfEq_apply f rfl r
  | exact FundamentalGroup.mapOfEq_apply ..
  | (let G : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f x) :=
       Path.Homotopic.Quotient.mk (r.map f.continuous)
     have h1 : CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id _)
         (CategoryTheory.CategoryStruct.comp G (CategoryTheory.CategoryStruct.id _)) = G :=
       (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _)
     exact h1)
  | (let G : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f x) :=
       Path.Homotopic.Quotient.mk (r.map f.continuous)
     have h1 : CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp
         (CategoryTheory.CategoryStruct.id _) G) (CategoryTheory.CategoryStruct.id _) = G :=
       (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _)
     exact h1)
  | (let G : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (f x) :=
       Path.Homotopic.Quotient.mk (r.map f.continuous)
     have h1 : CategoryTheory.CategoryStruct.comp
         (CategoryTheory.inv (CategoryTheory.CategoryStruct.id (FundamentalGroupoid.mk (f x))))
         (CategoryTheory.CategoryStruct.comp G (CategoryTheory.CategoryStruct.id _)) = G := by
       rw [CategoryTheory.IsIso.inv_id, CategoryTheory.Category.id_comp,
         CategoryTheory.Category.comp_id]
     exact h1)
  | (rw [FundamentalGroup.mapOfEq_apply]; rfl)
  | (simp [FundamentalGroup.mapOfEq]; done)
  | (simp [FundamentalGroup.mapOfEq]; rfl)
  | (simp [FundamentalGroup.mapOfEq, CategoryTheory.Iso.conj_apply]; rfl)
  | unfold FundamentalGroup.mapOfEq

end Tracks

section Descent

open Surface.PunctureMarking

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g n : ℕ} {Q : QuantumModuli g n (0 : ZMod n)} {k : ℕ+}
  {u : OperatorFamily Q}
  {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
  {hg : 2 ≤ g} {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ}
  {hc : Q.IsProjectiveHitchinConnection k u}
  {ρ : Surface.Mod Sg.orientation ({p} : Set S) →*
    Equiv.Perm (Q.FlatProjectiveSection k u hc)}

/-- A diffeomorphism fixing the puncture that is isotopic to the identity of the closed surface acts
on the surface group by a conjugation. -/
private theorem exists_conj_aut (hl : LiesOver μ m)
    (f : Surface.diffeoGroup Sg.orientation ({p} : Set S)) {F : ℝ → S ≃ₜ S}
    (hF : Continuous fun z : ℝ × S => F z.1 z.2) (h0 : F 0 = f.1) (h1 : F 1 = 1) :
    ∀ hf (δ : Path (Surface.puncturedHomeo f q) q), ∃ c, ∀ y : FundamentalGroup.Concat _ q,
      SurfaceGroupExtension.toSurfaceGroup g
          (μ (Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f.1 hf δ
            (QuotientGroup.mk y))) =
        c * SurfaceGroupExtension.toSurfaceGroup g (μ (QuotientGroup.mk y)) * c⁻¹ := by
  intro hf δ
  obtain ⟨τ, hτ⟩ := exists_track hF f.1 h0 h1 q.1
  let δ' : Path (f.1 q.1) q.1 := δ.map continuous_subtype_val
  let C : FundamentalGroup.Concat S q.1 := FundamentalGroup.Concat.mk (δ'.symm.trans τ)
  refine ⟨m C, fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := exists_concat_mk y
  have hmap : ∀ r : Path q q, SurfaceGroupExtension.toSurfaceGroup g
      (μ (QuotientGroup.mk (FundamentalGroup.Concat.mk r))) =
        m (FundamentalGroup.Concat.mk (r.map continuous_subtype_val)) := fun r =>
    (hl _).trans (by
      have h := congrArg (fun z : FundamentalGroup S q.1 => m (MulOpposite.op z))
        (mapOfEq_mk (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set S), S)) r)
      exact h)
  have hA : Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f.1 hf δ
      (QuotientGroup.mk (FundamentalGroup.Concat.mk γ)) =
        QuotientGroup.mk (FundamentalGroup.Concat.mk
          ((δ.symm.trans (γ.map (Surface.puncturedHomeo f).continuous)).trans δ)) :=
    congrArg (fun z => (QuotientGroup.mk z : Surface.PuncturedExtension p q))
      (mulAut_concat_mk (Surface.puncturedHomeo f) δ γ)
  let γ' : Path q.1 q.1 := γ.map continuous_subtype_val
  let β : Path (f.1 q.1) (f.1 q.1) := γ'.map f.1.continuous
  have eβ : ((δ.symm.trans (γ.map (Surface.puncturedHomeo f).continuous)).trans δ).map
      continuous_subtype_val = (δ'.symm.trans β).trans δ' := by
    first
    | exact (Path.map_trans _ _ _).trans
        (congrArg (fun z => Path.trans z δ') (Path.map_trans _ _ _))
    | (rw [Path.map_trans, Path.map_trans]; rfl)
    | (ext t
       simp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
       split_ifs <;> rfl)
  have hk : FundamentalGroup.Concat.mk ((δ'.symm.trans β).trans δ') * C =
      C * FundamentalGroup.Concat.mk γ' :=
    (concat_mk_mul _ _).trans ((concat_mk_eq (homotopic_conj δ' τ β γ' (hτ γ'))).trans
      (concat_mk_mul _ _).symm)
  have hk' : m (FundamentalGroup.Concat.mk ((δ'.symm.trans β).trans δ')) * m C =
      m C * m (FundamentalGroup.Concat.mk γ') :=
    (map_mul m _ _).symm.trans ((congrArg m hk).trans (map_mul m _ _))
  exact (congrArg (fun z => SurfaceGroupExtension.toSurfaceGroup g (μ z)) hA).trans
    ((hmap _).trans ((congrArg (fun z => m (FundamentalGroup.Concat.mk z)) eβ).trans
      ((eq_mul_inv_iff_mul_eq.2 hk').trans
        (congrArg (fun z => m C * z * (m C)⁻¹) (hmap γ).symm))))

/-- A push of the puncture induces a conjugation of the surface group. -/
private theorem covers_conj_of_push (hl : LiesOver μ m)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    (hφ : ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)))
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ c, ∀ x, SurfaceGroupExtension.toSurfaceGroup g (α.1 x) =
      c * SurfaceGroupExtension.toSurfaceGroup g x * c⁻¹ := by
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨f, f₀, e, rfl, h1⟩ := hφ
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := (QuotientGroup.eq_one_iff f₀).1 h1
  change Surface.diffeoExtensionClass Sg μ f = _ at hα
  unfold Surface.diffeoExtensionClass at hα
  obtain ⟨b, hb⟩ := QuotientGroup.eq.1 hα
  have hb' := eq_inv_mul_iff_mul_eq.1 hb
  obtain ⟨c, hc⟩ := exists_conj_aut hl f hFs.continuous (hF0.trans e) hF1
    (by first | exact fun _ => rfl | (intros; rfl))
    (PathConnectedSpace.somePath (Surface.puncturedHomeo f q) q)
  refine ⟨c * SurfaceGroupExtension.toSurfaceGroup g b, fun x => ?_⟩
  have hx := DFunLike.congr_fun hb' x
  obtain ⟨y', hy'⟩ := μ.surjective (b * x * b⁻¹)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y'
  have h2 := hc y
  rw [hy'] at h2
  refine (congrArg (SurfaceGroupExtension.toSurfaceGroup g) ?_).trans (h2.trans ?_)
  · refine hx.symm.trans ?_
    have e' : μ.symm (b * x * b⁻¹) = QuotientGroup.mk y := by
      rw [← hy', MulEquiv.symm_apply_apply]
    rw [← e']
    rfl
  · simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]

/-- A push of the puncture induces a conjugation up to powers of the central generator. -/
private theorem exists_conj_of_push (hμ' : MarkingPreservesOrientation Sg.orientation μ)
    (hl : LiesOver μ m) {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    (hφ : ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)))
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ b : SurfaceGroupExtension g, ∀ x, ∃ i : ℤ,
      α.1 x = b * x * b⁻¹ * SurfaceGroupExtension.centre g ^ i := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨c, hc⟩ := covers_conj_of_push hl hφ hα
  have hs : Function.Surjective (SurfaceGroupExtension.toSurfaceGroup g) := by
    refine MonoidHom.range_eq_top.1 (top_le_iff.1
      ((PresentedGroup.closure_range_of _).symm.le.trans ((Subgroup.closure_le _).2 ?_)))
    rintro _ ⟨x, rfl⟩
    exact ⟨PresentedGroup.of (some x), PresentedGroup.toGroup.of _⟩
  obtain ⟨b, rfl⟩ := hs c
  obtain ⟨D, c', δ, hD, h0, -, hc', e⟩ := hμ'
  refine ⟨b, fun x => ?_⟩
  have hz : SurfaceGroupExtension.toSurfaceGroup g ((b * x * b⁻¹)⁻¹ * α.1 x) = 1 := by
    rw [map_mul, map_inv, hc x, map_mul, map_mul, map_inv, inv_mul_cancel]
  obtain ⟨y', hy'⟩ := μ.surjective ((b * x * b⁻¹)⁻¹ * α.1 x)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y'
  have hk := m.injective ((hl y).symm.trans
    ((congrArg (SurfaceGroupExtension.toSurfaceGroup g) hy').trans (hz.trans (map_one m).symm)))
  have hy : y ∈ Surface.punctureKernel p q := by
    first
    | exact hk
    | exact MonoidHom.mem_ker.2 hk
  have hmk : (QuotientGroup.mk y : Surface.PuncturedExtension p q) ∈
      Subgroup.zpowers (QuotientGroup.mk (loopClass c' δ)) := by
    first
    | exact Surface.PuncturedExtension.mk_mem_zpowers hD h0 c' hc' δ hy
    | exact Surface.PuncturedExtension.Sanity.mk_mem_zpowers hD h0 c' hc' δ hy
    | exact Surface.mk_mem_zpowers hD h0 c' hc' δ hy
    | exact Surface.PunctureKernel.mk_mem_zpowers hD h0 c' hc' δ hy
    | exact Surface.PunctureLoop.mk_mem_zpowers hD h0 c' hc' δ hy
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hmk
  refine ⟨i, ?_⟩
  rw [← e, ← map_zpow, hi, hy', mul_inv_cancel_left]

/-- For `d = 0` the pushes of the puncture fix every flat line: on Teichmüller space they compose
with a conjugation, and they fix the moduli space. -/
private theorem fixesFlatLines_of_push (hμ' : MarkingPreservesOrientation Sg.orientation μ)
    (hl : LiesOver μ m) (hu' : Q.IsHitchinOperator k u)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    (hφ : ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)))
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    Q.FixesFlatLines k u hu' α := by
  obtain ⟨b, hb⟩ := exists_conj_of_push hμ' hl hφ hα
  have hm : ∀ x : SpecialUnitaryModuli g n (0 : ZMod n),
      α • x = FlatConnection.SUnModuli.Sanity.innerCentreAut g b • x := by
    intro x
    obtain ⟨r, rfl⟩ := Quot.exists_rep x
    have h1 : PresentedGroup.toGroup r.2.1 (SurfaceGroupExtension.centre g) = 1 := by
      change PresentedGroup.toGroup r.2.1 (PresentedGroup.of none) = 1
      rw [PresentedGroup.toGroup.of]
      refine r.2.2.trans ?_
      first
      | exact congrArg Subtype.val (map_one (specialUnitaryCentre n))
      | (simp; done)
      | (simp [specialUnitaryCentre]; done)
      | (ext; simp [specialUnitaryCentre])
    have key : α • r = FlatConnection.SUnModuli.Sanity.innerCentreAut g b • r := by
      refine Subtype.ext (funext fun o => ?_)
      obtain ⟨i, hi⟩ := hb (α.1.symm (PresentedGroup.of o))
      have hz : ∀ a, a * SurfaceGroupExtension.centre g ^ i =
          SurfaceGroupExtension.centre g ^ i * a :=
        Subgroup.mem_center_iff.1
          (Subgroup.zpow_mem _ (FlatConnection.SUnModuli.Sanity.centre_mem_center g) i)
      have e : (FlatConnection.SUnModuli.Sanity.innerCentreAut g b).1.symm (PresentedGroup.of o) =
          α.1.symm (PresentedGroup.of o) * SurfaceGroupExtension.centre g ^ i := by
        refine (MulEquiv.symm_apply_eq _).2
          (((MulEquiv.apply_symm_apply α.1 _).symm.trans hi).trans ?_)
        change b * α.1.symm (PresentedGroup.of o) * b⁻¹ * SurfaceGroupExtension.centre g ^ i =
          b * (α.1.symm (PresentedGroup.of o) * SurfaceGroupExtension.centre g ^ i) * b⁻¹
        rw [mul_assoc, hz b⁻¹]
        simp only [mul_assoc]
      change PresentedGroup.toGroup r.2.1 (α.1.symm (PresentedGroup.of o)) =
        PresentedGroup.toGroup r.2.1
          ((FlatConnection.SUnModuli.Sanity.innerCentreAut g b).1.symm (PresentedGroup.of o))
      rw [e, map_mul, map_zpow, h1, one_zpow, mul_one]
    exact congrArg (Quot.mk _) key
  obtain ⟨Ψ, hΨ⟩ := fixesFlatLines_innerAut hu' b
  refine ⟨{ Ψ with rel_proj := fun r => (Ψ.rel_proj r).trans (hm _).symm }, fun T hT τ hτ => ?_⟩
  have e : τ.comp α.1.toMonoidHom =
      τ.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g b).1.toMonoidHom :=
    MonoidHom.ext fun x => by
      obtain ⟨i, hi⟩ := hb x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi, map_mul, map_zpow]
      rw [show τ (SurfaceGroupExtension.centre g) = 1 from hτ.1]
      simp [FlatConnection.SUnModuli.Sanity.innerCentreAut]
  obtain ⟨a, ha, h⟩ := hΨ T hT τ hτ
  exact ⟨a, ha, (congrArg (fun σ => T σ ∘ Ψ.restrict.symm) e).trans h⟩

/-- For `d = 0` the representation descends to the mapping class group of the closed surface:
classes over one class act alike. -/
theorem apply_eq_of_forgetsTo (hl : LiesOver μ m)
    (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    {φ φ' : Surface.Mod Sg.orientation ({p} : Set S)}
    {a : Surface.Mod Sg.orientation (∅ : Set S)} (hφ : ForgetsTo φ a) (hφ' : ForgetsTo φ' a) :
    ρ φ = ρ φ' := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
  obtain ⟨f', f₀', hf', rfl, e⟩ := hφ'
  have h1 : ForgetsTo (QuotientGroup.mk (f⁻¹ * f') : Surface.Mod Sg.orientation ({p} : Set S))
      (1 : Surface.Mod Sg.orientation (∅ : Set S)) :=
    ⟨f⁻¹ * f', f₀⁻¹ * f₀', by simp [hf, hf'], rfl, by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_mul_cancel]⟩
  obtain ⟨α, hα, -⟩ := h.2.1 (QuotientGroup.mk (f⁻¹ * f'))
  obtain ⟨Ψ, hΨ⟩ := fixesFlatLines_of_push hμ hl hc.toIsHitchinOperator h1 hα
  have hone : ρ (QuotientGroup.mk (f⁻¹ * f')) = 1 := (apply_eq_one_iff h hα Ψ).2 ⟨Ψ, hΨ⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, inv_mul_eq_one] at hone
  exact hone

/-- So for `d = 0` the mapping class group of the closed surface has exactly one quantum
representation as soon as the classes fixing `p` have one. -/
theorem existsUnique_descended (hl : LiesOver μ m)
    (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ) :
    ∃! ρ₀, Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ₀ (Set.empty_subset {p}) := by
  choose s hs using exists_forgetsTo Sg p
  let ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hc) :=
    MonoidHom.mk' (fun φ₀ => ρ (s φ₀)) fun a b => by
      rw [← map_mul]
      exact apply_eq_of_forgetsTo hl h (hs _) ((SharedLemmasB.ForgottenPoint.forgetsTo_iff _ _).2 (by
        rw [map_mul, (SharedLemmasB.ForgottenPoint.forgetsTo_iff _ _).1 (hs a),
          (SharedLemmasB.ForgottenPoint.forgetsTo_iff _ _).1 (hs b)]))
  have e : ρ₀.comp (StableMappingClass.forgetMarked Sg.orientation {p}) = ρ :=
    MonoidHom.ext fun φ =>
      apply_eq_of_forgetsTo hl h (hs _) ((SharedLemmasB.ForgottenPoint.forgetsTo_iff φ _).2 rfl)
  have h₀ := isQuantumRepresentation_empty_iff.2 (e ▸ h)
  exact ⟨ρ₀, h₀, fun _ h' => isQuantumRepresentation_unique h' h₀⟩

end Descent

section Closed

variable {hg : 2 ≤ g} {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ}
  [Fact (MarksPuncture p (∅ : Set S) d)]

/-- Where the mapping class group of the closed surface has a quantum representation, that of the
classes fixing `p` is its composite with forgetting `p`. -/
theorem apply_eq_apply_of_forgetsTo {hc : Q.IsProjectiveHitchinConnection k u}
    {ρ : Surface.Mod Sg.orientation ({p} : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}
    {ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}
    (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ)
    (h₀ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ₀ (Set.empty_subset _))
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {φ₀ : Surface.Mod Sg.orientation (∅ : Set S)}
    (hφ : ForgetsTo φ φ₀) : ρ φ = ρ₀ φ₀ := by
  rw [isQuantumRepresentation_unique h (isQuantumRepresentation_empty_iff.1 h₀),
    ← (SharedLemmasB.ForgottenPoint.forgetsTo_iff _ _).1 hφ]
  rfl

/-- Then the pushes of `p`, which are trivial in that group, fix every flat line.  They need not for
`d ≠ 0`, where they move points of the moduli space, and the classes fixing `p` act alone. -/
theorem fixesFlatLines_of_closed {hc : Q.IsProjectiveHitchinConnection k u}
    {ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}
    (h₀ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ₀ (Set.empty_subset _))
    {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    (hφ : ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)))
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) : FixesFlatLines hc.toIsHitchinOperator α :=
  have h := isQuantumRepresentation_empty_iff.1 h₀
  (apply_eq_one_iff h hα Ψ).1 <| (apply_eq_apply_of_forgetsTo h h₀ hφ).trans (map_one ρ₀)

/-- For representations `ρ₀ k` of the mapping class group of the closed surface itself asymptotic
faithfulness says that their kernels meet in the identity alone. -/
theorem isAsymptoticallyFaithful_closed_iff {v : ℕ+ → OperatorFamily Q}
    {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}
    {ρ₀ : ∀ k, Surface.Mod Sg.orientation (∅ : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ₀ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ₀ k)
      (Set.empty_subset _)) :
    Q.IsAsymptoticallyFaithful Sg μ hρ₀ ↔ ⨅ k, (ρ₀ k).ker = ⊥ := by
  refine (forall_congr' fun φ₀ => ?_).trans (Subgroup.eq_bot_iff_forall _).symm
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, exists_diffeoGroup_empty_iff, forall_eq]
  rw [← not_imp_not, not_exists_not, not_not]

/-- Where these exist, the classes fixing `p` give the same property. -/
theorem isAsymptoticallyFaithful_iff_closed {v : ℕ+ → OperatorFamily Q}
    {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}
    {ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    {ρ₀ : ∀ k, Surface.Mod Sg.orientation (∅ : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k) subset_rfl)
    (hρ₀ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ₀ k)
      (Set.empty_subset _)) :
    Q.IsAsymptoticallyFaithful Sg μ hρ ↔ Q.IsAsymptoticallyFaithful Sg μ hρ₀ := by
  refine forall_congr' fun φ₀ => imp_congr_right fun _ => exists_congr fun k => ?_
  have h {φ} (hφ : ForgetsTo φ φ₀) := apply_eq_apply_of_forgetsTo (hρ k) (hρ₀ k) hφ
  simp only [exists_diffeoGroup_empty_iff, forall_eq]
  obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p φ₀
  exact ⟨fun H => h hφ ▸ H φ hφ, fun H φ hφ => h hφ ▸ H⟩

end Closed

section CrossingCurves

open Surface

/-- The factor of the two holes in the equation of the standard surface of genus two. -/
private def holes (x y : ℝ) : ℝ :=
  ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)

private theorem mem_standard_two {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ standard 2 ↔ r 2 ^ 2 = (1 - r 0 ^ 2 - r 1 ^ 2) * holes (r 0) (r 1) := by
  have e : (r ∈ standard 2) = (r 2 ^ 2 = (1 - r 0 ^ 2 - r 1 ^ 2) * ∏ i : Fin 2,
      ((r 0 - (-1 + (2 * ((i : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))) ^ 2 + r 1 ^ 2 -
        (1 / (3 * ((2 : ℕ) : ℝ))) ^ 2)) := rfl
  have h0 : (((0 : Fin 2) : ℕ) : ℝ) = 0 := by simp
  have h1 : (((1 : Fin 2) : ℕ) : ℝ) = 1 := by simp
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have h : ∏ i : Fin 2, ((r 0 - (-1 + (2 * ((i : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ))) ^ 2 + r 1 ^ 2 -
      (1 / (3 * ((2 : ℕ) : ℝ))) ^ 2) = holes (r 0) (r 1) := by
    rw [Fin.prod_univ_two, h0, h1, h2]
    unfold holes
    ring
  rw [e, h]

private theorem standard_ext {r s : standard 2} (h0 : r.1 0 = s.1 0) (h1 : r.1 1 = s.1 1)
    (h2 : r.1 2 = s.1 2) : r = s := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  exacts [h0, h1, h2]

private theorem continuous_triple {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => (!₂[a x, b x, c x] : EuclideanSpace ℝ (Fin 3)) := by
  have h : Continuous fun x => (![a x, b x, c x] : Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [ha, hb, hc]
  first
  | exact (PiLp.continuous_toLp 2 _).comp h
  | exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

private theorem continuous_coord (i : Fin 3) : Continuous fun r : standard 2 => r.1 i := by
  first
  | exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  | fun_prop

private theorem continuous_circle : Continuous fun w : Circle => (w : ℂ) := by
  first
  | exact continuous_subtype_val
  | exact continuous_induced_dom
  | fun_prop

private theorem circle_sq (w : Circle) : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  linear_combination h

private theorem exists_circle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ w : Circle, (w : ℂ).re = a ∧ (w : ℂ).im = b := by
  have h2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change a * a + b * b = 1
    linear_combination h
  exact ⟨⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2)⟩, rfl, rfl⟩

private theorem circle_ext {w w' : Circle} (h : (w : ℂ).re = (w' : ℂ).re)
    (h' : (w : ℂ).im = (w' : ℂ).im) : w = w' :=
  Circle.ext (Complex.ext h h')

/-- The outer circle of the standard surface. -/
private theorem exists_outer : ∃ γ : Circle → standard 2, Topology.IsEmbedding γ ∧
    ∀ r, r ∈ Set.range γ ↔ r.1 0 ^ 2 + r.1 1 ^ 2 = 1 ∧ r.1 2 = 0 := by
  have h (w : Circle) :
      (!₂[(w : ℂ).re, (w : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
    refine mem_standard_two.2 ?_
    change (0 : ℝ) ^ 2 = (1 - (w : ℂ).re ^ 2 - (w : ℂ).im ^ 2) * holes (w : ℂ).re (w : ℂ).im
    rw [show 1 - (w : ℂ).re ^ 2 - (w : ℂ).im ^ 2 = 0 by linarith [circle_sq w], zero_mul]
    norm_num
  have hcont : Continuous fun w : Circle =>
      (!₂[(w : ℂ).re, (w : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) :=
    continuous_triple (Complex.continuous_re.comp continuous_circle)
      (Complex.continuous_im.comp continuous_circle) continuous_const
  refine ⟨fun w => ⟨_, h w⟩, ((hcont.subtype_mk h).isClosedEmbedding ?_).isEmbedding,
    fun r => ⟨?_, ?_⟩⟩
  · intro w w' e
    exact circle_ext (congrArg (fun r : standard 2 => r.1 0) e)
      (congrArg (fun r : standard 2 => r.1 1) e)
  · rintro ⟨w, rfl⟩
    exact ⟨circle_sq w, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hr, hi⟩ := exists_circle h1
    exact ⟨w, standard_ext hr hi h2.symm⟩

/-- The positive factor of the equation along the arc between a hole and the outer circle. -/
private def arcFactor (x : ℝ) : ℝ := (1 + x) * ((x - 1 / 3) * ((x + 1 / 3) * (x + 2 / 3)))

private theorem arcFactor_pos {x : ℝ} (h : 2 / 3 ≤ x) : 0 < arcFactor x :=
  mul_pos (by linarith) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))

private theorem continuous_arcFactor : Continuous arcFactor := by
  unfold arcFactor
  fun_prop

private theorem arc_eq {a b s : ℝ} (h : a ^ 2 + b ^ 2 = 1) (hs : s ^ 2 = arcFactor (5 / 6 + a / 6)) :
    (b / 6 * s) ^ 2 = (1 - (5 / 6 + a / 6) ^ 2 - 0 ^ 2) * holes (5 / 6 + a / 6) 0 := by
  rw [mul_pow, hs]
  unfold arcFactor holes
  linear_combination (1 / 36) * ((1 + (5 / 6 + a / 6)) * (((5 / 6 + a / 6) - 1 / 3) *
    (((5 / 6 + a / 6) + 1 / 3) * ((5 / 6 + a / 6) + 2 / 3)))) * h

private theorem arc_le (w : Circle) : 2 / 3 ≤ 5 / 6 + (w : ℂ).re / 6 := by
  have h : -1 ≤ (w : ℂ).re := by nlinarith [circle_sq w, sq_nonneg (w : ℂ).im]
  linarith

/-- The closed curve over the arc between a hole and the outer circle. -/
private theorem exists_inner : ∃ γ : Circle → standard 2, Topology.IsEmbedding γ ∧
    ∀ r, r ∈ Set.range γ ↔ r.1 1 = 0 ∧ 2 / 3 ≤ r.1 0 := by
  have h (w : Circle) : (!₂[5 / 6 + (w : ℂ).re / 6, 0,
      (w : ℂ).im / 6 * Real.sqrt (arcFactor (5 / 6 + (w : ℂ).re / 6))] :
        EuclideanSpace ℝ (Fin 3)) ∈ standard 2 :=
    mem_standard_two.2 (arc_eq (circle_sq w) (Real.sq_sqrt (arcFactor_pos (arc_le w)).le))
  have hre : Continuous fun w : Circle => (w : ℂ).re :=
    Complex.continuous_re.comp continuous_circle
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_circle
  have hx : Continuous fun w : Circle => 5 / 6 + (w : ℂ).re / 6 :=
    continuous_const.add (hre.div_const 6)
  have hcont : Continuous fun w : Circle => (!₂[5 / 6 + (w : ℂ).re / 6, 0,
      (w : ℂ).im / 6 * Real.sqrt (arcFactor (5 / 6 + (w : ℂ).re / 6))] :
        EuclideanSpace ℝ (Fin 3)) :=
    continuous_triple hx continuous_const
      ((him.div_const 6).mul (Real.continuous_sqrt.comp (continuous_arcFactor.comp hx)))
  refine ⟨fun w => ⟨_, h w⟩, ((hcont.subtype_mk h).isClosedEmbedding ?_).isEmbedding,
    fun r => ⟨?_, ?_⟩⟩
  · intro w w' e
    have e0 : 5 / 6 + (w : ℂ).re / 6 = 5 / 6 + (w' : ℂ).re / 6 :=
      congrArg (fun r : standard 2 => r.1 0) e
    have e2 : (w : ℂ).im / 6 * Real.sqrt (arcFactor (5 / 6 + (w : ℂ).re / 6)) =
        (w' : ℂ).im / 6 * Real.sqrt (arcFactor (5 / 6 + (w' : ℂ).re / 6)) :=
      congrArg (fun r : standard 2 => r.1 2) e
    rw [e0] at e2
    have e3 := mul_right_cancel₀ (Real.sqrt_pos.2 (arcFactor_pos (arc_le w'))).ne' e2
    exact circle_ext (by linarith) (by linarith)
  · rintro ⟨w, rfl⟩
    exact ⟨rfl, arc_le w⟩
  · rintro ⟨h1, h2⟩
    have hG := arcFactor_pos h2
    have hs := Real.sq_sqrt hG.le
    have hs0 := (Real.sqrt_pos.2 hG).ne'
    have hr := mem_standard_two.1 r.2
    rw [h1] at hr
    have hz : 36 * r.1 2 ^ 2 = (1 - (6 * r.1 0 - 5) ^ 2) * arcFactor (r.1 0) := by
      rw [hr]
      unfold holes arcFactor
      ring
    have hv : (6 * r.1 2 / Real.sqrt (arcFactor (r.1 0))) ^ 2 = 1 - (6 * r.1 0 - 5) ^ 2 := by
      rw [div_pow, hs, div_eq_iff hG.ne']
      linear_combination hz
    obtain ⟨w, hre', him'⟩ := exists_circle
      (a := 6 * r.1 0 - 5) (b := 6 * r.1 2 / Real.sqrt (arcFactor (r.1 0))) (by linarith)
    have ex : 5 / 6 + (w : ℂ).re / 6 = r.1 0 := by
      rw [hre']
      ring
    refine ⟨w, standard_ext ex h1.symm ?_⟩
    change (w : ℂ).im / 6 * Real.sqrt (arcFactor (5 / 6 + (w : ℂ).re / 6)) = r.1 2
    rw [ex, him']
    field_simp

private def capL (s t : ℝ) : ℝ := Real.sqrt (1 / (1 + 3 * (s ^ 2 + t ^ 2)))

private def capX (s t : ℝ) : ℝ :=
  Real.sqrt ((1 + 2 * (s ^ 2 + t ^ 2)) / (1 + 3 * (s ^ 2 + t ^ 2)))

private theorem capL_pos (s t : ℝ) : 0 < capL s t := Real.sqrt_pos.2 (by positivity)

private theorem capX_pos (s t : ℝ) : 0 < capX s t := Real.sqrt_pos.2 (by positivity)

private theorem capL_sq (s t : ℝ) : capL s t ^ 2 * (1 + 3 * (s ^ 2 + t ^ 2)) = 1 := by
  unfold capL
  rw [Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

private theorem capX_sq (s t : ℝ) :
    capX s t ^ 2 * (1 + 3 * (s ^ 2 + t ^ 2)) = 1 + 2 * (s ^ 2 + t ^ 2) := by
  unfold capX
  rw [Real.sq_sqrt (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

private theorem cap_sub (s t : ℝ) : 3 * capX s t ^ 2 - 2 = capL s t ^ 2 :=
  mul_right_cancel₀ (show (1 + 3 * (s ^ 2 + t ^ 2) : ℝ) ≠ 0 by positivity)
    (by linear_combination 3 * capX_sq s t - capL_sq s t)

private theorem cap_eq (s t : ℝ) :
    1 - capX s t ^ 2 - (t * capL s t) ^ 2 = (s * capL s t) ^ 2 :=
  mul_right_cancel₀ (show (1 + 3 * (s ^ 2 + t ^ 2) : ℝ) ≠ 0 by positivity)
    (by linear_combination -capX_sq s t - (s ^ 2 + t ^ 2) * capL_sq s t)

private theorem capL_eq {s t x D : ℝ} (hD0 : 0 < D) (hD : D ^ 2 = 3 * x ^ 2 - 2)
    (h : (s ^ 2 + t ^ 2) * D ^ 2 = 1 - x ^ 2) : capL s t = D := by
  have e : 1 / (1 + 3 * (s ^ 2 + t ^ 2)) = D ^ 2 := by
    rw [div_eq_iff (by positivity)]
    linear_combination -3 * h - hD
  unfold capL
  rw [e, Real.sqrt_sq hD0.le]

private theorem capX_eq {s t x D : ℝ} (hx : 0 < x) (hD0 : 0 < D) (hD : D ^ 2 = 3 * x ^ 2 - 2)
    (h : (s ^ 2 + t ^ 2) * D ^ 2 = 1 - x ^ 2) : capX s t = x := by
  have e : (1 + 2 * (s ^ 2 + t ^ 2)) / (1 + 3 * (s ^ 2 + t ^ 2)) = x ^ 2 := by
    rw [div_eq_iff (by positivity)]
    exact mul_right_cancel₀ (pow_ne_zero 2 hD0.ne')
      (by linear_combination (2 - 3 * x ^ 2) * h + (1 - x ^ 2) * hD)
  unfold capX
  rw [e, Real.sqrt_sq hx.le]

private theorem holes_pos {x : ℝ} (y : ℝ) (hx : 0 < x) (h : 2 < 3 * x ^ 2) : 0 < holes x y := by
  have h1 : 4 / 5 < x := by nlinarith
  unfold holes
  refine mul_pos ?_ ?_
  · nlinarith [sq_nonneg y, sq_nonneg x]
  · nlinarith [sq_nonneg y, sq_nonneg (x - 4 / 5)]

private theorem continuous_holes : Continuous fun z : ℝ × ℝ => holes z.1 z.2 := by
  unfold holes
  fun_prop

private theorem two_lt_cap (s t : ℝ) : 2 < 3 * capX s t ^ 2 := by
  have h := cap_sub s t
  have h' := pow_pos (capL_pos s t) 2
  linarith

private theorem cap_mem (z : ℝ × ℝ) : (!₂[capX z.1 z.2, z.2 * capL z.1 z.2,
    z.1 * capL z.1 z.2 * Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2))] :
      EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  refine mem_standard_two.2 ?_
  change (z.1 * capL z.1 z.2 * Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2))) ^ 2 =
    (1 - capX z.1 z.2 ^ 2 - (z.2 * capL z.1 z.2) ^ 2) *
      holes (capX z.1 z.2) (z.2 * capL z.1 z.2)
  rw [mul_pow, Real.sq_sqrt (holes_pos _ (capX_pos _ _) (two_lt_cap _ _)).le, cap_eq]

/-- Coordinates of the standard surface about the point where the two curves meet. -/
private def capMap (z : ℝ × ℝ) : standard 2 := ⟨_, cap_mem z⟩

private def capInv (r : standard 2) : ℝ × ℝ :=
  (r.1 2 / (Real.sqrt (holes (r.1 0) (r.1 1)) * Real.sqrt (3 * r.1 0 ^ 2 - 2)),
    r.1 1 / Real.sqrt (3 * r.1 0 ^ 2 - 2))

private theorem continuous_capMap : Continuous capMap := by
  have hL : Continuous fun z : ℝ × ℝ => capL z.1 z.2 := by
    have h : Continuous fun z : ℝ × ℝ => 1 / (1 + 3 * (z.1 ^ 2 + z.2 ^ 2)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
      positivity
    exact Real.continuous_sqrt.comp h
  have hX : Continuous fun z : ℝ × ℝ => capX z.1 z.2 := by
    have h : Continuous fun z : ℝ × ℝ =>
        (1 + 2 * (z.1 ^ 2 + z.2 ^ 2)) / (1 + 3 * (z.1 ^ 2 + z.2 ^ 2)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
      positivity
    exact Real.continuous_sqrt.comp h
  have hY : Continuous fun z : ℝ × ℝ => z.2 * capL z.1 z.2 := continuous_snd.mul hL
  exact (continuous_triple hX hY ((continuous_fst.mul hL).mul
    (Real.continuous_sqrt.comp (continuous_holes.comp (hX.prodMk hY))))).subtype_mk cap_mem

private theorem capInv_capMap (z : ℝ × ℝ) : capInv (capMap z) = z := by
  have hD : Real.sqrt (3 * capX z.1 z.2 ^ 2 - 2) = capL z.1 z.2 := by
    rw [cap_sub, Real.sqrt_sq (capL_pos _ _).le]
  have hL := (capL_pos z.1 z.2).ne'
  have hK := (Real.sqrt_pos.2 (holes_pos (z.2 * capL z.1 z.2) (capX_pos z.1 z.2)
    (two_lt_cap z.1 z.2))).ne'
  refine Prod.ext ?_ ?_
  · change z.1 * capL z.1 z.2 * Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2)) /
      (Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2)) *
        Real.sqrt (3 * capX z.1 z.2 ^ 2 - 2)) = z.1
    rw [hD, div_eq_iff (mul_ne_zero hK hL)]
    ring
  · change z.2 * capL z.1 z.2 / Real.sqrt (3 * capX z.1 z.2 ^ 2 - 2) = z.2
    rw [hD, div_eq_iff hL]

private theorem capMap_capInv {r : standard 2} (hx : 0 < r.1 0) (h : 2 < 3 * r.1 0 ^ 2) :
    capMap (capInv r) = r := by
  have hQ := holes_pos (r.1 1) hx h
  have hr := mem_standard_two.1 r.2
  have hK2 := Real.sq_sqrt hQ.le
  have hK := Real.sqrt_pos.2 hQ
  have hD0 : 0 < Real.sqrt (3 * r.1 0 ^ 2 - 2) := Real.sqrt_pos.2 (by linarith)
  have hD : Real.sqrt (3 * r.1 0 ^ 2 - 2) ^ 2 = 3 * r.1 0 ^ 2 - 2 := Real.sq_sqrt (by linarith)
  have hs : (capInv r).1 * Real.sqrt (3 * r.1 0 ^ 2 - 2) *
      Real.sqrt (holes (r.1 0) (r.1 1)) = r.1 2 := by
    have e := div_mul_cancel₀ (r.1 2) (mul_ne_zero hK.ne' hD0.ne')
    change r.1 2 / (Real.sqrt (holes (r.1 0) (r.1 1)) * Real.sqrt (3 * r.1 0 ^ 2 - 2)) * _ * _ = _
    linear_combination e
  have ht : (capInv r).2 * Real.sqrt (3 * r.1 0 ^ 2 - 2) = r.1 1 :=
    div_mul_cancel₀ (r.1 1) hD0.ne'
  rw [← hK2] at hr
  have hρ : ((capInv r).1 ^ 2 + (capInv r).2 ^ 2) * Real.sqrt (3 * r.1 0 ^ 2 - 2) ^ 2 =
      1 - r.1 0 ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hK.ne') ?_
    linear_combination ((capInv r).1 * Real.sqrt (3 * r.1 0 ^ 2 - 2) *
      Real.sqrt (holes (r.1 0) (r.1 1)) + r.1 2) * hs +
      ((capInv r).2 * Real.sqrt (3 * r.1 0 ^ 2 - 2) + r.1 1) *
        Real.sqrt (holes (r.1 0) (r.1 1)) ^ 2 * ht + hr
  have eL := capL_eq hD0 hD hρ
  have eX := capX_eq hx hD0 hD hρ
  have eY : (capInv r).2 * capL (capInv r).1 (capInv r).2 = r.1 1 := by rw [eL, ht]
  refine standard_ext eX eY ?_
  change (capInv r).1 * capL (capInv r).1 (capInv r).2 * Real.sqrt (holes
    (capX (capInv r).1 (capInv r).2) ((capInv r).2 * capL (capInv r).1 (capInv r).2)) = r.1 2
  rw [eY, eX, eL, hs]

private theorem isOpenEmbedding_capMap : Topology.IsOpenEmbedding capMap := by
  have c0 := continuous_coord 0
  have c1 := continuous_coord 1
  have c2 := continuous_coord 2
  have hT : IsOpen ({r : standard 2 | 0 < r.1 0} ∩ {r : standard 2 | 2 < 3 * r.1 0 ^ 2}) :=
    (isOpen_lt continuous_const c0).inter
      (isOpen_lt continuous_const (continuous_const.mul (c0.pow 2)))
  have hK : Continuous fun r : standard 2 => Real.sqrt (holes (r.1 0) (r.1 1)) :=
    Real.continuous_sqrt.comp (continuous_holes.comp (c0.prodMk c1))
  have hD : Continuous fun r : standard 2 => Real.sqrt (3 * r.1 0 ^ 2 - 2) :=
    Real.continuous_sqrt.comp ((continuous_const.mul (c0.pow 2)).sub continuous_const)
  have hD0 : ∀ r : standard 2, 2 < 3 * r.1 0 ^ 2 → Real.sqrt (3 * r.1 0 ^ 2 - 2) ≠ 0 :=
    fun r h => (Real.sqrt_pos.2 (by linarith)).ne'
  have hinv : ContinuousOn capInv
      ({r : standard 2 | 0 < r.1 0} ∩ {r : standard 2 | 2 < 3 * r.1 0 ^ 2}) :=
    (c2.continuousOn.div (hK.mul hD).continuousOn fun r hr =>
      mul_ne_zero (Real.sqrt_pos.2 (holes_pos _ hr.1 hr.2)).ne' (hD0 r hr.2)).prodMk
      (c1.continuousOn.div hD.continuousOn fun r hr => hD0 r hr.2)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_capMap
    (Function.LeftInverse.injective capInv_capMap) fun V hV => ?_
  have e : capMap '' V =
      ({r : standard 2 | 0 < r.1 0} ∩ {r : standard 2 | 2 < 3 * r.1 0 ^ 2}) ∩ capInv ⁻¹' V := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨capX_pos _ _, two_lt_cap _ _⟩, ?_⟩
      change capInv (capMap z) ∈ V
      rw [capInv_capMap]
      exact hz
    · rintro ⟨hr, hV'⟩
      exact ⟨capInv r, hV', capMap_capInv hr.1 hr.2⟩
  rw [e]
  exact hinv.isOpen_inter_preimage hT hV

/-- Two simple closed curves on the standard surface of genus two cross once. -/
private theorem exists_crossing : ∃ a b : Set (standard 2),
    IsSimpleClosedCurve a ∧ IsSimpleClosedCurve b ∧ CrossOnce a b := by
  obtain ⟨γ, hγ, ha⟩ := exists_inner
  obtain ⟨γ', hγ', hb⟩ := exists_outer
  have hA (z : ℝ × ℝ) : capMap z ∈ Set.range γ ↔ z.2 = 0 := by
    rw [ha]
    have hx : 0 < (capMap z).1 0 := capX_pos _ _
    have hx2 : 2 < 3 * (capMap z).1 0 ^ 2 := two_lt_cap _ _
    constructor
    · rintro ⟨h, -⟩
      exact (mul_eq_zero.1 (show z.2 * capL z.1 z.2 = 0 from h)).resolve_right (capL_pos _ _).ne'
    · intro h
      refine ⟨?_, by nlinarith⟩
      change z.2 * capL z.1 z.2 = 0
      rw [h, zero_mul]
  have hB (z : ℝ × ℝ) : capMap z ∈ Set.range γ' ↔ z.1 = 0 := by
    rw [hb]
    have hQ := holes_pos (z.2 * capL z.1 z.2) (capX_pos z.1 z.2) (two_lt_cap z.1 z.2)
    constructor
    · rintro ⟨-, h⟩
      have h' : z.1 * capL z.1 z.2 *
          Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2)) = 0 := h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_right
        (Real.sqrt_pos.2 hQ).ne')).resolve_right (capL_pos _ _).ne'
    · intro h
      constructor
      · change capX z.1 z.2 ^ 2 + (z.2 * capL z.1 z.2) ^ 2 = 1
        have e := cap_eq z.1 z.2
        have e' : (z.1 * capL z.1 z.2) ^ 2 = 0 := by rw [h]; ring
        linarith
      · change z.1 * capL z.1 z.2 *
          Real.sqrt (holes (capX z.1 z.2) (z.2 * capL z.1 z.2)) = 0
        rw [h, zero_mul, zero_mul]
  have hone : ∀ r : standard 2, r ∈ Set.range γ → r ∈ Set.range γ' →
      r.1 0 = 1 ∧ r.1 1 = 0 ∧ r.1 2 = 0 := by
    intro r h h'
    obtain ⟨h1, h2⟩ := (ha r).1 h
    obtain ⟨h3, h4⟩ := (hb r).1 h'
    refine ⟨(pow_eq_one_iff_of_nonneg (by linarith) two_ne_zero).1 ?_, h1, h4⟩
    rw [h1] at h3
    linarith
  refine ⟨Set.range γ, Set.range γ', ⟨γ, hγ, rfl⟩, ⟨γ', hγ', rfl⟩, capMap,
    isOpenEmbedding_capMap, ?_, Set.ext hA, Set.ext hB⟩
  have h0 := hone _ ((hA (0, 0)).2 rfl) ((hB (0, 0)).2 rfl)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨(hA (0, 0)).2 rfl, (hB (0, 0)).2 rfl⟩, ?_⟩
  rintro r ⟨h, h'⟩
  have h1 := hone r h h'
  exact standard_ext (h1.1.trans h0.1.symm) (h1.2.1.trans h0.2.1.symm) (h1.2.2.trans h0.2.2.symm)

end CrossingCurves

open Surface in
/-- For `d ≠ 0` that group does not act on the moduli space, which is why the classes fixing `p` do:
in genus two and odd degree a push of the puncture is trivial in it and moves a point. -/
theorem exists_forgetsTo_one_moves :
    ∃ (p : standard 2) (q : ({p}ᶜ : Set (standard 2)))
      (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
      (φ : Mod (Hyperelliptic.standardClosedOriented 2).orientation ({p} : Set (standard 2))),
      ForgetsTo φ
          (1 : Mod (Hyperelliptic.standardClosedOriented 2).orientation (∅ : Set (standard 2))) ∧
        ∀ α, Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented 2) μ φ α →
          ∃ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • x ≠ x := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_crossing
  obtain ⟨p, q, φ, hφ, ⟨μ, m, hl⟩, h⟩ := QuantisationTheory.ModuliPush.exists_forgetsTo_one_moves
    (Hyperelliptic.standardClosedOriented 2) ha hb hab
  exact ⟨p, q, μ, φ, hφ, (h μ m hl).2⟩

section Failing

open Surface.Mod.InducesExtensionAut.HalfTurn in
/-- On the standard surface of genus `g` the half turn is such a class: for markings that preserve
the orientation, wherever the Verlinde fibre is more than a line some homomorphism fails to be the
quantum representation. -/
theorem exists_not_isQuantumRepresentation_standard {g n : ℕ} {d : ZMod n} (i : Fin g)
    (hg : 2 ≤ g) (hn : 1 ≤ n)
    {Q : QuantumModuli g n d} {k : ℕ+} {u : OperatorFamily Q}
    {μ : Surface.PuncturedExtension (puncture i) (baseOff i) ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation
      (Surface.Hyperelliptic.standardClosedOriented g).orientation μ)
    (hc : Q.IsProjectiveHitchinConnection k u)
    (hind : ∀ φ, ∃ α,
      Surface.Mod.InducesExtensionAut (Surface.Hyperelliptic.standardClosedOriented g) μ φ α)
    {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} {hh₀ : IsTeichmullerPoint h₀}
    {v w : Q.verlindeFibre k h₀ hh₀} (hvw : LinearIndependent ℂ ![v, w]) :
    ∃ ρ, ¬ Q.IsQuantumRepresentation k u (Surface.Hyperelliptic.standardClosedOriented g) μ hg hn
      hμ hc ρ := by
  obtain ⟨α₀, hα₀⟩ := hind (QuotientGroup.mk (halfTurn i))
  refine exists_not_isQuantumRepresentation hα₀ (fun x hx => ?_) hvw
  obtain ⟨⟨μ', m, hl⟩, hni⟩ := halfTurn_not_inner i
  let τ : MulAut (SurfaceGroupExtension g) := μ.symm.trans μ'
  have hμ' : μ.trans τ = μ' := MulEquiv.ext fun z => by simp [τ]
  have he : τ * (α₀ : MulAut (SurfaceGroupExtension g)) * τ⁻¹ = MulAut.conj (τ x) := by
    rw [hx]
    ext z
    simp [MulAut.conj_apply]
  have hmem : τ * (α₀ : MulAut (SurfaceGroupExtension g)) * τ⁻¹ ∈
      SurfaceGroupExtension.centreAut g := by
    rw [he, MulAction.mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply]
    rw [Subgroup.mem_center_iff.1 (FlatConnection.SUnModuli.Sanity.centre_mem_center g) (τ x),
      mul_inv_cancel_right]
  refine (hni μ' m hl).2 ⟨_, hmem⟩ ?_ (τ x) he
  rw [← hμ']
  exact Surface.Mod.InducesExtensionAut.trans_marking τ rfl hα₀

end Failing

section TorusSign

open Surface Surface.PunctureMarking Surface.PuncturedFlatTorus
open Surface.FlatTorusNeg (base)
open Manifold (FlatTorus)
open scoped Real unitInterval

/-- The marking along the coordinates of the flat torus exists, and every such marking preserves
the orientation: `a₁` runs along the first coordinate and `b₁` along the second, so that they
cross with sign `+1`. -/
theorem preservesOrientation_coordinateMarking :
    (∃ μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1,
      μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopA)) = PresentedGroup.of (some (0, 0)) ∧
        μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopB)) =
          PresentedGroup.of (some (0, 1))) ∧
      ∀ μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1,
        μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopA)) = PresentedGroup.of (some (0, 0)) →
          μ (QuotientGroup.mk (FundamentalGroup.Concat.mk loopB)) =
            PresentedGroup.of (some (0, 1)) →
          MarkingPreservesOrientation flatTorusClosedOriented.orientation μ :=
  ⟨exists_apply_loops, fun _ ha hb => exists_disc_apply_eq_centre ha hb⟩

/-- The sign is that of the intersection number: on the flat torus a marking preserves the
orientation exactly when the closed curves of `a₁` and `b₁` cross with number `+1`, that is, when
their winding numbers form a matrix of determinant one. -/
theorem preservesOrientation_flatTorus_iff
    {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
    {m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord 1)}} (hl : LiesOver μ m) (p q r s : ℤ)
    (ha : coord (m.symm (PresentedGroup.of (0, 0))) =
      (Multiplicative.ofAdd p, Multiplicative.ofAdd q))
    (hb : coord (m.symm (PresentedGroup.of (0, 1))) =
      (Multiplicative.ofAdd r, Multiplicative.ofAdd s)) :
    MarkingPreservesOrientation flatTorusClosedOriented.orientation μ ↔ p * s - q * r = 1 := by
  obtain ⟨D, c, δ, hD, h0, ho, hc, hJ, hdet⟩ := exists_disc_centre_eq_zpow hl p q r s ha hb
  have : T2Space (FlatTorus 2) := inferInstance
  have : PathConnectedSpace ({puncture}ᶜ : Set (FlatTorus 2)) :=
    (flatTorusClosedOriented.isOfType.compl_of_closed (Set.finite_singleton _)).pathConnectedSpace
  constructor
  · intro hp
    have e := apply_disc_of_preservesOrientation hp hD h0 ho hc δ
    refine hdet.resolve_right fun hd => ?_
    rw [hd, zpow_neg_one, e] at hJ
    exact centre_one_ne_inv hJ
  · intro hd
    rw [hd, zpow_one] at hJ
    exact ⟨D, c, δ, hD, h0, ho, hc, hJ.symm⟩

/-- Markings over the surface group exist on the flat torus, so that the criterion applies. -/
theorem exists_liesOver_flatTorus :
    ∃ (μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1)
      (m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
        PresentedGroup {FreeGroup.mk (surfaceWord 1)}),
      LiesOver μ m :=
  exists_liesOver one_pos flatTorusClosedOriented.isOfType puncture baseOff

end TorusSign

end QuantumRep.SUn.MappingClassRep.Sanity

namespace Supplements.MappingClassRep

open AdditionalLemmas FlatConnection FurtherNotions.ClosedSurface QuantumRep.SUn
open QuantumRep.SUn.MappingClassRep.Sanity
open scoped Manifold ContDiff MatrixGroups

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {u : OperatorFamily Q}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
  {hμ : MarkingPreservesOrientation Sg.orientation μ}
  (hc : Q.IsProjectiveHitchinConnection k u) {P : Set S} {hP : P ⊆ {p}}
  [Fact (MarksPuncture p P d)]

/-- The map `f` of the flat sections is the linear map `L` of the fibre at `τ` up to factors: `L`
sends the values of a section at `τ` to multiples of the values of its image. -/
def IsInducedBy {τ : SurfaceGroupExtension g →* SL(2, ℝ)} {hτ : IsTeichmullerPoint τ}
    (L : Module.End ℂ (Q.verlindeFibre k τ hτ))
    (f : Q.FlatProjectiveSection k u hc → Q.FlatProjectiveSection k u hc) : Prop :=
  ∀ x (v : Q.verlindeFibre k τ hτ) w, Q.IsValueAt k u hc τ x v → Q.IsValueAt k u hc τ (f x) w →
    ∃ a : ℂ, w = a • (L v : BundleFunction Q)

/-- Flat families that are proportional at `τ` are proportional at every point. -/
def AreDeterminedAt (τ : SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  ∀ T T', Q.IsCovariantConstant k u hc.toIsHitchinOperator T →
    Q.IsCovariantConstant k u hc.toIsHitchinOperator T' → (∃ a : ℂ, T' τ = a • T τ) →
      ∀ τ', IsTeichmullerPoint τ' → ∃ a : ℂ, T' τ' = a • T τ'

variable {hc} {ρ : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hc)}

/-- A class has the value `1` exactly when the linear map by which it acts on the fibre at a point
is multiplication by a number. -/
theorem apply_eq_one_iff_smul (h : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ hP)
    {τ : SurfaceGroupExtension g →* SL(2, ℝ)} {hτ : IsTeichmullerPoint τ}
    (hprop : AreDeterminedAt hc τ) {φ : Surface.Mod Sg.orientation P}
    {L : Module.End ℂ (Q.verlindeFibre k τ hτ)} (hL : IsInducedBy hc L (ρ φ)) :
    ρ φ = 1 ↔ ∃ a : ℂ, ∀ v, L v = a • v := by
  constructor
  · intro h1
    obtain ⟨a, ha⟩ := L.exists_eq_smul_id_of_forall_notLinearIndependent fun v => by
      rcases eq_or_ne v 0 with rfl | h0
      · exact fun hv => hv.ne_zero 0 rfl
      · obtain ⟨x, hx⟩ := exists_isValueAt h hτ v.2 fun e => h0 (Subtype.ext e)
        obtain ⟨b, hb⟩ := hL x v v hx (h1 ▸ hx)
        intro hv
        obtain ⟨h2, -⟩ := LinearIndependent.pair_iff.1 hv 1 (-b)
          (Subtype.ext (by simp [← hb]))
        exact one_ne_zero h2
    exact ⟨a, fun v => by rw [ha]; rfl⟩
  · rintro ⟨a, ha⟩
    refine Equiv.ext fun x => ?_
    obtain ⟨T, rfl⟩ := Quotient.exists_rep x
    obtain ⟨T', hT'⟩ := Quotient.exists_rep (ρ φ (Quotient.mk _ T))
    obtain ⟨b, hb⟩ := hL (Quotient.mk _ T) ⟨T.1 τ, (T.2.1 τ hτ).1⟩ (T'.1 τ) (isValueAt_mk τ T)
      (hT' ▸ isValueAt_mk τ T')
    rw [← hT', Equiv.Perm.one_apply]
    exact ((mk_eq_mk_iff (hu := hc) T T').2 (hprop _ _ T.2 T'.2
      ⟨b * a, by rw [hb, ha, mul_smul]; rfl⟩)).symm

variable (Q k u) in
/-- The conditions under which the classes fixing `p` act on the flat sections: all automorphisms of
the extended group lift to the line bundle, flat sections pass through every vector, parallel
transport between the finite dimensional fibres is linear up to factors, and translations keep
families flat. -/
structure HasFlatAction (hc : Q.IsProjectiveHitchinConnection k u) : Prop where
  lift (α : SurfaceGroupExtension.centreAut g) : Nonempty (Q.BundleLift fun m m' => m' = α • m)
  flat : Q.HasFlatSections k u hc.toIsHitchinOperator
  finiteDimensional h hh : FiniteDimensional ℂ (Q.verlindeFibre k h hh)
  parallel h h' hh hh' : ∃ P : Q.verlindeFibre k h hh ≃ₗ[ℂ] Q.verlindeFibre k h' hh',
    ∀ T (hT : Q.IsCovariantConstant k u hc.toIsHitchinOperator T),
      ∃ a : ℂ, T h' = a • (P ⟨T h, (hT.1 h hh).1⟩ : BundleFunction Q)
  translate (α : SurfaceGroupExtension.centreAut g) (Ψ : Q.BundleLift fun m m' => m' = α • m) T :
    Q.IsCovariantConstant k u hc.toIsHitchinOperator T →
      Q.IsCovariantConstant k u hc.toIsHitchinOperator (Q.translate α Ψ T)

/-- Under these conditions exactly one homomorphism is the quantum representation of the classes
fixing `p`. -/
theorem existsUnique_of_hasFlatAction
    [PreconnectedSpace {r : Q.Total // Q.proj r ∈ irreducibleModuli g n d}]
    (h : HasFlatAction Q k u hc) (hind : ∀ φ : Surface.Mod Sg.orientation ({p} : Set S),
      ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃! ρ, Q.IsQuantumRepresentation k u Sg μ hg hn hμ hc ρ :=
  existsUnique_isQuantumRepresentation hind h.lift h.flat h.finiteDimensional h.parallel h.translate

end Supplements.MappingClassRep

namespace AdditionalLemmas.MappingClassRep

open SharedLemmasB.ForgottenPoint FlatConnection FurtherNotions.ClosedSurface QuantumRep.SUn
open QuantumRep.SUn.MappingClassRep.Sanity StableMappingClass Surface.PunctureMarking
open scoped Manifold ContDiff MatrixGroups

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g n : ℕ} {d : ZMod n} (Sg : Surface.ClosedOriented S g) {p : S}
  {q : ({p}ᶜ : Set S)} {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}

/-- The classes fixing `p` are represented for every `d`, the group of the closed surface for
`d = 0` alone. -/
theorem marksPuncture_iff {S : Type*} (p : S) (d : ZMod n) :
    MarksPuncture p {p} d ∧ (MarksPuncture p ∅ d ↔ d = 0) :=
  ⟨fun _ => rfl, not_imp_comm.trans ⟨fun h => h id, fun h _ => h⟩⟩

/-- The mapping classes that are represented act on the moduli space: if a diffeomorphism fixing
`p` is isotopic to the identity among those of the surface with marked points `P`, then it moves no
point of the moduli space. -/
theorem smul_eq_self_of_mk_eq_one
    {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) {P : Set S} (hP : P ⊆ {p}) (hd : MarksPuncture p P d)
    {f : Surface.diffeoGroup Sg.orientation ({p} : Set S)}
    (hf : f.1 ∈ Surface.diffeoGroup Sg.orientation P)
    (h1 : (QuotientGroup.mk ⟨f.1, hf⟩ : Surface.Mod Sg.orientation P) = 1)
    {α : SurfaceGroupExtension.centreAut g}
    (hα : Surface.Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α)
    (x : SpecialUnitaryModuli g n d) : α • x = x := by
  obtain rfl | rfl := Set.subset_singleton_iff_eq.1 hP
  · obtain rfl := (marksPuncture_iff p d).2.1 hd
    exact FurtherTheory.Faithful.Marking.smul_eq_self_of_forgetsTo_one hl
      ⟨f, ⟨f.1, hf⟩, rfl, rfl, h1⟩ hα x
  · have h1' : (QuotientGroup.mk f : Surface.Mod Sg.orientation ({p} : Set S)) = 1 := h1
    obtain ⟨y, rfl⟩ := FurtherTheory.Faithful.Marking.exists_conj
      (h1' ▸ FurtherTheory.Faithful.Marking.inducesExtensionAut_one) hα
    rw [mul_one, FurtherTheory.Faithful.Marking.innerCentreAut_smul]

/-- The transformations by which the pushes of `p` act under `ρ`, the classes that are trivial once
`p` is forgotten: a normal subgroup of all transformations by which `ρ` acts. -/
abbrev pushes {G : Type*} [Group G] (ρ : Surface.Mod Sg.orientation ({p} : Set S) →* G) :
    Subgroup ρ.range :=
  Subgroup.normalClosure
    {σ | ∃ φ, ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∧ ρ φ = σ}

/-- The homomorphism `ρ₀` lets the classes of the closed surface act as the classes over them do
under `ρ`, up to the pushes of `p`. -/
def IsUpToPushes {G : Type*} [Group G] (ρ : Surface.Mod Sg.orientation ({p} : Set S) →* G)
    (ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* ρ.range ⧸ pushes Sg ρ) : Prop :=
  ∀ φ φ₀, ForgetsTo φ φ₀ → ρ₀ φ₀ = QuotientGroup.mk ⟨ρ φ, φ, rfl⟩

variable {G : Type*} [Group G] {ρ : Surface.Mod Sg.orientation ({p} : Set S) →* G}

/-- The pushes form a normal subgroup already. -/
theorem mem_pushes_iff {σ : ρ.range} :
    σ ∈ pushes Sg ρ ↔ ∃ φ, ForgetsTo φ (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∧ ρ φ = σ := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_normalClosure h⟩
  have := (MonoidHom.normal_ker (forgetMarked Sg.orientation {p})).map ρ.rangeRestrict
    ρ.rangeRestrict_surjective
  have hle : pushes Sg ρ ≤ (forgetMarked Sg.orientation {p}).ker.map ρ.rangeRestrict := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro σ ⟨φ, hφ, e⟩
    exact ⟨φ, (forgetsTo_iff φ 1).1 hφ, Subtype.ext e⟩
  obtain ⟨φ, hφ, e⟩ := hle h
  exact ⟨φ, (forgetsTo_iff φ 1).2 hφ, congrArg Subtype.val e⟩

variable (ρ) in
/-- The source's representations of the group of the closed surface, for every `d`: exactly one
homomorphism of that group is the given one of the classes fixing `p`, up to the pushes. -/
theorem existsUnique_isUpToPushes : ∃! ρ₀, IsUpToPushes Sg ρ ρ₀ := by
  have hs : Function.Surjective (forgetMarked Sg.orientation {p}) := fun φ₀ =>
    (exists_forgetsTo Sg p φ₀).imp fun φ => (forgetsTo_iff φ φ₀).1
  let π := (QuotientGroup.mk' (pushes Sg ρ)).comp ρ.rangeRestrict
  have hπ : (forgetMarked Sg.orientation {p}).ker ≤ π.ker := fun φ hφ =>
    (QuotientGroup.eq_one_iff _).2 ((mem_pushes_iff Sg).2 ⟨φ, (forgetsTo_iff φ 1).2 hφ, rfl⟩)
  refine ⟨(forgetMarked Sg.orientation {p}).liftOfSurjective hs ⟨π, hπ⟩, fun φ φ₀ h => ?_,
    fun ρ₁ h₁ => MonoidHom.ext fun φ₀ => ?_⟩
  · rw [← (forgetsTo_iff φ φ₀).1 h]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨π, hπ⟩ φ
  · obtain ⟨φ, rfl⟩ := hs φ₀
    rw [h₁ φ _ ((forgetsTo_iff φ _).2 rfl)]
    exact (MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨π, hπ⟩ φ).symm

/-- Its kernel consists of the classes with one in the kernel of `ρ` over them. -/
theorem mem_ker_iff_of_isUpToPushes
    {ρ₀ : Surface.Mod Sg.orientation (∅ : Set S) →* ρ.range ⧸ pushes Sg ρ}
    (h : IsUpToPushes Sg ρ ρ₀) {φ₀ : Surface.Mod Sg.orientation (∅ : Set S)} :
    φ₀ ∈ ρ₀.ker ↔ ∃ φ ∈ ρ.ker, ForgetsTo φ φ₀ := by
  constructor
  · intro h₀
    obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p φ₀
    obtain ⟨ψ, hψ, e⟩ := (mem_pushes_iff Sg).1
      ((QuotientGroup.eq_one_iff _).1 ((h φ φ₀ hφ).symm.trans h₀))
    refine ⟨φ * ψ⁻¹, ?_, (forgetsTo_iff _ _).2 ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
    · rw [map_mul, map_inv, (forgetsTo_iff ψ 1).1 hψ, inv_one, mul_one, (forgetsTo_iff φ φ₀).1 hφ]
  · rintro ⟨φ, hφ, e⟩
    exact (h φ φ₀ e).trans ((QuotientGroup.eq_one_iff _).2 ((mem_pushes_iff Sg).2
      ⟨1, (forgetsTo_iff _ _).2 (map_one _), (map_one ρ).trans hφ.symm⟩))

/-- So for every `d` asymptotic faithfulness says that the kernels of these representations of the
group of the closed surface meet in the identity alone. -/
theorem isAsymptoticallyFaithful_iff_isUpToPushes {Q : QuantumModuli g n d} {hg : 2 ≤ g}
    {hn : 1 ≤ n} {hμ : MarkingPreservesOrientation Sg.orientation μ} {v : ℕ+ → OperatorFamily Q}
    {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)}
    {ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k) subset_rfl)
    {ρ₀ : ∀ k, Surface.Mod Sg.orientation (∅ : Set S) →* (ρ k).range ⧸ pushes Sg (ρ k)}
    (h₀ : ∀ k, IsUpToPushes Sg (ρ k) (ρ₀ k)) :
    Q.IsAsymptoticallyFaithful Sg μ hρ ↔ ⨅ k, (ρ₀ k).ker = ⊥ := by
  have e : ((⨅ k, (ρ₀ k).ker : Subgroup _) : Set (Surface.Mod Sg.orientation (∅ : Set S))) =
      ⋂ k, {φ₀ | ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} := by
    ext φ₀
    simp only [Subgroup.coe_iInf, Set.mem_iInter, SetLike.mem_coe,
      mem_ker_iff_of_isUpToPushes Sg (h₀ _), Set.mem_ofPred_eq]
  rw [isAsymptoticallyFaithful_iff, ← e, ← Subgroup.coe_bot, SetLike.coe_set_eq]

end AdditionalLemmas.MappingClassRep

end
