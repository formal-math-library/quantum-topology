/-
Tests for the prequantised moduli space.
-/
import Canon.QuantumRep.SUn.Prequantum
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.Supplements.QuantumRep.NoSection
import Canon.Lemmas.Manifold.SymplecticFourSpace
import Canon.Lemmas.FurtherNotions.ClosedCurvature
import Canon.Lemmas.FurtherNotions.HarmonicPairing
import Canon.Lemmas.FurtherNotions.HitchinOperator.KahlerStructure
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Primitive
import Canon.Lemmas.FurtherNotions.PrequantumUnique
import Canon.Lemmas.FurtherNotions.SymplecticAction
import Canon.Lemmas.FurtherNotions.TangentCurves
import Canon.Lemmas.QuantumRep.SUnRankOne.Moduli
import Canon.Lemmas.FurtherProofs.HitchinFlatness.TrivialHandle
import Canon.Lemmas.FurtherProofs.HitchinFlatness.TwistVector
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.QuantumRep.SUn.Prequantum.LineBundle.Sanity
import Canon.QuantumRep.SUn.Teichmuller.Sanity
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Integrality
import Canon.QuantumRep.SUn.Moduli.Sanity
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tests for `QuantumRep.SUn.PrequantumModuli` and `QuantumRep.SUn.QuantumModuli`

The structures exist in every genus at least two, for every positive rank and every degree, and any
two prequantum line bundles are isomorphic with their connections.

The projection is onto and invariant under rotations, every fibre is a circle and near every
point of the whole moduli space the bundle has a continuous section, so it is the circle bundle of
a line bundle.  The rotation field is vertical and non-zero, so the bundle is not pulled back from
a point, and the bracket of two horizontal fields has the vertical part `2πΩ`: the horizontal planes
are not integrable.  Tangent vectors have unique horizontal lifts, and every point over the start of
a smooth family of representations, reducible or not, begins a continuous lift of the family that is
horizontal over the irreducible locus.

The smooth structure is the only one with its smooth functions, and for coprime rank and degree all
points are irreducible.  Every tangent vector is the velocity of a curve of representations, and
it vanishes exactly when the cocycle of the velocity is a coboundary: the tangent space is the first
cohomology.  So the form of Atiyah and Bott is determined by its values `∫ {φ₁ ∧ φ₂}` on velocities.
The curvature of the connection is a constant times it, also as an operator on the sections of the
powers of `L`, whose inner products the connection respects.  The Chern form of `L` is
antisymmetric, closed, nondegenerate and invariant under the mapping class group and has the scale
of the ample generator: in genus at least three, or for coprime rank and degree, a line bundle whose
Chern form is a multiple of the form of Atiyah and Bott has that of a power of `L`.  In rank two,
genus two and odd degree `L` has degree `1` on a sphere in the moduli space, where the form of
Atiyah and Bott has area `1/4`.

Every point of Teichmüller space makes the moduli space a Kähler manifold, also in the sense of
`Manifold.KahlerStructure`, and a prequantised moduli space is a quantised one in exactly one way.

The circle bundle over the irreducible locus has a circle over every irreducible class and nothing
over a reducible one.

The sign and the scale of the curvature, the horizontal curves, the scale of the form, the direction
of `-*` and the holomorphic frames are computed on models, and `ℂ` and `ℝ⁴` with a constant complex
structure are compared with fields of complex structures that give no Kähler manifold.
-/

noncomputable section

namespace QuantumRep.SUn.Prequantum.Sanity

open FlatConnection Supplements
open scoped Manifold ContDiff MatrixGroups Real commutatorElement

variable {g n : ℕ} {d : ZMod n} (Q : PrequantumModuli g n d)

/-- In rank two and genus two the moduli space has real dimension six: it is the projective
three-space of the theorem of Narasimhan and Ramanan. -/
theorem moduliDim_two_two : moduliDim 2 2 = 6 := rfl

/-- The commutator of the two generators of a handle. -/
def handle (i : Fin g) : FreeGroup (Fin g × Fin 2) :=
  ⁅(FreeGroup.of (i, 0) : FreeGroup (Fin g × Fin 2)), FreeGroup.of (i, 1)⁆

/-- On a representation that is trivial beyond the first two handles, the product of the commutators
of these two has the number `exp(2πid/n)` of the puncture as its first diagonal entry. -/
theorem first_two_handles (ρ : IrreducibleRep g n d)
    (h : ∀ x : Fin g × Fin 2, 2 ≤ x.1.val → ρ.holonomy (FreeGroup.of x) = 1) :
    ρ.holonomy (handle ⟨0, Nat.lt_of_succ_lt Q.two_le_genus⟩ * handle ⟨1, Q.two_le_genus⟩)
      ⟨0, Q.rank_pos⟩ ⟨0, Q.rank_pos⟩ = Complex.exp ((2 * π * d.val / n : ℝ) * Complex.I) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, (Nat.sub_add_cancel Q.two_le_genus).symm⟩
  have h1 : ∀ (i : Fin m) (k : Fin 2), ρ.1.1 (some (i.succ.succ, k)) = 1 := fun i k =>
    Subtype.ext (by simpa [IrreducibleRep.holonomy] using h (i.succ.succ, k) (by simp))
  have h2 := ρ.holonomy_relator
  rw [IrreducibleRep.holonomy, FurtherTheory.Faithful.mk_surfaceWord, Goldman.commutatorPrefix_self,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, map_mul,
    map_list_prod, List.map_ofFn, List.prod_eq_one (l := List.ofFn _), mul_one] at h2
  · rw [IrreducibleRep.holonomy]
    refine (congrFun (congrFun h2 _) _).trans ?_
    simp [specialUnitaryCentre]
  · intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp [commutatorElement_def, h1]

/-- The structure exists only for genus at least two and a positive rank: not for the torus, whose
moduli space in rank two and degree zero has no irreducible point, nor for `SU(0)`. -/
theorem prequantum_regime :
    (∀ (g' n' : ℕ) (d' : ZMod n'), PrequantumModuli g' n' d' → 2 ≤ g' ∧ 0 < n') ∧
    (∀ (n' : ℕ) (d' : ZMod n'), IsEmpty (PrequantumModuli 1 n' d')) ∧
      ∀ (g' : ℕ) (d' : ZMod 0), IsEmpty (PrequantumModuli g' 0 d') :=
  ⟨fun _ _ _ Q' => ⟨Q'.two_le_genus, Q'.rank_pos⟩,
    fun _ _ => ⟨fun Q' => absurd Q'.two_le_genus (by omega)⟩,
    fun _ _ => ⟨fun Q' => absurd Q'.rank_pos (by omega)⟩⟩

/-- **The structure exists** in every genus at least two, for every positive rank and every degree,
with its line bundle, complex structures and holomorphic structures. -/
theorem nonempty_quantumModuli (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    Nonempty (QuantumModuli g n d) :=
  FurtherTheory.Faithful.nonempty_quantumModuli hg hn d

/-! ### The ample generator -/

/-- **The ample generator, with values**: in rank two, genus two and odd degree `L` exists.  Its
Chern form is `4ω` for the form `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, and no other multiple of `ω`. -/
theorem hasChernForm_iff_eq_four : Nonempty (PrequantumModuli 2 2 1) ∧
    ∀ (Q : PrequantumModuli 2 2 1) (r : ℝ), Q.toModuliLineBundle.HasChernForm r ↔ r = 4 := by
  have h4 : ∀ Q : PrequantumModuli 2 2 1, Q.toModuliLineBundle.HasChernForm 4 := fun Q => by
    have h := hasChernForm_of_isAmpleGenerator Q.isAmpleGenerator
    rwa [show (2 * ampleMultiple 2 (1 : ZMod 2) : ℝ) = 4 by
      rw [show ampleMultiple 2 (1 : ZMod 2) = 2 from rfl]; norm_num] at h
  exact ⟨(nonempty_quantumModuli le_rfl two_pos 1).map (·.toPrequantumModuli),
    fun Q r => ⟨fun h => h.unique (h4 Q) le_rfl, fun h => h ▸ h4 Q⟩⟩

/-- A line bundle with a connection over the moduli space is the prequantum line bundle exactly when
its Chern form is `(2n / gcd(n, d))ω`. -/
theorem exists_prequantumModuli_iff (L : ModuliLineBundle g n d) :
    (∃ Q : PrequantumModuli g n d, Q.toModuliLineBundle = L) ↔
      L.HasChernForm (2 * ampleMultiple n d) :=
  ⟨fun ⟨Q, hQ⟩ => hQ ▸ hasChernForm_of_isAmpleGenerator Q.isAmpleGenerator,
    fun h => ⟨{ L with isAmpleGenerator := isAmpleGenerator_of_hasChernForm h }, rfl⟩⟩

/-- The constants of p.5: for `n ≥ 2` no line bundle over the moduli space has the Chern form `ω`, nor
the curvature `√-1ω/2π`, whose Chern form is `-ω/4π²`. -/
theorem not_hasChernForm_printed (hn : 2 ≤ n) (L : ModuliLineBundle g n d) :
    ¬ L.HasChernForm 1 ∧ ¬ L.HasChernForm (-(1 / (4 * π ^ 2))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := h.exists_int hn
    have h1 : (1 : ℤ) = 2 * (k * ampleMultiple n d) := by
      have h2 : (1 : ℝ) = 2 * (k * ampleMultiple n d) := hk.trans (by ring)
      exact_mod_cast h2
    omega
  · obtain ⟨k, hk⟩ := h.exists_int hn
    have hp := Real.two_le_pi
    have h1 : (0 : ℝ) < 1 / (4 * π ^ 2) := by positivity
    have h2 : 1 / (4 * π ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have h3 : ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) = -(1 / (4 * π ^ 2)) := by
      rw [hk]
      push_cast
      ring
    have h4 : (-1 : ℤ) < 2 * (k * ampleMultiple n d) := by
      have : (-1 : ℝ) < ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have h5 : 2 * (k * ampleMultiple n d) < (0 : ℤ) := by
      have : ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) < 0 := by linarith
      exact_mod_cast this
    omega

/-- The bundle lies over every point of the moduli space. -/
theorem proj_surjective : Function.Surjective Q.proj :=
  Q.isQuotientMap_proj.surjective

/-- The projection is invariant under the rotations. -/
theorem proj_smul (c : Circle) (p : Q.Total) : Q.proj (c • p) = Q.proj p :=
  ((Q.proj_eq_iff p (c • p)).2 ⟨c, rfl⟩).symm

/-- The point of the irreducible locus under a point of the bundle. -/
def base (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : irreducibleModuli g n d :=
  ⟨Q.proj p.1, p.2⟩

/-- The tangent vector of a curve of representations. -/
def tangent (γ : ℝ → IrreducibleRep g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := Q.charted
  mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)

/-- The symplectic form in the scale of `L`, its Chern form, on two tangent vectors. -/
def omega (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  letI := Q.charted
  Q.symplecticForm m X Y

/-- The symplectic form of Atiyah and Bott. -/
def atiyahBott (m : irreducibleModuli g n d) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
  (moduliForm Q.two_le_genus n d).1 m

/-- The symplectic form is antisymmetric on velocities. -/
theorem omega_antisymm (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
    (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0) :
    omega Q (γ' 0).toModuli (tangent Q γ') (tangent Q γ) =
      -omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') := by
  have e1 : omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') = _ :=
    Q.symplecticForm_eq γ γ' hγ hγ' h
  have e2 : omega Q (γ' 0).toModuli (tangent Q γ') (tangent Q γ) = _ :=
    Q.symplecticForm_eq γ' γ hγ' hγ h.symm
  rw [e1, e2, ← mul_neg]
  congr 1
  simp only [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle, ← mul_neg, ← Complex.neg_re,
    ← Finset.sum_neg_distrib, ← Matrix.trace_neg, neg_sub]

/-- For coprime rank and degree the form is `2n` times the pairing of Atiyah and Bott. -/
theorem omega_coprime (hd : Nat.Coprime d.val n) (γ γ' : ℝ → IrreducibleRep g n d)
    (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0) :
    omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') =
      2 * n * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  have e : omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') = _ :=
    Q.symplecticForm_eq γ γ' hγ hγ' h
  rw [e, ampleMultiple, Nat.coprime_comm.1 hd |>.gcd_eq_one, Nat.div_one]

/-- In degree zero the form is twice the pairing of Atiyah and Bott. -/
theorem omega_degree_zero [NeZero n] (Q₀ : PrequantumModuli g n 0)
    (γ γ' : ℝ → IrreducibleRep g n 0) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h : γ 0 = γ' 0) :
    omega Q₀ (γ 0).toModuli (tangent Q₀ γ) (tangent Q₀ γ') =
      2 * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  have e : omega Q₀ (γ 0).toModuli (tangent Q₀ γ) (tangent Q₀ γ') = _ :=
    Q₀.symplecticForm_eq γ γ' hγ hγ' h
  rw [e, ampleMultiple, ZMod.val_zero, Nat.gcd_zero_right,
    Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne n)), Nat.cast_one, mul_one]

/-- The form on two tangent vectors at `ρ`, read on the cocycles that represent them. -/
theorem omega_velocityCocycle {ρ : IrreducibleRep g n d} (γ γ' : ℝ → IrreducibleRep g n d)
    (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h : γ 0 = ρ) (h' : γ' 0 = ρ) :
    omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') =
      2 * ampleMultiple n d *
        atiyahBottPairing (hγ.velocityCocycle h) (hγ'.velocityCocycle h') := by
  subst h
  exact Q.symplecticForm_eq γ γ' hγ hγ' h'.symm

/-- The complex structure is `-*` on the harmonic forms that represent tangent vectors. -/
theorem complex_structure_eq (K : QuantumModuli g n d)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (γ γ' : ℝ → IrreducibleRep g n d) (f : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h₀ : γ 0 = γ' 0)
    (hf : IsAdjointDifferential h (γ 0) f)
    (e : ∀ x, velocity γ (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (e' : ∀ x, velocity γ' (FreeGroup.of x) =
      harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x))) :
    letI := K.charted
    (K.J h hh (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) =
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) :=
  letI := K.charted
  (K.complexStructureData h hh (γ 0).toModuli).2.2.2 _ _
    ⟨γ, γ', f, hγ, hγ', h₀, rfl, hf, e, e', rfl, rfl⟩

/-- The square of the complex structure is `-1`. -/
theorem complex_structure_sq (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    letI := K.charted
    K.J h hh m (K.J h hh m v : EuclideanSpace ℝ (Fin (moduliDim g n))) = -v :=
  (K.complexStructureData h hh m).2.1 v

/-- A rotation is determined by its pairs. -/
theorem isRotationBy_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {pair : E → E → Prop} {L L' : E →L[ℝ] E} (h : IsRotationBy pair L)
    (h' : IsRotationBy pair L') : L = L' := by
  ext v
  obtain ⟨w, hw⟩ := h.2.1 v
  rw [h.2.2 v w hw, h'.2.2 v w hw]

/-- The complex structure of a point of Teichmüller space is the only rotation by `-*` of its
harmonic forms. -/
theorem complex_structure_unique (K : QuantumModuli g n d)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d)
    (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)))
    (hL : letI := K.charted; IsRotationBy (IsHarmonicPair h hh m) L) : L = K.J h hh m :=
  isRotationBy_unique hL (K.complexStructureData h hh m).2

/-- **The complex structure depends on the point of Teichmüller space**, where no representation is
reducible. -/
theorem exists_J_ne_of_univ (K : QuantumModuli g n d) (hn : 2 ≤ n)
    (hd : irreducibleModuli g n d = Set.univ) :
    ∃ (h h' : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (hh' : IsTeichmullerPoint h') (m : irreducibleModuli g n d)
      (X : EuclideanSpace ℝ (Fin (moduliDim g n))), K.J h hh m X ≠ K.J h' hh' m X := by
  obtain ⟨ρ, i, Y, h0, hY, hne⟩ :=
    FurtherProofs.HitchinFlatness.exists_fixed_velocity_of_univ K.two_le_genus hn hd
  obtain ⟨h, hh⟩ := FurtherTheory.Faithful.exists_isTeichmullerPoint K.two_le_genus
  obtain ⟨α, hm, v, w, hw, hv, hw'⟩ :=
    FurtherProofs.HitchinFlatness.exists_twist_eq_add K h0 hY hne
  have hh' := FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp hh α
  refine ⟨_, _, hh', hh, ρ.toModuli, w, fun hJ => ?_⟩
  have h1 := FurtherTheory.Faithful.form_dPrecomp K α ρ.toModuli v
    (K.complexStructure _ hh ρ.toModuli w)
  rw [FurtherTheory.Faithful.dPrecomp_complexStructure K α hh hh', hv, hw', hm,
    show K.complexStructure _ hh' ρ.toModuli w = K.complexStructure _ hh ρ.toModuli w from hJ] at h1
  have h2 : K.form ρ.toModuli (v + w) (K.complexStructure _ hh ρ.toModuli w) =
      K.form ρ.toModuli v (K.complexStructure _ hh ρ.toModuli w) +
        K.form ρ.toModuli w (K.complexStructure _ hh ρ.toModuli w) := by
    let := K.charted
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => A _)
      (map_add (K.symplecticForm ρ.toModuli) v w)
  exact (FurtherTheory.Faithful.form_complexStructure_pos K _ hh ρ.toModuli hw).ne' (by linarith)

/-- Example: in rank two, genus two and odd degree two points of Teichmüller space give different
complex structures. -/
theorem exists_J_ne : ∃ (K : QuantumModuli 2 2 1) (h h' : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') (m : irreducibleModuli 2 2 1)
    (X : EuclideanSpace ℝ (Fin (moduliDim 2 2))), K.J h hh m X ≠ K.J h' hh' m X := by
  obtain ⟨K⟩ := nonempty_quantumModuli le_rfl two_pos (1 : ZMod 2)
  exact ⟨K, exists_J_ne_of_univ K le_rfl
    (Moduli.Sanity.irreducibleModuli_eq_univ (by decide))⟩

/-- The complex structures of a smooth family of points of Teichmüller space are smooth in the
parameter. -/
theorem contDiff_J (K : QuantumModuli g n d) {r : ℕ}
    (c : EuclideanSpace ℝ (Fin r) → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : ∀ t, IsTeichmullerPoint (c t))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ContDiff ℝ ∞ (F := EuclideanSpace ℝ (Fin (moduliDim g n))) fun t => K.J (c t) (hc t) m X :=
  FurtherTheory.Faithful.contDiff_complexStructure
    (FurtherTheory.Faithful.hasHolomorphicFamilies_charted K.toPrequantumModuli) hc hs m X

/-- Every prequantised moduli space is a quantised one in exactly one way: the complex structures of
the points of Teichmüller space are those of the moduli space, and the line bundle is holomorphic
for them. -/
theorem existsUnique_quantumModuli : ∃! K : QuantumModuli g n d, K.toPrequantumModuli = Q := by
  obtain ⟨K, hK⟩ := FurtherTheory.Faithful.exists_quantumModuli Q
  refine ⟨K, hK, ?_⟩
  rintro ⟨P, hP⟩ h
  subst hK
  change P = K.toPrequantumModuli at h
  subst h
  rfl

/-- Representations over one point are conjugate, and so are the curves that start at them. -/
theorem exists_conj (σ ρ : IrreducibleRep g n d) (h : σ.toModuli = ρ.toModuli) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U * star U = 1 ∧
      (∀ x, ρ.holonomy (FreeGroup.of x) = U * σ.holonomy (FreeGroup.of x) * star U) ∧
      ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ → γ 0 = σ →
        ∃ γ' : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ' ∧ γ' 0 = ρ ∧
          (∀ t, (γ' t).toModuli = (γ t).toModuli) ∧
          ∀ x, velocity γ' (FreeGroup.of x) = U * velocity γ (FreeGroup.of x) * star U := by
  obtain ⟨k, hk⟩ := Quotient.exact' (congrArg Subtype.val h)
  have hq : ∀ τ : IrreducibleRep g n d, (Quotient.mk'' (k⁻¹ • τ.1) : SpecialUnitaryModuli g n d) =
      Quotient.mk'' τ.1 := fun τ => Quotient.sound' ⟨k⁻¹, rfl⟩
  let c : IrreducibleRep g n d → IrreducibleRep g n d := fun τ => ⟨k⁻¹ • τ.1,
    (Moduli.Sanity.mk_mem_irreducibleModuli_iff _).1 (by rw [hq]; exact τ.toModuli.2)⟩
  have hc : c σ = ρ := Subtype.ext (inv_smul_eq_iff.2 hk.symm)
  set U : Matrix (Fin n) (Fin n) ℂ := (ConjAct.ofConjAct k⁻¹).1 with hU
  have hv : ∀ (τ : IrreducibleRep g n d) x, (c τ).holonomy (FreeGroup.of x) =
      U * τ.holonomy (FreeGroup.of x) * star U := fun τ x => by
    rw [IrreducibleRep.holonomy, IrreducibleRep.holonomy, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    rfl
  have hUU : star U * U = 1 := congrArg Subtype.val (inv_mul_cancel (ConjAct.ofConjAct k⁻¹))
  refine ⟨U, mul_eq_one_comm.1 hUU, fun x => by rw [← hv, hc], fun γ hγ h0 => ⟨fun t => c (γ t),
    fun x i j => ?_, (congrArg c h0).trans hc, fun t => Subtype.ext (hq _), fun x => ?_⟩⟩
  · simp only [hv, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (ContDiff.sum fun m _ => contDiff_const.mul (hγ x m l)).mul
      contDiff_const
  · have hd : (Matrix.of fun i j => deriv (fun t => (c (γ t)).holonomy (FreeGroup.of x) i j) 0) =
        U * (Matrix.of fun i j => deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0) *
          star U := by
      ext i j
      simp only [hv, Matrix.mul_apply, Matrix.of_apply]
      exact (HasDerivAt.fun_sum fun l _ => (HasDerivAt.fun_sum fun m _ =>
        ((hγ x m l).differentiable (by simp) 0).hasDerivAt.const_mul _).mul_const _).deriv
    rw [velocity, hd, hv, velocity]
    simp only [StarMul.star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star U) U, hUU, one_mul]

/-- Every tangent vector at the point of `ρ` is the class of a twisted form at `ρ` itself, and the
complex structure takes it to the class of the image of the form under `-*`. -/
theorem exists_harmonic_form (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∃ (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : IsAdjointDifferential h ρ f)
      (γ γ' : ℝ → IrreducibleRep g n d), IsSmoothRepCurve γ ∧ IsSmoothRepCurve γ' ∧ γ 0 = ρ ∧
      γ' 0 = ρ ∧ tangent K.toPrequantumModuli γ = v ∧
      tangent K.toPrequantumModuli γ' = (K.complexStructureData h hh ρ.toModuli).1 v ∧
      (∀ x, velocity γ (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) ∧
      ∀ x, velocity γ' (FreeGroup.of x) =
        harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x)) := by
  obtain ⟨w, hvw⟩ := (K.complexStructureData h hh ρ.toModuli).2.2.1 v
  have hJ := (K.complexStructureData h hh ρ.toModuli).2.2.2 v w hvw
  obtain ⟨γ, γ', f, hγ, hγ', h0, hm, hf, e, e', hv, hw⟩ := hvw
  obtain ⟨U, hU, hρ, hcurve⟩ := exists_conj (γ 0) ρ hm
  obtain ⟨δ, hδ, hδ0, hδm, hδv⟩ := hcurve γ hγ rfl
  obtain ⟨δ', hδ', hδ0', hδm', hδv'⟩ := hcurve γ' hγ' h0.symm
  have hUU : star U * U = 1 := mul_eq_one_comm.1 hU
  have hf' : IsAdjointDifferential h ρ fun z => U * f z * star U := by
    refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
    · simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun m _ =>
        (hf.1 m l).const_mul _).mul_const _
    · rw [Matrix.trace_mul_cycle, hUU, one_mul, hf.2.1 z]
    · rw [← Matrix.smul_mul, ← Matrix.mul_smul, hf.2.2 x z, hρ]
      simp only [StarMul.star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star U) U, hUU, one_mul, ← mul_assoc (star U) U, hUU, one_mul]
  have hper : ∀ {σ σ' : IrreducibleRep g n d} {u : ℂ → Matrix (Fin n) (Fin n) ℂ}
      (hu : IsAdjointDifferential h σ u)
      (hu' : IsAdjointDifferential h σ' fun z => U * u z * star U) y,
      harmonicPeriod h hh hu' y = U * harmonicPeriod h hh hu y * star U := by
    intro σ σ' u hu hu' y
    choose F hF using fun i j => Teichmuller.Sanity.exists_primitive (hu.1 i j)
    rw [Teichmuller.Sanity.harmonicPeriod_eq_primitive hh hu
        (fun z => Matrix.of fun i j => F i j z) hF,
      Teichmuller.Sanity.harmonicPeriod_eq_primitive hh hu'
        (fun z => U * (Matrix.of fun i j => F i j z) * star U) fun i j z hz => ?_]
    · simp only [StarMul.star_mul, star_star, star_sub, mul_sub, sub_mul, mul_assoc]
    · simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun l _ => (HasDerivAt.fun_sum fun m _ =>
        (hF m l z hz).const_mul _).mul_const _
  refine ⟨_, hf', δ, δ', hδ, hδ', hδ0, hδ0', ?_, ?_, fun x => ?_, fun x => ?_⟩
  · rw [tangent, funext hδm, hv]
    rfl
  · rw [tangent, funext hδm', hJ, hw]
    rfl
  · rw [hδv, e, hper hf]
  · have e2 : (negStarDifferential fun z => U * f z * star U) =
        fun z => U * negStarDifferential f z * star U := by
      funext z
      simp [negStarDifferential]
    rw [hδv', e', ← hper hf.negStar (e2 ▸ hf'.negStar), harmonicPeriod, harmonicPeriod, e2]

/-- Every tangent vector of the irreducible locus is the velocity of a curve of representations
through a given representative. -/
theorem exists_velocity (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ∃ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ ∧ γ 0 = ρ ∧
      tangent K.toPrequantumModuli γ = v := by
  obtain ⟨-, -, γ, -, hγ, -, h0, -, hv, -⟩ := exists_harmonic_form K h hh ρ v
  exact ⟨γ, hγ, h0, hv⟩

/-- Every point of the irreducible locus has a representative. -/
theorem toModuli_surjective : Function.Surjective
    (IrreducibleRep.toModuli : IrreducibleRep g n d → irreducibleModuli g n d) :=
  fun ⟨_, ρ, hρ, e⟩ => ⟨⟨ρ, hρ⟩, Subtype.ext e⟩

/-- So the symplectic form is determined by its values on velocities. -/
theorem omega_unique (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h)
    (F : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → ℝ)
    (hF : ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
      (hγ' : IsSmoothRepCurve γ') (h₀ : γ 0 = γ' 0),
      F (γ 0).toModuli (tangent K.toPrequantumModuli γ) (tangent K.toPrequantumModuli γ') =
        2 * ampleMultiple n d *
          atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h₀.symm)) :
    F = omega K.toPrequantumModuli := by
  funext m v w
  obtain ⟨-, ρ, hρ, rfl⟩ := m
  obtain ⟨γ, hγ, h₁, rfl⟩ := exists_velocity K h hh ⟨ρ, hρ⟩ v
  obtain ⟨γ', hγ', h₂, rfl⟩ := exists_velocity K h hh ⟨ρ, hρ⟩ w
  have e := (hF γ γ' hγ hγ' (h₁.trans h₂.symm)).trans
    (K.symplecticForm_eq γ γ' hγ hγ' (h₁.trans h₂.symm)).symm
  rw [h₁] at e
  exact e

/-- A form that vanishes on the upper half-plane has no periods. -/
theorem segmentPeriod_eq_zero {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ z : UpperHalfPlane, f z = 0) (a b : UpperHalfPlane) : segmentPeriod f a b = 0 := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, f (a + t * (b - a)) = 0 := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine hf ⟨a + t * (b - a), ?_⟩
    have h1 : ((a : ℂ) + t * (b - a)).im = (1 - t) * a.im + t * b.im := by
      simp
      ring
    rw [h1]
    rcases ht.1.eq_or_lt with rfl | h2
    · simpa using a.im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) a.im_pos.le)
        (mul_pos h2 b.im_pos)
  ext i j
  rw [segmentPeriod, Matrix.of_apply,
    intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by simp [harmonicForm, h t ht]]
  simp

/-- The multiple `n / gcd(n, d)` is positive. -/
theorem ampleMultiple_pos (hn : 0 < n) : 0 < ampleMultiple n d :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

/-- **The complex structure preserves the symplectic form.** -/
theorem omega_compatible (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    omega K.toPrequantumModuli m (K.J h hh m v) (K.J h hh m w) =
      omega K.toPrequantumModuli m v w := by
  obtain ⟨ρ, rfl⟩ := toModuli_surjective m
  obtain ⟨f, hf, γ, γ', hγ, hγ', h0, h0', rfl, hv, e, e'⟩ := exists_harmonic_form K h hh ρ v
  obtain ⟨u, hu, δ, δ', hδ, hδ', k0, k0', rfl, hw, i, i'⟩ := exists_harmonic_form K h hh ρ w
  have h1 := omega_velocityCocycle K.toPrequantumModuli γ δ hγ hδ h0 k0
  have h2 := omega_velocityCocycle K.toPrequantumModuli γ' δ' hγ' hδ' h0' k0'
  rw [FurtherNotions.atiyahBottPairing_smul_I (c := hγ.velocityCocycle h0)
    (c' := hδ.velocityCocycle k0) K.two_le_genus hh hf hu e i e' i', ← h1, hv, hw, h0, h0'] at h2
  exact h2

/-- **The complex structure is positive for the symplectic form**, as on a Kähler manifold. -/
theorem omega_positive (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    {v : EuclideanSpace ℝ (Fin (moduliDim g n))} (hv : v ≠ 0) :
    0 < omega K.toPrequantumModuli m v (K.J h hh m v) := by
  obtain ⟨ρ, rfl⟩ := toModuli_surjective m
  obtain ⟨f, hf, γ, γ', hγ, hγ', rfl, h0, rfl, hJ, e, e'⟩ := exists_harmonic_form K h hh ρ v
  have h1 := omega_velocityCocycle K.toPrequantumModuli γ γ' hγ hγ' rfl h0
  rw [hJ] at h1
  refine lt_of_lt_of_eq (mul_pos ?_ (FurtherNotions.atiyahBottPairing_smul_I_pos
    (c := hγ.velocityCocycle rfl) K.two_le_genus hh hf e e' ?_)) h1.symm
  · have := ampleMultiple_pos (d := d) K.rank_pos
    positivity
  · by_contra! hf0
    have hpair : (K.complexStructureData h hh (γ 0).toModuli).1 (tangent K.toPrequantumModuli γ) =
        tangent K.toPrequantumModuli γ :=
      complex_structure_eq K h hh γ γ f hγ hγ rfl hf e fun x => by
        rw [e, harmonicPeriod, harmonicPeriod, ← UpperHalfPlane.coe_I, segmentPeriod_eq_zero hf0,
          segmentPeriod_eq_zero fun z => by simp [negStarDifferential, hf0 z]]
    have h2 := (K.complexStructureData h hh (γ 0).toModuli).2.1 (tangent K.toPrequantumModuli γ)
    rw [hpair, hpair] at h2
    exact hv ((smul_eq_zero.1 ((two_smul ℝ _).trans (add_eq_zero_iff_eq_neg.2 h2))).resolve_left
      two_ne_zero)

/-- So the symplectic form is nondegenerate. -/
theorem omega_nondegenerate (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n)))
    (hv : ∀ w, omega K.toPrequantumModuli m v w = 0) : v = 0 := by
  by_contra h0
  exact (omega_positive K h hh m h0).ne' (hv _)

/-- In genus two there is a point of Teichmüller space, so no hypothesis is needed. -/
theorem omega_nondegenerate_two (K : QuantumModuli 2 n d) (m : irreducibleModuli 2 n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim 2 n)))
    (hv : ∀ w, omega K.toPrequantumModuli m v w = 0) : v = 0 :=
  omega_nondegenerate K _ Teichmuller.Sanity.isTeichmullerPoint_hexagonMarking m v hv

/-- **Tangent vectors are classes of the first cohomology.**  The tangent vector of a curve of
representations vanishes exactly when the velocity of the curve is a coboundary. -/
theorem tangent_eq_zero_iff (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) :
    tangent K.toPrequantumModuli γ = 0 ↔ ∃ X : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧
      ∀ w, velocity γ w = X - (γ 0).holonomy w * X * star ((γ 0).holonomy w) := by
  refine ⟨fun h0 => ?_, fun ⟨X, _, hX⟩ => omega_nondegenerate K h hh (γ 0).toModuli _ fun w => ?_⟩
  · have hpos := ampleMultiple_pos (d := d) K.rank_pos
    obtain ⟨X, hX⟩ := FurtherTheory.Faithful.exists_coboundary_of_atiyahBottPairing_eq_zero
      (c := hγ.velocityCocycle rfl) fun c' => by
        obtain ⟨δ, hδ, hδ0, rfl⟩ := FurtherNotions.exists_velocityCocycle_eq (γ 0) c'
        have h1 := omega_velocityCocycle K.toPrequantumModuli γ δ hγ hδ rfl hδ0
        have h2 : omega K.toPrequantumModuli (γ 0).toModuli 0 (tangent K.toPrequantumModuli δ) =
          0 := DFunLike.congr_fun (map_zero (K.symplecticForm (γ 0).toModuli)) _
        rw [h0, h2] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
    exact ⟨X.1, X.2.1, fun w => congrArg (fun c => c.1 w) hX⟩
  · obtain ⟨δ, hδ, hδ0, rfl⟩ := exists_velocity K h hh (γ 0) w
    rw [omega_velocityCocycle K.toPrequantumModuli γ δ hγ hδ rfl hδ0,
      Moduli.Sanity.atiyahBottPairing_coboundary X _ _ hX, mul_zero]

/-- The mapping class group acts by symplectic maps: an automorphism `α` of the extended surface
group that fixes its centre takes the velocities of two curves of representations to velocities
with the same value of the symplectic form. -/
theorem omega_mappingClass (α : SurfaceGroupExtension.centreAut g)
    (γ γ' δ δ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h₀ : γ 0 = γ' 0) (h : ∀ t, (δ t).1 = α • (γ t).1) (h' : ∀ t, (δ' t).1 = α • (γ' t).1) :
    omega Q (δ 0).toModuli (tangent Q δ) (tangent Q δ') =
      omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') := by
  have hδ := FurtherNotions.SymplecticAction.isSmoothRepCurve_of_eq_smul α hγ h
  have hδ' := FurtherNotions.SymplecticAction.isSmoothRepCurve_of_eq_smul α hγ' h'
  have h₁ : δ 0 = δ' 0 := Subtype.ext ((h 0).trans ((congrArg (α • ·.1) h₀).trans (h' 0).symm))
  refine (Q.symplecticForm_eq δ δ' hδ hδ' h₁).trans
    (Eq.trans ?_ (Q.symplecticForm_eq γ γ' hγ hγ' h₀).symm)
  rw [FurtherNotions.SymplecticAction.atiyahBottPairing_velocityCocycle_smul α hγ hγ' h₀.symm hδ hδ'
    h₁.symm h h']

/-! ### The form of Atiyah and Bott -/

/-- The form of Atiyah and Bott on the tangent vectors of two curves of representations through `ρ`
is the pairing `∫ {φ₁ ∧ φ₂}` of the cocycles that represent them. -/
theorem atiyahBott_velocityCocycle {ρ : IrreducibleRep g n d} (γ γ' : ℝ → IrreducibleRep g n d)
    (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h : γ 0 = ρ) (h' : γ' 0 = ρ) :
    atiyahBott Q ρ.toModuli (tangent Q γ) (tangent Q γ') =
      atiyahBottPairing (hγ.velocityCocycle h) (hγ'.velocityCocycle h') := by
  subst h
  unfold tangent
  rw [Q.charted_eq]
  exact (moduliForm Q.two_le_genus n d).2.2 γ γ' hγ hγ' h'.symm

/-- The form of Atiyah and Bott is the Chern form of `L` in another scale. -/
theorem atiyahBott_eq (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    atiyahBott Q m X Y = omega Q m X Y / (2 * ampleMultiple n d) := by
  have h : omega Q m X Y = 2 * ampleMultiple n d * atiyahBott Q m X Y :=
    Q.symplecticForm_apply m X Y
  have := ampleMultiple_pos (d := d) Q.rank_pos
  rw [h]
  field_simp

/-- **The moduli space is a Kähler manifold for the form of Atiyah and Bott**: the complex structure
of every point of Teichmüller space preserves it and is positive for it. -/
theorem atiyahBott_kaehler (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    atiyahBott K.toPrequantumModuli m (K.J h hh m v) (K.J h hh m w) =
        atiyahBott K.toPrequantumModuli m v w ∧
      (v ≠ 0 → 0 < atiyahBott K.toPrequantumModuli m v (K.J h hh m v)) := by
  have h0 : (0 : ℝ) < 2 * ampleMultiple n d :=
    mul_pos two_pos (Nat.cast_pos.2 (ampleMultiple_pos K.rank_pos))
  refine ⟨(atiyahBott_eq _ m _ _).trans (Eq.trans ?_ (atiyahBott_eq _ m v w).symm), fun hv =>
    (div_pos (omega_positive K h hh m hv) h0).trans_eq (atiyahBott_eq _ m _ _).symm⟩
  exact congrArg (· / (2 * ampleMultiple n d : ℝ)) (omega_compatible K h hh m v w)

/-- The form of Atiyah and Bott does not depend on the choice of the line bundle. -/
theorem atiyahBott_unique (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h)
    (F : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → ℝ)
    (hF : ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
      (hγ' : IsSmoothRepCurve γ') (h₀ : γ 0 = γ' 0),
      F (γ 0).toModuli (tangent K.toPrequantumModuli γ) (tangent K.toPrequantumModuli γ') =
        atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h₀.symm)) :
    F = fun m X Y => atiyahBott K.toPrequantumModuli m X Y := by
  funext m v w
  obtain ⟨ρ, rfl⟩ := toModuli_surjective m
  obtain ⟨γ, hγ, rfl, rfl⟩ := exists_velocity K h hh ρ v
  obtain ⟨γ', hγ', h₂, rfl⟩ := exists_velocity K h hh (γ 0) w
  rw [hF γ γ' hγ hγ' h₂.symm, atiyahBott_velocityCocycle _ γ γ' hγ hγ' rfl h₂]

/-- The mapping class group preserves the form of Atiyah and Bott. -/
theorem atiyahBott_mappingClass (α : SurfaceGroupExtension.centreAut g)
    (γ γ' δ δ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ')
    (h₀ : γ 0 = γ' 0) (h : ∀ t, (δ t).1 = α • (γ t).1) (h' : ∀ t, (δ' t).1 = α • (γ' t).1) :
    atiyahBott Q (δ 0).toModuli (tangent Q δ) (tangent Q δ') =
      atiyahBott Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') := by
  rw [atiyahBott_eq, atiyahBott_eq, omega_mappingClass Q α γ γ' δ δ' hγ hγ' h₀ h h']

/-- The complex plane is rotated by `√-1` when the pairs are `(v, √-1 v)`. -/
theorem isRotationBy_mul_I :
    IsRotationBy (fun v w : ℂ => w = Complex.I * v) (ContinuousLinearMap.mul ℝ ℂ Complex.I) := by
  refine ⟨fun v => ?_, fun v => ⟨_, rfl⟩, fun v w hw => hw.symm⟩
  simp [← mul_assoc]

/-- The identity is no rotation, even for the pairs `(v, v)`: its square is not `-1`. -/
theorem not_isRotationBy_id :
    ¬ IsRotationBy (fun v w : ℂ => w = v) (ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have h1 := h.1 1
  norm_num [Complex.ext_iff] at h1

/-- Without pairs nothing is a rotation: every vector has to be the first member of a pair. -/
theorem not_isRotationBy_empty :
    ¬ IsRotationBy (fun _ _ : ℂ => False) (ContinuousLinearMap.mul ℝ ℂ Complex.I) :=
  fun h => (h.2.1 1).elim fun _ hw => hw

/-- The weight of the forms of `IsAdjointDifferential` is that of one-forms: the inverse square of
the factor `cz + d` is the derivative of the Möbius transformation. -/
theorem hasDerivAt_moebius (a : SL(2, ℝ)) (z : ℂ) (hz : automorphyFactor a z ≠ 0) :
    HasDerivAt (fun w => ((a.1 0 0 : ℂ) * w + a.1 0 1) / automorphyFactor a w)
      (automorphyFactor a z ^ 2)⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ => (a.1 0 0 : ℂ) * w + a.1 0 1) (a.1 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (a.1 0 0 : ℂ)).add_const (a.1 0 1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => automorphyFactor a w) (a.1 1 0) z := by
    simpa [automorphyFactor] using
      ((hasDerivAt_id z).const_mul (a.1 1 0 : ℂ)).add_const (a.1 1 1 : ℂ)
  refine (h1.div h2 hz).congr_deriv ?_
  have hdet : (a.1 0 0 : ℂ) * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 := by
    have h := (Matrix.det_fin_two a.1).symm.trans a.2
    exact_mod_cast h
  rw [inv_eq_one_div]
  congr 1
  simp only [automorphyFactor]
  linear_combination hdet

/-- The pointwise invariance of the pairing of Atiyah and Bott under `-*`: the rotated forms of
`f` and `f'` have the same pairing as the forms, so that `Ω(J X, J Y) = Ω(X, Y)`. -/
theorem negStarDifferential_compatible :
    ∀ (m : ℕ) (f f' : ℂ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ),
      let φ := fun (u : Matrix (Fin m) (Fin m) ℂ) (v : ℂ) => v • u - star (v • u)
      let pairing := fun u u' => φ u 1 * φ u' Complex.I - φ u Complex.I * φ u' 1
      pairing (negStarDifferential f z) (negStarDifferential f' z) = pairing (f z) (f' z) := by
  intro m f f' z φ pairing
  have key : ∀ u u' : Matrix (Fin m) (Fin m) ℂ,
      pairing u u' = (2 * Complex.I) • (u * star u' - star u * u') := fun u u' => by
    simp only [pairing, φ, star_smul, one_smul, Complex.star_def, Complex.conj_I, map_one, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, neg_smul, sub_neg_eq_add, smul_sub, mul_add, add_mul]
    module
  simp only [key, negStarDifferential, star_smul, Complex.star_def, Complex.conj_I,
    smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, Complex.I_mul_I, mul_neg, neg_neg, one_smul]

/-- The fibre through a point is a circle: `c ↦ c • p` is a closed embedding onto it. -/
theorem isClosedEmbedding_orbit (p : Q.Total) :
    Topology.IsClosedEmbedding (fun c : Circle => c • p) ∧
      Set.range (fun c : Circle => c • p) = Q.proj ⁻¹' {Q.proj p} :=
  LineBundle.Sanity.isClosedEmbedding_orbit Q.toModuliLineBundle p

/-- The bundle is locally trivial over the whole moduli space, reducible points included: near
every point it has a continuous section. -/
theorem exists_local_section (m : SpecialUnitaryModuli g n d) :
    ∃ U : Set (SpecialUnitaryModuli g n d), IsOpen U ∧ m ∈ U ∧
      ∃ σ : U → Q.Total, Continuous σ ∧ ∀ x : U, Q.proj (σ x) = x :=
  LineBundle.Sanity.exists_local_section Q.toModuliLineBundle m

/-- The curve of rotations of a point of the bundle. -/
def rotationCurve (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) (t : ℝ) :
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  ⟨Circle.exp t • p.1, by rw [proj_smul]; exact p.2⟩

/-- Smoothness of a function on the irreducible locus in the charts of `Q`. -/
def IsSmoothFunction (f : irreducibleModuli g n d → ℝ) : Prop :=
  letI := Q.charted
  ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f

/-- Two prequantised moduli spaces have the same smooth functions. -/
theorem isSmoothFunction_iff (Q' : PrequantumModuli g n d) (f : irreducibleModuli g n d → ℝ) :
    IsSmoothFunction Q f ↔ IsSmoothFunction Q' f :=
  (Q.smooth_iff f).trans (Q'.smooth_iff f).symm

/-- A continuous map of manifolds that takes smooth functions back to smooth functions is smooth. -/
theorem contMDiff_of_comp {m : ℕ} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M'] [IsManifold (𝓡 m) ∞ M'] {f : M → M'}
    (hf : Continuous f) (h : ∀ u : M' → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u →
      ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => u (f x)) : ContMDiff (𝓡 m) (𝓡 m) ∞ f := by
  refine fun x => contMDiffAt_iff_target.2 ⟨hf.continuousAt,
    FurtherTheory.Faithful.contMDiffAt_euclideanSpace fun i => ?_⟩
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction (𝓡 m) (f x)) := inferInstance
  have h1 : ContMDiffOn (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (extChartAt (𝓡 m) (f x))
      (chartAt (EuclideanSpace ℝ (Fin m)) (f x)).source := contMDiffOn_extChartAt
  have hs : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun y =>
      b y • (extChartAt (𝓡 m) (f x) y : EuclideanSpace ℝ (Fin m)) i :=
    b.contMDiff_smul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn h1)
  refine (h _ hs x).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually b.eventuallyEq_one] with z hz
  simp [hz]

/-- **The smooth structure of the moduli space is unique**: a homeomorphism from a manifold whose
smooth functions are smooth along smooth curves of representations is a diffeomorphism. -/
theorem smooth_structure_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) M]
    [IsManifold (𝓡 (moduliDim g n)) ∞ M] (e : M ≃ₜ irreducibleModuli g n d)
    (he : ∀ f : M → ℝ, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ↔ ∀ γ : ℝ → IrreducibleRep g n d,
      IsSmoothRepCurve γ → ContDiff ℝ ∞ fun t => f (e.symm (γ t).toModuli)) :
    letI := Q.charted
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ e ∧
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ e.symm := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  have : T2Space M := e.symm.t2Space
  exact ⟨contMDiff_of_comp e.continuous fun u hu => (he _).2 fun γ hγ => by
      simpa using (Q.smooth_iff u).1 hu γ hγ,
    contMDiff_of_comp e.symm.continuous fun u hu => (Q.smooth_iff _).2 ((he u).1 hu)⟩

/-- A smooth function is smooth along a smooth curve of representations. -/
theorem contDiff_comp_repCurve (f : irreducibleModuli g n d → ℝ) (hf : IsSmoothFunction Q f)
    (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) :
    ContDiff ℝ ∞ (f ∘ fun t => (γ t).toModuli) :=
  (Q.smooth_iff f).1 hf γ hγ

/-- The character of a word: the real part of the trace of the holonomy along it, a function on
the moduli space. -/
def wordCharacter (w : FreeGroup (Fin g × Fin 2)) (m : SpecialUnitaryModuli g n d) : ℝ :=
  Quotient.liftOn' m
    (fun ρ => (Matrix.trace (FreeGroup.lift (fun x => ρ.1 (some x)) w).1).re) fun ρ σ h => by
      obtain ⟨k, hk⟩ := h
      have hc : FreeGroup.lift (fun x => ρ.1 (some x)) =
          (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp
            (FreeGroup.lift fun x => σ.1 (some x)) :=
        FreeGroup.ext_hom _ _ fun x => by
          simp only [← hk, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
            MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
          rfl
      simp only [hc, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulAut.conj_apply, Submonoid.coe_mul]
      rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]

/-- The character of a word is smooth along every smooth curve of representations. -/
theorem contDiff_wordCharacter (w : FreeGroup (Fin g × Fin 2)) (γ : ℝ → IrreducibleRep g n d)
    (hγ : IsSmoothRepCurve γ) :
    ContDiff ℝ ∞ fun t => wordCharacter w (γ t).toModuli.1 :=
  Complex.reCLM.contDiff.comp
    (ContDiff.sum (s := Finset.univ) fun i _ => hγ.contDiff_holonomy w i i)

/-- A function that is smooth along the curves of representations, as the continuous function
that the description of the smooth functions makes it. -/
def ofSmoothAlongCurves (f : irreducibleModuli g n d → ℝ)
    (h : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      ContDiff ℝ ∞ fun t => f (γ t).toModuli) : C(irreducibleModuli g n d, ℝ) :=
  ⟨f, letI := Q.charted; ((Q.smooth_iff f).2 h).continuous⟩

/-- The characters of the words, being smooth along the curves of representations, are
continuous functions on the irreducible locus with the expected values: the converse direction
of the description of the smooth functions. -/
theorem wordCharacter_smooth_continuous (w : FreeGroup (Fin g × Fin 2))
    (m : irreducibleModuli g n d) :
    ofSmoothAlongCurves Q (fun q => wordCharacter w q.1) (contDiff_wordCharacter w) m =
      wordCharacter w m.1 :=
  rfl

/-- Smoothness of a vector field on the bundle over the irreducible locus. -/
def IsSmoothField (X : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
    TangentSpace (𝓡 (moduliDim g n + 1)) p) : Prop :=
  ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
    fun p => (⟨p, X p⟩ : TangentBundle (𝓡 (moduliDim g n + 1))
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})

/-- The image of a vector field in the tangent spaces of the moduli space. -/
def projField (X : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
    TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := Q.charted
  mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base Q) p (X p)

/-- The bracket of two horizontal fields has the vertical part `2πΩ`. -/
theorem horizontal_bracket
    (X Y : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
      TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (hX : IsSmoothField Q X) (hY : IsSmoothField Q Y)
    (hX₀ : ∀ p, Q.θ p (X p) = 0) (hY₀ : ∀ p, Q.θ p (Y p) = 0)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Q.θ p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) =
      2 * π * omega Q (base Q p) (projField Q X p) (projField Q Y p) := by
  have h := Q.curvature X Y hX hY p
  rw [show (fun q => Q.θ q (Y q)) = fun _ => (0 : ℝ) from funext hY₀,
    show (fun q => Q.θ q (X q)) = fun _ => (0 : ℝ) from funext hX₀] at h
  erw [mfderiv_const, sub_self, zero_sub] at h
  rw [← neg_inj, ← neg_mul]
  exact h

/-- **The symplectic form is closed**: so is its pull-back to the circle bundle, whose projection
is a submersion. -/
theorem omega_closed
    (X Y Z : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
      TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (hX : IsSmoothField Q X) (hY : IsSmoothField Q Y) (hZ : IsSmoothField Q Z)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    let F := fun V W q => omega Q (base Q q) (projField Q V q) (projField Q W q)
    let b := VectorField.mlieBracket (𝓡 (moduliDim g n + 1))
    (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (F Y Z) p (X p)) : ℝ) +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (F Z X) p (Y p)) : ℝ) +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (F X Y) p (Z p)) : ℝ) =
        F (b X Y) Z p + F (b Y Z) X p + F (b Z X) Y p :=
  let := Q.charted
  FurtherNotions.closed_of_curvature
    (F := fun q v w => omega Q (base Q q)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base Q) q v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base Q) q w))
    Q.contMDiff_θ (neg_ne_zero.2 Real.two_pi_pos.ne') Q.curvature hX hY hZ p

/-- **The curvature of the connection is a constant times the form of Atiyah and Bott**, read on the
bracket of two horizontal fields. -/
theorem horizontal_bracket_atiyahBott
    (X Y : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
      TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (hX : IsSmoothField Q X) (hY : IsSmoothField Q Y)
    (hX₀ : ∀ p, Q.θ p (X p) = 0) (hY₀ : ∀ p, Q.θ p (Y p) = 0)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Q.θ p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) =
      4 * π * ampleMultiple n d * atiyahBott Q (base Q p) (projField Q X p) (projField Q Y p) := by
  have := ampleMultiple_pos (d := d) Q.rank_pos
  rw [horizontal_bracket Q X Y hX hY hX₀ hY₀, atiyahBott_eq]
  field_simp
  ring

/-- A tangent vector of the moduli space has exactly one horizontal lift at a point of the
bundle. -/
theorem existsUnique_horizontal (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    letI := Q.charted
    ∃! w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (base Q) p w = v ∧ Q.θ p w = 0 :=
  LineBundle.Sanity.existsUnique_horizontal Q.toModuliLineBundle p v

/-- Every point over the start of a smooth family of representations, reducible ones included,
begins a continuous lift of the family that is horizontal wherever the family is irreducible. -/
theorem exists_lift_through
    (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (hγ : ∀ (x : Fin g × Fin 2) (i j : Fin n),
      ContDiff ℝ ∞ fun t => ((γ t).1 (some x)).1 i j)
    (p : Q.Total) (hp : Q.proj p = Quotient.mk'' (γ 0)) :
    ∃ c : ℝ → Q.Total, Continuous c ∧ c 0 = p ∧ (∀ t, Q.proj (c t) = Quotient.mk'' (γ t)) ∧
      ∀ (t : ℝ) (q : ℝ → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}),
        (∀ᶠ s in nhds t, (q s).1 = c s) → IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ q t :=
  LineBundle.Sanity.exists_lift_through Q.toModuliLineBundle γ hγ p hp

/-- A horizontal lift of a family of representations starts over its first member. -/
theorem proj_horizontal_lift_zero
    (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d))
    (hγ : ∀ (x : Fin g × Fin 2) (i j : Fin n),
      ContDiff ℝ ∞ fun t => ((γ t).1 (some x)).1 i j) :
    Q.proj ((Q.exists_horizontal_lift γ hγ).choose 0) = Quotient.mk'' (γ 0) :=
  (Q.exists_horizontal_lift γ hγ).choose_spec.2.1 0

/-- For coprime rank and degree the whole bundle lies over the irreducible locus, so the
manifold, the form and the connection live on all of it. -/
theorem forall_proj_mem_of_coprime [NeZero n] (hd : Nat.Coprime d.val n) (p : Q.Total) :
    Q.proj p ∈ irreducibleModuli g n d :=
  (Moduli.Sanity.irreducibleModuli_eq_univ (g := g) hd).symm ▸ Set.mem_univ _

/-- For coprime rank and degree the moduli space is a compact manifold. -/
theorem compactSpace_irreducibleModuli [NeZero n] (Q : PrequantumModuli g n d)
    (hd : Nat.Coprime d.val n) : CompactSpace (irreducibleModuli g n d) := by
  have : CompactSpace (SpecialUnitaryModuli g n d) :=
    ⟨by simpa [Set.image_univ, (proj_surjective Q).range_eq] using
      isCompact_univ.image Q.isQuotientMap_proj.continuous⟩
  rw [Moduli.Sanity.irreducibleModuli_eq_univ hd]
  exact isCompact_iff_compactSpace.1 isCompact_univ

/-- In rank six and degree four the ample generator has three times the class of the pairing of
Atiyah and Bott. -/
theorem ampleMultiple_six_four : ampleMultiple 6 4 = 3 := rfl

/-- The rotation `-*` takes the harmonic form `dz - dz̄` to `√-1 (dz + dz̄)`: on the segment
from `i` to `i + s` the period becomes `2√-1 s`. -/
theorem segmentPeriod_negStarDifferential (s : ℝ) :
    segmentPeriod (negStarDifferential fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) Complex.I
      (Complex.I + s) 0 0 = 2 * Complex.I * s := by
  simp [segmentPeriod, harmonicForm, negStarDifferential]
  ring

/-- The rotation `-*` takes the form `X dx` to `-X dy`. -/
theorem harmonicForm_negStarDifferential {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (z v : ℂ) : harmonicForm (fun _ => (1 / 2 : ℂ) • X) z v = v.re • X ∧
      harmonicForm (negStarDifferential fun _ => (1 / 2 : ℂ) • X) z v = -(v.im • X) := by
  constructor <;> ext i j <;>
    simp [harmonicForm, negStarDifferential, star_smul, hX, Complex.ext_iff] <;>
    constructor <;> ring

/-- The pointwise compatibility of `-*` with the pairing of Atiyah and Bott: where `f` does not
vanish, its harmonic form `α` and the rotated form `β` have `tr(α(1) β(i) - α(i) β(1)) > 0`, so
that `Ω(X, J X) > 0`. -/
theorem negStarDifferential_positive :
    ∀ (m : ℕ) (f : ℂ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ), f z ≠ 0 →
      let α := fun v : ℂ => v • f z - star (v • f z)
      let β := fun v : ℂ => v • negStarDifferential f z - star (v • negStarDifferential f z)
      0 < (Matrix.trace (α 1 * β Complex.I - α Complex.I * β 1)).re := by
  intro m f z hf α β
  have h : α 1 * β Complex.I - α Complex.I * β 1 =
      (2 : ℝ) • (f z * star (f z) + star (f z) * f z) := by
    simp only [α, β, negStarDifferential, one_smul, smul_smul, Complex.I_mul_I, star_smul,
      Complex.star_def, Complex.conj_I, map_neg, map_one, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, neg_mul, mul_neg, neg_smul, one_smul]
    match_scalars <;> norm_num [Complex.I_sq]
  rw [h, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (star (f z)), Complex.smul_re,
    Complex.add_re]
  obtain ⟨i, j, hij⟩ : ∃ i j, f z i j ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hf (Matrix.ext hne)
  have hpos : 0 < (Matrix.trace (f z * star (f z))).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩⟩
  simp only [smul_eq_mul]
  linarith

/-- The area form of the plane. -/
def area : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

theorem area_apply (v w : ℂ) : area v w = v.re * w.im - v.im * w.re := by
  simp [area]

/-! ### Kähler manifolds -/

/-- A Kähler manifold in the sense of `IsKahler` is one in the sense of `Manifold.KahlerStructure`:
with complex coordinates the complex structures are smooth and integrable. -/
theorem exists_kahlerStructure {m r : ℕ} (hr : m = 2 * r) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
    {J : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x} (h : IsKahler (𝓡 m) Ω J)
    (hΩ : ∃ σ : SymplecticForm (𝓡 m) M, ∀ x v w, σ.toFun x ![v, w] = Ω x v w) :
    ∃ K : Manifold.KahlerStructure (𝓡 m) Ω, K.J = J := by
  obtain ⟨σ, hσ⟩ := hΩ
  obtain ⟨τ, hτ⟩ := FurtherNotions.HitchinOperator.exists_smul_symplecticForm σ
    (inv_ne_zero Real.two_pi_pos.ne')
  obtain ⟨hs, hc⟩ := FurtherTheory.Faithful.isSmoothForm_and_extDeriv_eq_zero τ
  have hτ' : ∀ x (v w : TangentSpace (𝓡 m) x), τ.toFun x ![v, w] = (2 * π)⁻¹ * Ω x v w :=
    fun x v w => (hτ x _).trans (congrArg _ (hσ x v w))
  refine FurtherNotions.HitchinOperator.exists_kahlerStructure (r := r)
    (Ω₀ := fun x v w => (2 * π)⁻¹ * Ω x v w)
    ⟨⟨τ.toFun, hs, hc, fun x v w => (hτ' x v w).symm⟩, fun x v => ?_,
      fun x v w => congrArg _ (h.1 x v w), fun x v hv => ?_⟩ τ hτ'
    (fun x v w => (mul_inv_cancel_left₀ Real.two_pi_pos.ne' _).symm) fun x =>
      FurtherTheory.Faithful.exists_isHolomorphicChart (fun v hv => ?_)
        ((finrank_euclideanSpace_fin).trans hr)
  · obtain ⟨r, ζ, hb, hζ⟩ := h.2.2 x
    let D : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ := mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ x
    have h1 : ∀ v : EuclideanSpace ℝ (Fin m), D (J x v) = Complex.I • D v := hζ.self_of_nhds.2
    have h2 : D (J x (J x v)) = D (-v) := by
      rw [map_neg, ← neg_one_smul ℂ, ← Complex.I_mul_I, mul_smul, ← h1]
      exact h1 _
    exact hb.1 h2
  · exact mul_pos (inv_pos.2 Real.two_pi_pos) (h.2.1 x v hv)
  · obtain ⟨r, ζ, hb, hζ⟩ := h.2.2 x
    obtain ⟨a, ha⟩ := Function.ne_iff.1 fun h0 => hv (hb.1 (h0.trans (map_zero _).symm))
    have hd : ∀ y, ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ ζ y → ∀ w,
        FurtherTheory.Faithful.dComplex (𝓡 m) (fun y => ζ y a) y w =
          Disproofs.rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ y w a := fun y hy w =>
      congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ => L w)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) a).hasMFDerivAt.comp y
          (hy.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)
    refine ⟨fun y => ζ y a, hζ.mono fun y hy => ?_, ?_⟩
    · refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ)
        a).contMDiff.contMDiffAt.comp y hy.1, fun w => ?_⟩
      exact (hd y hy.1 _).trans ((congrFun (hy.2 w) a).trans
        (congrArg (Complex.I * ·) (hd y hy.1 w).symm))
    · rw [hd x hζ.self_of_nhds.1]
      exact ha

/-- The moduli space is a Kähler manifold for every point of Teichmüller space. -/
theorem isKahler_J (K : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    letI := K.charted
    IsKahler (𝓡 (moduliDim g n)) (atiyahBott K.toPrequantumModuli) (K.J h hh) := by
  have key : ∀ A : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d),
      A = (moduliAtlas K.two_le_genus n d).1 → ∀ J : irreducibleModuli g n d →
        EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
      J = (moduliComplexStructure K.two_le_genus h hh).1 →
        IsKahler (𝓡 (moduliDim g n)) (atiyahBott K.toPrequantumModuli) J := by
    rintro _ rfl _ rfl
    exact (moduliComplexStructure K.two_le_genus h hh).2.2
  exact key _ K.charted_eq _ rfl

/-- It is one also in the sense of `Manifold.KahlerStructure`, with the symplectic form of Atiyah
and Bott and the complex structure `-*`. -/
theorem exists_kahlerStructure_J (K : QuantumModuli g n d)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    letI := K.charted
    haveI : IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) := K.isManifold
    ∃ S : Manifold.KahlerStructure (𝓡 (moduliDim g n)) (atiyahBott K.toPrequantumModuli),
      S.J = K.J h hh := by
  let := K.charted
  have := K.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  refine exists_kahlerStructure rfl (isKahler_J K h hh) ?_
  have key : ∀ (A : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n)))
      (irreducibleModuli g n d)) [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)],
      A = (moduliAtlas K.two_le_genus n d).1 →
        ∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
          ∀ m v w, σ.toFun m ![v, w] = atiyahBott K.toPrequantumModuli m v w := by
    rintro _ _ rfl
    exact (moduliForm K.two_le_genus n d).2.1
  exact key _ K.charted_eq

/-- A vector space with a constant symplectic form and a constant complex structure is a Kähler
manifold when the complex structure preserves the form and the form is positive for it. -/
theorem isKahler_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] E} (h1 : ∀ v w, Ω (J v) (J w) = Ω v w)
    (h2 : ∀ v, v ≠ 0 → 0 < Ω v (J v)) {r : ℕ} (L : E →L[ℝ] Fin r → ℂ) (hL : Function.Bijective L)
    (hJ : ∀ v, L (J v) = Complex.I • L v) :
    IsKahler 𝓘(ℝ, E) (fun _ : E => Ω) (fun _ => J) := by
  have hd : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℂ) L y = L := fun y => L.hasMFDerivAt.mfderiv
  refine ⟨fun _ => h1, fun _ => h2, fun x => ⟨r, L, ?_, .of_forall fun y =>
    ⟨L.contMDiff y, fun v => ?_⟩⟩⟩ <;> beta_reduce <;> rw [hd]
  exacts [hL, hJ v]

/-- The plane with its area form is a Kähler manifold for the multiplication by `√-1`, but not for
the multiplication by `-√-1`. -/
theorem isKahler_plane :
    IsKahler 𝓘(ℝ, ℂ) (fun _ : ℂ => area) (fun _ => ContinuousLinearMap.mul ℝ ℂ Complex.I) ∧
      ¬ IsKahler 𝓘(ℝ, ℂ) (fun _ : ℂ => area)
        (fun _ => ContinuousLinearMap.mul ℝ ℂ (-Complex.I)) := by
  refine ⟨isKahler_const (fun v w => ?_) (fun v hv => ?_)
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℂ)
    ⟨fun v w h => congrFun h 0, fun u => ⟨u 0, funext fun i => by
      rw [Subsingleton.elim i 0]
      rfl⟩⟩ fun v => rfl, fun h => ?_⟩
  · simp [area_apply]
    ring
  · refine (Complex.normSq_pos.2 hv).trans_eq ?_
    simp [area_apply, Complex.normSq_apply]
  · have h1 : 0 < area 1 (-Complex.I * 1) := h.2.1 0 (1 : ℂ) (one_ne_zero (α := ℂ))
    rw [area_apply] at h1
    norm_num at h1

open Manifold.FourSpace in
/-- On `ℝ⁴` with its standard symplectic form, the complex structure of `ℂ²` gives a Kähler
manifold.  Two fields of complex structures for which the form is positive do not: `tameStructure`
does not preserve the form, and `shearStructure`, which does, has no complex coordinates. -/
theorem isKahler_fourSpace : IsKahler (𝓡 4) form (fun _ => complexStructure) ∧
    ¬ IsKahler (𝓡 4) form (fun _ => tameStructure) ∧
      ¬ IsKahler (𝓡 4) form fun x => shearStructure x := by
  refine ⟨isKahler_const pairing_complexStructure (fun _ hv => pairing_complexStructure_pos hv)
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      (EuclideanSpace.proj (![0, 2] i)).smulRight (1 : ℂ) +
        (EuclideanSpace.proj (![1, 3] i)).smulRight Complex.I)
    ⟨fun v w h => ?_, fun u => ⟨!₂[(u 0).re, (u 0).im, (u 1).re, (u 1).im], ?_⟩⟩ fun v => ?_,
    fun h => pairing_tameStructure_ne (h.1 0 _ _), fun h => ?_⟩
  · have h0 : v 0 = w 0 ∧ v 1 = w 1 := by simpa [Complex.ext_iff] using congrFun h 0
    have h1 : v 2 = w 2 ∧ v 3 = w 3 := by simpa [Complex.ext_iff] using congrFun h 1
    ext i
    fin_cases i
    exacts [h0.1, h0.2, h1.1, h1.2]
  · funext i
    fin_cases i <;> simp
  · funext i
    fin_cases i <;> simp [complexStructure_apply, Complex.ext_iff]
  · obtain ⟨K, hK⟩ := exists_kahlerStructure (r := 2) rfl h ⟨symplecticForm, symplecticForm_apply⟩
    exact mlieBracket_nijenhuis_shearStructure_ne K.J (fun x => congrFun hK x) _ _ (fun _ => rfl)
      (fun _ => rfl) (K.nijenhuis (fun _ => EuclideanSpace.single 0 1)
        (fun _ => EuclideanSpace.single 2 1) (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
        (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0)

open Manifold.FourSpace in
/-- **The moduli space is a Kähler manifold** for every point of Teichmüller space, with the form of
Atiyah and Bott and the complex structure `-*`, as the plane and `ℝ⁴` are for the multiplication by
`√-1`.  They are not for three other fields of complex structures: for the first the form is not
positive, the second does not preserve it and the third has no complex coordinates. -/
theorem isKahler_moduli :
    (∀ (g n : ℕ) (d : ZMod n) (K : QuantumModuli g n d)
      (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
      letI := K.charted
      IsKahler (𝓡 (moduliDim g n)) (atiyahBott K.toPrequantumModuli) (K.J h hh)) ∧
    (IsKahler 𝓘(ℝ, ℂ) (fun _ : ℂ => area) (fun _ => ContinuousLinearMap.mul ℝ ℂ Complex.I) ∧
      ¬ IsKahler 𝓘(ℝ, ℂ) (fun _ : ℂ => area)
        (fun _ => ContinuousLinearMap.mul ℝ ℂ (-Complex.I))) ∧
    IsKahler (𝓡 4) form (fun _ => complexStructure) ∧
      ¬ IsKahler (𝓡 4) form (fun _ => tameStructure) ∧
        ¬ IsKahler (𝓡 4) form fun x => shearStructure x :=
  ⟨fun _ _ _ => isKahler_J, isKahler_plane, isKahler_fourSpace⟩

/-- The moduli space of rank two and genus two is six-dimensional: no seven velocities at a
point are independent. -/
theorem tangent_dim_two_two :
    moduliDim 2 2 = 6 ∧ ∀ (Q : PrequantumModuli 2 2 1) (γ : Fin 7 → ℝ → IrreducibleRep 2 2 1),
      ¬ LinearIndependent ℝ fun i => tangent Q (γ i) := by
  refine ⟨rfl, fun Q γ h => ?_⟩
  have h7 := h.fintype_card_le_finrank
  simp [finrank_euclideanSpace, moduliDim] at h7

/-- In rank six and degree four the form of the structure is six times the pairing of Atiyah and
Bott. -/
theorem omega_six_four :
    ampleMultiple 6 4 = 3 ∧ ∀ (Q : PrequantumModuli 2 6 4) (γ γ' : ℝ → IrreducibleRep 2 6 4)
      (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0),
      omega Q (γ 0).toModuli (tangent Q γ) (tangent Q γ') =
        6 * atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  refine ⟨rfl, fun Q γ γ' hγ hγ' h => ?_⟩
  rw [omega_velocityCocycle Q γ γ' hγ hγ' rfl h.symm, ampleMultiple_six_four]
  norm_num

/-- The complex structure of a point of Teichmüller space is the rotation by its harmonic pairs,
in the sense in which `√-1` rotates the plane and neither the identity nor a rotation without
pairs does. -/
theorem complex_structure_rotation :
    (∀ (g n : ℕ) (d : ZMod n) (K : QuantumModuli g n d)
      (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (m : irreducibleModuli g n d),
      letI := K.charted
      IsRotationBy (IsHarmonicPair h hh m) (K.complexStructureData h hh m).1) ∧
      IsRotationBy (fun v w : ℂ => w = Complex.I * v) (ContinuousLinearMap.mul ℝ ℂ Complex.I) ∧
      (¬ IsRotationBy (fun v w : ℂ => w = v) (ContinuousLinearMap.id ℝ ℂ)) ∧
      ¬ IsRotationBy (fun _ _ : ℂ => False) (ContinuousLinearMap.mul ℝ ℂ Complex.I) :=
  ⟨fun _ _ _ K h hh m => (K.complexStructureData h hh m).2, isRotationBy_mul_I,
    not_isRotationBy_id, not_isRotationBy_empty⟩

/-- The direction of the complex structure: its square is `-1` and the rotation `-*` by which it
acts on harmonic forms takes the constant one to `√-1` and has positive pairing with the form it
rotates. -/
theorem complex_structure_positive :
    (∀ (g n : ℕ) (d : ZMod n) (K : QuantumModuli g n d)
      (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (m : irreducibleModuli g n d) (v : EuclideanSpace ℝ (Fin (moduliDim g n))),
      letI := K.charted
      K.J h hh m (K.J h hh m v : EuclideanSpace ℝ (Fin (moduliDim g n))) = -v) ∧
      negStarDifferential (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 0 = Complex.I ∧
      ∀ (m : ℕ) (f : ℂ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ), f z ≠ 0 →
        let α := fun v : ℂ => v • f z - star (v • f z)
        let β := fun v : ℂ => v • negStarDifferential f z - star (v • negStarDifferential f z)
        0 < (Matrix.trace (α 1 * β Complex.I - α Complex.I * β 1)).re :=
  ⟨fun _ _ _ K => complex_structure_sq K, by simp [negStarDifferential],
    negStarDifferential_positive⟩

/-! ### The normalisation and the holomorphic structure -/

/-- Two curves of representations in rank two, genus two and odd degree, which start at one point:
one generator of the second handle turns in the torus. -/
def twist (i : Fin 2) (t : ℝ) : IrreducibleRep 2 2 1 :=
  ⟨⟨Deformation.deformationValue i t, Deformation.deformationValue_mem i t⟩,
    Deformation.deformationValue_irreducible i t⟩

/-- The matrices of the four generators in these curves. -/
def twistMatrix (i : Fin 2) (t : ℝ) : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | (0, 0) => !![Complex.I, 0; 0, -Complex.I]
  | (0, 1) => !![0, 1; -1, 0]
  | (1, j) => if j = i then !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))]
    else 1

/-- On the velocities of these two curves the form of Atiyah and Bott has the value `-1/4π²`. -/
theorem atiyahBott_twist (Q : PrequantumModuli 2 2 1) :
    atiyahBott Q (twist 0 0).toModuli (tangent Q (twist 0)) (tangent Q (twist 1)) =
      -(1 / (4 * π ^ 2)) := by
  obtain ⟨h₀, h₁, h, hval⟩ := Moduli.Sanity.atiyahBottPairing_deformation
  exact (atiyahBott_velocityCocycle Q _ _ h₀ h₁ rfl h).trans hval

/-- Example, with values: in rank two, genus two and odd degree there is a prequantised moduli
space.  On the velocities of these two curves `∫ {φ₁ ∧ φ₂}` has the value `-1/4π²` and the Chern
form the value `-1/π²`. -/
theorem exists_values : ∃ (Q : PrequantumModuli 2 2 1) (h₀ : IsSmoothRepCurve (twist 0))
    (h₁ : IsSmoothRepCurve (twist 1)) (h : twist 1 0 = twist 0 0),
    (∀ i t x, (twist i t).holonomy (FreeGroup.of x) = twistMatrix i t x) ∧
    atiyahBottPairing (h₀.velocityCocycle rfl) (h₁.velocityCocycle h) = -(1 / (4 * π ^ 2)) ∧
      omega Q (twist 0 0).toModuli (tangent Q (twist 0)) (tangent Q (twist 1)) = -(1 / π ^ 2) := by
  obtain ⟨K⟩ := nonempty_quantumModuli (n := 2) le_rfl two_pos 1
  obtain ⟨h₀, h₁, h, hval⟩ := Moduli.Sanity.atiyahBottPairing_deformation
  have h1 := atiyahBott_twist K.toPrequantumModuli
  rw [atiyahBott_eq, show ampleMultiple 2 1 = 2 from rfl, div_eq_iff (by norm_num)] at h1
  refine ⟨K.toPrequantumModuli, h₀, h₁, h, fun i t x => ?_, hval, h1.trans ?_⟩
  · rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
    obtain ⟨a, b⟩ := x
    fin_cases a
    · fin_cases b <;> rfl
    · change ((if b = i then Deformation.diagonalPhase t else 1 :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = if b = i then _ else 1
      split_ifs <;> rfl
  · push_cast
    field_simp
    norm_num

/-- Example: in this moduli space, for a point of Teichmüller space, the Chern form is positive on
the velocity of the first curve and its image under the complex structure, which is not zero. -/
theorem exists_complexStructure_pos : ∃ (K : QuantumModuli 2 2 1)
    (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
    0 < omega K.toPrequantumModuli (twist 0 0).toModuli (tangent K.toPrequantumModuli (twist 0))
      (K.J h hh (twist 0 0).toModuli (tangent K.toPrequantumModuli (twist 0))) := by
  obtain ⟨K⟩ := nonempty_quantumModuli (n := 2) le_rfl two_pos 1
  refine ⟨K, _, Teichmuller.Sanity.isTeichmullerPoint_hexagonMarking,
    omega_positive K _ _ _ fun h0 => ?_⟩
  have h1 := atiyahBott_twist K.toPrequantumModuli
  rw [h0, map_zero] at h1
  have := Real.pi_pos
  have h2 : 0 < 1 / (4 * π ^ 2) := by positivity
  exact (neg_neg_of_pos h2).ne h1.symm

/-- **The line bundle is a generator.**  If a Hermitian line bundle over the irreducible locus with
a connection, given by its circle bundle `P`, has `K` times the form of Atiyah and Bott as its Chern
form, then this is the Chern form of a power of `L`.  In particular `K` is not `1`, and it is not
`-1/4π²`: no connection has the curvature `√-1ω/2π`. -/
theorem exists_power {P : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
    [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P]
    (hn : 2 ≤ n) (hd : 3 ≤ g ∨ n.Coprime d.val) {q : P → irreducibleModuli g n d}
    (hq : Function.Surjective q) {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ}
    (hθ : letI := Q.charted; FurtherTheory.Faithful.IsCircleConnection
      (E := EuclideanSpace ℝ (Fin (moduliDim g n))) (fun (t : ℝ) (p : P) => Circle.exp t • p) q θ)
    {K : ℝ} (hK : letI := Q.charted; HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w =>
      K * atiyahBott Q (q p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) q p v)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) q p w)) :
    (∃ k : ℤ, ∀ m X Y, K * atiyahBott Q m X Y = k * omega Q m X Y) ∧ K ≠ 1 ∧
      K ≠ -(1 / (4 * π ^ 2)) := by
  have h0 := ampleMultiple_pos (d := d) Q.rank_pos
  obtain ⟨k, hk⟩ := FurtherNotions.PrequantumIntegrality.exists_int_of_symplecticForm Q hn hd
    (r := K / (2 * ampleMultiple n d)) hθ hq fun X Y hX hY p => (hK X Y hX hY p).trans
      (congrArg (-(2 * π) * ·) ((congrArg (K * ·) (atiyahBott_eq Q _ _ _)).trans
        (mul_div_left_comm _ _ _ |>.trans (mul_comm _ _))))
  rw [div_eq_iff (by positivity)] at hk
  refine ⟨⟨k, fun m X Y => ?_⟩, ?_, ?_⟩
  · rw [atiyahBott_eq, hk]
    field_simp
  · rintro rfl
    have h1 : (1 : ℤ) = 2 * (k * ampleMultiple n d) := by
      have h2 : (1 : ℝ) = 2 * (k * ampleMultiple n d) := hk.trans (by ring)
      exact_mod_cast h2
    omega
  · rintro rfl
    have hp := Real.two_le_pi
    have h1 : (0 : ℝ) < 1 / (4 * π ^ 2) := by positivity
    have h2 : 1 / (4 * π ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have h3 : ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) = -(1 / (4 * π ^ 2)) := by
      rw [hk]
      push_cast
      ring
    have h4 : (-1 : ℤ) < 2 * (k * ampleMultiple n d) := by
      have : (-1 : ℝ) < ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have h5 : 2 * (k * ampleMultiple n d) < (0 : ℤ) := by
      have : ((2 * (k * ampleMultiple n d) : ℤ) : ℝ) < 0 := by linarith
      exact_mod_cast this
    omega

/-- Value of the normalisation.  On the square `[0, 2π]²` of parameters of the two commuting
diagonal deformations, where the form is constant, the curvature class takes the integer value
`-4`; the curvature `√-1ω/2π`, whose class is `-ω/4π²`, would give `1/4π²`, which is no integer. -/
theorem ampleMultiple_integral :
    ∃ (ρ : IrreducibleRep 2 2 1) (c c' : ρ.tangentCocycles),
      (2 * ampleMultiple 2 (1 : ZMod 2) : ℝ) * atiyahBottPairing c c' * (2 * π) ^ 2 = -4 ∧
        ∀ m : ℤ, -(1 / (4 * π ^ 2)) * atiyahBottPairing c c' * (2 * π) ^ 2 ≠ (m : ℝ) := by
  obtain ⟨h₀, h₁, h, hval⟩ := Moduli.Sanity.atiyahBottPairing_deformation
  refine ⟨_, h₀.velocityCocycle rfl, h₁.velocityCocycle h, ?_, fun m hm => ?_⟩
  · have e : ampleMultiple 2 (1 : ZMod 2) = 2 := rfl
    rw [hval, e]
    field_simp
    norm_num
  · have hp := Real.two_le_pi
    have e : -(1 / (4 * π ^ 2)) * atiyahBottPairing (h₀.velocityCocycle rfl)
        (h₁.velocityCocycle h) * (2 * π) ^ 2 = 1 / (4 * π ^ 2) := by
      rw [hval]
      field_simp
      ring
    rw [e] at hm
    have h0 : (0 : ℝ) < m := hm ▸ by positivity
    have h1 : (m : ℝ) < 1 := by
      rw [← hm, div_lt_one (by positivity)]
      nlinarith
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < 1 := by exact_mod_cast h1
    omega

/-- The holomorphic frame that the structure gives at a point trivialises the bundle over the
whole fibre of that point: its open set holds the fibre, it vanishes nowhere on it, and along it it
turns as a section of `L` does. -/
theorem exists_holomorphic_frame_fibre (K : QuantumModuli g n d)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (p q : {p : K.Total // K.proj p ∈ irreducibleModuli g n d}) (e : K.proj p.1 = K.proj q.1) :
    q ∈ (K.exists_holomorphic_frame h hh p).choose ∧
      (K.exists_holomorphic_frame h hh p).choose_spec.choose q ≠ 0 ∧
      ∃ c : Circle, c • p.1 = q.1 ∧
        (K.exists_holomorphic_frame h hh p).choose_spec.choose q * (c : ℂ) =
          (K.exists_holomorphic_frame h hh p).choose_spec.choose p := by
  have h1 := (K.exists_holomorphic_frame h hh p).choose_spec.choose_spec
  have h2 := (K.proj_eq_iff p.1 q.1).1 e
  obtain ⟨-, hp, -, hequiv, hhol⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have h3 := hequiv c p q hp hc
  exact ⟨h3.1, (hhol q h3.1).1, c, hc, h3.2⟩

/-- The covariant derivative obeys the rule of Leibniz for sections of two powers of the line
bundle, whose product is one of the power with the sum of the exponents. -/
theorem covDeriv_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (j k : ℕ) {f f' : P → ℂ} {p : P}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p) (hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f' p) (v : E) :
    covDeriv I θ (j + k) (fun q => f q * f' q) p v =
      covDeriv I θ j f p v * f' p + f p * covDeriv I θ k f' p v := by
  have h := (hf.hasMFDerivAt.mul hf'.hasMFDerivAt).mfderiv
  have h1 : (id (mfderiv I 𝓘(ℝ, ℂ) (fun q => f q * f' q) p v) : ℂ) =
      f p * (id (mfderiv I 𝓘(ℝ, ℂ) f' p v) : ℂ) + f' p * (id (mfderiv I 𝓘(ℝ, ℂ) f p v) : ℂ) := by
    exact DFunLike.congr_fun h v
  simp only [covDeriv, h1]
  push_cast
  ring

/-- Covariant derivatives along two vector fields of a section of the `k`-th power of a line bundle
commute up to the bracket and the curvature. -/
theorem covDeriv_commutator {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [BoundarylessManifold I P]
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
    (hθ : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
    {F : Π p : P, TangentSpace I p → TangentSpace I p → ℝ} (hF : HasCurvatureForm I θ F) (k : ℕ)
    {f : P → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {X Y : Π p : P, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I P))
    (hY : ContMDiff I I.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle I P)) (p : P) :
    covDeriv I θ k (fun q => covDeriv I θ k f q (Y q)) p (X p) -
        covDeriv I θ k (fun q => covDeriv I θ k f q (X q)) p (Y p) -
        covDeriv I θ k f p (VectorField.mlieBracket I X Y p) =
      -(2 * π * k * F p (X p) (Y p) : ℝ) * Complex.I * f p := by
  let D (V : Π p : P, TangentSpace I p) (u : P → ℂ) (p : P) : ℂ := mfderiv I 𝓘(ℝ, ℂ) u p (V p)
  have hcomm : D (VectorField.mlieBracket I X Y) f p = D X (D Y f) p - D Y (D X f) p :=
    Manifold.mfderiv_mlieBracket_apply (X := ![X, Y]) (fun i => by fin_cases i <;> assumption) 0 1
      hf p
  have hD {V : Π p : P, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I P)) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (D V f) :=
    Manifold.contMDiff_frameDeriv (e := fun _ : Unit => V) (i := ()) hV hf
  -- the derivative of a covariant derivative
  have key {V W : Π p : P, TangentSpace I p}
      (hW : ContMDiff I I.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle I P)) :
      D V (fun q => covDeriv I θ k f q (W q)) p = D V (D W f) p +
        ((k * (id (mfderiv I 𝓘(ℝ) (fun q => θ q (W q)) p (V p)) : ℝ) : ℝ) * Complex.I * f p +
          (k * θ p (W p) : ℝ) * Complex.I * D V f p) := by
    have h1 := ((hD hW).mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    have h2 := ((hθ W hW).mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    have h3 := (hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (k * Complex.I)
    have h4 := (L.hasMFDerivAt (x := θ p (W p))).comp p h2
    have h5 := DFunLike.congr_fun (h1.add (h4.mul h3)).mfderiv (V p)
    have hL (t : ℝ) : L t = (k * t : ℝ) * Complex.I := by
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Complex.real_smul]
      push_cast
      ring
    have e : (fun q => covDeriv I θ k f q (W q)) = D W f + (L ∘ fun q => θ q (W q)) * f := by
      funext q
      change _ = D W f q + L (θ q (W q)) * f q
      rw [hL]
      rfl
    refine (congrArg (fun u => D V u p) e).trans (h5.trans ?_)
    change D V (D W f) p + (L (θ p (W p)) * D V f p +
      f p * L (id (mfderiv I 𝓘(ℝ) (fun q => θ q (W q)) p (V p)) : ℝ)) = _
    rw [hL, hL]
    ring
  have hc := hF X Y hX hY p
  have kX := key (V := X) hY
  have kY := key (V := Y) hX
  have hs (V W : Π p : P, TangentSpace I p) :
      covDeriv I θ k (fun q => covDeriv I θ k f q (W q)) p (V p) =
        D V (fun q => covDeriv I θ k f q (W q)) p +
          (k * θ p (V p) : ℝ) * Complex.I * (D W f p + (k * θ p (W p) : ℝ) * Complex.I * f p) := rfl
  have hb : covDeriv I θ k f p (VectorField.mlieBracket I X Y p) =
      D (VectorField.mlieBracket I X Y) f p +
        (k * θ p (VectorField.mlieBracket I X Y p) : ℝ) * Complex.I * f p := rfl
  rw [hs, hs, hb, kX, kY, hcomm]
  have hc' := congrArg (fun t : ℝ => (t : ℂ)) hc
  push_cast at hc' ⊢
  linear_combination (k * Complex.I * f p) * hc'

/-- The connection is compatible with the Hermitian structure: the derivative of the inner product
of two sections of the `k`-th power is the sum of the inner products with their covariant
derivatives. -/
theorem covDeriv_star_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ) {f f' : P → ℂ} {p : P}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p) (hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f' p) (v : E) :
    (id (mfderiv I 𝓘(ℝ, ℂ) (fun q => star (f q) * f' q) p v) : ℂ) =
      star (covDeriv I θ k f p v) * f' p + star (f p) * covDeriv I θ k f' p v := by
  let S : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have h := DFunLike.congr_fun
    (((S.hasMFDerivAt (x := f p)).comp p hf.hasMFDerivAt).mul hf'.hasMFDerivAt).mfderiv v
  refine (id h : (id (mfderiv I 𝓘(ℝ, ℂ) (fun q => star (f q) * f' q) p v) : ℂ) =
    star (f p) * (id (mfderiv I 𝓘(ℝ, ℂ) f' p v) : ℂ) +
      f' p * star (id (mfderiv I 𝓘(ℝ, ℂ) f p v) : ℂ)).trans ?_
  simp only [covDeriv, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **The curvature of the connection on sections of `L^k`** is `-2π√-1 k` times the Chern form.
With `covDeriv_star_mul` these are the laws of a `Manifold.PrequantumConnection` for the form `2πk`
times the Chern form. -/
theorem covDeriv_curvature (k : ℕ) {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hf : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f)
    {X Y : Π p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d},
      TangentSpace (𝓡 (moduliDim g n + 1)) p} (hX : IsSmoothField Q X) (hY : IsSmoothField Q Y)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    let D := covDeriv (𝓡 (moduliDim g n + 1)) Q.θ k
    D (fun q => D f q (Y q)) p (X p) - D (fun q => D f q (X q)) p (Y p) -
        D f p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) =
      -(2 * π * k * omega Q (base Q p) (projField Q X p) (projField Q Y p) : ℝ) * Complex.I *
        f p :=
  covDeriv_commutator Q.contMDiff_θ Q.curvature k hf hX hY p

/-- The connection form `a dt` of the circle bundle over a point, in the angle. -/
def pointForm (a : ℝ) : Π t : ℝ, TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ :=
  fun _ => a • ContinuousLinearMap.id ℝ ℝ

/-- Over a point the bundle has a holomorphic frame exactly when the connection form takes the
value one on the rotation field. -/
theorem hasHolomorphicFrameAt_point_iff (a t : ℝ) :
    HasHolomorphicFrameAt 𝓘(ℝ) (T := Circle) Circle.exp (pointForm a) (fun _ _ => ())
      (fun _ _ => ()) t ↔ a = 1 := by
  have hcov : ∀ (f : ℝ → ℂ) (q v : ℝ), covDeriv 𝓘(ℝ) (pointForm a) 1 f q v =
      v • deriv f q + ((a * v : ℝ) : ℂ) * Complex.I * f q := fun f q v => by
    simp only [covDeriv, mfderiv_eq_fderiv, Nat.cast_one, one_mul]
    change (fderiv ℝ f q v : ℂ) + ((a * v : ℝ) : ℂ) * Complex.I * f q = _
    rw [← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply]
  constructor
  · rintro ⟨U, f, hU, htU, -, hequiv, hhol⟩
    have hf : ∀ s : ℝ, f (t + s) = Complex.exp (-(s * Complex.I)) * f t := fun s => by
      have he := (hequiv (Circle.exp s) t (t + s) htU
        (by rw [add_comm t s, Circle.exp_add]; rfl)).2
      rw [Circle.coe_exp] at he
      rw [← he, Complex.exp_neg, mul_comm (f (t + s)), inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    have hd : HasDerivAt f (-Complex.I * f t) t := by
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-((s - t : ℝ) * Complex.I)) * f t)
          (-Complex.I * f t) t := by
        simpa using ((((hasDerivAt_id t).sub_const t).ofReal_comp.mul_const Complex.I).neg.cexp
          |>.mul_const (f t))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only [← hf (s - t), add_sub_cancel]
    have h0 := (hhol t htU).2 1 0 rfl
    rw [hcov, hcov, hd.deriv] at h0
    simp only [zero_smul, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, one_smul,
      mul_one] at h0
    have h2 : ((a : ℂ) - 1) * f t = 0 := by
      have h3 : Complex.I * (-Complex.I * f t + (a : ℂ) * Complex.I * f t) = 0 := h0.symm
      linear_combination -h3 + (((a : ℂ) - 1) * f t) * Complex.I_mul_I
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (hhol t htU).1)
  · rintro rfl
    refine ⟨Set.univ, fun s => Complex.exp (-(s * Complex.I)), isOpen_univ, trivial, ?_, ?_,
      fun q _ => ⟨Complex.exp_ne_zero _, fun v w _ => ?_⟩⟩
    · refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
      exact (Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp
    · intro c q q' _ h
      refine ⟨trivial, ?_⟩
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      simp only [smul_eq_mul, Circle.coe_mul, Circle.coe_exp] at h'
      simp only [Complex.exp_neg, ← h']
      field_simp
    · have hd : HasDerivAt (fun s : ℝ => Complex.exp (-(s * Complex.I)))
          (Complex.exp (-(q * Complex.I)) * -Complex.I) q := by
        simpa using ((hasDerivAt_id q).ofReal_comp.mul_const Complex.I).neg.cexp
      simp only [hcov, hd.deriv, Complex.real_smul, one_mul]
      ring

/-- The normalisation of the holomorphic structure.  Over a point there is a holomorphic frame
exactly when the connection form takes the value one on the rotation field, as that of every
prequantised moduli space does, and the coordinate of the complex line is holomorphic. -/
theorem holomorphic_frame_normalisation :
    (∀ a t : ℝ, HasHolomorphicFrameAt 𝓘(ℝ) (T := Circle) Circle.exp (pointForm a) (fun _ _ => ())
      (fun _ _ => ()) t ↔ a = 1) ∧
      IsComplexLinearOver id (fun z : ℂ => Complex.I * z) (fun v : ℂ => v) ∧
      ∀ (g n : ℕ) (d : ZMod n) (Q : PrequantumModuli g n d)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}),
        Q.θ p (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (rotationCurve Q p) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n + 1))) = 1 :=
  ⟨hasHolomorphicFrameAt_point_iff, fun _ _ h => h, fun _ _ _ Q => Q.θ_vertical⟩

/-- The connection form `dt - π (x dy - y dx)` of the circle bundle over the plane, of curvature
`-2π dx ∧ dy`, in the angle. -/
def planeForm : Π p : ℂ × ℝ, TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] ℝ :=
  fun p => ContinuousLinearMap.snd ℝ ℂ ℝ -
    (π • area p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)

/-- Example.  The prequantum bundle of the plane, of curvature `-2π dx ∧ dy`, has the decaying
Gaussian as holomorphic frame for the rotation by `√-1`, against which the form is positive, and
the growing Gaussian is not holomorphic for it. -/
theorem hasHolomorphicFrameAt_plane (p : ℂ × ℝ) :
    letI : SMul Circle (ℂ × Circle) := ⟨fun c q => (q.1, c * q.2)⟩
    HasHolomorphicFrameAt 𝓘(ℝ, ℂ × ℝ) (fun q : ℂ × ℝ => (q.1, Circle.exp q.2)) planeForm
      (fun _ v => v.1) (fun _ z => Complex.I * z) p ∧
      ¬ IsComplexLinearOver (fun v : ℂ × ℝ => v.1) (fun z : ℂ => Complex.I * z)
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm 1 (fun q => Complex.exp
          ((π / 2 * (q.1.re * q.1.re + q.1.im * q.1.im) : ℝ) - (q.2 : ℂ) * Complex.I))
          ((1 : ℂ), 0)) := by
  have hder : ∀ (a : ℝ) (q v : ℂ × ℝ), covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm 1 (fun q => Complex.exp
      ((a * (q.1.re * q.1.re + q.1.im * q.1.im) : ℝ) - (q.2 : ℂ) * Complex.I)) q v =
      (((2 * a * (q.1.re * v.1.re + q.1.im * v.1.im) : ℝ) : ℂ) -
        (π * (q.1.re * v.1.im - q.1.im * v.1.re) : ℝ) * Complex.I) * Complex.exp
        ((a * (q.1.re * q.1.re + q.1.im * q.1.im) : ℝ) - (q.2 : ℂ) * Complex.I) := by
    intro a q v
    have hx := Complex.reCLM.hasFDerivAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := q))
    have hy := Complex.imCLM.hasFDerivAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := q))
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp q (((hx.mul hx).add (hy.mul hy)).const_mul a)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp q
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := q))).mul_const Complex.I
    have h : HasFDerivAt (fun q : ℂ × ℝ => Complex.exp
        ((a * (q.1.re * q.1.re + q.1.im * q.1.im) : ℝ) - (q.2 : ℂ) * Complex.I)) _ q :=
      (h1.sub h2).cexp
    simp only [covDeriv, mfderiv_eq_fderiv, Nat.cast_one, one_mul]
    change (fderiv ℝ _ q v : ℂ) +
      ((v.2 - π * area q.1 v.1 : ℝ) : ℂ) * Complex.I * Complex.exp _ = _
    rw [h.fderiv, area_apply]
    simp
    ring
  constructor
  · refine ⟨Set.univ, fun q => Complex.exp ((-(π / 2) * (q.1.re * q.1.re + q.1.im * q.1.im) : ℝ) -
      (q.2 : ℂ) * Complex.I), isOpen_univ, trivial, ?_, ?_,
      fun q _ => ⟨Complex.exp_ne_zero _, fun v w h => ?_⟩⟩
    · refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (((Complex.reCLM.contDiff.comp contDiff_fst).mul
          (Complex.reCLM.contDiff.comp contDiff_fst)).add
            ((Complex.imCLM.contDiff.comp contDiff_fst).mul
              (Complex.imCLM.contDiff.comp contDiff_fst))))).sub
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).cexp
    · intro c q q' _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h2' := congrArg (fun z : Circle => (z : ℂ)) h2
      change (q.1 : ℂ) = q'.1 at h1
      change ((c * Circle.exp q.2 : Circle) : ℂ) = (Circle.exp q'.2 : ℂ) at h2'
      simp only [Circle.coe_mul, Circle.coe_exp] at h2'
      refine ⟨trivial, ?_⟩
      simp only [h1, Complex.exp_sub, ← h2']
      field_simp
    · rw [hder, hder, ← mul_assoc]
      congr 1
      change w.1 = Complex.I * v.1 at h
      apply Complex.ext <;> simp only [h, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  · intro h
    have e := h ((1 : ℂ), 0) (Complex.I, 0) (mul_one _).symm
    rw [hder, hder, ← mul_assoc] at e
    have e' := congrArg Complex.im (mul_right_cancel₀ (Complex.exp_ne_zero _) e)
    simp at e'
    linarith [Real.pi_pos]

/-- The connection form `dt + x du` of the circle bundle over `ℂ²`, where `x` and `u` are the real
parts of the two coordinates, in the angle. -/
def realPartForm : Π p : (ℂ × ℂ) × ℝ, TangentSpace 𝓘(ℝ, (ℂ × ℂ) × ℝ) p →L[ℝ] ℝ :=
  fun p => ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℝ + p.1.1.re • (Complex.reCLM.comp
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ)))

/-- Non-example.  Over `ℂ²` the connection with the curvature `dx ∧ du`, which is not of type
`(1, 1)`, has a holomorphic frame at no point. -/
theorem not_hasHolomorphicFrameAt_realPart (p : (ℂ × ℂ) × ℝ) :
    letI : SMul Circle ((ℂ × ℂ) × Circle) := ⟨fun c q => (q.1, c * q.2)⟩
    ¬ HasHolomorphicFrameAt 𝓘(ℝ, (ℂ × ℂ) × ℝ)
      (fun q : (ℂ × ℂ) × ℝ => (q.1, Circle.exp q.2)) realPartForm
      (fun _ v => v.1) (fun _ z => Complex.I • z) p := by
  rintro ⟨U, f, hU, hpU, hf, -, hhol⟩
  let E := (ℂ × ℂ) × ℝ
  have hcov : ∀ q v : E, covDeriv 𝓘(ℝ, E) realPartForm 1 f q v =
      fderiv ℝ f q v + ((v.2 + q.1.1.re * v.1.2.re : ℝ) : ℂ) * Complex.I * f q := fun q v => by
    simp only [covDeriv, mfderiv_eq_fderiv, Nat.cast_one, one_mul]
    rfl
  have hp := hU.mem_nhds hpU
  have hfp : ContDiffAt ℝ ∞ f p := (contMDiffOn_iff_contDiffOn.1 hf).contDiffAt hp
  have hF : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hfp.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hsymm := hfp.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)
  have hd : ∀ v : E, HasFDerivAt (fun q => fderiv ℝ f q v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) p)) p := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p hF.hasFDerivAt
  have h1 : ∀ q ∈ U, fderiv ℝ f q ((Complex.I, 0), 0) =
      Complex.I * fderiv ℝ f q ((1, 0), 0) := fun q hq => by
    have := (hhol q hq).2 ((1, 0), 0) ((Complex.I, 0), 0) (by simp)
    rw [hcov, hcov] at this
    simpa using this
  have h2 : ∀ q ∈ U, fderiv ℝ f q ((0, Complex.I), 0) =
      Complex.I * fderiv ℝ f q ((0, 1), 0) - (q.1.1.re : ℂ) * f q := fun q hq => by
    have := (hhol q hq).2 ((0, 1), 0) ((0, Complex.I), 0) (by simp)
    rw [hcov, hcov] at this
    simp only [Complex.I_re, Complex.one_re, mul_zero, mul_one, zero_add, add_zero,
      Complex.ofReal_zero, zero_mul] at this
    rw [this]
    linear_combination (q.1.1.re : ℂ) * f q * Complex.I_mul_I
  have hre := (Complex.ofRealCLM.comp (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ)))).hasFDerivAt (x := p)
  -- the derivatives of the two equations
  have e1 := fun v => DFunLike.congr_fun ((hd _).unique (((hd _).const_mul
    Complex.I).congr_of_eventuallyEq (Filter.eventually_of_mem hp h1))) v
  have e2 := fun v => DFunLike.congr_fun ((hd _).unique ((((hd _).const_mul Complex.I).sub (hre.mul
    (hfp.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hp h2))) v
  have a1 := e1 ((0, Complex.I), 0)
  have a2 := e1 ((0, 1), 0)
  have a3 := e2 ((Complex.I, 0), 0)
  have a4 := e2 ((1, 0), 0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.coe_fst', Complex.reCLM_apply, Complex.ofRealCLM_apply,
    sub_apply, add_apply, Complex.I_re, Complex.ofReal_zero, mul_zero, add_zero, Complex.one_re,
    Complex.ofReal_one, mul_one] at a1 a2 a3 a4
  refine (hhol p hpU).1 ?_
  linear_combination a4 + Complex.I * a3 - Complex.I * p.1.1.re * h1 p hpU +
    hsymm.eq ((0, 1), 0) ((Complex.I, 0), 0) - a2 -
    Complex.I * hsymm.eq ((0, 1), 0) ((1, 0), 0) +
    hsymm.eq ((0, Complex.I), 0) ((1, 0), 0) +
    Complex.I * hsymm.eq ((0, Complex.I), 0) ((Complex.I, 0), 0) - Complex.I * a1 +
    (fderiv ℝ (fderiv ℝ f) p ((Complex.I, 0), 0) ((0, 1), 0) - p.1.1.re * fderiv ℝ f p ((1, 0), 0) -
      fderiv ℝ (fderiv ℝ f) p ((0, Complex.I), 0) ((1, 0), 0)) * Complex.I_mul_I

/-- The curvature of a bundle with holomorphic frames is of type `(1, 1)`.  That of the moduli space
is: the complex structures preserve its symplectic form.  The curvature `dx ∧ du` over `ℂ²` is not,
and its connection has a holomorphic frame at no point. -/
theorem holomorphic_frame_curvature :
    (∀ (g n : ℕ) (d : ZMod n) (K : QuantumModuli g n d)
      (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
      (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))),
      omega K.toPrequantumModuli m (K.J h hh m v) (K.J h hh m w) =
        omega K.toPrequantumModuli m v w) ∧
      ∀ p : (ℂ × ℂ) × ℝ, letI : SMul Circle ((ℂ × ℂ) × Circle) := ⟨fun c q => (q.1, c * q.2)⟩
        ¬ HasHolomorphicFrameAt 𝓘(ℝ, (ℂ × ℂ) × ℝ)
          (fun q : (ℂ × ℂ) × ℝ => (q.1, Circle.exp q.2)) realPartForm
          (fun _ v => v.1) (fun _ z => Complex.I • z) p :=
  ⟨fun _ _ _ K => omega_compatible K, not_hasHolomorphicFrameAt_realPart⟩

section Sphere

open Deformation Matrix

/-- The element of `SU(2)` with first row `(cos φ, sin φ e^{iα})`. -/
def sphereElement (φ α : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.cos φ : ℂ), Real.sin φ * Complex.exp (α * Complex.I);
      -(Real.sin φ * Complex.exp (-(α * Complex.I))), Real.cos φ], by
    have h : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    have he : Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin,
          ← Complex.exp_conj] <;>
        first
        | linear_combination h + (Real.sin φ : ℂ) ^ 2 * he
        | ring
    · simp [det_fin_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination h + (Real.sin φ : ℂ) ^ 2 * he⟩

/-- The values at the four generators. -/
def fourValues (a₁ b₁ a₂ b₂ : specialUnitaryGroup (Fin 2) ℂ) :
    Option (Fin 2 × Fin 2) → specialUnitaryGroup (Fin 2) ℂ
  | none => (specialUnitaryCentre 2 1).1
  | some x => ![![a₁, b₁], ![a₂, b₂]] x.1 x.2

/-- The representation in genus two and odd degree with these values. -/
def fourRep (a₁ b₁ a₂ b₂ : specialUnitaryGroup (Fin 2) ℂ)
    (h : a₁ * b₁ * a₁⁻¹ * b₁⁻¹ * (a₂ * b₂ * a₂⁻¹ * b₂⁻¹) = diagonalPhase π) :
    IrreducibleRep 2 2 1 :=
  have hπ : diagonalPhase π = (specialUnitaryCentre 2 1).1 := Subtype.ext (by
    rw [centre_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalPhase, Complex.exp_neg])
  have hm : fourValues a₁ b₁ a₂ b₂ ∈ centralHolonomyVariety 2 _ (specialUnitaryCentre 2 1) := by
    refine ⟨fun r hr => ?_, rfl⟩
    rcases hr with rfl | ⟨x, rfl⟩
    · rw [FreeGroup.map.mk, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_mk,
        mul_inv_eq_one]
      simpa [surfaceWord, List.finRange_succ, fourValues, mul_assoc] using h.trans hπ
    · have hc : fourValues a₁ b₁ a₂ b₂ none * fourValues a₁ b₁ a₂ b₂ (some x) =
          fourValues a₁ b₁ a₂ b₂ (some x) * fourValues a₁ b₁ a₂ b₂ none :=
        (Subgroup.mem_center_iff.1 (specialUnitaryCentre 2 1).2 _).symm
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hc]
      group
  ⟨⟨_, hm⟩, (Moduli.Sanity.mk_mem_irreducibleModuli_iff ⟨_, hm⟩).1 (by
    rw [Moduli.Sanity.irreducibleModuli_eq_univ (by decide)]; trivial)⟩

/-- The torus is a one-parameter group. -/
theorem diagonalPhase_mul (x y : ℝ) :
    diagonalPhase x * diagonalPhase y = diagonalPhase (x + y) := Subtype.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalPhase, ← Complex.exp_add, add_mul, add_comm])

/-- The same inside a longer product. -/
theorem diagonalPhase_mul_assoc (x y : ℝ) (z : specialUnitaryGroup (Fin 2) ℂ) :
    diagonalPhase x * (diagonalPhase y * z) = diagonalPhase (x + y) * z := by
  rw [← mul_assoc, diagonalPhase_mul]

/-- Inverses in the torus. -/
theorem diagonalPhase_inv (x : ℝ) : (diagonalPhase x)⁻¹ = diagonalPhase (-x) :=
  inv_eq_of_mul_eq_one_right (by
    rw [diagonalPhase_mul, add_neg_cancel]
    exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalPhase]))

/-- The second quaternion inverts the torus. -/
theorem quatJ_mul_phase (x : ℝ) : quatJ * diagonalPhase x = diagonalPhase (-x) * quatJ :=
  Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatJ, diagonalPhase])

/-- The same inside a longer product. -/
theorem quatJ_mul_phase_assoc (x : ℝ) (z : specialUnitaryGroup (Fin 2) ℂ) :
    quatJ * (diagonalPhase x * z) = diagonalPhase (-x) * (quatJ * z) := by
  rw [← mul_assoc, quatJ_mul_phase, mul_assoc]

/-- So does its inverse. -/
theorem quatJ_inv_mul_phase (x : ℝ) :
    quatJ⁻¹ * diagonalPhase x = diagonalPhase (-x) * quatJ⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, quatJ_mul_phase, neg_neg, mul_inv_cancel_right]

/-- The same inside a longer product. -/
theorem quatJ_inv_mul_phase_assoc (x : ℝ) (z : specialUnitaryGroup (Fin 2) ℂ) :
    quatJ⁻¹ * (diagonalPhase x * z) = diagonalPhase (-x) * (quatJ⁻¹ * z) := by
  rw [← mul_assoc, quatJ_inv_mul_phase, mul_assoc]

/-- The cylinder of the sphere. -/
def cylinder (θ α : ℝ) : IrreducibleRep 2 2 1 :=
  fourRep (diagonalPhase (θ / 2)) (diagonalPhase α * quatJ) (diagonalPhase ((π - θ) / 2)) quatJ (by
    simp only [_root_.mul_inv_rev, diagonalPhase_inv, mul_assoc, quatJ_mul_phase,
      quatJ_mul_phase_assoc, quatJ_inv_mul_phase, diagonalPhase_mul_assoc, mul_inv_cancel, mul_one,
      diagonalPhase_mul]
    congr 1
    ring)

/-- The two discs that close it: one generator runs through a disc of `SU(2)`. -/
def cap : Bool → ℝ → ℝ → IrreducibleRep 2 2 1
  | false, φ, α => fourRep 1 (sphereElement φ α) quatI quatJ (by
      simp only [one_mul, inv_one, mul_one, mul_inv_cancel]
      exact Subtype.ext (by
        show !![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] *
          star !![Complex.I, 0; 0, -Complex.I] * star !![(0 : ℂ), 1; -1, 0] = _
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            diagonalPhase, Complex.exp_neg]))
  | true, φ, α => fourRep quatI quatJ 1 (sphereElement φ α) (by
      simp only [one_mul, inv_one, mul_one, mul_inv_cancel]
      exact Subtype.ext (by
        show !![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] *
          star !![Complex.I, 0; 0, -Complex.I] * star !![(0 : ℂ), 1; -1, 0] = _
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            diagonalPhase, Complex.exp_neg]))

/-- The cylinder and the discs close up to a sphere in the moduli space. -/
theorem sphere_closed (α : ℝ) :
    (cylinder 0 α).toModuli = (cap false (π / 2) α).toModuli ∧
      (cylinder π α).toModuli = (cap true (π / 2) (-α)).toModuli ∧
      (∀ b, (cap b 0 α).toModuli = (cap b 0 0).toModuli) ∧
      (∀ θ, (cylinder θ (α + 2 * π)).toModuli = (cylinder θ α).toModuli) ∧
      ∀ b φ, (cap b φ (α + 2 * π)).toModuli = (cap b φ α).toModuli := by
  have hb : sphereElement (π / 2) α = diagonalPhase α * quatJ := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sphereElement, diagonalPhase, quatJ])
  have hI : diagonalPhase (π / 2) = quatI := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonalPhase, quatI, Complex.exp_neg, Complex.exp_pi_div_two_mul_I])
  have h0 : diagonalPhase 0 = 1 := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalPhase])
  have hper : ∀ x, diagonalPhase (x + 2 * π) = diagonalPhase x := fun x => Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonalPhase, add_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I])
  have hfr : ∀ ρ σ : IrreducibleRep 2 2 1, (∀ x, ρ.1.1 (some x) = σ.1.1 (some x)) →
      ρ.toModuli = σ.toModuli := fun ρ σ h => by
    have e : ρ.1 = σ.1 := Subtype.ext (funext fun o => match o with
      | none => ρ.1.2.2.trans σ.1.2.2.symm
      | some x => h x)
    rw [Subtype.ext e]
  refine ⟨hfr _ _ fun x => ?_, ?_, fun b => hfr _ _ fun x => ?_, fun θ => hfr _ _ fun x => ?_,
    fun b φ => hfr _ _ fun x => ?_⟩
  · obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [cylinder, cap, fourRep, fourValues, h0, hI, hb]
  · refine Subtype.ext (Quotient.sound' ⟨ConjAct.toConjAct (diagonalPhase (α / 2)),
      Subtype.ext (funext fun o => ?_)⟩)
    change ConjAct.ofConjAct (ConjAct.toConjAct (diagonalPhase (α / 2))) *
      (cap true (π / 2) (-α)).1.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct (diagonalPhase (α / 2))))⁻¹ = (cylinder π α).1.1 o
    rw [ConjAct.ofConjAct_toConjAct]
    rcases o with _ | ⟨i, j⟩
    · exact mul_inv_eq_iff_eq_mul.2 (Subgroup.mem_center_iff.1 (specialUnitaryCentre 2 1).2 _)
    have hb' : sphereElement (π / 2) (-α) = diagonalPhase (-α) * quatJ := Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sphereElement, diagonalPhase, quatJ])
    fin_cases i <;> fin_cases j <;>
      simp only [cap, cylinder, fourRep, fourValues, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, hb', ← hI, mul_one, mul_assoc,
        diagonalPhase_inv, quatJ_mul_phase, diagonalPhase_mul_assoc, diagonalPhase_mul, sub_self,
        zero_div, h0] <;>
      ring_nf <;> simp only [h0, one_mul]
  · have e : sphereElement 0 α = sphereElement 0 0 := Subtype.ext (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sphereElement])
    obtain ⟨i, j⟩ := x
    cases b <;> fin_cases i <;> fin_cases j <;> simp [cap, fourRep, fourValues, e]
  · obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [cylinder, fourRep, fourValues, hper]
  · have e : sphereElement φ (α + 2 * π) = sphereElement φ α := Subtype.ext (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sphereElement, add_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I])
    obtain ⟨i, j⟩ := x
    cases b <;> fin_cases i <;> fin_cases j <;> simp [cap, fourRep, fourValues, e]

/-- A curve with smooth values at the generators is smooth. -/
theorem isSmoothRepCurve_of_values {γ : ℝ → IrreducibleRep 2 2 1}
    (h : ∀ x i j, ContDiff ℝ ∞ fun t => ((γ t).1.1 (some x)).1 i j) : IsSmoothRepCurve γ :=
  fun x i j => by simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of] using h x i j

/-- The entries of a smooth path in the torus are smooth. -/
theorem contDiff_phase {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    ContDiff ℝ ∞ fun t => (diagonalPhase (f t)).1 i j := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (f t : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const
  fin_cases i <;> fin_cases j
  · exact h.cexp
  · exact contDiff_const
  · exact contDiff_const
  · exact h.neg.cexp

/-- The entries of a smooth path in the disc are smooth. -/
theorem contDiff_sphereElement {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (i j : Fin 2) : ContDiff ℝ ∞ fun t => (sphereElement (f t) (f' t)).1 i j := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => (Real.cos (f t) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf.cos
  have hs : ContDiff ℝ ∞ fun t : ℝ => (Real.sin (f t) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf.sin
  have h : ContDiff ℝ ∞ fun t : ℝ => (f' t : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp hf').mul contDiff_const
  fin_cases i <;> fin_cases j
  · exact hc
  · exact hs.mul h.cexp
  · exact (hs.mul h.neg.cexp).neg
  · exact hc

/-- The coordinate curves of the cylinder are smooth. -/
theorem smooth_cylinder (θ α : ℝ) :
    IsSmoothRepCurve (fun t => cylinder (θ + t) α) ∧
      IsSmoothRepCurve fun t => cylinder θ (α + t) := by
  have hl : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ i j, ContDiff ℝ ∞ fun t =>
      (diagonalPhase (f t) * quatJ).1 i j := fun hf i j => by
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (contDiff_phase hf i l).mul contDiff_const
  constructor <;> refine isSmoothRepCurve_of_values fun x i j => ?_ <;> obtain ⟨p, q⟩ := x <;>
    fin_cases p <;> fin_cases q <;>
    first
    | exact contDiff_const
    | exact contDiff_phase (by fun_prop) i j
    | exact hl (by fun_prop) i j

/-- The coordinate curves of the discs are smooth. -/
theorem smooth_cap (b : Bool) (φ α : ℝ) :
    IsSmoothRepCurve (fun t => cap b (φ + t) α) ∧ IsSmoothRepCurve fun t => cap b φ (α + t) := by
  cases b <;> constructor <;> refine isSmoothRepCurve_of_values fun x i j => ?_ <;>
    obtain ⟨p, q⟩ := x <;> fin_cases p <;> fin_cases q <;>
    first
    | exact contDiff_const
    | exact contDiff_sphereElement (by fun_prop) (by fun_prop) i j

/-- The velocity of a word whose value turns by `b` along the torus. -/
theorem velocity_turn (γ : ℝ → IrreducibleRep 2 2 1) (w : FreeGroup (Fin 2 × Fin 2)) (a b : ℝ)
    (K : specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ t, (γ t).holonomy w = (diagonalPhase (a + b * t) * K).1) :
    velocity γ w = (b : ℂ) • !![Complex.I, 0; 0, -Complex.I] := by
  have hd : ∀ c : ℂ, deriv (fun t : ℝ => Complex.exp (((a + b * t : ℝ) : ℂ) * c)) 0 =
      b * c * Complex.exp ((a : ℂ) * c) := by
    intro c
    have h1 : HasDerivAt (fun t : ℝ => ((a + b * t : ℝ) : ℂ) * c) ((b : ℂ) * c) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).ofReal_comp.mul_const c
    simpa [mul_comm, mul_left_comm] using h1.cexp.deriv
  have hD : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) =
      ((b : ℂ) • !![Complex.I, 0; 0, -Complex.I]) * (γ 0).holonomy w := by
    ext i j
    have e0 := hd Complex.I
    have e1 := hd (-Complex.I)
    simp only [mul_neg] at e1
    fin_cases i <;> fin_cases j <;>
      simp [h, diagonalPhase, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        deriv_mul_const_field, e0, e1,
        -Complex.ofReal_add, -Complex.ofReal_mul] <;>
      ring
  rw [velocity, hD, mul_assoc, IrreducibleRep.holonomy_mul_star, mul_one]

/-- The initial subwords of the relator on the cylinder. -/
theorem holonomy_cylinder (θ α : ℝ) (l : Fin 9) :
    (cylinder θ α).holonomy (FreeGroup.mk ((surfaceWord 2).take l)) =
      (diagonalPhase (![0, θ / 2, θ / 2 + α, θ + α, θ, (π + θ) / 2, (π + θ) / 2, π, π] l) *
        ![1, 1, quatJ, quatJ, 1, 1, quatJ, quatJ, 1] l).1 := by
  have hw : surfaceWord 2 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false),
      ((1, 0), true), ((1, 1), true), ((1, 0), false), ((1, 1), false)] := rfl
  rw [IrreducibleRep.holonomy, hw, FreeGroup.lift_mk]
  refine congrArg Subtype.val ?_
  have h0 : diagonalPhase 0 = 1 := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagonalPhase])
  fin_cases l <;>
    simp only [List.take, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true,
      cond_false, cylinder, fourRep, fourValues, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, _root_.mul_inv_rev, mul_assoc,
      diagonalPhase_inv, quatJ_mul_phase, quatJ_mul_phase_assoc, quatJ_inv_mul_phase,
      quatJ_inv_mul_phase_assoc, diagonalPhase_mul_assoc, diagonalPhase_mul, mul_inv_cancel,
      mul_inv_cancel_left, mul_one, Fin.reduceFinMk,
      Matrix.cons_val, h0] <;>
    ring_nf

/-- The pairing of the two coordinate fields of the cylinder is `1/8π²`. -/
theorem atiyahBottPairing_cylinder (θ α : ℝ) :
    atiyahBottPairing
      ((smooth_cylinder θ α).1.velocityCocycle (ρ := cylinder θ α) (by simp))
      ((smooth_cylinder θ α).2.velocityCocycle (ρ := cylinder θ α) (by simp)) =
      1 / (8 * π ^ 2) := by
  have u₀ : ∀ l : Fin 9, velocity (fun t => cylinder (θ + t) α)
      (FreeGroup.mk ((surfaceWord 2).take l)) =
      ((![0, 1 / 2, 1 / 2, 1, 1, 1 / 2, 1 / 2, 0, 0] l : ℝ) : ℂ) •
        !![Complex.I, 0; 0, -Complex.I] := fun l =>
    velocity_turn _ _ (![0, θ / 2, θ / 2 + α, θ + α, θ, (π + θ) / 2, (π + θ) / 2, π, π] l) _ _
      fun t => (holonomy_cylinder (θ + t) α l).trans (by
        congr 3
        fin_cases l <;> simp <;> ring)
  have v₀ : ∀ l : Fin 9, velocity (fun t => cylinder θ (α + t))
      (FreeGroup.mk ((surfaceWord 2).take l)) =
      ((![0, 0, 1, 1, 0, 0, 0, 0, 0] l : ℝ) : ℂ) •
        !![Complex.I, 0; 0, -Complex.I] := fun l =>
    velocity_turn _ _ (![0, θ / 2, θ / 2 + α, θ + α, θ, (π + θ) / 2, (π + θ) / 2, π, π] l) _ _
      fun t => (holonomy_cylinder θ (α + t) l).trans (by
        congr 3
        fin_cases l <;> simp <;> ring)
  have u := fun l (hl : l < 9) => u₀ ⟨l, hl⟩
  have v := fun l (hl : l < 9) => v₀ ⟨l, hl⟩
  simp only [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle, Nat.reduceAdd,
    show (surfaceWord 2).length = 8 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [u _ (show 0 < 9 by norm_num), u _ (show 1 < 9 by norm_num),
    u _ (show 2 < 9 by norm_num), u _ (show 3 < 9 by norm_num), u _ (show 4 < 9 by norm_num),
    u _ (show 5 < 9 by norm_num), u _ (show 6 < 9 by norm_num), u _ (show 7 < 9 by norm_num),
    u _ (show 8 < 9 by norm_num), v _ (show 0 < 9 by norm_num), v _ (show 1 < 9 by norm_num),
    v _ (show 2 < 9 by norm_num), v _ (show 3 < 9 by norm_num), v _ (show 4 < 9 by norm_num),
    v _ (show 5 < 9 by norm_num), v _ (show 6 < 9 by norm_num), v _ (show 7 < 9 by norm_num),
    v _ (show 8 < 9 by norm_num)]
  simp [Matrix.trace_fin_two]
  field_simp
  ring

/-- A word whose value is that of another up to a constant sign has the same velocity. -/
theorem velocity_congr_sign (γ : ℝ → IrreducibleRep 2 2 1) (w w' : FreeGroup (Fin 2 × Fin 2))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (h : ∀ t, (γ t).holonomy w = s • (γ t).holonomy w') : velocity γ w = velocity γ w' := by
  have e : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) =
      s • Matrix.of fun i j => deriv (fun t => (γ t).holonomy w' i j) 0 := by
    ext i j
    simp [h]
  rw [velocity, e, h, star_smul, star_trivial, smul_mul_smul_comm]
  rcases hs with rfl | rfl <;> simp [velocity]

/-- The discs have area zero: only one generator moves on them. -/
theorem atiyahBottPairing_cap (b : Bool) (φ α : ℝ) :
    atiyahBottPairing
      ((smooth_cap b φ α).1.velocityCocycle (ρ := cap b φ α) (by simp))
      ((smooth_cap b φ α).2.velocityCocycle (ρ := cap b φ α) (by simp)) = 0 := by
  have hw : surfaceWord 2 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false),
      ((1, 0), true), ((1, 1), true), ((1, 0), false), ((1, 1), false)] := rfl
  have hq : quatI.1 * quatJ.1 * (quatI⁻¹).1 * (quatJ⁻¹).1 = -1 := by
    show !![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] *
      star !![Complex.I, 0; 0, -Complex.I] * star !![(0 : ℂ), 1; -1, 0] = -1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  let i : Fin 2 := cond b 1 0
  have key : ∀ γ : ℝ → IrreducibleRep 2 2 1, (∀ t, ∃ φ' α', γ t = cap b φ' α') →
      ∃ X, ∀ l < 9, velocity γ (FreeGroup.mk ((surfaceWord 2).take l)) =
        (if l = cond b 6 2 ∨ l = cond b 7 3 then 1 else 0 : ℂ) • X := by
    intro γ hγ
    refine ⟨velocity γ (FreeGroup.of (i, 1)), fun l hl9 => ?_⟩
    split_ifs with hl
    · rw [one_smul]
      refine velocity_congr_sign γ _ _ (cond b (-1) 1) (by cases b <;> simp) fun t => ?_
      obtain ⟨φ', α', e⟩ := hγ t
      rw [e, IrreducibleRep.holonomy, IrreducibleRep.holonomy, FreeGroup.lift_apply_of, hw,
        FreeGroup.lift_mk]
      cases b <;> rcases hl with rfl | rfl <;>
        simp [cap, fourRep, fourValues, i, ← mul_assoc, hq]
    · rw [zero_smul]
      refine Moduli.Sanity.velocity_const γ _ ((cap b 0 0).holonomy
        (FreeGroup.mk ((surfaceWord 2).take l))) fun t => ?_
      obtain ⟨φ', α', e⟩ := hγ t
      rw [e, IrreducibleRep.holonomy, IrreducibleRep.holonomy, hw, FreeGroup.lift_mk,
        FreeGroup.lift_mk]
      cases b <;> interval_cases l <;> simp_all [cap, fourRep, fourValues, mul_assoc]
  obtain ⟨X, hX⟩ := key (fun t => cap b (φ + t) α) fun t => ⟨_, _, rfl⟩
  obtain ⟨Y, hY⟩ := key (fun t => cap b φ (α + t)) fun t => ⟨_, _, rfl⟩
  simp only [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle, Nat.reduceAdd,
    show (surfaceWord 2).length = 8 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [hX 0, hX 1, hX 2, hX 3, hX 4, hX 5, hX 6, hX 7, hX 8, hY 0, hY 1, hY 2, hY 3, hY 4,
    hY 5, hY 6, hY 7, hY 8, Nat.reduceLT]
  cases b <;> simp [Matrix.trace_mul_comm Y X]

/-- In rank two and odd degree the Chern form of `L` has total area `1` on the sphere
`sphere_closed`, so `L` is not a power of another bundle; twice the pairing of Atiyah and Bott,
the multiple of degree zero, has area `1/2` there and their form itself `1/4`, so neither is the
Chern form of a bundle. -/
theorem curvature_sphere (Q : PrequantumModuli 2 2 1) :
    (∀ b φ α, omega Q (cap b φ α).toModuli (tangent Q fun t => cap b (φ + t) α)
        (tangent Q fun t => cap b φ (α + t)) = 0) ∧
    (∫ θ in (0 : ℝ)..π, ∫ α in (0 : ℝ)..2 * π, omega Q (cylinder θ α).toModuli
        (tangent Q fun t => cylinder (θ + t) α) (tangent Q fun t => cylinder θ (α + t))) = 1 ∧
    (∀ m : ℤ, (∫ θ in (0 : ℝ)..π, ∫ α in (0 : ℝ)..2 * π, 2 * atiyahBottPairing
        ((smooth_cylinder θ α).1.velocityCocycle (ρ := cylinder θ α) (by simp))
        ((smooth_cylinder θ α).2.velocityCocycle (ρ := cylinder θ α) (by simp))) ≠ m) ∧
    (∫ θ in (0 : ℝ)..π, ∫ α in (0 : ℝ)..2 * π, atiyahBott Q (cylinder θ α).toModuli
        (tangent Q fun t => cylinder (θ + t) α) (tangent Q fun t => cylinder θ (α + t))) =
      1 / 4 := by
  have h2 : (ampleMultiple 2 1 : ℝ) = 2 := by norm_num [ampleMultiple, ZMod.val_one]
  refine ⟨fun b φ α => ?_, ?_, fun m hm => ?_, ?_⟩
  · have := omega_velocityCocycle Q (ρ := cap b φ α) _ _ (smooth_cap b φ α).1
      (smooth_cap b φ α).2 (by simp) (by simp)
    simp only [add_zero] at this
    rw [this, atiyahBottPairing_cap, mul_zero]
  · have e : ∀ θ α, omega Q (cylinder θ α).toModuli (tangent Q fun t => cylinder (θ + t) α)
        (tangent Q fun t => cylinder θ (α + t)) = 1 / (2 * π ^ 2) := fun θ α => by
      have := omega_velocityCocycle Q (ρ := cylinder θ α) _ _ (smooth_cylinder θ α).1
        (smooth_cylinder θ α).2 (by simp) (by simp)
      simp only [add_zero] at this
      rw [this, atiyahBottPairing_cylinder, h2]
      ring
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  · simp only [atiyahBottPairing_cylinder, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hm
    have h : (m : ℝ) * 2 = 1 := by rw [← hm]; field_simp; ring
    have : m * 2 = 1 := by exact_mod_cast h
    omega
  · have e : ∀ θ α, atiyahBott Q (cylinder θ α).toModuli (tangent Q fun t => cylinder (θ + t) α)
        (tangent Q fun t => cylinder θ (α + t)) = 1 / (8 * π ^ 2) := fun θ α =>
      (atiyahBott_velocityCocycle Q _ _ (smooth_cylinder θ α).1 (smooth_cylinder θ α).2 (by simp)
        (by simp)).trans (atiyahBottPairing_cylinder θ α)
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
    norm_num

end Sphere

/-- **Uniqueness**: two prequantum line bundles over the moduli space are isomorphic over its
identity, also at the reducible classes, by an isomorphism that takes one connection to the other. -/
theorem exists_iso {g n : ℕ} {d : ZMod n} (P P' : PrequantumModuli g n d) :
    ∃ (Ψ : P.Total ≃ₜ P'.Total)
      (Φ : {p : P.Total // P.proj p ∈ irreducibleModuli g n d}
        ≃ₘ⟮𝓡 (moduliDim g n + 1), 𝓡 (moduliDim g n + 1)⟯
        {p : P'.Total // P'.proj p ∈ irreducibleModuli g n d}),
      (∀ (c : Circle) p, Ψ (c • p) = c • Ψ p) ∧ (∀ p, P'.proj (Ψ p) = P.proj p) ∧
      (∀ p, (Φ p).1 = Ψ p.1) ∧ ∀ p (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
        P'.θ (Φ p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Φ p v) = P.θ p v :=
  FurtherNotions.exists_prequantum_iso P P'

section CircleBundle

/-- The fibre of the circle bundle over an irreducible class is a circle; over a reducible class
there is no point. -/
theorem circleBundle_fibre (K : QuantumModuli g n d) (m : SpecialUnitaryModuli g n d) :
    (m ∈ irreducibleModuli g n d → Nonempty ({p : K.CircleBundle // K.proj p = m} ≃ₜ Circle)) ∧
      (m ∉ irreducibleModuli g n d → IsEmpty {p : K.CircleBundle // K.proj p = m}) := by
  refine ⟨fun hm => ?_, fun hm => ⟨fun ⟨p, hp⟩ => hm (hp ▸ p.2)⟩⟩
  obtain ⟨p, rfl⟩ := proj_surjective K.toPrequantumModuli m
  have h := isClosedEmbedding_orbit K.toPrequantumModuli p
  exact ⟨(Homeomorph.trans
    { toFun q := ⟨q.1.1, q.2⟩
      invFun q := ⟨⟨q.1, Set.mem_of_eq_of_mem q.2 hm⟩, q.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    ((Homeomorph.setCongr h.2).symm.trans h.1.isEmbedding.toHomeomorph.symm))⟩

/-- **Example over a manifold of dimension six**: in rank two, genus two and odd degree the circle
bundle is compact and has a circle over every class, and it has no continuous section. -/
theorem circleBundle_two_two_one (K : QuantumModuli 2 2 1) :
    moduliDim 2 2 = 6 ∧ CompactSpace K.CircleBundle ∧ Nonempty K.CircleBundle ∧
      (∀ m, Nonempty ({p : K.CircleBundle // K.proj p = m} ≃ₜ Circle)) ∧
        ¬ ∃ s : irreducibleModuli 2 2 1 → K.CircleBundle, Continuous s ∧ ∀ m, K.proj (s m) = m := by
  have h : ∀ p, K.proj p ∈ irreducibleModuli 2 2 (1 : ZMod 2) :=
    forall_proj_mem_of_coprime K.toPrequantumModuli (by decide)
  refine ⟨rfl, ?_, ?_, fun m => ?_, fun ⟨s, hs, hm⟩ => ?_⟩
  · exact (Homeomorph.setCongr (Set.eq_univ_of_forall h)).trans (Homeomorph.Set.univ K.Total)
      |>.symm.compactSpace
  · obtain ⟨p, -⟩ := proj_surjective K.toPrequantumModuli (twist 0 0).toModuli.1
    exact ⟨p, h p⟩
  · obtain ⟨p, rfl⟩ := proj_surjective K.toPrequantumModuli m
    exact (circleBundle_fibre K _).1 (h p)
  · exact Supplements.not_exists_section K le_rfl (.inr (by decide)) hs hm

/-- The vector field on the circle bundle is smooth and horizontal. -/
def IsHorizontalField (K : QuantumModuli g n d)
    (X : Π p : K.CircleBundle, TangentSpace (𝓡 (moduliDim g n + 1)) p) : Prop :=
  IsSmoothField K.toPrequantumModuli X ∧ ∀ p, K.θ p (X p) = 0

/-- The curvature of the connection on the circle bundle is `-2πΩ` for the Chern form
`Ω = (2n / gcd(n, d))ω`: so much is the vertical part of the bracket of two horizontal fields. -/
theorem circleBundle_curvature (K : QuantumModuli g n d)
    (X Y : Π p : K.CircleBundle, TangentSpace (𝓡 (moduliDim g n + 1)) p)
    (hX : IsHorizontalField K X) (hY : IsHorizontalField K Y) (p : K.CircleBundle) :
    K.θ p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) = 2 * π *
      (2 * ampleMultiple n d * atiyahBott K.toPrequantumModuli (base K.toPrequantumModuli p)
        (projField K.toPrequantumModuli X p) (projField K.toPrequantumModuli Y p)) := by
  rw [horizontal_bracket_atiyahBott K.toPrequantumModuli X Y hX.1 hY.1 hX.2 hY.2]
  ring

/-- **The mapping classes act on the circle bundle**: the action of each on the moduli space has a
lift to a diffeomorphism of the circle bundle that commutes with the rotations and preserves the
connection form. -/
theorem exists_circleBundle_lift (K : QuantumModuli g n d) (α : SurfaceGroupExtension.centreAut g) :
    ∃ Φ : K.CircleBundle ≃ₘ⟮𝓡 (moduliDim g n + 1), 𝓡 (moduliDim g n + 1)⟯ K.CircleBundle,
      (∀ p, K.proj (Φ p) = α • K.proj p) ∧
      (∀ (c : Circle) (p q : K.CircleBundle), c • p.1 = q.1 → c • (Φ p).1 = (Φ q).1) ∧
      ∀ p (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
        K.θ (Φ p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Φ p v) = K.θ p v := by
  obtain ⟨Ψ⟩ := (LaszloCone.hasConeCharts (d := d) K.two_le_genus
    K.rank_pos).hasPhaseFunctions.nonempty_bundleLift_smul (Q := K) α
  refine ⟨⟨Ψ.restrict, Ψ.contMDiff_restrict, Ψ.contMDiff_restrict_symm⟩, fun p => ?_,
    fun c p q h => ?_, Ψ.map_θ⟩
  · exact (congrArg K.proj (Ψ.restrict_apply p)).trans (Ψ.rel_proj p.1)
  · exact (congrArg (c • ·) (Ψ.restrict_apply p)).trans ((Ψ.map_smul c p.1).symm.trans
      ((congrArg Ψ.toHomeomorph h).trans (Ψ.restrict_apply q).symm))

/-- Value: for `SU(1)` in genus two the moduli space is a point, and the circle bundle over it is a
circle. -/
theorem exists_circleBundle_homeomorph :
    ∃ K : QuantumModuli 2 1 (0 : ZMod 1), Nonempty (K.CircleBundle ≃ₜ Circle) :=
  ⟨RankOne.quantumModuli,
    ⟨show {z : Circle // RankOne.project z ∈ irreducibleModuli 2 1 0} ≃ₜ Circle from
      (Homeomorph.setCongr (Set.eq_univ_of_forall fun z =>
        RankOne.mem_irreducibleModuli (RankOne.project z))).trans (Homeomorph.Set.univ Circle)⟩⟩

/-- So the circle bundle has more points than the moduli space, which has one. -/
theorem exists_nontrivial_circleBundle :
    ∃ K : QuantumModuli 2 1 (0 : ZMod 1), Nontrivial K.CircleBundle :=
  have : Nontrivial Circle := ⟨1, Circle.exp π, fun h => by
    have h := congrArg ((↑) : Circle → ℂ) h
    rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h
    norm_num at h⟩
  exists_circleBundle_homeomorph.imp fun _ ⟨e⟩ => e.toEquiv.nontrivial

/-- Non-example: in genus two, for `SU(2)` and degree `0`, there is no point over the class of the
trivial representation, so it is not the circle bundle of the whole moduli space. -/
theorem exists_circleBundle_proj_ne : ∃ (K : QuantumModuli 2 2 (0 : ZMod 2))
    (m : SpecialUnitaryModuli 2 2 (0 : ZMod 2)), ∀ p : K.CircleBundle, K.proj p ≠ m := by
  obtain ⟨m, hm⟩ := Moduli.Sanity.trivial_notMem_irreducibleModuli 2
  obtain ⟨K⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  exact ⟨K, m, fun p hp => hm (hp ▸ p.2)⟩

end CircleBundle

end QuantumRep.SUn.Prequantum.Sanity

end
