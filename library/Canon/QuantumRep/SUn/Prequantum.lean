/-
The prequantum circle bundle over the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Kahler
import Canon.Lemmas.Supplements.PrequantumIntegrality.Generator

/-!
# The prequantised moduli space

The moduli space `M` of flat `SU(n)`-connections with holonomy `exp(2πid/n)` around a puncture
carries the symplectic form `ω` of Atiyah and Bott and a Hermitian line bundle `L` with a
connection, whose curvature is a constant times `ω` and whose class generates the Picard group.
Every point of Teichmüller space makes `M` a Kähler manifold, with the complex structure `-*`, and
`L` holomorphic.  The bundle is recorded by its circle bundle over `M`; the connection, by a
one-form on the part over the irreducible locus, where `M` is a manifold.

## Main definitions

* `QuantumRep.SUn.PrequantumModuli g n d`: the line bundle with its connection.
* `QuantumRep.SUn.QuantumModuli g n d`: this together with the holomorphic structures that the
  points of Teichmüller space give the line bundle.
* `QuantumRep.SUn.moduliComplexStructure`: the Kähler manifolds `M_h`.
-/

open FlatConnection Supplements
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace QuantumRep.SUn

/-- The complex structures `J` of the tangent spaces make a manifold with the symplectic form `Ω` a
**Kähler manifold**: they preserve `Ω`, which is positive for them, and near every point there are
complex coordinates `ζ`, in which they are the multiplication by `√-1`. -/
def IsKahler {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Ω : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m →L[ℝ] ℝ)
    (J : Π m : M, TangentSpace I m →L[ℝ] TangentSpace I m) : Prop :=
  (∀ m v w, Ω m (J m v) (J m w) = Ω m v w) ∧ (∀ m v, v ≠ 0 → 0 < Ω m v (J m v)) ∧
    ∀ m₀, ∃ (r : ℕ) (ζ : M → Fin r → ℂ),
      let D (m : M) : E →L[ℝ] Fin r → ℂ := mfderiv I 𝓘(ℝ, Fin r → ℂ) ζ m
      Function.Bijective (D m₀) ∧ ∀ᶠ m in nhds m₀, ContMDiffAt I 𝓘(ℝ, Fin r → ℂ) ∞ ζ m ∧
        ∀ v, D m (J m v) = Complex.I • D m v

/-- The Kähler manifold `M_h` of the point `h` of Teichmüller space: on the moduli space with the
form `ω`, the complex structure `I = -*`.  Every tangent vector has a harmonic representative for
`h`, and on these forms `I` is `-*`.  No other endomorphisms of the tangent spaces do this:
`QuantumRep.SUn.eq_moduliComplexStructure`. -/
def moduliComplexStructure {g n : ℕ} {d : ZMod n} (hg : 2 ≤ g)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    letI := (moduliAtlas hg n d).1
    {J : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
        TangentSpace (𝓡 (moduliDim g n)) m //
      (∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) ∧
        IsKahler (𝓡 (moduliDim g n)) (moduliForm hg n d).1 J} :=
  letI := (moduliAtlas hg n d).1
  haveI := (moduliAtlas hg n d).2.1
  Classical.indefiniteDescription _ (FurtherTheory.Faithful.IsModuliAtlas.exists_kahler
    (moduliAtlas hg n d).2.2 hg hh (moduliForm hg n d).2.2)

/-- The covariant derivative along `v` of a section of the `k`-th power of a Hermitian line
bundle, given as a function `f` on its circle bundle with the connection form `θ`. -/
def covDeriv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ) (f : P → ℂ) (p : P) (v : E) : ℂ :=
  (id (mfderiv I 𝓘(ℝ, ℂ) f p v) : ℂ) + ((k : ℕ) * θ p v : ℝ) * Complex.I * f p

/-- The derivative `D` on the tangent vectors of a bundle is complex linear over the complex
structure `J` of the base: lifts of `X` and of `J X` have values differing by `√-1`. -/
def IsComplexLinearOver {V W : Type*} (proj : V → W) (J : W → W) (D : V → ℂ) : Prop :=
  ∀ v w, proj w = J (proj v) → D w = Complex.I * D v

/-- The line bundle has near `p` a frame that is holomorphic for the complex structures `J`: a
non-vanishing section over an open set `U` of its circle bundle, invariant under the rotations,
whose covariant derivative is complex linear over `J` at every point of `U`, that is, killed by
the `(0, 1)`-part of the connection `θ`.  The bundle is read through `ι` inside a space with the
action of the circle, and `dproj` is the differential of its projection. -/
def HasHolomorphicFrameAt {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P T W : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [SMul Circle T] (ι : P → T) (θ : Π q : P, TangentSpace I q →L[ℝ] ℝ)
    (dproj : P → E → W) (J : P → W → W) (p : P) : Prop :=
  ∃ (U : Set P) (f : P → ℂ), IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U ∧
    (∀ (c : Circle) (q q' : P), q ∈ U → c • ι q = ι q' → q' ∈ U ∧ f q' * (c : ℂ) = f q) ∧
    ∀ q ∈ U, f q ≠ 0 ∧ IsComplexLinearOver (dproj q) (J q) (covDeriv I θ 1 f q)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The prequantum line bundle** `(L, ∇)` over the moduli space `M` of flat `SU(n)`-connections on
a closed surface of genus `g ≥ 2` minus a point, with holonomy `exp(2πid/n)` around it, `n ≥ 1`: the
ample generator of the Picard group.  For every point `h` of Teichmüller space, `M` is a normal
projective variety `M_h`, on which `L` is ample and every line bundle is a power of `L`
(`QuantumRep.SUn.PrequantumModuli.exists_moduliVariety`).  Where `M` is a manifold, every
holomorphic line bundle on `M_h` is isomorphic to a power of `L`
(`QuantumRep.SUn.QuantumModuli.exists_isPowerFrame`).  Freed's construction is not repeated: `L`
exists for every `d` (`FurtherTheory.Faithful.nonempty_prequantumModuli`), and any two are
isomorphic with their connections (`FurtherNotions.exists_prequantum_iso`).  A line bundle with a
connection is `L` exactly when its Chern form is `2n / gcd(n, d)` times `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`;
for `n ≥ 2` none has the Chern form `ω`, nor the curvature that p.5 prints
(`QuantumRep.SUn.exists_prequantumModuli_iff_hasChernForm`).

Convention: `L` is the ample generator of the Picard group (p.1, p.6), unique up to isomorphism; its curvature is `-2π√-1 (2n/gcd(n,d))ω`, `{X,Y} = tr(XY)/8π²`; for `n ≥ 2` none has p.5's (all proved). `∇` and charts are over the irreducible locus, even for `g = n = 2`, `d = 0`, where `M` is a manifold (p.5). 

Departures from the source:
* `L` lives on all of `M`, but the smooth structure of `M` and `∇` are given over the irreducible
  locus only, with a transport that is continuous at the reducible points, even for `g = n = 2`,
  `d = 0`, where the source has `∇` on all of `M`.
* The curvature is `-2π√-1 (2n / gcd(n, d))ω`, `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, not the multiple of `ω`
  that p.5 prints (proved).  Where `ω` is to be the Chern form of `L`, it is
  `PrequantumModuli.symplecticForm`.
* The mapping classes act on `L` by `QuantumModuli.BundleLift`.

See more: andersen-asymptotic-faithfulness p.1
See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.5 -/
structure PrequantumModuli (g n : ℕ) (d : ZMod n) extends NeZero n, ModuliLineBundle g n d where
  /-- The Chern form is a positive multiple of the symplectic form, and those of the line bundles
  over the moduli space are its integral multiples. -/
  isAmpleGenerator : ∃ r : ℝ, 0 < r ∧ toModuliLineBundle.HasChernForm r ∧
    ∀ L : ModuliLineBundle g n d, (∃ s : ℝ, L.HasChernForm s) → ∃ k : ℤ, L.HasChernForm (k * r)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The quantised moduli space**: over the Kähler manifold `M_h = (M, ω, I)` of any point `h` of
Teichmüller space, `I = -*`, the prequantum line bundle `L` is a holomorphic line bundle `L_h`.
`M_h` is a normal projective variety, on which `L_h` is ample and every line bundle is a power of
`L_h`: `QuantumRep.SUn.QuantumModuli.exists_moduliVariety`.  Where the moduli space is a manifold,
every holomorphic line bundle on `M_h` is isomorphic to a power of `L_h`:
`QuantumRep.SUn.QuantumModuli.exists_isPowerFrame`.  The holomorphic sections of `L_h` are those
killed by the `(0, 1)`-part of `∇`, and near every point of the irreducible locus there is one
without zeros.  `L_h` exists for every `d` (`FurtherTheory.Faithful.nonempty_quantumModuli`) and is
unique up to isomorphism (`FurtherNotions.exists_prequantum_iso`).  Every prequantum line bundle is one
of these: `FurtherTheory.Faithful.exists_quantumModuli`.

Convention: a complex structure is a Teichmüller point `h`; `M_h = (M, ω, I)` exists (proved). `L` has Chern form `(2n/gcd(n,d))ω`, not p.5's non-integral `ω`. `L_h` is `L` with the `(0,1)`-part of `∇`; the clause on local frames over the irreducible locus holds for every `(L, ∇)` (proved) and excludes none. 

Departures from the source:
* `L` is the ample generator of `PrequantumModuli`, with the Chern form `(2n / gcd(n, d))ω`.  It is
  not a line bundle with the curvature that p.5 gives in terms of `ω(φ₁, φ₂) = ∫ {φ₁ ∧ φ₂}`, a form
  that is not integral: in genus `g ≥ 2` and rank `n ≥ 2` no line bundle over the moduli space has
  this curvature (`QuantumRep.SUn.exists_prequantumModuli_iff_hasChernForm`).
* `M_h` and the holomorphic structure of `L_h` are those of the irreducible locus, even for
  `g = n = 2`, `d = 0`, where all of `M` is a manifold.

See more: andersen-asymptotic-faithfulness p.5
See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.1 -/
structure QuantumModuli (g n : ℕ) (d : ZMod n) extends PrequantumModuli g n d where
  /-- The `(0, 1)`-part of the connection is a holomorphic structure on the line bundle. -/
  exists_holomorphic_frame : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (p : {p : Total // proj p ∈ irreducibleModuli g n d}),
      letI := (moduliAtlas two_le_genus n d).1
      HasHolomorphicFrameAt (𝓡 (moduliDim g n + 1))
        (fun q : {p : Total // proj p ∈ irreducibleModuli g n d} => q.1) θ
        (fun q v => (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
          (fun q : {p : Total // proj p ∈ irreducibleModuli g n d} =>
            (⟨proj q.1, q.2⟩ : irreducibleModuli g n d)) q v :
          EuclideanSpace ℝ (Fin (moduliDim g n))))
        (fun q X => (moduliComplexStructure two_le_genus h hh).1 ⟨proj q.1, q.2⟩ X) p

variable {g n : ℕ} {d : ZMod n}

section Instances

variable (Q : PrequantumModuli g n d)

instance : TopologicalSpace Q.Total := Q.topology

instance : T2Space Q.Total := Q.t2

instance : CompactSpace Q.Total := Q.compact

instance : MulAction Circle Q.Total := Q.action

instance : ContinuousSMul Circle Q.Total := Q.continuousSMul

instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  Q.chartedBundle

instance : IsManifold (𝓡 (moduliDim g n + 1)) ∞
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  Q.isManifoldBundle

end Instances

namespace PrequantumModuli

variable (Q : PrequantumModuli g n d)

/-- The smooth structure of the irreducible locus. -/
@[reducible]
def charted : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) :=
  (moduliAtlas Q.two_le_genus n d).1

theorem charted_eq : Q.charted = (moduliAtlas Q.two_le_genus n d).1 :=
  rfl

/-- The rank is positive. -/
theorem rank_pos {g n : ℕ} {d : ZMod n} (Q : PrequantumModuli g n d) : 0 < n :=
  Nat.pos_of_ne_zero Q.toNeZero.out

/-- The curvature of the connection is `-2π√-1` times the multiple `2n / gcd(n, d)` of `ω`. -/
theorem hasCurvatureForm : letI := (moduliAtlas Q.two_le_genus n d).1
    HasCurvatureForm (𝓡 (moduliDim g n + 1)) Q.θ fun p v w =>
      2 * ampleMultiple n d * (moduliForm Q.two_le_genus n d).1 ⟨Q.proj p.1, p.2⟩
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
          (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
            (⟨Q.proj q.1, q.2⟩ : irreducibleModuli g n d)) p v)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
          (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
            (⟨Q.proj q.1, q.2⟩ : irreducibleModuli g n d)) p w) :=
  hasChernForm_of_isAmpleGenerator Q.isAmpleGenerator

/-- The Chern form of the line bundle, with its values: the least integral multiple of the form `ω`
of the moduli space. -/
def chernFormData : letI := Q.charted
    {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
        TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ //
      ∀ m v w, Ω m v w = 2 * ampleMultiple n d * (moduliForm Q.two_le_genus n d).1 m v w} :=
  letI := Q.charted
  Classical.indefiniteDescription _
    ⟨fun m => (2 * ampleMultiple n d : ℝ) • (moduliForm Q.two_le_genus n d).1 m, fun _ _ _ => rfl⟩

/-- The symplectic form in the scale of the line bundle: the Chern form of its connection. -/
def symplecticForm : letI := Q.charted
    Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
      TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ :=
  Q.chernFormData.1

theorem symplecticForm_apply (m : irreducibleModuli g n d) : letI := Q.charted
    ∀ v w : TangentSpace (𝓡 (moduliDim g n)) m, Q.symplecticForm m v w =
      2 * ampleMultiple n d * (moduliForm Q.two_le_genus n d).1 m v w :=
  Q.chernFormData.2 m

/-- The curvature of the connection times `√-1/2π` is the Chern form. -/
theorem curvature : letI := Q.charted
    HasCurvatureForm (𝓡 (moduliDim g n + 1)) Q.θ fun p v w =>
      Q.symplecticForm ⟨Q.proj p.1, p.2⟩
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
          (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
            (⟨Q.proj q.1, q.2⟩ : irreducibleModuli g n d)) p v)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n))
          (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
            (⟨Q.proj q.1, q.2⟩ : irreducibleModuli g n d)) p w) := by
  simp only [Q.symplecticForm_apply]
  exact Q.hasCurvatureForm

/-- The irreducible locus is a smooth manifold. -/
theorem isManifold : letI := Q.charted
    IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) :=
  (moduliAtlas Q.two_le_genus n d).2.1

/-- The smooth functions are those that are smooth along smooth curves of representations. -/
theorem smooth_iff (f : irreducibleModuli g n d → ℝ) : letI := Q.charted
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f ↔ ∀ γ : ℝ → IrreducibleRep g n d,
      IsSmoothRepCurve γ → ContDiff ℝ ∞ fun t => f (γ t).toModuli :=
  (moduliAtlas Q.two_le_genus n d).2.2 f

/-- The Chern form of the line bundle on the velocities of two curves of representations. -/
theorem symplecticForm_eq (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
    (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0) : letI := Q.charted
    Q.symplecticForm (γ 0).toModuli
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
      2 * ampleMultiple n d *
        atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) :=
  (Q.symplecticForm_apply _ _ _).trans (congrArg ((2 * ampleMultiple n d : ℝ) * ·)
    ((moduliForm Q.two_le_genus n d).2.2 γ γ' hγ hγ' h))

end PrequantumModuli

namespace QuantumModuli

variable (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
  (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)

/-- The complex structure of a point of Teichmüller space, with its property: it is the rotation by
`-*` of the harmonic forms of that point. -/
def complexStructureData : letI := Q.charted
    {L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) //
      IsRotationBy (IsHarmonicPair h hh m) L} :=
  ⟨(moduliComplexStructure Q.two_le_genus h hh).1 m,
    (moduliComplexStructure Q.two_le_genus h hh).2.1 m⟩

/-- **The complex structure** `I = -*` of the Kähler manifold `M_h`, for a point `h` of Teichmüller
space, on the tangent vectors at a point of the irreducible locus: every tangent vector has a
harmonic representative for `h`, and `I` takes it to the tangent vector of the image under `-*`.
That is, `I v = w` exactly when `v` is the class of a harmonic form and `w` that of its image under
`-*`: `QuantumRep.SUn.QuantumModuli.J_eq_iff`.

See more: andersen-asymptotic-faithfulness p.5
Convention: a complex structure on the surface is a Teichmüller point `h`; where the moduli space has reducible points, the structure is that of the irreducible locus. -/
def J : letI := Q.charted
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] TangentSpace (𝓡 (moduliDim g n)) m :=
  (Q.complexStructureData h hh m).1

/-- The circle bundle over the irreducible moduli space. It consists of the unit vectors of a
Hermitian line bundle with the connection of `L`:
`QuantumRep.SUn.QuantumModuli.exists_lineBundle_circleBundle`.

See more: standard notion (the unit circle bundle of a Hermitian line bundle, over the irreducible locus of the moduli space)
Convention: the part over the irreducible locus, where alone charts and the connection are given; the whole circle bundle is `Q.Total`. The two are the same for coprime `n` and `d`, and not for `g = n = 2`, `d = 0`, where `M` is a manifold with reducible points. -/
abbrev CircleBundle : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}

end QuantumModuli

end QuantumRep.SUn

end
