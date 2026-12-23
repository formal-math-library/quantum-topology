/-
The quantum SU(n) representations of mapping classes on the projectively flat sections of the
Verlinde bundle.
-/
import Canon.Manifold.DifferentialForm
import Canon.Manifold.LeviCivita
import Canon.QuantumRep.SUn.AtiyahBottForm
import Canon.Riemannian.Ricci
import Canon.Riemannian.VolumeMeasure
import Canon.Surface.ExtensionAut
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The Verlinde bundle, Hitchin's connection and the quantum representations

Over the Teichmüller space of a closed surface the holomorphic sections of the powers of the
prequantum line bundle form the Verlinde bundles.  Hitchin's connection on the bundle of level
`k` differs from the trivial one by a differential operator of order two; it is flat on the
projectivised bundle, and a mapping class acts on its covariantly constant sections.

Sections of the `k`-th power of the line bundle are functions on the circle bundle that are
multiplied by `λ⁻ᵏ` under the rotation by `λ`.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.verlindeFibre`: holomorphic sections of the `k`-th power.
* `QuantumRep.SUn.QuantumModuli.IsAmple`: ampleness of the line bundle.
* `QuantumRep.SUn.QuantumModuli.IsOperatorForm`: one-forms on Teichmüller space with values in the
  second-order differential operators on the sections of the `k`-th power.
* `QuantumRep.SUn.QuantumModuli.IsConnectionForm`: the operators that turn the trivial connection
  into a connection of the Verlinde bundle.
* `QuantumRep.SUn.QuantumModuli.CommutesWithTwists`: their symmetry under the torsion points of
  the Jacobian.
* `QuantumRep.SUn.QuantumModuli.HasExplicitFormula`: Hitchin's explicit formula for them.
* `QuantumRep.SUn.QuantumModuli.IsHitchinOperator`: Hitchin's connection of the Verlinde bundle.
* `QuantumRep.SUn.QuantumModuli.IsProjectiveHitchinConnection`: the operators that induce the
  connection of the projectivised bundle, that of Hitchin and of Axelrod, Della Pietra and Witten.
* `QuantumRep.SUn.QuantumModuli.IsCovariantConstant`: its projectively flat sections.
* `QuantumRep.SUn.moduliKernel`: the mapping classes that act as the identity on the moduli
  space.
-/

open Bundle FlatConnection MeasureTheory
open scoped Manifold ContDiff MatrixGroups Real

noncomputable section

namespace QuantumRep.SUn

/-- The family of functions on `P` over the homomorphisms out of `Γ`, moved by an automorphism
`φ` of `Γ` and a bijection `e` of `P`: at `h` it is the function at `φ⁻¹ • h = h ∘ φ`, pushed
forward along `e`. -/
def translateFamily {Γ G P V : Type*} [Monoid Γ] [Monoid G] (φ : MulAut Γ) (e : P ≃ P)
    (S : (Γ →* G) → P → V) : (Γ →* G) → P → V :=
  fun h => S (h.comp φ.toMonoidHom) ∘ e.symm

/-- The map `f` preserves the one-form `θ`. -/
def PreservesForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (f : P → P) : Prop :=
  ∀ (p : P) (v : E), θ (f p) (mfderiv I I f p v) = θ p v

/-- `S` gives a parallel section of a bundle of lines over the points `x` that satisfy `valid`,
with fibre `fibre x`: it takes non-zero values in the fibres, proportional at points that are
the `same`, and along every `path` its derivative is `A c t` applied to it, up to a multiple of
itself. -/
def IsFlatLineField {X P : Type*} (valid : X → Prop)
    (fibre : ∀ x, valid x → Submodule ℂ (P → ℂ)) (same : X → X → Prop) (path : (ℝ → X) → Prop)
    (A : (ℝ → X) → ℝ → (P → ℂ) →ₗ[ℂ] (P → ℂ)) (S : X → P → ℂ) : Prop :=
  (∀ x hx, S x ∈ fibre x hx ∧ S x ≠ 0) ∧
    (∀ x x', valid x → valid x' → same x x' → ∃ a : ℂ, S x' = a • S x) ∧
    ∀ c, path c → ∀ t : ℝ, ∃ a : ℂ, ∀ p : P,
      HasDerivAt (fun τ => S (c τ) p) (A c t (S (c t)) p + a * S (c t) p) t

/-- The covariant derivative at time `t` of the family `s` of functions given along the curve `c`:
`ds/dτ` at `t`, point by point, less `u` at the velocity of the curve applied to `s t`. -/
def covDerivAlong {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (c : ℝ → A) (s : ℝ → X → ℂ) (t : ℝ) : X → ℂ :=
  fun p => deriv (fun τ => s τ p) t - u (c t) (velocity c t) (s t) p

/-- The map `f` commutes with the action of `G`. -/
def CommutesWithAction (G : Type*) {P : Type*} [SMul G P] (f : P → P) : Prop :=
  ∀ (c : G) (p : P), f (c • p) = c • f p

/-- The operator `D` on the functions in `S` has order at most two over the base of `proj`: it
kills at `p` the product with three functions on the base that vanish below `p`. -/
def HasOrderAtMostTwo {P B : Type*} (proj : P → B) (smooth : (B → ℝ) → Prop)
    (S : Set (P → ℂ)) (D : (P → ℂ) → P → ℂ) : Prop :=
  ∀ s ∈ S, ∀ a b e : B → ℝ, smooth a → smooth b → smooth e →
    ∀ p : P, a (proj p) = 0 → b (proj p) = 0 → e (proj p) = 0 →
      D (fun q => (a (proj q) * b (proj q) * e (proj q) : ℝ) * s q) p = 0

/-- The operator `D` has order at most two and the quadratic symbol `value`: on `f²s` at a zero
of `f` it is `value p X` times `s`, for `X` with `represents p f X`, the differential of `f`. -/
def HasSecondOrderSymbol {P B V : Type*} (proj : P → B) (smooth : (B → ℝ) → Prop)
    (S : Set (P → ℂ)) (represents : P → (B → ℝ) → V → Prop) (value : P → V → ℂ)
    (D : (P → ℂ) → P → ℂ) : Prop :=
  HasOrderAtMostTwo proj smooth S D ∧
    ∀ s ∈ S, ∀ f : B → ℝ, smooth f → ∀ (p : P) (X : V), f (proj p) = 0 → represents p f X →
      D (fun q => (f (proj q) ^ 2 : ℝ) * s q) p = value p X * s p

/-- The value `G(df, df)` of the bivector `G` with `J' = Gω` at the differential `df = ω(X, ·)`,
for a form `ω` with `ω(J·, ·) = -ω(·, J·)`: it is `(ω(J'X, X) + √-1 ω(J'X, JX)) / 2`. -/
def hitchinTensorValue {E : Type*} (η : E → E → ℝ) (J J' : E → E) (X : E) : ℂ :=
  ((η (J' X) X : ℂ) + Complex.I * η (J' X) (J X)) / 2

/-- The symbol at `df = ω(X, ·)` of the operator `-Δ_G / 4(k + l)`: as
`Δ_G (f² s) = 2 G(df, df) s` at a zero of `f`, it is `-G(df, df) / 2(k + l)`. -/
def hitchinSymbolValue {E : Type*} (η : E → E → ℝ) (J J' : E → E) (k l : ℕ) (X : E) : ℂ :=
  -hitchinTensorValue η J J' X / (2 * ((k : ℂ) + l))

/-- Values attached to the velocities of curves are linear in the velocity: where the velocity of
`c` is a combination of those of two curves through the same point, so is the value on every `s`
in `S`. -/
def IsLinearAlong {A V P : Type*} [AddCommGroup V] [Module ℝ V] (curve : (ℝ → A) → Prop)
    (velocity : (ℝ → A) → ℝ → V) (S : Set (P → ℂ)) (u : A → V → (P → ℂ) → P → ℂ) : Prop :=
  ∀ c c₁ c₂, curve c → curve c₁ → curve c₂ → ∀ t : ℝ, c₁ t = c t → c₂ t = c t →
    ∀ a b : ℝ, velocity c t = a • velocity c₁ t + b • velocity c₂ t → ∀ s ∈ S, ∀ p : P,
      u (c t) (velocity c t) s p =
        a * u (c₁ t) (velocity c₁ t) s p + b * u (c₂ t) (velocity c₂ t) s p

/-- The derivative in the parameter of the equation that `D` is complex linear over `J`: with
`J'` the derivative of `J` and `D'` that of `D`, it says `D(J'X) + D'(JX) - √-1 D'(X) = 0` on
lifts. -/
def SatisfiesDeformationEquation {V W : Type*} (proj : V → W) (J J' : W → W) (D D' : V → ℂ) :
    Prop :=
  ∀ w w' w'', proj w' = J (proj w) → proj w'' = J' (proj w) →
    D w'' + D' w' - Complex.I * D' w = 0

/-- The operator `D` commutes on the functions in `S` with composition with `e`. -/
def CommutesWithPullback {P : Type*} (S : Set (P → ℂ)) (D : (P → ℂ) → P → ℂ) (e : P → P) : Prop :=
  ∀ s ∈ S, D (s ∘ e) = D s ∘ e

/-- Through every non-zero vector of every fibre passes one of the families that satisfy
`flat`. -/
def HasMembersThrough {X P : Type*} (valid : X → Prop)
    (fibre : ∀ x, valid x → Submodule ℂ (P → ℂ)) (flat : (X → P → ℂ) → Prop) : Prop :=
  ∀ x hx, ∀ s ∈ fibre x hx, s ≠ 0 → ∃ T, flat T ∧ T x = s

/-- The equation `eq` holds at `p` for every function in `S` that satisfies `hol` on an open set
around `p`. -/
def HoldsWhereLocally {P : Type*} [TopologicalSpace P] (S : Set (P → ℂ))
    (hol eq : (P → ℂ) → P → Prop) : Prop :=
  ∀ s ∈ S, ∀ U : Set P, IsOpen U → (∀ q ∈ U, hol s q) → ∀ p ∈ U, eq s p

/-- The function `f` on a circle bundle with connection `θ`, as a section of the `k`-th power, is
holomorphic at `p`: its covariant derivative is complex linear over the complex structure `J` of
the base, `dproj` being the differential of the projection. -/
def IsHolomorphicSectionAt {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P W : Type*} [TopologicalSpace P]
    [ChartedSpace H P] (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (k : ℕ) (dproj : E → W)
    (J : W → W) (f : P → ℂ) (p : P) : Prop :=
  IsComplexLinearOver dproj J (covDeriv I θ k f p)

/-- The function `f` on `P` extends continuously along `ι`. -/
def HasContinuousExtension {P T : Type*} [TopologicalSpace T] (ι : P → T) (f : P → ℂ) : Prop :=
  ∃ F : T → ℂ, Continuous F ∧ ∀ p : P, F (ι p) = f p

/-- The functions in `S` have no common zero. -/
def NoCommonZero {T : Type*} (S : Set (T → ℂ)) : Prop :=
  ∀ x : T, ∃ F ∈ S, F x ≠ 0

/-- The continuous functions on `T` whose composites with `ι` lie in `S`. -/
def continuousExtensions {P T : Type*} [TopologicalSpace T] (ι : P → T) (S : Set (P → ℂ)) :
    Set (T → ℂ) :=
  {F | Continuous F ∧ F ∘ ι ∈ S}

/-- The functions in `S` separate the fibres of `proj`: of two points in different fibres some
function vanishes at the first and not at the second. -/
def SeparatesFibres {T B : Type*} (proj : T → B) (S : Set (T → ℂ)) : Prop :=
  ∀ x y : T, proj x ≠ proj y → ∃ F ∈ S, F x = 0 ∧ F y ≠ 0

/-- In all large degrees the sets `S k` have no common zero and separate the fibres, so that they
map the base injectively to projective spaces. -/
def EventuallyEmbeds {T B : Type*} (proj : T → B) (S : ℕ+ → Set (T → ℂ)) : Prop :=
  ∀ᶠ k in Filter.atTop, NoCommonZero (S k) ∧ SeparatesFibres proj (S k)

/-- The mapping class `φ` of the surface with the marked point `p` becomes `φ₀` when the point is
forgotten: some diffeomorphism fixing `p` represents both, so that this is the natural map
`Mod(S, p) → Mod(S)` of the Birman exact sequence (`SharedLemmasB.ForgottenPoint.forgetsTo_iff`): the
pushes of `p` along loops are what becomes trivial
(`SharedLemmasB.ForgottenPoint.forgetsTo_one_iff`).

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (the forgetful map of Birman's exact sequence; Lentner, Mierach, Schweigert,
Sommerhäuser, Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups I,
arXiv:2003.06527, §1.3, §1.10; Aramayona, Souto, Homomorphisms between mapping class groups,
arXiv:1011.1855, 3.2; Dowdall, Dilatation versus self-intersection number for point-pushing
pseudo-Anosov homeomorphisms, arXiv:1004.3936) -/
def ForgetsTo {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {p : S} (φ : Surface.Mod o ({p} : Set S))
    (φ₀ : Surface.Mod o (∅ : Set S)) : Prop :=
  ∃ (f : Surface.diffeoGroup o ({p} : Set S)) (f₀ : Surface.diffeoGroup o (∅ : Set S)),
    (f₀ : S ≃ₜ S) = f ∧ (QuotientGroup.mk f : Surface.Mod o ({p} : Set S)) = φ ∧
      (QuotientGroup.mk f₀ : Surface.Mod o (∅ : Set S)) = φ₀

/-- The form `2πη`: a form of integral periods in the units of curvature. -/
def angularForm {E : Type*} (η : E → E → ℝ) (X Y : E) : ℝ :=
  2 * π * η X Y

/-- The elements of `Γ₀` that are the image of an element of `Γ` with the property `P`. -/
def imagesOf {Γ Γ₀ : Type*} (image : Γ → Γ₀ → Prop) (P : Γ → Prop) : Set Γ₀ :=
  {φ₀ | ∃ φ, image φ φ₀ ∧ P φ}

section HitchinFormula

variable {E M P ι : Type*} [Fintype ι]

/-- The part `(A X - √-1 A (J X)) / 2` of type `(1, 0)` of the real linear map `A` with complex
values, for the complex structure `J`. -/
def partOneZero (J : E → E) (A : E → ℂ) (X : E) : ℂ :=
  (A X - Complex.I * A (J X)) / 2

/-- The complex linear form on the complex vector space `(E, J)` with the real part `α`. -/
def complexLinearForm (J : E → E) (α : E → ℝ) (X : E) : ℂ :=
  α X - Complex.I * α (J X)

/-- The tensor `G = ∑ X_r ⊗ X_r` of the complex vector space `(E, J)` satisfies `J' = G η`: its
contraction `∑ α(X_r) X_r` with the complex linear form `α` of real part `η(·, Z)` is `J' Z`. -/
def IsContractionOfSquares [AddCommGroup E] [Module ℝ E] (η : E → E → ℝ) (J J' : E → E)
    (X : ι → E) : Prop :=
  ∀ Z, J' Z = ∑ r, ((complexLinearForm J (fun Y => η Y Z) (X r)).re • X r +
    (complexLinearForm J (fun Y => η Y Z) (X r)).im • J (X r))

/-- The value at `p` of Hitchin's operator `1/(2(κ + n)) (Δ_G - 2∇_{G∂F} + √-1 κ f)` on the section
`s`, for `G = ∑ X_r ⊗ X_r`, the covariant derivative `D` and the divergence `div` of vector fields;
`Δ_G s` is the trace of the derivative `∇¹·⁰` of `G ∇¹·⁰s = ∑ (∇¹·⁰_{X_r} s) X_r`. -/
def hitchinOperatorValue (J : M → E → E) (div : (M → E) → M → ℝ) (proj : P → M)
    (D : (P → ℂ) → P → E → ℂ) (κ n : ℕ) (X : ι → M → E) (dF : M → E → ℝ) (f : M → ℂ)
    (s : P → ℂ) (p : P) : ℂ :=
  let del (r : ι) (s : P → ℂ) (p : P) : ℂ := partOneZero (J (proj p)) (D s p) (X r (proj p))
  1 / (2 * (κ + n)) * (∑ r, (del r (del r s) p +
      partOneZero (fun Z m => J m (Z m)) (fun Z => div Z (proj p)) (X r) * del r s p) -
    2 * ∑ r, partOneZero (J (proj p)) (fun Z => dF (proj p) Z) (X r (proj p)) * del r s p +
      Complex.I * κ * f (proj p) * s p)

/-- `f` is the function `-√-1 v[F]` on `M`, for functions `F` on `M` over the points of `T` and the
vector `v` of type `(1, 0)` whose real part is the velocity of the path `c` at time `t`: minus its
imaginary part is the velocity of a path `c'`, along which the complex structure `J` of `M` varies
by `J J'` if it varies by `J'` along `c`. -/
def IsPotentialVariation {T : Type*} (path : (ℝ → T) → Prop)
    (J J' : ∀ c, path c → ℝ → M → E → E) (F : T → M → ℝ) (c : ℝ → T) (hc : path c) (t : ℝ)
    (f : M → ℂ) : Prop :=
  ∃ c' hc', c' t = c t ∧ ∀ m, (∀ X, J' c' hc' t m X = J c hc t m (J' c hc t m X)) ∧
    ∃ a b : ℝ, HasDerivAt (fun τ => F (c τ) m) a t ∧ HasDerivAt (fun τ => F (c' τ) m) b t ∧
      f m = -Complex.I * (a - Complex.I * b)

end HitchinFormula

section KahlerManifold

variable {D : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin D)) M]
  [IsManifold (𝓡 D) ∞ M]
  (γ : ContMDiffRiemannianMetric (𝓡 D) ∞ (EuclideanSpace ℝ (Fin D))
    (fun x : M => TangentSpace (𝓡 D) x))

/-- The divergence of a vector field: the trace of its Levi-Civita derivative. -/
def divergence (X : M → EuclideanSpace ℝ (Fin D)) (x : M) : ℝ :=
  ∑ i : Fin D, EuclideanSpace.proj (𝕜 := ℝ) i
    (Manifold.leviCivita γ X x (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin D)))

/-- `F` is the Ricci potential of the Kähler manifold `(M, J, η)`, whose metric `γ` is given by
`η = γ(·, J·)`: a smooth function of average zero with `Ric = 2nη + 2√-1∂∂̄F`, where the Ricci form
is related to the Ricci tensor as `η` is to `γ`, and `2√-1∂∂̄F` is the derivative of `-dF ∘ J`. -/
def IsKahlerPotential [MeasurableSpace M] [BorelSpace M]
    (J : Π x : M, TangentSpace (𝓡 D) x →L[ℝ] TangentSpace (𝓡 D) x)
    (η : M → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ) (n : ℕ) (F : M → ℝ) : Prop :=
  ContMDiff (𝓡 D) 𝓘(ℝ) ∞ F ∧ Integrable F (Riemannian.volumeMeasure γ) ∧
    ∫ x, F x ∂(Riemannian.volumeMeasure γ) = 0 ∧ ∀ x X Y, η x X Y = γ.inner x X (J x Y) ∧
      Riemannian.ricciTensor γ x X (J x Y) = 2 * n * η x X Y + Manifold.extDeriv (𝓡 D)
        (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          (-(mfderiv (𝓡 D) 𝓘(ℝ) F y).comp (J y))) x ![X, Y]

end KahlerManifold

/-- The cases of the source, in which the moduli space is a manifold: `n ≥ 2` and `d` are coprime,
or it is `CP³`. -/
def HasSmoothModuli (g n : ℕ) (d : ZMod n) : Prop :=
  2 ≤ n ∧ Nat.Coprime d.val n ∨ g = 2 ∧ n = 2 ∧ d = 0

namespace QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The projection of the circle bundle to the irreducible locus. -/
def projIrr (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : irreducibleModuli g n d :=
  ⟨Q.proj p.1, p.2⟩

/-- The differential of the projection of the circle bundle. -/
def dproj (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := Q.charted
  mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p v

/-- Smoothness of a function on the irreducible locus. -/
def IsSmoothFunction (f : irreducibleModuli g n d → ℝ) : Prop :=
  letI := Q.charted
  ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ f

/-- The differential of a function on the irreducible locus. -/
def dFunction (f : irreducibleModuli g n d → ℝ) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  letI := Q.charted
  mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m X

/-- The symplectic form on tangent vectors. -/
def form (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  letI := Q.charted
  Q.symplecticForm m X Y

/-- The curvature form `ω = 2πΩ` of the line bundle on tangent vectors: the curvature of the
connection is `-√-1 ω`. -/
def curvatureForm (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ℝ :=
  angularForm (Q.form m) X Y

/-- The complex structure of a point of Teichmüller space on tangent vectors. -/
def complexStructure (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  letI := Q.charted
  Q.J h hh m X

/-- The derivative at time `t` of the complex structure along a path in Teichmüller space. -/
def complexStructureVariation (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  deriv (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t

/-- The covariant derivative along `v` of a section of the `k`-th power of the line bundle. -/
def cov (k : ℕ+) (f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) : ℂ :=
  covDeriv (𝓡 (moduliDim g n + 1)) Q.θ k f p v

/-- The smooth sections of the `k`-th power of the line bundle over the irreducible locus. -/
def smoothSections (k : ℕ+) : Submodule ℂ ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
    where
  carrier := {f | ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f ∧
    ∀ (c : Circle) (p q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}), c • p.1 = q.1 → f q
        * (c : ℂ) ^ (k : ℕ) = f p}
  zero_mem' := ⟨contMDiff_const, fun _ _ _ _ => zero_mul _⟩
  add_mem' {f f'} hf hf' := ⟨hf.1.add hf'.1, fun c p q h => by
    rw [Pi.add_apply, add_mul, hf.2 c p q h, hf'.2 c p q h, Pi.add_apply]⟩
  smul_mem' a f hf := ⟨(ContinuousLinearMap.mul ℝ ℂ a).contMDiff.comp hf.1, fun c p q h => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_mul_assoc, hf.2 c p q h]⟩

/-- A section is holomorphic at a point for the complex structure of `h`: its covariant
derivative is complex linear there. -/
def IsHolomorphicAt (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (k : ℕ+) (f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : Prop :=
  IsHolomorphicSectionAt (𝓡 (moduliDim g n + 1)) Q.θ k (Q.dproj p)
    (Q.complexStructure h hh (Q.projIrr p)) f p

/-- The covariant derivative is additive on smooth sections. -/
theorem cov_add (k : ℕ+) {f f' : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hf : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f)
    (hf' : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f')
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (f + f') p v = Q.cov k f p v + Q.cov k f' p v := by
  have h := ((hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt.add
    (hf'.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt).mfderiv
  simp only [cov, covDeriv, h, Pi.add_apply, mul_add]
  exact add_add_add_comm _ _ _ _

/-- The covariant derivative is homogeneous on smooth sections. -/
theorem cov_smul (k : ℕ+) {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hf : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f) (a : ℂ)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (a • f) p v = a * Q.cov k f p v := by
  have h := ((ContinuousLinearMap.mul ℝ ℂ a).hasMFDerivAt.comp p
    (hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt).mfderiv
  have h' : a • f = ContinuousLinearMap.mul ℝ ℂ a ∘ f := rfl
  simp only [cov, covDeriv, h']
  erw [h]
  change a * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p v) : ℂ) +
      ((k : ℕ) * Q.θ p v : ℝ) * Complex.I * (a * f p) = _
  exact (by intro x y z; ring : ∀ x y z : ℂ, a * x + y * (a * z) = a * (x + y * z)) _ _ _

/-- **The Verlinde bundle** `V_k` of level `k`, given by its fibres as a sub-bundle of the trivial
bundle of smooth sections: to every point `h` of Teichmüller space it assigns `H⁰(M_σ, L^k_σ)`, the
smooth sections over the irreducible locus that are holomorphic for the complex structure of `h`
and extend continuously to the whole moduli space.  These are the sections of the `k`-th power of an
ample line bundle over a normal projective variety, the moduli space with the complex structure of
`h`, restricted to the irreducible locus: `QuantumRep.SUn.QuantumModuli.exists_moduliVariety`.  For
`d = 0` they are those of the determinant line bundle over the moduli space of semistable bundles:
`QuantumRep.SUn.QuantumModuli.exists_isAnalyticLine_determinant`.

See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.1
See more: standard textbooks
Convention: genus `g ≥ 2` (p.1), so `T` is the space of marked Fuchsian representations; the bundle is read as its family of fibres `h ↦ V_k(h)` at markings `h`, inside the smooth sections over the dense irreducible locus; a holomorphic section on `M` is its restriction there, extending continuously (Riemann). -/
def verlindeFibre (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : Submodule ℂ
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) where
  carrier := {f | f ∈ Q.smoothSections k ∧ (∀ p, Q.IsHolomorphicAt h hh k f p) ∧
    HasContinuousExtension (fun p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => p.1) f}
  zero_mem' := ⟨zero_mem _, fun p v w _ => by
      change Q.cov k _ p w = Complex.I * Q.cov k _ p v
      have h := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p
      rw [show (0 : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) = (0 : ℂ) • fun _ =>
          (0 : ℂ) from (zero_smul ℂ _).symm, h, h,
        zero_mul, zero_mul, mul_zero], fun _ => 0, continuous_const, fun _ => rfl⟩
  add_mem' := by
    rintro f f' ⟨hf, hol, F, hF, hFf⟩ ⟨hf', hol', F', hF', hFf'⟩
    refine ⟨add_mem hf hf', fun p v w hvw => ?_, F + F', hF.add hF', fun p => by
      simp [hFf, hFf']⟩
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    replace hol : Q.cov k f p w = Complex.I * Q.cov k f p v := hol p v w hvw
    replace hol' : Q.cov k f' p w = Complex.I * Q.cov k f' p v := hol' p v w hvw
    rw [Q.cov_add k hf.1 hf'.1, Q.cov_add k hf.1 hf'.1, hol, hol', mul_add]
  smul_mem' := by
    rintro a f ⟨hf, hol, F, hF, hFf⟩
    refine ⟨Submodule.smul_mem _ a hf, fun p v w hvw => ?_, fun x => a * F x,
      continuous_const.mul hF, fun p => by simp [hFf]⟩
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    replace hol : Q.cov k f p w = Complex.I * Q.cov k f p v := hol p v w hvw
    rw [Q.cov_smul k hf.1, Q.cov_smul k hf.1, hol, mul_left_comm]

/-- The continuous functions on the whole circle bundle that restrict to holomorphic sections of
the `k`-th power: the sections over the whole moduli space. -/
def globalSections (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : Set (Q.Total → ℂ) :=
  continuousExtensions (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => q.1)
    (Q.verlindeFibre k h hh)

/-- The line bundle is ample for the complex structure of every point of Teichmüller space: the
holomorphic sections of every large power, over the whole moduli space, map it injectively to a
projective space.  At every point this says that the algebraic line bundle on the moduli space, a
projective variety (`QuantumRep.SUn.QuantumModuli.exists_moduliVariety`), is ample:
`QuantumRep.SUn.QuantumModuli.IsAnalyticLine.isAmple_iff_eventuallyEmbeds`.  For `d = 0` it is so
exactly if the determinant line bundle on the moduli space of semistable bundles is ample and
generates its Picard group:
`QuantumRep.SUn.QuantumModuli.eventuallyEmbeds_iff_isAmple_determinant`.  In general it is so
exactly if the algebraic line bundle is ample and generates the Picard group of the variety, a
normal one that is unique up to isomorphism:
`QuantumRep.SUn.QuantumModuli.IsAnalyticLine.eventuallyEmbeds_iff`,
`QuantumRep.SUn.QuantumModuli.exists_iso_moduliVariety`.

See more: andersen-asymptotic-faithfulness p.1
Convention: on a projective variety a line bundle is ample exactly when the sections of all large powers have no common zero and separate points, a map that separates points being finite; that `L` generates the Picard group is its curvature in `QuantumRep.SUn.QuantumModuli`. -/
def IsAmple : Prop :=
  ∀ h hh, EventuallyEmbeds Q.proj fun k => Q.globalSections k h hh

/-- A lift of a relation `R` between points of the moduli space, such as the graph of a map, to
an automorphism of the line bundle with its connection. The twists have such lifts
(`QuantumRep.SUn.QuantumModuli.nonempty_bundleLift_isTwist`).

See more: andersen-asymptotic-faithfulness p.5
Convention: `R` is the graph of a map, the action of a mapping class or the twist by a character, which is single-valued; smoothness and the connection are asked on the irreducible locus, where `M` is a manifold and the connection lives, the lift being a homeomorphism of the whole bundle. -/
structure BundleLift (R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop) where
  /-- The automorphism of the circle bundle over the whole moduli space. -/
  toHomeomorph : Q.Total ≃ₜ Q.Total
  map_smul : CommutesWithAction Circle toHomeomorph
  rel_proj : ∀ p, R (Q.proj p) (Q.proj (toHomeomorph p))
  /-- Its restriction over the irreducible locus. -/
  restrict : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} ≃
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
  restrict_apply : ∀ p, (restrict p).1 = toHomeomorph p.1
  contMDiff_restrict : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ restrict
  contMDiff_restrict_symm :
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ restrict.symm
  map_θ : PreservesForm (𝓡 (moduliDim g n + 1)) Q.θ restrict

/-- A class `m'` is the tensor product of the class `m` with the character `χ` with values in
the centre: the generators' values are multiplied by `exp(2πiχ(x)/n)`. -/
def IsTwist (χ : Fin g × Fin 2 → ZMod n) (m m' : SpecialUnitaryModuli g n d) : Prop :=
  ∃ ρ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d),
    Quotient.mk'' ρ = m ∧ Quotient.mk'' ρ' = m' ∧
      ∀ x, ρ'.1 (some x) = (specialUnitaryCentre n (χ x)).1 * ρ.1 (some x)

/-- **A one-form on Teichmüller space with values in the second-order differential operators** on
the sections of the `k`-th power of the line bundle: an operator `u(v)` on the smooth sections over
the moduli space for every tangent vector `v`, varying smoothly with `v`.  With the trivial
connection `∇̂ᵗ` of the trivial bundle of smooth sections it gives the connection
`∇̂_v = ∇̂ᵗ_v - u(v)`.

A tangent vector is given by a path of marked Fuchsian representations and a time.  The operator
`u(v)` is the same for two paths that give one path in Teichmüller space and is linear in `v`; it
maps smooth sections to smooth sections, and smooth families of them to smooth families, and it has
order at most two, as the operators `∑ ∇_X ∇_Y + ∇_Z + f` have.  Over a smooth moduli space these
sums are all the operators of this order:
`QuantumRep.SUn.QuantumModuli.isOperatorForm_iff_exists_fields`.  The operators of Hitchin's formula
have this order of themselves: `QuantumRep.SUn.QuantumModuli.HasExplicitFormula.isOperatorForm`.

See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.8
Convention: any `u(v)` as on p.6, before its equation (`IsConnectionForm`) and before the source singles out `u_G`, of the form (6), (7) (`HasExplicitFormula`); order at most two: products with three functions vanishing at a point are killed there; linear in `v`; `M` is its irreducible locus, a manifold. -/
structure IsOperatorForm (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) :
    Prop where
  mem_smoothSections : ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ), ∀ s ∈ Q.smoothSections k,
    u (c t) (markingVelocity c t) s ∈ Q.smoothSections k
  congr_marking : ∀ c c', IsSmoothMarkingCurve c → IsSmoothMarkingCurve c' →
    (∀ t, SameMarkedStructure (c t) (c' t)) → ∀ t : ℝ, ∀ s ∈ Q.smoothSections k,
      u (c' t) (markingVelocity c' t) s = u (c t) (markingVelocity c t) s
  linear_velocity : IsLinearAlong IsSmoothMarkingCurve markingVelocity (Q.smoothSections k)
    fun h v s => u h v s
  smooth_velocity : ∀ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ),
    (∀ τ, IsSmoothMarkingCurve (Γ τ)) →
    (∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) →
    ∀ s : ℝ → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ,
      (∀ τ, s τ ∈ Q.smoothSections k) →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => s q.1 q.2) →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
          u (Γ q.1 0) (markingVelocity (Γ q.1) 0) (s q.1) q.2
  order_le_two : ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ),
    HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      fun s => u (c t) (markingVelocity c t) s

/-- **The form of a connection in the Verlinde bundle**: differential operators `u(v)` on the
sections of the `k`-th power, for the tangent vectors `v` of Teichmüller space, with which
`∇̂_v = ∇̂ᵗ_v - u(v)` is a connection in the bundle.  They satisfy
`(√-1/2) J'∇¹·⁰ s + ∇⁰·¹(u(v)s) = 0` at holomorphic sections `s`, with `J'` the derivative of the
complex structure along `v`: by `QuantumRep.SUn.QuantumModuli.isConnectionForm_iff_partOneZero` the
fields below say this, with the projections of the covariant derivative.  Many families do this;
Hitchin's own is `IsHitchinOperator`.

See more: andersen-asymptotic-faithfulness p.6
Convention: any `u(v)` of (2), before the source singles out `u_G` (`HasExplicitFormula`); the coefficient is `√-1/2`, the projections being the halves; sections over `M`: those over the irreducible locus extending continuously, which `u(v)` keeps for holomorphic ones; of order two (p.8) and linear in `v`. -/
structure IsConnectionForm (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop
    extends Q.IsOperatorForm k u where
  dbar_eq : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), ∀ p, SatisfiesDeformationEquation (Q.dproj p)
      (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p))
      (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p)
  continuous_extension : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), HasContinuousExtension
      (fun p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => p.1)
      (u (c t) (markingVelocity c t) s)

/-- The operators `u` commute with the lifts to the line bundle of the tensor products by the
characters of the surface group with values in the centre of `SU(n)`: they are invariant under
the `n`-torsion points of the Jacobian, which act on `M` and on its line bundle. Every twist has
such a lift (`QuantumRep.SUn.QuantumModuli.nonempty_bundleLift_isTwist`), and it is enough to ask
this of one lift of each twist (`QuantumRep.SUn.QuantumModuli.commutesWithTwists_iff`).

See more: standard notion (equivariance under the Heisenberg group of the `n`-torsion of the Jacobian; van Geemen and de Jong, On Hitchin's connection, section 2) -/
def CommutesWithTwists (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)) : Prop :=
  ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ) (χ : Fin g × Fin 2 → ZMod n)
    (Ψ : Q.BundleLift (IsTwist χ)),
      CommutesWithPullback (Q.smoothSections k)
        (fun s => u (c t) (markingVelocity c t) s) Ψ.restrict

/-- The covariant derivative of a section of the `k`-th power along a tangent vector of the moduli
space, taken along a vector of the circle bundle above it. Along every other vector above it the
derivative of a smooth section is the same: `QuantumRep.SUn.QuantumModuli.covAlong_eq_cov`. -/
def covAlong (k : ℕ+) (s : Q.CircleBundle → ℂ) (p : Q.CircleBundle)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℂ :=
  Q.cov k s p (Function.surjInv (f := Q.dproj p) (Q.surjective_mfderiv_proj p) X)

/-- The symplectic form `ω` in Hitchin's formula: the multiple of the form of Atiyah and Bott for
which the moduli spaces `M_σ` have Ricci potentials, as `2nω` is then cohomologous to their Ricci
forms. -/
def hitchinForm (m : irreducibleModuli g n d) (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  haveI := Fact.mk Q.two_le_genus
  atiyahBottForm n d m X Y * (-4 * π)

/-- The `k`-th power of the line bundle has the **level** `κ`: its curvature is `√-1 κ ω`, for the
form `ω` in Hitchin's formula. -/
def HasLevel (k : ℕ+) (κ : ℕ) : Prop :=
  ∀ m X Y, -((k : ℕ) * Q.curvatureForm m X Y) = κ * Q.hitchinForm m X Y

/-- **Hitchin's explicit formula**: the operators `u(v)` on the sections of `L^k`, a line bundle
with the curvature `√-1 κ ω`, are `u_{G(v)}`, where

`u_G = (Δ_G - 2∇_{G∂F} + √-1 κ f_G) / 2(κ + n)`.

There are Ricci potentials `F` of the Kähler manifolds `M_σ`, and along every path `u(v)` is given
on the smooth sections by this formula, with `v[I] = G(v)ω` for `G(v) = ∑ X_r ⊗ X_r` and
`f_G = -√-1 v[F]`. Where the moduli space is a manifold, these are exactly the operators of
Hitchin's connection: `QuantumRep.SUn.QuantumModuli.isHitchinOperator_iff_hasExplicitFormula`.

See more: andersen-asymptotic-faithfulness p.7
Convention: for coprime `n`, `d` no `L` has curvature `√-1ω` and (4), as `K = L⁻²`: `L^k` has `√-1κω`, `κ = kn/gcd(n,d)` the `k` of (3). `ω = g(·,I·)` (p.5), `Ric(·,I·)` in (4). p.6 loses a 2, and `∇̂ = ∇̂ᵗ` on `T^(0,1)` (p.7): so `ω(·,Z)` and `v[F]` stand for the `(1,0)`-forms with these real parts. `L` generates `Pic` (`κ = k` if `d = 0`), and `ω` is scaled as in (4); `1+√-1I` is twice the projection to type `(0,1)`; a covector is the real part of a form of type `(1,0)`, and `v[F]` takes the `(1,0)`-vector of real part `v`. -/
def HasExplicitFormula (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  letI : MeasurableSpace (irreducibleModuli g n d) := borel _
  haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  ∃ (γ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
        (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m))
      (F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ) (κ : ℕ),
    Q.HasLevel k κ ∧ (∀ h hh, IsKahlerPotential (γ h) (Q.J h hh) Q.hitchinForm n (F h)) ∧
    ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ (R : ℕ)
        (X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
        (f : irreducibleModuli g n d → ℂ),
      (∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) ∧
      (∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
        (Q.complexStructureVariation c hc t m) fun r => X r m) ∧
      IsPotentialVariation IsSmoothMarkingCurve
        (fun c hc t => Q.complexStructure (c t) (hc.1 t)) Q.complexStructureVariation F c hc t f ∧
      ∀ s ∈ Q.smoothSections k, ∀ p, u (c t) (markingVelocity c t) s p =
        hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) (divergence (γ (c t))) Q.projIrr
          (Q.covAlong k) κ n X (Q.dFunction (F (c t))) f s p

/-- **Hitchin's connection** `∇̂_v = ∇̂ᵗ_v - u(v)` in the Verlinde bundle of level `k`, given by its
operators `u(v)`.  They are the form of a connection in the bundle, and where the moduli space `M`
is a manifold this is the connection `∇̂ᵗ_v - u_{G(v)}`, with the operators `u_G` of Hitchin's
explicit formula.  This is `QuantumRep.SUn.QuantumModuli.isHitchinOperator_iff`.  On a manifold `M`
the formula is all that is asked, since operators with it do give a connection
(`QuantumRep.SUn.QuantumModuli.isHitchinOperator_iff_hasExplicitFormula`).  Where `M` is singular
and `d = 0` these are the operators of the formula on the irreducible locus, up to maps of the
holomorphic sections: `HitchinSingular.isHitchinOperator_iff_hasFormula`.

See more: standard textbooks
See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.7
Convention: `M` is the source's, the moduli space of flat `SU(n)`-connections with its prequantum bundle; where it is singular, beyond the source, `u(v)` is any solution of (2); the coefficient is `√-1/2`, the projections being the halves; sections over `M`: those over the irreducible locus extending continuously, which `u(v)` keeps for holomorphic ones; of order two (p.8) and linear in `v`. -/
structure IsHitchinOperator (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop
    extends Q.IsConnectionForm k u where
  covDeriv_eq : HasSmoothModuli g n d → ∃ uG, Q.HasExplicitFormula k uG ∧
    ∀ c, IsSmoothMarkingCurve c → ∀ s : ℝ → Q.CircleBundle → ℂ, (∀ τ, s τ ∈ Q.smoothSections k) →
      covDerivAlong markingVelocity u c s = covDerivAlong markingVelocity uG c s

/-- The natural flat connection of `P(V_k)`, of Axelrod, Della Pietra and Witten and of Hitchin,
given by the operators `u(v)` for which `∇̂_v = ∇̂ᵗ_v - u(v)` is the connection of the Verlinde
bundle that induces it. On the sections of this bundle `u(v)` is Hitchin's `u_{G(v)}` up to a
number, for all `n` and `d`: `HitchinSingular.exists_hasFormula_add_smul`. Where the moduli space is
a manifold it is the connection that Hitchin's connection induces
(`QuantumRep.SUn.Representation.Sanity.isProjectiveHitchinConnection_iff_isHitchinOperator`).

Convention: in the source `M` is smooth and `u = u_G`; beyond, where `M` is singular, with no `F`, or `n = 1`: equation and symbol, up to scalars; flatness is Theorem 3. `L` generates `Pic`, so `L^k` has level `κ = kn/gcd(n,d)` (`k` if `d = 0`), the `k` of (3); its curvature `√-1κω` gives `ω = g(·,I·)`, and so `Ric(·,I·)` in (4); `v[F]` takes the `(1,0)`-vector of real part `v`.

* In the cases of the source `u(v)` is `u_{G(v)}`, given by Hitchin's explicit formula
  (`HasExplicitFormula`).
* Where the moduli space `M` is singular the formula has a meaning on the irreducible locus, and
  `u(v)` is a solution of Hitchin's equation at the local holomorphic sections, with the second
  order part of the formula. Among the operators that commute with the twists and keep sections over
  `M` these are those of the form `u_{G(v)} + a + ∇_Z`, with numbers `a` and derivatives `∇_Z` of
  type `(0, 1)`, which vanish on holomorphic sections:
  `HitchinSingular.isProjectiveHitchinConnection_iff_hasFormula`.

See more: andersen-asymptotic-faithfulness p.7
See more: andersen-asymptotic-faithfulness p.6
See more: andersen-asymptotic-faithfulness p.1 -/
structure IsProjectiveHitchinConnection (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop
    extends Q.IsHitchinOperator k u where
  formula : HasSmoothModuli g n d → Q.HasExplicitFormula k u
  solvesLocally : ¬ HasSmoothModuli g n d → ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k)
      fun (s : Q.CircleBundle → ℂ) (p : Q.CircleBundle) =>
      SatisfiesDeformationEquation (Q.dproj p)
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p))
        (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p)
  hasSymbol : ¬ HasSmoothModuli g n d → ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun (p : Q.CircleBundle) f X =>
        ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun (p : Q.CircleBundle) X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p)) k (Nat.gcd n d.val) X)
      fun (s : Q.CircleBundle → ℂ) => u (c t) (markingVelocity c t) s
  isTwistInvariant : ¬ HasSmoothModuli g n d → Q.CommutesWithTwists k u

/-- A covariantly constant section over Teichmüller space of the projectivised Verlinde bundle
of level `k`, given by a non-zero holomorphic section `S h` at every point `h`: proportional at two
markings of one point, and with covariant derivative `∇̂ᵗ_v S - u(v)S` for Hitchin's connection,
whose operators are `u`, proportional to itself along every path. A section of the projectivised
bundle that varies smoothly along paths is covariantly constant exactly when along every path there
is one multiple of it that is parallel and begins with it
(`QuantumRep.SUn.QuantumModuli.isCovariantConstant_iff_existsUnique_parallel`). For coprime `n` and
`d`, and for `g = n = 2` and `d = 0`, their fields of lines are those that parallel transport along
every path preserves (`FurtherNotions.FlatLines.exists_isCovariantConstant_iff`). In these cases a
covariantly constant section passes through every non-zero vector of a fibre, and its line there
determines its lines at all points (`FurtherNotions.FlatLines.exists_isCovariantConstant_apply_eq`).

See more: andersen-asymptotic-faithfulness p.17
See more: standard textbooks
Convention: both passages take covariant constant sections of `P(V_k)`, not of `V_k` (`∇̂ S = 0` has only the zero solution once the scalar curvature is non-zero): a section of `P(V_k)` is a field of lines `ℂ S(h)`, `S(h) ≠ 0` defined up to a scalar at each marking, and it is covariant constant when `∇̂S` is a multiple of `S`. -/
def IsCovariantConstant (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    (_hu : Q.IsHitchinOperator k u)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ) : Prop :=
  IsFlatLineField IsTeichmullerPoint (fun h hh => Q.verlindeFibre k h hh) SameMarkedStructure
    IsSmoothMarkingCurve (fun c t => u (c t) (markingVelocity c t)) S

/-- The translate of a family of sections by a mapping class `φ` with a lift `Ψ` to the line
bundle: at `h` it is the image under `Ψ` of the section at `φ⁻¹ • h`. It carries the fibre of the
Verlinde bundle at `φ⁻¹ • h` onto that at `h`:
`QuantumRep.SUn.QuantumModuli.translate_apply_mem_verlindeFibre_iff`. For coprime `n` and `d`, and
for `g = n = 2` and `d = 0`, the translates are an action of the mapping classes on the covariantly
constant sections of the projectivised bundle, the same for every choice of lifts:
`QuantumRep.SUn.QuantumModuli.existsUnique_mulAction_translate`.

See more: andersen-asymptotic-faithfulness p.1
See more: standard textbooks
Convention: `Γ` is read through the automorphisms of the extended surface group that fix its centre (Dehn-Nielsen-Baer, with the torsion twists), `φ` moving markings by `h ↦ h ∘ φ⁻¹`; the action on `V_k` covers that on `T` and depends on the lift `Ψ` up to a scalar; it is written on all families of sections. -/
def translate (φ : SurfaceGroupExtension.centreAut g)
    (Ψ : Q.BundleLift fun m m' => m' = φ • m)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ) :
    (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ
        :=
  translateFamily φ.1 Ψ.restrict S

/-- Through every non-zero vector of every fibre of the Verlinde bundle passes a covariantly
constant section of the projectivised bundle. -/
def HasFlatSections (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    (hu : Q.IsHitchinOperator k u) : Prop :=
  HasMembersThrough IsTeichmullerPoint (fun h hh => Q.verlindeFibre k h hh)
    (Q.IsCovariantConstant k u hu)

end QuantumModuli

/-- The mapping classes of the closed surface `S` that induce the identity of the moduli space of
flat `SU(n)`-connections on `S ∖ p` with holonomy `exp(2πid/n)` round `p`: they come, on
forgetting the puncture, from classes whose automorphism of the extended fundamental group fixes
every point of the moduli space. In terms of connections: some diffeomorphism in the class fixes `p`
and carries every such flat connection to one that is gauge equivalent to it
(`QuantumRep.SUn.mem_moduliKernel_iff_exists_isGaugeEquivalent`). For `g ≥ 2` and `n ≥ 2` only the
identity does so (`QuantumRep.SUn.moduliKernel_eq_singleton`), except for `(g, n, d) = (2, 2, 0)`,
where the hyperelliptic class does as well (`QuantumRep.SUn.moduliKernel_eq_pair`). Any one class
over a class of `S` decides whether the latter is of this kind: it acts as a push of the puncture
does (`QuantumRep.SUn.mem_moduliKernel_iff_of_forgetsTo`), for `d = 0` trivially
(`QuantumRep.SUn.mem_moduliKernel_zero_iff`).

See more: andersen-asymptotic-faithfulness p.17
Convention: `Γ` acts on `M` through its classes fixing `p` (p.5), whose pushes act as `n`-torsion translations, trivial for `d = 0`: a class of `S` induces the identity when some class over it does, which is to say that any class over it acts as a push does. -/
def moduliKernel {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S}
    {q : ({p}ᶜ : Set S)} (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (n : ℕ) (d : ZMod n) : Set (Surface.Mod Sg.orientation (∅ : Set S)) :=
  imagesOf (fun φ φ₀ => ForgetsTo φ φ₀) fun φ =>
    ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α ∧ ∀ x : SpecialUnitaryModuli g n d, α • x = x

end QuantumRep.SUn

end
