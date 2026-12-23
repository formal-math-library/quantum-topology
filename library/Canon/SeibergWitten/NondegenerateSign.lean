/-
The rolled-up operator, non-degenerate Seiberg-Witten monopoles and the sign of a configuration.
-/
import Canon.SeibergWitten.Linearization

/-!
# The rolled-up operator, non-degenerate monopoles and the sign of a configuration

On a three-manifold `M` with a frame `e` and a nowhere vanishing vector field `u`, every
configuration `(ψ, A)` has its rolled-up operator `T_(ψ,A)`.  It is assembled here from three
blocks: the derivative `L_(ψ,A)` of the Seiberg-Witten map, the derivative `G_(ψ,A)` of the
gauge orbit map at the identity, and the formal adjoint `G^*_(ψ,A)`; the rows of the block
matrix are `(L, G)` and `(G^*, 0)`.  An irreducible monopole is non-degenerate when this
operator is invertible.  Every configuration, monopole or not, has a sign, the orientation
transport along the path of operators `T_(tψ,A)`, `0 ≤ t ≤ 1`.  The Seiberg-Witten count is
the sum of the signs of the non-degenerate irreducible monopoles.

The operator so assembled is the operator `SeibergWitten.linearization` of the library, and the
second and third notions are `SeibergWitten.IsNondegenerate` and `SeibergWitten.monopoleSign`
(see the tests).

## Main definitions

* `SeibergWitten.derivativeBlock`, `SeibergWitten.gaugeBlock`,
  `SeibergWitten.gaugeAdjointBlock`: the blocks `L_(ψ,A)`, `G_(ψ,A)`, `G^*_(ψ,A)` at a point.
* `SeibergWitten.rolledUpAt`, `SeibergWitten.rolledUp`: the block matrix at a point, and the
  operator `T_(ψ,A)` from `L²_1` to classes of functions.
* `SeibergWitten.rolledUpPath he u c`: the path of operators `T_(tψ,A)` of `c = (ψ, A)`.
* `SeibergWitten.operatorNondegeneracySign he u η`: the three notions together, the rolled-up
  operator of a configuration, the property of being a non-degenerate irreducible monopole for
  the perturbation `i η`, and the sign of a configuration.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The block `L_(ψ,A)` at the point `x`: the derivative of the Seiberg-Witten map
`(ψ, A) ↦ (D_A ψ, (1/2) q(ψ) - ∗(F_A + i η))` at the configuration with spinor value `ψ` and
gauge field `A₀ + i a`.  The argument `K = ((φ, b), (dφ, db))` is the first-order jet at `x` of
a spinor `φ` and of a real one-form `b`, standing for the imaginary valued `i b`: their values
and their derivatives along the frame, `(K.2 i).2 j` being the derivative along `e i` of the
component `b j`.  The value is the pair of the spinor `D_A φ + (1/2) c(i b) ψ` and of the
components in the frame of the one-form `(q(ψ, φ) - ∗d(i b)) / i`, where
`(∗d b) (e k) = (d b) (e (k+1), e (k+2))`, indices modulo three.  The complex scalars act on
spinors through the direction of `u`, which is `0` where `u` vanishes. -/
def derivativeBlock (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) where
  toFun K :=
    (dirac he u x a K.1.1 (fun i => (K.2 i).1)
        + (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford K.1.2 ψ),
      fun k => (quadraticPolar (direction he u x) ψ K.1.1 (Pi.single k 1)).im
        - ((K.2 (k + 1)).2 (k + 2) - (K.2 (k + 2)).2 (k + 1)
          - ∑ m, structureFunction he (k + 1) (k + 2) m x * K.1.2 m))
  map_add' K K' := by
    have hd : ∀ (φ φ' : ℍ[ℝ]) (dφ dφ' : Fin 3 → ℍ[ℝ]),
        dirac he u x a (φ + φ') (fun i => dφ i + dφ' i) =
          dirac he u x a φ dφ + dirac he u x a φ' dφ' := dirac_add he u x a
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hd, clifford_add_left,
        spinorSMul_add, smul_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, quadraticPolar_eq,
        spinorInner_add_right, mul_add, Finset.sum_add_distrib, Complex.add_im,
        Complex.ofReal_add, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
        Complex.neg_re, Complex.I_re, Complex.I_im, Complex.mul_re]
      ring
  map_smul' c K := by
    have hd : ∀ (φ : ℍ[ℝ]) (dφ : Fin 3 → ℍ[ℝ]),
        dirac he u x a (c • φ) (fun i => c • dφ i) = c • dirac he u x a φ dφ :=
      dirac_smul he u x a c
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hd, clifford_smul_left,
        spinorSMul_smul, smul_add, smul_comm c, RingHom.id_apply]
    · have hs : ∀ m, structureFunction he (k + 1) (k + 2) m x * (c * K.1.2 m) =
          c * (structureFunction he (k + 1) (k + 2) m x * K.1.2 m) := fun m => by ring
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, quadraticPolar_eq,
        spinorInner_smul_right, smul_eq_mul, RingHom.id_apply, hs, ← Finset.mul_sum,
        Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im, Complex.neg_re,
        Complex.I_re, Complex.I_im, Complex.mul_re]
      ring

/-- The block `G_(ψ,A)` at the point `x`: the derivative at the identity of the gauge orbit map
`γ ↦ γ · (ψ, A) = (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, for the spinor value `ψ`.  The argument
`F = (f, df)` is the first-order jet at `x` of a real function `f`, standing for the imaginary
valued `i f`: its value and its derivatives along the frame.  The value is the pair of the
spinor `-(i f) ψ` and of the components in the frame of the one-form `2 d(i f) / i`. -/
def gaugeBlock (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ : ℍ[ℝ]) : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) where
  toFun F := (-(F.1 • spinorSMul (direction he u x) Complex.I ψ), fun k => 2 * F.2 k)
  map_add' F F' := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [Prod.fst_add, add_smul, neg_add]
    · simp only [Prod.snd_add, Pi.add_apply, mul_add]
  map_smul' c F := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [Prod.smul_fst, smul_eq_mul, mul_smul, smul_neg, RingHom.id_apply]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

/-- The block `G^*_(ψ,A)` at the point `x`: the formal adjoint of `G_(ψ,A)` for the `L²` scalar
products of the volume of the frame, for the spinor value `ψ`.  The argument
`K = ((φ, b), (dφ, db))` is the first-order jet at `x` of a spinor and of a real one-form, as
for `SeibergWitten.derivativeBlock`.  The value is the function `(2 d^*(i b) - i Im ⟨φ, ψ⟩) / i`,
where `d^* b = -∑ i, (e i (b i) + (div e i) b i)` is the formal adjoint of the exterior
derivative of functions. -/
def gaugeAdjointBlock (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (ψ : ℍ[ℝ]) :
    ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →ₗ[ℝ] ℝ where
  toFun K := -2 * ∑ i, ((K.2 i).2 i + frameDivergence he i x * K.1.2 i)
    - (spinorInner (direction he u x) K.1.1 ψ).im
  map_add' K K' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, spinorInner_add_left, mul_add,
      Finset.sum_add_distrib, Complex.add_im]
    ring
  map_smul' c K := by
    have hs : ∀ i, c * (K.2 i).2 i + frameDivergence he i x * (c * K.1.2 i) =
        c * ((K.2 i).2 i + frameDivergence he i x * K.1.2 i) := fun i => by ring
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, spinorInner_smul_left, smul_eq_mul,
      RingHom.id_apply, hs, ← Finset.mul_sum, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re]
    ring

/-- The first-order jet of a triple `(φ, b, f)` of a spinor, a one-form and a function, as the
pair of the jet of `(φ, b)` and of the jet of `f`. -/
def jetSplit :
    ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →ₗ[ℝ]
      ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) × (ℝ × (Fin 3 → ℝ)) where
  toFun J := (((J.1.1, J.1.2.1), fun i => ((J.2 i).1, (J.2 i).2.1)),
    (J.1.2.2, fun i => (J.2 i).2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rolled-up operator `T_(ψ,A)` at the point `x`, for the spinor value `ψ` and the gauge
field `A₀ + i a`: the block matrix with first row `(L_(ψ,A), G_(ψ,A))` and second row
`(G^*_(ψ,A), 0)`, applied to the first-order jet `J = ((φ, b, f), (dφ, db, df))` of a triple of a
spinor, a real one-form and a real function.  So
`T (φ, i b, i f) = (L (φ, i b) + G (i f), G^* (φ, i b))`, a triple of the same kind. -/
def rolledUpAt (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →ₗ[ℝ]
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (LinearEquiv.prodAssoc ℝ ℍ[ℝ] (Fin 3 → ℝ) ℝ).toLinearMap ∘ₗ
    (((derivativeBlock he u x ψ a).coprod (gaugeBlock he u x ψ)).prod
      ((gaugeAdjointBlock he u x ψ).coprod 0)) ∘ₗ jetSplit

/-- The rolled-up operator `T_(ψ,A)` of the configuration with spinor `ψ : M → ℍ[ℝ]` and gauge
field `A₀ + i a`, `a : M → Fin 3 → ℝ`, as a linear map from the Sobolev space `L²_1` of triples
`(φ, b, f)` of a spinor, a real one-form and a real function to classes of such triples modulo
equality almost everywhere for the volume of the frame: it applies the block matrix
`SeibergWitten.rolledUpAt` to the triple and its weak derivatives along the frame. -/
def rolledUp (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) :
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →ₗ[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  (germOperator (frameVolume e) fun x => rolledUpAt he u x (ψ x) (a x)).comp
    (frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he).subtype

/-- The path of operators of the configuration `c = (ψ, A)`: at the real parameter `t`, the
operator `T_(tψ,A)` in the space of classes of triples, with domain the classes of functions of
class `L²_1`, that is, the operator whose graph is the set of pairs of the class of an element
of `L²_1` and of its image under `SeibergWitten.rolledUp`.  It is attached to the straight line
of configurations through `(0, A)` at `t = 0` and `(ψ, A)` at `t = 1`. -/
def rolledUpPath (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) (t : ℝ) :
    (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ.[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  (LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
    (rolledUp he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)))).toLinearPMap

open Classical in
/-- The rolled-up operator, non-degeneracy and the sign of the configurations `(ψ, A)`, as a
triple.

The first component sends `c = (ψ, A)`, `A = A₀ + i a`, to its rolled-up operator `T_(ψ,A)`
(`SeibergWitten.rolledUp`), the block matrix with the blocks `L_(ψ,A)`, `G_(ψ,A)` in the first
row and `G^*_(ψ,A)`, `0` in the second.  On the triple `(φ, i b, i f)` of a spinor, an imaginary
one-form and an imaginary function, given by `(φ, b, f)` with `b` and `f` real, its value is
`(L (φ, i b) + G (i f), G^* (φ, i b))`, where
`L (φ, i b) = (D_A φ + (1/2) c(i b) ψ, q(ψ, φ) - ∗d(i b))` is the derivative of the
Seiberg-Witten map `(ψ, A) ↦ (D_A ψ, (1/2) q(ψ) - ∗(F_A + i η))`,
`G (i f) = (-(i f) ψ, 2 d(i f))` is the derivative at the identity of the gauge orbit map
`γ ↦ (γ⁻¹ ψ, A + 2 γ⁻¹ dγ)`, and `G^* (φ, i b) = 2 d^*(i b) - i Im ⟨φ, ψ⟩` is the formal adjoint
of `G`; the one-form and the function of the value are divided by `i`.  It is a linear map from
the Sobolev space `L²_1` of triples to classes of triples modulo equality almost everywhere.

The second is the property of `c` to be a non-degenerate irreducible monopole for `i η`: a
monopole for `i η` (`SeibergWitten.IsMonopole`), irreducible (`SeibergWitten.IsIrreducible`),
with `T_(ψ,A)` invertible from `L²_1` to `L²`, that is, injective on `L²_1` with range the space
of all square integrable classes.

The third is the sign `ε (ψ, A)`, a function on all configurations with values `1` and `-1`:
the orientation transport along the path `T_(tψ,A)`, `0 ≤ t ≤ 1`
(`SeibergWitten.rolledUpPath`).  Bohn's orientation transport (Definition (C, 2.2)) is taken in
the form of his Theorem (C, 2.5): `(-1) ^ SF` for the spectral flow `SF` of the path
(`SpectralFlow.IsSpectralFlow`, Definition (C, 1.9)), where an eigenvalue zero at an end counts
as non-negative.  It is `-1` by default where the path has no spectral flow, or `M` is not
compact, or `u` is not smooth without zeros.

See more: bohn-intro-sw-3-manifolds p.23
See more: bohn-intro-sw-3-manifolds p.51
See more: bohn-intro-sw-3-manifolds p.55
Convention: frame model, `e` orthonormal, spin-c structure of `u`; imaginary forms as `i` times real ones; `T` on `L²_1`, non-degenerate: bijective onto `L²`; `ε = (-1)^SF` (Bohn, Theorem (C, 2.5)); default `-1` outside the source's setting: `M` not compact, `u` not smooth or with a zero, or no spectral flow. -/
def operatorNondegeneracySign (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (Configuration he → ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →ₗ[ℝ]
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ×
      (Configuration he → Prop) × (Configuration he → ℤ) :=
  (fun c => rolledUp he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2),
    fun c => IsMonopole he u η c ∧ IsIrreducible he u c ∧
      Function.Injective (rolledUp he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) ∧
      LinearMap.range (rolledUp he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) =
        squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
    fun c => if CompactSpace M ∧
        (ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) ∧
        ∃ n : ℤ, SpectralFlow.IsSpectralFlow (rolledUpPath he u c) 0 1 n ∧ Even n then 1
      else -1)

end SeibergWitten
