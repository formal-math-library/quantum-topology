/-
The bundle of vacua of `sl(N)` over marked Fuchsian curves and its projective connection.
-/
import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.QuantumRep.SUn.Teichmuller

/-!
# Vacua over the marked Fuchsian curves

A homomorphism `h` of the surface group to `SL(2, ℝ)` with discrete cocompact image gives the
curve `ℍ / h(π)`, with the image of `i` as a point and `z - i` as a coordinate at it. The vacua
of `sl(N)` at level `K` with the weight `0` there are linear forms on the basic module of that
level. When the homomorphism moves, a vector field on `ℍ` without poles off the orbit of `i` that
differentiates the deck transformations says how the curve moves, and its expansion at `i` acts
on the module by the construction of Sugawara: this is the connection of Tsuchiya, Ueno and
Yamada on the projectivised vacua.

## Main definitions

* `QuantumRep.SUn.vacua`: the vacua of the curve of a homomorphism.
* `QuantumRep.SUn.IsWZWHorizontal`: the curves of vacua flat for the projective connection.
-/

noncomputable section

open scoped TensorProduct MatrixGroups
open CFT FlatConnection LieAlgebra QuantumGroup UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumRep.SUn

variable {g N : ℕ} (hN : 2 ≤ N) (K : ℕ)

/-- The weight zero, as a weight of level `K`. -/
def vacuumWeight : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K} :=
  ⟨0, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun _ => le_rfl, by simp⟩⟩

/-- The module at the marked point: the integrable one of weight zero. -/
abbrev vacuumModule : Type :=
  slModule hN (vacuumWeight hN K)

/-- The action of the affine Lie algebra on the module at the marked point. -/
abbrev vacuumRep : AffineLaurent.LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N)
    (K : ℂ) (vacuumModule hN K) :=
  slRep hN (vacuumWeight hN K)

/-- The orbit of `i` under a homomorphism, the inverse image of the marked point. -/
def markedOrbit (h : SurfaceGroupExtension g →* SL(2, ℝ)) : Set ℂ :=
  Set.range fun y => ((h y • UpperHalfPlane.I : ℍ) : ℂ)

/-- A function on `ℂ` which is holomorphic on the upper half-plane off the orbit of `i`. -/
def IsHolomorphicOffOrbit (h : SurfaceGroupExtension g →* SL(2, ℝ)) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f ({z | 0 < z.im} \ markedOrbit h)

/-- A function regular off the marked point of `ℍ / h(π)`, read on `ℍ`: holomorphic off the orbit
of `i` and invariant under the generators. -/
def IsRegularOffOrbit (h : SurfaceGroupExtension g →* SL(2, ℝ)) (f : ℂ → ℂ) : Prop :=
  IsHolomorphicOffOrbit h f ∧
    ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
      f ((markedGenerator h x • z : ℍ) : ℂ) = f z

/-- The span of the images of `f ⊗ x`, for `x` in `sl(N)` and `f` regular off the marked point,
acting through the expansions of `f` in the coordinate `z - i`. -/
def vacuumRelations (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    Submodule ℂ (vacuumModule hN K) :=
  Submodule.span ℂ
    {w | ∃ (x : SpecialLinear.sl (Fin N) ℂ) (f : ℂ → ℂ) (c : LaurentSeries ℂ)
        (u : vacuumModule hN K), IsRegularOffOrbit h f ∧
      c.IsExpansionAtZero (fun s => f (Complex.I + s)) ∧
      w = (vacuumRep hN K).toLieHom (AffineLaurent.loop _ _ (c ⊗ₜ x)) u}

/-- The linear forms which vanish on the images of the functions regular off the point. -/
def vacuaFibre (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    Submodule ℂ (Module.Dual ℂ (vacuumModule hN K)) :=
  (vacuumRelations hN K h).dualAnnihilator

/-- **The vacua of the curve `ℍ / h(π)`** for `sl(N)` at level `K`, with one point, the image of
`i`, with the coordinate `z - i` and the weight `0`: the space of the linear forms on the
integrable module of that weight which vanish on the images of the `sl(N)`-valued functions
regular off the point.

See more: andersen-asymptotic-faithfulness p.3
See more: andersen-ueno-rt-from-cft p.22
Convention: the curve is given by `h`, which has discrete cocompact image in the source's setting, and a function on it by its pull back to `ℍ`; by propagation of vacua the point and the coordinate do not matter; any homomorphism `h` is allowed. -/
def vacua (h : SurfaceGroupExtension g →* SL(2, ℝ)) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (vacuaFibre hN K h)

/-- A vacuum as a linear form on the module at the marked point. -/
def vacuaForm (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    vacua hN K h →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K) :=
  (vacuaFibre hN K h).subtype

/-- A basis of `sl(N)`, on which the operators of Sugawara do not depend. -/
def slBasis (N : ℕ) : Module.Basis (Fin (Module.finrank ℂ (SpecialLinear.sl (Fin N) ℂ))) ℂ
    (SpecialLinear.sl (Fin N) ℂ) :=
  Module.finBasis ℂ _

/-- Sugawara's `L n` on the module at the marked point, for the trace form, whose dual Coxeter
number is `N`. -/
def vacuumSugawara (n : ℤ) : Module.End ℂ (vacuumModule hN K) :=
  haveI : NeZero N := ⟨by omega⟩
  (AffineLaurent.currents (vacuumRep hN K) (isSmoothModule_slRep hN _)).sugawara
    SpecialLinear.traceForm_nondegenerate (slBasis N) (slTraceForm_isSymm N) (N : ℂ) n

/-- Each vector is killed by the `L n` of high index. -/
theorem exists_vacuumSugawara_apply_eq_zero (u : vacuumModule hN K) :
    ∃ m : ℤ, ∀ n, m < n → vacuumSugawara hN K n u = 0 :=
  haveI : NeZero N := ⟨by omega⟩
  (AffineLaurent.currents (vacuumRep hN K)
    (isSmoothModule_slRep hN _)).exists_sugawara_apply_eq_zero _ _ _ u

/-- The operator by which the Laurent vector field `ℓ(s) d/ds` acts: `-∑ aₖ L (k - 1)` for
`ℓ = ∑ aₖ sᵏ`, so that its bracket with the loop `f ⊗ x` is `ℓ f' ⊗ x`. -/
def vectorFieldOperator (ℓ : LaurentSeries ℂ) : Module.End ℂ (vacuumModule hN K) :=
  -LaurentSeries.seriesOperator (exists_vacuumSugawara_apply_eq_zero hN K)
    (HahnSeries.single (-1) 1 * ℓ)

/-- The vector field `v` says how the curves of `c` move at time `t`: it is holomorphic off the
orbit of `i`, and at the points off the orbit it differentiates the deck transformations,
`v (γ z) = ∂ₜ γ z + γ' z * v z`. -/
def IsVectorFieldLift (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (t : ℝ) (v : ℂ → ℂ) :
    Prop :=
  IsHolomorphicOffOrbit (c t) v ∧
    ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit (c t) →
      HasDerivAt (fun τ => ((markedGenerator (c τ) x • z : ℍ) : ℂ))
        (v ((markedGenerator (c t) x • z : ℍ) : ℂ) -
          v z / automorphyFactor (markedGenerator (c t) x) z ^ 2) t

/-- The values of `Φ` are non-zero vectors in the fibres over the path `c`. -/
def IsInFibres {α V : Type*} [AddCommGroup V] [Module ℂ V] (fibre : α → Submodule ℂ V)
    (c : ℝ → α) (Φ : ℝ → V) : Prop :=
  ∀ t, Φ t ∈ fibre (c t) ∧ Φ t ≠ 0

/-- **The projective connection of Tsuchiya, Ueno and Yamada**, the WZW connection, by its
horizontal curves: along a path `c` of curves the vacua `Φ t` are non-zero and, at every time, some
meromorphic vector field moves the curves and, for every such field `v`, with expansion `ℓ` at
`i`, the derivative of `Φ` is the composite with the operator `-∑ aₖ L (k - 1)` of `ℓ = ∑ aₖ sᵏ`,
up to a multiple of `Φ t`.

See more: andersen-asymptotic-faithfulness p.3
See more: andersen-ueno-rt-from-cft p.22
Convention: a connection of the projectivised bundle is given by its horizontal curves, read as curves of non-zero vectors up to the scalar term; the coordinate `z - i` is carried along, so that a moving point is a case of a moving curve; the condition is asked of every `v`, so that none is chosen. -/
def IsWZWHorizontal (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) : Prop :=
  IsInFibres (vacuaFibre hN K) c Φ ∧ ∀ t,
    (∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v ∧
      ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) ∧
    ∀ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v →
      ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) →
        ∃ a : ℂ, ∀ u, HasDerivAt (fun τ => Φ τ u)
          (Φ t (vectorFieldOperator hN K ℓ u) + a * Φ t u) t

end QuantumRep.SUn

end
