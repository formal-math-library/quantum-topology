import Canon.AlgebraicGeometry.Prestack.Placid
import Canon.CategoryTheory.Monoidal.SquareRoot
import Canon.Lemmas.ComplementaryLemmas.Opers.FormalCoordinates
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The double cover of the formal coordinates given by a square root of the differentials

For a square root `L` of the module of differentials of an affine curve `Spec B`, a point of the
double cover `X₂^` of the scheme `X^` of formal coordinates is a formal coordinate `α` with an
isomorphism of `α^* L` with the square root `R⟦t⟧ (dt)^{1/2}` of the differentials of the disc.

## Main definitions

* `ComplementaryLemmas.formPullback`: the inverse image of a differential form along a formal coordinate.
* `AlgebraicGeometry.CoordinateCover`: the points of `X₂^`, with the action of `Aut₂ O`.
* `AlgebraicGeometry.CoordinateLoopAction.doubleCover`: the fibre product `M₂^` of `M^` and `X₂^`,
  with the action of `Aut₂ O ⋉ G(R((t)))`.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped LaurentSeries PowerSeries TensorProduct KaehlerDifferential

universe u v

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The inverse image of a form `ω` along a map `α^* : B → R⟦t⟧`, as the series `f` with
`α^* ω = f dt`: it sends `a db` to `α^*(a)` times the derivative of `α^*(b)`. -/
def formPullback (α : B →ₐ[k] R⟦X⟧) : Ω[B⁄k] →+ R⟦X⟧ :=
  letI := Module.compHom R⟦X⟧ (α : B →+* R⟦X⟧)
  haveI : IsScalarTower k B R⟦X⟧ := ⟨fun c b f => by
    change α (c • b) * f = c • (α b * f)
    rw [map_smul, smul_mul_assoc]⟩
  (Derivation.mk' (R := k) (A := B) (M := R⟦X⟧)
    (((PowerSeries.derivative R).toLinearMap.restrictScalars k).comp α.toLinearMap) fun a b => by
      change PowerSeries.derivative R (α (a * b)) =
        α a * PowerSeries.derivative R (α b) + α b * PowerSeries.derivative R (α a)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]).liftKaehlerDifferential

theorem formPullback_D (α : B →ₐ[k] R⟦X⟧) (b : B) :
    formPullback α (KaehlerDifferential.D k B b) = PowerSeries.derivative R (α b) := by
  let := Module.compHom R⟦X⟧ (α : B →+* R⟦X⟧)
  have : IsScalarTower k B R⟦X⟧ := ⟨fun c b f => by
    change α (c • b) * f = c • (α b * f)
    rw [map_smul, smul_mul_assoc]⟩
  exact Derivation.liftKaehlerDifferential_comp_D _ b

theorem formPullback_smul (α : B →ₐ[k] R⟦X⟧) (b : B) (ω : Ω[B⁄k]) :
    formPullback α (b • ω) = α b * formPullback α ω := by
  let := Module.compHom R⟦X⟧ (α : B →+* R⟦X⟧)
  have : IsScalarTower k B R⟦X⟧ := ⟨fun c b f => by
    change α (c • b) * f = c • (α b * f)
    rw [map_smul, smul_mul_assoc]⟩
  exact map_smul (Derivation.liftKaehlerDifferential _) b ω

/-- An automorphism of `R⟦t⟧` acts on formal coordinates by composition. -/
theorem coordAutSMul_toCoordAut (φ : PowerSeries.contAut R) (α : formalCoordinates k B R) (b : B) :
    (coordAutSMul k B R (PowerSeries.toCoordAut R φ) α).1 b =
      (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (α.1 b) :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) <|
    (ofPowerSeries_coordAutSMul _ α b).trans (IsLocalization.lift_eq _ (α.1 b))

/-- **The chain rule** for the inverse image of a form along `φ ∘ α^*`. -/
theorem formPullback_coordAutSMul (φ : PowerSeries.contAut R) (α : formalCoordinates k B R)
    (ω : Ω[B⁄k]) : formPullback (coordAutSMul k B R (PowerSeries.toCoordAut R φ) α).1 ω =
      PowerSeries.derivative R ((φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) PowerSeries.X) *
        (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (formPullback α.1 ω) := by
  obtain ⟨⟨hφ, eφ⟩, -⟩ : PowerSeries.IsSubstAut R φ.1 ∧ _ := φ.2
  have h : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) :=
    KaehlerDifferential.span_range_derivation k B ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    rw [formPullback_D, formPullback_D, coordAutSMul_toCoordAut, eφ (α.1 b),
      PowerSeries.derivative_subst hφ, ← eφ, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy]
  | smul b x _ hx =>
    rw [formPullback_smul, formPullback_smul, coordAutSMul_toCoordAut, hx, map_mul]
    ring

variable (R) in
/-- The projection `Aut₂ O(R) → Aut O(R)`. -/
def halfFormAutProj : PowerSeries.halfFormAut R →* LaurentSeries.coordAut R :=
  (PowerSeries.toCoordAut R).comp
    (SemidirectProduct.rightHom.comp (PowerSeries.halfFormAut R).subtype)

end ComplementaryLemmas

namespace AlgebraicGeometry

open ComplementaryLemmas

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]
  (L : SquareRoot (ModuleCat.of B Ω[B⁄k])) (R : Type u) [CommRing R] [Algebra k R]

/-- The `R`-points of the double cover `X₂^` of the formal coordinates given by a square root `L` of
the differentials: a formal coordinate `α` with an isomorphism of square roots from `α^* L` to
`R⟦t⟧ (dt)^{1/2}`. The isomorphism is written as the map `l ↦ f` with `α^* l ↦ f (dt)^{1/2}`: it is
linear over `α^*`, and its square is the inverse image of differential forms.

As for `formalCoordinates`, the curve is an affine chart `Spec B`, and is smooth of dimension one in
the source. Over a domain `R` in which `2 ≠ 0` there are two points over a formal coordinate or none:
on the affine line there is none when the derivative of the parameter has no square root in `R⟦t⟧`.
See more: beilinson-drinfeld-hitchin, §4.3.16, unnumbered.
Catalogue: rt-con-m2-2-sheeted-covering-m-g-son-aut2-o-son-action. -/
@[ext]
structure CoordinateCover where
  /-- The formal coordinate `α`. -/
  coord : formalCoordinates k B R
  /-- The map from `L` to `R⟦t⟧`. -/
  root : L.root →+ R⟦X⟧
  root_smul : ∀ (b : B) (l : L.root), root (b • l) = coord.1 b * root l
  root_mul_root : ∀ l l' : L.root,
    root l * root l' = formPullback coord.1 (L.iso.hom (l ⊗ₜ[B] l'))

variable {L R}

/-- `Aut₂ O` acts on `X₂^` by transport of structure: `(u, φ)` composes the formal coordinate with
`φ` and sends `f (dt)^{1/2}` to `φ(f) u (dt)^{1/2}`. -/
instance : MulAction (PowerSeries.halfFormAut R) (CoordinateCover L R) where
  smul σ x :=
    { coord := coordAutSMul k B R (halfFormAutProj R σ) x.coord
      root := (AddMonoidHom.mulLeft (σ.1.left : R⟦X⟧)).comp
        (((σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) : R⟦X⟧ →+ R⟦X⟧).comp x.root)
      root_smul := fun b l => by
        change (σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root (b • l)) =
          (coordAutSMul k B R (PowerSeries.toCoordAut R σ.1.right) x.coord).1 b *
            ((σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l))
        rw [x.root_smul, map_mul, coordAutSMul_toCoordAut, mul_left_comm]
      root_mul_root := fun l l' => by
        have h : (σ.1.left : R⟦X⟧) ^ 2 = _ := σ.2
        change (σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l) *
          ((σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l')) =
          formPullback (coordAutSMul k B R (PowerSeries.toCoordAut R σ.1.right) x.coord).1 _
        rw [formPullback_coordAutSMul, ← x.root_mul_root, map_mul, ← h]
        ring }
  one_smul x := CoordinateCover.ext
    ((congrArg (coordAutSMul k B R · x.coord) (map_one _)).trans (coordAutSMul_one _))
    (AddMonoidHom.ext fun _ => one_mul _)
  mul_smul σ τ x := CoordinateCover.ext
    ((congrArg (coordAutSMul k B R · x.coord) (map_mul _ _ _)).trans (coordAutSMul_mul _ _ _))
    (AddMonoidHom.ext fun l => by
      change ((σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (τ.1.left : R⟦X⟧)) *
        (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) ((τ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l)) =
        (σ.1.left : R⟦X⟧) * (σ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧)
          ((τ.1.left : R⟦X⟧) * (τ.1.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) (x.root l))
      rw [map_mul, mul_assoc])

namespace CoordinateLoopAction

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- An element `(g, φ)` of `Aut O(R) ⋉ G(R((t)))` composes the formal coordinate with `φ`. -/
theorem coord_smul_eq (A : CoordinateLoopAction.{u, v} k B H R)
    (s : LoopGroup k H R ⋊[loopAut k H R] LaurentSeries.coordAut R) (m : A.M) :
    A.coord (s • m) = coordAutSMul k B R s.right (A.coord m) := by
  refine Subtype.ext <| AlgHom.ext fun b => HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right s]
  rw [mul_smul (SemidirectProduct.inl s.left : LoopGroup k H R ⋊[loopAut k H R] _)
    (SemidirectProduct.inr s.right) m, A.coord_inl, A.coord_inr, ofPowerSeries_coordAutSMul]

/-- The fibre product `M₂^` of `M^` and `X₂^` over `X^`.
See more: beilinson-drinfeld-hitchin, §4.3.16, unnumbered.
Catalogue: rt-con-m2-2-sheeted-covering-m-g-son-aut2-o-son-action. -/
def doubleCover (A : CoordinateLoopAction.{u, v} k B H R)
    (L : SquareRoot (ModuleCat.of B Ω[B⁄k])) : Type (max u v) :=
  {q : A.M × CoordinateCover L R // A.coord q.1 = q.2.coord}

/-- `Aut₂ O(R) ⋉ G(R((t)))` acts on `M₂^` through its quotients `Aut O(R) ⋉ G(R((t)))` and
`Aut₂ O(R)`, which act on `M^` and `X₂^`.
See more: beilinson-drinfeld-hitchin, §4.3.16, unnumbered.
Catalogue: rt-con-m2-2-sheeted-covering-m-g-son-aut2-o-son-action. -/
instance doubleCoverMulAction (A : CoordinateLoopAction.{u, v} k B H R)
    (L : SquareRoot (ModuleCat.of B Ω[B⁄k])) :
    MulAction
      (LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)] PowerSeries.halfFormAut R)
      (A.doubleCover L) :=
  let f : LoopGroup k H R ⋊[(loopAut k H R).comp (halfFormAutProj R)] PowerSeries.halfFormAut R →*
      LoopGroup k H R ⋊[loopAut k H R] _ :=
    SemidirectProduct.map (MonoidHom.id _) (halfFormAutProj R) fun _ => MonoidHom.ext fun _ => rfl
  { smul := fun s q => ⟨(f s • q.1.1, s.right • q.1.2),
      (A.coord_smul_eq _ _).trans (congrArg (coordAutSMul k B R _) q.2)⟩
    one_smul := fun q => Subtype.ext <| Prod.ext
      (by change f 1 • q.1.1 = q.1.1; rw [map_one, one_smul])
      (by change (1 : PowerSeries.halfFormAut R) • q.1.2 = q.1.2; rw [one_smul])
    mul_smul := fun s s' q => Subtype.ext <| Prod.ext
      (by change f (s * s') • q.1.1 = f s • f s' • q.1.1; rw [map_mul, mul_smul])
      (mul_smul s.right s'.right q.1.2) }

end CoordinateLoopAction

end AlgebraicGeometry
