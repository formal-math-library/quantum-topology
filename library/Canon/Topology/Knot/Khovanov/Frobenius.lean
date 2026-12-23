import Canon.Topology.Knot.Khovanov.GradedRing
import Canon.RingTheory.Frobenius.Basic
import Canon.AlgebraicTopology.TQFT.TwoDim.Classification
import Canon.AlgebraicTopology.TQFT.Spin


noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold
open scoped TensorProduct

universe u v

namespace Khovanov

variable (R : Type v) [CommRing R]

/-- The counit of Khovanov's algebra over a ground ring with a chosen element `c`: it sends `1` to
`-c` and `X = ε` to `1`.

Convention: `c` is any element of any commutative ring; the source's is the variable of `ℤ[c]`, and `c = 0` gives back the counit of `R[X]/(X²)` over a field. -/
def deformedCounit (c : R) : DualNumber R →ₗ[R] R :=
  counit R - c • (TrivSqZeroExt.fstHom R R R).toLinearMap

/-- The comultiplication of Khovanov's algebra over a ground ring with a chosen element `c`:
`a ↦ (X ⊗ 1 + 1 ⊗ X + c X ⊗ X) a`.

Convention: `c` is any element of any commutative ring; the source's is the variable of `ℤ[c]`, of degree 2, and `c = 0` gives back `comul`. -/
def deformedComul (c : R) : DualNumber R →ₗ[R] DualNumber R ⊗[R] DualNumber R :=
  comul R + (TrivSqZeroExt.fstHom R R R).toLinearMap.smulRight
    (c • (DualNumber.eps ⊗ₜ[R] (DualNumber.eps : DualNumber R)))

/-- The grading of Khovanov's algebra `A = R[X]/(X²)` over the graded ring `R = ℤ[c]`, `deg c = 2`:
`1` has degree `1` and `X` has degree `-1`.

Convention: the ground ring is `GroundRing = ℤ[c]` as in the source, so each graded piece is an abelian group: `a + bX` has degree `j` when `a` has degree `j - 1` and `b` has degree `j + 1` in `ℤ[c]`. -/
def frobeniusGrading (j : ℤ) : Submodule ℤ (DualNumber GroundRing) where
  carrier := {a | a.fst ∈ GroundRing.grading (j - 1) ∧ a.snd ∈ GroundRing.grading (j + 1)}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  smul_mem' n _ ha := ⟨Submodule.smul_mem _ n ha.1, Submodule.smul_mem _ n ha.2⟩

/-- Khovanov's algebra `A` as a graded module over the graded ring `ℤ[c]`: free on `1` of degree
`1` and `X` of degree `-1`. -/
def frobeniusModule : GradedModule.{0} where
  carrier := DualNumber GroundRing
  grading := frobeniusGrading
  isInternal := by
    have hR : DirectSum.IsInternal GroundRing.grading :=
      DirectSum.Decomposition.isInternal (ℳ := GroundRing.grading)
    have key : ∀ (f : DualNumber GroundRing →ₗ[ℤ] GroundRing) (s : ℤ),
        (∀ j a, a ∈ frobeniusGrading j → f a ∈ GroundRing.grading (j + s)) → ∀ i a,
        a ∈ frobeniusGrading i → a ∈ ⨆ (j) (_ : j ≠ i), frobeniusGrading j → f a = 0 := by
      intro f s hf i a ha hs
      have hle : (⨆ (j) (_ : j ≠ i), frobeniusGrading j) ≤
          (⨆ (k) (_ : k ≠ i + s), GroundRing.grading k).comap f :=
        iSup₂_le fun j hj b hb => Submodule.mem_comap.2 <|
          (le_iSup₂_of_le (f := fun k (_ : k ≠ i + s) => GroundRing.grading k) (j + s)
            (by omega) le_rfl) (hf j b hb)
      exact Submodule.disjoint_def.1 (iSupIndep_def.1 hR.submodule_iSupIndep (i + s)) _
        (hf i a ha) (hle hs)
    let f₁ : DualNumber GroundRing →ₗ[ℤ] GroundRing := ⟨⟨TrivSqZeroExt.fst, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩
    let f₂ : DualNumber GroundRing →ₗ[ℤ] GroundRing := ⟨⟨TrivSqZeroExt.snd, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun a ha hs =>
      TrivSqZeroExt.ext (key f₁ (-1) (fun j b hb => ?_) i a ha hs)
        (key f₂ 1 (fun j b hb => hb.2) i a ha hs), ?_⟩
    · rw [← sub_eq_add_neg]; exact hb.1
    rw [Submodule.eq_top_iff']
    intro a
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a]
    refine add_mem (Submodule.iSup_induction _ (motive := fun r =>
      (TrivSqZeroExt.inl r : DualNumber GroundRing) ∈ ⨆ j, frobeniusGrading j)
      (hR.submodule_iSup_eq_top ▸ Submodule.mem_top) (fun k r hr => Submodule.mem_iSup_of_mem
        (k + 1) ⟨by rwa [TrivSqZeroExt.fst_inl, add_sub_cancel_right], zero_mem _⟩)
      (zero_mem _) fun r r' h h' => TrivSqZeroExt.inl_add GroundRing r r' ▸ add_mem h h')
      (Submodule.iSup_induction _ (motive := fun r =>
      (TrivSqZeroExt.inr r : DualNumber GroundRing) ∈ ⨆ j, frobeniusGrading j)
      (hR.submodule_iSup_eq_top ▸ Submodule.mem_top) (fun k r hr => Submodule.mem_iSup_of_mem
        (k - 1) ⟨zero_mem _, by rwa [TrivSqZeroExt.snd_inr, sub_add_cancel]⟩)
      (zero_mem _) fun r r' h h' => TrivSqZeroExt.inr_add GroundRing r r' ▸ add_mem h h')
  gradedSMul := ⟨fun i j r a hr ha => by
    have h₁ := SetLike.GradedMul.mul_mem hr ha.1
    have h₂ := SetLike.GradedMul.mul_mem hr ha.2
    rw [← add_sub_assoc] at h₁
    rw [← add_assoc] at h₂
    exact ⟨h₁, h₂⟩⟩

/-- The grading of a tensor power of Khovanov's algebra over `ℤ[c]`, degrees being added over the
factors and the coefficient in `ℤ[c]`.

Convention: any finite index set of factors; degree `j` is the abelian group spanned by the multiples `r • ⊗ wᵢ` of homogeneous elements with `deg r + ∑ deg wᵢ = j`. -/
def frobeniusTensorGrading (ι : Type*) [Fintype ι] (j : ℤ) :
    Submodule ℤ (⨂[GroundRing] _ : ι, DualNumber GroundRing) :=
  Submodule.span ℤ {t | ∃ (r : GroundRing) (k : ℤ) (w : ι → DualNumber GroundRing) (d : ι → ℤ),
    r ∈ GroundRing.grading k ∧ (∀ i, w i ∈ frobeniusGrading (d i)) ∧ k + ∑ i, d i = j ∧
      t = r • ⨂ₜ[GroundRing] i, w i}

/-- The grading of `A` used for tangles: `1` has degree `-1` and `X` has degree `1`, opposite to
that of the link cohomology.

See more: khovanov-functor-valued-tangles p.8
Convention: Khovanov's tangle paper takes the opposite grading, deg 1 = −1 and deg X = 1 (it says so); degree `j` here is degree `-j` of the link-cohomology grading. Any ground ring `R`; the source's is `ℤ`. -/
def tangleGrading (j : ℤ) : Submodule R (DualNumber R) :=
  grading R (-j)

variable {R} (M : Type*) [AddCommGroup M] [Module R M] [Module (DualNumber R) M]
  [IsScalarTower R (DualNumber R) M]

def actionMul : DualNumber R ⊗[R] M →ₗ[R] M :=
  TensorProduct.lift (Algebra.lsmul R R M).toLinearMap

/-- The comultiplication map of an `A`-module `M`: `t ↦ X ⊗ t + 1 ⊗ X t + c X ⊗ X t`, which makes
`M` a comodule over `A` with `deformedComul` and `deformedCounit`.

See more: standard textbooks
Convention: a map of modules over any commutative ring and any element `c`; the source's are graded modules over `ℤ[c]`, `c` the variable of degree 2, on which this map has degree -1. -/
def deformedCoaction (c : R) : M →ₗ[R] DualNumber R ⊗[R] M :=
  TensorProduct.mk R (DualNumber R) M DualNumber.eps +
    TensorProduct.mk R (DualNumber R) M (1 + c • DualNumber.eps) ∘ₗ
      Algebra.lsmul R R M (DualNumber.eps : DualNumber R)

def unitInclusion : M →ₗ[R] DualNumber R ⊗[R] M :=
  TensorProduct.mk R (DualNumber R) M 1

end Khovanov

structure FrobeniusTQFT (R : Type v) [CommRing R] (A : Type v) [CommRing A] [Algebra R A]
    (comul : A →ₗ[R] A ⊗[R] A) (counit : A →ₗ[R] R) {C : OrientedBordismCategory.{u} 1}
    (S : DisjointUnionMonoidal C) where
  toFunctor : S.Cob ⥤ ModuleCat.{v} R
  [monoidal : toFunctor.Monoidal]
  map_twist : ∀ (Y Y' : S.Cob) (W : Cobordism (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)), S.IsTwist W →
    μ toFunctor Y Y' ≫ toFunctor.map W.toClass = (β_ _ _).hom ≫ μ toFunctor Y' Y
  circle : ClosedOrientedManifold.{u} 1
  connectedSpace_circle : ConnectedSpace circle
  circleEquiv : toFunctor.obj circle ≃ₗ[R] A
  map_mul : ∀ W : Cobordism (circle ⊗ circle : S.Cob) circle, W.IsElementary 2 1 →
    ∀ x y, circleEquiv ((μ toFunctor circle circle ≫ toFunctor.map W.toClass).hom (x ⊗ₜ[R] y)) =
      circleEquiv x * circleEquiv y
  map_comul : ∀ W : Cobordism circle (circle ⊗ circle : S.Cob),
    W.IsElementary 1 2 → ∀ x,
      TensorProduct.map circleEquiv.toLinearMap circleEquiv.toLinearMap
        ((toFunctor.map W.toClass ≫ δ toFunctor circle circle).hom x) = comul (circleEquiv x)
  map_unit : ∀ W : Cobordism (𝟙_ S.Cob) circle, W.IsElementary 0 1 →
    circleEquiv ((ε toFunctor ≫ toFunctor.map W.toClass).hom (1 : R)) = 1
  map_counit : ∀ W : Cobordism circle (𝟙_ S.Cob), W.IsElementary 1 0 → ∀ x,
    counit (circleEquiv x) = (toFunctor.map W.toClass ≫ η toFunctor).hom x

instance FrobeniusTQFT.toFunctorMonoidal {R : Type v} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] {comul : A →ₗ[R] A ⊗[R] A} {counit : A →ₗ[R] R}
    {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C}
    (Z : FrobeniusTQFT R A comul counit S) : Z.toFunctor.Monoidal :=
  Z.monoidal
