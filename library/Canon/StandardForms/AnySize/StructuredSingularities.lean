import Canon.CobordismSingularities.Structured.Evaluation
import Canon.StandardForms.AnySize.GammaMap
import Canon.StandardForms.AnySize.LoopTheories

/-!
# The pairs of structured singularities for targets of any size

For a singularity datum `X` of length `k + 1` with deepest bundle of rank `d`, a field theory on the
bordisms of `X` restricts to those of the shorter datum, and its values at the cones on the links
are a family of arrows out of the unit in the `k`-fold looping of the target, over the smoothed
frames of the deepest bundle.  The family is equivariant for `O(d)`, which acts on arrows through
the theories with free boundary of which they are values.  The bordisms, the frames and the group
are small, while the target may lie in any universe `w`.  This file lifts them there and gives the
map from field theories to pairs for such a target, which may be any `Γ`-object.

## Main definitions

* `StandardForms.AnySize.liftedLinkValues X C`: the values at the products with the links.
* `StandardForms.AnySize.liftedConeValues X C`: those at the products along which the cones on the
  links are filled in.
* `StandardForms.AnySize.liftedForgetFramed X C`, `StandardForms.AnySize.liftedForgetBoundary X C`:
  forgetting the smoothings of frames, on equivariant families of theories.
* `StandardForms.AnySize.liftedStructuredPairs X C`, `StandardForms.AnySize.liftedSmoothPairs X C`:
  the pairs of a functor and an equivariant family of arrows, over the frames and over the smoothed
  frames.
* `StandardForms.AnySize.liftedForgetPairs X C`: forgetting the smoothings of frames, on pairs.
* `StandardForms.AnySize.liftedEvalStructuredPairs X C`: the pair of a field theory.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord CobordismLurie CobordismSingularities
open CobordismLow (equivariantPostcomp equivariantVertex)

namespace StandardForms.AnySize

section Values

variable {n : ℕ} {G : SSet.{0}} [GrpObj G]
  {F F' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G}
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {S : SSet.{0}}

/-- The lift of a pairing into the levels of a small `Γ`-object, as one into their products with the
walking cell of the multi-index `(0, …, 0)`, a point. -/
noncomputable def liftedPairing (ι : ∀ x, (F.obj x).X ⊗ S ⟶ (A.obj x.1).obj x.2)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (liftDiagram.{w} F).obj x ⊗ liftSSet.{w} S ⟶ (Functor.uncurry.obj (liftGamma.{w} A) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{w} n).obj (zeroIndex n))).obj x :=
  lift (liftSSet.pairing (ι x)) (fst _ _ ≫ (toPointCell (liftDiagram.{w} F)).app x)

/-- The lift of a natural pairing is natural. -/
theorem liftedPairing_natural {ι : ∀ x, (F.obj x).X ⊗ S ⟶ (A.obj x.1).obj x.2}
    (hι : ∀ (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y),
      (F.map f).hom ▷ S ≫ ι y = ι x ≫ (Functor.uncurry.obj A).map f)
    (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    (liftDiagram.{w} F).map f ▷ liftSSet.{w} S ≫ liftedPairing.{w} ι y =
      liftedPairing.{w} ι x ≫ (Functor.uncurry.obj (liftGamma.{w} A) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{w} n).obj (zeroIndex n))).map f := by
  refine NatTrans.ext (funext fun c => ?_)
  ext p
  exact Prod.ext (congrArg ULift.up
      (congrArg (fun φ => φ.app c (ULift.down p.1, ULift.down p.2)) (hι x y f)))
    (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _))

variable [ModObj G S]

/-- The values of symmetric monoidal functors along an invariant natural pairing `ι` of small
spaces: a functor `Z` out of the lifted `Γ`-object goes to the equivariant map that takes the lift
of `s` to the coherent transformation whose value at the lift of `m` is that of `Z` at the lift of
`ι (m, s)`. -/
noncomputable def liftedValues (ι : ∀ x, (F.obj x).X ⊗ S ⟶ (A.obj x.1).obj x.2)
    (hι : ∀ (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y),
      (F.map f).hom ▷ S ≫ ι y = ι x ≫ (Functor.uncurry.obj A).map f)
    (hinv : ∀ (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (m : (F.obj x).X.obj c) (s : S.obj c),
      (ι x).app c (smulApp G (F.obj x).X g m, smulApp G S g s) = (ι x).app c (m, s))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} A) C).core ⟶
      (equivariantHom (liftSSet.{w} G) (liftSSet.{w} S) (liftedTheories.{w} F C).X).toSSet :=
  letI := coherentNat.modObj (liftSSet.{w} G) (liftDiagram.{w} F) (Functor.uncurry.obj C)
  equivariantHom.curry (liftSSet.{w} G)
    (coherentNat.pair (liftedPairing.{w} ι) (liftedPairing_natural hι) (Functor.uncurry.obj C))
    (coherentNat.pair_smulApp (liftSSet.{w} G) (liftedPairing.{w} ι) (liftedPairing_natural hι)
      (fun x c g m s => Prod.ext
        (congrArg ULift.up (hinv x c (ULift.down g) (ULift.down m) (ULift.down s)))
        (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)))
      (Functor.uncurry.obj C))

end Values

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The framed theories that a symmetric monoidal functor `Z₀` out of the bordisms of the shorter
datum gives at the smoothed frames: at a frame `s` the one that takes a bordism to the value of `Z₀`
at its product with the link.  They depend equivariantly on `s`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the family x ↦ Z₀(E_x) behind the source's η_x : 1 → Z₀(E_x), k its k − 1: the equivariant map from smoothed frames s to framed theories N ↦ Z₀(N × E_s) in Ω^k C, whose value at the point is Z₀(E_s); g acts on theories as diag(g, 1); bordisms, frames, group lifted to C's universe. -/
noncomputable def liftedLinkValues : (symmMonoidalFun (liftGamma.{w} X.below.bord) C).core ⟶
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.smoothFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  liftedValues (F := framedSuspension k (n - (k + 1)) X.length_eq) (A := X.below.bord)
    X.product.1.app X.product_natural X.product_invariant C

/-- The theories with free boundary that a symmetric monoidal functor `Z` out of the bordisms of `X`
gives at the smoothed frames: at a frame `s` the one that takes a bordism with free boundary to the
value of `Z` at its product with the link, along the free boundary of which the cone on the link is
filled in.  They depend equivariantly on `s`.

See more: standard textbooks
Convention: composition of functors: Z goes to the equivariant map s ↦ (N ↦ Z(N × E_s)) on smoothed frames, N framed with free boundary, along which cones are filled in; for the η of Lurie's Thm 4.3.11, whose arrow is the value at the half-interval; bordisms, frames and group lifted to the universe of C. -/
noncomputable def liftedConeValues : (symmMonoidalFun (liftGamma.{w} X.bord) C).core ⟶
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.smoothFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  liftedValues (F := boundarySuspension k (n - (k + 1)) X.length_eq) (A := X.bord)
    X.productBdry X.productBdry_natural X.productBdry_invariant C

/-- Forgetting the smoothing of a frame, as an equivariant map of lifted spaces. -/
noncomputable abbrev liftedForgetVertex :
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.smoothFrames)
      (liftSSet.{w} X.singularFrames)).toSSet _⦋0⦌ :=
  haveI := X.isModHom_forgetSmoothing
  haveI := liftSSet.isModHom_map.{w} (G := orthogonalSing (n - (k + 1))) X.forgetSmoothing
  equivariantVertex (liftSSet.map.{w} X.forgetSmoothing)

/-- Restriction of the equivariant families of framed theories over the frames to the smoothed
frames, along forgetting the smoothing.

See more: standard textbooks
Convention: precomposition of equivariant maps with the lift of the equivariant map forgetSmoothing from smoothed frames to frames; frames and O(n − k − 1) are small and enter the universe of C through Mathlib's lifting functor; g in that group acts on framed theories as diag(g, 1). -/
noncomputable def liftedForgetFramed :
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.singularFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.smoothFrames)
      (liftedFramedLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantHom.precomp (liftedForgetVertex.{w} X)

/-- Restriction of the equivariant families of theories with free boundary over the frames to the
smoothed frames, along forgetting the smoothing.

See more: standard textbooks
Convention: precomposition of equivariant maps with the lift of the equivariant map forgetSmoothing from smoothed frames to frames; frames and O(n − k − 1) are small and enter the universe of C through Mathlib's lifting functor. -/
noncomputable def liftedForgetBoundary :
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.singularFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} X.smoothFrames)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet :=
  equivariantHom.precomp (liftedForgetVertex.{w} X)

/-- The families of arrows out of the unit in the `k`-fold looping of `C` over a small space `S`. -/
noncomputable abbrev liftedArrowFamilies (S : SSet.{0}) : SSet.{w} :=
  (ihom (liftSSet.{w} S)).obj (loopUnitArrows ⟨k, X.length_le⟩ C)

/-- The arrows of an equivariant family of theories with free boundary: its values at the
half-interval. -/
noncomputable def liftedFamilyArrows (S : SSet.{0}) [ModObj (orthogonalSing (n - (k + 1))) S] :
    (equivariantHom (liftSSet.{w} (orthogonalSing (n - (k + 1)))) (liftSSet.{w} S)
      (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X).toSSet ⟶
    liftedArrowFamilies X C S :=
  (equivariantHom _ _ _).ι ≫
    (ihom _).map (liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C)

/-- The space of pairs `(Z₀, η)` over the smoothed frames: a symmetric monoidal functor `Z₀` out of
the bordisms of the shorter datum into `C` and an equivariant family `η` of arrows `1 ⟶ Z₀(E_s)`
over the smoothed frames `s`, as in `liftedStructuredPairs`.  A smoothed frame is a frame with an
embedding of the link, at which `Z₀` has a value.  In the source the parameters are the frames
alone; that this gives the same pairs, by `liftedForgetPairs`, is a claim of the theorem.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: auxiliary: liftedStructuredPairs with smoothed frames for frames, as Z₀ has values at smoothed links, the theorem asserting liftedForgetPairs an equivalence; η equivariant by a lift to theories with free boundary, as there, unique by the theorem; C any Γ-object; lifted to its universe. -/
noncomputable def liftedSmoothPairs : SSet.{w} :=
  hoPullback (liftedLinkValues X C ⊗ₘ 𝟙 (liftedArrowFamilies X C X.smoothFrames))
    (lift (equivariantPostcomp (liftSSet.{w} X.smoothFrames)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C))
      (liftedFamilyArrows X C X.smoothFrames))

/-- The space of pairs `(Z₀, η)`: a symmetric monoidal functor `Z₀` out of the bordisms of the
shorter datum into `C`, and a family `η` of arrows `1 ⟶ Z₀(E_x)` out of the unit in the `k`-fold
looping of `C` over the orthonormal frames `x` of the deepest bundle, equivariant for `O(d)`.  The
group acts on arrows through the theories with free boundary of which they are the values at the
half-interval, so the equivariance of `η` is a lift: an equivariant family of such theories, with a
path from `η` to its values at the half-interval and one, over the smoothed frames, from the values
of `Z₀` at the products with the links to its restriction to the manifolds with empty free boundary.
For a target with duals the arrows determine the theories, which is a claim of the theorem and no
part of this definition.  The `k` of the source is our `k + 1`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: O(n−k) acts on arrows only through theories with free boundary (Cor. 2.4.10), so η is equivariant by a lift to these over Z₀(− × E_x), with half-interval values η_x; uniqueness of the lift is the theorem's claim; path over smoothed frames, where Z₀ has values; C any Γ-object; lifted to its universe. -/
noncomputable def liftedStructuredPairs : SSet.{w} :=
  hoPullback (liftedLinkValues X C ⊗ₘ 𝟙 (liftedArrowFamilies X C X.singularFrames))
    (lift (equivariantPostcomp (liftSSet.{w} X.singularFrames)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫ liftedForgetFramed X C)
      (liftedFamilyArrows X C X.singularFrames))

/-- Restriction to empty free boundary commutes with forgetting the smoothing. -/
theorem liftedForgetPairs_condition :
    (equivariantPostcomp (liftSSet.{w} X.singularFrames)
      (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) ≫
        liftedForgetFramed X C) ≫ 𝟙 _ =
      liftedForgetBoundary X C ≫ equivariantPostcomp (liftSSet.{w} X.smoothFrames)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) := by
  ext m a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Restriction of the families of arrows over the frames to the smoothed frames. -/
noncomputable abbrev liftedForgetArrows :
    liftedArrowFamilies X C X.singularFrames ⟶ liftedArrowFamilies X C X.smoothFrames :=
  (MonoidalClosed.pre (liftSSet.map.{w} X.forgetSmoothing)).app _

/-- Taking the arrows of theories commutes with forgetting the smoothing. -/
theorem liftedFamilyArrows_comp_liftedForgetArrows :
    liftedFamilyArrows X C X.singularFrames ≫ liftedForgetArrows X C =
      liftedForgetBoundary X C ≫ liftedFamilyArrows X C X.smoothFrames := by
  ext m a
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext s
  exact congrArg (fun b' => (liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C).app c
    (a.1.app c b' (ULift.up (X.forgetSmoothing.app c (ULift.down s))))) (Category.comp_id b)

/-- Forgetting the smoothings: the map of pairs that restricts the family `η` over the frames, with
its lift and the path, to the smoothed frames and keeps the functor.  The theorem asserts that it is
a weak equivalence.

See more: standard textbooks
Convention: the map of homotopy pullbacks given by the identity of the functors on the shorter datum, restriction of the families of arrows to the smoothed frames, liftedForgetBoundary on the equivariant maps and, on the common target, the identity of the framed theories and that restriction. -/
noncomputable def liftedForgetPairs : liftedStructuredPairs X C ⟶ liftedSmoothPairs X C :=
  hoPullback.map (𝟙 _ ⊗ₘ liftedForgetArrows X C) (liftedForgetBoundary X C)
    (𝟙 _ ⊗ₘ liftedForgetArrows X C)
    (by simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id])
    ((lift_map _ _ _ _).trans ((congrArg₂ lift (liftedForgetPairs_condition X C)
      (liftedFamilyArrows_comp_liftedForgetArrows X C)).trans (comp_lift _ _ _).symm))

/-- The restriction to the shorter datum and the theories with free boundary give the same framed
theories. -/
theorem liftedEvalStructuredPairs_condition :
    (symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)) ≫
        liftedLinkValues X C =
      liftedConeValues X C ≫ equivariantPostcomp (liftSSet.{w} X.smoothFrames)
        (liftedLoopTheoriesRestriction k (n - (k + 1)) X.length_eq C) := by
  refine NatTrans.ext (funext fun c => ?_)
  ext Z
  refine Subtype.ext (Functor.HomObj.ext (funext fun e => funext fun b => ?_))
  ext s
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  refine NatTrans.ext (funext fun q => ?_)
  ext x
  refine congrArg (fun t => ((Z.1.comap (SSet.stdSimplex.map b.unop)) m σ).app q (t, x.2)) ?_
  exact Prod.ext (congrArg ULift.up (congrArg
    (fun φ => φ.app q (ULift.down x.1, ULift.down ((SSet.yonedaEquiv.symm s).app q x.2.2)))
    (X.product_inclusion σ.left))) rfl

/-- The pair of a symmetric monoidal functor `Z` out of the bordisms of `X`: its restriction to the
bordisms of the shorter datum and its values at the cones on the links, the arrows of its theories
with free boundary at the smoothed frames, with a constant path.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: Z ↦ (Z₀, η), η the arrows of liftedConeValues, which is its lift, with a constant path, over smoothed frames, since products need smoothed link families; with liftedForgetPairs, asserted a weak equivalence by the theorem, it forms the zigzag for the source's map; all lifted to the universe of C. -/
noncomputable def liftedEvalStructuredPairs :
    (symmMonoidalFun (liftGamma.{w} X.bord) C).core ⟶ liftedSmoothPairs X C :=
  hoPullback.lift
    (a := lift ((symmMonoidalFun.precomp (liftGammaMap.{w} X.inclusion) C).app (op (zeroIndex n)))
      (liftedConeValues X C ≫ liftedFamilyArrows X C X.smoothFrames))
    (b := liftedConeValues X C)
    ((lift_map _ _ _ _).trans ((congrArg₂ lift (liftedEvalStructuredPairs_condition X C)
      (Category.comp_id _)).trans (comp_lift _ _ _).symm))

end StandardForms.AnySize
