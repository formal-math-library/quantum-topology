/-
The values of isomorphisms between pieces are isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.Cylinder
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Value

/-!
# Values of isomorphisms as isomorphisms

For nonzero global dimension state sums commute with the operators of the cylinders and these
absorb every triangulated identity class, so the values of isomorphisms between pieces compose,
the identity is the identity and each is a linear isomorphism.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.valueEquiv`: the isomorphism of the spaces.

## Main results

* `projector_comp_map_identity`: the operator of the cylinder absorbs identity classes.
* `Piece.value_comp`, `Piece.value_refl`: composition and identity.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The operator of the cylinder absorbs every triangulated identity class.** -/
theorem projector_comp_map_identity (hD₀ : D.1 ≠ 0) {L : BordismB.ClosedOrientedManifold 1}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) L} {W : TwoBordism S S} {ι : Type}
    [Fintype ι] {p : ι → L.carrier} (h : Class.mk W = Class.id S)
    {T : SurfaceTriangulation false S p} (K : CobordismTriangulation W T T)
    (Y : ι → Center C) :
    T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      T.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  have hT : T.IsChordFree := fun a ha hv =>
    K.haveNoCommonChord _ (SurfaceTriangulation.IsCircleMap.id T) a ha hv
      (by rwa [Finset.image_id])
  obtain ⟨W', K', h', hK'⟩ := exists_absorbed_cylinder k T r D hD₀ hT
    fun Y _ he => layerEnds_stateSum k Y ⟨r.1, r.2.1⟩ D he
  rw [ShortProofs.TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ (h.trans h'.symm) K K']
  exact hK' Y

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g h : BordismB M N} (P : Piece A B f) (Q : Piece A B g) (R : Piece A B h)
  (Y : B.Letter → Center C) (X : A.Letter → Center C) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- Values of isomorphisms compose. -/
theorem value_comp (p : CollarDiffeo f g) (q : CollarDiffeo g h) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    Q.value k r D R Y X (Class.ofDiffeo q) (P.value k r D Q Y X (Class.ofDiffeo p) x) =
      P.value k r D R Y X (Class.ofDiffeo (p.trans q)) x :=
  LinearMap.congr_fun
    (value_trans k r D Y X hD₀ (fun K Z => projector_comp_map k K.relative Z r D hD₀) p q) x

include hD₀ in
/-- The value of the identity is the identity. -/
theorem value_refl : P.value k r D P Y X (Class.id f) = LinearMap.id :=
  value_id k r D Y X hD₀ (by intros; exact projector_comp_map_identity k r D hD₀ (by assumption) _ _)

include hD₀ in
/-- The value of the inverse isomorphism undoes the value. -/
theorem value_symm_value (p : CollarDiffeo f g) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    Q.value k r D P Y X (Class.ofDiffeo p.symm) (P.value k r D Q Y X (Class.ofDiffeo p) x) = x :=
  LinearMap.congr_fun
    (value_symm k r D Y X hD₀ (fun K Z => projector_comp_map k K.relative Z r D hD₀)
      (by intros; exact projector_comp_map_identity k r D hD₀ (by assumption) _ _) p) x

include hD₀ in
/-- The value undoes the value of the inverse isomorphism. -/
theorem value_value_symm (p : CollarDiffeo f g) (x : Q.space k ⟨r.1, r.2.1⟩ Y X) :
    P.value k r D Q Y X (Class.ofDiffeo p) (Q.value k r D P Y X (Class.ofDiffeo p.symm) x) = x := by
  rw [value_comp k r D Q P Q Y X hD₀]
  have h : Class.ofDiffeo (p.symm.trans p) = Class.id g := by
    rw [← Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo_symm']
  rw [h, value_refl k r D Q Y X hD₀]
  rfl

/-- **The isomorphism of the spaces of an isomorphism.** -/
def valueEquiv (p : CollarDiffeo f g) :
    P.space k ⟨r.1, r.2.1⟩ Y X ≃ₗ[k] Q.space k ⟨r.1, r.2.1⟩ Y X :=
  { P.value k r D Q Y X (Class.ofDiffeo p) with
    invFun := Q.value k r D P Y X (Class.ofDiffeo p.symm)
    left_inv := value_symm_value k r D P Q Y X hD₀ p
    right_inv := value_value_symm k r D P Q Y X hD₀ p }

/-- The isomorphism is the value. -/
@[simp]
theorem coe_valueEquiv (p : CollarDiffeo f g) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    P.valueEquiv k r D Q Y X hD₀ p x = P.value k r D Q Y X (Class.ofDiffeo p) x :=
  rfl

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
