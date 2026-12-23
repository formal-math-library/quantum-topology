/-
Values of triangulated cobordisms and relabellings of the triangulations of their ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.RangeFinite
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.MovedTriangulation
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Renumber
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.SumSurfaces

/-!
# Values along relabellings

Diffeomorphisms of the two ends of a cobordism move its class.  If they carry the triangulations of
the ends, the value of a triangulated cobordism of the moved class is that of the first cobordism
between the relabelled states.  The case of identities, where only the vertices get other numbers,
is a renumbering of the states.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.moveClass`: a class moved along diffeomorphisms.
* `ShortProofs.TuraevViroExtended.Vectors.renumber`: the states for another numbering.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.rangeValue_move`: the value of a moved cobordism.
* `ShortProofs.TuraevViroExtended.Vectors.renumber_rangeUnion`: renumberings and disjoint unions.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory BordismB TensorCat TuraevViro
open BordismB.ClosedOrientedManifold (OrientedDiffeo)
open ShortProofs.TuraevViro (rangeValue IsSumSurface)
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open TwoBordism (Class)
open scoped Manifold ContDiff TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

section Classes

variable {N N₁ : BordismB.ClosedOrientedManifold 1} {g : OrientedDiffeo N N₁}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}

/-- A class of cobordisms moved along diffeomorphisms of its ends. -/
def moveClass (Φ : CollarDiffeo (S.readOut g) S₁) (Φ' : CollarDiffeo (S'.readOut g) S₁')
    (c : Class S S') : Class S₁ S₁' :=
  Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp (c.relabelOut g) (Class.ofDiffeo Φ'))

/-- The identity moved is the identity. -/
theorem moveClass_id (Φ : CollarDiffeo (S.readOut g) S₁) :
    moveClass Φ Φ (Class.id S) = Class.id S₁ := by
  rw [moveClass, Class.relabelOut_id, Class.id_vcomp, Class.vcomp_ofDiffeo_symm']

/-- A class moved along identities. -/
theorem moveClass_refl (c : Class S S') :
    moveClass (g := OrientedDiffeo.refl N) (CollarDiffeo.refl S) (CollarDiffeo.refl S') c = c := by
  have h : ∀ S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N,
      Class.ofDiffeo (CollarDiffeo.refl S).symm = Class.id S := fun S =>
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)).trans (Class.ofDiffeo_refl S)
  refine (congrArg₂ Class.vcomp (h S) (congrArg₂ Class.vcomp (Class.relabelOut_refl c)
    (Class.ofDiffeo_refl S'))).trans ?_
  exact (Class.id_vcomp _).trans (Class.vcomp_id c)

/-- An isomorphism of surfaces on the outgoing end. -/
theorem collarDiffeo_outCollar (Φ : CollarDiffeo (S.readOut g) S₁) (y : N.carrier) :
    Φ.toDiffeomorph (S.outCollar (⟨0, le_rfl⟩, y)) = S₁.outCollar (⟨0, le_rfl⟩, g.1 y) := by
  obtain ⟨ε, hε, h⟩ := Φ.outCollar
  exact (congrArg (fun z => Φ.toDiffeomorph (S.outCollar (_, z)))
    (g.1.symm_apply_apply y)).symm.trans (h (⟨0, le_rfl⟩, g.1 y) hε)

end Classes

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- Two relabellings in a row. -/
theorem rangeRelabel_rangeRelabel {n n' n'' : ℕ} {ι ι' ι'' : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {K' : PreAbstractSimplicialComplex (Fin n')}
    {K'' : PreAbstractSimplicialComplex (Fin n'')} {O : Set (Fin 3 → Fin n)}
    {O' : Set (Fin 3 → Fin n')} {O'' : Set (Fin 3 → Fin n'')} {v : ι → Fin n} {v' : ι' → Fin n'}
    {v'' : ι'' → Fin n''} {S : DiscClosure K O v} {S' : DiscClosure K' O' v'}
    {S'' : DiscClosure K'' O'' v''} {τ : Fin n ≃ Fin n'} {τ' : Fin n' ≃ Fin n''}
    {τ'' : Fin n ≃ Fin n''} {e : ι ≃ ι'} {e' : ι' ≃ ι''} (R : IsRelabelling S S' τ e)
    (R' : IsRelabelling S' S'' τ' e') (R'' : IsRelabelling S S'' τ'' (e.trans e'))
    (hτ : ∀ a, τ'' a = τ' (τ a)) (Y : ι'' → Center C) (x) :
    R'.rangeRelabel k ⟨r.1, r.2.1⟩ Y (R.rangeRelabel k ⟨r.1, r.2.1⟩ (Y ∘ e') x) =
      R''.rangeRelabel k ⟨r.1, r.2.1⟩ Y x :=
  Subtype.ext (R.relabel_trans k ⟨r.1, r.2.1⟩ r.2.2.1 R' R'' hτ (fun _ => rfl) Y rfl rfl rfl x.1)

section Move

variable {N N₁ : BordismB.ClosedOrientedManifold 1} {g : OrientedDiffeo N N₁}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {p : ι → N.carrier} {p₁ : ι' → N₁.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {Φ : CollarDiffeo (S.readOut g) S₁} {Φ' : CollarDiffeo (S'.readOut g) S₁'}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {T : SurfaceTriangulation false S p}
  {T' : SurfaceTriangulation false S' p} {T₁ : SurfaceTriangulation false S₁ p₁}
  {T₁' : SurfaceTriangulation false S₁' p₁} {e : ι ≃ ι'} {τ : Vertex T ≃ Vertex T₁}
  {τ' : Vertex T' ≃ Vertex T₁'}

/-- **The values of triangulated cobordisms commute with the relabellings of their ends.** -/
theorem rangeValue_move (hD₀ : D.1 ≠ 0) (K : CobordismTriangulation W T T')
    (K₁ : CobordismTriangulation W₁ T₁ T₁') (R : IsCarried T T₁ Φ.toDiffeomorph e τ)
    (R' : IsCarried T' T₁' Φ'.toDiffeomorph e τ')
    (hc : Class.mk W₁ = moveClass Φ Φ' (Class.mk W)) (Y : ι' → Center C) (x) :
    rangeValue k r D K₁ Y (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y (rangeValue k r D K (Y ∘ e) x) := by
  obtain ⟨W₂, K₂, hW₂, hK₂⟩ := Pieces.exists_movedTriangulation k r D g Φ Φ' R.relabelling
    R'.relabelling R.faces_iff R'.faces_iff R.point R'.point R.side_iff K₁.agreeOnCircles
    K₁.haveNoCommonChord K
  rw [← hK₂]
  exact LinearMap.congr_fun
    (ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀ (hc.trans hW₂.symm) K₁ K₂) _

end Move

section Renumber

variable {N : BordismB.ClosedOrientedManifold 1} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T U V : SurfaceTriangulation false S p} {T' U' : SurfaceTriangulation false S' p}
  {W W₁ : TwoBordism S S'} {τ : Vertex T ≃ Vertex U} {τ₁ : Vertex U ≃ Vertex V}
  {τ₂ : Vertex T ≃ Vertex V} {τ' : Vertex T' ≃ Vertex U'}

/-- The states for another numbering of the vertices. -/
def renumber (R : IsCarried T U id (Equiv.refl ι) τ) (Y : ι → Center C) :
    LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
      LinearMap.range (U.closure.projector k Y ⟨r.1, r.2.1⟩) :=
  R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y

/-- The given numbering. -/
theorem renumber_refl (R : IsCarried T T id (Equiv.refl ι) (Equiv.refl _)) (Y : ι → Center C) (x) :
    renumber r R Y x = x :=
  Pieces.Piece.rangeRelabel_refl k ⟨r.1, r.2.1⟩ r.2.2.1 R.relabelling Y x

/-- Two renumberings in a row. -/
theorem renumber_renumber (R : IsCarried T U id (Equiv.refl ι) τ)
    (R₁ : IsCarried U V id (Equiv.refl ι) τ₁) (R₂ : IsCarried T V id (Equiv.refl ι) τ₂)
    (h : ∀ a, τ₂ a = τ₁ (τ a)) (Y : ι → Center C) (x) :
    renumber r R₁ Y (renumber r R Y x) = renumber r R₂ Y x :=
  rangeRelabel_rangeRelabel r R.relabelling R₁.relabelling R₂.relabelling h Y x

/-- State sums commute with renumberings of both ends. -/
theorem rangeValue_renumber [Fintype ι] (hD₀ : D.1 ≠ 0) (R : IsCarried T U id (Equiv.refl ι) τ)
    (R' : IsCarried T' U' id (Equiv.refl ι) τ') (K : CobordismTriangulation W T T')
    (K₁ : CobordismTriangulation W₁ U U') (hc : Class.mk W₁ = Class.mk W) (Y : ι → Center C) (x) :
    rangeValue k r D K₁ Y (renumber r R Y x) = renumber r R' Y (rangeValue k r D K Y x) :=
  rangeValue_move r D (g := OrientedDiffeo.refl N) (Φ := CollarDiffeo.refl S)
    (Φ' := CollarDiffeo.refl S') hD₀ K K₁ R R' (hc.trans (moveClass_refl _).symm) Y x

end Renumber

section Relabel

variable {N N₁ : BordismB.ClosedOrientedManifold 1} {ι ι' : Type} {p : ι → N.carrier}
  {p₁ : ι' → N₁.carrier} {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁} {T : SurfaceTriangulation false S p}
  {T₁ : SurfaceTriangulation false S₁ p₁} {e : ι ≃ ι'} {f : S.carrier → S₁.carrier}
  {τ : Vertex T ≃ Vertex T₁}

/-- A relabelling followed by a renumbering. -/
theorem renumber_rangeRelabel {U : SurfaceTriangulation false S₁ p₁} {τ₁ : Vertex T₁ ≃ Vertex U}
    {τ₂ : Vertex T ≃ Vertex U} (R : IsCarried T T₁ f e τ)
    (R₁ : IsCarried T₁ U id (Equiv.refl ι') τ₁) (R₂ : IsCarried T U f e τ₂)
    (h : ∀ a, τ₂ a = τ₁ (τ a)) (Y : ι' → Center C) (x) :
    renumber r R₁ Y (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      R₂.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x :=
  rangeRelabel_rangeRelabel r R.relabelling R₁.relabelling R₂.relabelling h Y x

/-- A renumbering followed by a relabelling. -/
theorem rangeRelabel_renumber {U : SurfaceTriangulation false S p} {τ₁ : Vertex T ≃ Vertex U}
    {τ₂ : Vertex U ≃ Vertex T₁} (R : IsCarried T T₁ f e τ)
    (R₁ : IsCarried T U id (Equiv.refl ι) τ₁) (R₂ : IsCarried U T₁ f e τ₂)
    (h : ∀ a, τ a = τ₂ (τ₁ a)) (Y : ι' → Center C) (x) :
    R₂.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y (renumber r R₁ (Y ∘ e) x) =
      R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x :=
  rangeRelabel_rangeRelabel r R₁.relabelling R₂.relabelling R.relabelling h Y x

end Relabel

section Union

variable {N N₁ N₂ : BordismB.ClosedOrientedManifold 1} {ι ι₁ ι₂ : Type} {p : ι → N.carrier}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {T U : SurfaceTriangulation false S p} {T₁ U₁ : SurfaceTriangulation false S₁ p₁}
  {T₂ U₂ : SurfaceTriangulation false S₂ p₂} {i₁ : Vertex T₁ → Vertex T} {i₂ : Vertex T₂ → Vertex T}
  {a₁ : Vertex U₁ → Vertex U} {a₂ : Vertex U₂ → Vertex U} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {τ : Vertex T ≃ Vertex U} {τ₁ : Vertex T₁ ≃ Vertex U₁} {τ₂ : Vertex T₂ ≃ Vertex U₂}

/-- Renumberings of the parts of a union of states. -/
theorem renumber_rangeUnion (hT : IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)
    (hU : IsSumSurface U U₁ U₂ q a₁ a₂ j₁ j₂) (R : IsCarried T U id (Equiv.refl ι) τ)
    (R₁ : IsCarried T₁ U₁ id (Equiv.refl ι₁) τ₁) (R₂ : IsCarried T₂ U₂ id (Equiv.refl ι₂) τ₂)
    (h₁ : ∀ x, τ (i₁ x) = a₁ (τ₁ x)) (h₂ : ∀ x, τ (i₂ x) = a₂ (τ₂ x)) (Y : ι → Center C) (x) :
    renumber r R Y (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ x) =
      hU.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ (TensorProduct.map (renumber r R₁ (Y ∘ j₁)).toLinearMap
        (renumber r R₂ (Y ∘ j₂)).toLinearMap x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    exact IsRelabelling.rangeRelabel_rangeUnion k ⟨r.1, r.2.1⟩ r.2.2.1 hT.closure hU.closure h₁ h₂
      (fun _ => rfl) (fun _ => rfl) R.relabelling R₁.relabelling R₂.relabelling Y a b

end Union

end ShortProofs.TuraevViroExtended.Vectors
