/-
The values of classes of cobordisms between all triangulations that follow one pattern.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.ChordFree
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.MovedValues

/-!
# Values of classes of cobordisms

A class of cobordisms between two surfaces has a value between the states of any triangulations of
them that follow one pattern of the circles, although there may be no triangulated cobordism between
these, since both may have the same chord.  One goes through a triangulation without chords: first
along the cylinder, then along the class, and one renumbers the vertices of the last surface where
its circles are numbered in another way.  The map does not depend on these choices.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.IsClassValue`: a value of a class of cobordisms.
* `ShortProofs.TuraevViroExtended.Vectors.classValue`: the value between surfaces of one pattern.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.IsClassValue.unique`: a class has one value.
* `ShortProofs.TuraevViroExtended.Vectors.classValue_mk`: the value of a triangulated cobordism.
* `ShortProofs.TuraevViroExtended.Vectors.classValue_comp`, `classValue_id`: the values compose.
* `ShortProofs.TuraevViroExtended.Vectors.classValue_rangeRelabel`: the values commute with
  relabellings along diffeomorphisms.
* `ShortProofs.TuraevViroExtended.Vectors.classValue_union`: the values of disjoint unions.
-/

open CategoryTheory hiding SimpleClass
open Function (Injective LeftInverse)
open MonoidalCategory BordismB TensorCat TuraevViro
open BordismB.ClosedOrientedManifold (OrientedDiffeo)
open ShortProofs.TuraevViro (rangeValue IsSumSurface IsSumBordism)
open TwoBordism (Class)
open scoped Manifold ContDiff TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

section Route

variable {N : BordismB.ClosedOrientedManifold 1} {ι : Type} [Fintype ι] {p : ι → N.carrier}
  {S S' S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p}
  {T'' : SurfaceTriangulation false S'' p} {W : TwoBordism S S'} {W' : TwoBordism S' S''}
  {W'' : TwoBordism S S''}

/-- State sums in a row. -/
theorem rangeValue_rangeValue (hD₀ : D.1 ≠ 0) (K : CobordismTriangulation W T T')
    (K' : CobordismTriangulation W' T' T'') (K'' : CobordismTriangulation W'' T T'')
    (hc : Class.vcomp (Class.mk W) (Class.mk W') = Class.mk W'') (Y : ι → Center C) (x) :
    rangeValue k r D K' Y (rangeValue k r D K Y x) = rangeValue k r D K'' Y x :=
  LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K K' K''
    (projector_comp_map k K'.relative Y r D hD₀) (hc ▸ Class.isVComp_vcomp _ _)) x

variable (T T') in
/-- The map `φ` of states is a value of the class `c`: up to a renumbering of the second surface it
is the state sum of a cylinder that ends in a triangulation without chords, followed by that of a
cobordism of class `c`. -/
def IsClassValue (c : Class S S') (Y : ι → Center C)
    (φ : LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
      LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩)) : Prop :=
  ∃ (X : SurfaceTriangulation false S p) (U : SurfaceTriangulation false S' p)
    (τ : Vertex T' ≃ Vertex U) (R : IsCarried T' U id (Equiv.refl ι) τ) (E : TwoBordism S S)
    (W : TwoBordism S S') (K : CobordismTriangulation E T X) (L : CobordismTriangulation W X U),
    X.IsChordFree ∧ Class.mk E = Class.id S ∧ Class.mk W = c ∧
      ∀ x, renumber r R Y (φ x) = rangeValue k r D L Y (rangeValue k r D K Y x)

variable {c : Class S S'} {Y : ι → Center C}

/-- **A class has one value.** -/
theorem IsClassValue.unique (hD₀ : D.1 ≠ 0) {φ φ'} (h : IsClassValue r D T T' c Y φ)
    (h' : IsClassValue r D T T' c Y φ') : φ = φ' := by
  obtain ⟨X, U, τ, R, E, W, K, L, hX, hE, hW, h⟩ := h
  obtain ⟨X', U', τ', R', E', W', K', L', hX', hE', hW', h'⟩ := h'
  have R₂ : IsCarried U U' id (Equiv.refl ι) (τ.symm.trans τ') := (R.symm fun _ => rfl).trans R'
  have hagree := K.agreeOnCircles.symm.trans K'.agreeOnCircles
  obtain ⟨M⟩ := nonempty_cobordismTriangulation E hagree hX.haveNoCommonChord
  obtain ⟨L₁⟩ := nonempty_cobordismTriangulation W (hagree.trans L'.agreeOnCircles)
    hX.haveNoCommonChord
  have R₀ : IsCarried X X id (Equiv.refl ι) (Equiv.refl _) := IsCarried.refl X
  refine LinearMap.ext fun x => (renumber r R' Y).injective ?_
  rw [h', ← rangeValue_rangeValue r D hD₀ K M K' (by rw [hE, hE', Class.id_vcomp]),
    rangeValue_rangeValue r D hD₀ M L' L₁ (by rw [hE, hW, hW', Class.id_vcomp]),
    ← renumber_refl r R₀ Y (rangeValue k r D K Y x),
    rangeValue_renumber r D hD₀ R₀ R₂ L L₁ rfl, ← h]
  exact (renumber_renumber r R R₂ R' (fun a => by simp) Y (φ x)).symm

omit [Fintype ι] in
/-- The value for another numbering of the second surface. -/
theorem IsClassValue.renumber_comp {φ} (h : IsClassValue r D T T' c Y φ)
    {U : SurfaceTriangulation false S' p} {τ : Vertex T' ≃ Vertex U}
    (R : IsCarried T' U id (Equiv.refl ι) τ) :
    IsClassValue r D T U c Y ((renumber r R Y).toLinearMap ∘ₗ φ) := by
  obtain ⟨X, V, τ₀, R₀, E, W, K, L, hX, hE, hW, h⟩ := h
  refine ⟨X, V, _, (R.symm fun _ => rfl).trans R₀, E, W, K, L, hX, hE, hW, fun x => ?_⟩
  exact (renumber_renumber r R _ R₀ (fun a => by simp) Y (φ x)).trans (h x)

/-- **A triangulated cobordism gives the value of its class.** -/
theorem isClassValue_mk (hD₀ : D.1 ≠ 0) (K : CobordismTriangulation W T T') (Y : ι → Center C) :
    IsClassValue r D T T' (Class.mk W) Y (rangeValue k r D K Y) := by
  obtain ⟨X, hX, hagree, -⟩ := exists_chordFree (categoryDim_ne_zero k D.2 hD₀) ⟨r.1, r.2.1⟩ T
  obtain ⟨E, hE⟩ := (Class.id S).exists_rep
  obtain ⟨K₁⟩ := nonempty_cobordismTriangulation E hagree.symm hX.haveNoCommonChord_right
  obtain ⟨L⟩ := nonempty_cobordismTriangulation W (hagree.trans K.agreeOnCircles)
    hX.haveNoCommonChord
  refine ⟨X, T', _, IsCarried.refl T', E, W, K₁, L, hX, hE, rfl, fun x => ?_⟩
  rw [renumber_refl, rangeValue_rangeValue r D hD₀ K₁ L K (by rw [hE, Class.id_vcomp])]

/-- **The value of the identity is the identity.** -/
theorem isClassValue_id (hD₀ : D.1 ≠ 0) (Y : ι → Center C) :
    IsClassValue r D T T (Class.id S) Y LinearMap.id := by
  obtain ⟨X, hX, hagree, hequiv⟩ :=
    exists_chordFree (categoryDim_ne_zero k D.2 hD₀) ⟨r.1, r.2.1⟩ T
  obtain ⟨e⟩ := hequiv Y
  obtain ⟨E, hE⟩ := (Class.id S).exists_rep
  obtain ⟨K⟩ := nonempty_cobordismTriangulation E hagree.symm hX.haveNoCommonChord_right
  obtain ⟨L⟩ := nonempty_cobordismTriangulation E hagree hX.haveNoCommonChord
  obtain ⟨M⟩ := nonempty_cobordismTriangulation E (SurfaceTriangulation.AgreeOnCircles.refl X)
    hX.haveNoCommonChord
  refine ⟨X, T, _, IsCarried.refl T, E, E, K, L, hX, hE, hE, fun x => ?_⟩
  have hKL : ∀ x, rangeValue k r D K Y (rangeValue k r D L Y x) = x := fun x => by
    rw [rangeValue_rangeValue r D hD₀ L K M (by rw [hE, Class.id_vcomp])]
    exact LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_eq_id k r D hD₀ M
      (Pieces.projector_comp_map_identity k r D hD₀ hE M Y)) x
  have := finiteDimensional_projectorRange k X.closure Y ⟨r.1, r.2.1⟩
  have hinj : Injective (rangeValue k r D L Y) := LeftInverse.injective hKL
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective
    (f := e.symm.toLinearMap ∘ₗ rangeValue k r D L Y) (e.symm.injective.comp hinj) (e.symm x)
  obtain rfl : rangeValue k r D L Y y = x := e.symm.injective hy
  rw [hKL]
  exact renumber_refl r _ Y _

omit [Fintype ι] in
/-- **Triangulations that follow one pattern have values of all classes.** -/
theorem exists_isClassValue (hD₀ : D.1 ≠ 0) {B : TriangulationB N.carrier} (h : Follows T B)
    (h' : Follows T' B) (c : Class S S') (Y : ι → Center C) :
    ∃ φ, IsClassValue r D T T' c Y φ := by
  obtain ⟨X, hX, hagree, -⟩ := exists_chordFree (categoryDim_ne_zero k D.2 hD₀) ⟨r.1, r.2.1⟩ T
  obtain ⟨U, τ, R, hU⟩ := h'.exists_agree h
  obtain ⟨E, hE⟩ := (Class.id S).exists_rep
  obtain ⟨W, hW⟩ := c.exists_rep
  obtain ⟨K⟩ := nonempty_cobordismTriangulation E hagree.symm hX.haveNoCommonChord_right
  obtain ⟨L⟩ := nonempty_cobordismTriangulation W (hagree.trans hU.symm) hX.haveNoCommonChord
  exact ⟨(renumber r R Y).symm.toLinearMap ∘ₗ rangeValue k r D L Y ∘ₗ rangeValue k r D K Y, X, U, τ,
    R, E, W, K, L, hX, hE, hW, fun x => (renumber r R Y).apply_symm_apply _⟩

/-- **The values compose.** -/
theorem IsClassValue.comp (hD₀ : D.1 ≠ 0) {c' : Class S' S''} {φ φ'}
    (h : IsClassValue r D T T' c Y φ) (h' : IsClassValue r D T' T'' c' Y φ') :
    IsClassValue r D T T'' (Class.vcomp c c') Y (φ' ∘ₗ φ) := by
  obtain ⟨X, U, τ, R, E, W, K, L, hX, hE, hW, h⟩ := h
  obtain ⟨X', U', τ', R', E', W', K', L', hX', hE', hW', h'⟩ := h'
  obtain ⟨X₁, τ₁, R₁, h₁⟩ := R.exists_agree (ν := id) (fun _ => rfl) Function.bijective_id
    K'.agreeOnCircles.symm (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    fun _ => rfl
  obtain ⟨U₁, τ₂, R₂, h₂⟩ := R₁.exists_agree (ν := id) (fun _ => rfl) Function.bijective_id
    L'.agreeOnCircles.symm (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    fun _ => rfl
  have hX₁ := R₁.isChordFree (ν := id) (fun _ => rfl) Function.surjective_id hX'
  obtain ⟨V, hV⟩ := (Class.vcomp c c').exists_rep
  obtain ⟨K₁⟩ := nonempty_cobordismTriangulation E' h₁.symm hX₁.haveNoCommonChord_right
  obtain ⟨L₁⟩ := nonempty_cobordismTriangulation W' h₂.symm hX₁.haveNoCommonChord
  have hagree := L.agreeOnCircles.trans h₁.symm
  obtain ⟨M⟩ := nonempty_cobordismTriangulation W hagree hX.haveNoCommonChord
  obtain ⟨M'⟩ := nonempty_cobordismTriangulation V (hagree.trans h₂.symm) hX.haveNoCommonChord
  refine ⟨X, U₁, _, R'.trans R₂, E, V, K, M', hX, hE, hV, fun x => ?_⟩
  rw [← rangeValue_rangeValue r D hD₀ M L₁ M' (by rw [hW, hW', hV]),
    ← rangeValue_rangeValue r D hD₀ L K₁ M (by rw [hE', Class.vcomp_id]), ← h,
    rangeValue_renumber r D hD₀ R R₁ K' K₁ rfl, rangeValue_renumber r D hD₀ R₁ R₂ L' L₁ rfl, ← h']
  exact (renumber_renumber r R' R₂ (R'.trans R₂) (fun _ => rfl) Y _).symm

/-- The value through the cylinder and a given cobordism. -/
theorem IsClassValue.exists_route (hD₀ : D.1 ≠ 0) {φ} (h : IsClassValue r D T T' (Class.mk W) Y φ) :
    ∃ (X : SurfaceTriangulation false S p) (U : SurfaceTriangulation false S' p)
      (τ : Vertex T' ≃ Vertex U) (R : IsCarried T' U id (Equiv.refl ι) τ)
      (K : CobordismTriangulation (TwoBordism.cylinder S) T X) (L : CobordismTriangulation W X U),
      X.IsChordFree ∧ (renumber r R Y).toLinearMap ∘ₗ φ =
        rangeValue k r D L Y ∘ₗ rangeValue k r D K Y := by
  obtain ⟨X, U, τ, R, E, V, K, L, hX, hE, hV, h⟩ := h
  obtain ⟨K'⟩ := nonempty_cobordismTriangulation (TwoBordism.cylinder S) K.agreeOnCircles
    hX.haveNoCommonChord_right
  obtain ⟨L'⟩ := nonempty_cobordismTriangulation W L.agreeOnCircles hX.haveNoCommonChord
  refine ⟨X, U, τ, R, K', L', hX, ?_⟩
  rw [ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀ hV.symm L' L,
    ShortProofs.TuraevViro.rangeValue_eq_of_mk_eq_mk k r D hD₀ hE.symm K' K]
  exact LinearMap.ext h

end Route

section Moved

variable {N N₁ : BordismB.ClosedOrientedManifold 1} {g : OrientedDiffeo N N₁}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {p : ι → N.carrier} {p₁ : ι' → N₁.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {Φ : CollarDiffeo (S.readOut g) S₁} {Φ' : CollarDiffeo (S'.readOut g) S₁'}
  {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p}
  {T₁ : SurfaceTriangulation false S₁ p₁} {T₁' : SurfaceTriangulation false S₁' p₁} {e : ι ≃ ι'}
  {τ : Vertex T ≃ Vertex T₁} {τ' : Vertex T' ≃ Vertex T₁'} {c : Class S S'} {Y : ι' → Center C}

/-- **The values commute with relabellings along diffeomorphisms.** -/
theorem IsClassValue.move (hD₀ : D.1 ≠ 0) {φ φ₁} (h : IsClassValue r D T T' c (Y ∘ e) φ)
    (R : IsCarried T T₁ Φ.toDiffeomorph e τ) (R' : IsCarried T' T₁' Φ'.toDiffeomorph e τ')
    (hφ : ∀ x, φ₁ (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y (φ x)) :
    IsClassValue r D T₁ T₁' (moveClass Φ Φ' c) Y φ₁ := by
  obtain ⟨X, U, τ₀, R₀, E, W, K, L, hX, hE, hW, h⟩ := h
  obtain ⟨X₁, τ₁, R₁, h₁⟩ := R.exists_agree (collarDiffeo_outCollar Φ) g.1.bijective
    K.agreeOnCircles.symm Φ.toDiffeomorph Φ.preserves (collarDiffeo_outCollar Φ)
  obtain ⟨U₁, τ₂, R₂, h₂⟩ := R₁.exists_agree (collarDiffeo_outCollar Φ) g.1.bijective
    L.agreeOnCircles.symm Φ'.toDiffeomorph Φ'.preserves (collarDiffeo_outCollar Φ')
  have hX₁ := R₁.isChordFree (collarDiffeo_outCollar Φ) g.1.surjective hX
  have R₃ : IsCarried T₁' U₁ id (Equiv.refl ι') (τ'.symm.trans (τ₀.trans τ₂)) :=
    ((R'.symm Φ'.toDiffeomorph.symm_apply_apply).trans (R₀.trans R₂)).congr
      (fun x => (Φ'.toDiffeomorph.apply_symm_apply x).symm) fun a => (e.apply_symm_apply a).symm
  have R₄ : IsCarried T' U₁ Φ'.toDiffeomorph e (τ₀.trans τ₂) :=
    (R₀.trans R₂).congr (fun _ => rfl) fun _ => rfl
  obtain ⟨E₁, hE₁⟩ := (Class.id S₁).exists_rep
  obtain ⟨W₁, hW₁⟩ := (moveClass Φ Φ' c).exists_rep
  obtain ⟨K₁⟩ := nonempty_cobordismTriangulation E₁ h₁.symm hX₁.haveNoCommonChord_right
  obtain ⟨L₁⟩ := nonempty_cobordismTriangulation W₁ h₂.symm hX₁.haveNoCommonChord
  refine ⟨X₁, U₁, _, R₃, E₁, W₁, K₁, L₁, hX₁, hE₁, hW₁, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y).surjective x
  rw [hφ, rangeValue_move r D hD₀ K K₁ R R₁ (by rw [hE₁, hE, moveClass_id]),
    rangeValue_move r D hD₀ L L₁ R₁ R₂ (by rw [hW₁, hW]), ← h]
  exact (renumber_rangeRelabel r R' R₃ R₄ (fun a => by simp) Y _).trans
    (rangeRelabel_renumber r R₄ R₀ R₂ (fun _ => rfl) Y _).symm

end Moved

section Union

variable {N N₁ N₂ : BordismB.ClosedOrientedManifold 1} {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁]
  [Fintype ι₂] {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ S₂' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'}
  {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p}
  {T₁ : SurfaceTriangulation false S₁ p₁} {T₁' : SurfaceTriangulation false S₁' p₁}
  {T₂ : SurfaceTriangulation false S₂ p₂} {T₂' : SurfaceTriangulation false S₂' p₂}
  {i₁ : Vertex T₁ → Vertex T} {i₂ : Vertex T₂ → Vertex T} {i₁' : Vertex T₁' → Vertex T'}
  {i₂' : Vertex T₂' → Vertex T'} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
  {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier} {Y : ι → Center C}

/-- **The value of a disjoint union is the tensor product of the values.** -/
theorem IsClassValue.union (hD₀ : D.1 ≠ 0) (hW : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation qS)
    (hq' : (S₁'.orientation.sum S₂'.orientation).Preserves S'.orientation qS')
    (hT : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂) (hT' : IsSumSurface T' T₁' T₂' qS' i₁' i₂' j₁ j₂)
    {φ φ₁ φ₂} (h₁ : IsClassValue r D T₁ T₁' (Class.mk W₁) (Y ∘ j₁) φ₁)
    (h₂ : IsClassValue r D T₂ T₂' (Class.mk W₂) (Y ∘ j₂) φ₂)
    (hφ : ∀ x, φ (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ x) =
      hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ (TensorProduct.map φ₁ φ₂ x)) :
    IsClassValue r D T T' (Class.mk W) Y φ := by
  obtain ⟨X₁, U₁, τ₁, R₁, K₁, L₁, hX₁, h₁⟩ := h₁.exists_route r D hD₀
  obtain ⟨X₂, U₂, τ₂, R₂, K₂, L₂, hX₂, h₂⟩ := h₂.exists_route r D hD₀
  obtain ⟨X, a₁, a₂, hX, K, hK⟩ := ShortProofs.TuraevViro.exists_sumTarget r D
    (ShortProofs.TuraevViro.isSumBordism_cylinder qS hq hW.surjective hW.source_outCollar_left
      hW.source_outCollar_right) hq hT K₁ K₂
  obtain ⟨U, b₁, b₂, hU, L, hL⟩ := ShortProofs.TuraevViro.exists_sumTarget r D hW hq' hX L₁ L₂
  obtain ⟨τ, R, hτ₁, hτ₂⟩ := IsCarried.exists_union hT' hU hW.surjective hW.target_outCollar_left
    hW.target_outCollar_right R₁ R₂
  refine ⟨X, U, τ, R, _, W, K, L, hX.isChordFree hW.source_outCollar_left hW.source_outCollar_right
    hW.surjective hX₁ hX₂, rfl, rfl, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).surjective x
  refine (congrArg (renumber r R Y) (hφ x)).trans
    ((renumber_rangeUnion r hT' hU R R₁ R₂ hτ₁ hτ₂ Y _).trans ?_)
  refine Eq.trans ?_ ((congrArg (rangeValue k r D L Y) (LinearMap.congr_fun (hK Y) x)).trans
    (LinearMap.congr_fun (hL Y) _)).symm
  refine congrArg (hU.closure.rangeUnion k Y ⟨r.1, r.2.1⟩) ?_
  exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) x).symm.trans
    ((congrArg₂ (fun f g => TensorProduct.map f g x) h₁ h₂).trans
      (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) x))

end Union

section Values

variable {N : BordismB.ClosedOrientedManifold 1} {ι : Type} {p : ι → N.carrier}
  {B : TriangulationB N.carrier} {S S' S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p}
  {T'' : SurfaceTriangulation false S'' p}

open Classical in
/-- The value of a class of cobordisms between surfaces that follow one pattern (zero, when the
dimension of `C` vanishes). -/
def classValue (h : Follows T B) (h' : Follows T' B) (c : Class S S') (Y : ι → Center C) :
    LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
      LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩) :=
  if hD₀ : D.1 ≠ 0 then (exists_isClassValue r D hD₀ h h' c Y).choose else 0

variable (hD₀ : D.1 ≠ 0) (h : Follows T B) (h' : Follows T' B) (h'' : Follows T'' B)
  (Y : ι → Center C)

include hD₀ in
/-- The value is one. -/
theorem isClassValue_classValue (c : Class S S') :
    IsClassValue r D T T' c Y (classValue r D h h' c Y) := by
  rw [classValue, dif_pos hD₀]
  exact (exists_isClassValue r D hD₀ h h' c Y).choose_spec

variable [Fintype ι]

include hD₀ in
/-- The value of the class of a triangulated cobordism. -/
theorem classValue_mk {W : TwoBordism S S'} (K : CobordismTriangulation W T T') :
    classValue r D h h' (Class.mk W) Y = rangeValue k r D K Y :=
  (isClassValue_classValue r D hD₀ h h' Y _).unique r D hD₀ (isClassValue_mk r D hD₀ K Y)

include hD₀ in
/-- The values compose. -/
theorem classValue_comp {c : Class S S'} {c' : Class S' S''} {c'' : Class S S''}
    (hc : Class.IsVComp c c' c'') :
    classValue r D h' h'' c' Y ∘ₗ classValue r D h h' c Y = classValue r D h h'' c'' Y := by
  obtain rfl := hc.eq_vcomp
  exact ((isClassValue_classValue r D hD₀ h h' Y c).comp r D hD₀
    (isClassValue_classValue r D hD₀ h' h'' Y c')).unique r D hD₀
      (isClassValue_classValue r D hD₀ h h'' Y _)

include hD₀ in
/-- The value of the identity. -/
theorem classValue_id : classValue r D h h (Class.id S) Y = LinearMap.id :=
  (isClassValue_classValue r D hD₀ h h Y _).unique r D hD₀ (isClassValue_id r D hD₀ Y)

include hD₀ in
/-- The identity acts as a renumbering. -/
theorem classValue_renumber {U : SurfaceTriangulation false S p} (hU : Follows U B)
    {τ : Vertex T ≃ Vertex U} (R : IsCarried T U id (Equiv.refl ι) τ) (x) :
    classValue r D h hU (Class.id S) Y x = R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x :=
  LinearMap.congr_fun ((isClassValue_classValue r D hD₀ h hU Y _).unique r D hD₀
    ((isClassValue_id r D hD₀ Y).renumber_comp r D R)) x

section Moved

variable {N₁ : BordismB.ClosedOrientedManifold 1} {g : OrientedDiffeo N N₁} {ι' : Type} [Fintype ι']
  {p₁ : ι' → N₁.carrier} {B₁ : TriangulationB N₁.carrier}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {T₁ : SurfaceTriangulation false S₁ p₁} {T₁' : SurfaceTriangulation false S₁' p₁}
  {Φ : CollarDiffeo (S.readOut g) S₁} {Φ' : CollarDiffeo (S'.readOut g) S₁'} {e : ι ≃ ι'}
  {τ : Vertex T ≃ Vertex T₁} {τ' : Vertex T' ≃ Vertex T₁'}

include hD₀ in
/-- **The values commute with relabellings along diffeomorphisms.** -/
theorem classValue_rangeRelabel (h₁ : Follows T₁ B₁) (h₁' : Follows T₁' B₁)
    (R : IsCarried T T₁ Φ.toDiffeomorph e τ) (R' : IsCarried T' T₁' Φ'.toDiffeomorph e τ')
    (c : Class S S') (Y : ι' → Center C) (x) :
    classValue r D h₁ h₁' (moveClass Φ Φ' c) Y (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y (classValue r D h h' c (Y ∘ e) x) := by
  let φ := (R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y).toLinearMap ∘ₗ
    classValue r D h h' c (Y ∘ e) ∘ₗ (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y).symm.toLinearMap
  have hφ (x) : φ (R.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y (classValue r D h h' c (Y ∘ e) x) :=
    congrArg (fun y => R'.relabelling.rangeRelabel k ⟨r.1, r.2.1⟩ Y
      (classValue r D h h' c (Y ∘ e) y)) (LinearEquiv.symm_apply_apply _ x)
  exact (LinearMap.congr_fun ((isClassValue_classValue r D hD₀ h₁ h₁' Y _).unique r D hD₀
    ((isClassValue_classValue r D hD₀ h h' (Y ∘ e) c).move r D hD₀ R R' hφ)) _).trans (hφ x)

end Moved

section Union

variable {N₁ N₂ : BordismB.ClosedOrientedManifold 1} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier} {B₁ : TriangulationB N₁.carrier}
  {B₂ : TriangulationB N₂.carrier}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ S₂' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'}
  {T₁ : SurfaceTriangulation false S₁ p₁} {T₁' : SurfaceTriangulation false S₁' p₁}
  {T₂ : SurfaceTriangulation false S₂ p₂} {T₂' : SurfaceTriangulation false S₂' p₂}
  {i₁ : Vertex T₁ → Vertex T} {i₂ : Vertex T₂ → Vertex T} {i₁' : Vertex T₁' → Vertex T'}
  {i₂' : Vertex T₂' → Vertex T'} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
  {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}

include hD₀ in
/-- **The value of a disjoint union is the tensor product of the values.** -/
theorem classValue_union (hW : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation qS)
    (hq' : (S₁'.orientation.sum S₂'.orientation).Preserves S'.orientation qS')
    (hT : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂) (hT' : IsSumSurface T' T₁' T₂' qS' i₁' i₂' j₁ j₂)
    (h₁ : Follows T₁ B₁) (h₁' : Follows T₁' B₁) (h₂ : Follows T₂ B₂) (h₂' : Follows T₂' B₂) (x) :
    classValue r D h h' (Class.mk W) Y (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ x) =
      hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ (TensorProduct.map
        (classValue r D h₁ h₁' (Class.mk W₁) (Y ∘ j₁))
        (classValue r D h₂ h₂' (Class.mk W₂) (Y ∘ j₂)) x) := by
  let φ := (hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
    TensorProduct.map (classValue r D h₁ h₁' (Class.mk W₁) (Y ∘ j₁))
      (classValue r D h₂ h₂' (Class.mk W₂) (Y ∘ j₂)) ∘ₗ
        (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).symm.toLinearMap
  have hφ (x) : φ (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ x) =
      hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ (TensorProduct.map
        (classValue r D h₁ h₁' (Class.mk W₁) (Y ∘ j₁))
        (classValue r D h₂ h₂' (Class.mk W₂) (Y ∘ j₂)) x) :=
    congrArg (fun y => hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩ (TensorProduct.map
      (classValue r D h₁ h₁' (Class.mk W₁) (Y ∘ j₁))
      (classValue r D h₂ h₂' (Class.mk W₂) (Y ∘ j₂)) y)) (LinearEquiv.symm_apply_apply _ x)
  exact (LinearMap.congr_fun ((isClassValue_classValue r D hD₀ h h' Y _).unique r D hD₀
    (IsClassValue.union r D hD₀ hW hq hq' hT hT'
      (isClassValue_classValue r D hD₀ h₁ h₁' (Y ∘ j₁) _)
      (isClassValue_classValue r D hD₀ h₂ h₂' (Y ∘ j₂) _) hφ)) _).trans (hφ x)

end Union

end Values

end ShortProofs.TuraevViroExtended.Vectors
