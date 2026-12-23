/-
The spaces of triangulations that agree on the circles.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.SubdividedSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.TuraevViro.ExtendedTheory

/-!
# The spaces of triangulations that agree on the circles

Every triangulated extended surface has, on the same surface, a chord-free triangulation that
agrees with it on the circles and has an isomorphic space: subdivide its chords one by one.  Two
chord-free ones that agree are the ends of cylinders in both directions, whose state sums are
inverse to each other on the spaces.  So all triangulations of one surface that agree on the
circles have isomorphic spaces.

## Main results

* `ShortProofs.TuraevViroExtended.exists_chordFree`: the chord-free triangulation.
* `ShortProofs.TuraevViroExtended.nonempty_range_equiv_of_agreeOnCircles`: the isomorphism.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section ChordFree

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}

/-- **Every triangulation has a chord-free one that agrees with it on the circles and has an
isomorphic space.** -/
theorem exists_chordFree
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (T : SurfaceTriangulation reversed S p) :
    ∃ T₁ : SurfaceTriangulation reversed S p, T₁.IsChordFree ∧ T₁.AgreeOnCircles T ∧
      ∀ Y : ι → Center C, Nonempty (LinearMap.range (T₁.closure.projector k Y r) ≃ₗ[k]
        LinearMap.range (T.closure.projector k Y r)) := by
  induction h : (chords T).ncard using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    rcases Set.eq_empty_or_nonempty (chords T) with he | ⟨σ, hσ⟩
    · exact ⟨T, isChordFree_of_chords_eq_empty T he, .refl T, fun Y => ⟨LinearEquiv.refl k _⟩⟩
    obtain ⟨T', hagree, hlt, hequiv⟩ := exists_subdivision k hdim r hσ
    obtain ⟨T₁, hfree, hagree₁, hequiv₁⟩ := ih _ (h ▸ hlt) T' rfl
    refine ⟨T₁, hfree, hagree₁.trans hagree, fun Y => ?_⟩
    obtain ⟨e₁⟩ := hequiv₁ Y
    obtain ⟨e⟩ := hequiv Y
    exact ⟨e₁.trans e⟩

end ChordFree

variable
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **Triangulations of one surface that agree on the circles have isomorphic spaces**, when
cobordisms between triangulations without common chord are triangulated and the state sums
compose, commute with the operators of the cylinders and are absorbed by them on identity
classes. -/
theorem nonempty_range_equiv_of_agreeOnCircles (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (W : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation W T T'))
    (hcomp : ∀ {n : ℕ}
      {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {η : f ⟶ f'} {η' : f' ⟶ f''}
      {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''},
      TwoBordism.Class.mk W = η → TwoBordism.Class.mk W' = η' →
      TwoBordism.Class.mk W'' = η ≫ η' →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)}
        {T'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
        (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {T₁ T : SurfaceTriangulation false f (markedPoint n)} (hT₁ : T₁.IsChordFree)
    (hagree : T₁.AgreeOnCircles T) (Y : Fin n → Center C) :
    Nonempty (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
      LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)) := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  obtain ⟨T₂, hT₂, hagree₂, hequiv⟩ := exists_chordFree hdim ⟨r.1, r.2.1⟩ T
  obtain ⟨e⟩ := hequiv Y
  obtain ⟨W, hW⟩ := Quot.exists_rep (𝟙 f : f ⟶ f)
  -- the state sum of a cylinder between the spaces
  have hmem : ∀ {A B : SurfaceTriangulation false f (markedPoint n)}
      (K : CobordismTriangulation W A B),
      ∀ a ∈ LinearMap.range (A.closure.projector k Y ⟨r.1, r.2.1⟩),
        K.relative.map k Y r D a ∈ LinearMap.range (B.closure.projector k Y ⟨r.1, r.2.1⟩) := by
    rintro A B K _ ⟨a, rfl⟩
    exact ⟨K.relative.map k Y r D a, LinearMap.congr_fun (hproj K Y) a⟩
  -- one followed by one back is the identity
  have hfix : ∀ {A B : SurfaceTriangulation false f (markedPoint n)}, A.IsChordFree →
      ∀ (K : CobordismTriangulation W A B) (K' : CobordismTriangulation W B A),
        ((K'.relative.map k Y r D).restrict (hmem K')) ∘ₗ
          ((K.relative.map k Y r D).restrict (hmem K)) = LinearMap.id := by
    intro A B hA K K'
    obtain ⟨K₀⟩ := hexists W (SurfaceTriangulation.AgreeOnCircles.refl A) hA.haveNoCommonChord
    have h := hcomp hW hW (hW.trans (Category.id_comp _).symm) K K' K₀ Y
    refine LinearMap.ext fun a => Subtype.ext ?_
    refine ((mem_range_projector_iff k _ _ hdim Y _).1
      (hmem K' _ (hmem K _ a.2))).symm.trans ?_
    refine (congrArg (A.closure.projector k Y ⟨r.1, r.2.1⟩)
      (LinearMap.congr_fun h a.1).symm).trans ?_
    exact (LinearMap.congr_fun (hid hW K₀ Y) a.1).trans
      ((mem_range_projector_iff k _ _ hdim Y _).1 a.2)
  have h := hagree.trans hagree₂.symm
  obtain ⟨K⟩ := hexists W h hT₁.haveNoCommonChord
  obtain ⟨K'⟩ := hexists W h.symm hT₂.haveNoCommonChord
  let e₁ : LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
      LinearMap.range (T₂.closure.projector k Y ⟨r.1, r.2.1⟩) :=
    LinearEquiv.ofLinearMap ((K.relative.map k Y r D).restrict (hmem K))
      ((K'.relative.map k Y r D).restrict (hmem K')) (hfix hT₂ K' K) (hfix hT₁ K K')
  exact ⟨e₁.trans e⟩

end ShortProofs.TuraevViroExtended
