/-
Tests for isomorphic domain walls.
-/
import Canon.DefectTQFT.Walls.SphereStates.Sanity
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.LabelSum
import Canon.Lemmas.RefinedNotions.ComplexWalls
import Canon.TensorCat.SurfaceDefects.DomainWalls

/-!
# Tests for isomorphic domain walls

* If the points between lines are the maps of bimodules, isomorphic walls are walls that are
  equivalent in the bicategory of labels.
* So it is in theories where graphical calculus does not change the maps of bordisms and the solid
  ball with a coupon gives the states of a sphere with two punctures, as in every theory over an
  algebraically closed field.
* In complex vector spaces, which have theories, the transparent wall is isomorphic to the wall of
  the matrices, whose algebra is larger.  It is isomorphic neither to the wall of the pairs nor to
  that of the zero algebra.
* Points must cancel: if all of them are doublings, no nonzero line is isomorphic to itself.
-/

namespace RefinedNotions.DomainWallsSanity

universe v u

open CategoryTheory Limits MonoidalCategory MonObj DefectTQFT DGGPR Supplements TensorCat
open FurtherTheorems.GeneralisedOrbifolds

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B] {F G : WallLabel A B}

/-- Whatever the points are: if a line is isomorphic to another, so is the other to it. -/
theorem areIsomorphicLines_symm {points : ∀ X Y : Bimod F.mon G.mon, Set (X.X ⟶ Y.X)}
    {X Y : Bimod F.mon G.mon} (h : AreIsomorphicLines points X Y) : AreIsomorphicLines points Y X :=
  have ⟨p, h, h'⟩ := h
  ⟨p.symm, h', h⟩

/-- If the points are the maps of bimodules, isomorphic lines are isomorphic bimodules. -/
theorem areIsomorphicLines_iff {X Y : Bimod F.mon G.mon} :
    AreIsomorphicLines (fun _ _ => Set.range Bimod.Hom.hom) X Y ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨p, ⟨f, hf⟩, ⟨g, hg⟩⟩
    exact ⟨⟨f, g, Bimod.hom_ext _ _ (by simp [hf, hg]), Bimod.hom_ext _ _ (by simp [hf, hg])⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.hom, e.inv.hom, by simp [← Bimod.comp_hom'], by simp [← Bimod.comp_hom']⟩,
      ⟨e.hom, rfl⟩, ⟨e.inv, rfl⟩⟩

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Whatever the points are: if a wall is isomorphic to another, so is the other to it. -/
theorem areIsomorphicBy_symm
    {points : ∀ {F G : WallLabel A B} (X Y : Bimod F.mon G.mon), Set (X.X ⟶ Y.X)}
    (h : AreIsomorphicBy points F G) : AreIsomorphicBy points G F :=
  have ⟨X, Y, h, h'⟩ := h
  ⟨Y, X, h', h⟩

/-- With more points more walls are isomorphic. -/
theorem areIsomorphicBy_mono
    {points points' : ∀ {F G : WallLabel A B} (X Y : Bimod F.mon G.mon), Set (X.X ⟶ Y.X)}
    (hp : ∀ {F G : WallLabel A B} (X Y : Bimod F.mon G.mon), points X Y ⊆ points' X Y)
    (h : AreIsomorphicBy points F G) : AreIsomorphicBy points' F G :=
  have ⟨X, Y, ⟨p, h₁, h₂⟩, ⟨q, h₃, h₄⟩⟩ := h
  ⟨X, Y, ⟨p, hp _ _ h₁, hp _ _ h₂⟩, ⟨q, hp _ _ h₃, hp _ _ h₄⟩⟩

/-- **If the points are the maps of bimodules**, isomorphic walls are walls that are equivalent in
the bicategory of labels, that is Morita equivalent. -/
theorem areIsomorphicBy_iff : AreIsomorphicBy (fun _ _ => Set.range Bimod.Hom.hom) F G ↔
    Nonempty (Bicategory.Equivalence F G) := by
  constructor
  · rintro ⟨X, Y, h, h'⟩
    obtain ⟨e⟩ := areIsomorphicLines_iff.1 h
    obtain ⟨e'⟩ := areIsomorphicLines_iff.1 h'
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (ObjectProperty.isoMk _ e).symm
      (ObjectProperty.isoMk _ e')⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, e.inv, areIsomorphicLines_iff.2 ⟨(ObjectProperty.ι _).mapIso e.unit.symm⟩,
      areIsomorphicLines_iff.2 ⟨(ObjectProperty.ι _).mapIso e.counit⟩⟩

section Theory

variable {k : Type v} [Field k] [Preadditive E] [Linear k E] {θ : 𝟭 E ≅ 𝟭 E} {r : k}
  (Z : RTTheory k θ r)
  (h : ∀ {S S' : DecoratedSurface E} (M M' : DecoratedCobordism S S'),
    IsEqualInCalculus k θ M M' → Z.map M = Z.map M')

include h

/-- **In a theory** where graphical calculus does not change the maps of bordisms, isomorphic walls
are equivalent in the bicategory of labels. -/
theorem nonempty_equivalence (hFG : AreIsomorphicWalls Z F G) :
    Nonempty (Bicategory.Equivalence F G) :=
  areIsomorphicBy_iff.1 (areIsomorphicBy_mono (fun _ _ f hf =>
    have h := SphereStatesSanity.commutes_of_mem_sphereStates Z h hf
    ⟨⟨f, h.1.symm, h.2.symm⟩, rfl⟩) hFG)

/-- **The converse** holds if moreover the solid ball with a coupon in it gives the states of a
sphere with two punctures. -/
theorem areIsomorphicWalls_of_equivalence (ball : BallModel)
    (hball : ∀ X Y : E, Function.Bijective fun f : X ⟶ Y => fillingVector Z.map Z.unit
      (ball.filling (.coupon (.of (X, true)) (.of (Y, true)) f) (.id _)))
    (e : Bicategory.Equivalence F G) : AreIsomorphicWalls Z F G := by
  refine areIsomorphicBy_mono (fun X Y f hf => ?_) (areIsomorphicBy_iff.2 ⟨e⟩)
  obtain ⟨f, rfl⟩ := hf
  exact (SphereStatesSanity.mem_sphereStates_iff Z h ball (hball _ _) f.hom).2
    ⟨f.left_act_hom.symm, f.right_act_hom.symm⟩

end Theory

end General

section Complex

open ComplexLabels ComplexWalls

attribute [local instance] ComplexLabels.pivotal FrobeniusObj.instTensorUnit

/-- **The points must cancel.**  If all points are doublings then no nonzero line is isomorphic to
itself, here on the transparent wall. -/
theorem not_areIsomorphicLines_doublings (X : Bimod unitLabel.mon unitLabel.mon)
    (hX : ¬ IsZero X.X) : ¬ AreIsomorphicLines
      (fun X Y => {f : X.X ⟶ Y.X | ∃ e : X.X = Y.X, f = (2 : ℂ) • eqToHom e}) X X := by
  rintro ⟨p, ⟨_, hp⟩, ⟨_, hp'⟩⟩
  have h := p.hom_inv_id
  rw [hp, hp'] at h
  refine hX ((IsZero.iff_id_eq_zero _).2 ?_)
  have h' : (3 : ℂ) • 𝟙 X.X = 0 := by
    have h3 : (2 : ℂ) • (2 : ℂ) • 𝟙 X.X = 𝟙 X.X := by simpa using h
    rw [smul_smul, ← sub_eq_zero] at h3
    rw [← h3, show (2 * 2 : ℂ) = 3 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]
  exact (smul_eq_zero.1 h').resolve_left (by norm_num)

/-- The field has no idempotent maps but zero and the identity. -/
theorem eq_zero_or_eq_id (e : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 _ := by
  let g : ℂ →ₗ[ℂ] ℂ := e.hom.hom
  have h : g 1 * g 1 = g 1 := (g.map_smul (g 1) 1).symm.trans
    ((congrArg g (_root_.mul_one (g 1))).trans (congrArg (fun t => t.hom.hom (1 : ℂ)) he))
  exact (IsIdempotentElem.iff_eq_zero_or_one.1 h).imp (fun h => FGModuleCat.hom_ext (LinearMap.ext_ring h))
    fun h => FGModuleCat.hom_ext (LinearMap.ext_ring h)

variable {r : ℂ} (Z : RTTheory ℂ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) r)
  (h : ∀ {S S' : DecoratedSurface (FGModuleCat.{0} ℂ)} (M M' : DecoratedCobordism S S'),
    IsEqualInCalculus ℂ (Iso.refl _) M M' → Z.map M = Z.map M')

include h

/-- **The wall of the matrices is isomorphic to the transparent wall**, through the row vectors and
the column vectors, though its algebra is larger. -/
theorem areIsomorphicWalls_matrices (ball : BallModel)
    (hball : ∀ X Y : FGModuleCat.{0} ℂ, Function.Bijective fun f : X ⟶ Y =>
      fillingVector Z.map Z.unit
        (ball.filling (.coupon (.of (X, true)) (.of (Y, true)) f) (.id _))) :
    AreIsomorphicWalls Z unitLabel matricesLabel :=
  areIsomorphicWalls_of_equivalence Z h ball hball equivalence

/-- **The wall of the pairs is not isomorphic to the transparent wall.** -/
theorem not_areIsomorphicWalls_pairs : ¬ AreIsomorphicWalls Z unitLabel pairsLabel := by
  intro hZ
  let a : Fin 2 → ℂ := ![1, 0]
  have h1 := Walls.forall_idempotent_of_wallLabel_equivalence (nonempty_equivalence Z h hZ)
    (fun e _ => eq_zero_or_eq_id e) (FGModuleCat.ofHom (LinearMap.mulLeft ℂ a))
    ⟨FGModuleCat.hom_ext (TensorProduct.ext' fun x y : Fin 2 → ℂ => mul_left_comm x a y),
      FGModuleCat.hom_ext (TensorProduct.ext' fun x y : Fin 2 → ℂ => _root_.mul_assoc a x y)⟩
    (FGModuleCat.hom_ext (LinearMap.ext fun v : Fin 2 → ℂ => by
      change a * (a * v) = a * v
      ext i
      fin_cases i <;> simp [a]))
  have h2 := h1.imp (congrArg fun f => f.hom.hom (1 : Fin 2 → ℂ))
    (congrArg fun f => f.hom.hom (1 : Fin 2 → ℂ))
  change a * 1 = 0 ∨ a * 1 = 1 at h2
  simp [a, funext_iff] at h2

/-- **The wall of the zero algebra is not isomorphic to the transparent wall.** -/
theorem not_areIsomorphicWalls_zero : ¬ AreIsomorphicWalls Z unitLabel zeroLabel := fun hZ =>
  Walls.not_isZero_of_wallLabel_equivalence (nonempty_equivalence Z h hZ) not_isZero_unit
    isZero_zeroSpace

end Complex

end RefinedNotions.DomainWallsSanity
