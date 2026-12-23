import Canon.Other.Proofs.Lemmas.TQFT.Morse.SlabExamples
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CommutativityPants
import Canon.Other.Proofs.Lemmas.TQFT.Surface.EndComponents
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelShape
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten

/-!
# Connected elementary bordisms between circles are the models

Given that a bordism with one critical point is a model beside cylinders, a connected elementary
bordism from two circles to one is the pair of pants, whatever the parametrisation of its ends,
and likewise for the reversed pants and the two discs.

## Main results

* `isElementaryConnected_pantsMulHom` and its three analogues;
* `IsElementaryConnected.eq_pantsMulHom` and its three analogues.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

/-- The pair of pants is connected elementary. -/
theorem isElementaryConnected_pantsMulHom : IsElementaryConnected pantsMulHom :=
  ⟨pantsMul, PantsDomain.connectedSpace_surface, ⟨PantsDomain.height 1,
    PantsDomain.isAdaptedMorseFunction_height_one, fun _ hx _ hy ↦
      (PantsDomain.existsUnique_isCriticalPoint_height one_ne_zero).unique hx hy⟩, rfl⟩

/-- The reversed pair of pants is connected elementary. -/
theorem isElementaryConnected_pantsComulHom : IsElementaryConnected pantsComulHom :=
  ⟨pantsComul, PantsDomain.connectedSpace_surface, ⟨PantsDomain.height (-1),
    PantsDomain.isAdaptedMorseFunction_height_neg_one, fun _ hx _ hy ↦
      (PantsDomain.existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hx hy⟩,
    rfl⟩

/-- The disc out of the circle is connected elementary. -/
theorem isElementaryConnected_discToHom : IsElementaryConnected discToHom :=
  ⟨discTo, UnknotTube.connectedSpace_collaredDisc,
    ⟨_, MorseExample.isAdaptedMorseFunction_discTo, fun _ hx _ hy ↦
      (CollaredDisc.existsUnique_isCriticalPoint_height (neg_ne_zero.2 one_ne_zero)).unique hx hy⟩,
    rfl⟩

/-- The disc into the circle is connected elementary. -/
theorem isElementaryConnected_discFromHom : IsElementaryConnected discFromHom :=
  ⟨discFrom, UnknotTube.connectedSpace_collaredDisc,
    ⟨_, MorseExample.isAdaptedMorseFunction_discFrom, fun _ hx _ hy ↦
      (CollaredDisc.existsUnique_isCriticalPoint_height one_ne_zero).unique hx hy⟩, rfl⟩

/-- A connected bordism is no bordism beside at least one cylinder. -/
theorem not_isBeside_of_connected {X Y M N : Bord 1} {W : Bordism X.manifold Y.manifold}
    [ConnectedSpace W.carrier] {K : Bordism M.manifold N.manifold} [Nonempty K.carrier] {r : ℕ} :
    ¬ IsBeside (r + 1) (Bord.homMk K) (Bord.homMk W) := by
  rintro ⟨_, _, ⟨σ₀, hσ₀, rfl⟩, ⟨σ₁, hσ₁, rfl⟩, e⟩
  obtain ⟨Φ, -, -⟩ := exists_homeomorph_of_homMk_eq e
  have hne : Nonempty (circlePower (r + 1)).manifold.carrier := ⟨Sum.inr (1 : Circle)⟩
  have := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  obtain ⟨x⟩ := hne
  obtain ⟨y⟩ := ‹Nonempty K.carrier›
  have hu := isClopen_range_inl.eq_univ (s := range (Sum.inl :
    _ → ((circlePower (r + 1)).manifold.carrier × Icc (0 : ℝ) 1) ⊕ K.carrier))
    ⟨_, (x, ⟨0, by norm_num⟩), rfl⟩
  obtain ⟨z, hz⟩ := eq_univ_iff_forall.1 hu (Sum.inr y)
  exact Sum.inl_ne_inr hz

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- A connected elementary morphism whose ends have different numbers of circles is a model with
no cylinder beside it, up to diffeomorphisms of the ends. -/
theorem IsElementaryConnected.exists_shape {X Y : Bord 1} {f : X ⟶ Y}
    (hf : IsElementaryConnected f)
    (hne : componentCount X.manifold.carrier ≠ componentCount Y.manifold.carrier) :
    (componentCount X.manifold.carrier = 2 ∧ componentCount Y.manifold.carrier = 1 ∧
      IsBeside 0 pantsMulHom f) ∨
    (componentCount X.manifold.carrier = 1 ∧ componentCount Y.manifold.carrier = 2 ∧
      IsBeside 0 pantsComulHom f) ∨
    (componentCount X.manifold.carrier = 1 ∧ componentCount Y.manifold.carrier = 0 ∧
      IsBeside 0 discToHom f) ∨
    (componentCount X.manifold.carrier = 0 ∧ componentCount Y.manifold.carrier = 1 ∧
      IsBeside 0 discFromHom f) := by
  obtain ⟨W, hc, ⟨g, hg, hu⟩, rfl⟩ := hf
  obtain ⟨g', hg', hmod, -⟩ := Bordism.exists_isStandardMorse_isModification hg isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) finite_empty fun _ _ ↦ notMem_empty _
  have hu' : {w | IsCriticalPoint (collarModel 1) g' w}.Subsingleton := fun x hx y hy ↦
    hu ((hmod.isCriticalPoint_iff x).1 hx) ((hmod.isCriticalPoint_iff y).1 hy)
  rcases hu'.eq_empty_or_singleton with h | ⟨z, h⟩
  · obtain ⟨σ, hσ, e⟩ := exists_ofDiffeomorph_of_noCriticalPoint hg'
      fun z hz ↦ (h ▸ hz : z ∈ (∅ : Set W.carrier))
    exact absurd (componentCount_eq_of_isDiffeoHom (X := X) (Y := Y) ⟨σ, hσ, e⟩) hne
  have : Nonempty pantsMul.carrier := PantsDomain.connectedSpace_surface.toNonempty
  have : Nonempty pantsComul.carrier := PantsDomain.connectedSpace_surface.toNonempty
  have : Nonempty discTo.carrier := UnknotTube.connectedSpace_collaredDisc.toNonempty
  have : Nonempty discFrom.carrier := UnknotTube.connectedSpace_collaredDisc.toNonempty
  obtain ⟨_ | r, hr⟩ := (hmodel hg' h).exists_shape
  · simpa using hr
  · rcases hr with ⟨-, -, hb⟩ | ⟨-, -, hb⟩ | ⟨-, -, hb⟩ | ⟨-, -, hb⟩ <;>
      exact absurd hb (not_isBeside_of_connected (X := X) (Y := Y))

/-- A diffeomorphism of the empty manifold gives the identity. -/
theorem IsDiffeoHom.eq_id_tensorUnit {f : 𝟙_ (Bord 1) ⟶ 𝟙_ (Bord 1)} (hf : IsDiffeoHom f) :
    f = 𝟙 _ := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  exact Bord.ofDiffeomorph_eq_id fun x ↦
    isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x

theorem componentCount_two_circles :
    componentCount (Bord.circle ⊗ Bord.circle).manifold.carrier = 2 :=
  componentCount_circle_disjointUnion_circle

theorem componentCount_tensorUnit : componentCount (𝟙_ (Bord 1)).manifold.carrier = 0 :=
  componentCount_empty

include hmodel in
/-- A connected elementary morphism from two circles to one is the pair of pants. -/
theorem IsElementaryConnected.eq_pantsMulHom {f : Bord.circle ⊗ Bord.circle ⟶ Bord.circle}
    (hf : IsElementaryConnected f) : f = pantsMulHom := by
  have h2 := componentCount_two_circles
  have h1 : componentCount Bord.circle.manifold.carrier = 1 := componentCount_circle
  rcases hf.exists_shape hmodel (by omega) with ⟨-, -, hb⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨a, b, ha, hd, rfl⟩ := exists_eq_of_zero hb
    rw [hd.eq_id_circle, Category.comp_id]
    rcases ha.eq_id_or_braiding with rfl | rfl
    · exact Category.id_comp _
    · exact braiding_comp_pantsMul
  all_goals omega

include hmodel in
/-- A connected elementary morphism from one circle to two is the reversed pair of pants. -/
theorem IsElementaryConnected.eq_pantsComulHom {f : Bord.circle ⟶ Bord.circle ⊗ Bord.circle}
    (hf : IsElementaryConnected f) : f = pantsComulHom := by
  have h2 := componentCount_two_circles
  have h1 : componentCount Bord.circle.manifold.carrier = 1 := componentCount_circle
  rcases hf.exists_shape hmodel (by omega) with ⟨h, -⟩ | ⟨-, -, hb⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · omega
  · obtain ⟨a, b, ha, hd, rfl⟩ := exists_eq_of_zero hb
    rw [ha.eq_id_circle, Category.id_comp]
    rcases hd.eq_id_or_braiding with rfl | rfl
    · exact Category.comp_id _
    · exact pantsComul_comp_braiding
  all_goals omega

include hmodel in
/-- A connected elementary morphism from one circle to none is the disc out of the circle. -/
theorem IsElementaryConnected.eq_discToHom {f : Bord.circle ⟶ 𝟙_ (Bord 1)}
    (hf : IsElementaryConnected f) : f = discToHom := by
  have h0 := componentCount_tensorUnit
  have h1 : componentCount Bord.circle.manifold.carrier = 1 := componentCount_circle
  rcases hf.exists_shape hmodel (by omega) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hb⟩ | ⟨h, -⟩
  · omega
  · omega
  · obtain ⟨a, b, ha, hd, rfl⟩ := exists_eq_of_zero hb
    rw [ha.eq_id_circle, hd.eq_id_tensorUnit, Category.id_comp, Category.comp_id]
  · omega

include hmodel in
/-- A connected elementary morphism from no circle to one is the disc into the circle. -/
theorem IsElementaryConnected.eq_discFromHom {f : 𝟙_ (Bord 1) ⟶ Bord.circle}
    (hf : IsElementaryConnected f) : f = discFromHom := by
  have h0 := componentCount_tensorUnit
  have h1 : componentCount Bord.circle.manifold.carrier = 1 := componentCount_circle
  rcases hf.exists_shape hmodel (by omega) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hb⟩
  · omega
  · omega
  · omega
  · obtain ⟨a, b, ha, hd, rfl⟩ := exists_eq_of_zero hb
    rw [hd.eq_id_circle, ha.eq_id_tensorUnit, Category.id_comp, Category.comp_id]

end Canon.TQFT
