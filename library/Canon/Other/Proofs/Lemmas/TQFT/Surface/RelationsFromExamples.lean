import Canon.Other.Proofs.Lemmas.TQFT.Surface.CommutativityPants
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ReadOff

/-!
# Relations from bordisms with two Morse functions

A bordism with a symmetry, or with two Morse functions with two critical points, gives an equation
between composites of pairs of pants and discs.

## Main results

* `mul_assoc_of_example`, `comul_assoc_of_example`: associativity and coassociativity;
* `mul_unit_of_example`, `comul_counit_of_example`: the unit and counit laws;
* `frobenius_of_example`: the Frobenius equations.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

/-- The pants do not change if the legs are exchanged. -/
theorem braiding_pantsMulHom :
    (β_ Bord.circle Bord.circle).hom ≫ pantsMulHom = pantsMulHom :=
  braiding_comp_pantsMul

/-- The reversed pants do not change if the legs are exchanged. -/
theorem pantsComulHom_braiding :
    pantsComulHom ≫ (β_ Bord.circle Bord.circle).hom = pantsComulHom :=
  pantsComul_comp_braiding

/-- A diffeomorphism of two circles is absorbed by the pants. -/
theorem IsDiffeoHom.comp_pantsMulHom {c : Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle}
    (hc : IsDiffeoHom c) : c ≫ pantsMulHom = pantsMulHom := by
  rcases hc.eq_id_or_braiding with rfl | rfl
  exacts [Category.id_comp _, braiding_pantsMulHom]

/-- A diffeomorphism of two circles is absorbed by the reversed pants. -/
theorem IsDiffeoHom.pantsComulHom_comp {c : Bord.circle ⊗ Bord.circle ⟶ Bord.circle ⊗ Bord.circle}
    (hc : IsDiffeoHom c) : pantsComulHom ≫ c = pantsComulHom := by
  rcases hc.eq_id_or_braiding with rfl | rfl
  exacts [Category.comp_id _, pantsComulHom_braiding]

/-- The cylinder of a diffeomorphism that moves a component is not the identity. -/
theorem connectedComponent_eq_of_ofDiffeomorph_eq_id {X : Bord 1}
    {φ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.manifold.carrier} {hφ}
    (h : Bord.ofDiffeomorph φ hφ = 𝟙 X) (x : X.manifold.carrier) :
    connectedComponent (φ x) = connectedComponent x := by
  obtain ⟨Φ, -, hi, ho⟩ := (Bord.homMk_eq_iff (W := Bordism.cylinder φ hφ)
    (W' := Bordism.cylinder (Diffeomorph.refl (𝓡 1) X.manifold.carrier ∞)
      (isOrientationPreserving_id X.manifold.orientation))).1 h
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h0 : Φ (x, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1)) = (x, ⟨0, by norm_num⟩) :=
    ((congrArg Φ (Manifold.cylinderCollarBot_zero x).symm).trans (hi x).eq_of_nhds).trans
      (Manifold.cylinderCollarBot_zero x)
  have h1 : Φ (x, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)) = (φ x, ⟨1, by norm_num⟩) := by
    refine ((congrArg Φ ?_).trans (ho (φ x)).eq_of_nhds).trans
      (Manifold.cylinderCollarTop_zero (φ x))
    show _ = Manifold.cylinderCollarTop X.manifold.carrier (φ.symm (φ x), 0)
    rw [φ.symm_apply_apply, Manifold.cylinderCollarTop_zero]
  refine connectedComponent_eq ((isPreconnected_range
    (f := fun s : Icc (0 : ℝ) 1 ↦ (Φ (x, s)).1)
    ((Φ.continuous.comp (continuous_const.prodMk continuous_id)).fst)
    ).subset_connectedComponent ?_ ?_)
  · exact ⟨⟨1, by norm_num⟩, congrArg Prod.fst h1⟩
  · exact ⟨⟨0, by norm_num⟩, congrArg Prod.fst h0⟩

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

/-- A cyclic exchange of three circles: its square moves a component. -/
theorem exchange_of_square_ne_one {X : Bord 1} {a : X ⟶ Bord.circle ⊗ Bord.circle ⊗ Bord.circle}
    (ha : IsDiffeoHom a) [IsIso a] {ρ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.manifold.carrier} {hρ}
    {x : X.manifold.carrier} (hx : connectedComponent (ρ (ρ x)) ≠ connectedComponent x) :
    inv a ≫ Bord.ofDiffeomorph ρ hρ ≫ a =
        exchangeFirst Bord.circle ≫ (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ∨
      inv a ≫ Bord.ofDiffeomorph ρ hρ ≫ a =
        (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ≫ exchangeFirst Bord.circle := by
  set c := inv a ≫ Bord.ofDiffeomorph ρ hρ ≫ a with hc
  have hd : IsDiffeoHom c := ha.inv.comp (IsDiffeoHom.comp ⟨ρ, hρ, rfl⟩ ha)
  have hne : c ≫ c ≠ 𝟙 _ := fun h ↦ hx <| by
    refine connectedComponent_eq_of_ofDiffeomorph_eq_id (φ := ρ.trans ρ)
      (hφ := IsOrientationPreserving.trans_diffeomorph hρ hρ) ?_ x
    rw [← Bord.ofDiffeomorph_comp ρ hρ ρ hρ]
    have e : a ≫ (c ≫ c) ≫ inv a = a ≫ 𝟙 _ ≫ inv a := by rw [h]
    simpa [hc] using e
  rcases hd.eq_exchanges with h | h | h | h | h | h
  · exact absurd (by simp [h]) hne
  · exact absurd (by simp [h, whiskerLeft_braiding_braiding]) hne
  · exact absurd (by simp [h, exchangeFirst_exchangeFirst]) hne
  · exact .inr h
  · exact .inl h
  · exact absurd (by
      simp [h, whiskerLeft_braiding_braiding_assoc, exchangeFirst_exchangeFirst_assoc,
        whiskerLeft_braiding_braiding]) hne

include hmodel in
/-- A bordism from three circles to one with a function without extrema, fixed by a cyclic
exchange of the three, gives associativity. -/
theorem mul_assoc_of_example {W : Bordism (circlePower 3).manifold (circlePower 1).manifold}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {t : ℝ}
    {z₁ z₂ : W.carrier} (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂})
    (h₁ : f z₁ < t) (h₂ : t < f z₂)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {ρ : (circlePower 3).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 3).manifold.carrier} {hρ}
    (hsym : Bord.ofDiffeomorph ρ hρ ≫ Bord.homMk W = Bord.homMk W)
    {x : (circlePower 3).manifold.carrier}
    (hx : connectedComponent (ρ (ρ x)) ≠ connectedComponent x) :
    (pantsMulHom ▷ Bord.circle) ≫ pantsMulHom =
      (α_ _ _ _).hom ≫ (Bord.circle ◁ pantsMulHom) ≫ pantsMulHom := by
  obtain ⟨a, c, b, ha, hc', hb, e⟩ := exists_mul_mul hmodel hf hc h₁ h₂
    (componentCount_circlePower 3) (componentCount_circlePower 1) hmax hmin
  rw [reassoc_of% hc'.comp_pantsMulHom] at e
  have := ha.isIso
  have := hb.isIso
  refine mul_assoc_of_exchangeFirst braiding_pantsMulHom (exchangeFirst_fix_of_cycle
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, braiding_pantsMulHom]) ?_)
  have hfix : (inv a ≫ Bord.ofDiffeomorph ρ hρ ≫ a) ≫ (Bord.circle ◁ pantsMulHom) ≫ pantsMulHom =
      (Bord.circle ◁ pantsMulHom) ≫ pantsMulHom := by
    rw [← cancel_mono b, ← cancel_epi a]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← e, hsym]
  rcases exchange_of_square_ne_one ha (hρ := hρ) hx with h | h <;> rw [h, Category.assoc] at hfix
  exacts [.inl hfix, .inr hfix]

include hmodel in
/-- A bordism from one circle to three with a function without extrema, fixed by a cyclic exchange
of the three, gives coassociativity. -/
theorem comul_assoc_of_example {W : Bordism (circlePower 1).manifold (circlePower 3).manifold}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {t : ℝ}
    {z₁ z₂ : W.carrier} (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂})
    (h₁ : f z₁ < t) (h₂ : t < f z₂)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {ρ : (circlePower 3).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 3).manifold.carrier} {hρ}
    (hsym : Bord.homMk W ≫ Bord.ofDiffeomorph ρ hρ = Bord.homMk W)
    {x : (circlePower 3).manifold.carrier}
    (hx : connectedComponent (ρ (ρ x)) ≠ connectedComponent x) :
    pantsComulHom ≫ (pantsComulHom ▷ Bord.circle) ≫ (α_ _ _ _).hom =
      pantsComulHom ≫ (Bord.circle ◁ pantsComulHom) := by
  obtain ⟨a, c, b, ha, hc', hb, e⟩ := exists_comul_comul hmodel hf hc h₁ h₂
    (componentCount_circlePower 1) (componentCount_circlePower 3) hmax hmin
  rw [reassoc_of% hc'.pantsComulHom_comp] at e
  have := ha.isIso
  have := hb.isIso
  refine comul_assoc_of_exchangeFirst pantsComulHom_braiding ?_
  rw [← Category.assoc]
  refine fix_exchangeFirst_of_cycle
    (by rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, pantsComulHom_braiding]) ?_
  have hfix : (pantsComulHom ≫ (Bord.circle ◁ pantsComulHom)) ≫
      (b ≫ Bord.ofDiffeomorph ρ hρ ≫ inv b) =
      pantsComulHom ≫ (Bord.circle ◁ pantsComulHom) := by
    rw [← cancel_mono b, ← cancel_epi a]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h' := hsym
    rw [e] at h'
    simpa using h'
  have := exchange_of_square_ne_one (a := inv b) hb.inv (hρ := hρ) hx
  simp only [IsIso.inv_inv] at this
  rcases this with h | h <;> rw [h] at hfix
  exacts [.inr hfix, .inl hfix]

include hmodel in
/-- A bordism equal to the identity of the circle with a function without maxima that has an
island in its sublevel gives the right unit law. -/
theorem mul_unit_of_example {W : Bordism (circlePower 1).manifold (circlePower 1).manifold}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {t : ℝ}
    {z₁ z₂ : W.carrier} (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂})
    (h₁ : f z₁ < t) (h₂ : t < f z₂)
    (hmax : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMax f z)
    {K : Set W.carrier} (hne : K.Nonempty) (hKc : IsClosed K) (hKt : K ⊆ {w | f w ≤ t})
    (hKo : ∃ U, IsOpen U ∧ K = {w | f w ≤ t} ∩ U) (hKd : Disjoint K W.inBoundary)
    (hid : Bord.homMk W = 𝟙 (circlePower 1)) :
    (Bord.circle ◁ discFromHom) ≫ pantsMulHom = (ρ_ Bord.circle).hom := by
  obtain ⟨a, c, b, ha, hc', hb, e⟩ := exists_unit_mul hmodel hf hc h₁ h₂
    (componentCount_circlePower 1) (componentCount_circlePower 1) hmax hne hKc hKt hKo hKd
  rw [hid, reassoc_of% hc'.comp_pantsMulHom] at e
  have := ha.isIso
  have := hb.isIso
  have hd : IsDiffeoHom ((ρ_ Bord.circle).inv ≫ inv a ≫ inv b) :=
    (IsDiffeoHom.rightUnitor_inv _).comp (ha.inv.comp hb.inv)
  have e' : (Bord.circle ◁ discFromHom) ≫ pantsMulHom = inv a ≫ inv b := by
    rw [← cancel_mono b, ← cancel_epi a]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id]
    exact e.symm
  rw [← cancel_epi (ρ_ Bord.circle).inv, Iso.inv_hom_id, e']
  exact hd.eq_id_circle

include hmodel in
/-- A bordism equal to the identity of the circle with a function without minima that has an
island in its superlevel gives the right counit law. -/
theorem comul_counit_of_example {W : Bordism (circlePower 1).manifold (circlePower 1).manifold}
    {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary) {t : ℝ}
    {z₁ z₂ : W.carrier} (hc : {z | IsCriticalPoint (collarModel 1) f z} = {z₁, z₂})
    (h₁ : f z₁ < t) (h₂ : t < f z₂)
    (hmin : ∀ z, IsCriticalPoint (collarModel 1) f z → ¬ IsLocalMin f z)
    {K : Set W.carrier} (hne : K.Nonempty) (hKc : IsClosed K) (hKt : K ⊆ {w | t ≤ f w})
    (hKo : ∃ U, IsOpen U ∧ K = {w | t ≤ f w} ∩ U) (hKd : Disjoint K W.outBoundary)
    (hid : Bord.homMk W = 𝟙 (circlePower 1)) :
    pantsComulHom ≫ (Bord.circle ◁ discToHom) = (ρ_ Bord.circle).inv := by
  obtain ⟨a, c, b, ha, hc', hb, e⟩ := exists_comul_counit hmodel hf hc h₁ h₂
    (componentCount_circlePower 1) (componentCount_circlePower 1) hmin hne hKc hKt hKo hKd
  rw [hid, reassoc_of% hc'.pantsComulHom_comp] at e
  have := ha.isIso
  have := hb.isIso
  have hd : IsDiffeoHom ((inv a ≫ inv b) ≫ (ρ_ Bord.circle).hom) :=
    (ha.inv.comp hb.inv).comp (IsDiffeoHom.rightUnitor_hom _)
  have e' : pantsComulHom ≫ (Bord.circle ◁ discToHom) = inv a ≫ inv b := by
    rw [← cancel_mono b, ← cancel_epi a]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id]
    exact e.symm
  rw [← cancel_mono (ρ_ Bord.circle).hom, Iso.inv_hom_id, e']
  exact hd.eq_id_circle

include hmodel in
/-- A bordism between pairs of circles with a function whose sublevel joins the incoming ones and
one whose sublevel separates them gives the Frobenius equations. -/
theorem frobenius_of_example {W : Bordism (circlePower 2).manifold (circlePower 2).manifold}
    {f₁ : W.carrier → ℝ}
    (hf₁ : IsAdaptedMorseFunction (collarModel 1) f₁ W.inBoundary W.outBoundary) {t₁ : ℝ}
    {z₁ z₂ : W.carrier} (hc₁ : {z | IsCriticalPoint (collarModel 1) f₁ z} = {z₁, z₂})
    (h₁ : f₁ z₁ < t₁) (h₂ : t₁ < f₁ z₂)
    (hmax₁ : ∀ z, IsCriticalPoint (collarModel 1) f₁ z → ¬ IsLocalMax f₁ z)
    (hmin₁ : ∀ z, IsCriticalPoint (collarModel 1) f₁ z → ¬ IsLocalMin f₁ z)
    {S : Set W.carrier} (hS : IsPreconnected S) (hSt : S ⊆ {w | f₁ w ≤ t₁})
    (hmeet : ∀ x, ∃ x' ∈ connectedComponent x, W.inCollar (x', 0) ∈ S)
    {f₂ : W.carrier → ℝ}
    (hf₂ : IsAdaptedMorseFunction (collarModel 1) f₂ W.inBoundary W.outBoundary) {t₂ : ℝ}
    {w₁ w₂ : W.carrier} (hc₂ : {z | IsCriticalPoint (collarModel 1) f₂ z} = {w₁, w₂})
    (k₁ : f₂ w₁ < t₂) (k₂ : t₂ < f₂ w₂)
    (hmax₂ : ∀ z, IsCriticalPoint (collarModel 1) f₂ z → ¬ IsLocalMax f₂ z)
    (hmin₂ : ∀ z, IsCriticalPoint (collarModel 1) f₂ z → ¬ IsLocalMin f₂ z)
    {K : Set W.carrier} (hKc : IsClosed K) (hKt : K ⊆ {w | f₂ w ≤ t₂})
    (hKo : ∃ U, IsOpen U ∧ K = {w | f₂ w ≤ t₂} ∩ U) {x y : (circlePower 2).manifold.carrier}
    (hx : W.inCollar (x, 0) ∈ K) (hy : W.inCollar (y, 0) ∉ K) :
    (Bord.circle ◁ pantsComulHom) ≫ (α_ _ _ _).inv ≫ (pantsMulHom ▷ Bord.circle) =
        pantsMulHom ≫ pantsComulHom ∧
      (pantsComulHom ▷ Bord.circle) ≫ (α_ _ _ _).hom ≫ (Bord.circle ◁ pantsMulHom) =
        pantsMulHom ≫ pantsComulHom := by
  obtain ⟨a, b, ha, hb, e⟩ := exists_mul_comul hmodel hf₁ hc₁ h₁ h₂ (componentCount_circlePower 2)
    (componentCount_circlePower 2) hmax₁ hmin₁ hS hSt hmeet
  obtain ⟨a', c, b', ha', hc, hb', e'⟩ := exists_comul_mul hmodel hf₂ hc₂ k₁ k₂
    (componentCount_circlePower 2) (componentCount_circlePower 2) hmax₂ hmin₂ hKc hKt hKo hx hy
  refine frobenius_of_exchangeFirst braiding_pantsMulHom pantsComulHom_braiding ?_
  set A := (Bord.circle ◁ pantsComulHom) ≫ exchangeFirst Bord.circle ≫
    (Bord.circle ◁ pantsMulHom)
  have hs₀ : (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) ≫ (Bord.circle ◁ pantsMulHom) =
      Bord.circle ◁ pantsMulHom := by
    rw [← MonoidalCategory.whiskerLeft_comp, braiding_pantsMulHom]
  have hs₁ : (Bord.circle ◁ pantsComulHom) ≫ (Bord.circle ◁ (β_ Bord.circle Bord.circle).hom) =
      Bord.circle ◁ pantsComulHom := by
    rw [← MonoidalCategory.whiskerLeft_comp, pantsComulHom_braiding]
  have hapart : (Bord.circle ◁ pantsComulHom) ≫ c ≫ (Bord.circle ◁ pantsMulHom) ≠
      Bord.circle ◁ (pantsComulHom ≫ pantsMulHom) := fun h ↦ by
    rw [reassoc_of% h] at e'
    exact not_isPreconnected_of_beside (g := pantsComulHom ≫ pantsMulHom) ⟨(1 : Circle)⟩ hS hmeet
      a' b' ha' hb' e'
  have hA : (Bord.circle ◁ pantsComulHom) ≫ c ≫ (Bord.circle ◁ pantsMulHom) = A := by
    rcases hc.eq_exchanges with h | h | h | h | h | h <;> subst h
    · exact absurd (by simp) hapart
    · exact absurd (by rw [hs₀, MonoidalCategory.whiskerLeft_comp]) hapart
    · rfl
    · rw [Category.assoc, reassoc_of% hs₁]
    · rw [Category.assoc, hs₀]
    · rw [Category.assoc, Category.assoc, hs₀, reassoc_of% hs₁]
  rw [reassoc_of% hA] at e'
  have := ha'.isIso
  have := hb'.isIso
  have key : A = (inv a' ≫ a) ≫ pantsMulHom ≫ pantsComulHom ≫ (b ≫ inv b') := by
    rw [← cancel_mono b', ← cancel_epi a']
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc]
    rw [← e', e]
  rw [key, ← Category.assoc, (ha'.inv.comp ha).comp_pantsMulHom,
      (hb.comp hb'.inv).pantsComulHom_comp]

end Canon.TQFT
