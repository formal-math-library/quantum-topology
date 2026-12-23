import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapUnique
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReflection
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedStateWords

/-!
# The algebra of the circle without orientations determines itself

Without orientations the circle is a commutative Frobenius object whose inversion is an
involution of it, with the Möbius band as crosscap. Its connected states have the Euler
characteristic as degree and its closed surfaces count components and degree, so any second
system of operations with the unit laws, involution and crosscap is this one.

## Main definitions

* `TQFT.unorientedCircleMonObj`, `TQFT.unorientedCircleComonObj`;
* `TQFT.IsCapDegree`, `TQFT.IsClosedDegree`.

## Main results

* `TQFT.isFrobeniusObj_unorientedCircle`, `TQFT.isCommMonObj_unorientedCircle`;
* `TQFT.isMonHom_circleReflection`, `TQFT.isComonHom_circleReflection`;
* `TQFT.isStateGrading_isCapDegree`, `TQFT.isScalarDegree_isClosedDegree`;
* `TQFT.eq_of_laws_unorientedCircle`: uniqueness.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open FrobeniusWord

attribute [local instance] circleMonObj circleComonObj

/-- The circle without orientations with the disc and the pair of pants. -/
abbrev unorientedCircleMonObj : MonObj unorientedCircle where
  one := Bord.forget.map discFromHom
  mul := Bord.forget.map pantsMulHom
  one_mul := by
    have h := congrArg Bord.forget.map (MonObj.one_mul Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerRight] at h
    exact h
  mul_one := by
    have h := congrArg Bord.forget.map (MonObj.mul_one Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerLeft] at h
    exact h
  mul_assoc := by
    have h := congrArg Bord.forget.map (MonObj.mul_assoc Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerRight, Functor.map_comp, Functor.map_comp,
      forget_map_whiskerLeft] at h
    exact h

/-- The circle without orientations with the reversed disc and pair of pants. -/
abbrev unorientedCircleComonObj : ComonObj unorientedCircle where
  counit := Bord.forget.map discToHom
  comul := Bord.forget.map pantsComulHom
  counit_comul := by
    have h := congrArg Bord.forget.map (ComonObj.counit_comul Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerRight] at h
    exact h
  comul_counit := by
    have h := congrArg Bord.forget.map (ComonObj.comul_counit Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerLeft] at h
    exact h
  comul_assoc := by
    have h := congrArg Bord.forget.map (ComonObj.comul_assoc Bord.circle)
    rw [Functor.map_comp, forget_map_whiskerLeft, Functor.map_comp, Functor.map_comp,
      forget_map_whiskerRight] at h
    exact h

attribute [local instance] unorientedCircleMonObj unorientedCircleComonObj

/-- The Frobenius laws. -/
theorem isFrobeniusObj_unorientedCircle : IsFrobeniusObj (X := unorientedCircle) := by
  refine ⟨?_, ?_⟩
  · have h := congrArg Bord.forget.map isFrobeniusObj_circle.1
    rw [Functor.map_comp, forget_map_whiskerLeft, Functor.map_comp, forget_map_whiskerRight,
      Functor.map_comp] at h
    exact h
  · have h := congrArg Bord.forget.map isFrobeniusObj_circle.2
    rw [Functor.map_comp, forget_map_whiskerRight, Functor.map_comp, forget_map_whiskerLeft,
      Functor.map_comp] at h
    exact h

/-- The product is commutative. -/
theorem isCommMonObj_unorientedCircle : IsCommMonObj unorientedCircle := by
  constructor
  have h := congrArg Bord.forget.map isCommMonObj_circle.1
  rw [Functor.map_comp] at h
  exact h

attribute [local instance] isFrobeniusObj_unorientedCircle isCommMonObj_unorientedCircle

/-- The inversion is a morphism of monoids. -/
theorem isMonHom_circleReflection : IsMonHom circleReflection :=
  ⟨discFrom_circleReflection, pantsMul_circleReflection⟩

/-- The inversion is a morphism of comonoids. -/
theorem isComonHom_circleReflection : IsComonHom circleReflection :=
  ⟨circleReflection_discTo, circleReflection_pantsComul⟩

attribute [local instance] isMonHom_circleReflection isComonHom_circleReflection

/-- A state of the circle of degree `d`: a connected surface of Euler characteristic `1 - d`
which the inversion keeps, and the disc for `d = 0`, the Möbius band for `d = 1`. -/
def IsCapDegree (d : ℕ) (t : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle) : Prop :=
  (t ≫ circleReflection = t) ∧ (d = 0 → t = η[unorientedCircle]) ∧ (d = 1 → t = mobiusHom) ∧
    ∃ W : UnorientedBordism (ClosedManifold.empty 1) circle.forget,
      UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle) W = t ∧ ConnectedSpace W.carrier ∧
        HasEulerChar W.carrier (1 - (d : ℤ))

open scoped _root_.Manifold ContDiff in
/-- A product of states is a disjoint union followed by the pair of pants. -/
theorem exists_bordism_mulBy {a b : ℤ} (V V' : UnorientedBordism (ClosedManifold.empty 1)
    circle.forget) [ConnectedSpace V.carrier] [ConnectedSpace V'.carrier]
    (hV : HasEulerChar V.carrier a) (hV' : HasEulerChar V'.carrier b) :
    ∃ W : UnorientedBordism (ClosedManifold.empty 1) circle.forget,
      UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle) W =
          (UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle) V' ≫
            mulBy (UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle) V)) ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (a + b + -1) := by
  let e₀ : (ClosedManifold.empty 1).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      ((ClosedManifold.empty 1).disjointUnion (ClosedManifold.empty 1)).carrier :=
    (Diffeomorph.sumEmpty (𝓡 1) (ClosedManifold.empty 1).carrier ∞).symm
  have : ConnectedSpace pantsMul.forget.carrier := Manifold.PantsDomain.connectedSpace_surface
  refine ⟨((V.sum V').precomp e₀).comp pantsMul.forget, ?_,
    UnorientedBordism.connectedSpace_comp_of_meets _ _ ?_,
    UnorientedBordism.hasEulerChar_comp _ _ (hV.sum hV') hasEulerChar_pantsMul⟩
  · have key (e : 𝟙_ (UnorientedBord 1) ⟶ 𝟙_ _ ⊗ 𝟙_ _) (he : e = (λ_ (𝟙_ _)).inv)
        (y x : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle) :
        ((e ≫ (y ⊗ₘ x)) ≫ μ[unorientedCircle]) = (x ≫ mulBy y) := by
      rw [he, mulBy, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, Category.assoc]
    refine (UnorientedBord.homMk_comp (X := 𝟙_ _) (Y := unorientedCircle ⊗ unorientedCircle)
      (Z := unorientedCircle) _ _).symm.trans (Eq.trans ?_ (key _
        (UnorientedBord.ofDiffeomorph_congr (φ := e₀) fun x ↦
          isEmptyElim (α := (ClosedManifold.empty 1).carrier) x) _ _))
    exact congrArg (fun t ↦ CategoryStruct.comp t (μ[unorientedCircle]))
      (UnorientedBord.ofDiffeomorph_comp_homMk (X := 𝟙_ _) (Y := 𝟙_ _ ⊗ 𝟙_ _)
        (Z := unorientedCircle ⊗ unorientedCircle) (V.sum V') e₀).symm
  · rintro (w | w)
    · exact ⟨.inl 1, (isPreconnected_range continuous_inl).subset_connectedComponent
        ⟨w, rfl⟩ ⟨V.outCollar ((1 : Circle), 0), rfl⟩⟩
    · exact ⟨.inr 1, (isPreconnected_range continuous_inr).subset_connectedComponent
        ⟨w, rfl⟩ ⟨V'.outCollar ((1 : Circle), 0), rfl⟩⟩

open scoped _root_.Manifold ContDiff in
/-- A handle, one leg inverted or not, is a connected surface of Euler characteristic `-1`. -/
theorem exists_bordism_handle (c : Bool) :
    ∃ W : UnorientedBordism (ClosedManifold.empty 1) circle.forget,
      UnorientedBord.homMk (X := 𝟙_ _) (Y := unorientedCircle) W =
          (η[unorientedCircle] ≫ (Δ[unorientedCircle] ≫
            ((unorientedCircle ◁ twist circleReflection c) ≫ μ[unorientedCircle]))) ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (1 + -1 + -1) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      UnorientedBord.ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle) σ =
        twist circleReflection c := by
    cases c
    exacts [⟨Diffeomorph.refl _ _ _, rfl⟩, ⟨_, rfl⟩]
  let e := (Diffeomorph.refl (𝓡 1) Circle ∞).sumCongr σ
  have : ConnectedSpace discFrom.forget.carrier := UnknotTube.connectedSpace_collaredDisc
  have : ConnectedSpace pantsComul.forget.carrier := Manifold.PantsDomain.connectedSpace_surface
  have : ConnectedSpace (discFrom.forget.comp pantsComul.forget).carrier :=
    UnorientedBordism.connectedSpace_comp _ _ (1 : Circle)
  have : ConnectedSpace (pantsMul.forget.precomp (X₀ := circle.forget.disjointUnion circle.forget)
      e).carrier :=
    Manifold.PantsDomain.connectedSpace_surface
  refine ⟨(discFrom.forget.comp pantsComul.forget).comp
      (pantsMul.forget.precomp (X₀ := circle.forget.disjointUnion circle.forget) e), ?_,
    UnorientedBordism.connectedSpace_comp _ _ (Sum.inl (1 : Circle)),
    UnorientedBordism.hasEulerChar_comp _ _ (UnorientedBordism.hasEulerChar_comp _ _
      hasEulerChar_disc hasEulerChar_pantsComul) hasEulerChar_pantsMul⟩
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (UnorientedBord.homMk_comp (X := 𝟙_ _) (Y := unorientedCircle ⊗ unorientedCircle)
    (Z := unorientedCircle) _ _).symm.trans ?_
  refine congrArg₂ CategoryStruct.comp (rfl : UnorientedBord.homMk (X := 𝟙_ _)
    (Y := unorientedCircle ⊗ unorientedCircle) (discFrom.forget.comp pantsComul.forget) = _) ?_
  refine (UnorientedBord.ofDiffeomorph_comp_homMk (X := unorientedCircle ⊗ unorientedCircle)
    (Y := unorientedCircle ⊗ unorientedCircle) (Z := unorientedCircle) pantsMul.forget e
    ).symm.trans ?_
  rw [← hσ]
  exact congrArg (fun t ↦ CategoryStruct.comp t _) (UnorientedBord.sumHom_ofDiffeomorph _ _).symm

/-- The degrees grade the states of the circle. -/
theorem isStateGrading_isCapDegree :
    IsStateGrading circleReflection mobiusHom IsCapDegree where
  involutive := circleReflection_comp_self
  one := ⟨IsMonHom.one_hom circleReflection, fun _ ↦ rfl, fun h ↦ absurd h (by simp),
    discFrom.forget, rfl, UnknotTube.connectedSpace_collaredDisc,
    (show (1 : ℤ) - ((0 : ℕ) : ℤ) = 1 by simp) ▸ hasEulerChar_disc⟩
  crosscap := ⟨mobiusHom_circleReflection, fun h ↦ absurd h (by simp), fun _ ↦ rfl,
    circleHalfTurn.foldBordism, rfl, connectedSpace_mobius,
    (show (1 : ℤ) - ((1 : ℕ) : ℤ) = 0 by simp) ▸ hasEulerChar_mobius⟩
  mul := by
    rintro a b x y ⟨hxr, hx₀, hx₁, V, rfl, hVc, hV⟩ ⟨hyr, hy₀, hy₁, V', rfl, hVc', hV'⟩
    obtain ⟨W, hW, hWc, hWχ⟩ := exists_bordism_mulBy V' V hV' hV
    refine ⟨by rw [Category.assoc, mulBy_hom, hyr, ← Category.assoc, hxr], fun h ↦ ?_, fun h ↦ ?_,
      W, hW, hWc, ?_⟩
    · rw [hx₀ (by omega), one_mulBy, hy₀ (by omega)]
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · rw [hx₀ ha, one_mulBy, hy₁ (by omega)]
      · rw [hy₀ (by omega), mulBy_comm, one_mulBy, hx₁ (by omega)]
    · rwa [show (1 : ℤ) - ((a + b : ℕ) : ℤ) = 1 - (b : ℤ) + (1 - (a : ℤ)) + -1 by push_cast; ring]
  fixed h := h.1
  handle p q := by
    obtain ⟨W, hW, hWc, hWχ⟩ := exists_bordism_handle (xor p q)
    refine ⟨_, ⟨?_, fun h ↦ absurd h (by simp), fun h ↦ absurd h (by simp), W, hW, hWc,
      (show (1 : ℤ) - ((2 : ℕ) : ℤ) = 1 + -1 + -1 by norm_num) ▸ hWχ⟩, ?_⟩
    · have hc : twist circleReflection (xor p q) ≫ circleReflection =
          circleReflection ≫ twist circleReflection (xor p q) :=
        (twist_twist circleReflection_comp_self (xor p q) true).trans ((congrArg _
          (Bool.xor_comm _ _)).trans (twist_twist circleReflection_comp_self true (xor p q)).symm)
      simp only [Category.assoc]
      rw [IsMonHom.mul_hom circleReflection, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp, hc, ← Category.comp_id circleReflection, ← tensorHom_comp_tensorHom_assoc,
        Category.comp_id, ← reassoc_of% (IsComonHom.hom_comul circleReflection),
        reassoc_of% (IsMonHom.one_hom circleReflection)]
    · rw [← comul_whiskerLeft_mul, Category.assoc, Category.assoc, ← mul_twist, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, twist_twist circleReflection_comp_self,
        show xor (xor p q) p = q by cases p <;> cases q <;> rfl]

/-- A closed surface of degree `k`: `r` components, Euler characteristic `2 r - k`. -/
def IsClosedDegree (x : tensorPow unorientedCircle 0 ⟶ tensorPow unorientedCircle 0) (r k : ℕ) :
    Prop :=
  ∃ W : UnorientedBordism (ClosedManifold.empty 1) (ClosedManifold.empty 1),
    UnorientedBord.homMk (X := 𝟙_ _) (Y := 𝟙_ _) W = x ∧
      Nonempty (Fin r ≃ ConnectedComponents W.carrier) ∧
      HasEulerChar W.carrier (2 * (r : ℤ) - k)

/-- Closed surfaces count components and degree. -/
theorem isScalarDegree_isClosedDegree : IsScalarDegree IsCapDegree IsClosedDegree where
  id := by
    have : IsEmpty (ConnectedComponents (UnorientedBord.emptyCylinder 1).carrier) :=
      ⟨fun c ↦ c.rec (fun w ↦ isEmptyElim w) fun _ _ _ ↦ rfl⟩
    exact ⟨UnorientedBord.emptyCylinder 1, rfl, ⟨Equiv.equivOfIsEmpty _ _⟩,
      by simpa using hasEulerChar_of_isEmpty⟩
  comp := by
    rintro x y r r' k k' ⟨W, rfl, ⟨c⟩, hW⟩ ⟨V, rfl, ⟨c'⟩, hV⟩
    obtain ⟨e, -⟩ := exists_componentsEquiv_comp_empty (W := W) (V := V)
    refine ⟨W.comp V, rfl, ⟨finSumFinEquiv.symm.trans ((c.sumCongr c').trans e)⟩, ?_⟩
    rw [show 2 * ((r + r' : ℕ) : ℤ) - ((k + k' : ℕ) : ℤ) =
      2 * (r : ℤ) - k + (2 * (r' : ℤ) - k') by push_cast; ring]
    exact UnorientedBordism.hasEulerChar_comp W V hW hV
  single := by
    rintro a t ⟨-, -, -, W, rfl, hWc, hW⟩
    have : ConnectedSpace discTo.forget.carrier := UnknotTube.connectedSpace_collaredDisc
    have := UnorientedBordism.connectedSpace_comp W discTo.forget (1 : Circle)
    have hsub : Subsingleton (ConnectedComponents (W.comp discTo.forget).carrier) :=
      ⟨fun p q ↦ by
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe p
        obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe q
        exact ConnectedComponents.coe_eq_coe'.2 (PreconnectedSpace.isPreconnected_univ
          |>.subset_connectedComponent (mem_univ q) (mem_univ p))⟩
    obtain ⟨n₀⟩ : Nonempty (ConnectedComponents (W.comp discTo.forget).carrier) :=
      ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩
    refine ⟨W.comp discTo.forget, ?_,
      ⟨⟨fun _ ↦ n₀, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ hsub.elim _ _⟩⟩, ?_⟩
    · have key (x : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle) :
          ((λ_ (𝟙_ _)).inv ≫ x ▷ 𝟙_ _) ≫ ε[unorientedCircle] ▷ 𝟙_ _ ≫ (λ_ (𝟙_ _)).hom =
            x ≫ ε[unorientedCircle] := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, unitors_equal, rightUnitor_naturality,
          unitors_inv_equal, Iso.inv_hom_id_assoc]
      exact (UnorientedBord.homMk_comp (X := 𝟙_ _) (Y := unorientedCircle) (Z := 𝟙_ _) W
        discTo.forget).symm.trans (key _).symm
    · rw [show 2 * ((1 : ℕ) : ℤ) - (a : ℤ) = 1 - (a : ℤ) + 1 by push_cast; ring]
      exact UnorientedBordism.hasEulerChar_comp _ _ hW hasEulerChar_disc
  unique := by
    rintro x r r' k k' ⟨W, hW, ⟨c⟩, hχ⟩ ⟨V, hV, ⟨c'⟩, hχ'⟩
    have h := UnorientedBord.homMk_eq_iff.1 (hW.trans hV.symm)
    obtain ⟨e, -⟩ := h.exists_componentsEquiv
    obtain ⟨Φ, -⟩ := h
    obtain rfl : r = r' := Fin.equiv_iff_eq.1 ⟨c.trans (e.trans c'.symm)⟩
    have := (hχ.of_homeomorph Φ.toHomeomorph).unique hχ'
    exact ⟨rfl, by omega⟩
  eq_one h := h.2.1 rfl

/-- Two Möbius bands make another closed surface than a handle. -/
theorem crosscaps_ne_handle : mobiusHom ≫ mulBy mobiusHom ≫ ε[unorientedCircle] ≠
    η[unorientedCircle] ≫ handle unorientedCircle ≫ ε[unorientedCircle] := fun h ↦ by
  have key : ∀ a : CrosscapLabel, scalarState mobiusHom ![a] =
      CrosscapLabel.state mobiusHom a ≫ ε[unorientedCircle] := fun a ↦ by
    have k (x : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle) :
        (𝟙 _ ≫ (λ_ (𝟙_ _)).inv ≫ x ▷ 𝟙_ _) ≫
          (ε[unorientedCircle] ▷ 𝟙_ _ ≫ (λ_ (𝟙_ _)).hom) ≫ 𝟙 _ = x ≫ ε[unorientedCircle] := by
      rw [Category.id_comp, Category.comp_id, Category.assoc, ← comp_whiskerRight_assoc,
        unitors_equal, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
    exact k _
  obtain ⟨σ, hσ⟩ := isSeparating_mobiusHom rfl rfl rfl rfl ![.nonorientable 1] ![.orientable 1] (by
    rw [key, key]
    exact ((Category.assoc _ _ _).trans h).trans (Category.assoc _ _ _).symm)
  simpa using congrFun hσ 0

/-- A second unit, product, coproduct and counit with the unit laws, with an involution keeping
the unit and a crosscap whose square is a handle with a leg inverted, are those of the circle,
the inversion and the Möbius band. -/
theorem eq_of_laws_unorientedCircle {η' : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle}
    {μ' : unorientedCircle ⊗ unorientedCircle ⟶ unorientedCircle}
    {Δ' : unorientedCircle ⟶ unorientedCircle ⊗ unorientedCircle}
    {ε' : unorientedCircle ⟶ 𝟙_ (UnorientedBord 1)} {φ' : unorientedCircle ⟶ unorientedCircle}
    {θ' : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle}
    (h₁ : η' ▷ unorientedCircle ≫ μ' = (λ_ unorientedCircle).hom)
    (h₂ : unorientedCircle ◁ η' ≫ μ' = (ρ_ unorientedCircle).hom)
    (h₃ : Δ' ≫ ε' ▷ unorientedCircle = (λ_ unorientedCircle).inv)
    (h₄ : Δ' ≫ unorientedCircle ◁ ε' = (ρ_ unorientedCircle).inv) (h₅ : η' ≫ φ' = η')
    (h₆ : θ' ≫ (λ_ unorientedCircle).inv ≫ θ' ▷ unorientedCircle ≫ μ' =
      η' ≫ Δ' ≫ unorientedCircle ◁ φ' ≫ μ') :
    η' = η[unorientedCircle] ∧ μ' = μ[unorientedCircle] ∧ Δ' = Δ[unorientedCircle] ∧
      ε' = ε[unorientedCircle] ∧ φ' = circleReflection ∧ θ' = mobiusHom :=
  isScalarDegree_isClosedDegree.eq_of_laws isStateGrading_isCapDegree
    (isCrosscapHom_unorientedCircle rfl rfl rfl rfl isOrientationReversing_turn_false)
    (fun h ↦ h.2.2.1 rfl) crosscaps_ne_handle h₁ h₂ h₃ h₄ h₅ h₆

end Canon.TQFT
