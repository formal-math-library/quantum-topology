import Canon.Topology.Knot.RibbonTangle.Functor.SanityCupCap
import Canon.Topology.Knot.RibbonTangle.Functor.SanityCrossing
import Canon.Topology.Knot.RibbonTangle.Functor.SanityTwist
import Canon.Topology.Knot.RibbonTangle.Functor.SanityWrong
import Canon.Topology.Knot.RibbonTangle.Functor.SanityUnseen

/-!
# Companions of the four tests, together

Imports all the companion test files of `Canon.Topology.Knot.RibbonTangle.Functor` (every declaration sits in its own namespace:
`RibbonTangle.CupCap`, `RibbonTangle.CrossingSanity`, `RibbonTangle.TwistSanity`,
`RibbonTangle.Mutants`, `RibbonTangle.SanityBlind`, `RibbonTangle.Sanity`).

* EXCLUSIVITY ACROSS KINDS: no ribbon tangle passes two of the tests `IsStdCup`, `IsStdCap`,
  `IsStdCrossing`, `IsStdTwist` of different kinds (cup against cap is
  `RibbonTangle.CupCap.not_isStdCup_and_isStdCap`; the other five pairs are here).

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990).
-/

noncomputable section

open Set
open scoped unitInterval

namespace RibbonTangle.Sanity

/-- No ribbon tangle is both a standard cup and a standard twist: at `(t, s) = (0, 0)` the cup is
at height `1`, the twist at height `0`. -/
theorem not_isStdCup_and_isStdTwist {Lab : Type*} (T : RibbonTangle Lab) :
    ¬ (T.IsStdCup ∧ T.IsStdTwist) := by
  rintro ⟨⟨hb, _, h1⟩, ⟨_, _, h2⟩⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have e := congrArg (fun q => q.2.2) ((h1 b (0, 0)).symm.trans (h2 b (0, 0)))
  simp only [CupCap.stdCupPoint_eq, Set.Icc.coe_zero] at e
  rw [CupCap.cupExt_left _ (by norm_num)] at e
  simp [stdTwistPoint] at e

/-- No ribbon tangle is both a standard cap and a standard twist: at `(t, s) = (1, 0)` the cap is
at height `0`, the twist at height `1`. -/
theorem not_isStdCap_and_isStdTwist {Lab : Type*} (T : RibbonTangle Lab) :
    ¬ (T.IsStdCap ∧ T.IsStdTwist) := by
  rintro ⟨⟨hb, _, h1⟩, ⟨_, _, h2⟩⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have e := congrArg (fun q => q.2.2) ((h1 b (1, 0)).symm.trans (h2 b (1, 0)))
  simp only [CupCap.stdCapPoint_eq, Set.Icc.coe_one, Set.Icc.coe_zero] at e
  rw [CupCap.capExt_right _ (by norm_num)] at e
  simp [stdTwistPoint] at e

/-- No ribbon tangle is both a standard cup and a standard crossing (one band against two). -/
theorem not_isStdCup_and_isStdCrossing {Lab : Type*} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) :
    ¬ (T.IsStdCup ∧ T.IsStdCrossing ε d₀ d₁) := by
  rintro ⟨⟨hb, _⟩, ⟨h, _⟩⟩
  omega

/-- No ribbon tangle is both a standard cap and a standard crossing (one band against two). -/
theorem not_isStdCap_and_isStdCrossing {Lab : Type*} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) :
    ¬ (T.IsStdCap ∧ T.IsStdCrossing ε d₀ d₁) := by
  rintro ⟨⟨hb, _⟩, ⟨h, _⟩⟩
  omega

/-- No ribbon tangle is both a standard twist and a standard crossing (one band against two). -/
theorem not_isStdTwist_and_isStdCrossing {Lab : Type*} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) :
    ¬ (T.IsStdTwist ∧ T.IsStdCrossing ε d₀ d₁) := by
  rintro ⟨⟨hb, _⟩, ⟨h, _⟩⟩
  omega

end RibbonTangle.Sanity

namespace RibbonTangleFunctorSanity

universe w

variable {Lab : Type w}

/-- Example. The standard cup goes from the empty word to a downward and an upward end. -/
theorem exists_isStdCup (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [] ∧ T.target = [(a, false), (a, true)] ∧ T.IsStdCup :=
  RibbonTangle.CupCap.exists_isStdCup a

/-- Example. The standard cap goes from an upward and a downward end to the empty word. -/
theorem exists_isStdCap (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, true), (a, false)] ∧ T.target = [] ∧ T.IsStdCap :=
  RibbonTangle.CupCap.exists_isStdCap a

/-- Example. A standard crossing of either sign exchanges two ends of any directions. -/
theorem exists_isStdCrossing (ε d₀ d₁ : Bool) (a b : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, d₀), (b, d₁)] ∧ T.target = [(b, d₁), (a, d₀)] ∧ T.IsStdCrossing ε d₀ d₁ :=
  RibbonTangle.CrossingSanity.exists_isStdCrossing a b ε d₀ d₁

/-- Example. The standard twist goes from an upward end to itself. -/
theorem exists_isStdTwist (a : Lab) : ∃ T : RibbonTangle Lab,
    T.source = [(a, true)] ∧ T.target = [(a, true)] ∧ T.IsStdTwist :=
  RibbonTangle.TwistSanity.exists_isStdTwist a

/-- Property. At each height the points of the standard twist have turned about its axis by twice
the angle of the standard crossing: the twist turns as two positive crossings do, as the balance of
a twist with the braiding asks. -/
theorem twist_turns_twice (p : I × I) :
    RibbonTangle.stdTwistPoint p =
      (Real.cos (2 * RibbonTangle.stdCrossAngle p.1) * RibbonTangle.stdOffset p.2,
        Real.sin (2 * RibbonTangle.stdCrossAngle p.1) * RibbonTangle.stdOffset p.2, (p.1 : ℝ)) := by
  simp only [RibbonTangle.stdTwistPoint, RibbonTangle.stdCrossAngle, RibbonTangle.stdOffset,
    mul_assoc]

section Functors

open CategoryTheory MonoidalCategory Limits

universe w₁ w₂ w₃

variable {D : Type w} [Category.{w₂} D] [MonoidalCategory D] [RightRigidCategory D]
  [Preadditive D] [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
  {Tang : RibbonTangleCategory D C}

/-- Property. The value of a tangle with a closed ribbon of colour `a ⊞ (b ⊞ c)` is the sum of the
values for the colours `a`, `b` and `c`. -/
theorem map_biprod_biprod (F : TangleFunctor Tang) (T : RibbonTangle D) (j : Fin T.annuli)
    (a b c : D) (h : T.label (.inr j) = (a ⊞ (b ⊞ c))) :
    F.toFunctor.map (Tang.toHom T) =
      (F.toFunctor.map (Tang.toHom (T.relabel j a)) :
        F.toFunctor.obj (Tang.obj T.source) ⟶ F.toFunctor.obj (Tang.obj T.target)) +
      ((F.toFunctor.map (Tang.toHom (T.relabel j b)) :
        F.toFunctor.obj (Tang.obj T.source) ⟶ F.toFunctor.obj (Tang.obj T.target)) +
      (F.toFunctor.map (Tang.toHom (T.relabel j c)) :
        F.toFunctor.obj (Tang.obj T.source) ⟶ F.toFunctor.obj (Tang.obj T.target))) := by
  have e (x y : D) : (T.relabel j x).relabel j y = T.relabel j y := by
    simp only [RibbonTangle.relabel]
    congr 1
    exact Function.update_idem ..
  have e' (x y : D) : HEq (F.toFunctor.map (Tang.toHom ((T.relabel j x).relabel j y)))
      (F.toFunctor.map (Tang.toHom (T.relabel j y))) := by rw [e]
  rw [F.map_biprod T j a (b ⊞ c) h]
  congr 1
  refine (F.map_biprod (T.relabel j (b ⊞ c)) j b c (Function.update_self ..)).trans ?_
  exact congrArg₂ _ (eq_of_heq (e' _ b)) (eq_of_heq (e' _ c))

/-- Property. The values of a positive and of the opposite negative crossing are inverse to each
other, as the second Reidemeister move asks. -/
theorem map_crossing_comp [BraidedCategory D] [RibbonCategory D] (F : RibbonTangleFunctor Tang)
    (a b : D) (d₀ d₁ : Bool) :
    F.toFunctor.map (X := Tang.obj [(a, d₀), (b, d₁)]) (Y := Tang.obj [(b, d₁), (a, d₀)])
        (Tang.toHom (RibbonTangle.CrossingSanity.crossingTangle a b true d₀ d₁)) ≫
      F.toFunctor.map (X := Tang.obj [(b, d₁), (a, d₀)]) (Y := Tang.obj [(a, d₀), (b, d₁)])
        (Tang.toHom (RibbonTangle.CrossingSanity.crossingTangle b a false d₁ d₀)) = 𝟙 _ := by
  let x := if d₀ then aᘁ else a
  let y := if d₁ then bᘁ else b
  let e : x ⊗ y ⊗ 𝟙_ D ≅ y ⊗ x ⊗ 𝟙_ D :=
    (α_ x y (𝟙_ D)).symm ≪≫ whiskerRightIso (β_ x y) (𝟙_ D) ≪≫ α_ y x (𝟙_ D)
  let i : F.toFunctor.obj (Tang.obj [(a, d₀), (b, d₁)]) ≅ x ⊗ y ⊗ 𝟙_ D := F.objIso _
  let k : F.toFunctor.obj (Tang.obj [(b, d₁), (a, d₀)]) ≅ y ⊗ x ⊗ 𝟙_ D := F.objIso _
  have h₁ : F.toFunctor.map (X := Tang.obj [(a, d₀), (b, d₁)]) (Y := Tang.obj [(b, d₁), (a, d₀)])
      (Tang.toHom (RibbonTangle.CrossingSanity.crossingTangle a b true d₀ d₁)) =
        i.hom ≫ e.hom ≫ k.inv := by
    refine (RibbonTangle.CrossingSanity.map_crossing_applies F a b true d₀ d₁).trans ?_
    change 𝟙 _ ≫ i.hom ≫ (α_ x y (𝟙_ D)).inv ≫ (β_ x y).hom ▷ 𝟙_ D ≫ (α_ y x (𝟙_ D)).hom ≫
      k.inv ≫ 𝟙 _ = _
    simp [e]
  have h₂ : F.toFunctor.map (X := Tang.obj [(b, d₁), (a, d₀)]) (Y := Tang.obj [(a, d₀), (b, d₁)])
      (Tang.toHom (RibbonTangle.CrossingSanity.crossingTangle b a false d₁ d₀)) =
        k.hom ≫ e.inv ≫ i.inv := by
    refine (RibbonTangle.CrossingSanity.map_crossing_applies F b a false d₁ d₀).trans ?_
    change 𝟙 _ ≫ k.hom ≫ (α_ y x (𝟙_ D)).inv ≫ (β_ x y).inv ▷ 𝟙_ D ≫ (α_ x y (𝟙_ D)).hom ≫
      i.inv ≫ 𝟙 _ = _
    simp [e]
  rw [h₁, h₂]
  simp

end Functors

end RibbonTangleFunctorSanity

end
