/-
Tests for actions of a group on a linear monoidal category by tensor autoequivalences.
-/
import Canon.TensorCat.TensorGroupAction
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.SingleObjAction
import Canon.Lemmas.TensorCat.VecG.Conjugation
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for group actions on tensor categories

* Link with `TensorCat.GroupAction`: an action on the monoidal category underlies an action by
  tensor autoequivalences exactly when every element acts by an additive and linear functor,
  and then in one way only.
* Properties: every element acts by an additive, linear, faithful and exact equivalence; the
  unit element acts by a functor isomorphic to the identity as a monoidal functor, the inverse
  of an element by a quasi-inverse functor, and a product by the composite, up to an
  isomorphism of monoidal functors.
* Examples: the trivial action on any linear monoidal category; the action of a group `G` by
  conjugation on the `G`-graded vector spaces; the ring automorphisms of `ℂ` acting on the
  one-object linear monoidal category of `ℂ`, which is an action by tensor functors over `ℚ`.
* Non-example: the same action of the ring automorphisms of `ℂ` is not an action by tensor
  functors over `ℂ`, because complex conjugation is not `ℂ`-linear.
-/

namespace TensorCat.TensorGroupActionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v u

section General

variable {k : Type w'} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Property. A monoidal autoequivalence by which an element of a group acts is a tensor
functor exactly when it is additive and linear: faithfulness and exactness hold for every
equivalence. -/
theorem isTensorFunctor_iff (T : GroupAction G C) (g : G) :
    IsTensorFunctor k (T.F g) ↔ (T.F g).Additive ∧ (T.F g).Linear k := by
  constructor
  · intro h
    exact ⟨h.additive, h.linear⟩
  · rintro ⟨h1, h2⟩
    exact IsTensorFunctor.of_isEquivalence (T.F g)

/-- Link. An action on the monoidal category in which every element acts by an additive and
linear functor underlies an action by tensor autoequivalences. -/
theorem exists_of_linear (T : GroupAction G C)
    (h : ∀ g : G, (T.F g).Additive ∧ (T.F g).Linear k) :
    ∃ S : TensorGroupAction k G C, S.action = T :=
  ⟨⟨T, fun g => (isTensorFunctor_iff T g).2 (h g)⟩, rfl⟩

/-- Link. An action by tensor autoequivalences is determined by its action on the monoidal
category: being a tensor functor is a property, not a datum. -/
theorem ext_action (S S' : TensorGroupAction k G C) (h : S.action = S'.action) : S = S' := by
  cases S
  cases S'
  cases h
  rfl

/-- Property. Every element acts by an additive functor. -/
theorem map_add (S : TensorGroupAction k G C) (g : G) {X Y : C} (f f' : X ⟶ Y) :
    (S.action.F g).map (f + f') = (S.action.F g).map f + (S.action.F g).map f' :=
  have := (S.isTensorFunctor g).additive
  Functor.map_add _

/-- Property. Every element acts by a linear functor. -/
theorem map_smul (S : TensorGroupAction k G C) (g : G) (a : k) {X Y : C} (f : X ⟶ Y) :
    (S.action.F g).map (a • f) = a • (S.action.F g).map f :=
  have := (S.isTensorFunctor g).additive
  have := (S.isTensorFunctor g).linear
  Functor.map_smul _ _ _

/-- Property. Every element acts by a faithful and exact functor that is an equivalence. -/
theorem faithful_exact_equivalence (S : TensorGroupAction k G C) (g : G) :
    (S.action.F g).Faithful ∧ Nonempty (PreservesFiniteLimits (S.action.F g)) ∧
      Nonempty (PreservesFiniteColimits (S.action.F g)) ∧ (S.action.F g).IsEquivalence :=
  ⟨(S.isTensorFunctor g).2.2.1, ⟨(S.isTensorFunctor g).2.2.2.1⟩,
    ⟨(S.isTensorFunctor g).2.2.2.2⟩, S.action.isEquivalence g⟩

/-- Property. The unit element acts by a functor that is isomorphic to the identity functor by
an isomorphism of monoidal functors. -/
theorem exists_monoidal_unit_iso (S : TensorGroupAction k G C) :
    ∃ e : S.action.F 1 ≅ 𝟭 C, NatTrans.IsMonoidal e.hom :=
  ⟨S.action.unitIso, inferInstance⟩

/-- Property. The product of two elements acts by the composite of their functors, up to an
isomorphism of monoidal functors. -/
theorem exists_monoidal_comp_iso (S : TensorGroupAction k G C) (g h : G) :
    ∃ e : S.action.F h ⋙ S.action.F g ≅ S.action.F (g * h), NatTrans.IsMonoidal e.hom :=
  ⟨S.action.γ g h, inferInstance⟩

/-- Property. The inverse of an element acts by a quasi-inverse of its functor. -/
theorem nonempty_inv_comp_iso (S : TensorGroupAction k G C) (g : G) :
    Nonempty (S.action.F g⁻¹ ⋙ S.action.F g ≅ 𝟭 C) ∧
      Nonempty (S.action.F g ⋙ S.action.F g⁻¹ ≅ 𝟭 C) :=
  ⟨⟨S.action.invCompIso g⟩, ⟨S.action.compInvIso g⟩⟩

variable (k G C) in
/-- Example. The trivial action of any group on any linear monoidal category, in which every
element acts by the identity functor, is an action by tensor autoequivalences. -/
theorem exists_trivial :
    ∃ S : TensorGroupAction k G C, S.action = GroupAction.trivial G C :=
  exists_of_linear _ fun _ => ⟨inferInstance, inferInstance⟩

end General

section Conjugation

open groupCohomology

/-- Example. The action of a group `G` on the `G`-graded vector spaces over a field by
conjugation of the degrees is an action by tensor autoequivalences. -/
theorem exists_conjAction (k : Type u) [Field k] (G : Type v) [Group G] :
    ∃ S : TensorGroupAction k G (VecG k (1 : mulCocycles₃ G kˣ)),
      S.action = VecG.conjAction k G :=
  exists_of_linear _ fun g =>
    ⟨VecG.pushforward_additive (VecG.conjCocycleHom k G g),
      VecG.pushforward_linear (VecG.conjCocycleHom k G g)⟩

/-- Value. In the action by conjugation the element `g` sends the line of degree `h` to the
line of degree `g * h * g⁻¹`. -/
theorem conjAction_obj_single (k : Type u) [Field k] (G : Type v) [Group G]
    (S : TensorGroupAction k G (VecG k (1 : mulCocycles₃ G kˣ)))
    (hS : S.action = VecG.conjAction k G) (g h : G) :
    (S.action.F g).obj (VecG.single k (1 : mulCocycles₃ G kˣ) h) =
      VecG.single k (1 : mulCocycles₃ G kˣ) (g * h * g⁻¹) := by
  rw [hS]
  rfl

end Conjugation

section Galois

/-- Example. The ring automorphisms of `ℂ` act on the one-object monoidal category of `ℂ`,
which is linear over `ℚ`, by tensor autoequivalences over `ℚ`: a ring automorphism fixes the
rational numbers. -/
theorem exists_ofRingAut_rat :
    letI := SingleObj.commMonoidalCategory ℂ
    letI : Linear ℚ (SingleObj ℂ) := SingleObj.linearOfAlgebra
    ∃ S : TensorGroupAction ℚ (RingAut ℂ) (SingleObj ℂ), S.action = GroupAction.ofRingAut ℂ := by
  let _ := SingleObj.commMonoidalCategory ℂ
  let _ : Linear ℚ (SingleObj ℂ) := SingleObj.linearOfAlgebra
  refine exists_of_linear _ fun σ => ⟨inferInstance, ⟨fun f q => ?_⟩⟩
  exact map_rat_smul (σ : ℂ →+* ℂ) q (show ℂ from f)

/-- Non-example. The action of the ring automorphisms of `ℂ` on the one-object monoidal
category of `ℂ`, now taken linear over `ℂ`, is not an action by tensor autoequivalences over
`ℂ`: complex conjugation sends `i • 1` to `-i`, not to `i • 1`. -/
theorem not_exists_ofRingAut_complex :
    letI := SingleObj.commMonoidalCategory ℂ
    letI : Linear ℂ (SingleObj ℂ) := SingleObj.linearOfAlgebra
    ¬ ∃ S : TensorGroupAction ℂ (RingAut ℂ) (SingleObj ℂ),
      S.action = GroupAction.ofRingAut ℂ := by
  let _ := SingleObj.commMonoidalCategory ℂ
  let _ : Linear ℂ (SingleObj ℂ) := SingleObj.linearOfAlgebra
  rintro ⟨S, hS⟩
  have h := map_smul S (starRingAut : RingAut ℂ) Complex.I
    (X := SingleObj.star ℂ) (Y := SingleObj.star ℂ) (1 : ℂ)
  rw [hS] at h
  have h1 : (starRingAut : RingAut ℂ) (Complex.I • (1 : ℂ)) =
      Complex.I • (starRingAut : RingAut ℂ) (1 : ℂ) := h
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

end Galois

end TensorCat.TensorGroupActionSanity
