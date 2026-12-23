import Canon.Published3.SimplicialSet.LiftSpaceCurry

/-!
# Tests for maps into spaces of lifts

Currying is computed on simplices and compared with currying into the internal hom.  It is a
bijection from the maps `S ⊗ W ⟶ X` over `T` to the maps `W ⟶ Map_T(S, X)`, natural in `W` and `S`.
-/

namespace Published3.LiftSpaceCurrySanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite LiftSpace

universe u

variable {S' S T X W W' : SSet.{u}} (p : S ⟶ T) (q : X ⟶ T)

/-- The evaluation of lifts, as a map `S ⊗ Map_T(S, X) ⟶ X`. -/
noncomputable def ev : S ⊗ Export.liftSpace p q ⟶ X :=
  InfinityCat.mapOver.ev p q

/-- The evaluation of lifts is a map over `T`. -/
theorem ev_comp : ev p q ≫ q = fst S _ ≫ p :=
  InfinityCat.mapOver.ev_comp p q

variable (h : S ⊗ W ⟶ X) (hh : h ≫ q = fst S W ≫ p)

/-- Value. The simplex of lifts at `w` sends a pair of a simplex `s` of `S` and an operator `α` to
`h (s, α^* w)`. -/
theorem curry_app_app {n m : ℕ} (w : W _⦋n⦌) (s : S _⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((curry p q h hh).app (op ⦋n⦌) w).1.app (op ⦋m⦌)
      ((s, SSet.stdSimplex.objEquiv.symm α) : (S ⊗ Δ[n] : SSet.{u}) _⦋m⦌) =
      h.app (op ⦋m⦌) ((s, W.map α.op w) : (S ⊗ W : SSet.{u}) _⦋m⦌) :=
  rfl

/-- Law. Evaluation of the induced map gives back the map over `T`. -/
theorem whiskerLeft_curry_ev : (S ◁ curry p q h hh) ≫ ev p q = h :=
  InfinityCat.mapOver.whiskerLeft_curry_ev p q h hh

/-- Universal property. Every map to the simplicial set of lifts is induced by exactly one map over
`T`. -/
theorem bijective_curry : Function.Bijective
    fun h : {h : S ⊗ W ⟶ X // h ≫ q = fst S W ≫ p} => curry p q h.1 h.2 := by
  refine ⟨fun h h' e => Subtype.ext ?_, fun z => ⟨⟨(S ◁ z) ≫ ev p q, ?_⟩, ?_⟩⟩
  · rw [← whiskerLeft_curry_ev p q h.1 h.2, ← whiskerLeft_curry_ev p q h'.1 h'.2]
    exact congrArg (fun z => (S ◁ z) ≫ ev p q) e
  · rw [Category.assoc, ev_comp, whiskerLeft_fst_assoc]
  · exact InfinityCat.mapOver.hom_ext p q (whiskerLeft_curry_ev p q _ _)

/-- Law. Precomposition with a map to `W` is precomposition in the second factor. -/
theorem comp_curry (f : W' ⟶ W) : f ≫ curry p q h hh =
    curry p q ((S ◁ f) ≫ h) (by rw [Category.assoc, hh, whiskerLeft_fst_assoc]) := by
  refine InfinityCat.mapOver.hom_ext p q ?_
  change (S ◁ (f ≫ curry p q h hh)) ≫ ev p q = (S ◁ curry p q _ _) ≫ ev p q
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev, whiskerLeft_curry_ev]

/-- Law. Restriction of lifts along a map to `S` is precomposition in the first factor. -/
theorem curry_restrict (v : S' ⟶ S) : curry p q h hh ≫ Export.liftSpace.restrict v p q =
    curry (v ≫ p) q ((v ▷ W) ≫ h) (by rw [Category.assoc, hh, whiskerRight_fst_assoc]) := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_)
  change (v ▷ _) ≫ (S ◁ _) ≫ h = (S' ◁ _) ≫ (v ▷ _) ≫ h
  rw [whisker_exchange_assoc]

/-- Value. Followed by the map from the lifts to the internal hom it is the usual currying. -/
theorem curry_comp_ihom : curry p q h hh ≫ MonoidalClosed.curry (ev p q) =
    MonoidalClosed.curry h := by
  rw [← MonoidalClosed.curry_natural_left, whiskerLeft_curry_ev]

end Published3.LiftSpaceCurrySanity
