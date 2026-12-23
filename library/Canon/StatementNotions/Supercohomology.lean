import Canon.HigherFusion.FusionTwo.Supergroup
import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Twisted equivariant supercohomology in degree four

The supercohomology group `SH⁴(X)` of a superspace `X` consists of the homotopy classes of maps of
superspaces from `X` to the superspace `Σ⁴SH`.  A finite supergroup `(G, ε)` gives a superspace, the
classifying space `BG` on which `Bℤ/2` acts through `ε`, and its supercohomology is the twisted
equivariant supercohomology `SH⁴_{Bℤ/2}(BG)`.

## Main definitions

* `StatementNotions.supercohomologyFour`: the functor `SH⁴` from superspaces to abelian groups.
* `StatementNotions.classifyingSuperspace S`: the superspace `BG` of a finite supergroup `(G, ε)`.
* `StatementNotions.SupercohomologyModPoint S`: the supercohomology of `BG` modulo the point.
-/

open CategoryTheory Simplicial Opposite HigherFusion

namespace StatementNotions

instance : SSet.KanComplex supercohomologySpace.X := kanComplex_supercohomologySpace

/-- The sum of homotopy classes of maps to `Σ⁴SH` is given by stacks of cocycles. -/
noncomputable instance (X : Superspace.{0}) :
    AddCommGroup (SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) :=
  (existsUnique_addCommGroup X).choose

/-- The functor `SH⁴` that takes a superspace `X` to its supercohomology group in degree four, the
group of homotopy classes of maps of superspaces from `X` to `Σ⁴SH`.  It is the functor of the first
source, the homotopy classes of maps to the component of `sVect` in the Witt superspace
`HigherFusion.witt`: `exists_supercohomologyFour_equiv_witt`.

`Σ⁴SH` is equivalent to this component: `areEquivalent_supercohomologySpace_wittCover`.  Here it is
the explicit form that the source names, the extended supercohomology of Wang and Gu, as in the
second source.  Proved are also:

* Up to isomorphisms of `(G, ε)`, the classes in `SH⁴(G, ε)` with `ε ≠ 1` are the fermionic strongly
  fusion 2-categories up to monoidal equivalence: `nonempty_supercohomologyFour_equiv`.
* The group of the point is that of the Witt classes over the component of `sVect`:
  `nonempty_addEquiv_wittClassesOverSVect`.
* The layers of a class obey the twisted differentials of the second source:
  `exists_cls_eq_add_iff`.
* The sum comes from a map `Σ⁴SH × Σ⁴SH ⟶ Σ⁴SH`: `add_eq_mapSpacePost`.

See more: dhjnppry-classification-fusion-2 p.46
See more: johnson-freyd-classification-topological-orders p.23
Convention: a map of superspaces is equivariant up to coherent homotopy, so the classes are the path components of the space of such maps; the sum of two cocycles with the same trivialisation of the twist is their stack, and the additional sign of `n₂ ∪ m₂` in it would give an isomorphic group. -/
noncomputable def supercohomologyFour : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := .of (SSet.π₀ (Superspace.mapSpace X.unop supercohomologySpace))
  map {X Y} f := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (SSet.mapπ₀ (Superspace.mapSpacePre f.unop supercohomologySpace)) fun a b => by
      obtain ⟨u, v, w, rfl, rfl, h⟩ := exists_isStack a b
      rw [(existsUnique_addCommGroup X.unop).choose_spec.1 u v w h]
      exact ((existsUnique_addCommGroup Y.unop).choose_spec.1 _ _ _ fun c b p => h c b _).symm)
  map_id X := by
    ext x
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rfl
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rfl

/-- The element `ε` of a finite supergroup `(G, ε)`, as an involution of the identity functor of
the groupoid with one object and automorphism group `G`. -/
def parityInvolution (S : FiniteSupergroup.{0}) : IdInvolution (SingleObj S.carrier) where
  app _ := S.parity
  naturality f := (Subgroup.mem_center_iff.1 S.parity_mem_center f).symm
  square _ := S.parity_mul_self

/-- The classifying space `BG` of a finite supergroup `(G, ε)`, as a superspace: `Bℤ/2` acts
through `ε`.  Every action of `Bℤ/2` on the classifying space of a group is of this form, for one
`ε` only: `HigherFusion.BZTwoSanity.action_on_classifyingSpace`.

See more: johnson-freyd-classification-topological-orders p.29 -/
noncomputable def classifyingSuperspace (S : FiniteSupergroup.{0}) : Superspace.{0} :=
  (parityInvolution S).superspace

/-- The map of classifying spaces of a homomorphism of finite supergroups. -/
noncomputable def classifyingMap {S T : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S T) :
    classifyingSuperspace S ⟶ classifyingSuperspace T :=
  IdInvolution.superspaceMap (SingleObj.mapHom _ _ f.1) fun _ => f.2

theorem classifyingMap_toPoint {S T : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S T) :
    classifyingMap f ≫ classifyingMap T.toPoint = classifyingMap S.toPoint := rfl

/-- The twisted equivariant supercohomology `SH⁴_{Bℤ/2}(BG)` of a finite supergroup `(G, ε)` modulo
the classes pulled back from the point.  These are the reduced classes without an anomaly.

The first source takes reduced classes with coefficients in the spectrum `sW`, whose superspace of
degree four is the Witt space `HigherFusion.witt` of fermionic topological orders (Remark V.2,
p. 26).  Over `BG` those without an anomaly, the pairs `(α, β)` of Definition V.1 with trivial `α`,
are the classes here, naturally in `(G, ε)`: `Delooping.exists_equiv_anomalyFreeClass`.  The classes
of maps to the Witt space form groups, naturally: `exists_addCommGroup_witt`.  Those of `BG` modulo
those of the point are the group here: `exists_surjective_modPoint`.

The reduced classes with an anomaly are left out.  The theorem on topological orders with emergent
fermions does not depend on them, as its orders are centres of fusion 2-categories.  Suppose that
all reduced classes of `(G, ε)`, with `ε ≠ 1`, classify topological orders with the point particles
of `(G, ε)`, and that those without an anomaly give centres.  Then the others give none, and every
centre with these point particles is the order of a class without an anomaly:
`Delooping.hasGappedBoundary_iff`.

See more: johnson-freyd-classification-topological-orders p.23
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.77
Convention: for spaces with an action a reduced class in Definition V.1 of the first source is a pair `(α, β)` with an anomaly `α`; the classes here are those with vanishing anomaly, which are the classes of Drinfeld centres. For `ε ≠ 1` their group is the cokernel of the second source, whose `G` is `G/ε` here. -/
def SupercohomologyModPoint (S : FiniteSupergroup.{0}) : Type :=
  supercohomologyFour.obj (op (classifyingSuperspace S)) ⧸
    (supercohomologyFour.map (classifyingMap S.toPoint).op).hom.range

noncomputable instance (S : FiniteSupergroup.{0}) : AddCommGroup (SupercohomologyModPoint S) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The pullback of classes modulo the point along a homomorphism of finite supergroups.

See more: standard textbooks -/
noncomputable def SupercohomologyModPoint.pullback {S T : FiniteSupergroup.{0}}
    (f : FiniteSupergroup.Hom S T) : SupercohomologyModPoint T →+ SupercohomologyModPoint S :=
  QuotientAddGroup.map _ _ (supercohomologyFour.map (classifyingMap f).op).hom (by
    rintro _ ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← classifyingMap_toPoint f, op_comp, supercohomologyFour.map_comp]
    rfl)

end StatementNotions
