import Canon.Lemmas.RefinedNotions.WittSpectrum.Fermionic
import Canon.Lemmas.RefinedNotions.WittSpectrum.Product
import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.GroupCohomology
import Canon.Lemmas.StatementNotions.Supercohomology.Spheres
import Canon.Lemmas.StatementNotions.Supercohomology.Square
import Canon.StatementNotions.SupercohomologySpace.Sanity
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Canon.Lemmas.StatementNotions.Supercohomology.ReducedSequence
import Canon.HigherFusion.FusionTwo.Classification.Parity.Sanity
import Canon.Lemmas.Superalgebra.Conjugation
import Canon.TensorCat.SuperVec.Sanity
import Canon.Lemmas.StatementNotions.Supercohomology.FermionPart
import Canon.Lemmas.StatementNotions.Supercohomology.PhasePart

/-!
# Tests of twisted equivariant supercohomology

Classes are added by stacking cocycles.  Supercohomology of the point has a class of order sixteen,
although no strictly equivariant map from the point to `Σ⁴SH` exists; it is the kernel of the map
from the Witt group to the super Witt group.  Supercohomology of fermion parity alone is trivial.
If fermion parity is trivial, the classes modulo the point are those of `H⁴(G; ℂˣ)`.  For the
product of fermion parity with a group `H` the twist disappears, and the classes are those of maps
from `BH` to `Σ⁴SH`.  For `H = ℤ/3 × ℤ/3` one of them does not come from the point.  If fermion
parity has index two in `G`, as in a group of order four, all classes do.

The classes modulo the point are the reduced classes with coefficients in the spectrum `sW`.
-/

namespace StatementNotions.SupercohomologySanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat Supercocycle Supersimplex
  FiniteSupergroup

/-! ### Stacks of cocycles -/

/-- Two cocycles with the same trivialisation of the twist have exactly one stack. -/
theorem existsUnique_isStack {ι : Type} (x y : Supersimplex ι) (h : y.parity = x.parity) :
    ∃! z, IsStack x y z :=
  ⟨stack x y h, isStack_iff.2 ⟨h, rfl⟩, fun _ hz => (isStack_iff.1 hz).choose_spec⟩

/-- Cocycles that consist of phases alone are multiplied. -/
theorem phase_isStack {ι : Type} {x y z : Supersimplex ι} (h : IsStack x y z) (hx : x.majorana = 0)
    (hx' : x.fermion = 0) (hy : y.majorana = 0) (hy' : y.fermion = 0) (a b c d e : ι) :
    z.phase a b c d e = x.phase a b c d e * y.phase a b c d e := by
  rw [h.2.2.2.2, hx, hx', hy, hy']
  simp [stackSign, stackExponent, cross, cupOne, fermionCoboundary]

/-- The stack of a cocycle with itself has no Majorana layer, and its fermion layer is the square
`n ∪₁ n` of the Majorana layer `n`. -/
theorem isStack_self {ι : Type} {x z : Supersimplex ι} (h : IsStack x x z) :
    z.majorana = 0 ∧ ∀ a b c d, z.fermion a b c d =
      x.majorana a c d * x.majorana a b c + x.majorana a b d * x.majorana b c d :=
  ⟨funext fun a => funext fun b => funext fun c => (h.2.2.1 a b c).trans
    (CharTwo.add_self_eq_zero _), fun a b c d => (h.2.2.2.1 a b c d).trans
    ((congrArg (· + _) (CharTwo.add_self_eq_zero _)).trans (zero_add _))⟩

/-! ### The homotopy groups -/

/-- The homotopy group of `Σ⁴SH` in the dimension `n + 1` is `A`. -/
def HasHomotopyGroup (n : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∃ e : supercohomologySpace.X.PtSimplex (n + 1) base → A, e.Surjective ∧
    ∀ f g fg i, Nonempty (SSet.PtSimplex.MulStruct f g fg i) ↔ e fg = e f + e g

/-- The homotopy groups of `Σ⁴SH` in the dimensions two, three and four are `ℤ/2`, `ℤ/2` and `ℂˣ`,
and the others are trivial. -/
theorem hasHomotopyGroup : HasHomotopyGroup 1 (ZMod 2) ∧ HasHomotopyGroup 2 (ZMod 2) ∧
    HasHomotopyGroup 3 (Additive ℂˣ) ∧
      ∀ n, n ≠ 1 → n ≠ 2 → n ≠ 3 → HasHomotopyGroup n (Fin 1) := by
  refine ⟨SupercohomologySpaceSanity.homotopy_two, SupercohomologySpaceSanity.homotopy_three, ?_,
    fun n h1 h2 h3 => ⟨fun _ => 0, fun _ => ⟨.const, Subsingleton.elim _ _⟩, fun f g fg i =>
      iff_of_true (SupercohomologySpaceSanity.homotopy_other (by omega) (by omega) (by omega)
        f g fg i) rfl⟩⟩
  obtain ⟨e, he, h⟩ := SupercohomologySpaceSanity.homotopy_four
  exact ⟨fun f => .ofMul (e f), fun a => (he a.toMul).imp fun _ => congrArg _, h⟩

/-! ### The supercohomology group -/

variable {X : Superspace.{0}}

/-- The class of a map of superspaces up to coherent homotopy. -/
noncomputable def cls (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    supercohomologyFour.obj (op X) :=
  SSet.π₀.mk f

/-- The cocycle of such a map on a simplex. -/
def cocycle (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (b : op ⦋0⦌ ⟶ c) (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c) :
    Supersimplex (Fin (c.unop.len + 1)) :=
  f.1.app c b p

/-- The sum of the classes of two cocycles is the class of their stack. -/
theorem cls_add_cls {f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (H : ∀ c b p, IsStack (cocycle f (c := c) b p) (cocycle g b p) (cocycle h b p)) :
    cls f + cls g = cls h :=
  (existsUnique_addCommGroup X).choose_spec.1 f g h H

/-- A class is zero if all its layers are trivial. -/
theorem cls_eq_zero {f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (h : ∀ c b p, (cocycle f (c := c) b p).majorana = 0 ∧ (cocycle f b p).fermion = 0 ∧
      (cocycle f b p).phase = 1) : cls f = 0 := by
  refine add_eq_left.1 (cls_add_cls (f := f) fun c b p => ?_)
  obtain ⟨h1, h2, h3⟩ := h c b p
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [h1, h2, h3, stackSign, stackExponent, cross, cupOne, fermionCoboundary]

/-- The cocycle `z` is the stack of `x` and `y`, except that the phases have the additional sign of
`n ∪ m`, where `n` and `m` are the Majorana layers of `x` and `y`. -/
def IsSignedStack {ι : Type} (x y z : Supersimplex ι) : Prop :=
  ∃ s, IsStack x y s ∧ z.parity = s.parity ∧ z.majorana = s.majorana ∧ z.fermion = s.fermion ∧
    ∀ a b c d e, z.phase a b c d e =
      s.phase a b c d e * (-1) ^ (x.majorana a b c * y.majorana c d e).val

/-- The additional sign gives an isomorphic group. -/
theorem exists_equiv_isSignedStack (X : Superspace.{0}) :
    ∃ e : supercohomologyFour.obj (op X) ≃ supercohomologyFour.obj (op X), ∀ f g h,
      (∀ c b p, IsSignedStack (cocycle f (c := c) b p) (cocycle g b p) (cocycle h b p)) →
        e (cls f) + e (cls g) = e (cls h) := by
  refine ⟨squareEquiv X, fun f g h H =>
    Eq.trans ?_ (classSum_squareEquiv (f := f) (g := g) fun p => ?_)⟩
  · obtain ⟨u, v, w, hu, hv, h'⟩ := exists_isStack (squareEquiv X (SSet.π₀.mk f))
      (squareEquiv X (SSet.π₀.mk g))
    exact (congrArg₂ (fun a b : supercohomologyFour.obj (op X) => a + b) hu.symm hv.symm).trans
      ((cls_add_cls h').trans ((classSum_of_isStack h').symm.trans (congrArg₂ classSum hu hv)))
  · obtain ⟨s, h1, h2, h3, h4, h5⟩ := H _ _ p
    obtain ⟨e, rfl⟩ := isStack_iff.1 h1
    exact ⟨e, h2, h3, h4, h5⟩

/-- Every class is the class of a map. -/
theorem cls_surjective : Function.Surjective (cls (X := X)) := SSet.π₀.mk_surjective

/-- Homotopic maps of superspaces, and no others, have the same class. -/
theorem cls_toMapSpace_eq_iff (f g : X ⟶ supercohomologySpace) :
    cls (Superspace.toMapSpace f) = cls (Superspace.toMapSpace g) ↔ Superspace.Homotopic f g :=
  Iff.rfl

/-- Pullback of the class of a map is the class of the composite. -/
theorem map_cls_toMapSpace {Y : Superspace.{0}} (f : X ⟶ Y) (g : Y ⟶ supercohomologySpace) :
    supercohomologyFour.map f.op (cls (Superspace.toMapSpace g)) =
      cls (Superspace.toMapSpace (f ≫ g)) := rfl

/-! ### Other models of `Σ⁴SH` -/

section OtherModel

variable {Y Z : Superspace.{0}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]

/-- The operator from a vertex to the simplices of a given dimension. -/
def fromVertex (c : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ c :=
  (SimplexCategory.const c.unop ⦋0⦌ 0).op

theorem eq_of_vertex {c : SimplexCategoryᵒᵖ} (θ θ' : op ⦋0⦌ ⟶ c) : θ = θ' :=
  Quiver.Hom.unop_inj (by ext : 3; exact Subsingleton.elim (α := Fin 1) _ _)

/-- Composition with a map of superspaces `b` up to coherent homotopy, on spaces of such maps. -/
noncomputable def postcomp (X : Superspace.{0}) (b : (Superspace.mapSpace Y Z) _⦋0⦌) :
    Superspace.mapSpace X Y ⟶ Superspace.mapSpace X Z where
  app n := ↾fun a => ⟨{
      app := fun c θ => ↾fun p => b.1.app c (fromVertex c) (p.1, a.1.app c θ p)
      naturality := fun {c d} φ θ => by
        ext p
        exact (congrArg₂ (fun t y => b.1.app d t (_, y)) (eq_of_vertex _ _)
          (congrArg (fun m => m p) (a.1.naturality φ θ))).trans
          (congrArg (fun m => m (p.1, a.1.app c θ p)) (b.1.naturality φ (fromVertex c))) },
    fun c θ z p => (congrArg (fun y => b.1.app c (fromVertex c) (_, y)) (a.2 c θ z p)).trans
      (b.2 c (fromVertex c) z (p.1, a.1.app c θ p))⟩

/-- Restriction along a map of superspaces `a` up to coherent homotopy, on spaces of such maps. -/
noncomputable def precomp (a : (Superspace.mapSpace X Y) _⦋0⦌) (Z : Superspace.{0})
    [SSet.KanComplex Z.X] : Superspace.mapSpace Y Z ⟶ Superspace.mapSpace X Z where
  app n := ↾fun b => ⟨{
      app := fun c θ => ↾fun p => b.1.app c θ (p.1, a.1.app c (fromVertex c) p)
      naturality := fun {c d} φ θ => by
        ext p
        exact (congrArg (fun y => b.1.app d (θ ≫ φ) (_, y))
          ((congrArg (fun t => a.1.app d t _) (eq_of_vertex _ _)).trans
            (congrArg (fun m => m p) (a.1.naturality φ (fromVertex c))))).trans
          (congrArg (fun m => m (p.1, a.1.app c (fromVertex c) p)) (b.1.naturality φ θ)) },
    fun c θ z p => (congrArg (fun y => b.1.app c θ (_, y)) (a.2 c (fromVertex c) z p)).trans
      (b.2 c θ z (p.1, a.1.app c (fromVertex c) p))⟩

theorem postcomp_app_eq (a : (Superspace.mapSpace X Y) _⦋0⦌) (b : (Superspace.mapSpace Y Z) _⦋0⦌) :
    (postcomp X b).app (op ⦋0⦌) a = (precomp a Z).app (op ⦋0⦌) b := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => ?_))
  obtain rfl := eq_of_vertex θ (fromVertex c)
  rfl

/-- The maps of superspaces `f` and `g`, up to coherent homotopy, are inverse on the side of `Y`. -/
def IsLeftInverse (f : (Superspace.mapSpace Y Z) _⦋0⦌) (g : (Superspace.mapSpace Z Y) _⦋0⦌) : Prop :=
  SSet.π₀.mk ((postcomp Y g).app (op ⦋0⦌) f) = SSet.π₀.mk (Superspace.toMapSpace (𝟙 Y))

theorem IsLeftInverse.leftInverse {f : (Superspace.mapSpace Y Z) _⦋0⦌}
    {g : (Superspace.mapSpace Z Y) _⦋0⦌} (h : IsLeftInverse f g) (X : Superspace.{0}) :
    Function.LeftInverse (SSet.mapπ₀ (postcomp X g)) (SSet.mapπ₀ (postcomp X f)) := by
  intro x
  induction x with | mk a
  refine (congrArg _ (SSet.mapπ₀_mk _ _)).trans ((SSet.mapπ₀_mk _ _).trans ?_)
  have e : (postcomp X g).app (op ⦋0⦌) ((postcomp X f).app (op ⦋0⦌) a) =
    (postcomp X ((postcomp Y g).app (op ⦋0⦌) f)).app (op ⦋0⦌) a := rfl
  rw [e, postcomp_app_eq]
  exact (SSet.mapπ₀_mk (precomp a Y) _).symm.trans ((congrArg _ h).trans ((SSet.mapπ₀_mk _ _).trans
    (congrArg SSet.π₀.mk (postcomp_app_eq a _).symm)))

/-- **Other models.**  A superspace `Y` that is homotopy equivalent to `supercohomologySpace`, as the
connective cover of the Witt groupoid over super vector spaces is by the source, gives the same
classes: composition with the equivalence `f` is a bijection, and it is natural in `X`. -/
theorem exists_equiv_mapSpace (f : (Superspace.mapSpace supercohomologySpace Y) _⦋0⦌)
    (g : (Superspace.mapSpace Y supercohomologySpace) _⦋0⦌) (hf : IsLeftInverse f g)
    (hg : IsLeftInverse g f) :
    ∃ e : ∀ X : Superspace.{0}, supercohomologyFour.obj (op X) ≃ SSet.π₀ (Superspace.mapSpace X Y),
      (∀ X a, e X (cls a) = SSet.π₀.mk ((postcomp X f).app (op ⦋0⦌) a)) ∧
        ∀ (X X' : Superspace.{0}) (v : X ⟶ X') (x : supercohomologyFour.obj (op X')),
          e X (supercohomologyFour.map v.op x) =
            SSet.mapπ₀ (Superspace.mapSpacePre v Y) (e X' x) := by
  refine ⟨fun X => ⟨SSet.mapπ₀ (postcomp X f), SSet.mapπ₀ (postcomp X g), hf.leftInverse X,
    hg.leftInverse X⟩, fun X a => SSet.mapπ₀_mk _ _, fun X X' v x => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
  exact (SSet.mapπ₀_mk (postcomp X f) _).trans ((SSet.mapπ₀_mk (Superspace.mapSpacePre v Y)
    ((postcomp X' f).app (op ⦋0⦌) a)).symm.trans (congrArg _ (SSet.mapπ₀_mk _ _).symm))

end OtherModel

/-! ### Values -/

/-- Maps from the free orbit of fermion parity are the path components of the target. -/
theorem exists_equiv_π₀ :
    ∃ e : SSet.π₀ supercohomologySpace.X ≃
        supercohomologyFour.obj (op (classifyingSuperspace fermionParity)),
      ∀ f : classifyingSuperspace fermionParity ⟶ supercohomologySpace,
        e (SSet.π₀.mk (f.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star ℤˣ)))) =
          cls (Superspace.toMapSpace f) := by
  let o := freeOrbitUnits (parityInvolution fermionParity) rfl
  exact ⟨Equiv.ofBijective _ ⟨o.mapπ₀_orbitMap_injective, o.mapπ₀_orbitMap_surjective⟩,
    fun f => o.mapπ₀_orbitMap_mk (Superspace.toMapSpace f)⟩

/-- Supercohomology of fermion parity alone is trivial. -/
theorem subsingleton_fermionParity :
    Subsingleton (supercohomologyFour.obj (op (classifyingSuperspace fermionParity))) := by
  obtain ⟨e, -⟩ := exists_equiv_π₀
  refine ⟨fun a b => e.symm.injective ?_⟩
  generalize e.symm a = a, e.symm b = b
  induction a with | mk x
  induction b with | mk y
  obtain ⟨d, h1, h0⟩ := exists_edge_supercohomologySpace x y
  exact SSet.π₀.sound (SSet.Edge.mk d h1 h0)

/-- The classifying space of the trivial group has one simplex in each dimension. -/
theorem subsingleton_point (n : ℕ) : Subsingleton ((classifyingSuperspace point).X _⦋n⦌) :=
  FurtherProofs.EmergentFermions.subsingleton_point n

/-- No strictly equivariant map from a point to `Σ⁴SH` exists. -/
theorem isEmpty_hom_point : IsEmpty (classifyingSuperspace point ⟶ supercohomologySpace) := by
  refine ⟨fun f => ?_⟩
  let z : BZTwo.{0}.X _⦋1⦌ := ComposableArrows.mk₁ (X₀ := SingleObj.star Parity.{0})
    (X₁ := SingleObj.star Parity.{0}) (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{0})
  let σ : (classifyingSuperspace point).X _⦋1⦌ := (Functor.const _).obj (SingleObj.star Unit)
  have h := (HigherCat.isModHom_iff_smulApp BZTwo.X _ _ f.hom).1 f.isModHom (op ⦋1⦌) z σ
  have hσ : HigherCat.smulApp BZTwo.X (classifyingSuperspace point).X z σ = σ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  rw [hσ] at h
  have h' := congrArg (fun y : Supersimplex (Fin 2) => y.parity 0 1) h
  exact one_ne_zero (α := ZMod 2) (left_eq_add.1 h')

/-- The class of the point whose Majorana layer is the twist is of order sixteen. -/
theorem addOrderOf_cls_twistMap :
    addOrderOf (cls (twistMap (classifyingSuperspace point))) = 16 :=
  FurtherProofs.EmergentFermions.addOrderOf_twistClass

/-- Supercohomology of the point has a class whose Majorana layer is the twist.  It is of order
sixteen and is not the double of a class. -/
theorem exists_majorana_eq_twist :
    ∃ f : (Superspace.mapSpace (classifyingSuperspace point) supercohomologySpace) _⦋0⦌,
      (∀ c b p, (cocycle f (c := c) b p).majorana = twist (cocycle f b p).parity) ∧
        addOrderOf (cls f) = 16 ∧ ∀ x, cls f ≠ 2 • x := by
  let σ : (classifyingSuperspace point).X _⦋2⦌ := (Functor.const _).obj (SingleObj.star Unit)
  refine ⟨twistMap _, fun c b p => rfl, addOrderOf_cls_twistMap, ?_⟩
  let φ : supercohomologyFour.obj (op (classifyingSuperspace point)) →+ ZMod 2 :=
    AddMonoidHom.mk' (SSet.π₀.lift (sphereValue σ) fun _ _ e =>
      sphereValue_eq (subsingleton_point 1) σ e) fun a b => by
        obtain ⟨f, g, h, rfl, rfl, H⟩ := exists_isStack a b
        exact (congrArg _ (cls_add_cls H)).trans (sphereValue_stack σ H)
  intro x hx
  have h1 := congrArg φ hx
  rw [map_nsmul] at h1
  exact one_ne_zero ((sphereValue_twistMap σ).symm.trans (h1.trans (CharTwo.two_nsmul _)))

/-- Supercohomology of the point has an element of order sixteen. -/
theorem exists_addOrderOf_eq_sixteen :
    ∃ x : supercohomologyFour.obj (op (classifyingSuperspace point)), addOrderOf x = 16 :=
  ⟨_, addOrderOf_cls_twistMap⟩

/-- Supercohomology of the point is cyclic of order sixteen. -/
theorem nonempty_addEquiv_point :
    Nonempty (supercohomologyFour.obj (op (classifyingSuperspace point)) ≃+ ZMod 16) := by
  have h (x) : x ∈ AddSubgroup.zmultiples (cls (twistMap (classifyingSuperspace point))) := by
    obtain ⟨n, rfl⟩ := FurtherProofs.EmergentFermions.exists_zsmul_twistClass x
    exact ⟨n, rfl⟩
  exact ⟨(FurtherProofs.EmergentFermions.card_point ▸ zmodAddCyclicAddEquiv ⟨_, h⟩).symm⟩

open TensorCat in
attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.isFusion in
/-- Supercohomology of the point is the kernel of the map `[C] ↦ [C ⊠ sVect]` from the Witt group to
the super Witt group. -/
theorem exists_addEquiv_point_ker :
    ∃ S : WittGroup.{0, 0} ℂ →* SuperWittGroup.{0, 0} ℂ,
      (∀ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
        IsSuperization ℂ C.Obj P.emb → S (.mk C) = PresentedGroup.of P) ∧
      Nonempty (supercohomologyFour.obj (op (classifyingSuperspace point)) ≃+ Additive S.ker) := by
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  obtain ⟨K, hK, hc, hcard, -⟩ := exists_subgroup_isCyclic_card_sixteen.{0, 0}
    (fun C : NondegenerateBraidedFusionCat.{0, 0} ℂ => S (WittGroup.mk C) = 1)
    (fun _ => NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided)
    (fun _ => map_of_eq_one_iff_mem_zpowers S hS)
  obtain rfl : S.ker = K := by
    ext x
    obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    rw [MonoidHom.mem_ker, hK]
  obtain ⟨a⟩ := nonempty_addEquiv_point
  exact ⟨S, hS, ⟨a.trans (hcard ▸ zmodAddCyclicAddEquiv (G := Additive S.ker) inferInstance)⟩⟩

/-- Supercohomology of the free superspaces over spheres gives the homotopy groups of `Σ⁴SH`: they
are `ℤ/2`, `ℤ/2` and `ℂˣ` in the dimensions two, three and four and trivial in the others. -/
theorem spheres : Nonempty (supercohomologyFour.obj (op (freeSuperspace ∂Δ[3])) ≃+ ZMod 2) ∧
    Nonempty (supercohomologyFour.obj (op (freeSuperspace ∂Δ[4])) ≃+ ZMod 2) ∧
    Nonempty (supercohomologyFour.obj (op (freeSuperspace ∂Δ[5])) ≃+ Additive ℂˣ) ∧
    ∀ n, n ≠ 2 → n ≠ 3 → n ≠ 4 →
      Subsingleton (supercohomologyFour.obj (op (freeSuperspace ∂Δ[n + 1]))) :=
  ⟨nonempty_addEquiv_sphere_two, nonempty_addEquiv_sphere_three, nonempty_addEquiv_sphere_four,
    fun _ => subsingleton_sphere⟩

/-! ### The classifying space of a finite supergroup -/

/-- The edge of `BG` on an element of `G`. -/
def edge (S : FiniteSupergroup.{0}) (g : S.carrier) : (classifyingSuperspace S).X _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star S.carrier) (X₁ := SingleObj.star S.carrier) g

/-- The edge of `Bℤ/2` on the non-trivial element. -/
def loop : BZTwo.{0}.X _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star Parity.{0}) (X₁ := SingleObj.star Parity.{0})
    (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{0})

/-- The edges of `BG` are the elements of `G`. -/
theorem edge_bijective (S : FiniteSupergroup.{0}) : Function.Bijective (edge S) := by
  refine ⟨fun g h e => ?_, fun σ => ?_⟩
  · exact congrArg (fun σ => @id S.carrier (σ.map (homOfLE (Fin.zero_le 1)))) e
  · obtain ⟨_, _, g, h⟩ := ComposableArrows.mk₁_surjective σ
    exact ⟨g, h.symm⟩

/-- Fermion parity multiplies edges by `ε`. -/
theorem smul_edge (S : FiniteSupergroup.{0}) (g : S.carrier) :
    HigherCat.smulApp BZTwo.X (classifyingSuperspace S).X loop (edge S g) =
      edge S (S.parity * g) := by
  refine ComposableArrows.ext₁ rfl rfl
    (Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{0}) ≠ 1 :=
    fun h => absurd (congrArg ULift.down h) (by decide)
  exact congrArg (fun ε : S.carrier => ε * g) (if_neg h)

/-- The action of fermion parity is trivial exactly when there are no emergent fermions. -/
theorem smul_eq_self_iff (S : FiniteSupergroup.{0}) :
    (∀ n z σ, HigherCat.smulApp BZTwo.X (classifyingSuperspace S).X (n := n) z σ = σ) ↔
      ¬ S.IsFermionic := by
  refine ⟨fun h hS => hS ?_, fun h n z σ => ?_⟩
  · have := (edge_bijective S).1 ((smul_edge S 1).symm.trans (h _ loop (edge S 1)))
    rwa [mul_one] at this
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hε : S.parity = 1 := not_not.1 h
    have h' (w : Parity.{0}) : (parityInvolution S).pow w (SingleObj.star S.carrier) =
        (1 : S.carrier) := by
      unfold IdInvolution.pow
      split_ifs
      exacts [rfl, hε]
    exact (congrArg (fun ε : S.carrier => ε * σ.map f) (h' (z.map f))).trans (one_mul _)

/-- Fermion parity acts freely on the simplices if there are emergent fermions. -/
theorem smul_injective {S : FiniteSupergroup.{0}} (hS : S.IsFermionic) (n : SimplexCategoryᵒᵖ)
    (σ : (classifyingSuperspace S).X.obj n) :
    Function.Injective fun z => HigherCat.smulApp BZTwo.X (classifyingSuperspace S).X z σ := by
  intro z w h
  refine SupercohomologySpaceSanity.potential_injective (funext fun i => ?_)
  have h0 : (parityInvolution S).app (SingleObj.star S.carrier) = S.parity := rfl
  have h1 := mul_right_cancel ((vertexElement_smul h0 z σ i).symm.trans
    ((congrArg (vertexElement (θ := parityInvolution S) · i) h).trans
      (vertexElement_smul h0 w σ i)))
  have h2 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  refine h2 _ _ ?_
  split_ifs at h1 with h3 h4 h4
  exacts [iff_of_true h3 h4, (hS h1.symm).elim, (hS h1).elim, iff_of_false h3 h4]

/-! ### Classes modulo the point -/

/-- The group of a point is trivial. -/
theorem subsingleton_modPoint_point : Subsingleton (SupercohomologyModPoint point) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with | H a
  induction b using QuotientAddGroup.induction_on with | H b
  refine QuotientAddGroup.eq.2 ⟨-a + b, ?_⟩
  have h : classifyingMap (toPoint point) = 𝟙 _ := rfl
  rw [h, op_id, supercohomologyFour.map_id]
  rfl

/-- The group of fermion parity alone is trivial. -/
theorem subsingleton_modPoint_fermionParity :
    Subsingleton (SupercohomologyModPoint fermionParity) :=
  have := subsingleton_fermionParity
  QuotientAddGroup.mk_surjective.subsingleton

/-- The group is trivial if fermion parity is not trivial and has index two in `G`. -/
theorem subsingleton_modPoint_of_index {S : FiniteSupergroup.{0}} (hS : S.IsFermionic)
    (h : (Subgroup.zpowers S.parity).index = 2) : Subsingleton (SupercohomologyModPoint S) :=
  FurtherProofs.EmergentFermions.subsingleton_modPoint hS h

/-- Without emergent fermions supercohomology of `BG` splits into the classes of the point and the
classes modulo the point. -/
theorem nonempty_addEquiv_prod {S : FiniteSupergroup.{0}} (hS : ¬ S.IsFermionic) :
    Nonempty (supercohomologyFour.obj (op (classifyingSuperspace S)) ≃+
      SupercohomologyModPoint S × supercohomologyFour.obj (op (classifyingSuperspace point))) := by
  let s : Hom point S := ⟨1, (not_not.1 hS).symm⟩
  let i := (supercohomologyFour.map (classifyingMap S.toPoint).op).hom
  let r := (supercohomologyFour.map (classifyingMap s).op).hom
  have h (a) : r (i a) = a := by
    have h1 : supercohomologyFour.map (classifyingMap S.toPoint).op ≫
        supercohomologyFour.map (classifyingMap s).op = 𝟙 _ := by
      rw [← supercohomologyFour.map_comp, ← op_comp]
      exact supercohomologyFour.map_id _
    exact ConcreteCategory.congr_hom h1 a
  refine ⟨.ofBijective ((QuotientAddGroup.mk' i.range).prod r)
    ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun ⟨x, a⟩ => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hb)
    exact (congrArg i ((h a).symm.trans (congrArg Prod.snd hb))).trans (map_zero i)
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨b + i (a - r b), Prod.ext (QuotientAddGroup.mk_add_of_mem b ⟨_, rfl⟩)
      ((map_add r _ _).trans ((congrArg (r b + ·) (h _)).trans (add_sub_cancel _ _)))⟩

/-- If fermion parity is trivial, the classes modulo the point are the elements of `H⁴(G; ℂˣ)`:
there are no other layers than the phases. -/
theorem nonempty_groupCohomology_addEquiv {S : FiniteSupergroup.{0}} (hS : S.parity = 1) :
    Nonempty (groupCohomology (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 ≃+
      SupercohomologyModPoint S) :=
  let ⟨e, _⟩ := FurtherProofs.EmergentFermions.exists_equiv_groupCohomology hS
  ⟨e⟩

/-- The classes of the point vanish for fermion parity alone. -/
theorem not_injective_map_toPoint :
    ¬ Function.Injective (supercohomologyFour.map (classifyingMap fermionParity.toPoint).op) := by
  intro h
  have := subsingleton_fermionParity
  obtain ⟨x, hx⟩ := exists_addOrderOf_eq_sixteen
  have h0 : x = 0 := h (Subsingleton.elim _ _)
  rw [h0, addOrderOf_zero] at hx
  exact absurd hx (by decide)

/-- If there are emergent fermions, every class is the class of a strictly equivariant map. -/
theorem exists_mk_cls_toMapSpace {S : FiniteSupergroup.{0}} (hS : S.IsFermionic)
    (x : SupercohomologyModPoint S) :
    ∃ f : classifyingSuperspace S ⟶ supercohomologySpace,
      QuotientAddGroup.mk (cls (Superspace.toMapSpace f)) = x := by
  induction x using QuotientAddGroup.induction_on with | H x
  obtain ⟨a, rfl⟩ := cls_surjective x
  obtain ⟨f, hf⟩ := exists_toMapSpace (smul_injective hS) a
  exact ⟨f, congrArg QuotientAddGroup.mk hf⟩

/-- The product of fermion parity with a finite group. -/
abbrev parityProduct (H : Type) [Group H] [Finite H] : FiniteSupergroup.{0} where
  carrier := ℤˣ × H
  parity := (-1, 1)
  parity_mem_center := Subgroup.mem_center_iff.2 fun _ => Prod.ext (mul_comm _ _)
    ((mul_one _).trans (one_mul _).symm)
  parity_mul_self := Prod.ext ((neg_mul_neg 1 1).trans (one_mul 1)) (one_mul 1)

/-- For the product of fermion parity with a group `H`, the classes modulo the point are the
homotopy classes of maps of simplicial sets from `BH` to `Σ⁴SH`, added by stacks of cocycles. -/
theorem exists_equiv_homotopyClass (H : Type) [Group H] [Finite H] :
    ∃ e : HomotopyClass (nerve (SingleObj H)) supercohomologySpace.X ≃
        SupercohomologyModPoint (parityProduct H),
      (∀ f : classifyingSuperspace (parityProduct H) ⟶ supercohomologySpace,
        e (.mk (nerveMap (SingleObj.mapHom _ _ (MonoidHom.inr ℤˣ H)) ≫ f.hom)) =
          QuotientAddGroup.mk (cls (Superspace.toMapSpace f))) ∧
      ∀ f g h : nerve (SingleObj H) ⟶ supercohomologySpace.X,
        (∀ c x, IsStack (f.app c x) (g.app c x) (h.app c x)) →
          e (.mk f) + e (.mk g) = e (.mk h) := by
  let S := parityProduct H
  let o := freeSpaceProd (parityInvolution S) rfl
  have h0 (x) : (supercohomologyFour.map (classifyingMap S.toPoint).op).hom x = 0 := by
    let p : Hom S fermionParity := ⟨MonoidHom.fst ℤˣ H, rfl⟩
    rw [← classifyingMap_toPoint p, op_comp, supercohomologyFour.map_comp]
    have := subsingleton_fermionParity
    exact (congrArg (supercohomologyFour.map (classifyingMap p).op).hom
      (Subsingleton.elim _ 0)).trans (map_zero _)
  let q : supercohomologyFour.obj (op (classifyingSuperspace S)) ≃ SupercohomologyModPoint S :=
    .ofBijective QuotientAddGroup.mk ⟨fun a b h => by
      obtain ⟨x, hx⟩ := QuotientAddGroup.eq.1 h
      exact neg_add_eq_zero.1 (hx.symm.trans (h0 x)), QuotientAddGroup.mk_surjective⟩
  refine ⟨o.classEquiv.trans q, fun f => ?_, fun f g h H => ?_⟩
  · exact congrArg (fun f => q (cls (Superspace.toMapSpace f))) (o.extend_incl f)
  · refine congrArg q (cls_add_cls fun c b p => isStack_iff.2 ?_)
    obtain ⟨h1, h2⟩ := isStack_iff.1 (H c (o.proj.app c p.2))
    let r := potential (o.back.app c p.2)
    have h3 : (translate r (g.app c (o.proj.app c p.2))).parity =
        (translate r (f.app c (o.proj.app c p.2))).parity :=
      congrArg (fun γ i j => γ i j + (r i + r j)) h1
    refine ⟨h3, (congrArg (translate r) (h2.trans (sum_eq_stack _ _ h1).symm)).trans ?_⟩
    exact (sum_translate r _ _).symm.trans (sum_eq_stack _ _ h3)

/-- There is a supergroup with emergent fermions whose supercohomology does not come from the
point. -/
theorem exists_nontrivial_modPoint :
    ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧ Nontrivial (SupercohomologyModPoint S) := by
  let S : FiniteSupergroup.{0} :=
    { carrier := ProductGroup
      parity := (-1, 1)
      parity_mem_center := Subgroup.mem_center_iff.2 fun g => mul_comm g _
      parity_mul_self := by decide }
  obtain ⟨x, hx⟩ := exists_ne_mapπ₀ (θ := parityInvolution S) rfl (subsingleton_point 4)
    (classifyingMap S.toPoint)
  refine ⟨S, fun h => absurd (congrArg Prod.fst h) (by decide), ⟨QuotientAddGroup.mk x, 0, ?_⟩⟩
  intro h
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
  exact hx y hy

/-- In every exact sequence `SH⁴(pt) → SH⁴(BG) → R → H`, such as that of the reduced classes with an
anomaly in `H`, the classes modulo the point are the elements of `R` without an anomaly. -/
theorem exists_equiv_ker (S : FiniteSupergroup.{0}) {R H : Type} [AddCommGroup R] [AddCommGroup H]
    (q : supercohomologyFour.obj (op (classifyingSuperspace S)) →+ R) (δ : R →+ H)
    (hq : Function.Exact (supercohomologyFour.map (classifyingMap S.toPoint).op) q)
    (hδ : Function.Exact q δ) :
    ∃ e : SupercohomologyModPoint S ≃+ δ.ker, ∀ x, (e (QuotientAddGroup.mk x) : R) = q x :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq hq.addMonoidHom_ker_eq.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange q).trans
      (AddEquiv.addSubgroupCongr hδ.addMonoidHom_ker_eq.symm)), fun _ => rfl⟩

/-- **The reduced classes with coefficients in `sW`.**  The spectrum `sW` adds the fermionic Witt
group to `SH`, and its space in degree four is the 4-groupoid `Witt(sVec)`.  Its reduced classes
without anomaly, the twisted equivariant classes of `BG` modulo those of the point, are the classes
of `SH` modulo the point, naturally in the supergroup. -/
theorem exists_equiv_reducedClass (E : RefinedNotions.FermionicWittSpectrum) :
    ∃ e : ∀ S : FiniteSupergroup.{0}, SupercohomologyModPoint S ≃+ E.ReducedClass S,
      (∀ S a, e S (QuotientAddGroup.mk a) =
        QuotientAddGroup.mk (E.inclClass.app (op (classifyingSuperspace S)) a)) ∧
      ∀ (S T : FiniteSupergroup.{0}) (f : FiniteSupergroup.Hom S T) (x),
        e S (SupercohomologyModPoint.pullback f x) =
          RefinedNotions.SupercohomologyExtension.ReducedClass.pullback _ f (e T x) :=
  ⟨fun S => AddEquiv.ofBijective _ (E.comparison_bijective S), fun _ _ => rfl,
    fun _ _ f => E.comparison_pullback f⟩

/-- Every abelian group is the lowest homotopy group of an extension of `SH` with the same reduced
classes. -/
theorem exists_extension (A : Type) [AddCommGroup A] :
    ∃ E : RefinedNotions.SupercohomologyExtension, Nonempty (E.LowestGroup ≃+ A) ∧
      ∀ S, Function.Bijective (E.comparison S) :=
  ⟨RefinedNotions.splitExtension A, (RefinedNotions.exists_lowestGroup_addEquiv A).nonempty, fun _ =>
    RefinedNotions.SupercohomologyExtension.comparison_bijective
      (RefinedNotions.forgetAction_splitExtension_surjective A)⟩

/-- The pullback is given by the pullback of classes. -/
theorem pullback_mk {S T : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S T)
    (g : classifyingSuperspace T ⟶ supercohomologySpace) :
    SupercohomologyModPoint.pullback f (QuotientAddGroup.mk (cls (Superspace.toMapSpace g))) =
      QuotientAddGroup.mk (cls (Superspace.toMapSpace (classifyingMap f ≫ g))) := rfl

/-- The pullback along the identity is the identity. -/
theorem pullback_id (S : FiniteSupergroup.{0}) (x : SupercohomologyModPoint S) :
    SupercohomologyModPoint.pullback ⟨MonoidHom.id _, rfl⟩ x = x := by
  induction x using QuotientAddGroup.induction_on with | H x
  exact congrArg QuotientAddGroup.mk (ConcreteCategory.congr_hom (supercohomologyFour.map_id _) x)

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem pullback_comp {S T U : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S T)
    (g : FiniteSupergroup.Hom T U) (x : SupercohomologyModPoint U) :
    SupercohomologyModPoint.pullback ⟨g.1.comp f.1, (congrArg g.1 f.2).trans g.2⟩ x =
      SupercohomologyModPoint.pullback f (SupercohomologyModPoint.pullback g x) := by
  induction x using QuotientAddGroup.induction_on with | H x
  exact congrArg QuotientAddGroup.mk (ConcreteCategory.congr_hom
    (supercohomologyFour.map_comp (classifyingMap g).op (classifyingMap f).op) x)

section GroupCohomology

open FurtherProofs.EmergentFermions groupCohomology

/-- The identity of the coefficients `ℂˣ`, as a map along a homomorphism of groups. -/
abbrev coefficients {S T : FiniteSupergroup.{0}} (f : Hom S T) :
    Rep.res f.1 (Rep.trivial ℤ T.carrier (Additive ℂˣ)) ⟶ Rep.trivial ℤ S.carrier (Additive ℂˣ) :=
  𝟙 (Rep.trivial ℤ S.carrier (Additive ℂˣ))

/-- The class of the pullback of a group cocycle is the pullback of its class. -/
theorem phaseClass_cocyclesMap {S T : FiniteSupergroup.{0}} (hS : S.parity = 1) (hT : T.parity = 1)
    (f : Hom S T) (φ : cocycles (Rep.trivial ℤ T.carrier (Additive ℂˣ)) 4) :
    phaseClass hS (cocyclesMap f.1 (coefficients f) 4 φ) =
      SupercohomologyModPoint.pullback f (phaseClass hT φ) := by
  have h1 : iCocycles _ 4 (cocyclesMap f.1 (coefficients f) 4 φ) =
      (cochainsMap f.1 (coefficients f)).f 4 (iCocycles _ 4 φ) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ 4) φ
  have e : Family.ofPhase _ (deltaFour_homogeneous (cocyclesMap f.1 (coefficients f) 4 φ)) =
      (Family.ofPhase _ (deltaFour_homogeneous φ)).comap f.1 := by
    refine Family.ofPhase_congr (ν' := fun a b c d e => homogeneous (iCocycles _ 4 φ) (f.1 a)
      (f.1 b) (f.1 c) (f.1 d) (f.1 e)) (hν' := fun a b c d e g => deltaFour_homogeneous φ _ _ _ _ _ _)
      fun p q r s t => ?_
    rw [h1]
    refine congrArg (iCocycles _ 4 φ : (Fin 4 → T.carrier) → Additive ℂˣ) (funext fun i => ?_)
    fin_cases i <;> simp
  exact congrArg QuotientAddGroup.mk (Family.cls_congr hS e _ (e ▸ isInvariant_ofPhase _))

/-- If fermion parity is trivial, the classes modulo the point are the elements of `H⁴(G; ℂˣ)`, and
their pullback along a homomorphism of groups is that of group cohomology. -/
theorem exists_equiv_groupCohomology_map :
    ∃ e : ∀ S : FiniteSupergroup.{0}, S.parity = 1 →
        (groupCohomology (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 ≃+ SupercohomologyModPoint S),
      ∀ (S T : FiniteSupergroup.{0}) (hS : S.parity = 1) (hT : T.parity = 1) (f : Hom S T) x,
        e S hS (groupCohomology.map f.1 (coefficients f) 4 x) =
          SupercohomologyModPoint.pullback f (e T hT x) := by
  have h (S : FiniteSupergroup.{0}) (hS : S.parity = 1) :
      ∃ e : groupCohomology (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 ≃+ SupercohomologyModPoint S,
        ∀ φ, e (groupCohomology.π _ 4 φ) = phaseClass hS φ := by
    obtain ⟨e, he⟩ := exists_equiv_groupCohomology hS
    exact ⟨e, fun φ => (he φ _).2 ⟨_, hasPhase_map hS φ, rfl⟩⟩
  choose e he using h
  refine ⟨e, fun S T hS hT f x => ?_⟩
  induction x using groupCohomology_induction_on with | h φ
  rw [he, ← phaseClass_cocyclesMap hS, ← he]
  exact congrArg (e S hS) (π_map_apply f.1 (coefficients f) 4 φ)

end GroupCohomology

end StatementNotions.SupercohomologySanity

/-! ### The layers and superalgebras -/

namespace AdditionalLemmas.SupercohomologySanity

open CategoryTheory MonoidalCategory TensorCat HigherFusion StatementNotions Supercocycle Supersimplex
  BrauerWall
open scoped TensorProduct

/-- The parity automorphism of a central simple superalgebra over the complex numbers is conjugation
by an even element if the class of the superalgebra is trivial, and by an odd element otherwise. -/
theorem isConjugation_parityAlgHom_iff (A : CentralSimpleSuperalgebra ℂ) (i : ZMod 2) :
    IsConjugation A.grading i (Algebra.parityAlgHom A.grading) ↔
      (i = 0 ↔ BrauerWallGroup.mk A = 1) := by
  have := A.isCentralSimple.nontrivial
  rcases Algebra.isSimpleRing_or_exists_odd_central A.grading two_ne_zero
    A.isCentralSimple.simple with hs | ⟨u, hu, huu, hc⟩
  · obtain ⟨n, _, 𝒱, _, hV⟩ := exists_isomorphic_endGrading_of_isSimpleRing two_ne_zero A hs
    have h1 : BrauerWallGroup.mk A = 1 := (BrauerWallGroup.mk_eq_mk
      (.of_isomorphic hV : IsEquivalent A (endAlgebra 𝒱))).trans (mk_endAlgebra 𝒱)
    have h0 := isConjugation_parityAlgHom_of_isomorphic hV
    exact ⟨fun h => iff_of_true (h.unique A.isCentralSimple h0) h1, fun h => h.2 h1 ▸ h0⟩
  · have h1 : BrauerWallGroup.mk A ≠ 1 := (BrauerWallGroup.mk_eq_mk
      (isEquivalent_clifford_of_odd_central two_ne_zero A hu huu hc)).trans_ne
        (mk_clifford_ne_one one_ne_zero two_ne_zero)
    have h0 := isConjugation_parityAlgHom_of_odd_central hu huu hc
    refine ⟨fun h => iff_of_false (fun hi => ?_) h1, fun h => ?_⟩
    · exact absurd (hi.symm.trans (h.unique A.isCentralSimple h0)) (by decide)
    · have h2 : i = 1 := (show ∀ i : ZMod 2, i ≠ 0 → i = 1 by decide) i fun hi => h1 (h.1 hi)
      exact h2 ▸ h0

/-- The grading of `Cliff(1) = ℂ[e] / (e ^ 2 - 1)`, in which `e` is odd. -/
noncomputable abbrev cliff : ZMod 2 → Submodule ℂ (QuadraticAlgebra ℂ 1 0) := cliffordGrading 1

/-- The exchange of the two factors of `Cliff(1) ⊗ Cliff(1)`. -/
noncomputable abbrev exchange : (cliff ᵍ⊗[ℂ] cliff) →ₐ[ℂ] cliff ᵍ⊗[ℂ] cliff :=
  (GradedTensorProduct.comm cliff cliff).toAlgHom

/-- The exchange is conjugation by an odd element, and not by an even one. -/
theorem isConjugation_exchange_iff (i : ZMod 2) :
    IsConjugation (TenfoldWay.tensorGrading cliff cliff) i exchange ↔ i = 1 := by
  have h := isConjugation_comm_clifford (k := ℂ) two_ne_zero
  have hc := (clifford (1 : ℂ) one_ne_zero two_ne_zero).isCentralSimple
  exact ⟨fun hi => hi.unique (hc.tensor hc) h, fun hi => hi ▸ h⟩

variable {ι : Type} (x : Supersimplex ι)

/-- The fermion layer is glued to the Majorana layer `n` as odd lines are to superalgebras.  The
twist acts on `n` by the degree `i` of the parity automorphism of `Cliff(1)`, and the square of `n`
is given by the degree `j` of the exchange of two factors `Cliff(1)`. -/
theorem coboundary_fermion_eq {i j : ZMod 2}
    (hi : IsConjugation cliff i (Algebra.parityAlgHom cliff))
    (hj : IsConjugation (TenfoldWay.tensorGrading cliff cliff) j exchange) (a b c d e : ι) :
    x.fermion b c d e + x.fermion a c d e + x.fermion a b d e + x.fermion a b c e +
        x.fermion a b c d = i * (twist x.parity a b c * x.majorana c d e) +
      j * (x.majorana a b c * x.majorana c d e) := by
  have h1 := (isConjugation_parityAlgHom_iff (clifford (1 : ℂ) one_ne_zero two_ne_zero) i).1 hi
  have h2 : i = 1 := (show ∀ i : ZMod 2, i ≠ 0 → i = 1 by decide) i
    fun h => mk_clifford_ne_one one_ne_zero two_ne_zero (h1.1 h)
  rw [coboundary_fermion, h2, (isConjugation_exchange_iff j).1 hj, one_mul, one_mul,
    fermionCoboundary, add_mul]

/-- The phases are glued to the fermion layer `n` as numbers are to super lines.  The twist acts on
`n` by the sign `r` of fermion parity on the odd line, and the square `n ∪₁ n` is given by the sign
`s` of the braiding of two odd lines. -/
theorem coboundary_phase_eq (hx : x.majorana = 0) {r s : ℂˣ}
    (hr : (parity ℂ).toIdInvolution.app (SuperVecSanity.oddLine ℂ) = (r : ℂ) • 𝟙 _)
    (hs : (β_ (SuperVecSanity.oddLine ℂ) (SuperVecSanity.oddLine ℂ)).hom = (s : ℂ) • 𝟙 _)
    (a b c d e f : ι) :
    x.phase b c d e f / x.phase a c d e f * x.phase a b d e f / x.phase a b c e f *
        x.phase a b c d f / x.phase a b c d e =
      r ^ (twist x.parity a b c * x.fermion c d e f).val *
        s ^ (cupOneSelf x.fermion a b c d e f).val := by
  have h1 {X : (SuperVec ℂ).1} (hX : 𝟙 X ≠ 0) {u : ℂˣ} (h : -𝟙 X = (u : ℂ) • 𝟙 X) : u = -1 :=
    Units.ext (smul_left_injective ℂ hX (h.symm.trans (neg_one_smul ℂ (𝟙 X)).symm))
  have := SuperVecSanity.simple_oddLine ℂ
  have := (SuperVecSanity.isFusion ℂ).simple_unit
  have := Simple.of_iso (SuperVecSanity.nonempty_oddLine_tensor_oddLine_iso_unit ℂ).some
  obtain rfl := h1 (id_nonzero _) ((ParitySanity.parity_odd ℂ).symm.trans hr)
  obtain rfl := h1 (id_nonzero _) ((SuperVecSanity.braiding_oddLine ℂ).symm.trans hs)
  have h2 : fermionCoboundary (twist x.parity) x.majorana = 0 := by
    funext a b c d e
    rw [fermionCoboundary, hx]
    exact mul_zero _
  rw [coboundary_phase, h2]
  simp [phaseCoboundary, cupTwo, neg_one_pow_val_add]

/-! ### The k-invariants and the action of fermion parity -/

open Opposite Simplicial
open StatementNotions.SupercohomologySanity (cls cocycle cls_surjective)

/-- **The k-invariants.** Supercohomology of the free superspace over `Bℤ/2` vanishes.  So neither
k-invariant of `Σ⁴SH` is trivial, and both are `Sq²`: otherwise the square of the generator of the
cohomology of `Bℤ/2` would be the Majorana layer of a class, or its third power the fermion layer. -/
theorem subsingleton_free_BZTwo :
    Subsingleton (supercohomologyFour.obj (op (freeSuperspace BZTwo.{0}.X))) :=
  have := FurtherProofs.EmergentFermions.subsingleton_homotopyClass_BZTwo
  (freeSpace BZTwo.{0}.X).classEquiv.symm.subsingleton

/-- **The layers of a class.** The layers of every class are glued as the invertible module
categories over `sVect` are.  The twist acts on the Majorana layer by the degree `i` of the parity
automorphism of `Cliff(1)`, and on the fermion layer by the sign `r` of fermion parity on the odd
line.  The squares of the layers are given by the degree `j` of the exchange of two factors
`Cliff(1)` and by the sign `s` of the braiding of two odd lines. -/
theorem exists_cls_eq_layers {X : Superspace.{0}} (ω : supercohomologyFour.obj (op X)) {i j : ZMod 2}
    {r s : ℂˣ} (hi : IsConjugation cliff i (Algebra.parityAlgHom cliff))
    (hj : IsConjugation (TenfoldWay.tensorGrading cliff cliff) j exchange)
    (hr : (parity ℂ).toIdInvolution.app (SuperVecSanity.oddLine ℂ) = (r : ℂ) • 𝟙 _)
    (hs : (β_ (SuperVecSanity.oddLine ℂ) (SuperVecSanity.oddLine ℂ)).hom = (s : ℂ) • 𝟙 _) :
    ∃ f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌, cls f = ω ∧
      ∀ n b σ,
        let x := cocycle f (c := n) b σ
        let t := twist x.parity
        (∀ a b c d e, x.fermion b c d e + x.fermion a c d e + x.fermion a b d e +
            x.fermion a b c e + x.fermion a b c d =
          i * (t a b c * x.majorana c d e) + j * (x.majorana a b c * x.majorana c d e)) ∧
        (x.majorana = 0 → ∀ a b c d e f,
          x.phase b c d e f / x.phase a c d e f * x.phase a b d e f / x.phase a b c e f *
              x.phase a b c d f / x.phase a b c d e =
            r ^ (t a b c * x.fermion c d e f).val * s ^ (cupOneSelf x.fermion a b c d e f).val) := by
  obtain ⟨f, rfl⟩ := cls_surjective ω
  exact ⟨f, rfl, fun n b σ => ⟨coboundary_fermion_eq _ hi hj, fun h => coboundary_phase_eq _ h hr hs⟩⟩

section TwistedDifferential

open FurtherProofs.EmergentFermions

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- **The twisted differential into the fermion layer** takes a cocycle `s` of degree one to its
product `t ∪ s` with the twist `t`.  Two classes of `BG` without a Majorana layer differ by phases
exactly when their fermion layers differ by a coboundary and such a product. -/
theorem exists_cls_eq_add_iff (hS : S.IsFermionic) {x y : GroupCocycle S γ}
    (hx : x.val.majorana = 0) (hy : y.val.majorana = 0) :
    (∃ z : GroupCocycle S γ, z.val.majorana = 0 ∧ z.val.fermion = 0 ∧
      (y.cls : supercohomologyFour.obj (op (classifyingSuperspace S))) = x.cls + z.cls) ↔
      ∃ (s : S.carrier → S.carrier → ZMod 2) (k : S.carrier → S.carrier → S.carrier → ZMod 2),
        (IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) ∧ twist s = 0 ∧
        (IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧
        (∀ a b, k a a b = 0 ∧ k a b b = 0) ∧ ∀ a b c d, y.val.fermion a b c d =
          x.val.fermion a b c d + twist γ a b c * s c d + coboundaryTwo k a b c d :=
  StatementNotions.exists_cls_eq_add_iff hS hx hy

/-- **The twisted differential into the phases** takes a cocycle `k` of degree two to the signs
`(-1) ^ (t ∪ k + k ∪ k)`.  If `G` has no homomorphism to `ℤ/2` that is trivial on `ε`, apart from the
trivial one, a class of phases alone is zero exactly when these are such signs up to a
coboundary. -/
theorem cls_eq_zero_iff_of_phase (hS : S.IsFermionic) {x : GroupCocycle S γ}
    (hx : x.val.majorana = 0) (hx' : x.val.fermion = 0)
    (h1 : ∀ s : S.carrier → S.carrier → ZMod 2,
      (IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) → twist s = 0 → s = 0) :
    (x.cls : supercohomologyFour.obj (op (classifyingSuperspace S))) = 0 ↔
      ∃ (k : S.carrier → S.carrier → S.carrier → ZMod 2)
        (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ),
        (IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧ coboundaryTwo k = 0 ∧
        (IsBasic fun v : Fin 4 → S.carrier => F (v 0) (v 1) (v 2) (v 3)) ∧
        ∀ a b c d e, x.val.phase a b c d e =
          (-1) ^ ((twist γ a b c + k a b c) * k c d e).val *
            (F b c d e / F a c d e * F a b d e / F a b c e * F a b c d) :=
  StatementNotions.cls_eq_zero_iff_of_phase hS hx hx' h1

end TwistedDifferential

end AdditionalLemmas.SupercohomologySanity
