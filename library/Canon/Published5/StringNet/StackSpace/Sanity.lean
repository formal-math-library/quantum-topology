import Canon.Lemmas.Published5.StringNet.StackLaws
import Canon.Lemmas.TensorCat.PointedSkelHom
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Lemmas.TensorCat.TubeNetPointed
import Canon.Published5.StringNet.StackSpace

/-!
# Tests for the composition of string nets on the annulus

* The composition is the only bilinear map with the classes of stacks as values
  (`eq_stackSpace_iff`), and it is associative (`stackSpace_assoc`). The classes of the identity
  graphs are its units, for boundary values with any points (`identityGraph_stackSpace`,
  `stackSpace_identityGraph`).
* For colours in a group the string nets on the annulus without legs have a basis of loops around
  it, one for each element of the group, with the class of the empty graph for the unit element, and
  stacks of loops are multiplied like the elements (`exists_basis_loops`). So the composition is
  that of the group algebra.
-/

namespace Published5.StringNet.StackSpaceSanity

universe w v u

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

variable (k : Type w) [Field k]

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {V W X Y : CircleValue C}

/-- The composition is determined by the stacks of graphs. -/
theorem eq_stackSpace_iff
    {f : AnnulusSpace k V W →ₗ[k] AnnulusSpace k W X →ₗ[k] AnnulusSpace k V X} :
    f = stackSpace k ↔ ∀ G₁ G₂, f (SpaceWithLegs.mk k G₁) (SpaceWithLegs.mk k G₂) =
      SpaceWithLegs.mk k (stackGraph G₁ G₂) :=
  ⟨fun h => h ▸ stackSpace_mk k, fun h => SpaceWithLegs.hom_ext fun G₁ => SpaceWithLegs.hom_ext
    fun G₂ => (h G₁ G₂).trans (stackSpace_mk k G₁ G₂).symm⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The composition is associative. -/
theorem stackSpace_assoc (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (x : AnnulusSpace k V W) (y : AnnulusSpace k W X) (z : AnnulusSpace k X Y) :
    stackSpace k (stackSpace k x y) z = stackSpace k x (stackSpace k y z) :=
  Published5.StringNet.stackSpace_assoc k (isUnitCentral_of_surjective k hk) x y z

/-- The identity graph on top of string nets does not change them. -/
theorem identityGraph_stackSpace (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (x : AnnulusSpace k V W) : stackSpace k (SpaceWithLegs.mk k (identityGraph V)) x = x :=
  mk_identityGraph_stackSpace k (isUnitCentral_of_surjective k hk) x

/-- The identity graph below string nets does not change them. -/
theorem stackSpace_identityGraph (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (x : AnnulusSpace k V W) : stackSpace k x (SpaceWithLegs.mk k (identityGraph W)) = x :=
  stackSpace_mk_identityGraph k (isUnitCentral_of_surjective k hk) x

end General

section Loops

variable {A : Type u} [Group A]

open Classical in
/-- Cut nets with one strand are a basis, and are multiplied like their colours. -/
theorem exists_basis_tube {T : PointedSkel k A} (hT : T.as = 1) :
    ∃ b : Module.Basis A k (Tube.Hom k T T), b 1 = Tube.id k T ∧
      ∀ x y, Tube.comp k T T T (b x) (b y) = b (y * x) := by
  obtain ⟨t⟩ := T
  obtain rfl : t = 1 := hT
  have h1 : ∀ x : A, x * 1 = 1 * x := fun x => (mul_one x).trans (one_mul x).symm
  have hi : LinearIndependent k fun x : A => Tube.pointedNet (k := k) (h1 x) := by
    have h := DFinsupp.linearIndependent_single (R := k) (φ := fun _ => Unit)
      (fun (X : PointedSkel k A) _ => (PointedSkel.ofScalar (h1 X.as) 1 : X ⊗ ⟨1⟩ ⟶ ⟨1⟩ ⊗ X))
      fun X => linearIndependent_unique_iff.2 fun h => one_ne_zero (congrArg Subtype.val h)
    exact (h.map' (Tube.homEquivPointedSkel (k := k) _ _).symm.toLinearMap (LinearEquiv.ker _)).comp
      (fun x : A => ⟨⟨x⟩, ()⟩) fun x y h => congrArg (fun X => X.1.as) h
  refine ⟨Module.Basis.mk hi fun t _ => ?_, ?_, fun x y => ?_⟩
  · induction t using Tube.Hom.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ h h' => exact Submodule.add_mem _ (h trivial) (h' trivial)
    | mk X f =>
      have : f = f.1 • (PointedSkel.ofScalar (h1 X.as) (1 : k) : X ⊗ ⟨1⟩ ⟶ ⟨1⟩ ⊗ X) :=
        PointedSkel.hom_ext (mul_one f.1).symm
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨X.as, rfl⟩)
  · rw [Module.Basis.mk_apply, ← Tube.pointedNet_one]
  · rw [Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply, Tube.pointedNet_comp]

/-- **Loops around the annulus**: for colours in a group `A` the string nets on the annulus without
legs have a basis numbered by `A`, and the composition multiplies its members. The unit is the class
of the empty graph. -/
theorem exists_basis_loops [PivotalCategoryB (PointedSkel k A)]
    {V : CircleValue (PointedSkel k A)} (hV : V.points = []) :
    ∃ b : Module.Basis A k (AnnulusSpace k V V), b 1 = SpaceWithLegs.mk k (identityGraph V) ∧
      ∀ x y, stackSpace k (b x) (b y) = b (y * x) := by
  have hk : Function.Surjective (algebraMap k (End (𝟙_ (PointedSkel k A)))) :=
    fun (f : 𝟙_ (PointedSkel k A) ⟶ 𝟙_ _) => ⟨f.1, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact PointedSkel.hom_ext (mul_one f.1)⟩
  have h0 : ∀ x ∈ V.points, x.1 + 0 ∈ Ioo (0 : ℝ) 1 := by simp [hV]
  have hT : (listObj (fun X => X) V.colours).as = 1 := by
    simp [CircleValue.colours, hV]
  obtain ⟨b, h1, hb⟩ := exists_basis_tube k hT
  have he := cutEquiv_stackSpace h0 h0 h0 k (isUnitCentral_of_surjective k hk)
  have hi := cutEquiv_identityGraph k (isUnitCentral_of_surjective k hk) h0
  generalize cutEquiv k (isUnitCentral_of_surjective k hk) h0 h0 = e at he hi
  refine ⟨b.map e.symm, ?_, fun x y => e.injective ?_⟩
  · rw [b.map_apply, h1, ← hi, e.symm_apply_apply]
  rw [he, b.map_apply, b.map_apply, b.map_apply, e.apply_symm_apply, e.apply_symm_apply,
    e.apply_symm_apply, hb]

end Loops

end Published5.StringNet.StackSpaceSanity
