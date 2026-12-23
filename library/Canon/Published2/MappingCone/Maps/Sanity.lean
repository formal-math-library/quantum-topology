/-
Tests for the structure maps of the reduced mapping cone.
-/
import Canon.Published2.MappingCone.Maps

/-!
# Tests for the structure maps of the reduced mapping cone

The two structure maps satisfy the gluing laws, are jointly surjective, and determine the maps out
of the mapping cone.  The inclusion of the target is an embedding.  A based map extends over the
mapping cone if and only if its composite is null-homotopic.
-/

namespace Published2.MappingCone.MapsSanity

open CategoryTheory Topology unitInterval

universe u

variable {X Y Z : PointedTopCat.{u}}

/-! ### The gluing laws -/

/-- The start of the cylinder is glued along the map. -/
theorem cylinderMap_zero (f : X ⟶ Y) (x : X.right) :
    cylinderMap f (x, 0) = (inclusion f).right.hom (f.right.hom x) :=
  Quot.sound (.base x)

/-- The end of the cylinder is collapsed to the base point. -/
theorem cylinderMap_one (f : X ⟶ Y) (x : X.right) :
    cylinderMap f (x, 1) = (reducedMappingCone f).pt :=
  Quot.sound (.apex x)

/-- The segment over the base point is collapsed to the base point. -/
theorem cylinderMap_pt (f : X ⟶ Y) (t : I) :
    cylinderMap f (X.pt, t) = (reducedMappingCone f).pt :=
  Quot.sound (.basepoint t)

/-- Every point of the mapping cone comes from the target or from the cylinder. -/
theorem eq_inclusion_or_eq_cylinderMap (f : X ⟶ Y) (q : (reducedMappingCone f).right) :
    (∃ y, q = (inclusion f).right.hom y) ∨ ∃ p, q = cylinderMap f p := by
  obtain ⟨p | y, rfl⟩ := Quot.mk_surjective q
  exacts [.inr ⟨p, rfl⟩, .inl ⟨y, rfl⟩]

/-- The inclusion of the target is injective. -/
theorem injective_inclusion (f : X ⟶ Y) : Function.Injective (inclusion f).right.hom := by
  classical
  have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  let r : (reducedMappingCone f).right → Y.right :=
    Quot.lift (Sum.elim (fun p => if p.2 = 0 then f.right.hom p.1 else Y.pt) id) (by
      rintro _ _ (x | x | t)
      · exact if_pos rfl
      · exact if_neg one_ne_zero
      · exact (ite_congr rfl (fun _ => hf) fun _ => rfl).trans (ite_self _))
  exact Function.LeftInverse.injective (g := r) fun _ => rfl

/-- The inclusion of the target is an embedding. -/
theorem isEmbedding_inclusion (f : X ⟶ Y) : IsEmbedding (inclusion f).right.hom := by
  have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (inclusion f).right.hom.continuous)
    fun V hV => isOpen_induced_iff.2 ?_⟩, injective_inclusion f⟩
  refine ⟨{q | Quot.lift (Sum.elim
    (fun p => f.right.hom p.1 ∈ V ∧ p.2 < 1 ∨ Y.pt ∈ V ∧ 0 < p.2) (· ∈ V)) ?_ q}, ?_, rfl⟩
  · rintro _ _ (x | x | t)
    · simp
    · simp
    · have h : t < 1 ∨ 0 < t := by
        by_contra! h
        exact zero_lt_one.not_ge (h.1.trans h.2)
      simp [hf, ← and_or_left, h]
  · refine isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨.union ?_ ?_, hV⟩)
    · exact (hV.preimage (f.right.hom.continuous.comp continuous_fst)).inter
        (isOpen_lt (by fun_prop) continuous_const)
    · exact isOpen_const.inter (isOpen_lt continuous_const (by fun_prop))

/-! ### Maps out of the mapping cone -/

/-- The glued map is the given one on the target. -/
theorem inclusion_glue (f : X ⟶ Y) (g : Y ⟶ Z)
    (H : ContinuousMap.BasedHomotopy (f ≫ g).right.hom (.const _ Z.pt) X.pt Z.pt) :
    inclusion f ≫ glue f g H = g :=
  rfl

/-- The glued map is the given homotopy on the cylinder. -/
theorem glue_cylinderMap (f : X ⟶ Y) (g : Y ⟶ Z)
    (H : ContinuousMap.BasedHomotopy (f ≫ g).right.hom (.const _ Z.pt) X.pt Z.pt)
    (x : X.right) (t : I) : (glue f g H).right.hom (cylinderMap f (x, t)) = H (t, x) :=
  rfl

/-- Two based maps out of the mapping cone are equal if they agree on the target and on the
cylinder. -/
theorem hom_ext (f : X ⟶ Y) {h k : reducedMappingCone f ⟶ Z}
    (h₁ : inclusion f ≫ h = inclusion f ≫ k)
    (h₂ : ∀ p, h.right.hom (cylinderMap f p) = k.right.hom (cylinderMap f p)) : h = k := by
  refine Under.UnderMorphism.ext (TopCat.hom_ext (ContinuousMap.ext fun q => ?_))
  obtain ⟨y, rfl⟩ | ⟨p, rfl⟩ := eq_inclusion_or_eq_cylinderMap f q
  · exact ConcreteCategory.congr_hom (congrArg CommaMorphism.right h₁) y
  · exact h₂ p

/-- The composite of a map and the inclusion in its mapping cone is null-homotopic, by the
cylinder. -/
theorem basedHomotopic_comp_inclusion (f : X ⟶ Y) :
    ContinuousMap.BasedHomotopic (f ≫ inclusion f).right.hom
      (.const _ (reducedMappingCone f).pt) X.pt (reducedMappingCone f).pt :=
  ⟨{ toFun := fun p => cylinderMap f (p.2, p.1)
     continuous_toFun := (cylinderMap f).continuous.comp continuous_swap
     map_zero_left := cylinderMap_zero f
     map_one_left := cylinderMap_one f
     prop' := fun t _ hx => by
       obtain rfl := hx
       exact cylinderMap_pt f t }⟩

/-- A based map extends over the mapping cone of `f` if and only if its composite with `f` is
null-homotopic. -/
theorem exists_inclusion_comp_eq_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    (∃ h : reducedMappingCone f ⟶ Z, inclusion f ≫ h = g) ↔
      ContinuousMap.BasedHomotopic (f ≫ g).right.hom (.const _ Z.pt) X.pt Z.pt := by
  refine ⟨?_, fun ⟨H⟩ => ⟨glue f g H, rfl⟩⟩
  rintro ⟨h, rfl⟩
  have hh : h.right.hom (reducedMappingCone f).pt = Z.pt :=
    ConcreteCategory.congr_hom (Under.w h) PUnit.unit
  exact ⟨{ toFun := fun p => h.right.hom (cylinderMap f (p.2, p.1))
           continuous_toFun := h.right.hom.continuous.comp
             ((cylinderMap f).continuous.comp continuous_swap)
           map_zero_left := fun x => congrArg h.right.hom (cylinderMap_zero f x)
           map_one_left := fun x => (congrArg h.right.hom (cylinderMap_one f x)).trans hh
           prop' := fun t _ hx => by
             obtain rfl := hx
             exact (congrArg h.right.hom (cylinderMap_pt f t)).trans hh }⟩

end Published2.MappingCone.MapsSanity
