/-
Tests for the homogeneous parts of an object of a graded tensor category.
-/
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Published2.Grading.Part
import Canon.TensorCat.Graded.Sanity

/-!
# Tests for the homogeneous parts

* An object is the direct sum of its homogeneous parts, which are homogeneous.
* The universal property of the inclusion.
* Values: a homogeneous object and a direct sum of two homogeneous objects; the representations of
  the group of signs, whose parts are the eigenspaces.
-/

namespace Published2.Grading.PartSanity

open CategoryTheory Limits

universe w v u

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasKernels C] (γ : TensorCat.Grading G C) (g : G) (X : C)

/-- Link. The projection onto a part followed by its inclusion is the idempotent of this degree. -/
theorem π_comp_ι : part.π γ g X ≫ part.ι γ g X = γ.proj g X :=
  kernel.lift_ι ..

/-- Property. The projection onto a homogeneous part is a retraction of its inclusion. -/
theorem ι_comp_π : part.ι γ g X ≫ part.π γ g X = 𝟙 _ := by
  have h := kernel.condition (𝟙 X - γ.proj g X)
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
  refine (cancel_mono (kernel.ι (𝟙 X - γ.proj g X))).1 ((Category.assoc ..).trans ?_)
  exact (congrArg (part.ι γ g X ≫ ·) (π_comp_ι γ g X)).trans
    (h.symm.trans (Category.id_comp _).symm)

/-- Property. The homogeneous part of degree `g` is homogeneous of degree `g`. -/
theorem component_part : γ.component g (part γ g X) := by
  refine γ.of_forall_hom_eq_zero fun a Z ha hZ f => ?_
  have h1 : part.ι γ g X ≫ γ.proj g X = part.ι γ g X := by
    rw [← π_comp_ι, ← Category.assoc, ι_comp_π, Category.id_comp]
  rw [← Category.id_comp f, ← ι_comp_π, ← h1, Category.assoc, Category.assoc,
    γ.proj_naturality, γ.proj_of_mem hZ, if_neg ha.symm, comp_zero, comp_zero]

/-- Property. The projection onto one part vanishes on the parts of other degrees. -/
theorem ι_comp_π_of_ne {g h : G} (hgh : g ≠ h) : part.ι γ g X ≫ part.π γ h X = 0 :=
  γ.eq_zero_of_ne hgh (component_part γ g X) (component_part γ h X) _

/-- Property. For a finite group every object is the direct sum of its homogeneous parts. -/
theorem sum_π_comp_ι [Fintype G] : ∑ g, part.π γ g X ≫ part.ι γ g X = 𝟙 X :=
  (Finset.sum_congr rfl fun g _ => π_comp_ι γ g X).trans (γ.sum_proj X)

/-- Property. Every morphism from an object of degree `g` to `X` factors through the homogeneous
part of degree `g`, in one way. -/
theorem existsUnique_comp_ι {Z : C} (hZ : γ.component g Z) (f : Z ⟶ X) :
    ∃! f' : Z ⟶ part γ g X, f' ≫ part.ι γ g X = f := by
  refine ⟨f ≫ part.π γ g X, ?_, fun f' hf' => ?_⟩
  · change (f ≫ part.π γ g X) ≫ part.ι γ g X = f
    rw [Category.assoc, π_comp_ι, γ.comp_proj_of_mem hZ, if_pos rfl]
  · rw [← hf', Category.assoc, ι_comp_π, Category.comp_id]

/-- Value. The part of degree `g` of a homogeneous object of degree `g` is the object. -/
theorem isIso_ι {X : C} (hX : γ.component g X) : IsIso (part.ι γ g X) := by
  refine ⟨part.π γ g X, ι_comp_π γ g X, ?_⟩
  rw [π_comp_ι, γ.proj_of_mem hX, if_pos rfl]

/-- Value. The other parts of a homogeneous object are zero. -/
theorem isZero_part {g h : G} (hgh : g ≠ h) {X : C} (hX : γ.component h X) :
    IsZero (part γ g X) := by
  rw [IsZero.iff_id_eq_zero, ← ι_comp_π,
    γ.eq_zero_of_ne hgh (component_part γ g X) hX (part.ι γ g X), zero_comp]

/-- Example. The parts of a direct sum of two homogeneous objects of different degrees are the
summands. -/
theorem nonempty_iso_part_biprod [HasBinaryBiproducts C] {g h : G} (hgh : g ≠ h) {Y Z : C}
    (hY : γ.component g Y) (hZ : γ.component h Z) : Nonempty (part γ g (Y ⊞ Z) ≅ Y) := by
  refine ⟨part.ι γ g (Y ⊞ Z) ≫ biprod.fst, biprod.inl ≫ part.π γ g (Y ⊞ Z), ?_, ?_⟩
  · have h0 : part.ι γ g (Y ⊞ Z) ≫ biprod.snd = 0 :=
      γ.eq_zero_of_ne hgh (component_part γ g _) hZ _
    have h1 : part.ι γ g (Y ⊞ Z) ≫ biprod.fst ≫ biprod.inl = part.ι γ g (Y ⊞ Z) := by
      have h := congrArg (part.ι γ g (Y ⊞ Z) ≫ ·) (biprod.total (X := Y) (Y := Z))
      rwa [Preadditive.comp_add, ← Category.assoc _ biprod.snd, h0, zero_comp, add_zero,
        Category.comp_id] at h
    rw [Category.assoc, ← Category.assoc biprod.fst, ← Category.assoc, h1, ι_comp_π]
  · rw [Category.assoc, ← Category.assoc (part.π γ g (Y ⊞ Z)), π_comp_ι, ← Category.assoc,
      γ.comp_proj_of_mem hY, if_pos rfl, biprod.inl_fst]

open TensorCat.GradedSanity TensorCat.RepParity in
/-- Example. In the representations of the group of signs, graded by parity, the part of degree `u`
of a representation is the subspace of the vectors on which `-1` acts as the scalar `u`. -/
theorem range_ι_parityGrading {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (u : ℤˣ)
    (V : FDRep k ℤˣ) :
    LinearMap.range (lin (Grading.part.ι (parityGrading k h2) u V)) = eigen V u := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨w, rfl⟩
    have h := lin_comm (Grading.part.ι (parityGrading k h2) u V) (-1) w
    rw [component_part (parityGrading k h2) u V w, map_smul] at h
    exact mem_eigen.2 h.symm
  · obtain ⟨f, hf, -⟩ := existsUnique_comp_ι (parityGrading k h2) u V (parity_part V u) (partι V u)
    let x : eigen V u := ⟨v, hv⟩
    exact ⟨lin f x, congrArg (fun g : TensorCat.RepParity.part V u ⟶ V => lin g x) hf⟩

end Published2.Grading.PartSanity
