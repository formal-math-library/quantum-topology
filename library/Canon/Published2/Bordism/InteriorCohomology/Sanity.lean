/-
Tests of the interior cohomology of a bordism and of the supported classes.
-/
import Canon.Bordism.Circle
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.TorusCohomology
import Canon.Lemmas.Links2.Cohomology.RelativeImage
import Canon.Published2.Bordism.InteriorCohomology

/-!
# Tests of the classes of a bordism that vanish on the boundary

The interior cohomology is the image of the cohomology relative to the boundary, it is everything
for a closed manifold and zero for a cylinder, and it is additive under disjoint union.  The
classes supported in a set grow with the set, and the interior cohomology of a disjoint union is
the direct sum of the classes supported in the two pieces.
-/

namespace Published2.Bordism.InteriorCohomologyTests

open AlgebraicTopology BordismB Set
open scoped Manifold

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-! ### The interior cohomology -/

/-- A class vanishes on the boundary exactly when it vanishes on both ends. -/
theorem mem_interiorCohomology_iff (S : BordismB M N) (n : ℕ)
    (c : singularCohomologyB ℝ S.carrier ℝ n) :
    c ∈ interiorCohomology S n ↔ singularCohomologyB.map ℝ ℝ n S.inEnd c = 0 ∧
      singularCohomologyB.map ℝ ℝ n S.outEnd c = 0 := by
  have hl : S.inEnd = (boundaryInclusion S).comp ContinuousMap.sumInl := rfl
  have hr : S.outEnd = (boundaryInclusion S).comp ContinuousMap.sumInr := rfl
  rw [hl, hr, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply]
  constructor
  · intro h
    rw [LinearMap.mem_ker.1 h, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ n _ h1 h2

/-- **The interior cohomology is the image of the cohomology relative to the boundary.** -/
theorem interiorCohomology_eq_range (S : BordismB M N) (n : ℕ) :
    interiorCohomology S n = LinearMap.range
      (relativeCohomology.forget ℝ S.carrier ℝ ((𝓡∂ (m + 1)).boundary S.carrier) n) := by
  have hemb : Topology.IsEmbedding (boundaryInclusion S) :=
    S.isClosedEmbedding_sumElim_ends.isEmbedding
  let e := hemb.toHomeomorph.trans (Homeomorph.setCongr S.range_sumElim_ends)
  have h1 : boundaryInclusion S = ((ContinuousMap.id S.carrier).restrict
      ((𝓡∂ (m + 1)).boundary S.carrier)).comp ⟨e, e.continuous⟩ := rfl
  have h2 : (ContinuousMap.id S.carrier).restrict ((𝓡∂ (m + 1)).boundary S.carrier) =
      (boundaryInclusion S).comp ⟨e.symm, e.symm.continuous⟩ :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (e.apply_symm_apply z)).symm
  rw [range_forget]
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [LinearMap.mem_ker, h2, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hx, map_zero]
  · rw [interiorCohomology, LinearMap.mem_ker, h1, singularCohomologyB.map_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]

/-- For a bordism without boundary the interior cohomology is the whole cohomology. -/
theorem interiorCohomology_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] (S : BordismB M N)
    (n : ℕ) : interiorCohomology S n = ⊤ := by
  have := singularCohomologyB.subsingleton_of_isEmpty (X := M.carrier ⊕ N.carrier) ℝ ℝ n
  exact LinearMap.ker_eq_top.2 (LinearMap.ext fun x => Subsingleton.elim _ _)

/-- A class of a cylinder that vanishes on the boundary is zero. -/
theorem interiorCohomology_cylinder (M : ClosedOrientedManifold m) (n : ℕ) :
    interiorCohomology (cylinder M) n = ⊥ := by
  refine eq_bot_iff.2 fun c hc => ?_
  exact injective_map_inEnd_cylinder M ℝ ℝ n
    (((mem_interiorCohomology_iff _ n c).1 hc).1.trans (map_zero _).symm)

/-- A class of a disjoint union is killed by a disjoint union of two maps exactly when its
restrictions to the two pieces are killed by the two maps. -/
theorem map_eq_zero_iff_of_comp {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace B] {f : C(X, A)} {g : C(Y, B)} {F : C(X ⊕ Y, A ⊕ B)}
    (hf : F.comp ContinuousMap.sumInl = ContinuousMap.sumInl.comp f)
    (hg : F.comp ContinuousMap.sumInr = ContinuousMap.sumInr.comp g) (n : ℕ)
    (c : singularCohomologyB ℝ (A ⊕ B) ℝ n) :
    singularCohomologyB.map ℝ ℝ n F c = 0 ↔
      singularCohomologyB.map ℝ ℝ n f (singularCohomologyB.map ℝ ℝ n ContinuousMap.sumInl c) = 0 ∧
        singularCohomologyB.map ℝ ℝ n g
          (singularCohomologyB.map ℝ ℝ n ContinuousMap.sumInr c) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp, ← hf, ← hg, singularCohomologyB.map_comp,
    singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  constructor
  · intro h
    rw [h, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ n _ h1 h2

/-- The interior classes of a disjoint union are those which restrict to interior classes of the
two pieces. -/
theorem mem_interiorCohomology_sum_iff (S : BordismB M N) (S' : BordismB M' N') (n : ℕ)
    (c : singularCohomologyB ℝ (S.sum S').carrier ℝ n) :
    c ∈ interiorCohomology (S.sum S') n ↔
      singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) c ∈ interiorCohomology S n ∧
        singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) c ∈
            interiorCohomology S' n := by
  rw [mem_interiorCohomology_iff, mem_interiorCohomology_iff, mem_interiorCohomology_iff]
  refine (and_congr (map_eq_zero_iff_of_comp (f := S.inEnd) (g := S'.inEnd) rfl rfl n c)
    (map_eq_zero_iff_of_comp (f := S.outEnd) (g := S'.outEnd) rfl rfl n c)).trans ?_
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- Two classes of the pieces are the restrictions of one class of the disjoint union. -/
theorem exists_restrictions (S : BordismB M N) (S' : BordismB M' N') (n : ℕ)
    (a : singularCohomologyB ℝ S.carrier ℝ n) (b : singularCohomologyB ℝ S'.carrier ℝ n) :
    ∃ c : singularCohomologyB ℝ (S.sum S').carrier ℝ n,
      singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) c = a ∧
        singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) c = b :=
  singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ n a b

/-- **Example.** In the disjoint union of a torus and an annulus some class of degree one is not
zero and vanishes on the boundary, and some class does not vanish there. -/
theorem interiorCohomology_torus_sum_annulus :
    interiorCohomology (CircleWitness.torusBordism.sum (cylinder circle)) 1 ≠ ⊥ ∧
      interiorCohomology (CircleWitness.torusBordism.sum (cylinder circle)) 1 ≠ ⊤ := by
  constructor
  · intro h
    have : Nontrivial (singularCohomologyB ℝ CircleWitness.torusBordism.carrier ℝ 1) :=
      nontrivial_singularCohomology_one_of_homeomorph_prod_circle
        Manifold.TorusOverHalfSpace.ofProd.symm.toHomeomorph ℝ ℝ
    obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℝ CircleWitness.torusBordism.carrier ℝ 1)
    obtain ⟨c, hc, hc'⟩ := exists_restrictions CircleWitness.torusBordism (cylinder circle) 1 a 0
    have h1 : c ∈ interiorCohomology (CircleWitness.torusBordism.sum (cylinder circle)) 1 := by
      rw [mem_interiorCohomology_sum_iff, interiorCohomology_of_isEmpty]
      exact ⟨Submodule.mem_top, hc' ▸ Submodule.zero_mem _⟩
    rw [h, Submodule.mem_bot] at h1
    exact ha (hc.symm.trans ((congrArg _ h1).trans (map_zero _)))
  · intro h
    have : Nontrivial (singularCohomologyB ℝ (cylinder circle).carrier ℝ 1) :=
      nontrivial_singularCohomology_one_of_homeomorph_prod_circle
        (cylinderDiffeomorph circle).toHomeomorph ℝ ℝ
    obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℝ (cylinder circle).carrier ℝ 1)
    obtain ⟨c, -, hc⟩ := exists_restrictions CircleWitness.torusBordism (cylinder circle) 1 0 a
    have h1 : c ∈ interiorCohomology (CircleWitness.torusBordism.sum (cylinder circle)) 1 :=
      h ▸ Submodule.mem_top
    have h2 := ((mem_interiorCohomology_sum_iff _ _ _ _).1 h1).2
    rw [interiorCohomology_cylinder, Submodule.mem_bot] at h2
    exact ha (hc.symm.trans h2)

/-! ### The supported classes -/

/-- Every interior class is supported in the whole bordism, and only zero in the empty set. -/
theorem supportedClasses_univ_empty (S : BordismB M N) (n : ℕ) :
    supportedClasses S n univ = interiorCohomology S n ∧ supportedClasses S n ∅ = ⊥ :=
  ⟨inf_eq_left.2 (le_top.trans_eq
      (singularCohomologyB.ker_map_val_eq_top ℝ ℝ n compl_univ).symm),
    eq_bot_iff.2 (inf_le_right.trans_eq
      (singularCohomologyB.ker_map_val_eq_bot ℝ ℝ n compl_empty))⟩

/-- The classes supported in a set are supported in every larger set. -/
theorem supportedClasses_mono (S : BordismB M N) (n : ℕ) {A B : Set S.carrier} (h : A ⊆ B) :
    supportedClasses S n A ≤ supportedClasses S n B := by
  refine inf_le_inf_left _ fun c hc => ?_
  have h1 : (ContinuousMap.id S.carrier).restrict Bᶜ = ((ContinuousMap.id S.carrier).restrict
      Aᶜ).comp ⟨inclusion (compl_subset_compl.2 h), continuous_inclusion _⟩ := rfl
  rw [LinearMap.mem_ker, h1, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.mem_ker.1 hc, map_zero]

/-- The classes of a disjoint union supported in the first piece are the interior classes which
vanish on the second. -/
theorem mem_supportedClasses_range_inl_iff (S : BordismB M N) (S' : BordismB M' N') (n : ℕ)
    (c : singularCohomologyB ℝ (S.sum S').carrier ℝ n) :
    c ∈ supportedClasses (S.sum S') n (range Sum.inl) ↔
      singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) c ∈ interiorCohomology S n ∧
        singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) c = 0 := by
  refine (and_congr (mem_interiorCohomology_sum_iff S S' n c)
    (SetLike.ext_iff.1 (singularCohomologyB.ker_map_val_range_inr (X := S.carrier)
      (Y := S'.carrier) ℝ ℝ n compl_range_inl) c)).trans ?_
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ Submodule.zero_mem _⟩, h2⟩

/-- The classes of a disjoint union supported in the second piece are the interior classes which
vanish on the first. -/
theorem mem_supportedClasses_range_inr_iff (S : BordismB M N) (S' : BordismB M' N') (n : ℕ)
    (c : singularCohomologyB ℝ (S.sum S').carrier ℝ n) :
    c ∈ supportedClasses (S.sum S') n (range Sum.inr) ↔
      singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) c = 0 ∧
        singularCohomologyB.map ℝ ℝ n
          (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) c ∈
            interiorCohomology S' n := by
  refine (and_congr (mem_interiorCohomology_sum_iff S S' n c)
    (SetLike.ext_iff.1 (singularCohomologyB.ker_map_val_range_inl (X := S.carrier)
      (Y := S'.carrier) ℝ ℝ n compl_range_inr) c)).trans ?_
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1 ▸ Submodule.zero_mem _, h2⟩, h1⟩

/-- **The interior cohomology of a disjoint union is the direct sum** of the classes supported in
the two pieces. -/
theorem supportedClasses_sum (S : BordismB M N) (S' : BordismB M' N') (n : ℕ) :
    supportedClasses (S.sum S') n (range Sum.inl) ⊓ supportedClasses (S.sum S') n (range Sum.inr) =
        ⊥ ∧
      supportedClasses (S.sum S') n (range Sum.inl) ⊔
          supportedClasses (S.sum S') n (range Sum.inr) = interiorCohomology (S.sum S') n := by
  constructor
  · refine eq_bot_iff.2 fun c hc => ?_
    exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ n c
      ((mem_supportedClasses_range_inr_iff S S' n c).1 hc.2).1
      ((mem_supportedClasses_range_inl_iff S S' n c).1 hc.1).2
  · refine le_antisymm (sup_le inf_le_left inf_le_left) fun c hc => ?_
    obtain ⟨a, ha, ha'⟩ := exists_restrictions S S' n (singularCohomologyB.map ℝ ℝ n
      (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) c) 0
    have h1 := (mem_interiorCohomology_sum_iff S S' n c).1 hc
    refine Submodule.mem_sup.2 ⟨a, ?_, c - a, ?_, add_sub_cancel _ _⟩
    · exact (mem_supportedClasses_range_inl_iff S S' n a).2 ⟨ha ▸ h1.1, ha'⟩
    · refine (mem_supportedClasses_range_inr_iff S S' n (c - a)).2 ⟨?_, ?_⟩
      · exact (map_sub _ _ _).trans (sub_eq_zero.2 ha.symm)
      · have h2 : singularCohomologyB.map ℝ ℝ n
            (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) (c - a) =
              singularCohomologyB.map ℝ ℝ n
                (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) c :=
          (map_sub _ _ _).trans ((congrArg (_ - ·) ha').trans (sub_zero _))
        exact h2 ▸ h1.2

end Published2.Bordism.InteriorCohomologyTests
