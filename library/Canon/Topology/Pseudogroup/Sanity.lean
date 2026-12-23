import Canon.Topology.Pseudogroup
import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for pseudogroups

First consequences of the axioms, the dictionary with Mathlib's structure groupoids, examples
(all homeomorphisms between open subsets, the empty maps, local `C^n` diffeomorphisms, local
piecewise-linear homeomorphisms, the maps that are locally in a group of homeomorphisms) and
collections that are not pseudogroups.
-/

namespace Topology.PseudogroupSanity

open Set OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X]

/-! ### First consequences of the axioms -/

/-- Membership of the structure is membership of its collection. -/
theorem mem_iff (G : Pseudogroup X) (g : OpenPartialHomeomorph X X) : g ∈ G ↔ g ∈ G.members :=
  Iff.rfl

/-- The restriction of a member to any open set is a member: the set need not lie in the
domain. -/
theorem restr_mem (G : Pseudogroup X) {g : OpenPartialHomeomorph X X} (hg : g ∈ G) {W : Set X}
    (hW : IsOpen W) : g.restr W ∈ G := by
  rw [← g.restr_source_inter W]
  exact G.restr g hg _ (g.open_source.inter hW) inter_subset_left

/-- Every pseudogroup contains the maps with empty domain: the empty family of open sets
covers the empty set. -/
theorem mem_of_source_eq_empty (G : Pseudogroup X) {g : OpenPartialHomeomorph X X}
    (h : g.source = ∅) : g ∈ G :=
  G.locality g ∅ (fun _ hU => absurd hU (notMem_empty _)) (by rw [h, sUnion_empty])
    fun _ hU => absurd hU (notMem_empty _)

/-- A pseudogroup contains the identity of the domain of each of its members. -/
theorem ofSet_source_mem (G : Pseudogroup X) {g : OpenPartialHomeomorph X X} (hg : g ∈ G) :
    ofSet g.source g.open_source ∈ G :=
  G.eqOnSource _ (G.comp g.symm (G.symm g hg) g hg) _ (Setoid.symm g.self_trans_symm)

/-- A pseudogroup contains the identity of the range of each of its members. -/
theorem ofSet_target_mem (G : Pseudogroup X) {g : OpenPartialHomeomorph X X} (hg : g ∈ G) :
    ofSet g.target g.open_target ∈ G :=
  ofSet_source_mem G (G.symm g hg)

/-- A pseudogroup contains the identity of every open subset of the domain of a member. -/
theorem ofSet_mem_of_subset (G : Pseudogroup X) {g : OpenPartialHomeomorph X X} (hg : g ∈ G)
    {W : Set X} (hW : IsOpen W) (h : W ⊆ g.source) : ofSet W hW ∈ G := by
  have h1 := restr_mem G (ofSet_source_mem G hg) hW
  refine G.eqOnSource _ h1 _ ⟨?_, fun x _ => rfl⟩
  rw [restr_source' _ _ hW]
  exact (inter_eq_right.2 h).symm

/-- Locality in pointwise form: a homeomorphism between open subsets is a member as soon as
every point of its domain has an open neighbourhood to which its restriction is a member. -/
theorem mem_of_forall_exists_restr_mem (G : Pseudogroup X) (g : OpenPartialHomeomorph X X)
    (h : ∀ x ∈ g.source, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ g.restr s ∈ G) : g ∈ G := by
  refine G.locality g {U | IsOpen U ∧ U ⊆ g.source ∧ g.restr U ∈ G} (fun U hU => hU.1) ?_
    fun U hU => hU.2.2
  refine Subset.antisymm (fun x hx => ?_) (sUnion_subset fun U hU => hU.2.1)
  obtain ⟨s, hs, hxs, hgs⟩ := h x hx
  exact ⟨g.source ∩ s, ⟨g.open_source.inter hs, inter_subset_left,
    by rwa [g.restr_source_inter]⟩, hx, hxs⟩

/-- Two members with disjoint domains and disjoint ranges glue to a member. -/
theorem disjointUnion_mem (G : Pseudogroup X) {g₁ g₂ : OpenPartialHomeomorph X X}
    [∀ x, Decidable (x ∈ g₁.source)] [∀ y, Decidable (y ∈ g₁.target)] (h₁ : g₁ ∈ G) (h₂ : g₂ ∈ G)
    (hs : Disjoint g₁.source g₂.source) (ht : Disjoint g₁.target g₂.target) :
    g₁.disjointUnion g₂ hs ht ∈ G := by
  refine G.locality _ {g₁.source, g₂.source} ?_ ?_ ?_
  · rintro U (rfl | rfl)
    exacts [g₁.open_source, g₂.open_source]
  · rw [sUnion_pair]; rfl
  · rintro U (rfl | rfl)
    · refine G.eqOnSource g₁ h₁ _ ⟨?_, fun x hx => ?_⟩
      · rw [restr_source' _ _ g₁.open_source]
        exact inter_eq_right.2 subset_union_left
      · rw [restr_source' _ _ g₁.open_source] at hx
        exact if_pos hx.2
    · refine G.eqOnSource g₂ h₂ _ ⟨?_, fun x hx => ?_⟩
      · rw [restr_source' _ _ g₂.open_source]
        exact inter_eq_right.2 subset_union_right
      · rw [restr_source' _ _ g₂.open_source] at hx
        exact if_neg fun hx₁ => disjoint_left.1 hs hx₁ hx.2

/-- The homeomorphisms of the whole space that belong to a pseudogroup containing the identity
form a group. -/
theorem exists_subgroup (G : Pseudogroup X) (h : OpenPartialHomeomorph.refl X ∈ G) :
    ∃ S : Subgroup (X ≃ₜ X), ∀ f : X ≃ₜ X, f ∈ S ↔ f.toOpenPartialHomeomorph ∈ G :=
  ⟨{ carrier := {f | f.toOpenPartialHomeomorph ∈ G}
     mul_mem' := fun {f f'} hf hf' => by
       show (f'.trans f).toOpenPartialHomeomorph ∈ G
       rw [Homeomorph.trans_toOpenPartialHomeomorph]
       exact G.comp _ hf _ hf'
     one_mem' := by
       show (Homeomorph.refl X).toOpenPartialHomeomorph ∈ G
       rwa [Homeomorph.refl_toOpenPartialHomeomorph]
     inv_mem' := fun {f} hf => by
       show f.symm.toOpenPartialHomeomorph ∈ G
       rw [Homeomorph.symm_toOpenPartialHomeomorph]
       exact G.symm _ hf }, fun _ => Iff.rfl⟩

/-! ### The dictionary with Mathlib's structure groupoids -/

/-- A structure groupoid of Mathlib that is closed under restriction is a pseudogroup. -/
def ofStructureGroupoid (G : StructureGroupoid X) [ClosedUnderRestriction G] : Pseudogroup X where
  members := G.members
  restr _ hg W hW _ := closedUnderRestriction' (G := G) hg hW
  comp g₁ h₁ g₂ h₂ := G.trans h₂ h₁
  symm _ hg := G.symm hg
  locality g 𝒰 h𝒰 hg h := G.locality fun x hx => by
    rw [hg] at hx
    obtain ⟨U, hU, hxU⟩ := hx
    exact ⟨U, h𝒰 U hU, hxU, h U hU⟩
  eqOnSource _ hg _ h := G.mem_of_eqOnSource hg h

/-- The pseudogroup of a structure groupoid has the same members, and it contains the identity
of the whole space. -/
theorem mem_ofStructureGroupoid (G : StructureGroupoid X) [ClosedUnderRestriction G]
    (g : OpenPartialHomeomorph X X) : g ∈ ofStructureGroupoid G ↔ g ∈ G :=
  Iff.rfl

theorem refl_mem_ofStructureGroupoid (G : StructureGroupoid X) [ClosedUnderRestriction G] :
    OpenPartialHomeomorph.refl X ∈ ofStructureGroupoid G :=
  G.id_mem

/-- A pseudogroup that contains the identity of the whole space is a structure groupoid of
Mathlib. -/
def toStructureGroupoid (G : Pseudogroup X) (h : OpenPartialHomeomorph.refl X ∈ G) :
    StructureGroupoid X where
  members := G.members
  trans' e e' he he' := G.comp e' he' e he
  symm' e he := G.symm e he
  id_mem' := h
  locality' e he := mem_of_forall_exists_restr_mem G e he
  mem_of_eqOnSource' e e' he h' := G.eqOnSource e he e' h'

theorem mem_toStructureGroupoid (G : Pseudogroup X) (h : OpenPartialHomeomorph.refl X ∈ G)
    (g : OpenPartialHomeomorph X X) : g ∈ toStructureGroupoid G h ↔ g ∈ G :=
  Iff.rfl

/-- The structure groupoid of a pseudogroup is closed under restriction. -/
theorem closedUnderRestriction_toStructureGroupoid (G : Pseudogroup X)
    (h : OpenPartialHomeomorph.refl X ∈ G) : ClosedUnderRestriction (toStructureGroupoid G h) :=
  ⟨fun he _ hs => restr_mem G he hs⟩

/-- The two passages are inverse to each other: the pseudogroups that contain the identity of
the whole space are exactly the structure groupoids that are closed under restriction. -/
theorem toStructureGroupoid_ofStructureGroupoid (G : StructureGroupoid X)
    [ClosedUnderRestriction G] :
    toStructureGroupoid (ofStructureGroupoid G) (refl_mem_ofStructureGroupoid G) = G :=
  rfl

theorem ofStructureGroupoid_toStructureGroupoid (G : Pseudogroup X)
    (h : OpenPartialHomeomorph.refl X ∈ G) :
    @ofStructureGroupoid X _ (toStructureGroupoid G h)
      (closedUnderRestriction_toStructureGroupoid G h) = G :=
  rfl

/-- A pseudogroup is determined by its members. -/
theorem ext_of_members_eq {G G' : Pseudogroup X} (h : G.members = G'.members) : G = G' := by
  cases G; cases G'; cases h; rfl

/-! ### Examples -/

/-- All homeomorphisms between open subsets of `X` form a pseudogroup, the largest one. -/
def allHomeomorphs (X : Type*) [TopologicalSpace X] : Pseudogroup X where
  members := univ
  restr _ _ _ _ _ := mem_univ _
  comp _ _ _ _ := mem_univ _
  symm _ _ := mem_univ _
  locality _ _ _ _ _ := mem_univ _
  eqOnSource _ _ _ _ := mem_univ _

/-- The maps with empty domain form a pseudogroup, the smallest one. -/
def emptyMaps (X : Type*) [TopologicalSpace X] : Pseudogroup X where
  members := {g | g.source = ∅}
  restr g hg W _ hWg := by
    show g.source ∩ interior W = ∅
    rw [show g.source = ∅ from hg, empty_inter]
  comp g₁ _ g₂ h₂ := by
    show g₂.source ∩ g₂ ⁻¹' g₁.source = ∅
    rw [show g₂.source = ∅ from h₂, empty_inter]
  symm g hg := by
    show g.target = ∅
    rw [← g.image_source_eq_target, show g.source = ∅ from hg, image_empty]
  locality g 𝒰 h𝒰 hg h := by
    show g.source = ∅
    rw [hg, sUnion_eq_empty]
    intro U hU
    have h1 : g.source ∩ interior U = ∅ := h U hU
    rwa [(h𝒰 U hU).interior_eq, inter_eq_right.2 (hg ▸ subset_sUnion_of_mem hU)] at h1
  eqOnSource g hg g' h := by
    show g'.source = ∅
    rw [h.source_eq]; exact hg

theorem mem_emptyMaps_iff (g : OpenPartialHomeomorph X X) : g ∈ emptyMaps X ↔ g.source = ∅ :=
  Iff.rfl

/-- The pseudogroup of empty maps lies in every pseudogroup, and every pseudogroup lies in the
pseudogroup of all homeomorphisms between open subsets. -/
theorem emptyMaps_subset (G : Pseudogroup X) : (emptyMaps X).members ⊆ G.members :=
  fun _ hg => mem_of_source_eq_empty G hg

/-- Some pseudogroup on `X` consists of the maps with empty domain only. -/
theorem exists_forall_mem_iff_source_eq_empty (X : Type*) [TopologicalSpace X] :
    ∃ G : Pseudogroup X, ∀ g : OpenPartialHomeomorph X X, g ∈ G ↔ g.source = ∅ :=
  ⟨emptyMaps X, fun _ => Iff.rfl⟩

/-- On a nonempty space the smallest and the largest pseudogroup differ: the identity lies in
the latter only. -/
theorem emptyMaps_ne_allHomeomorphs [Nonempty X] : emptyMaps X ≠ allHomeomorphs X := by
  intro h
  have h1 : OpenPartialHomeomorph.refl X ∈ emptyMaps X := by rw [h]; exact mem_univ _
  exact (univ_nonempty (α := X)).ne_empty h1

/-- The local `C^n` diffeomorphisms of a real normed space form a pseudogroup. -/
noncomputable def contDiff (n : WithTop ℕ∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Pseudogroup E :=
  ofStructureGroupoid (contDiffGroupoid n (modelWithCornersSelf ℝ E))

/-- A homeomorphism between open subsets belongs to the `C^n` pseudogroup exactly when it and
its inverse are `n` times continuously differentiable on their domains. -/
theorem mem_contDiff_iff (n : WithTop ℕ∞) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : OpenPartialHomeomorph E E) :
    g ∈ contDiff n E ↔ ContDiffOn ℝ n g g.source ∧ ContDiffOn ℝ n g.symm g.target := by
  show g ∈ contDiffGroupoid n (modelWithCornersSelf ℝ E) ↔ _
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]

/-- The local `C^∞` diffeomorphisms of `ℝ³`. -/
noncomputable def smoothR3 : Pseudogroup (EuclideanSpace ℝ (Fin 3)) :=
  contDiff (⊤ : ℕ∞) (EuclideanSpace ℝ (Fin 3))

/-- The local piecewise-linear homeomorphisms of a real vector space. -/
def piecewiseLinear (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    Pseudogroup E :=
  ofStructureGroupoid (piecewiseLinearGroupoid E)

/-- The local piecewise-linear homeomorphisms of `ℝ³`. -/
def piecewiseLinearR3 : Pseudogroup (EuclideanSpace ℝ (Fin 3)) :=
  piecewiseLinear (EuclideanSpace ℝ (Fin 3))

/-- Translations of the real line are smooth: the translation by `c` belongs to the `C^n`
pseudogroup of `ℝ`. -/
theorem addRight_mem_contDiff (n : WithTop ℕ∞) (c : ℝ) :
    (Homeomorph.addRight c).toOpenPartialHomeomorph ∈ contDiff n ℝ := by
  rw [mem_contDiff_iff]
  refine ⟨ContDiff.contDiffOn ?_, ContDiff.contDiffOn ?_⟩
  · exact contDiff_id.add contDiff_const
  · show ContDiff ℝ n fun x : ℝ => x + -c
    exact contDiff_id.add contDiff_const

/-- The homeomorphism of the real line that is the identity on the negative half-line and the
doubling on the positive half-line. It has a corner at the origin. -/
noncomputable def kink : ℝ ≃ₜ ℝ where
  toFun x := if x ≤ 0 then x else 2 * x
  invFun y := if y ≤ 0 then y else y / 2
  left_inv x := by
    by_cases h : x ≤ 0
    · simp only [h, if_true]
    · have h' : ¬ 2 * x ≤ 0 := by linarith [not_le.1 h]
      simp only [h, h', if_false]
      ring
  right_inv y := by
    by_cases h : y ≤ 0
    · simp only [h, if_true]
    · have h' : ¬ y / 2 ≤ 0 := by linarith [not_le.1 h]
      simp only [h, h', if_false]
      ring
  continuous_toFun :=
    Continuous.if_le continuous_id (continuous_const.mul continuous_id) continuous_id
      continuous_const fun x hx => by rw [show x = 0 from hx]; simp
  continuous_invFun :=
    Continuous.if_le continuous_id (continuous_id.div_const 2) continuous_id
      continuous_const fun x hx => by rw [show x = 0 from hx]; simp

/-- The map with a corner is not a local `C^1` diffeomorphism of the real line: its one-sided
derivatives at the origin are `1` and `2`. -/
theorem kink_not_mem_contDiff : kink.toOpenPartialHomeomorph ∉ contDiff 1 ℝ := by
  intro h
  rw [mem_contDiff_iff] at h
  have hd : DifferentiableAt ℝ kink 0 :=
    (h.1.differentiableOn one_ne_zero).differentiableAt (by simp)
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt kink d 0 := ⟨_, hd.hasDerivAt⟩
  have h0 : kink 0 = 0 := by simp [kink]
  have h1 : HasDerivWithinAt (fun x : ℝ => x) d (Iic 0) 0 :=
    hd.hasDerivWithinAt.congr (fun x hx => by simp [kink, show x ≤ 0 from hx]) h0.symm
  have h2 : HasDerivWithinAt (fun x : ℝ => 2 * x) d (Ici 0) 0 := by
    refine hd.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [h0])
    by_cases hx' : x ≤ 0
    · have : x = 0 := le_antisymm hx' hx
      simp [this, h0]
    · simp [kink, hx']
  have e1 : d = 1 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h1 (hasDerivWithinAt_id 0 _)
  have e2 : d = 2 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 (hasDerivAt_const_mul (2 : ℝ)).hasDerivWithinAt
  rw [e1] at e2
  norm_num at e2

theorem kink_apply_of_nonpos {y : ℝ} (h : y ≤ 0) : kink y = y := if_pos h

theorem kink_apply_of_nonneg {y : ℝ} (h : 0 ≤ y) : kink y = 2 * y := by
  by_cases h' : y ≤ 0
  · rw [kink_apply_of_nonpos h', le_antisymm h' h, mul_zero]
  · exact if_neg h'

theorem kink_symm_apply_of_nonpos {y : ℝ} (h : y ≤ 0) : kink.symm y = y := if_pos h

theorem kink_symm_apply_of_nonneg {y : ℝ} (h : 0 ≤ y) : kink.symm y = y / 2 := by
  by_cases h' : y ≤ 0
  · rw [kink_symm_apply_of_nonpos h', le_antisymm h' h, zero_div]
  · exact if_neg h'

/-- The map with a corner is a local piecewise-linear homeomorphism of the real line. -/
theorem kink_mem_piecewiseLinear : kink.toOpenPartialHomeomorph ∈ piecewiseLinear ℝ := by
  classical
  show kink.toOpenPartialHomeomorph ∈ (piecewiseLinearPregroupoid ℝ).groupoid
  rw [mem_groupoid_of_pregroupoid]
  refine ⟨⟨kink.continuous.continuousOn, fun x _ =>
      ⟨{({-AffineMap.id ℝ ℝ}, AffineMap.id ℝ ℝ), ({AffineMap.id ℝ ℝ}, (2 : ℝ) • AffineMap.id ℝ ℝ)},
        Filter.Eventually.of_forall fun y => ?_,
        fun p hp => Filter.Eventually.of_forall fun y hy => ?_⟩⟩,
    ⟨kink.symm.continuous.continuousOn, fun x _ =>
      ⟨{({-AffineMap.id ℝ ℝ}, AffineMap.id ℝ ℝ),
          ({AffineMap.id ℝ ℝ}, (1 / 2 : ℝ) • AffineMap.id ℝ ℝ)},
        Filter.Eventually.of_forall fun y => ?_,
        fun p hp => Filter.Eventually.of_forall fun y hy => ?_⟩⟩⟩
  · rcases le_total y 0 with h | h
    · exact ⟨_, Finset.mem_insert_self _ _, fun φ hφ => by
        rw [Finset.mem_singleton.1 hφ]; simpa using h⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun φ hφ => by
        rw [Finset.mem_singleton.1 hφ]; simpa using h⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · have h : y ≤ 0 := by simpa using hy.2 _ (Finset.mem_singleton_self _)
      simpa using kink_apply_of_nonpos h
    · rw [Finset.mem_singleton.1 hp] at hy ⊢
      have h : 0 ≤ y := by simpa using hy.2 _ (Finset.mem_singleton_self _)
      simpa using kink_apply_of_nonneg h
  · rcases le_total y 0 with h | h
    · exact ⟨_, Finset.mem_insert_self _ _, fun φ hφ => by
        rw [Finset.mem_singleton.1 hφ]; simpa using h⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun φ hφ => by
        rw [Finset.mem_singleton.1 hφ]; simpa using h⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · have h : y ≤ 0 := by simpa using hy.2 _ (Finset.mem_singleton_self _)
      simpa using kink_symm_apply_of_nonpos h
    · rw [Finset.mem_singleton.1 hp] at hy ⊢
      have h : 0 ≤ y := by simpa using hy.2 _ (Finset.mem_singleton_self _)
      have := kink_symm_apply_of_nonneg h
      simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply, this]
      simp
      ring

/-- The `C^1` pseudogroup and the piecewise-linear pseudogroup of the real line differ. -/
theorem contDiff_ne_piecewiseLinear : contDiff 1 ℝ ≠ piecewiseLinear ℝ := fun h =>
  kink_not_mem_contDiff (h ▸ kink_mem_piecewiseLinear)

/-- The maps that agree, near every point of their domain, with an element of a group `S` of
homeomorphisms of `X` form a pseudogroup: the pseudogroup generated by the restrictions of the
elements of `S`. -/
def locallyIn (S : Subgroup (X ≃ₜ X)) : Pseudogroup X where
  members := {g | ∀ x ∈ g.source, ∃ f ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    EqOn g f (g.source ∩ U)}
  restr g hg W hW hWg x hx := by
    rw [restr_source' _ _ hW] at hx
    obtain ⟨f, hf, U, hU, hxU, h⟩ := hg x hx.1
    refine ⟨f, hf, U, hU, hxU, fun y hy => h ⟨?_, hy.2⟩⟩
    have hy1 := hy.1
    rw [restr_source' _ _ hW] at hy1
    exact hy1.1
  comp g₁ h₁ g₂ h₂ x hx := by
    rw [trans_source] at hx
    obtain ⟨f₂, hf₂, U₂, hU₂, hxU₂, e₂⟩ := h₂ x hx.1
    obtain ⟨f₁, hf₁, U₁, hU₁, hxU₁, e₁⟩ := h₁ (g₂ x) hx.2
    refine ⟨f₁ * f₂, S.mul_mem hf₁ hf₂, U₂ ∩ (g₂.source ∩ g₂ ⁻¹' U₁),
      hU₂.inter (g₂.isOpen_inter_preimage hU₁), ⟨hxU₂, hx.1, hxU₁⟩, fun y hy => ?_⟩
    have hy1 := hy.1
    rw [trans_source] at hy1
    show g₁ (g₂ y) = f₁ (f₂ y)
    rw [← e₂ ⟨hy1.1, hy.2.1⟩]
    exact e₁ ⟨hy1.2, hy.2.2.2⟩
  symm g hg y hy := by
    obtain ⟨f, hf, U, hU, hxU, e⟩ := hg (g.symm y) (g.map_target hy)
    refine ⟨f⁻¹, S.inv_mem hf, g.target ∩ g.symm ⁻¹' U, g.symm.isOpen_inter_preimage hU,
      ⟨hy, hxU⟩, fun z hz => ?_⟩
    have h1 : g (g.symm z) = f (g.symm z) := e ⟨g.map_target hz.1, hz.2.2⟩
    rw [g.right_inv hz.1] at h1
    exact (f.symm_apply_eq.2 h1).symm
  locality g 𝒰 h𝒰 hg h x hx := by
    rw [hg] at hx
    obtain ⟨U₀, hU₀, hxU₀⟩ := hx
    have hsub : U₀ ⊆ g.source := hg ▸ subset_sUnion_of_mem hU₀
    have hs : (g.restr U₀).source = g.source ∩ U₀ := restr_source' _ _ (h𝒰 U₀ hU₀)
    obtain ⟨f, hf, U, hU, hxU, e⟩ := h U₀ hU₀ x (hs ▸ ⟨hsub hxU₀, hxU₀⟩)
    exact ⟨f, hf, U₀ ∩ U, (h𝒰 U₀ hU₀).inter hU, ⟨hxU₀, hxU⟩,
      fun y hy => e ⟨hs ▸ ⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩
  eqOnSource g hg g' h x hx := by
    rw [h.source_eq] at hx
    obtain ⟨f, hf, U, hU, hxU, e⟩ := hg x hx
    refine ⟨f, hf, U, hU, hxU, fun y hy => ?_⟩
    rw [h.source_eq] at hy
    rw [← e hy]
    exact h.eqOn (h.source_eq ▸ hy.1)

/-- The restriction of an element of the group to an open set belongs to the pseudogroup of
the group. -/
theorem restr_mem_locallyIn (S : Subgroup (X ≃ₜ X)) {f : X ≃ₜ X} (hf : f ∈ S) (W : Set X) :
    f.toOpenPartialHomeomorph.restr W ∈ locallyIn S :=
  fun x _ => ⟨f, hf, univ, isOpen_univ, mem_univ x, fun _ _ => rfl⟩

/-- The pseudogroup of a group of homeomorphisms is the smallest pseudogroup that contains the
elements of the group. -/
theorem locallyIn_subset (S : Subgroup (X ≃ₜ X)) (G : Pseudogroup X)
    (h : ∀ f ∈ S, f.toOpenPartialHomeomorph ∈ G) : (locallyIn S).members ⊆ G.members := by
  intro g hg
  refine mem_of_forall_exists_restr_mem G g fun x hx => ?_
  obtain ⟨f, hf, U, hU, hxU, e⟩ := hg x hx
  refine ⟨U, hU, hxU, G.eqOnSource _ (restr_mem G (h f hf) (g.open_source.inter hU)) _
    ⟨?_, fun y hy => ?_⟩⟩
  · rw [restr_source' _ _ hU, restr_source' _ _ (g.open_source.inter hU)]
    show g.source ∩ U = univ ∩ (g.source ∩ U)
    rw [univ_inter]
  · rw [restr_source' _ _ hU] at hy
    exact e hy

/-- For the trivial group the members are the identities of the open subsets. -/
theorem mem_locallyIn_bot_iff (g : OpenPartialHomeomorph X X) :
    g ∈ locallyIn (⊥ : Subgroup (X ≃ₜ X)) ↔ ∀ x ∈ g.source, g x = x := by
  constructor
  · intro h x hx
    obtain ⟨f, hf, U, -, hxU, e⟩ := h x hx
    rw [Subgroup.mem_bot.1 hf] at e
    exact e ⟨hx, hxU⟩
  · intro h x _
    exact ⟨1, Subgroup.one_mem _, univ, isOpen_univ, mem_univ x, fun y hy => h y hy.1⟩

/-- The group of translations of the real line. -/
def translations : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {f | ∃ c : ℝ, ∀ x, f x = x + c}
  mul_mem' := by
    rintro f f' ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c' + c, fun x => by rw [Homeomorph.mul_apply, hc, hc', add_assoc]⟩
  one_mem' := ⟨0, fun x => by simp⟩
  inv_mem' := by
    rintro f ⟨c, hc⟩
    refine ⟨-c, fun x => ?_⟩
    rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, hc]
    ring

theorem addRight_mem_translations (c : ℝ) : Homeomorph.addRight c ∈ translations :=
  ⟨c, fun _ => rfl⟩

/-- The doubling of the real line is not locally a translation. -/
theorem mulLeft_two_not_mem_locallyIn_translations :
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ∉
      locallyIn translations := by
  intro h
  obtain ⟨f, ⟨c, hc⟩, U, hU, h0, e⟩ := h 0 (mem_univ _)
  have hc0 : c = 0 := by
    have h1 := e ⟨mem_univ _, h0⟩
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_mulLeft₀, hc] at h1
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hy : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have h2 := e ⟨mem_univ _, hy⟩
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_mulLeft₀, hc, hc0] at h2
  linarith

/-- Two translations of disjoint intervals by different amounts glue to a member of the
pseudogroup of translations which is not the restriction of one translation. -/
theorem exists_mem_locallyIn_translations_not_restriction :
    ∃ g ∈ locallyIn translations, ¬ ∃ c : ℝ, ∀ x ∈ g.source, g x = x + c := by
  classical
  let g₁ : OpenPartialHomeomorph ℝ ℝ := (OpenPartialHomeomorph.refl ℝ).restr (Ioo 0 1)
  let g₂ : OpenPartialHomeomorph ℝ ℝ :=
    (Homeomorph.addRight (5 : ℝ)).toOpenPartialHomeomorph.restr (Ioo 10 11)
  have s₁ : g₁.source = Ioo 0 1 := by
    simp [g₁]
  have s₂ : g₂.source = Ioo 10 11 := by
    simp [g₂]
  have t₁ : g₁.target ⊆ Ioo 0 1 := by
    rw [← g₁.image_source_eq_target, s₁]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have t₂ : g₂.target ⊆ Ioo 15 16 := by
    rw [← g₂.image_source_eq_target, s₂]
    rintro _ ⟨x, hx, rfl⟩
    show x + 5 ∈ Ioo (15 : ℝ) 16
    constructor <;> linarith [hx.1, hx.2]
  have hs : Disjoint g₁.source g₂.source := by
    rw [s₁, s₂, disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  have ht : Disjoint g₁.target g₂.target := by
    rw [disjoint_left]
    intro x hx hx'
    linarith [(t₁ hx).2, (t₂ hx').1]
  refine ⟨g₁.disjointUnion g₂ hs ht, disjointUnion_mem _ ?_ ?_ hs ht, ?_⟩
  · exact restr_mem_locallyIn translations (Subgroup.one_mem _) _
  · exact restr_mem_locallyIn translations (addRight_mem_translations 5) _
  · rintro ⟨c, hc⟩
    have h1 : (1 / 2 : ℝ) ∈ g₁.source := by rw [s₁]; constructor <;> norm_num
    have h2 : (21 / 2 : ℝ) ∈ g₂.source := by rw [s₂]; constructor <;> norm_num
    have h2' : (21 / 2 : ℝ) ∉ g₁.source := fun h => disjoint_left.1 hs h h2
    have e1 := hc (1 / 2) (Or.inl h1)
    have e2 := hc (21 / 2) (Or.inr h2)
    have v1 : (g₁.disjointUnion g₂ hs ht) (1 / 2) = 1 / 2 := if_pos h1
    have v2 : (g₁.disjointUnion g₂ hs ht) (21 / 2) = 21 / 2 + 5 := if_neg h2'
    rw [v1] at e1
    rw [v2] at e2
    linarith

/-! ### Collections that are not pseudogroups -/

/-- The identity of the whole line alone is not a pseudogroup: its restrictions to smaller open
sets, and the empty map, are missing. -/
theorem not_exists_members_eq_refl :
    ¬ ∃ G : Pseudogroup ℝ, G.members = {g | g ≈ OpenPartialHomeomorph.refl ℝ} := by
  rintro ⟨G, hG⟩
  have h : (OpenPartialHomeomorph.refl ℝ).restr ∅ ∈ G.members :=
    mem_of_source_eq_empty G (by simp)
  rw [hG] at h
  have h1 := h.source_eq
  simp at h1
  exact empty_ne_univ h1

/-- The maps that move no point to the left are closed under restriction and composition and
are local, but they are not a pseudogroup: the inverse of the translation by `1` is missing. -/
theorem not_exists_members_eq_le :
    ¬ ∃ G : Pseudogroup ℝ, G.members = {g | ∀ x ∈ g.source, x ≤ g x} := by
  rintro ⟨G, hG⟩
  have h1 : (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph ∈ G.members := by
    rw [hG]; intro x _; simp
  have h2 := G.symm _ h1
  rw [hG] at h2
  have h3 : (0 : ℝ) ≤ (Homeomorph.addRight (1 : ℝ)).symm 0 := h2 0 (mem_univ _)
  have h4 : (Homeomorph.addRight (1 : ℝ)).symm 0 = -1 := by
    rw [Homeomorph.symm_apply_eq]; simp
  rw [h4] at h3
  linarith

/-- The maps that move every point by at most `1` are closed under restriction and inversion
and are local, but they are not a pseudogroup: the translation by `1` composed with itself is
missing. -/
theorem not_exists_members_eq_abs_sub_le :
    ¬ ∃ G : Pseudogroup ℝ, G.members = {g | ∀ x ∈ g.source, |g x - x| ≤ 1} := by
  rintro ⟨G, hG⟩
  have h1 : (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph ∈ G.members := by
    rw [hG]; intro x _; simp
  have h2 := G.comp _ h1 _ h1
  rw [hG] at h2
  have h3 := h2 0 (by simp)
  simp at h3
  norm_num at h3

/-- The restrictions of single translations of the real line do not form a pseudogroup:
locality fails. -/
theorem not_exists_members_eq_restrictions :
    ¬ ∃ G : Pseudogroup ℝ, G.members = {g | ∃ c : ℝ, ∀ x ∈ g.source, g x = x + c} := by
  rintro ⟨G, hG⟩
  obtain ⟨g, hg, hc⟩ := exists_mem_locallyIn_translations_not_restriction
  refine hc ?_
  have h : g ∈ G.members := locallyIn_subset translations G (fun f hf => ?_) hg
  · rw [hG] at h; exact h
  · obtain ⟨c, hc⟩ := hf
    show f.toOpenPartialHomeomorph ∈ G.members
    rw [hG]
    exact ⟨c, fun x _ => hc x⟩

end Topology.PseudogroupSanity
