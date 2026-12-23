import Canon.Other.Proofs.Lemmas.Algebra.Homology.RelativeHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Twisted homology of subsets

The twisted homology of a subset and of a pair of subsets, the chain map of a continuous map, the
agreement of the homology of an embedded space with that of its image, small chains inside a
union, and the finite generation of the homology of a union of two open sets over a Noetherian
ring.
-/

noncomputable section

open Finsupp

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- The twisted homology of a subset `A` modulo a subset `B`. -/
abbrev EdgeTwist.PairHomology (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) : Type :=
  RelHomology θ.boundary (twistedWithin R A) (twistedWithin R B) k

/-- The twisted homology of a subset. -/
abbrev EdgeTwist.Homology (θ : EdgeTwist X R) (A : Set X) (k : ℕ) : Type :=
  RelHomology θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k

/-- The map of twisted chains induced by a continuous map. -/
def pushTwisted (R : Type) [CommRing R] (f : C(X, Y)) (k : ℕ) :
    TwistedChains X R k →ₗ[R] TwistedChains Y R k :=
  lmapDomain R R fun σ ↦ f.comp σ

@[simp]
lemma pushTwisted_single (f : C(X, Y)) (σ : SingularSimplex X k) (a : R) :
    pushTwisted R f k (single σ a) = single (f.comp σ) a :=
  mapDomain_single

/-- The induced map lands in any set containing the image. -/
lemma pushTwisted_mem_within (f : C(X, Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B)
    {c : TwistedChains X R k} (hc : c ∈ twistedWithin R A k) :
    pushTwisted R f k c ∈ twistedWithin R B k := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [pushTwisted_single]
  refine single_mem_supported R _ ?_
  rintro _ ⟨t, rfl⟩
  exact h (hc hσ ⟨t, rfl⟩)

/-- A chain map for the twist pulled back. -/
lemma EdgeTwist.boundary_pushTwisted (θ : EdgeTwist Y R) (f : C(X, Y))
    (c : TwistedChains X R (k + 1)) :
    pushTwisted R f k ((θ.comap f).boundary k c) = θ.boundary k (pushTwisted R f (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, pushTwisted_single, EdgeTwist.boundary, linearCombination_single,
      map_sum, smul_single_one]
    rfl

/-- The chains within an intersection are those within both sets. -/
lemma twistedWithin_inter (A B : Set X) :
    twistedWithin R (A ∩ B) k = twistedWithin R A k ⊓ twistedWithin R B k := by
  rw [twistedWithin, twistedWithin, twistedWithin, ← supported_inter]
  congr 1
  ext σ
  exact Set.subset_inter_iff

/-- All chains lie within the whole space. -/
lemma twistedWithin_univ : twistedWithin R (Set.univ : Set X) k = ⊤ := by
  rw [eq_top_iff]
  exact fun c _ σ _ ↦ Set.subset_univ _

/-- A zero-simplex is constant. -/
lemma eq_const_vertex (σ : SingularSimplex X 0) :
    σ = ContinuousMap.const _ (σ (simplexVertex 0)) :=
  ContinuousMap.ext fun t ↦ congrArg σ (@Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ t _)

/-- The faces of a path are its ends. -/
lemma face_eq_const (σ : SingularSimplex X 1) (i : Fin 2) :
    σ.face i = ContinuousMap.const _ (σ (simplexVertex (i.succAbove 0))) :=
  ContinuousMap.ext fun t ↦ by
    obtain rfl : t = simplexVertex 0 := @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
    exact congrArg σ (stdSimplex.map_vertex _ _)

/-- An injective map induces an injective chain map. -/
lemma pushTwisted_injective {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (pushTwisted R f k) :=
  mapDomain_injective fun _ _ h ↦ ContinuousMap.ext fun t ↦ hf (DFunLike.congr_fun h t)

/-- A chain within the range of an embedding comes from the embedded space. -/
lemma exists_pushTwisted_eq_of_range {f : C(X, Y)} (hf : Topology.IsEmbedding f)
    {c : TwistedChains Y R k} (hc : c ∈ twistedWithin R (Set.range f) k) :
    ∃ c₀, pushTwisted R f k c₀ = c := by
  classical
  have hinj : Function.Injective fun σ : SingularSimplex X k ↦ f.comp σ := fun _ _ h ↦
    ContinuousMap.ext fun t ↦ hf.injective (DFunLike.congr_fun h t)
  refine ⟨c.comapDomain _ hinj.injOn, mapDomain_comapDomain _ hinj c fun σ hσ ↦ ?_⟩
  choose g hg using fun t ↦ hc hσ ⟨t, rfl⟩
  exact ⟨⟨g, hf.continuous_iff.2 (by simpa [Function.comp_def, hg] using σ.continuous)⟩,
    ContinuousMap.ext hg⟩

/-- The inclusion of a subset, as a chain map, has a lift for every chain within the subset. -/
lemma exists_pushTwisted_eq {A : Set X} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R A k) :
    ∃ c', pushTwisted R (subtypeInclusion A) k c' = c :=
  exists_pushTwisted_eq_of_range Topology.IsEmbedding.subtypeVal
    (twistedWithin_mono Subtype.range_coe.ge hc)

lemma pushTwisted_subtype_injective (A : Set X) :
    Function.Injective (pushTwisted R (subtypeInclusion A) k) :=
  pushTwisted_injective Subtype.val_injective

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The homology of a space with the twist pulled back maps to the homology of the image. -/
def comapRangeMap {Z : Type} [TopologicalSpace Z] (f : C(Z, X)) (k : ℕ) :
    (θ.comap f).Homology Set.univ k →ₗ[R] θ.Homology (Set.range f) k :=
  relMap (pushTwisted R f)
    (fun _ c hc ↦ pushTwisted_mem_within _ (Set.mapsTo_range f _) hc)
    (fun _ c hc ↦ by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ c ↦ θ.boundary_pushTwisted _ c) k

/-- The homology of an embedded space is that of its image. -/
theorem comapRangeMap_bijective {Z : Type} [TopologicalSpace Z] {f : C(Z, X)}
    (hf : Topology.IsEmbedding f) (k : ℕ) : Function.Bijective (θ.comapRangeMap f k) := by
  refine relMap_bijective (pushTwisted R f) _ _ _
    (fun _ _ _ ↦ ?_) (fun _ z hz ↦ ?_) (fun _ y hy ↦ ?_) (fun _ x _ hx ↦ ?_) k
  · rw [twistedWithin_univ]; trivial
  · rw [(Submodule.mem_bot R).1 hz, map_zero]; exact zero_mem _
  · obtain ⟨c, hc⟩ := exists_pushTwisted_eq_of_range hf hy
    exact ⟨c, by rw [twistedWithin_univ]; trivial, by simp [hc]⟩
  · exact (Submodule.mem_bot R).2
      ((map_eq_zero_iff _ (pushTwisted_injective hf.injective)).1 ((Submodule.mem_bot R).1 hx))

/-- Inside a union of open sets a chain with small boundary becomes small by adding the boundary
of a chain in the union. -/
theorem exists_sub_boundary_mem_small_within {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedWithin R (⋃ i, U i) (k + 1))
    (hdc : θ.boundary k c ∈ twistedSmall R U k) :
    ∃ w ∈ twistedWithin R (⋃ i, U i) (k + 2),
      c - θ.boundary (k + 1) w ∈ twistedSmall R U (k + 1) := by
  set A := ⋃ i, U i
  set f := subtypeInclusion A
  obtain ⟨c', rfl⟩ := exists_pushTwisted_eq hc
  have hsmall : ∀ {m : ℕ} (e : TwistedChains A R m),
      pushTwisted R f m e ∈ twistedSmall R U m ↔ e ∈ twistedSmall R (fun i ↦ f ⁻¹' U i) m := by
    classical
    intro m e
    have hinj : Function.Injective fun σ : SingularSimplex A m ↦ f.comp σ := fun _ _ h ↦
      ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun h t)
    simp only [twistedSmall, mem_supported, pushTwisted, lmapDomain_apply,
      mapDomain_support_of_injective hinj, Finset.coe_image, Set.image_subset_iff]
    refine forall_congr' fun σ ↦ imp_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [← Set.image_subset_iff (f := f), ← Set.range_comp]
    rfl
  rw [← boundary_pushTwisted, hsmall] at hdc
  obtain ⟨w, hw⟩ := (θ.comap f).exists_sub_boundary_mem_small
    (fun i ↦ (hU i).preimage f.continuous)
    (fun x ↦ (Set.mem_iUnion.1 (show (x : X) ∈ ⋃ i, U i from x.2)).imp fun _ h ↦ h) c' hdc
  refine ⟨pushTwisted R f _ w, pushTwisted_mem_within f (A := Set.univ) (fun x _ ↦ x.2)
    (by rw [twistedWithin_univ]; trivial), ?_⟩
  rw [← boundary_pushTwisted, ← map_sub, hsmall]
  exact hw

omit θ in
/-- The chains small for two sets are the sums of chains within either. -/
lemma twistedSmall_cond (U V : Set X) (m : ℕ) :
    twistedSmall R (fun b : Bool ↦ cond b U V) m = twistedWithin R U m ⊔ twistedWithin R V m := by
  rw [twistedSmall, twistedWithin, twistedWithin, ← supported_union]
  congr 1
  ext σ
  simp [or_comm]

omit θ in
/-- A point of a union lies in one of the sets, as a simplex. -/
lemma twistedWithin_union_zero (U V : Set X) :
    twistedWithin R (U ∪ V) 0 ≤ twistedWithin R U 0 ⊔ twistedWithin R V 0 := by
  rw [← twistedSmall_cond]
  intro z hz σ hσ
  have hr : Set.range σ = {σ (simplexVertex 0)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact congrArg σ (@Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ t _)
  rcases hz hσ ⟨simplexVertex 0, rfl⟩ with h | h
  · exact ⟨true, hr.trans_subset (Set.singleton_subset_iff.2 h)⟩
  · exact ⟨false, hr.trans_subset (Set.singleton_subset_iff.2 h)⟩

/-- Inside a union of two open sets a chain with small boundary is a sum of chains within either,
up to a boundary in the union. -/
theorem exists_add_boundary_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedWithin R (U ∪ V) (k + 1))
    (hdc : θ.boundary k c ∈ twistedWithin R U k ⊔ twistedWithin R V k) :
    ∃ u ∈ twistedWithin R U (k + 1), ∃ v ∈ twistedWithin R V (k + 1),
      ∃ w ∈ twistedWithin R (U ∪ V) (k + 2), u + v + θ.boundary (k + 1) w = c := by
  rw [Set.union_eq_iUnion] at hc
  rw [← twistedSmall_cond] at hdc
  obtain ⟨w, hw, h⟩ := θ.exists_sub_boundary_mem_small_within
    (fun b ↦ by cases b; exacts [hV, hU]) hc hdc
  rw [twistedSmall_cond] at h
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
  exact ⟨u, hu, v, hv, w, by rwa [Set.union_eq_iUnion], by rw [huv, sub_add_cancel]⟩

/-- The homology of the chains small for two open sets is that of their union. -/
theorem relInclusion_sup_bijective {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ) :
    Function.Bijective (relInclusion (d := θ.boundary) (S := fun _ ↦ ⊥) (S₂ := fun _ ↦ ⊥)
      (T := fun k ↦ twistedWithin R U k ⊔ twistedWithin R V k) (T₂ := twistedWithin R (U ∪ V))
      (fun _ ↦ sup_le (twistedWithin_mono Set.subset_union_left)
        (twistedWithin_mono Set.subset_union_right)) (fun _ ↦ le_rfl) k) := by
  set W : Bool → Set X := fun b ↦ cond b U V
  have hW : ∀ b, IsOpen (W b) := fun b ↦ by cases b; exacts [hV, hU]
  have hWu : (⋃ b, W b) = U ∪ V := by rw [Set.union_eq_iUnion]
  have hsmall : ∀ m, twistedSmall R W m = twistedWithin R U m ⊔ twistedWithin R V m :=
    twistedSmall_cond U V
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
    rw [relInclusion_relClass, relClass_eq_zero] at ha
    obtain ⟨w, hw, h⟩ := ha
    rw [Submodule.mem_bot, sub_eq_zero] at h
    have hdw : θ.boundary k w ∈ twistedSmall R W k := by
      rw [hsmall, ← h]; exact mem_of_mem_relCycles (k := k) hz
    obtain ⟨v, -, hv⟩ := θ.exists_sub_boundary_mem_small_within hW (hWu ▸ hw) hdw
    rw [hsmall] at hv
    refine relClass_eq_zero.2 ⟨_, hv, ?_⟩
    simp only [map_sub, boundary_boundary, sub_zero]
    exact (Submodule.mem_bot R).2 (sub_eq_zero.2 h)
  · intro b
    obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective b
    cases k with
    | zero =>
      have hz' : z ∈ twistedWithin R U 0 ⊔ twistedWithin R V 0 :=
        twistedWithin_union_zero U V hz
      exact ⟨relClass _ _ _ 0 ⟨z, hz'⟩, rfl⟩
    | succ k =>
      have hdz : θ.boundary k z ∈ twistedSmall R W k := by
        rw [(Submodule.mem_bot R).1 (show θ.boundary k z ∈ (⊥ : Submodule R _) from hz.2)]
        exact zero_mem _
      obtain ⟨v, hv, hsm⟩ := θ.exists_sub_boundary_mem_small_within hW (hWu ▸ hz.1) hdz
      rw [hsmall] at hsm
      refine ⟨relClass _ _ _ (k + 1) ⟨z - θ.boundary (k + 1) v, hsm, ?_⟩, ?_⟩
      · show θ.boundary k (z - θ.boundary (k + 1) v) ∈ (⊥ : Submodule R _)
        rw [map_sub, boundary_boundary, sub_zero]
        exact hz.2
      · rw [relInclusion_relClass]
        refine relClass_eq ⟨-v, neg_mem (hWu ▸ hv), ?_⟩
        simp

omit θ in
/-- Over a Noetherian ring a module between two finitely generated ones in an exact sequence is
finitely generated. -/
lemma _root_.Canon.finite_of_exact [IsNoetherianRing R] {M N P : Type*} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : Function.Exact f g) (hM : Module.Finite R M) (hP : Module.Finite R P) :
    Module.Finite R N :=
  have : IsNoetherian R N :=
    isNoetherian_of_range_eq_ker f g (LinearMap.exact_iff.1 h).symm
  inferInstance

/-- Excision for the chains small for two sets. -/
theorem excision_sup_bijective (U V : Set X) (k : ℕ) :
    Function.Bijective (relInclusion (d := θ.boundary) (T := twistedWithin R V)
      (S := twistedWithin R (U ∩ V)) (S₂ := twistedWithin R U)
      (T₂ := fun k ↦ twistedWithin R U k ⊔ twistedWithin R V k)
      (fun _ ↦ le_sup_right) (fun _ ↦ twistedWithin_mono Set.inter_subset_left) k) :=
  relInclusion_bijective (d := θ.boundary) (T := twistedWithin R V)
    (S := twistedWithin R (U ∩ V)) (T₂ := fun k ↦ twistedWithin R U k ⊔ twistedWithin R V k)
    (S₂ := twistedWithin R U) (fun _ ↦ le_sup_right)
    (fun _ ↦ twistedWithin_mono Set.inter_subset_left)
    (fun _ _ hz ↦ θ.boundary_mem_within hz) (fun _ _ hz ↦ θ.boundary_mem_within hz)
    (fun _ ↦ (sup_comm _ _).le)
    (fun _ ↦ by rw [inf_comm, ← twistedWithin_inter]) k

/-- Over a Noetherian ring the homology of a set modulo an open piece of it is finitely generated
when that of both is. -/
theorem finite_pairHomology [IsNoetherianRing R] {A B : Set X} (h : B ⊆ A)
    (hA : ∀ k, Module.Finite R (θ.Homology A k)) (hB : ∀ k, Module.Finite R (θ.Homology B k)) :
    ∀ k, Module.Finite R (θ.PairHomology A B k)
  | 0 => by
    have := hA 0
    refine Module.Finite.of_surjective (relInclusion (d := θ.boundary) (T := twistedWithin R A)
      (S := fun _ ↦ ⊥) (S₂ := twistedWithin R B) (fun _ ↦ le_rfl) (fun _ ↦ bot_le) 0) ?_
    intro b
    obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective b
    exact ⟨relClass _ _ _ 0 ⟨z, hz⟩, rfl⟩
  | k + 1 =>
    finite_of_exact (exact_projection_connecting (fun _ z ↦ θ.boundary_boundary z)
      (T := twistedWithin R A) (U := twistedWithin R B) (S := fun _ ↦ ⊥) (fun _ ↦ bot_le)
      (fun _ ↦ twistedWithin_mono h) k) (hA (k + 1)) (hB k)

/-- Over a Noetherian ring the union of two open sets has finitely generated homology when the
sets and their intersection have. -/
theorem finite_homology_union [IsNoetherianRing R] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hfU : ∀ k, Module.Finite R (θ.Homology U k)) (hfV : ∀ k, Module.Finite R (θ.Homology V k))
    (hfUV : ∀ k, Module.Finite R (θ.Homology (U ∩ V) k)) (k : ℕ) :
    Module.Finite R (θ.Homology (U ∪ V) k) := by
  have hrel := θ.finite_pairHomology Set.inter_subset_right hfV hfUV k
  have hT := Module.Finite.of_surjective _ (θ.excision_sup_bijective U V k).2
  have hTk := finite_of_exact (exact_inclusion_projection (fun _ z ↦ θ.boundary_boundary z)
    (T := fun k ↦ twistedWithin R U k ⊔ twistedWithin R V k) (U := twistedWithin R U)
    (S := fun _ ↦ ⊥) (fun _ ↦ bot_le) (fun _ ↦ le_sup_left) k) (hfU k) hT
  exact Module.Finite.of_surjective _ (θ.relInclusion_sup_bijective hU hV k).2

end EdgeTwist

end Canon
