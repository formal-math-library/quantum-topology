/-
Tests for the reflections of modules over the preprojective algebra of a quiver.
-/
import Canon.Published3.RepresentationTheory.PreprojectiveReflection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Tests for the reflections of modules over the preprojective algebra

Every module has a reflection at every set of vertices without arrows, and only one up to
isomorphism. If the simple module at a vertex is not in the socle, the dimensions change by the
simple reflection of the Weyl group.
-/

namespace Published3.PreprojectiveReflectionSanity

open PreprojectiveRep

variable {k : Type} [Field k] {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {M N N' : PreprojectiveRep.{0, 0, 0, 0} k Q} {S : Set Q}

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A sign is its own inverse. -/
theorem sign_smul_sign_smul {A : Type} [AddCommGroup A] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) (x : A) :
    doubleSign a • doubleSign a • x = x := by
  cases a <;> simp [doubleSign]

/-- The sum of the arrows into a vertex at an element of one summand. -/
theorem incoming_single (M : PreprojectiveRep.{0, 0, 0, 0} k Q) (i : Q) [DecidableEq (DoubleStar i)]
    (a : DoubleStar i) (x : M.space a.1) :
    M.incoming i (Pi.single a x) = doubleSign a.2 • M.map a.2.swap x := by
  rw [incoming, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The projection of the direct sum of the old spaces at the neighbours to the new space. -/
def proj (R : M.Reflection S N) {i : Q} (hi : i ∈ S) :
    ((a : DoubleStar i) → M.space a.1) →ₗ[k] N.space i :=
  N.incoming i ∘ₗ LinearMap.pi fun a => (R.keep (R.notMem hi a.2)).toLinearMap ∘ₗ LinearMap.proj a

/-- The new arrows into a vertex of `S`. -/
theorem proj_single (R : M.Reflection S N) {i : Q} (hi : i ∈ S) [DecidableEq (DoubleStar i)]
    (a : DoubleStar i) (x : M.space a.1) :
    proj R hi (Pi.single a x) = doubleSign a.2 • N.map a.2.swap (R.keep (R.notMem hi a.2) x) := by
  rw [← incoming_single N i a]
  refine congrArg (N.incoming i) (funext fun b => ?_)
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Pi.single_eq_of_ne hb]

/-- The projection is surjective. -/
theorem proj_surjective (R : M.Reflection S N) {i : Q} (hi : i ∈ S) :
    Function.Surjective (proj R hi) := fun y => by
  obtain ⟨x, rfl⟩ := R.incoming_surjective hi y
  refine ⟨fun a => (R.keep (R.notMem hi a.2)).symm (x a), congrArg (N.incoming i) ?_⟩
  exact funext fun a => LinearEquiv.apply_symm_apply _ _

/-- **The space at a vertex of `S` is the cokernel** of the sum of the arrows out of it. -/
theorem ker_proj (R : M.Reflection S N) {i : Q} (hi : i ∈ S) :
    LinearMap.ker (proj R hi) =
      LinearMap.range (LinearMap.pi fun a : DoubleStar i => M.map a.2) :=
  Submodule.ext fun x => (R.incoming_eq_zero_iff hi x).trans
    (exists_congr fun _ => ⟨fun h => funext fun a => (h a).symm, fun h a => (congrFun h a).symm⟩)

/-- **Going to a vertex of `S` and back** is the same in both modules. -/
theorem map_map_keep (R : M.Reflection S N) {i : Q} (hi : i ∈ S) (a : DoubleStar i)
    (x : M.space a.1) : N.map a.2 (N.map a.2.swap (R.keep (R.notMem hi a.2) x)) =
      R.keep (R.notMem hi a.2) (M.map a.2 (M.map a.2.swap x)) := by
  classical
  have h1 := R.map_incoming hi (Pi.single a (doubleSign a.2 • x)) a
  have h2 := proj_single R hi a (doubleSign a.2 • x)
  rw [incoming_single] at h1
  simp only [map_zsmul, sign_smul_sign_smul] at h1 h2
  exact (congrArg (N.map a.2) h2).symm.trans h1

/-- **The dimensions change by the simple reflection of the Weyl group** if the simple module at the
vertex is not in the socle. -/
theorem finrank_space (R : M.Reflection S N) {i : Q} (hi : i ∈ S) (h : M.IsSocleFree i) :
    Module.finrank k (N.space i) + Module.finrank k (M.space i) =
      ∑ a : DoubleStar i, Module.finrank k (M.space a.1) := by
  have h1 := (proj R hi).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.2 (proj_surjective R hi), finrank_top, ker_proj,
    LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx =>
      h x fun j a => congrFun hx ⟨j, a⟩), Module.finrank_pi_fintype] at h1

/-! ### Uniqueness -/

/-- The spaces of two reflections at one vertex. -/
theorem exists_equiv (R : M.Reflection S N) (R' : M.Reflection S N') (i : Q) :
    ∃ e : N.space i ≃ₗ[k] N'.space i,
      (∀ (hi : i ∉ S) x, e (R.keep hi x) = R'.keep hi x) ∧
        ∀ (hi : i ∈ S) x, e (proj R hi x) = proj R' hi x := by
  by_cases hi : i ∈ S
  · refine ⟨((proj R hi).quotKerEquivOfSurjective (proj_surjective R hi)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ ((ker_proj R hi).trans (ker_proj R' hi).symm) ≪≫ₗ
        (proj R' hi).quotKerEquivOfSurjective (proj_surjective R' hi), fun h => absurd hi h,
          fun _ x => ?_⟩
    have h1 : ((proj R hi).quotKerEquivOfSurjective (proj_surjective R hi)).symm (proj R hi x) =
        Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1]
    rfl
  · exact ⟨(R.keep hi).symm ≪≫ₗ R'.keep hi, fun _ x => by simp, fun h => absurd h hi⟩

/-- **A module has only one reflection** at `S`, up to isomorphism. -/
theorem exists_hom_bijective (R : M.Reflection S N) (R' : M.Reflection S N') :
    ∃ f : Hom N N', ∀ i, Function.Bijective (f.app i) := by
  classical
  choose e he he' using exists_equiv R R'
  refine ⟨⟨fun i => (e i).toLinearMap, fun {i j} a => LinearMap.ext fun y => ?_⟩,
    fun i => (e i).bijective⟩
  change e j (N.map a y) = N'.map a (e i y)
  by_cases hi : i ∈ S
  · obtain ⟨x, rfl⟩ := proj_surjective R hi y
    rw [he' i hi]
    exact (congrArg (e j) (R.map_incoming hi x ⟨j, a⟩)).trans
      ((he j _ _).trans (R'.map_incoming hi x ⟨j, a⟩).symm)
  · obtain ⟨x, rfl⟩ := (R.keep hi).surjective y
    rw [he i hi]
    by_cases hj : j ∈ S
    · have h1 := (congrArg (e j) (proj_single R hj ⟨i, a.swap⟩ x)).symm.trans
        ((he' j hj _).trans (proj_single R' hj ⟨i, a.swap⟩ x))
      have h2 := congrArg (doubleSign a.swap • ·) h1
      simpa only [map_zsmul, sign_smul_sign_smul, Sum.swap_swap] using h2
    · rw [← R.keep_map hi hj, he j hj, R'.keep_map hi hj]

/-! ### Existence -/

section Existence

variable (M S)

/-- The sum of the arrows out of a vertex. -/
def outgoing (i : Q) : M.space i →ₗ[k] (a : DoubleStar i) → M.space a.1 :=
  LinearMap.pi fun a => M.map a.2

/-- Going out and back is zero. -/
theorem incoming_outgoing (i : Q) (x : M.space i) : M.incoming i (outgoing M i x) = 0 := by
  have h := DFunLike.congr_fun (M.sum_map_comp_map i) x
  rw [LinearMap.sum_apply] at h
  rw [incoming, LinearMap.sum_apply]
  exact h

/-- The relations between the old space at a vertex and the spaces at its neighbours. -/
def rel [DecidablePred (· ∈ S)] (i : Q) :
    Submodule k (M.space i × ((a : DoubleStar i) → M.space a.1)) :=
  if i ∈ S then Submodule.prod ⊤ (LinearMap.range (outgoing M i)) else Submodule.prod ⊥ ⊤

/-- The maps of the arrows before dividing by the relations. -/
def preMap [∀ i : Q, DecidableEq (DoubleStar i)] [DecidablePred (· ∈ S)] {i j : Q}
    (a : (i ⟶ j) ⊕ (j ⟶ i)) : (M.space i × ((b : DoubleStar i) → M.space b.1)) →ₗ[k]
      M.space j × ((b : DoubleStar j) → M.space b.1) :=
  if i ∈ S then LinearMap.inl k _ _ ∘ₗ M.map a ∘ₗ M.incoming i ∘ₗ LinearMap.snd k _ _
  else if j ∈ S then doubleSign a.swap • LinearMap.inr k _ _ ∘ₗ
    LinearMap.single k (fun b : DoubleStar j => M.space b.1) ⟨i, a.swap⟩ ∘ₗ LinearMap.fst k _ _
  else LinearMap.inl k _ _ ∘ₗ M.map a ∘ₗ LinearMap.fst k _ _

variable {M S} [DecidablePred (· ∈ S)]

section Maps

variable [∀ i : Q, DecidableEq (DoubleStar i)] {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i))
  (x : M.space i × ((b : DoubleStar i) → M.space b.1))

/-- The maps out of a vertex of `S`. -/
theorem preMap_of_mem (hi : i ∈ S) : preMap M S a x = (M.map a (M.incoming i x.2), 0) := by
  rw [preMap, if_pos hi]
  rfl

/-- The maps into a vertex of `S`. -/
theorem preMap_to_mem (hi : i ∉ S) (hj : j ∈ S) :
    preMap M S a x = doubleSign a.swap • (0, Pi.single (⟨i, a.swap⟩ : DoubleStar j) x.1) := by
  rw [preMap, if_neg hi, if_pos hj]
  rfl

/-- The maps between vertices outside of `S`. -/
theorem preMap_of_notMem (hi : i ∉ S) (hj : j ∉ S) : preMap M S a x = (M.map a x.1, 0) := by
  rw [preMap, if_neg hi, if_neg hj]
  rfl

/-- Going from a vertex of `S` to a neighbour and back. -/
theorem preMap_preMap_of_mem (hi : i ∈ S) (hj : j ∉ S) :
    preMap M S a.swap (preMap M S a x) =
      doubleSign a • (0, Pi.single (⟨j, a⟩ : DoubleStar i) (M.map a (M.incoming i x.2))) := by
  rw [preMap_to_mem _ _ hj hi, preMap_of_mem _ _ hi, Sum.swap_swap]

/-- Going from a vertex outside of `S` to a neighbour and back. -/
theorem preMap_preMap_of_notMem (hi : i ∉ S) :
    preMap M S a.swap (preMap M S a x) = (M.map a.swap (M.map a x.1), 0) := by
  by_cases hj : j ∈ S
  · rw [preMap_of_mem _ _ hj, preMap_to_mem _ _ hi hj, Prod.smul_snd, map_zsmul, incoming_single,
      sign_smul_sign_smul, Sum.swap_swap]
  · rw [preMap_of_notMem _ _ hj hi, preMap_of_notMem _ _ hi hj]

end Maps

/-- The relations at a vertex of `S`. -/
theorem mem_rel_of_mem {i : Q} (hi : i ∈ S) (x : M.space i × ((a : DoubleStar i) → M.space a.1)) :
    x ∈ rel M S i ↔ ∃ y, outgoing M i y = x.2 := by
  rw [rel, if_pos hi]
  exact and_iff_right trivial

/-- The relations at a vertex outside of `S`. -/
theorem mem_rel_of_notMem {i : Q} (hi : i ∉ S)
    (x : M.space i × ((a : DoubleStar i) → M.space a.1)) : x ∈ rel M S i ↔ x.1 = 0 := by
  rw [rel, if_neg hi]
  exact and_iff_left trivial

variable [∀ i : Q, DecidableEq (DoubleStar i)]
  (hS : ∀ i ∈ S, ∀ j, (i ⟶ j) ⊕ (j ⟶ i) → j ∉ S)

include hS in
/-- The maps keep the relations. -/
theorem rel_le_comap {i j : Q} (a : (i ⟶ j) ⊕ (j ⟶ i)) :
    rel M S i ≤ (rel M S j).comap (preMap M S a) := by
  intro x hx
  rw [Submodule.mem_comap]
  by_cases hi : i ∈ S
  · obtain ⟨y, hy⟩ := (mem_rel_of_mem hi x).1 hx
    rw [mem_rel_of_notMem (hS i hi j a), preMap_of_mem a x hi, ← hy, incoming_outgoing, map_zero]
  · have hx := (mem_rel_of_notMem hi x).1 hx
    by_cases hj : j ∈ S
    · rw [preMap_to_mem a x hi hj, hx, Pi.single_zero]
      exact zsmul_mem (zero_mem _) _
    · rw [preMap_of_notMem a x hi hj, hx, map_zero]
      exact zero_mem _

include hS in
/-- Going to a neighbour and back before dividing by the relations. -/
theorem sum_preMap_mem (i : Q) (x : M.space i × ((a : DoubleStar i) → M.space a.1)) :
    ∑ a : DoubleStar i, doubleSign a.2 • preMap M S a.2.swap (preMap M S a.2 x) ∈ rel M S i := by
  by_cases hi : i ∈ S
  · have h1 : ∀ a : DoubleStar i, doubleSign a.2 • preMap M S a.2.swap (preMap M S a.2 x) =
        LinearMap.inr k _ _ (Pi.single a (M.map a.2 (M.incoming i x.2))) := fun a => by
      rw [preMap_preMap_of_mem a.2 x hi (hS i hi _ a.2), sign_smul_sign_smul]
      rfl
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← map_sum, mem_rel_of_mem hi]
    exact ⟨M.incoming i x.2, (Finset.univ_sum_single _).symm⟩
  · have h1 : ∀ a : DoubleStar i, doubleSign a.2 • preMap M S a.2.swap (preMap M S a.2 x) =
        LinearMap.inl k _ _ (doubleSign a.2 • M.map a.2.swap (M.map a.2 x.1)) := fun a => by
      rw [preMap_preMap_of_notMem a.2 x hi, map_zsmul]
      rfl
    have h2 := DFunLike.congr_fun (M.sum_map_comp_map i) x.1
    rw [LinearMap.sum_apply] at h2
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← map_sum, mem_rel_of_notMem hi]
    exact h2

variable (M) in
/-- The reflection of a module. -/
def reflect : PreprojectiveRep.{0, 0, 0, 0} k Q where
  space i := (M.space i × ((a : DoubleStar i) → M.space a.1)) ⧸ rel M S i
  map a := Submodule.mapQ _ _ (preMap M S a) (rel_le_comap hS a)
  sum_map_comp_map i := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    have h := (Submodule.Quotient.mk_eq_zero _).2 (sum_preMap_mem hS i x)
    rw [LinearMap.comp_apply, LinearMap.sum_apply]
    simp only [← Submodule.mkQ_apply, map_sum, map_zsmul] at h
    exact h)

/-- The spaces of the reflection at the vertices outside of `S`. -/
noncomputable def reflectKeep {i : Q} (hi : i ∉ S) :
    M.space i ≃ₗ[k] (reflect M hS).space i :=
  LinearEquiv.ofBijective ((rel M S i).mkQ ∘ₗ LinearMap.inl k _ _)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => (mem_rel_of_notMem hi _).1
      ((Submodule.Quotient.mk_eq_zero _).1 hx), fun y => by
        obtain ⟨x, rfl⟩ := (rel M S i).mkQ_surjective y
        refine ⟨x.1, (Submodule.Quotient.eq _).2 ((mem_rel_of_notMem hi _).2 ?_)⟩
        exact sub_self x.1⟩

/-- The new projection to the cokernel. -/
theorem incoming_reflectKeep {i : Q} (hi : i ∈ S) (x : (a : DoubleStar i) → M.space a.1) :
    (reflect M hS).incoming i (fun a => reflectKeep hS (hS i hi _ a.2) (x a)) =
      (rel M S i).mkQ (0, x) := by
  have h1 : ∀ a : DoubleStar i, doubleSign a.2 • (reflect M hS).map a.2.swap
      (reflectKeep hS (hS i hi _ a.2) (x a)) =
        (rel M S i).mkQ (LinearMap.inr k _ _ (Pi.single a (x a))) := fun a => by
    have h := preMap_to_mem a.2.swap (x a, 0) (hS i hi _ a.2) hi
    rw [Sum.swap_swap] at h
    refine (congrArg (doubleSign a.2 • (rel M S i).mkQ ·) h).trans ?_
    rw [map_zsmul, sign_smul_sign_smul]
    rfl
  have h2 : ∑ a : DoubleStar i, (rel M S i).mkQ (LinearMap.inr k _ _ (Pi.single a (x a))) =
      (rel M S i).mkQ (0, x) := by
    rw [← map_sum, ← map_sum, Finset.univ_sum_single]
    rfl
  rw [incoming, LinearMap.sum_apply]
  exact (Finset.sum_congr rfl fun a _ => h1 a).trans h2

/-- The reflection of a module is a reflection. -/
noncomputable def reflection : M.Reflection S (reflect M hS) where
  notMem {i j} hi a := hS i hi j a
  keep := reflectKeep hS
  keep_map {i j} hi hj a x := congrArg (rel M S j).mkQ (preMap_of_notMem a (x, 0) hi hj).symm
  incoming_surjective {i} hi y := by
    obtain ⟨x, rfl⟩ := (rel M S i).mkQ_surjective y
    refine ⟨_, (incoming_reflectKeep hS hi x.2).trans ?_⟩
    refine (Submodule.Quotient.eq _).2 ((mem_rel_of_mem hi _).2 ⟨0, ?_⟩)
    rw [map_zero]
    exact (sub_self x.2).symm
  incoming_eq_zero_iff {i} hi x :=
    (Iff.of_eq (congrArg (· = 0) (incoming_reflectKeep hS hi x))).trans
      (((Submodule.Quotient.mk_eq_zero _).trans (mem_rel_of_mem hi _)).trans (exists_congr fun y =>
        ⟨fun h a => (congrFun h a).symm, fun h => funext fun a => (h a).symm⟩))
  map_incoming {i} hi x a := by
    rw [incoming_reflectKeep hS hi]
    exact congrArg (rel M S a.1).mkQ (preMap_of_mem a.2 (0, x) hi)

end Existence

/-- **Every module has a reflection** at each set of vertices without arrows. -/
theorem exists_reflection (M : PreprojectiveRep.{0, 0, 0, 0} k Q) (S : Set Q)
    (hS : ∀ i ∈ S, ∀ j, (i ⟶ j) ⊕ (j ⟶ i) → j ∉ S) :
    ∃ N : PreprojectiveRep.{0, 0, 0, 0} k Q, Nonempty (M.Reflection S N) := by
  classical
  exact ⟨reflect M hS, ⟨reflection hS⟩⟩

end Published3.PreprojectiveReflectionSanity
