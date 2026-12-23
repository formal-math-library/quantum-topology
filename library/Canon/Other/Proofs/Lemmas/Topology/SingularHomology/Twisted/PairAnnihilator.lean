import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Annihilator
import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Connected.PathConnected

/-!
# `T - 1` on the twisted homology of a pair

In degree zero the twisted homology of a path-connected set with a loop of value one is generated
by a point, killed by `T - 1`, and maps injectively to that of the space. So the five lemma makes
`T - 1` surjective on the homology of the pair when it is so on the space and on the set, and a
polynomial not vanishing at `1` acts injectively in degree zero.
-/

noncomputable section

open scoped LaurentPolynomial
open Finsupp LaurentPolynomial Set

namespace Canon

/-- An endomorphism-wise four lemma: `c` is surjective on `N` in `M → N → P → Q` exact when it is
so on `M` and `P` and injective on `Q`. -/
lemma surjective_smul_of_exact {R M N P Q : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [AddCommGroup Q] [Module R M] [Module R N] [Module R P] [Module R Q]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} {h : P →ₗ[R] Q} (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) {c : R} (hM : Function.Surjective fun x : M ↦ c • x)
    (hP : Function.Surjective fun x : P ↦ c • x) (hQ : Function.Injective fun x : Q ↦ c • x) :
    Function.Surjective fun x : N ↦ c • x := by
  intro x
  obtain ⟨y, hy⟩ := hP (g x)
  have h0 : h y = 0 := hQ (by
    show c • h y = c • 0
    rw [smul_zero, ← map_smul, show c • y = g x from hy, hgh.apply_apply_eq_zero])
  obtain ⟨x', rfl⟩ := (hgh y).1 h0
  obtain ⟨m, hm⟩ := (hfg (x - c • x')).1 (by rw [map_sub, map_smul]; exact sub_eq_zero.2 hy.symm)
  obtain ⟨m', rfl⟩ := hM m
  refine ⟨x' + f m', ?_⟩
  show c • (x' + f m') = x
  rw [smul_add, ← map_smul, hm]
  abel

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {φ : SingularSimplex X 1 → ℤ}
  (hφ : (EdgeTwist.trivial X ℤ).coboundary 1 φ = 0)

/-- The twist of a cocycle by the variable of the rational Laurent polynomials. -/
abbrev laurentTwist : EdgeTwist X ℚ[T;T⁻¹] := EdgeTwist.ofCocycle (laurentTUnit ℚ) φ hφ

variable {A : Set X} {x₀ : X}

/-- A point as a twisted chain. -/
def pointOf (R : Type) [CommRing R] (x : X) : TwistedChains X R 0 :=
  single (ContinuousMap.const _ x) 1

omit hφ in
lemma pointOf_mem_within {R : Type} [CommRing R] (hx : x₀ ∈ A) :
    pointOf R x₀ ∈ twistedWithin R A 0 :=
  single_mem_supported R _ (by rintro _ ⟨_, rfl⟩; exact hx)

/-- The boundary of a path, in terms of its ends. -/
lemma boundary_path (σ : SingularSimplex X 1) :
    (laurentTwist hφ).boundary 0 (single σ 1) =
      (T (φ σ) : ℚ[T;T⁻¹]) • pointOf ℚ[T;T⁻¹] (σ (simplexVertex 1)) -
        pointOf ℚ[T;T⁻¹] (σ (simplexVertex 0)) := by
  rw [boundary_single_ends]
  show ((laurentTUnit ℚ ^ φ σ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) • _ - _ = _
  rw [val_laurentTUnit_zpow]
  rfl

/-- A point of a path-connected set is a multiple of the base point up to boundaries. -/
lemma exists_boundary_eq_point_sub (hA : IsPathConnected A) (hx₀ : x₀ ∈ A) {y : X} (hy : y ∈ A) :
    ∃ (r : ℚ[T;T⁻¹]) (w : TwistedChains X ℚ[T;T⁻¹] 1), w ∈ twistedWithin ℚ[T;T⁻¹] A 1 ∧
      (laurentTwist hφ).boundary 0 w = pointOf ℚ[T;T⁻¹] y - r • pointOf ℚ[T;T⁻¹] x₀ := by
  obtain ⟨p, hp⟩ := hA.joinedIn x₀ hx₀ y hy
  refine ⟨T (-φ (Hurewicz.pathSimplex p)),
    (T (-φ (Hurewicz.pathSimplex p)) : ℚ[T;T⁻¹]) • single (Hurewicz.pathSimplex p) 1,
    Submodule.smul_mem _ _ (single_mem_supported _ _ ?_), ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hp _
  · rw [map_smul, boundary_path,
      show Hurewicz.pathSimplex p (simplexVertex 1) = y by
        simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex],
      show Hurewicz.pathSimplex p (simplexVertex 0) = x₀ by
        simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex],
      smul_sub, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

/-- In degree zero every class of a path-connected set is a multiple of the point. -/
lemma exists_smul_point_eq (hA : IsPathConnected A) (hx₀ : x₀ ∈ A)
    (z : (laurentTwist hφ).Homology A 0) :
    ∃ r : ℚ[T;T⁻¹], r • relClass (laurentTwist hφ).boundary (twistedWithin ℚ[T;T⁻¹] A) (fun _ ↦ ⊥) 0
      ⟨pointOf ℚ[T;T⁻¹] x₀, pointOf_mem_within hx₀⟩ = z := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective z
  suffices ∃ (r : ℚ[T;T⁻¹]) (w : TwistedChains X ℚ[T;T⁻¹] 1), w ∈ twistedWithin ℚ[T;T⁻¹] A 1 ∧
      (laurentTwist hφ).boundary 0 w = c - r • pointOf ℚ[T;T⁻¹] x₀ by
    obtain ⟨r, w, hw, h⟩ := this
    refine ⟨r, ?_⟩
    rw [← map_smul]
    refine relClass_eq ⟨-w, neg_mem hw, (Submodule.mem_bot _).2 ?_⟩
    show r • pointOf ℚ[T;T⁻¹] x₀ - c - (laurentTwist hφ).boundary 0 (-w) = 0
    rw [map_neg, h]
    abel
  induction c using Finsupp.induction with
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | single_add σ a c hσ ha ih =>
    have hsupp : ∀ τ, τ = σ ∨ τ ∈ c.support → Set.range τ ⊆ A := fun τ hτ ↦ hc (by
      rw [Finsupp.support_single_add hσ ha, Finset.coe_cons]
      exact hτ)
    obtain ⟨r, w, hw, h⟩ := ih (fun τ hτ ↦ hsupp τ (Or.inr hτ))
    obtain ⟨r', w', hw', h'⟩ := exists_boundary_eq_point_sub hφ hA hx₀
      (hsupp σ (Or.inl rfl) ⟨simplexVertex 0, rfl⟩)
    refine ⟨a * r' + r, a • w' + w, add_mem (Submodule.smul_mem _ _ hw') hw, ?_⟩
    rw [map_add, map_smul, h', h, pointOf,
      ← eq_const_vertex,
      smul_sub, smul_smul, add_smul, smul_single_one]
    abel

/-- A set with a loop of value one: `T - 1` kills its point. -/
lemma T_sub_one_smul_point {γ : SingularSimplex X 1} (hγ : Set.range γ ⊆ A)
    (h0 : γ (simplexVertex 0) = x₀) (h1 : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1)
    (hx₀ : x₀ ∈ A) :
    (T 1 - 1 : ℚ[T;T⁻¹]) • relClass (laurentTwist hφ).boundary (twistedWithin ℚ[T;T⁻¹] A)
      (fun _ ↦ ⊥) 0
      ⟨pointOf ℚ[T;T⁻¹] x₀, pointOf_mem_within hx₀⟩ = 0 := by
  rw [← map_smul, relClass_eq_zero]
  refine ⟨single γ 1, single_mem_supported _ _ hγ, (Submodule.mem_bot _).2 ?_⟩
  rw [boundary_path, h0, h1, hφγ, SetLike.val_smul, sub_smul, one_smul, sub_self]

variable (hA : IsPathConnected A) {γ : SingularSimplex X 1} (hγ : Set.range γ ⊆ A)
  (h0 : γ (simplexVertex 0) = x₀) (h1 : γ (simplexVertex 1) = x₀) (hφγ : φ γ = 1)
include hA hγ h0 h1 hφγ

/-- A polynomial acts on the homology of degree zero by its value at `1`. -/
theorem smul_eq_evalOne_smul (r : ℚ[T;T⁻¹]) (z : (laurentTwist hφ).Homology A 0) :
    r • z = (C (evalOne r) : ℚ[T;T⁻¹]) • z := by
  have hx₀ : x₀ ∈ A := h0 ▸ hγ ⟨_, rfl⟩
  obtain ⟨s, rfl⟩ := exists_smul_point_eq hφ hA hx₀ z
  obtain ⟨w, hw⟩ := T_sub_one_dvd_sub_evalOne r
  rw [← sub_eq_zero, ← sub_smul, hw, mul_smul, smul_comm w s, smul_comm (T 1 - 1 : ℚ[T;T⁻¹]) s,
    smul_comm (T 1 - 1 : ℚ[T;T⁻¹]) w, T_sub_one_smul_point hφ hγ h0 h1 hφγ hx₀, smul_zero,
      smul_zero]

/-- The inclusion of the set is injective on homology of degree zero. -/
theorem injective_relInclusion_zero :
    Function.Injective (relInclusion (d := (laurentTwist hφ).boundary)
      (T := twistedWithin ℚ[T;T⁻¹] A)
      (S := fun _ ↦ ⊥) (T₂ := twistedWithin ℚ[T;T⁻¹] (univ : Set X)) (S₂ := fun _ ↦ ⊥)
      (fun _ ↦ twistedWithin_mono (subset_univ A)) (fun _ ↦ le_rfl) 0) := by
  have hx₀ : x₀ ∈ A := h0 ▸ hγ ⟨_, rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨s, rfl⟩ := exists_smul_point_eq hφ hA hx₀ z
  rw [map_smul, relInclusion_relClass, ← map_smul, relClass_eq_zero] at hz
  obtain ⟨w, -, hw⟩ := hz
  let aug : TwistedChains X ℚ[T;T⁻¹] 0 →ₗ[ℚ[T;T⁻¹]] ℚ[T;T⁻¹] := linearCombination _ fun _ ↦ 1
  have haug : ∀ v, evalOne (aug ((laurentTwist hφ).boundary 0 v)) = 0 := fun v ↦ by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single σ a =>
      rw [← smul_single_one σ a, map_smul, map_smul, smul_eq_mul, map_mul evalOne, boundary_path,
        map_sub, map_smul]
      simp [aug, pointOf, evalOne_T]
  have hs : evalOne s = 0 := by
    have := congrArg (fun c ↦ evalOne (aug c)) (sub_eq_zero.1 ((Submodule.mem_bot _).1 hw))
    simpa [haug, aug, pointOf] using this
  rw [smul_eq_evalOne_smul hφ hA hγ h0 h1 hφγ s, hs, map_zero, zero_smul]

/-- `T - 1` is surjective on the first homology of the pair when it is so on that of the space. -/
theorem surjective_T_sub_one_smul_pair_one
    (hW : Function.Surjective fun z : (laurentTwist hφ).Homology (univ : Set X) 1 ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z) :
    Function.Surjective fun z : (laurentTwist hφ).PairHomology univ A 1 ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z := by
  have hd := fun m z ↦ (laurentTwist hφ).boundary_boundary (n := m) z
  intro y
  obtain ⟨x, hx⟩ := (exact_projection_connecting hd (T := twistedWithin ℚ[T;T⁻¹] (univ : Set X))
    (U := twistedWithin ℚ[T;T⁻¹] A) (S := fun _ ↦ ⊥) (fun _ ↦ bot_le)
    (fun _ ↦ twistedWithin_mono (subset_univ A)) 0 y).1 <|
    injective_relInclusion_zero hφ hA hγ h0 h1 hφγ <| (exact_connecting_inclusion hd
      (fun _ ↦ bot_le) (fun _ ↦ twistedWithin_mono (subset_univ A)) 0).apply_apply_eq_zero y
      |>.trans (map_zero _).symm
  obtain ⟨x', rfl⟩ := hW x
  exact ⟨relInclusion (fun _ ↦ le_rfl) (fun _ ↦ bot_le) 1 x', (map_smul _ _ _).symm.trans hx⟩

omit hA hγ h0 h1 hφγ in
/-- In higher degrees `T - 1` is surjective on the pair when it is so on both terms around it and
the homology of the space below is finitely generated. -/
theorem surjective_T_sub_one_smul_pair {k : ℕ}
    (hW : Function.Surjective fun z : (laurentTwist hφ).Homology (univ : Set X) (k + 1) ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z)
    (hAk : Function.Surjective fun z : (laurentTwist hφ).Homology A k ↦ (T 1 - 1 : ℚ[T;T⁻¹]) • z)
    (hWk : Function.Surjective fun z : (laurentTwist hφ).Homology (univ : Set X) k ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z)
    [Module.Finite ℚ[T;T⁻¹] ((laurentTwist hφ).Homology (univ : Set X) k)] :
    Function.Surjective fun z : (laurentTwist hφ).PairHomology univ A (k + 1) ↦
      (T 1 - 1 : ℚ[T;T⁻¹]) • z :=
  have hd := fun m z ↦ (laurentTwist hφ).boundary_boundary (n := m) z
  surjective_smul_of_exact
    (exact_projection_connecting hd (S := fun _ ↦ ⊥) (fun _ ↦ bot_le)
      (fun _ ↦ twistedWithin_mono (subset_univ A)) k)
    (exact_connecting_inclusion hd (fun _ ↦ bot_le)
      (fun _ ↦ twistedWithin_mono (subset_univ A)) k) hW hAk
    (OrzechProperty.injective_of_surjective_endomorphism
      (DistribSMul.toLinearMap ℚ[T;T⁻¹] ((laurentTwist hφ).Homology (univ : Set X) k)
        (T 1 - 1 : ℚ[T;T⁻¹])) hWk)

omit hγ h0 h1 hφγ in
/-- The pair has no homology in degree zero. -/
theorem subsingleton_pairHomology_zero [PathConnectedSpace X] :
    Subsingleton ((laurentTwist hφ).PairHomology univ A 0) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  suffices ∀ z : (laurentTwist hφ).PairHomology univ A 0,
    z = 0 from ⟨fun a b ↦ (this a).trans (this b).symm⟩
  intro z
  obtain ⟨z', rfl⟩ : ∃ z', relInclusion (d := (laurentTwist hφ).boundary) (S := fun _ ↦ ⊥)
      (S₂ := twistedWithin ℚ[T;T⁻¹] A) (fun _ ↦ le_rfl) (fun _ ↦ bot_le) 0 z' = z := by
    obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective z
    exact ⟨relClass _ _ _ 0 ⟨c, hc⟩, rfl⟩
  obtain ⟨r, rfl⟩ := exists_smul_point_eq hφ isPathConnected_univ (mem_univ x) z'
  rw [map_smul, relInclusion_relClass,
    (relClass_eq_zero).2 ⟨0, zero_mem _, by simpa using pointOf_mem_within hx⟩, smul_zero]

end EdgeTwist

end Canon

end
