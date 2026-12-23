import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex

/-!
# Consequences of the vanishing of twisted homology of a pair

A pair with no relative homology has an inclusion inducing bijections on homology; for the
trivial twist a pair with no relative homology in degrees zero and one has the same path
components. Above the degree of the relative cycle, duality by capping leaves no relative
homology at all.

## Main results

* `Canon.EdgeTwist.relInclusion_univ_bijective`
* `Canon.EdgeTwist.exists_joined_mem`
* `Canon.EdgeTwist.isPathConnected_of_pairHomology`
* `Canon.EdgeTwist.subsingleton_pairHomology_of_lt`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {Z : Type} [TopologicalSpace Z] {R : Type} [CommRing R] {A : Set Z}

namespace EdgeTwist

variable (θ : EdgeTwist Z R)

/-- If the pair has no homology, the homology of the subset is that of the space. -/
theorem relInclusion_univ_bijective (h : ∀ j, Subsingleton (θ.PairHomology univ A j)) (i : ℕ) :
    Function.Bijective (relInclusion (d := θ.boundary) (S := fun _ ↦ ⊥) (S₂ := fun _ ↦ ⊥)
      (T := twistedWithin R A) (T₂ := twistedWithin R (univ : Set Z))
      (fun _ ↦ twistedWithin_mono (subset_univ A)) (fun _ ↦ le_rfl) i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    have := h (i + 1)
    obtain ⟨b, rfl⟩ := (exact_connecting_inclusion (fun _ z ↦ θ.boundary_boundary z)
      (T := twistedWithin R (univ : Set Z)) (U := twistedWithin R A) (S := fun _ ↦ ⊥)
      (fun _ ↦ bot_le) (fun _ ↦ twistedWithin_mono (subset_univ A)) i a).1 ha
    rw [Subsingleton.elim b 0, map_zero]
  · intro a
    have := h i
    exact (exact_inclusion_projection (fun _ z ↦ θ.boundary_boundary z)
      (T := twistedWithin R (univ : Set Z)) (U := twistedWithin R A) (S := fun _ ↦ ⊥)
      (fun _ ↦ bot_le) (fun _ ↦ twistedWithin_mono (subset_univ A)) i a).1 (Subsingleton.elim _ _)

/-- A class of degree zero of a pair without homology lies in the subset up to a boundary. -/
lemma exists_sub_boundary_mem_of_subsingleton [Subsingleton (θ.PairHomology univ A 0)]
    (c : TwistedChains Z R 0) : ∃ w, c - θ.boundary 0 w ∈ twistedWithin R A 0 := by
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 (Subsingleton.elim
    (relClass θ.boundary (twistedWithin R univ) (twistedWithin R A) 0
      ⟨c, (twistedWithin_univ (R := R)).ge trivial⟩) 0)
  exact ⟨w, hw⟩

/-- The edges of a trivial twist do not change a set of points closed under paths. -/
lemma trivial_coboundary_indicator {V P : Set Z}
    (hP : ∀ σ : SingularSimplex Z 1, range σ ⊆ V →
      (σ (simplexVertex 0) ∈ P ↔ σ (simplexVertex 1) ∈ P)) :
    ∀ σ : SingularSimplex Z 1, range σ ⊆ V → (EdgeTwist.trivial Z R).coboundary 0
      (fun τ ↦ P.indicator (fun _ ↦ (1 : R)) (τ (simplexVertex 0))) σ = 0 := by
  classical
  intro σ hσ
  have hv : ∀ i : Fin 2, σ.face i (simplexVertex 0) = σ (simplexVertex (i.succAbove 0)) :=
    fun i ↦ congrArg σ (stdSimplex.map_vertex _ _)
  simp only [coboundary_apply, trivial_height, hv,
    Set.indicator_apply]
  simp [show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl, hP σ hσ]
  split_ifs <;> simp

/-- The ends of a path in a set are joined in it. -/
lemma joinedIn_vertices {σ : SingularSimplex Z 1} {V : Set Z} (hσ : range σ ⊆ V) :
    JoinedIn V (σ (simplexVertex 0)) (σ (simplexVertex 1)) := by
  have hI : IsPathConnected (univ : Set (ClosedSimplex 1)) := by
    rw [← pathConnectedSpace_iff_univ]
    infer_instance
  exact ((hI.joinedIn _ (mem_univ (simplexVertex 0)) _ (mem_univ (simplexVertex 1))).map
    σ.continuous).mono (by rwa [image_univ])

variable [Nontrivial R]

/-- If the pair has no homology in degree zero, every point is joined to the subset. -/
theorem exists_joined_mem [Subsingleton ((EdgeTwist.trivial Z R).PairHomology univ A 0)] (x : Z) :
    ∃ a ∈ A, Joined x a := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨w, hw⟩ := (EdgeTwist.trivial Z R).exists_sub_boundary_mem_of_subsingleton (A := A)
    (single (ContinuousMap.const _ x) 1)
  set φ : SingularSimplex Z 0 → R :=
    fun τ ↦ {y : Z | Joined x y}.indicator (fun _ ↦ (1 : R)) (τ (simplexVertex 0)) with hφ
  have hA : φ ∈ zeroWithin R A 0 := fun τ hτ ↦
    Set.indicator_of_notMem (s := {y : Z | Joined x y}) (hne _ (hτ ⟨_, rfl⟩)) _
  have hd : (EdgeTwist.trivial Z R).coboundary 0 φ = 0 := funext fun σ ↦
    trivial_coboundary_indicator (V := univ) (fun τ _ ↦
      have hj := (joinedIn_vertices (V := univ) (subset_univ (range τ))).joined
      ⟨fun h ↦ h.trans hj, fun h ↦ h.trans hj.symm⟩) σ (subset_univ _)
  have h := linearCombination_eq_zero_of_zeroWithin hA hw
  rw [map_sub, linearCombination_single, one_smul, linearCombination_boundary, hd] at h
  simp [hφ, Joined.refl] at h

/-- If the space is path connected and the pair has no homology in degrees zero and one, the
subset is path connected. -/
theorem isPathConnected_of_pairHomology [PathConnectedSpace Z]
    [Subsingleton ((EdgeTwist.trivial Z R).PairHomology univ A 0)]
    [Subsingleton ((EdgeTwist.trivial Z R).PairHomology univ A 1)] : IsPathConnected A := by
  classical
  obtain ⟨a, ha, -⟩ := exists_joined_mem (R := R) (A := A)
    (Classical.arbitrary (α := Z))
  refine ⟨a, ha, fun {b} hb ↦ ?_⟩
  by_contra hab
  let σ : SingularSimplex Z 1 := pathSimplex (PathConnectedSpace.somePath a b).toContinuousMap
  have hv : ∀ i : Fin 2, σ (simplexVertex i) = if i = 1 then b else a := fun i ↦ by
    fin_cases i <;> simp [σ, pathSimplex, simplexVertex]
  have hσ : σ.face 0 = ContinuousMap.const _ b ∧ σ.face 1 = ContinuousMap.const _ a := by
    constructor <;> refine ContinuousMap.ext fun t ↦ ?_ <;>
      rw [show t = simplexVertex 0 from Subsingleton.elim _ _]
    · exact (congrArg σ (stdSimplex.map_vertex _ _)).trans (hv 1)
    · exact (congrArg σ (stdSimplex.map_vertex _ _)).trans (hv 0)
  have hcyc : (EdgeTwist.trivial Z R).boundary 0 (single σ 1) ∈ twistedWithin R A 0 := by
    rw [boundary_single_one, trivial_height, Units.val_one, one_smul, hσ.1, hσ.2]
    exact sub_mem (single_mem_supported R _ (by rintro _ ⟨t, rfl⟩; exact hb))
      (single_mem_supported R _ (by rintro _ ⟨t, rfl⟩; exact ha))
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 (Subsingleton.elim
    (relClass (EdgeTwist.trivial Z R).boundary (twistedWithin R univ) (twistedWithin R A) 1
      ⟨single σ 1, (twistedWithin_univ (R := R)).ge trivial, hcyc⟩) 0)
  set φ : SingularSimplex Z 0 → R :=
    fun τ ↦ {y | JoinedIn A a y}.indicator (fun _ ↦ (1 : R)) (τ (simplexVertex 0)) with hφ
  have hd : (EdgeTwist.trivial Z R).coboundary 0 φ ∈ zeroWithin R A 1 :=
    trivial_coboundary_indicator (V := A) fun τ hτ ↦
      ⟨fun h ↦ h.trans (joinedIn_vertices hτ), fun h ↦ h.trans (joinedIn_vertices hτ).symm⟩
  have h := linearCombination_eq_zero_of_zeroWithin hd hw
  rw [map_sub, ← linearCombination_boundary, ← linearCombination_boundary,
    boundary_boundary, map_zero, sub_zero, boundary_single_one, trivial_height, Units.val_one,
    one_smul, hσ.1, hσ.2, map_sub, linearCombination_single, linearCombination_single] at h
  simp [hφ, hab, JoinedIn.refl ha] at h

end EdgeTwist

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {W B : Set X} {n j : ℕ}
  (θ : EdgeTwist W R) {μ : TwistedChains X R (n + 1)}

omit [T2Space X] [CompactSpace X] in
/-- A cap product has no part above the degree of the chain. -/
lemma degreePart_totalCap_of_lt {N : ℕ} (h : N < j) (Φ : AnySimplex W → R)
    (c : TwistedChains X R N) : degreePart j (θ.totalCap N Φ c) = 0 := by
  rw [totalCap_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ degreePart_inclDegree_of_ne (by omega) _

/-- Above the degree of the relative cycle an acyclic cone leaves no relative homology. -/
theorem subsingleton_pairHomology_of_lt (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn univ) (hj : n + 1 < j) :
    Subsingleton (θ.PairHomology univ (Subtype.val ⁻¹' B) j) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hzero : ∀ s, θ.coneSeq μ ((0, inclDegree (j + 1) z) : (AnySimplex W → R) × TotalChains W R)
      s = inclDegree (j + 1) z := fun s ↦ by simp [coneSeq]
  obtain ⟨d, -, -, hdS⟩ := hac (0, inclDegree (j + 1) z) ⟨zero_mem _, by simp, .of_forall fun s ↦ by
    rw [hzero, totalCap_zero, LinearMap.zero_apply, add_zero, offChains_univ,
      totalBoundary_inclDegree_succ]
    exact inclDegree_mem_within hz.2⟩
  obtain ⟨r, hr⟩ := hdS.exists
  rw [relClass_eq_zero]
  refine ⟨degreePart (j + 2) (θ.coneSeq μ d r), twistedWithin_univ (R := R).ge trivial, ?_⟩
  rw [offChains_univ] at hr
  have h := degreePart_mem_within (j := j + 1) hr
  rw [coneDefect, hzero, map_sub, map_sub, degreePart_inclDegree, degreePart_totalBoundary,
    degreePart_totalCap_of_lt θ (by omega), sub_zero] at h
  exact h

end EdgeTwist

end Canon
