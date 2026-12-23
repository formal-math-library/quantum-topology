import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# Singular chains with twisted coefficients

A twist of a space over a commutative ring gives every path a unit, multiplicatively around each
singular triangle; it is a local system of free modules of rank one, trivialised at each point.
The chains twisted by it are finite combinations of singular simplices, a simplex standing for
the generator at its first vertex, so that the face opposite that vertex picks up the unit of the
first edge. Pulled back to a simplex the twist is trivial, which carries the affine chains, their
subdivision and its chain homotopy over to twisted chains.
-/

noncomputable section

open Finsupp Filter Topology

namespace Canon

/-- A twist of a space over a commutative ring: a unit for each path, multiplicative around each
singular triangle. -/
structure EdgeTwist (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] where
  /-- The unit of a path. -/
  val : SingularSimplex X 1 → Rˣ
  /-- The units are multiplicative around a triangle. -/
  val_face_one : ∀ σ : SingularSimplex X 2, val (σ.face 1) = val (σ.face 2) * val (σ.face 0)

/-- Chains with twisted coefficients: combinations of singular simplices. -/
abbrev TwistedChains (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (n : ℕ) : Type :=
  SingularSimplex X n →₀ R

namespace EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]
  {n k m : ℕ} (θ : EdgeTwist X R)

/-- The twist pulled back along a continuous map. -/
def comap (θ : EdgeTwist Y R) (f : C(X, Y)) : EdgeTwist X R where
  val σ := θ.val (f.comp σ)
  val_face_one σ := θ.val_face_one (f.comp σ)

/-- The trivial twist. -/
protected def trivial (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] : EdgeTwist X R where
  val _ := 1
  val_face_one _ := (one_mul 1).symm

/-- The inverse twist, that of the dual local system. -/
protected def inv (θ : EdgeTwist X R) : EdgeTwist X R where
  val σ := (θ.val σ)⁻¹
  val_face_one σ := by rw [θ.val_face_one, mul_inv]

/-- The unit of the straight path between two points of a simplex. -/
def segment (σ : SingularSimplex X n) (p q : ClosedSimplex n) : Rˣ :=
  θ.val (σ.comp (affineSimplex ![p, q]))

/-- The units of straight paths multiply along a triangle. -/
lemma segment_trans (σ : SingularSimplex X n) (p q r : ClosedSimplex n) :
    θ.segment σ p r = θ.segment σ p q * θ.segment σ q r := by
  have h := θ.val_face_one (σ.comp (affineSimplex ![p, q, r]))
  have hf : ∀ i : Fin 3, SingularSimplex.face (σ.comp (affineSimplex ![p, q, r])) i =
      σ.comp (affineSimplex (![p, q, r] ∘ i.succAbove)) := fun i ↦ by
    rw [← affineSimplex_face]; rfl
  rw [hf, hf, hf] at h
  have h1 : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by ext i : 1; fin_cases i <;> rfl
  have h2 : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by ext i : 1; fin_cases i <;> rfl
  have h0 : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by ext i : 1; fin_cases i <;> rfl
  rwa [h1, h2, h0] at h

@[simp]
lemma segment_self (σ : SingularSimplex X n) (p : ClosedSimplex n) : θ.segment σ p p = 1 :=
  mul_eq_left.1 (θ.segment_trans σ p p p).symm

/-- Straight paths in an affine simplex of a simplex are straight in the simplex. -/
lemma segment_affine (σ : SingularSimplex X n) (v : Fin (k + 1) → ClosedSimplex n)
    (p q : ClosedSimplex k) :
    θ.segment (σ.comp (affineSimplex v)) p q =
      θ.segment σ (affineSimplex v p) (affineSimplex v q) := by
  refine congrArg θ.val (ContinuousMap.ext fun t ↦ congrArg σ ?_)
  rw [affineSimplex_affineSimplex]
  congr 2
  ext i : 1
  fin_cases i <;> rfl

/-- The trivialisation on a simplex: the unit of the straight path from its first vertex. -/
def height (σ : SingularSimplex X n) (p : ClosedSimplex n) : Rˣ :=
  θ.segment σ (simplexVertex 0) p

@[simp]
lemma height_zero (σ : SingularSimplex X n) : θ.height σ (simplexVertex 0) = 1 :=
  θ.segment_self σ _

/-- The trivialisation on an affine simplex of a simplex. -/
lemma height_affine (σ : SingularSimplex X n) (v : Fin (k + 1) → ClosedSimplex n)
    (p : ClosedSimplex k) :
    θ.height σ (v 0) * θ.height (σ.comp (affineSimplex v)) p =
      θ.height σ (affineSimplex v p) := by
  rw [height, height, height, segment_affine, affineSimplex_vertex, ← segment_trans]

/-- The twisted boundary. -/
def boundary (n : ℕ) : TwistedChains X R (n + 1) →ₗ[R] TwistedChains X R n :=
  linearCombination R fun σ ↦ ∑ i : Fin (n + 2),
    ((-1 : R) ^ (i : ℕ) * (θ.height σ (simplexVertex (i.succAbove 0)) : Rˣ)) • single (σ.face i) 1

/-- The twisted chain on a simplex of an affine chain in it. -/
def realize (σ : SingularSimplex X n) (k : ℕ) : AffineChains n k →ₗ[ℤ] TwistedChains X R k :=
  linearCombination ℤ fun v ↦ (θ.height σ (v 0) : R) • single (σ.comp (affineSimplex v)) 1

@[simp]
lemma realize_single (σ : SingularSimplex X n) (v : Fin (k + 1) → ClosedSimplex n) (a : ℤ) :
    θ.realize σ k (single v a) =
      a • (θ.height σ (v 0) : R) • single (σ.comp (affineSimplex v)) (1 : R) := by
  simp [realize]

/-- The realisation commutes with the boundaries. -/
lemma realize_boundary (σ : SingularSimplex X n) (c : AffineChains n (k + 1)) :
    θ.realize σ k (affineBoundary n k c) = θ.boundary k (θ.realize σ (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, realize_single, one_smul, map_smul]
    congr 1
    simp only [affineBoundary, boundary, linearCombination_single, one_smul, map_sum, map_zsmul,
      realize_single, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hface : SingularSimplex.face (σ.comp (affineSimplex v)) i =
        σ.comp (affineSimplex (v ∘ i.succAbove)) := by
      rw [← affineSimplex_face]; rfl
    rw [hface, ← Int.cast_smul_eq_zsmul R, smul_smul]
    congr 1
    have hh := θ.height_affine σ v (simplexVertex (i.succAbove 0))
    rw [affineSimplex_vertex] at hh
    rw [Function.comp_apply, ← hh, Units.val_mul]
    push_cast
    ring

/-- The identity simplex realises as the simplex itself. -/
lemma realize_idAffine (σ : SingularSimplex X n) :
    θ.realize σ n (idAffine n) = single σ (1 : R) := by
  rw [idAffine, realize_single, height_zero, Units.val_one, one_smul, one_smul]
  exact congrArg (single · (1 : R)) (ContinuousMap.ext fun t ↦
    congrArg σ (affineSimplex_simplexVertex t))

/-- The twisted boundary squares to zero. -/
lemma boundary_boundary (c : TwistedChains X R (n + 2)) :
    θ.boundary n (θ.boundary (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, ← θ.realize_idAffine σ, ← realize_boundary,
      ← realize_boundary, affineBoundary_boundary, map_zero, smul_zero]

/-- Realising in an affine simplex of a simplex. -/
lemma realize_mapAffine (σ : SingularSimplex X n) (v : Fin (m + 1) → ClosedSimplex n)
    (c : AffineChains m k) :
    θ.realize σ k (mapAffine v k c) =
      (θ.height σ (v 0) : R) • θ.realize (σ.comp (affineSimplex v)) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single u a =>
    rw [mapAffine_single, realize_single, realize_single, smul_comm ((θ.height σ (v 0) : R)) a,
      smul_smul]
    congr 2
    · rw [← Units.val_mul, height_affine, Function.comp_apply]
    · exact congrArg (single · (1 : R))
        (ContinuousMap.ext fun t ↦ congrArg σ (affineSimplex_affineSimplex v u t).symm)

/-- Barycentric subdivision of twisted chains. -/
def subdivide (k : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains X R k :=
  linearCombination R fun σ ↦ θ.realize σ k (subdivideAffine k k (idAffine k))

/-- The chain homotopy between the identity and subdivision of twisted chains. -/
def homotopy (k : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains X R (k + 1) :=
  linearCombination R fun σ ↦ θ.realize σ (k + 1) (subdivisionHomotopy k k (idAffine k))

/-- Subdivision of a realised affine chain. -/
lemma subdivide_realize (σ : SingularSimplex X n) (c : AffineChains n k) :
    θ.subdivide k (θ.realize σ k c) = θ.realize σ k (subdivideAffine n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, realize_single, one_smul, map_smul, subdivide, linearCombination_single]
    rw [← mapAffine_idAffine v, ← mapAffine_subdivide, realize_mapAffine]

/-- The chain homotopy of a realised affine chain. -/
lemma homotopy_realize (σ : SingularSimplex X n) (c : AffineChains n k) :
    θ.homotopy k (θ.realize σ k c) = θ.realize σ (k + 1) (subdivisionHomotopy n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, realize_single, one_smul, map_smul, homotopy, linearCombination_single]
    rw [← mapAffine_idAffine v, ← mapAffine_homotopy, realize_mapAffine]

/-- Subdivision is a chain map. -/
lemma boundary_subdivide (c : TwistedChains X R (k + 1)) :
    θ.boundary k (θ.subdivide (k + 1) c) = θ.subdivide k (θ.boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← θ.realize_idAffine σ, subdivide_realize, ← realize_boundary,
      affineBoundary_subdivide]

/-- The chain homotopy joins the identity to subdivision. -/
lemma boundary_homotopy (c : TwistedChains X R (k + 1)) :
    θ.boundary (k + 1) (θ.homotopy (k + 1) c) + θ.homotopy k (θ.boundary k c) =
      c - θ.subdivide (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_add, ← smul_sub, ← θ.realize_idAffine σ, subdivide_realize,
      homotopy_realize, ← realize_boundary, ← map_add, ← map_sub, affineBoundary_homotopy]

/-- A chain of zero-simplices is its own subdivision. -/
lemma subdivide_zero (c : TwistedChains X R 0) : θ.subdivide 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, ← θ.realize_idAffine σ, subdivide_realize,
      subdivideAffine, LinearMap.id_apply]

end EdgeTwist

/-- The twisted chains on simplices lying in a member of a family of sets. -/
def twistedSmall (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {ι : Type*}
    (U : ι → Set X) (k : ℕ) : Submodule R (TwistedChains X R k) :=
  supported R R {σ | ∃ i, Set.range σ ⊆ U i}

/-- The twisted chains lying in a set. -/
def twistedWithin (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Submodule R (TwistedChains X R k) :=
  supported R R {σ | Set.range σ ⊆ A}

namespace EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k : ℕ} (θ : EdgeTwist X R)

/-- Realised chains are supported on simplices in the given one. -/
lemma realize_mem (σ : SingularSimplex X n) {P : Set (SingularSimplex X k)}
    {c : AffineChains n k} (h : ∀ v ∈ c.support, σ.comp (affineSimplex v) ∈ P) :
    θ.realize σ k c ∈ supported R R P := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun v hv ↦ ?_
  rw [realize_single]
  exact zsmul_mem (Submodule.smul_mem _ _ (single_mem_supported R 1 (h v hv))) _

variable {ι : Type*} {U : ι → Set X}

/-- Subdivision keeps small chains small. -/
lemma subdivide_mem_small {c : TwistedChains X R k} (hc : c ∈ twistedSmall R U k) :
    θ.subdivide k c ∈ twistedSmall R U k := by
  rw [subdivide, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun σ hσ ↦ Submodule.smul_mem _ _ (θ.realize_mem σ fun v _ ↦ ?_)
  obtain ⟨i, hi⟩ := hc hσ
  exact ⟨i, (Set.range_comp_subset_range _ σ).trans hi⟩

/-- The chain homotopy keeps small chains small. -/
lemma homotopy_mem_small {c : TwistedChains X R k} (hc : c ∈ twistedSmall R U k) :
    θ.homotopy k c ∈ twistedSmall R U (k + 1) := by
  rw [homotopy, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun σ hσ ↦ Submodule.smul_mem _ _ (θ.realize_mem σ fun v _ ↦ ?_)
  obtain ⟨i, hi⟩ := hc hσ
  exact ⟨i, (Set.range_comp_subset_range _ σ).trans hi⟩

/-- The boundary keeps small chains small. -/
lemma boundary_mem_small {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedSmall R U (k + 1)) :
    θ.boundary k c ∈ twistedSmall R U k := by
  rw [boundary, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun σ hσ ↦ Submodule.smul_mem _ _ (sum_mem fun j _ ↦
    Submodule.smul_mem _ _ (single_mem_supported R 1 ?_))
  obtain ⟨i, hi⟩ := hc hσ
  exact ⟨i, (Set.range_comp_subset_range _ σ).trans hi⟩

/-- Enough subdivision makes small every chain lying in the union of the sets. -/
lemma eventually_iterate_subdivide_mem_of_within (hU : ∀ i, IsOpen (U i))
    {c : TwistedChains X R k} (hc : c ∈ twistedWithin R (⋃ i, U i) k) :
    ∀ᶠ r in atTop, (θ.subdivide k ^ r) c ∈ twistedSmall R U k := by
  have key : ∀ σ ∈ c.support, ∀ᶠ r in atTop,
      (θ.subdivide k ^ r) (single σ (c σ)) ∈ twistedSmall R U k := by
    intro σ hσ
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
      (isCompact_univ (X := ClosedSimplex k)) (fun i ↦ (hU i).preimage σ.continuous)
      fun t _ ↦ by simpa using hc hσ ⟨t, rfl⟩
    have hsmall : IsTupleSmall 1 (simplexVertex : Fin (k + 1) → ClosedSimplex k) := by
      intro i j
      refine (dist_pi_le_iff zero_le_one).2 fun a ↦ ?_
      simp only [simplexVertex, stdSimplex.vertex_coe, Pi.single_apply, Real.dist_eq]
      split_ifs <;> norm_num
    have hq : (k : ℝ) / (k + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlim : ∀ᶠ r : ℕ in atTop, ((k : ℝ) / (k + 1)) ^ r * 1 < δ := by
      simp only [mul_one]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).eventually (gt_mem_nhds hδ)
    filter_upwards [hlim] with r hr
    have hiter : (θ.subdivide k ^ r) (single σ 1) =
        θ.realize σ k ((subdivideAffine k k)^[r] (idAffine k)) := by
      clear hr
      induction r with
      | zero => simp [realize_idAffine]
      | succ r ih =>
        rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply', subdivide_realize]
    rw [← smul_single_one, map_smul, hiter]
    refine Submodule.smul_mem _ _ (θ.realize_mem σ fun u hu ↦ ?_)
    have hmem := iterate_subdivideAffine_mem_supported r k 1 _ hsmall
    rw [← idAffine] at hmem
    obtain ⟨i, hi⟩ := hball (u 0) (Set.mem_univ _)
    refine ⟨i, ?_⟩
    rintro _ ⟨t, rfl⟩
    refine hi (Metric.mem_ball.2 ?_)
    exact lt_of_le_of_lt (affineSimplex_mem_closedBall (fun a ↦ hmem hu a 0) t) hr
  filter_upwards [c.support.eventually_all.2 key] with r hr
  rw [← sum_single c, Finsupp.sum, map_sum]
  exact sum_mem hr

/-- Enough subdivision makes every chain small. -/
lemma eventually_iterate_subdivide_mem (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : TwistedChains X R k) :
    ∀ᶠ r in atTop, (θ.subdivide k ^ r) c ∈ twistedSmall R U k :=
  θ.eventually_iterate_subdivide_mem_of_within hU
    fun σ _ ↦ by rintro _ ⟨t, rfl⟩; exact Set.mem_iUnion.2 (hcover (σ t))

/-- Iterated subdivision commutes with the boundary. -/
lemma boundary_iterate_subdivide (r : ℕ) (c : TwistedChains X R (k + 1)) :
    θ.boundary k ((θ.subdivide (k + 1) ^ r) c) = (θ.subdivide k ^ r) (θ.boundary k c) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [pow_succ', Module.End.mul_apply, boundary_subdivide, ih]

/-- The chain homotopy between the identity and iterated subdivision. -/
def iterateHomotopy (k r : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains X R (k + 1) :=
  ∑ j ∈ Finset.range r, θ.homotopy k ∘ₗ θ.subdivide k ^ j

/-- The iterated homotopy joins the identity to iterated subdivision. -/
lemma boundary_iterateHomotopy (r : ℕ) (c : TwistedChains X R (k + 1)) :
    θ.boundary (k + 1) (θ.iterateHomotopy (k + 1) r c) + θ.iterateHomotopy k r (θ.boundary k c) =
      c - (θ.subdivide (k + 1) ^ r) c := by
  induction r with
  | zero => simp [iterateHomotopy]
  | succ r ih =>
    simp only [iterateHomotopy, LinearMap.sum_apply] at ih ⊢
    simp only [Finset.sum_range_succ, map_add, LinearMap.comp_apply, pow_succ',
      Module.End.mul_apply, ← boundary_iterate_subdivide] at ih ⊢
    rw [add_add_add_comm, ih, θ.boundary_homotopy]
    abel

/-- The iterated homotopy keeps small chains small. -/
lemma iterateHomotopy_mem_small (r : ℕ) {c : TwistedChains X R k} (hc : c ∈ twistedSmall R U k) :
    θ.iterateHomotopy k r c ∈ twistedSmall R U (k + 1) := by
  simp only [iterateHomotopy, LinearMap.sum_apply, LinearMap.comp_apply]
  refine sum_mem fun j _ ↦ θ.homotopy_mem_small ?_
  clear * - hc
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact θ.subdivide_mem_small ih

/-- A chain with small boundary becomes small after adding a boundary. So every cycle is
homologous to a small one, and a small cycle that bounds also bounds a small chain. -/
theorem exists_sub_boundary_mem_small (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : TwistedChains X R (k + 1)) (hc : θ.boundary k c ∈ twistedSmall R U k) :
    ∃ w, c - θ.boundary (k + 1) w ∈ twistedSmall R U (k + 1) := by
  obtain ⟨r, hr⟩ := (θ.eventually_iterate_subdivide_mem hU hcover c).exists
  refine ⟨θ.iterateHomotopy (k + 1) r c, ?_⟩
  have h := θ.boundary_iterateHomotopy r c
  rw [← eq_sub_iff_add_eq] at h
  rw [h, sub_sub, sub_sub_cancel]
  exact add_mem hr (θ.iterateHomotopy_mem_small r hc)

/-- The boundary keeps chains within a set. -/
lemma boundary_mem_within {A : Set X} {c : TwistedChains X R (k + 1)}
    (hc : c ∈ twistedWithin R A (k + 1)) : θ.boundary k c ∈ twistedWithin R A k := by
  have h : ∀ n, twistedWithin R A n = twistedSmall R (fun _ : Unit ↦ A) n := fun n ↦ by
    simp [twistedWithin, twistedSmall]
  rw [h] at hc ⊢
  exact θ.boundary_mem_small hc

end EdgeTwist

/-- Chains within a larger set. -/
lemma twistedWithin_mono {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {k : ℕ}
    {A B : Set X} (h : A ⊆ B) : twistedWithin R A k ≤ twistedWithin R B k :=
  supported_mono fun _ hσ ↦ hσ.trans h

end Canon
