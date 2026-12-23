import Canon.Lemmas.LatticeDynamics.TorusLocalGround
import Canon.Lemmas.LatticeDynamics.TorusToricCode
import Canon.Lemmas.Quantum.TopologicalOrder
import Canon.Quantum.CommutingProjectors.Sanity
import Canon.Quantum.PartialTrace.Sanity
import Canon.Quantum.TopologicalOrder.Sanity
import Canon.Quantum.TorusTopologicalOrder

/-!
# Tests for topological order on the torus

The balls and cubes have their expected sizes and wrap around; balls are symmetric, translation
invariant and increasing, and widening a cube gives a cube. Topological order is the two
axioms `IsTQO1` and `IsTQO2` on every cube. For one projector on each square of side two it is the
pair of conditions of Bravyi and Hastings, and their corollary on local ground states follows. The
product state model has it up to every length, a code with two states on the two by two torus up to
length one and not two, the model without terms at no positive length, and a cycle whose terms read
a field at one place only satisfies TQO-1 and fails TQO-2. A term counts near a cube when its region
lies there, so that smaller regions ask less: a model of qutrits is ordered for the squares of side
two on which its terms act, and not for balls about the sites. Along all sizes the product model
meets a bound linear in the size, and the model without terms meets none; the toric code, with a
degenerate ground space, meets one too.
-/

namespace Quantum.TorusTopologicalOrderTest

open scoped Kronecker ComplexOrder

section Shapes

variable {D L : ℕ} [NeZero L]

/-- A site lies in the ball of radius `s` about another when their distance is at most `s`. -/
theorem mem_torusBall_iff (u v : Fin D → ZMod L) (s : ℕ) :
    v ∈ torusBall u s ↔ torusDist u v ≤ s := by
  simp [torusBall]

/-- The centre is in every ball. -/
theorem self_mem_torusBall (u : Fin D → ZMod L) (s : ℕ) : u ∈ torusBall u s := by
  simp [torusBall, torusDist]

/-- The distance is symmetric, so are the balls. -/
theorem mem_torusBall_comm (u v : Fin D → ZMod L) (s : ℕ) :
    v ∈ torusBall u s ↔ u ∈ torusBall v s := by
  have : torusDist u v = torusDist v u := by
    unfold torusDist
    exact congrArg _ (funext fun i => by rw [← neg_sub (v i) (u i), ZMod.natAbs_valMinAbs_neg])
  rw [mem_torusBall_iff, mem_torusBall_iff, this]

/-- Translations carry balls to balls. -/
theorem image_add_torusBall (u w : Fin D → ZMod L) (s : ℕ) :
    (torusBall u s).image (· + w) = torusBall (u + w) s := by
  ext v
  simp only [Finset.mem_image, mem_torusBall_iff, torusDist]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    exact ⟨v - w, by simpa [sub_sub_eq_add_sub] using hv, by simp⟩

/-- The balls grow with the radius. -/
theorem torusBall_subset_of_le (u : Fin D → ZMod L) {s t : ℕ} (h : s ≤ t) :
    torusBall u s ⊆ torusBall u t := fun v hv =>
  (mem_torusBall_iff u v t).mpr (((mem_torusBall_iff u v s).mp hv).trans h)

/-- A ball that does not reach around the torus has `(2 s + 1) ^ D` sites. -/
theorem card_torusBall_of_le (u : Fin D → ZMod L) {s : ℕ} (h : 2 * s + 1 ≤ L) :
    (torusBall u s).card = (2 * s + 1) ^ D := by
  rw [LatticeDynamics.torusBall_eq_torusCube, torusCube, Finset.card_image_of_injective _ ?_,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  intro a b hab
  funext i
  have := congrArg ZMod.val (add_left_cancel (congrFun hab i))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  exact Fin.ext this

/-- The sites within distance `r` of a cube of side `ℓ ≥ 1` form the cube of side `ℓ + 2 r` about
it: for two-by-two interactions in the plane, the square that is two larger. -/
theorem biUnion_torusBall_torusCube (u : Fin D → ZMod L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : ℕ) :
    (torusCube u ℓ).biUnion (torusBall · r) =
      torusCube (fun i => u i - (r : ZMod L)) (ℓ + 2 * r) := by
  ext v
  simp only [Finset.mem_biUnion, LatticeDynamics.torusBall_eq_torusCube, torusCube,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, b, rfl⟩
    refine ⟨fun i => ⟨(a i : ℕ) + b i, by omega⟩, funext fun i => ?_⟩
    push_cast
    abel
  · rintro ⟨k, rfl⟩
    refine ⟨_, ⟨fun i => ⟨min (k i : ℕ) (ℓ - 1), by omega⟩, rfl⟩,
      fun i => ⟨(k i : ℕ) - min (k i : ℕ) (ℓ - 1), by omega⟩, funext fun i => ?_⟩
    have e : (k i : ℕ) = min (k i : ℕ) (ℓ - 1) + ((k i : ℕ) - min (k i : ℕ) (ℓ - 1)) := by omega
    conv_rhs => rw [e, Nat.cast_add]
    abel

omit [NeZero L] in
/-- The sites of a cube, coordinate by coordinate. -/
theorem mem_torusCube_iff {u v : Fin D → ZMod L} {ℓ : ℕ} :
    v ∈ torusCube u ℓ ↔ ∀ i, ∃ k < ℓ, v i = u i + (k : ZMod L) := by
  simp only [torusCube, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩ i
    exact ⟨k i, (k i).2, rfl⟩
  · intro h
    choose k hk hv using h
    exact ⟨fun i => ⟨k i, hk i⟩, funext fun i => (hv i).symm⟩

/-- The square of side two with a given corner lies in the ball of radius one about it. -/
theorem torusCube_two_subset_torusBall (v : Fin D → ZMod L) : torusCube v 2 ⊆ torusBall v 1 := by
  intro w hw
  rw [LatticeDynamics.torusBall_eq_torusCube, mem_torusCube_iff]
  intro i
  obtain ⟨k, hk, hw⟩ := mem_torusCube_iff.mp hw i
  exact ⟨k + 1, by omega, by rw [hw]; push_cast; ring⟩

/-- The balls of radius `0`, `1`, `2` on the `5 × 5` torus have `1`, `9` and `25` sites. -/
theorem card_torusBall :
    (torusBall (D := 2) (L := 5) 0 0).card = 1 ∧ (torusBall (D := 2) (L := 5) 0 1).card = 9 ∧
      (torusBall (D := 2) (L := 5) 0 2).card = 25 := by decide

/-- The ball of radius `1` wraps around the cycle of length `5`. -/
theorem torusBall_wrap :
    torusBall (D := 1) (L := 5) 0 1 = {![4], ![0], ![1]} := by decide

/-- On the `5 × 5` torus the cubes of side `0`, `2` and `5` have `0`, `4` and `25` sites. -/
theorem card_torusCube :
    (torusCube (D := 2) (L := 5) 0 0).card = 0 ∧ (torusCube (D := 2) (L := 5) 0 2).card = 4 ∧
      (torusCube (D := 2) (L := 5) 0 5).card = 25 := by decide

/-- The cube of side `3` with corner `3` wraps around the cycle of length `5`. -/
theorem torusCube_wrap :
    torusCube (D := 1) (L := 5) ![3] 3 = {![3], ![4], ![0]} := by decide

omit [NeZero L] in
/-- A cube of side one is its corner. -/
theorem torusCube_one (u : Fin D → ZMod L) : torusCube u 1 = {u} := by
  ext v
  simp [torusCube, eq_comm]

end Shapes

section Link

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- For the projection onto `G`, that every operator on `A` is a multiple of it after compression
is the error correction axiom `IsTQO1`. -/
theorem compression_iff_isTQO1 (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) :
    (∀ O, support O ⊆ (A : Set X) →
      ∃ c : ℂ, G.starProjection * O * G.starProjection = c • G.starProjection) ↔
      IsTQO1 G A := by
  constructor
  · intro h M
    obtain ⟨c, hc⟩ := h _ (SiteOperatorTest.support_localOpOn_subset A M)
    refine ⟨c, fun ψ hψ φ hφ => ?_⟩
    have := congrArg (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) =>
      inner ℂ ψ (T φ)) hc
    simpa [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hφ,
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hψ,
      inner_smul_right] using this
  · intro h O hO
    obtain ⟨M, rfl⟩ := (SiteOperatorTest.support_subset_iff O A).mp hO
    obtain ⟨z, hz⟩ := h M
    refine ⟨z, ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_⟩
    have := hz _ (G.starProjection_apply_mem w) _ (G.starProjection_apply_mem v)
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (G.starProjection_apply_mem v)] at this
    simpa [mul_apply_eq_comp, inner_smul_right] using this

/-- A matrix on `A` annihilates the partial trace of a projection exactly when the operator on `A`
annihilates the range of the projection. -/
theorem mul_partialTraceOut_eq_zero_iff (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
    (A : Finset X) (M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ) :
    M * partialTraceOut A G.starProjection = 0 ↔ ∀ ψ ∈ G, localOpOn A M ψ = 0 := by
  obtain ⟨P, hP⟩ : ∃ P, G.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) P :=
    ⟨_, ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _).symm⟩
  have hPP : P * P.conjTranspose = P := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x, L x))
    rw [← Matrix.star_eq_conjTranspose, map_mul, map_star, ← hP]
    rw [(isStarProjection_starProjection (U := G)).isSelfAdjoint.star_eq,
      (isStarProjection_starProjection (U := G)).isIdempotentElem.eq]
  let e := Equiv.piEquivPiSubtypeProd (· ∈ A) L
  let B : Matrix (∀ i : A, L i) ((∀ i : {x // x ∉ A}, L i) × ∀ x, L x) ℂ :=
    Matrix.of fun a zw => P (e.symm (a, zw.1)) zw.2
  have hρ : partialTraceOut A G.starProjection = B * B.conjTranspose := by
    ext a b
    rw [hP, PartialTraceTest.partialTraceOut_apply]
    conv_lhs => enter [2, z]; rw [← hPP]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, B, e]
  rw [hρ, Matrix.mul_self_mul_conjTranspose_eq_zero]
  have hentry : ∀ a z w, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (localOpOn A M * G.starProjection) (e.symm (a, z)) w = (M * B) a (z, w) := by
    intro a z w
    rw [map_mul, hP, StarAlgEquiv.symm_apply_apply, localOpOn, StarAlgEquiv.symm_apply_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [B, e, Equiv.piEquivPiSubtypeProd]
      intro i hi hne
      exact absurd (by simp [hi]) hne
    · intro z' _ hne
      rw [Matrix.of_apply, if_neg, zero_mul]
      intro h
      refine hne (funext fun i => ?_)
      simpa [e, Equiv.piEquivPiSubtypeProd, i.2] using (h i i.2).symm
    · simp
  have h0 : localOpOn A M * G.starProjection = 0 ↔ M * B = 0 := by
    constructor
    · intro h
      ext a zw
      rw [← hentry a zw.1 zw.2, h]
      simp
    · intro h
      apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x, L x)).symm
      ext y w
      have := hentry (e y).1 (e y).2 w
      simp only [Prod.mk.eta, e.symm_apply_apply] at this
      rw [this, h, map_zero]
      rfl
  rw [← h0]
  constructor
  · intro h ψ hψ
    have := congrArg (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) =>
      T ψ) h
    simpa [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hψ] using this
  · exact fun h => ContinuousLinearMap.ext fun v => by
      simpa [mul_apply_eq_comp] using h _ (G.starProjection_apply_mem v)

/-- For the projections onto two subspaces, equality of the kernels of the partial traces is the
homogeneity axiom `IsTQO2`. -/
theorem ker_eq_iff_isTQO2 (G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) :
    LinearMap.ker (Matrix.toLin' (partialTraceOut A G.starProjection)) =
        LinearMap.ker (Matrix.toLin' (partialTraceOut A G'.starProjection)) ↔
      IsTQO2 G G' A := by
  set ρ := partialTraceOut A G.starProjection with hρ
  set ρ' := partialTraceOut A G'.starProjection with hρ'
  have herm : ∀ H : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)),
      (partialTraceOut A H.starProjection).conjTranspose =
        partialTraceOut A H.starProjection := fun H => by
    obtain ⟨P, hP⟩ : ∃ P, H.starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) P :=
      ⟨_, ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _).symm⟩
    have h : star P = P :=
      EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x, L x)) <| by
      rw [map_star, ← hP, (isStarProjection_starProjection (U := H)).isSelfAdjoint.star_eq]
    ext a b
    rw [Matrix.conjTranspose_apply, hP, PartialTraceTest.partialTraceOut_apply,
      PartialTraceTest.partialTraceOut_apply, star_sum]
    exact Finset.sum_congr rfl fun z _ => by
      conv_rhs => rw [← h]
      rfl
  have row : ∀ (σ : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ), σ.conjTranspose = σ → ∀ v,
      Matrix.vecMul (star v) σ = 0 ↔ Matrix.mulVec σ v = 0 := fun σ hσ v => by
    conv_lhs => rw [← hσ, ← Matrix.star_mulVec]
    exact star_eq_zero
  have mz : ∀ (σ M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ),
      M * σ = 0 ↔ ∀ a, Matrix.vecMul (M a) σ = 0 := fun σ M =>
    ⟨fun h a => funext fun b => congrFun (congrFun h a) b,
      fun h => Matrix.ext fun a b => congrFun (h a) b⟩
  constructor
  · intro h M
    rw [← mul_partialTraceOut_eq_zero_iff, ← mul_partialTraceOut_eq_zero_iff, ← hρ, ← hρ', mz, mz]
    refine forall_congr' fun a => ?_
    rw [← star_star (M a), row ρ (herm G), row ρ' (herm G'), ← Matrix.toLin'_apply,
      ← Matrix.toLin'_apply, ← LinearMap.mem_ker, ← LinearMap.mem_ker, h]
  · intro h
    ext v
    have := h (Matrix.of fun _ => star v)
    rw [← mul_partialTraceOut_eq_zero_iff, ← mul_partialTraceOut_eq_zero_iff, ← hρ, ← hρ', mz,
      mz] at this
    rcases isEmpty_or_nonempty (∀ i : A, L i) with hE | ⟨⟨a⟩⟩
    · simp [Subsingleton.elim v 0]
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, ← row ρ (herm G), ← row ρ' (herm G')]
    exact ⟨fun hv => this.mp (fun _ => hv) a, fun hv => this.mpr (fun _ => hv) a⟩

end Link

section Support

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {ι : Type*}

/-- The homogeneity axiom passes to every subspace between the two. -/
theorem isTQO2_of_le {G G' H : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} {A : Finset X}
    (h : IsTQO2 G H A) (h₁ : G ≤ G') (h₂ : G' ≤ H) : IsTQO2 G G' A := fun M =>
  ⟨fun hM ψ hψ => (h M).mp hM ψ (h₂ hψ), fun hM ψ hψ => hM ψ (h₁ hψ)⟩

/-- For two subspaces, one in the other, the homogeneity axiom says that an operator on `A` that
annihilates the smaller one annihilates the larger one. -/
theorem isTQO2_iff_mul_eq_zero {G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))} (h : G ≤ G')
    (A : Finset X) :
    IsTQO2 G G' A ↔ ∀ O, support O ⊆ (A : Set X) →
      O * G.starProjection = 0 → O * G'.starProjection = 0 := by
  have key : ∀ (H : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x)))
      (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)),
      O * H.starProjection = 0 ↔ ∀ ψ ∈ H, O ψ = 0 := fun H O =>
    ⟨fun h0 ψ hψ => by
      simpa [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hψ] using
        congrArg (fun T : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x) => T ψ) h0,
      fun h0 => ContinuousLinearMap.ext fun v => h0 _ (H.starProjection_apply_mem v)⟩
  simp only [key]
  constructor
  · intro h2 O hO
    obtain ⟨M, rfl⟩ := (SiteOperatorTest.support_subset_iff O A).mp hO
    exact (h2 M).mp
  · exact fun h2 M => ⟨h2 _ (SiteOperatorTest.support_localOpOn_subset A M),
      fun hM ψ hψ => hM ψ (h hψ)⟩

/-- Projectors that read the configuration on their regions, and forbid what breaks a condition
there, are commuting local projectors. -/
theorem isCommutingLocalProjectors_diagonal (R : ι → Finset X) (c : ι → (∀ x, L x) → Prop)
    [∀ i, DecidablePred (c i)]
    (hc : ∀ i y y', (∀ x ∈ R i, y x = y' x) → (c i y ↔ c i y')) :
    IsCommutingLocalProjectors R fun i => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y => if c i y then (0 : ℂ) else 1) := by
  refine ⟨fun i => IsStarProjection.map ⟨?_, ?_⟩ _, fun i => ?_, fun i j => Commute.map ?_ _⟩
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun y => by split_ifs <;> simp)
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun y => by simp [apply_ite])
  · refine (SiteOperatorTest.support_subset_iff _ _).mpr
      ((SiteOperatorTest.exists_eq_localOpOn_iff _ _).mpr ⟨fun a b hab => ?_, ?_⟩)
    · have : a ≠ b := fun h => hab fun i _ => h ▸ rfl
      simp [Matrix.diagonal_apply_ne _ this]
    · intro a b a' b' ha hb hab hab'
      have e : a = b ↔ a' = b' := by
        simp only [funext_iff]
        refine forall_congr' fun x => ?_
        by_cases hx : x ∈ R i
        · rw [ha x hx, hb x hx]
        · exact iff_of_true (hab x hx) (hab' x hx)
      simp [Matrix.diagonal_apply, e, hc i a a' ha]
  · rw [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun y => mul_comm _ _)

/-- Such a projector annihilates the vectors whose configurations satisfy the condition. -/
theorem diagonal_apply_eq_zero_iff (c : (∀ x, L x) → Prop) [DecidablePred c]
    (v : EuclideanSpace ℂ (∀ x, L x)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun y => if c y then (0 : ℂ) else 1) v = 0 ↔
      ∀ y, v.ofLp y ≠ 0 → c y := by
  simp only [PiLp.ext_iff, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.zero_apply]
  refine forall_congr' fun y => ?_
  by_cases h : c y <;> simp [h]

end Support

section Models

variable {D L d : ℕ} [NeZero L] {r : ℕ} {R : (Fin D → ZMod L) → Finset (Fin D → ZMod L)}

/-- Topological order up to a length: the two axioms of `TopologicalOrder` on every cube, the second
one for the terms whose regions lie within distance `r` of the cube. -/
theorem isTopologicallyOrdered_iff (Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
    (Lstar : ℝ) :
    IsTopologicallyOrdered r Q Lstar R ↔
      IsCommutingLocalProjectors R Q ∧ localGroundSpace R Q Finset.univ ≠ ⊥ ∧
      ∀ (u : Fin D → ZMod L) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ Lstar →
      IsTQO1 (localGroundSpace R Q Finset.univ) (torusCube u ℓ) ∧
        IsTQO2 (localGroundSpace R Q Finset.univ)
          (localGroundSpace R Q ((torusCube u ℓ).biUnion (torusBall · r))) (torusCube u ℓ) := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun u => forall_congr' fun ℓ => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  exact and_congr (compression_iff_isTQO1 _ _) (ker_eq_iff_isTQO2 _ _ _)

/-- Topological order up to a length gives it up to every smaller length. -/
theorem isTopologicallyOrdered_mono {Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    {a b : ℝ} (h : IsTopologicallyOrdered r Q b R) (hab : a ≤ b) :
    IsTopologicallyOrdered r Q a R :=
  ⟨h.1, h.2.1, fun u ℓ h1 hℓ => h.2.2 u ℓ h1 (hℓ.trans hab)⟩

/-- Only the integer part of the length counts. -/
theorem isTopologicallyOrdered_iff_floor (Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
    {Lstar : ℝ} (h : 0 ≤ Lstar) :
    IsTopologicallyOrdered r Q Lstar R ↔ IsTopologicallyOrdered r Q ⌊Lstar⌋₊ R :=
  ⟨fun hT => isTopologicallyOrdered_mono hT (Nat.floor_le h),
    fun hT => ⟨hT.1, hT.2.1, fun u ℓ h1 hℓ =>
      hT.2.2 u ℓ h1 (by exact_mod_cast Nat.le_floor hℓ)⟩⟩

/-- Smaller regions ask less: more terms then count as near a cube, and the states that they all
annihilate lie between the ground states and those of the larger regions. -/
theorem isTopologicallyOrdered_of_regions {Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    {Lstar : ℝ} (h : IsTopologicallyOrdered r Q Lstar R)
    {R' : (Fin D → ZMod L) → Finset (Fin D → ZMod L)} (hR : ∀ v, R' v ⊆ R v)
    (hQ : ∀ v, support (Q v) ⊆ (R' v : Set (Fin D → ZMod L))) :
    IsTopologicallyOrdered r Q Lstar R' := by
  have hU : localGroundSpace R' Q Finset.univ = localGroundSpace R Q Finset.univ := by
    simp [localGroundSpace]
  rw [isTopologicallyOrdered_iff] at h ⊢
  rw [hU]
  exact ⟨⟨h.1.isStarProjection, hQ, h.1.commute⟩, h.2.1, fun u ℓ h1 hℓ =>
    ⟨(h.2.2 u ℓ h1 hℓ).1, isTQO2_of_le (h.2.2 u ℓ h1 hℓ).2
      (hU ▸ biInf_mono fun v _ => Finset.subset_univ _)
      (biInf_mono fun v hv => (hR v).trans hv)⟩⟩

/-- **The conditions of Bravyi and Hastings.** For commuting projectors, one on each square of side
two, topological order asks that `P ≠ 0` and, for every square `A` of side `ℓ ≤ Lstar` and every
operator `O` on `A`, that `P O P` is a multiple of `P` and that `O P = 0` implies `O P_B = 0`. Here
`P` and `P_B` are the products of `1 - Q` over all squares and over those inside the square `B` of
side `ℓ + 2` about `A`. -/
theorem isTopologicallyOrdered_squares_iff {Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    (hQ : IsCommutingLocalProjectors (torusCube · 2) Q) (Lstar : ℝ) :
    let P (S : Finset (Fin D → ZMod L)) :=
      (Finset.univ.filter fun v => torusCube v 2 ⊆ S).noncommProd (fun v => 1 - Q v)
        fun i _ j _ _ =>
          (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hQ.commute i j))
    IsTopologicallyOrdered 1 Q Lstar (torusCube · 2) ↔ P Finset.univ ≠ 0 ∧
      ∀ (u : Fin D → ZMod L) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ Lstar →
        ∀ O, support O ⊆ (torusCube u ℓ : Set (Fin D → ZMod L)) →
          (∃ c : ℂ, P Finset.univ * O * P Finset.univ = c • P Finset.univ) ∧
            (O * P Finset.univ = 0 → O * P (torusCube (fun i => u i - 1) (ℓ + 2)) = 0) := by
  intro P
  have hP : ∀ S, P S = (localGroundSpace (torusCube · 2) Q S).starProjection := fun S =>
    (CommutingProjectorsTest.starProjection_localGroundSpace hQ S).symm
  have hle : ∀ S, localGroundSpace (torusCube · 2) Q Finset.univ ≤
      localGroundSpace (torusCube · 2) Q S := fun S => biInf_mono fun v _ => Finset.subset_univ _
  have h0 : P Finset.univ ≠ 0 ↔ localGroundSpace (torusCube · 2) Q Finset.univ ≠ ⊥ := by
    rw [hP]
    refine not_congr ⟨fun h => (Submodule.eq_bot_iff _).mpr fun v hv => ?_, fun h => ?_⟩
    · rw [← Submodule.starProjection_eq_self_iff.mpr hv, h, zero_apply]
    · exact ContinuousLinearMap.ext fun v => (Submodule.mem_bot ℂ).mp
        (h ▸ Submodule.starProjection_apply_mem _ v)
  rw [isTopologicallyOrdered_iff, and_iff_right hQ, h0]
  refine and_congr_right fun _ => forall₂_congr fun u ℓ => imp_congr_right fun hℓ =>
    imp_congr_right fun _ => ?_
  rw [biUnion_torusBall_torusCube u hℓ 1, ← compression_iff_isTQO1, Nat.cast_one, mul_one,
    isTQO2_iff_mul_eq_zero (hle _), hP, hP]
  exact ⟨fun h O hO => ⟨h.1 O hO, h.2 O hO⟩, fun h => ⟨fun O hO => (h O hO).1,
    fun O hO => (h O hO).2⟩⟩

/-- **The corollary of Bravyi and Hastings.** For terms in regions inside the balls of radius `r`,
an operator on a ball is a scalar on the states that the terms around the ball annihilate, once the
cube that the terms touching the ball fill is within the length. -/
theorem exists_inner_eq_mul_of_isTopologicallyOrdered {Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    {Lstar : ℝ} (hT : IsTopologicallyOrdered r Q Lstar R) (hR : ∀ v, R v ⊆ torusBall v r) {s : ℕ}
    (hs : ((2 * (s + 2 * r) + 1 : ℕ) : ℝ) ≤ Lstar) (u : Fin D → ZMod L)
    {O : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    (hO : support O ⊆ (torusBall u s : Set (Fin D → ZMod L))) :
    ∃ c : ℂ, ∀ ψ ∈ localGroundSpace R Q (torusBall u (s + 5 * r)),
      ∀ φ ∈ localGroundSpace R Q (torusBall u (s + 5 * r)),
        inner ℂ ψ (O φ) = c * inner ℂ ψ φ := by
  obtain ⟨c, hc⟩ := LatticeDynamics.exists_compression_of_isTopologicallyOrdered hR hT hs u
    (LatticeDynamics.mem_operatorNet_iff_support_subset.mpr hO)
  obtain ⟨hp, hfix⟩ :=
    CommutingProjectorsTest.isStarProjection_noncommProd hT.1 (torusBall u (s + 4 * r))
  set p := LatticeDynamics.groundProjection Q hT.1.commute (torusBall u (s + 4 * r))
  have hfix' : ∀ v ∈ localGroundSpace R Q (torusBall u (s + 5 * r)), p v = v := by
    intro v hv
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hv
    refine (hfix v).mpr fun i hi => hv i fun w hw => ?_
    replace hw := hR i hw
    rw [mem_torusBall_iff] at hi hw ⊢
    exact ((LatticeDynamics.torusGeometry D L).dist_triangle u w i).trans
      (by simpa only [LatticeDynamics.torusGeometry] using (by omega))
  refine ⟨c, fun ψ hψ φ hφ => ?_⟩
  have h1 := congrArg (fun T : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) => inner ℂ ψ (T φ)) hc
  simp only [mul_apply_eq_comp, smul_apply, hfix' φ hφ, inner_smul_right] at h1
  have h2 : inner ℂ (p ψ) (O φ) = inner ℂ ψ (p (O φ)) := hp.isSelfAdjoint.isSymmetric ψ (O φ)
  rw [← h1, ← h2, hfix' ψ hψ]

/-- The product state model has topological order up to every length, for every radius. -/
theorem isTopologicallyOrdered_product (z : (Fin D → ZMod L) → Fin d) (Lstar : ℝ) :
    IsTopologicallyOrdered r (CommutingProjectorsTest.siteTerm z) Lstar (torusBall · r) := by
  have hQ := CommutingProjectorsTest.isCommutingLocalProjectors_siteTerm z (torusBall · r)
    fun x => self_mem_torusBall x r
  have hz : ∀ S, EuclideanSpace.single z (1 : ℂ) ∈
      localGroundSpace (torusBall · r) (CommutingProjectorsTest.siteTerm z) S := fun S => by
    rw [CommutingProjectorsTest.mem_localGroundSpace_siteTerm]
    intro y hy x _
    by_contra hne
    exact hy (by simp [show y ≠ z from fun e => hne (congrFun e x)])
  refine (isTopologicallyOrdered_iff _ _).mpr
    ⟨hQ, (Submodule.ne_bot_iff _).mpr ⟨_, hz _, by simp⟩, fun u ℓ _ _ => ?_⟩
  have hG : ∀ ψ ∈ localGroundSpace (torusBall · r) (CommutingProjectorsTest.siteTerm z) Finset.univ,
      ∀ w, w ≠ z → ψ.ofLp w = 0 := fun ψ hψ w hw => by
    rw [CommutingProjectorsTest.mem_localGroundSpace_siteTerm] at hψ
    by_contra h
    exact hw (funext fun x => hψ w h x (Finset.subset_univ _))
  refine ⟨isTQO1_of_single z _ hG _, isTQO2_of_single z _ _ _ hG (hz _) ?_ (hz _)⟩
  intro ψ hψ w hw
  obtain ⟨i, hi, hne⟩ := hw
  rw [CommutingProjectorsTest.mem_localGroundSpace_siteTerm] at hψ
  by_contra h
  exact hne (hψ w h i (Finset.subset_biUnion_of_mem (torusBall · r) hi))

/-- A negative length admits no cube, so only the model is asked to be one of commuting projectors
with zero ground energy. -/
theorem isTopologicallyOrdered_of_neg (Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
    (Lstar : ℝ) (h : Lstar < 0) (hQ : IsCommutingLocalProjectors (torusBall · r) Q)
    (hne : localGroundSpace (torusBall · r) Q Finset.univ ≠ ⊥) :
    IsTopologicallyOrdered r Q Lstar (torusBall · r) := ⟨hQ, hne, fun u ℓ _ hℓ =>
  absurd hℓ (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)])⟩

/-- Below length one no cube is tested. -/
theorem isTopologicallyOrdered_of_lt_one (Q : (Fin D → ZMod L) →
    EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
    (Lstar : ℝ) (h : Lstar < 1) (hQ : IsCommutingLocalProjectors (torusBall · r) Q)
    (hne : localGroundSpace (torusBall · r) Q Finset.univ ≠ ⊥) :
    IsTopologicallyOrdered r Q Lstar (torusBall · r) := ⟨hQ, hne, fun u ℓ h1 hℓ =>
  absurd hℓ (by linarith [(Nat.one_le_cast.mpr h1 : (1 : ℝ) ≤ ℓ)])⟩

/-- A frustrated family, every term the identity, has no zero vector: it has topological order up
to no length at all. -/
theorem not_isTopologicallyOrdered_frustrated (Lstar : ℝ) :
    ¬ IsTopologicallyOrdered r (fun _ : Fin D → ZMod L =>
      (1 : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))) Lstar (torusBall · r) := fun h =>
  h.2.1 ((Submodule.eq_bot_iff _).mpr fun v hv => by
    simp only [localGroundSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    simpa using hv 0 (Finset.subset_univ _))

/-- Product terms with the eigenvalue two have a zero vector but are no projectors, so they do
not have topological order up to any length. -/
theorem not_isTopologicallyOrdered_double (Lstar : ℝ) :
    ¬ IsTopologicallyOrdered r (fun u : Fin 1 → ZMod 3 => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 3) → Fin 2 => if y u = 0 then (0 : ℂ) else 2))
      Lstar (torusBall · r) := fun h => by
  have h1 := (h.1.isStarProjection 0).isIdempotentElem
  have h2 := congrArg (fun T => (T (EuclideanSpace.single
    (fun _ => (1 : Fin 2)) (1 : ℂ))).ofLp (fun _ => 1)) h1.eq
  simp [mul_apply_eq_comp, Matrix.mulVec_diagonal] at h2

/-- Without terms a qudit with two states at one site is seen: there is no topological order at a
length of one or more. -/
theorem not_isTopologicallyOrdered_zero (hd : 2 ≤ d) (Lstar : ℝ) (h1 : 1 ≤ Lstar) :
    ¬ IsTopologicallyOrdered r (0 : (Fin D → ZMod L) →
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) Lstar (torusBall · r) := by
  rw [isTopologicallyOrdered_iff]
  intro h
  have h' := (h.2.2 0 1 le_rfl (by simpa using h1)).1
  rw [torusCube_one] at h'
  refine not_isTQO1_of_single_mem _ _ 0 (by simp) (fun _ => (⟨0, by omega⟩ : Fin d))
    (fun _ => ⟨1, by omega⟩) (by simp) ?_ ?_ h' <;>
  simp [localGroundSpace]

/-- The classical Ising model in the plane, whose neighbours have to agree, has two ground states
that one site tells apart: TQO-1 fails, and there is no topological order at length one. -/
theorem not_isTopologicallyOrdered_ising :
    ¬ IsTopologicallyOrdered 1 (fun u : Fin 2 → ZMod L => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 2 → ZMod L) → Fin 2 =>
        if ∀ i, y (u + Pi.single i 1) = y u then (0 : ℂ) else 1)) 1 (torusBall · 1) := by
  rw [isTopologicallyOrdered_iff]
  intro h
  have h' := (h.2.2 0 1 le_rfl (by simp)).1
  rw [torusCube_one] at h'
  refine not_isTQO1_of_single_mem _ _ 0 (by simp) (fun _ => (0 : Fin 2)) (fun _ => 1) (by simp)
    ?_ ?_ h' <;>
  · simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff]
    intro u _ y hy i
    have e := of_not_not fun e => hy (by simpa using e)
    rw [e]

/-- Let the term at `u` forbid what breaks the condition `c u`, which reads the configuration on
`R u`, and let `z` be the only configuration that meets all conditions. There is topological order
up to a length when near every cube up to that length the conditions make a configuration agree with
`z` on the cube. -/
theorem isTopologicallyOrdered_of_unique
    {c : (Fin D → ZMod L) → ((Fin D → ZMod L) → Fin d) → Prop} [∀ u, DecidablePred (c u)]
    (hc : ∀ u y y', (∀ x ∈ R u, y x = y' x) → (c u y ↔ c u y'))
    {z : (Fin D → ZMod L) → Fin d} (hz : ∀ u, c u z) (hu : ∀ y, (∀ u, c u y) → y = z) {Lstar : ℝ}
    (h : ∀ (u : Fin D → ZMod L) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) ≤ Lstar → ∀ y,
      (∀ v, R v ⊆ (torusCube u ℓ).biUnion (torusBall · r) → c v y) →
      ∀ x ∈ torusCube u ℓ, y x = z x) :
    IsTopologicallyOrdered r (fun u => Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal
      fun y : (Fin D → ZMod L) → Fin d => if c u y then (0 : ℂ) else 1)) Lstar R := by
  have mem : ∀ S v, v ∈ localGroundSpace R (fun u => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin D → ZMod L) → Fin d => if c u y then (0 : ℂ) else 1)) S ↔
      ∀ y, v.ofLp y ≠ 0 → ∀ u, R u ⊆ S → c u y := fun S v => by
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff]
    exact ⟨fun h y hy u hu => h u hu y hy, fun h u hu y hy => h y hy u hu⟩
  have hs : ∀ S, EuclideanSpace.single z (1 : ℂ) ∈ localGroundSpace R (fun u =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun y : (Fin D → ZMod L) → Fin d =>
        if c u y then (0 : ℂ) else 1)) S := fun S => (mem S _).mpr fun y hy u _ => by
    have e : y = z := by
      by_contra e
      simp [e] at hy
    exact e ▸ hz u
  have hG : ∀ ψ ∈ localGroundSpace R (fun u => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin D → ZMod L) → Fin d => if c u y then (0 : ℂ) else 1))
      Finset.univ, ∀ w, w ≠ z → ψ.ofLp w = 0 := fun ψ hψ w hw => by
    by_contra h0
    exact hw (hu w fun u => (mem _ _).mp hψ w h0 u (Finset.subset_univ _))
  refine (isTopologicallyOrdered_iff _ _).mpr ⟨isCommutingLocalProjectors_diagonal R c hc,
    (Submodule.ne_bot_iff _).mpr ⟨_, hs _, by simp⟩, fun u ℓ h1 hℓ =>
      ⟨isTQO1_of_single z _ hG _, isTQO2_of_single z _ _ _ hG (hs _) ?_ (hs _)⟩⟩
  rintro ψ hψ w ⟨i, hi, hne⟩
  by_contra h0
  exact hne (h u ℓ h1 hℓ w ((mem _ _).mp hψ w h0) i hi)

/-- Five qubits on a cycle, each term forbidding the state `1` at the site after its own, which is
its region. The terms near a site fix its state: topological order up to length one. -/
theorem isTopologicallyOrdered_next :
    IsTopologicallyOrdered 1 (fun u : Fin 1 → ZMod 5 => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 5) → Fin 2 => if y (u + 1) = 0 then (0 : ℂ) else 1))
      1 fun u => {u + 1} := by
  refine isTopologicallyOrdered_of_unique (z := 0)
    (c := fun u y => y (u + 1) = 0) (fun u y y' h => by simp [h]) (fun _ => rfl)
    (fun y hy => funext fun x => by simpa using hy (x - 1)) fun u ℓ _ _ y hy x hx => ?_
  simpa using hy (x - 1) (by
    simpa using ⟨x, hx, self_mem_torusBall x 1⟩)

/-- If the same terms have the balls of radius one as their regions, the only one whose ball lies
within distance one of the site `0` reads the site `1`. The state `1` at the site `0` passes it, and
TQO-2 fails. -/
theorem not_isTopologicallyOrdered_next :
    ¬ IsTopologicallyOrdered 1 (fun u : Fin 1 → ZMod 5 => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 5) → Fin 2 => if y (u + 1) = 0 then (0 : ℂ) else 1))
      1 (torusBall · 1) := by
  intro hT
  have h2 := (((isTopologicallyOrdered_iff _ _).mp hT).2.2 0 1 le_rfl (by simp)).2
  have h0 : (0 : Fin 1 → ZMod 5) ∈ torusCube (0 : Fin 1 → ZMod 5) 1 := by decide
  let D' : ((i : torusCube (0 : Fin 1 → ZMod 5) 1) → Fin 2) → ℂ :=
    fun a => if a ⟨0, h0⟩ = 1 then 1 else 0
  have hl := (h2 (Matrix.diagonal D')).mp (fun ψ hψ => PiLp.ext fun y => by
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff] at hψ
    rw [localOpOn_diagonal_apply, PiLp.zero_apply]
    by_cases hy : ψ.ofLp y = 0
    · simp [hy]
    · have e : y (-1 + 1) = 0 := hψ (-1) (Finset.subset_univ _) y hy
      rw [neg_add_cancel] at e
      simp [D', e])
    (EuclideanSpace.single (Pi.single 0 1) 1) ?_
  · have := congrArg (fun v => v.ofLp (Pi.single 0 1)) hl
    simp [localOpOn_diagonal_apply, D'] at this
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff]
  intro u hu y hy
  obtain rfl : y = Pi.single 0 1 := by
    by_contra e
    simp [e] at hy
  have hne := (by decide : ∀ u : Fin 1 → ZMod 5,
    torusBall u 1 ⊆ (torusCube 0 1).biUnion (torusBall · 1) → u + 1 ≠ 0) u hu
  simp [hne]

/-- Qutrits whose only ground state is `0` everywhere: the term on the square of side two with
corner `u` forbids the state `1` at `u` and the state `2` at the opposite corner. Near a site two of
the squares see its state, and there is topological order up to every length. -/
theorem isTopologicallyOrdered_qutrits (Lstar : ℝ) :
    IsTopologicallyOrdered 1 (fun u : Fin D → ZMod L => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin D → ZMod L) → Fin 3 =>
        if y u ≠ 1 ∧ y (u + 1) ≠ 2 then (0 : ℂ) else 1)) Lstar (torusCube · 2) := by
  have three : ∀ a : Fin 3, a ≠ 1 → a ≠ 2 → a = 0 := by decide
  have corner : ∀ u : Fin D → ZMod L, u ∈ torusCube u 2 ∧ u + 1 ∈ torusCube u 2 := fun u =>
    ⟨mem_torusCube_iff.mpr fun i => ⟨0, by omega, by simp⟩,
      mem_torusCube_iff.mpr fun i => ⟨1, by omega, by simp⟩⟩
  have before : ∀ x : Fin D → ZMod L, torusCube (x - 1) 2 ⊆ torusBall x 1 := fun x w hw => by
    rw [LatticeDynamics.torusBall_eq_torusCube, mem_torusCube_iff]
    intro i
    obtain ⟨k, hk, e⟩ := mem_torusCube_iff.mp hw i
    exact ⟨k, by omega, by simpa using e⟩
  refine isTopologicallyOrdered_of_unique (z := 0) (c := fun u y => y u ≠ 1 ∧ y (u + 1) ≠ 2)
    (fun u y y' h => by rw [h u (corner u).1, h (u + 1) (corner u).2]) (fun _ => by simp)
    (fun y hy => funext fun x => three _ (hy x).1 (by simpa using (hy (x - 1)).2))
    fun u ℓ hℓ _ y hy x hx => ?_
  have near := Finset.subset_biUnion_of_mem (torusBall · 1) hx
  have h1 := (hy x ((torusCube_two_subset_torusBall x).trans near)).1
  have h2 := (hy (x - 1) ((before x).trans near)).2
  exact three _ h1 (by simpa using h2)

/-- With the balls of radius one as the regions only the term given to a site counts near it. On a
cycle of six qutrits this one term lets the state `1` or the state `2` pass, so TQO-2 fails,
whichever sites the terms are given to. -/
theorem not_isTopologicallyOrdered_qutrits (σ : Equiv.Perm (Fin 1 → ZMod 6)) :
    ¬ IsTopologicallyOrdered 1 (fun u => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 6) → Fin 3 =>
        if y (σ u) ≠ 1 ∧ y (σ u + 1) ≠ 2 then (0 : ℂ) else 1)) 1 (torusBall · 1) := by
  intro hT
  have h2 := (((isTopologicallyOrdered_iff _ _).mp hT).2.2 0 1 le_rfl (by simp)).2
  have h0 : (0 : Fin 1 → ZMod 6) ∈ torusCube (0 : Fin 1 → ZMod 6) 1 := by decide
  obtain ⟨s, hs, hs0⟩ : ∃ s : Fin 3, (∀ x : Fin 1 → ZMod 6, x = σ 0 →
      (Pi.single 0 s : (Fin 1 → ZMod 6) → Fin 3) x ≠ 1 ∧
        (Pi.single 0 s : (Fin 1 → ZMod 6) → Fin 3) (x + 1) ≠ 2) ∧ s ≠ 0 := by
    by_cases e : σ 0 = 0
    · exact ⟨2, by rintro x rfl; rw [e]; decide, by decide⟩
    · refine ⟨1, ?_, by decide⟩
      rintro x rfl
      simp only [Pi.single_apply, if_neg e]
      split_ifs <;> decide
  let D' : ((i : torusCube (0 : Fin 1 → ZMod 6) 1) → Fin 3) → ℂ :=
    fun a => if a ⟨0, h0⟩ = s then 1 else 0
  have hl := (h2 (Matrix.diagonal D')).mp (fun ψ hψ => PiLp.ext fun y => by
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff] at hψ
    rw [localOpOn_diagonal_apply, PiLp.zero_apply]
    by_cases hy : ψ.ofLp y = 0
    · simp [hy]
    · have e1 := (hψ (σ.symm 0) (Finset.subset_univ _) y hy).1
      have e2 := (hψ (σ.symm (-1)) (Finset.subset_univ _) y hy).2
      rw [Equiv.apply_symm_apply] at e1 e2
      rw [neg_add_cancel] at e2
      have e : y 0 ≠ s := fun e =>
        hs0 (e ▸ (by decide : ∀ a : Fin 3, a ≠ 1 → a ≠ 2 → a = 0) _ e1 e2)
      simp [D', e])
    (EuclideanSpace.single (Pi.single 0 s) 1) ?_
  · have := congrArg (fun v => v.ofLp (Pi.single 0 s)) hl
    simp [localOpOn_diagonal_apply, D'] at this
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff]
  intro u hu y hy
  obtain rfl : y = Pi.single 0 s := by
    by_contra e
    simp [e] at hy
  obtain rfl := (by decide : ∀ u : Fin 1 → ZMod 6,
    torusBall u 1 ⊆ (torusCube 0 1).biUnion (torusBall · 1) → u = 0) u hu
  exact hs _ rfl

/-- Three qubits on a cycle, each term forbidding all but the state `00` at a pair of neighbours:
topological order up to length one. No term acts on one site only. -/
theorem isTopologicallyOrdered_pairs :
    IsTopologicallyOrdered 1 (fun u : Fin 1 → ZMod 3 => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 3) → Fin 2 =>
        if y u = 0 ∧ y (u + 1) = 0 then (0 : ℂ) else 1)) 1 (torusBall · 1) := by
  refine isTopologicallyOrdered_of_unique (z := 0)
    (c := fun u y => y u = 0 ∧ y (u + 1) = 0) (fun u y y' h => ?_)
    (fun _ => ⟨rfl, rfl⟩) (fun y hy => funext fun x => (hy x).1) fun u ℓ _ _ y hy x hx => ?_
  · have hu := (by decide : ∀ u : Fin 1 → ZMod 3, u ∈ torusBall u 1 ∧ u + 1 ∈ torusBall u 1) u
    rw [h u hu.1, h (u + 1) hu.2]
  · exact (hy x (Finset.subset_biUnion_of_mem (torusBall · 1) hx)).1

/-- On a cycle of five qubits only the configuration `0` has equal neighbours and a `0` at the
site `0`. -/
theorem eq_zero_of_field {y : (Fin 1 → ZMod 5) → Fin 2}
    (hy : ∀ u, y u = y (u + 1) ∧ (u = 0 → y u = 0)) : y = 0 := by
  have h1 : ∀ n : ℕ, y n = 0 := fun n => by
    induction n with
    | zero => simpa using (hy 0).2 rfl
    | succ n ih => rw [Nat.cast_succ, ← (hy n).1, ih]
  funext x
  have e : x = ((x 0).val : Fin 1 → ZMod 5) := funext fun i => by
    rw [Subsingleton.elim i 0]
    simp
  rw [e]
  exact h1 _

/-- The terms that ask for equal neighbours, and for a `0` at the site `0`, have one ground state,
which satisfies TQO-1 on every cube. -/
theorem isTQO1_field (u : Fin 1 → ZMod 5) (ℓ : ℕ) :
    IsTQO1 (localGroundSpace (torusBall · 1) (fun u : Fin 1 → ZMod 5 =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun y : (Fin 1 → ZMod 5) → Fin 2 =>
        if y u = y (u + 1) ∧ (u = 0 → y u = 0) then (0 : ℂ) else 1)) Finset.univ)
      (torusCube u ℓ) := by
  refine isTQO1_of_single 0 _ (fun ψ hψ w hw => ?_) _
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff] at hψ
  by_contra h0
  exact hw (eq_zero_of_field fun u => hψ u (Finset.subset_univ _) w h0)

/-- No term near the site `3` reads the condition at the site `0`: the state `1` at every site
satisfies them all, TQO-2 fails, and there is no topological order at length one. In the same way a
field at one place makes the toric code unstable, with TQO-1 alone. -/
theorem not_isTopologicallyOrdered_field :
    ¬ IsTopologicallyOrdered 1 (fun u : Fin 1 → ZMod 5 => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y : (Fin 1 → ZMod 5) → Fin 2 =>
        if y u = y (u + 1) ∧ (u = 0 → y u = 0) then (0 : ℂ) else 1)) 1 (torusBall · 1) := by
  intro hT
  have h2 := (((isTopologicallyOrdered_iff _ _).mp hT).2.2 3 1 le_rfl (by simp)).2
  rw [torusCube_one, Finset.singleton_biUnion] at h2
  let D' : ((i : ({3} : Finset (Fin 1 → ZMod 5))) → Fin 2) → ℂ :=
    fun a => if a ⟨3, by simp⟩ = 1 then 1 else 0
  have hl := (h2 (Matrix.diagonal D')).mp (fun ψ hψ => PiLp.ext fun y => by
    simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff] at hψ
    rw [localOpOn_diagonal_apply, PiLp.zero_apply]
    by_cases h0 : ψ.ofLp y = 0
    · simp [h0]
    · simp [D', eq_zero_of_field fun u => hψ u (Finset.subset_univ _) y h0])
    (EuclideanSpace.single 1 1) ?_
  · have := congrArg (fun v => v.ofLp 1) hl
    simp [localOpOn_diagonal_apply, D'] at this
  simp only [localGroundSpace, Submodule.mem_iInf, Set.mem_ofPred_eq, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, diagonal_apply_eq_zero_iff]
  intro u hu y hy
  obtain rfl : y = 1 := by
    by_contra e
    simp [e] at hy
  refine ⟨rfl, ?_⟩
  rintro rfl
  exact absurd hu (by decide)

/-- The code of two states `|0000⟩ + |1111⟩` and `|0011⟩ + |1100⟩` on the `2 × 2` torus: a
degenerate model, with topological order up to length one and not up to length two. -/
theorem isTopologicallyOrdered_code :
    ∃ Q : (Fin 2 → ZMod 2) → EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) →L[ℂ]
        EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2),
      IsCommutingLocalProjectors (torusBall · 1) Q ∧
      2 ≤ Module.finrank ℂ (localGroundSpace (torusBall · 1) Q Finset.univ) ∧
      IsTopologicallyOrdered 1 Q 1 (torusBall · 1) ∧
      ¬ IsTopologicallyOrdered 1 Q 2 (torusBall · 1) := by
  let x₁ : (Fin 2 → ZMod 2) → Fin 2 := fun _ => 0
  let y₁ : (Fin 2 → ZMod 2) → Fin 2 := fun _ => 1
  let x₂ : (Fin 2 → ZMod 2) → Fin 2 := fun v => if v 0 = 0 then 0 else 1
  let y₂ : (Fin 2 → ZMod 2) → Fin 2 := fun v => if v 0 = 0 then 1 else 0
  let p : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) :=
    EuclideanSpace.single x₁ (1 : ℂ) + EuclideanSpace.single y₁ 1
  let q : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) :=
    EuclideanSpace.single x₂ (1 : ℂ) + EuclideanSpace.single y₂ 1
  let G : Submodule ℂ (EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2)) := ℂ ∙ p ⊔ ℂ ∙ q
  have ball : ∀ u : Fin 2 → ZMod 2, torusBall u 1 = Finset.univ := by decide
  have hP : IsStarProjection (1 - G.starProjection) := isStarProjection_starProjection.one_sub
  have hker : LinearMap.ker (1 - G.starProjection).toLinearMap = G := by
    ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero,
      eq_comm, Submodule.starProjection_eq_self_iff]
  have hall : ∀ S, S = Finset.univ →
      localGroundSpace (torusBall · 1) (fun _ : Fin 2 → ZMod 2 => 1 - G.starProjection) S = G := by
    rintro S rfl
    simp only [localGroundSpace, Set.mem_ofPred_eq, Finset.subset_univ, hker,
      iInf_const]
  have hp : p ∈ G := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hq : q ∈ G := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have c12 : x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ x₁ ≠ y₁ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ ∧ y₁ ≠ y₂ := by decide
  have hp0 : p ≠ 0 := fun e => by
    simpa [p, c12.2.2.1] using congrArg (fun v => v.ofLp x₁) e
  have hq0 : q ≠ 0 := fun e => by
    simpa [q, c12.2.2.2.2.1] using congrArg (fun v => v.ofLp x₂) e
  refine ⟨fun _ => 1 - G.starProjection,
    ⟨fun _ => hP, fun u => by simp [ball], fun _ _ => Commute.refl _⟩, ?_, ?_, ?_⟩
  · rw [hall _ rfl]
    have hli : LinearIndependent ℂ ![p, q] := by
      refine LinearIndependent.pair_iff.mpr fun s t hst => ⟨?_, ?_⟩
      · simpa [p, q, c12.1, c12.2.1, c12.2.2.1] using congrArg (fun v => v.ofLp x₁) hst
      · simpa [p, q, c12.1.symm, c12.2.2.2.1, c12.2.2.2.2.1] using
          congrArg (fun v => v.ofLp x₂) hst
    have hspan : Submodule.span ℂ (Set.range ![p, q]) ≤ G := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro i
      fin_cases i
      exacts [hp, hq]
    simpa [finrank_span_eq_card hli] using Submodule.finrank_mono hspan
  · refine (isTopologicallyOrdered_iff _ _).mpr
      ⟨⟨fun _ => hP, fun u => by simp [ball], fun _ _ => Commute.refl _⟩, ?_, fun u ℓ hpos hℓ => ?_⟩
    · rw [hall _ rfl]
      exact Submodule.ne_bot_iff _ |>.mpr ⟨p, hp, hp0⟩
    rw [hall _ rfl]
    obtain rfl : ℓ = 1 := le_antisymm (by exact_mod_cast hℓ) hpos
    rw [torusCube_one, Finset.singleton_biUnion, hall _ (ball u)]
    refine ⟨isTQO1_span_pair_add _ x₁ y₁ x₂ y₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_, isTQO2_refl _ _⟩ <;>
      revert u <;> decide
  · rw [isTopologicallyOrdered_iff]
    intro h
    have hu : torusCube (0 : Fin 2 → ZMod 2) 2 = Finset.univ := by decide
    have h1 := (h.2.2 0 2 one_le_two (by norm_num)).1
    rw [hall _ rfl, hu] at h1
    obtain ⟨z, hz⟩ := h1 (Matrix.diagonal fun a =>
      if (fun i : Fin 2 → ZMod 2 => a ⟨i, Finset.mem_univ i⟩) = x₁ then 1 else 0)
    have hMq : localOpOn Finset.univ (Matrix.diagonal fun a =>
        if (fun i : Fin 2 → ZMod 2 => a ⟨i, Finset.mem_univ i⟩) = x₁ then (1 : ℂ) else 0) q = 0 :=
      PiLp.ext fun y => by
        rw [localOpOn_diagonal_apply, PiLp.zero_apply]
        by_cases hy : y = x₁
        · simp [q, hy, c12.1, c12.2.1]
        · simp [hy]
    have hMp : localOpOn Finset.univ (Matrix.diagonal fun a =>
        if (fun i : Fin 2 → ZMod 2 => a ⟨i, Finset.mem_univ i⟩) = x₁ then (1 : ℂ) else 0) p =
        EuclideanSpace.single x₁ 1 :=
      PiLp.ext fun y => by
        rw [localOpOn_diagonal_apply]
        by_cases hy : y = x₁
        · simp [p, hy, c12.2.2.1]
        · simp [hy]
    have hq' := hz q hq q hq
    have hp' := hz p hp p hp
    rw [hMq, inner_zero_right] at hq'
    have hz0 : z = 0 :=
      (mul_eq_zero.mp hq'.symm).resolve_right (inner_self_ne_zero.mpr hq0)
    rw [hMp, hz0, zero_mul, EuclideanSpace.inner_single_right] at hp'
    simp [p, c12.2.2.1] at hp'

/-- The four configurations of four qubits on the `2 × 2` torus that are constant on both columns,
with equal weights on complementary ones, make a code that the square of side two sees: no
topological order at length two. -/
theorem not_isTopologicallyOrdered_columns
    (G : Submodule ℂ (EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2)))
    (hG : ∀ v, v ∈ G ↔ ∀ y, v.ofLp y = v.ofLp (fun u => 1 - y u) ∧
      ((∃ u, y u ≠ y ![u 0, 0]) → v.ofLp y = 0)) :
    ¬ IsTopologicallyOrdered 1 (fun _ : Fin 2 → ZMod 2 => 1 - G.starProjection) 2
      (torusBall · 1) := by
  intro h
  let p : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) :=
    EuclideanSpace.single (fun _ => 0) 1 + EuclideanSpace.single (fun _ => 1) 1
  let q : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) :=
    EuclideanSpace.single (fun u => if u 0 = 0 then 0 else 1) 1 +
      EuclideanSpace.single (fun u => if u 0 = 0 then 1 else 0) 1
  have flip : ∀ (y z : (Fin 2 → ZMod 2) → Fin 2),
      (fun u => 1 - y u) = z ↔ y = fun u => 1 - z u := fun y z => by
    constructor <;> intro e <;> funext u
    · simp [← e]
    · simp [e]
  have hone : ∀ a : Fin 2, 1 - a = if a = 0 then 1 else 0 := by decide
  have cases : ∀ y : (Fin 2 → ZMod 2) → Fin 2,
      ((fun u => 1 - y u) = (fun _ => 0) ↔ y = fun _ => 1) ∧
      ((fun u => 1 - y u) = (fun _ => 1) ↔ y = fun _ => 0) ∧
      ((fun u => 1 - y u) = (fun u => if u 0 = 0 then 0 else 1) ↔
        y = fun u => if u 0 = 0 then 1 else 0) ∧
      ((fun u => 1 - y u) = (fun u => if u 0 = 0 then 1 else 0) ↔
        y = fun u => if u 0 = 0 then 0 else 1) ∧
      ((∃ u, y u ≠ y ![u 0, 0]) → y ≠ (fun _ => 0) ∧ y ≠ (fun _ => 1) ∧
        y ≠ (fun u => if u 0 = 0 then 0 else 1) ∧ y ≠ fun u => if u 0 = 0 then 1 else 0) := by
    refine fun y => ⟨?_, ?_, ?_, ?_, fun ⟨u, hu⟩ => ⟨?_, ?_, ?_, ?_⟩⟩
    iterate 4 rw [flip]; simp [hone, apply_ite]
    all_goals rintro rfl; exact hu rfl
  have hp : p ∈ G := (hG p).mpr fun y => by
    obtain ⟨a, b, -, -, e⟩ := cases y
    exact ⟨by simp [p, a, b, add_comm], fun hy => by simp [p, (e hy).1, (e hy).2.1]⟩
  have hq : q ∈ G := (hG q).mpr fun y => by
    obtain ⟨-, -, a, b, e⟩ := cases y
    exact ⟨by simp [q, a, b, add_comm], fun hy => by simp [q, (e hy).2.2.1, (e hy).2.2.2]⟩
  have ball : ∀ u : Fin 2 → ZMod 2, torusBall u 1 = Finset.univ := by decide
  have hsq : torusCube (0 : Fin 2 → ZMod 2) 2 = Finset.univ := by decide
  have hPG : localGroundSpace (torusBall · 1) (fun _ : Fin 2 → ZMod 2 => 1 - G.starProjection)
      Finset.univ = G := by
    have hker : LinearMap.ker (1 - G.starProjection).toLinearMap = G := by
      ext v
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
        sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
    simp only [localGroundSpace, Set.mem_ofPred_eq, Finset.subset_univ, hker, iInf_const]
  let O : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) →L[ℂ]
      EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun y => if y ![0, 0] = y ![1, 0] then 1 else 0)
  obtain ⟨c, hc⟩ := (h.2.2 0 2 one_le_two (by norm_num)).1 O
    (by rw [hsq, Finset.coe_univ]; exact Set.subset_univ _)
  simp only [hPG] at hc
  have key : ∀ v ∈ G, G.starProjection (O v) = c • v := fun v hv => by
    simpa [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hv] using
      congrArg (fun T : EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) →L[ℂ]
        EuclideanSpace ℂ ((Fin 2 → ZMod 2) → Fin 2) => T v) hc
  have n1 : ((fun _ => 0) : (Fin 2 → ZMod 2) → Fin 2) ≠ fun _ => 1 := by decide
  have n2 : ((fun u => if u 0 = 0 then 0 else 1) : (Fin 2 → ZMod 2) → Fin 2) ≠
      fun u => if u 0 = 0 then 1 else 0 := by decide
  have hOp : O p = p := PiLp.ext fun y => by
    by_cases h0 : y = fun _ => 0 <;> by_cases h1 : y = fun _ => 1 <;>
      simp [O, p, Matrix.mulVec_diagonal, h0, h1, n1, n1.symm]
  have hOq : O q = 0 := PiLp.ext fun y => by
    by_cases h0 : y = (fun u => if u 0 = 0 then 0 else 1) <;>
      by_cases h1 : y = (fun u => if u 0 = 0 then 1 else 0) <;>
      simp [O, q, Matrix.mulVec_diagonal, h0, h1, n2, n2.symm]
  have e1 := key p hp
  have e2 := key q hq
  rw [hOp, Submodule.starProjection_eq_self_iff.mpr hp] at e1
  rw [hOq, map_zero] at e2
  have d1 := congrArg (fun v => v.ofLp fun _ => 0) e1
  have d2 := congrArg (fun v => v.ofLp fun u => if u 0 = 0 then 0 else 1) e2
  simp [p, n1] at d1
  simp [q, n2] at d2
  exact one_ne_zero (d1.trans d2.symm)

/-- The sources' law for a family of tori, an integer length at least `c L` for large `L`: the
product models meet it. -/
theorem isTopologicallyOrdered_growth_product (z : ∀ L, (Fin D → ZMod L) → Fin d) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], ∃ Lstar : ℕ, c * L ≤ Lstar ∧
      IsTopologicallyOrdered r (CommutingProjectorsTest.siteTerm (z L)) Lstar (torusBall · r) :=
  ⟨1, one_pos, Filter.Eventually.of_forall fun L _ =>
    ⟨L, by simp, isTopologicallyOrdered_product (z L) L⟩⟩

/-- The models without terms do not meet that law. -/
theorem not_isTopologicallyOrdered_growth_zero (hd : 2 ≤ d) :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], ∃ Lstar : ℕ, c * L ≤ Lstar ∧
      IsTopologicallyOrdered r (0 : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) Lstar (torusBall · r) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨L, hL, hpos⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  have : NeZero L := ⟨by omega⟩
  obtain ⟨Lstar, hle, hT⟩ := hL
  have : (0 : ℝ) < Lstar := lt_of_lt_of_le (mul_pos hc (by exact_mod_cast hpos)) hle
  exact not_isTopologicallyOrdered_zero hd _ (Nat.one_le_cast.mpr (Nat.cast_pos.mp this)) hT

end Models

section ToricCode

open LatticeDynamics.ToricCode

variable {L : ℕ} [NeZero L]

/-- The toric code on the `L × L` torus is a family of commuting local projectors in the balls of
radius one. -/
theorem isCommutingLocalProjectors_toricCode :
    IsCommutingLocalProjectors (torusBall (D := 2) (L := L) · 1) term := by
  refine ⟨isStarProjection_term, fun v => ?_, commute_term⟩
  have mem : ∀ w : Fin 2 → ZMod L, (w = v ∨ (∃ i, w = v + step i) ∨ ∃ i, w + step i = v) →
      w ∈ torusBall v 1 := fun w hw => by
    rw [mem_torusBall_iff, torusDist, Finset.sup_le_iff]
    intro j _
    have h1 : (((1 : ℤ) : ZMod L)).valMinAbs.natAbs ≤ 1 :=
      LatticeDynamics.natAbs_valMinAbs_intCast_le 1
    rw [Int.cast_one] at h1
    have hs : ∀ i, ((step i : Fin 2 → ZMod L) j).valMinAbs.natAbs ≤ 1 := fun i => by
      rcases eq_or_ne j i with rfl | hne
      · simpa [step] using h1
      · simp [step, hne]
    rcases hw with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · rw [show v j - (v + step i : Fin 2 → ZMod L) j = -((step i : Fin 2 → ZMod L) j) by simp,
        ZMod.natAbs_valMinAbs_neg]
      exact hs i
    · simpa using hs i
  refine (SiteOperatorTest.support_subset_iff _ _).mpr
    ((SiteOperatorTest.exists_eq_localOpOn_iff (L := fun _ : Fin 2 → ZMod L => Fin 4) _ _).mpr
      ⟨fun a b hab => ?_, ?_⟩)
  · have hne : b ≠ a := fun e => hab fun _ _ => by rw [e]
    have hne' : b ≠ flipAt v a := fun e => hab fun i hi => by
      have hg : grad (Pi.single v (1 : ZMod 2)) i = 0 := funext fun k => by
        have n1 : i ≠ v := fun h => hi (mem i (.inl h))
        have n2 : i + LatticeDynamics.ToricCode.step k ≠ v :=
          fun h => hi (mem i (.inr (.inr ⟨k, h⟩)))
        simp [grad, n1, n2]
      simp [e, flipAt, shift, edges, hg]
    simp [term, hne, hne']
  · intro a b a' b' ha hb hab hab'
    have hflux : flux (edges a) v = flux (edges a') v := by
      simp only [flux, edges, ha v (mem v (.inl rfl)),
        ha (v + LatticeDynamics.ToricCode.step 1) (mem _ (.inr (.inl ⟨1, rfl⟩))),
        ha (v + LatticeDynamics.ToricCode.step 0) (mem _ (.inr (.inl ⟨0, rfl⟩)))]
    have hflip : ∀ i, (i ∈ torusBall v 1 → flipAt v a i = flipAt v a' i) ∧
        (i ∉ torusBall v 1 → flipAt v a i = a i ∧ flipAt v a' i = a' i) := fun i => by
      refine ⟨fun hi => by simp [flipAt, shift, edges, ha i hi], fun hi => ?_⟩
      have hg : grad (Pi.single v (1 : ZMod 2)) i = 0 := funext fun k => by
        have n1 : i ≠ v := fun h => hi (mem i (.inl h))
        have n2 : i + LatticeDynamics.ToricCode.step k ≠ v :=
          fun h => hi (mem i (.inr (.inr ⟨k, h⟩)))
        simp [grad, n1, n2]
      simp [flipAt, shift, edges, hg]
    have e1 : (b = a) ↔ (b' = a') := by
      simp only [funext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ torusBall v 1
      · rw [ha i hi, hb i hi]
      · simp [hab i hi, hab' i hi]
    have e2 : (b = flipAt v a) ↔ (b' = flipAt v a') := by
      simp only [funext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ torusBall v 1
      · rw [hb i hi, (hflip i).1 hi]
      · rw [((hflip i).2 hi).1, ((hflip i).2 hi).2]
        simp [hab i hi, hab' i hi]
    simp [term, hflux, e1, e2]

/-- The toric code has two or more ground states and topological order up to `L - 1`. -/
theorem isTopologicallyOrdered_toricCode :
    2 ≤ Module.finrank ℂ (localGroundSpace (torusBall (D := 2) (L := L) · 1) term Finset.univ) ∧
      IsTopologicallyOrdered 1 (term (L := L)) ((L : ℝ) - 1) (torusBall · 1) := by
  refine ⟨two_le_finrank, (isTopologicallyOrdered_iff _ _).mpr
    ⟨isCommutingLocalProjectors_toricCode, fun e => ?_, fun u ℓ h1 hℓ => ?_⟩⟩
  · have h2 := two_le_finrank (L := L)
    rw [e, finrank_bot] at h2
    omega
  have hlt : ℓ < L := by
    have : (ℓ : ℝ) < L := by linarith
    exact_mod_cast this
  exact ⟨isTQO1 u h1 hlt, isTQO2 u h1 hlt⟩

/-- The toric codes meet the sources' law with `c = 1 / 2`: a length of at least `L / 2` for
every large `L`. -/
theorem isTopologicallyOrdered_growth_toricCode :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℕ in Filter.atTop, ∀ [NeZero L], ∃ Lstar : ℕ, c * L ≤ Lstar ∧
      IsTopologicallyOrdered 1 (term (L := L)) Lstar (torusBall · 1) := by
  refine ⟨2⁻¹, by norm_num, (Filter.eventually_ge_atTop 2).mono fun L hL => ?_⟩
  intro _
  refine ⟨L - 1, ?_, isTopologicallyOrdered_mono isTopologicallyOrdered_toricCode.2 ?_⟩ <;>
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have : (2 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

end ToricCode

end Quantum.TorusTopologicalOrderTest
