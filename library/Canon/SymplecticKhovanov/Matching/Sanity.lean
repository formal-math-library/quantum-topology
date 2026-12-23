import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Joined
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Matching
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Nested
import Canon.SymplecticKhovanov.Matching

/-!
# Tests of the Lagrangians of matchings

The matchings with a Lagrangian are the crossingless ones.  The Lagrangian is a compact exact
Lagrangian submanifold of the fibre over the endpoints, a product of two-spheres, unique up to
Hamiltonian isotopy.  Transport carries it along when the arcs move.  For two points it is the
sphere of Hermitian matrices, for symmetric arcs the fixed locus of an antiholomorphic isometry.
The nested matching joins increasing real points by arcs in the upper half plane, whose heights do
not matter; those in the lower one have the same Lagrangian.
-/

noncomputable section

namespace SymplecticKhovanov.MatchingSanity

open EmbeddedKahler Set Filter SymplecticKhovanov
open scoped ContDiff Topology

variable {n : ℕ} {δ : Fin n → ℝ → ℂ} {μ : Fin (2 * n) → ℝ} {L L' : Set (Slice n)}

section Matchings

/-- The matchings that have a Lagrangian are those by disjoint embedded arcs, straight near their
midpoints. -/
theorem exists_isMatchingLagrangian_iff :
    (∃ L, IsMatchingLagrangian n δ L) ↔ IsCrossinglessMatching δ :=
  ⟨fun ⟨_, h⟩ => FurtherTheory.SymplecticKhovanov.isCrossinglessMatching_of_isMatching h,
    FurtherTheory.SymplecticKhovanov.exists_isMatchingLagrangian⟩

/-- An arc from `i` to `1` that first runs parallel to the real line and then bends down to it. -/
def bend (s : ℝ) : ℂ :=
  s + (8 - 20 * s).smoothTransition * Complex.I

/-- Away from its midpoint an arc may be curved. -/
theorem exists_isMatchingLagrangian_bend : ∃ L, IsMatchingLagrangian 1 (fun _ => bend) L := by
  have h1 : ContDiff ℝ ∞ bend := Complex.ofRealCLM.contDiff.add
    ((Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))).mul
      contDiff_const)
  have hre : ∀ s, (bend s).re = s := fun s => by simp [bend]
  refine exists_isMatchingLagrangian_iff.2 ⟨fun _ => ⟨h1, fun s _ t _ hst => ?_, fun s _ h0 => ?_,
    1, ?_⟩, fun k l hkl => (hkl (Subsingleton.elim k l)).elim⟩
  · exact (hre s).symm.trans ((congrArg Complex.re hst).trans (hre t))
  · have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((h1.differentiable (by simp)) s).hasDerivAt
    rw [h0, map_zero] at h2
    exact zero_ne_one (h2.unique ((hasDerivAt_id s).congr_of_eventuallyEq (.of_forall hre)))
  · have h2 : ∀ s : ℝ, 2 / 5 ≤ s → bend s = s := fun s hs => by
      simp [bend, Real.smoothTransition.zero_of_nonpos (x := 8 - 20 * s) (by linarith)]
    filter_upwards [lt_mem_nhds (by norm_num : (2 / 5 : ℝ) < 1 / 2)] with s hs
    rw [h2 s hs.le, h2 _ (by norm_num)]
    push_cast
    ring

/-- Only the times from `0` to `1` count: an arc may come to rest after its end, at its start. -/
theorem exists_isMatchingLagrangian_stops :
    ∃ L, IsMatchingLagrangian 1 (fun _ s => ((s * (3 - s).smoothTransition : ℝ) : ℂ)) L := by
  have h1 : ∀ s : ℝ, s < 2 → ((s * (3 - s).smoothTransition : ℝ) : ℂ) = s := fun s hs => by
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  refine exists_isMatchingLagrangian_iff.2 ⟨fun _ => ⟨Complex.ofRealCLM.contDiff.comp
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))),
      fun s hs t ht hst => ?_, fun s hs => ?_, 1, ?_⟩,
        fun k l hkl => (hkl (Subsingleton.elim k l)).elim⟩
  · exact Complex.ofReal_injective ((h1 s (by linarith [hs.2])).symm.trans
      (hst.trans (h1 t (by linarith [ht.2]))))
  · have h2 : HasDerivAt (fun s : ℝ => ((s * (3 - s).smoothTransition : ℝ) : ℂ)) 1 s :=
      ((hasDerivAt_id s).ofReal_comp).congr_of_eventuallyEq <| by
        filter_upwards [gt_mem_nhds (by linarith [hs.2] : s < 2)] with t ht using h1 t ht
    exact h2.deriv ▸ one_ne_zero
  · filter_upwards [gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 2)] with s hs
    rw [h1 s hs, h1 _ (by norm_num)]
    push_cast
    ring

/-- An arc that is curved near its midpoint has no Lagrangian. -/
theorem not_isMatchingLagrangian_curved :
    ¬ ∃ L, IsMatchingLagrangian 1 ![fun s : ℝ => (s : ℂ) + Complex.I * (s - 1 / 2) ^ 2] L := by
  rw [exists_isMatchingLagrangian_iff]
  intro h
  obtain ⟨v, hv⟩ := h.exists_straight 0
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hv
  have h1 := hb (y := 1 / 2 + ε / 2) (by simp [abs_of_pos hε, hε])
  have h2 := hb (y := 1 / 2 - ε / 2) (by simp [abs_of_pos hε, hε])
  simp at h1 h2
  have h3 : Complex.I * ((ε : ℂ) / 2) ^ 2 = 0 := by linear_combination (h1 + h2) / 2
  simp [hε.ne'] at h3

/-- An arc along the real line that starts with speed zero has none. -/
theorem not_isMatchingLagrangian_rest :
    ¬ ∃ L, IsMatchingLagrangian 1 (fun _ s => ((s * (4 * s).smoothTransition : ℝ) : ℂ)) L := by
  rw [exists_isMatchingLagrangian_iff]
  intro h
  have h1 : DifferentiableAt ℝ (fun s : ℝ => (4 * s).smoothTransition) 0 :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).contDiffAt.differentiableAt (n := 1) one_ne_zero
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul h1.hasDerivAt).ofReal_comp
  refine (h.1 0).2.2.1 0 (left_mem_Icc.2 zero_le_one) (h2.deriv.trans ?_)
  simp [Real.smoothTransition.zero]

/-- Two arcs that cross have none. -/
theorem not_isMatchingLagrangian_crossing :
    ¬ ∃ L, IsMatchingLagrangian 2 ![fun s => 2 * s - 1, fun s => (2 * s - 1) * Complex.I] L := by
  rw [exists_isMatchingLagrangian_iff]
  have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  exact fun h => h.ne (k := 0) (l := 1) (by decide) h1 h1 (by norm_num)

/-- The segment from `a` to `b`. -/
def segment (a b : ℝ) (s : ℝ) : ℂ :=
  ((1 - s) * a + s * b : ℝ)

/-- Two arcs with a common end have none. -/
theorem not_isMatchingLagrangian_common_end :
    ¬ ∃ L, IsMatchingLagrangian 2 ![segment 0 1, segment 1 2] L := by
  rw [exists_isMatchingLagrangian_iff]
  exact fun h => h.ne (k := 0) (l := 1) (by decide) (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) (by norm_num [segment])

end Matchings

section Construction

/-- The endpoints of a matching with a Lagrangian are distinct. -/
theorem injective_endpoints (h : IsMatchingLagrangian n δ L) : Function.Injective (endpoints δ) :=
  FurtherTheory.SymplecticKhovanov.injective_endpoints (exists_isMatchingLagrangian_iff.1 ⟨L, h⟩)

/-- The Lagrangian lies in the fibre over the endpoints. -/
theorem subset_fibre (h : IsMatchingLagrangian n δ L) : L ⊆ fibre n (endpoints δ) := by
  cases n with
  | zero => exact fun y _ => by simp [fibre]
  | succ n =>
  obtain ⟨-, L', c, σ, U, s₀, V, c', σ', U', -, -, -, -, hV, hU', hc', rfl⟩ := h
  rintro _ ⟨y, hy, rfl⟩
  have h0 : y ∈ fibre (n + 1) (collision δ s₀) := by
    obtain ⟨u, rfl, hu, -⟩ := hV.eq_vanishingSet ▸ hy
    exact (hu s₀ ⟨le_rfl, hV.lt_one⟩).1
  have h1 := (hU'.isLiouvilleLine y (by simpa using h0) (hc' y hy) (1 + σ')
    ⟨by linarith [hU'.rescaling_pos], le_rfl⟩).1
  simpa [FurtherTheory.SymplecticKhovanov.collision_zero] using h1

/-- The Lagrangian lies in the first fibre of the collision.  At its end the first two points have
met at the midpoint of the first arc, and the others have not moved. -/
theorem collision_zero_one (δ : Fin (n + 1) → ℝ → ℂ) :
    (∀ L, IsMatchingLagrangian (n + 1) δ L → L ⊆ fibre (n + 1) (collision δ 0)) ∧
      ∀ j : Fin (2 * (n + 1)), collision δ 1 j = if j.val < 2 then δ 0 (1 / 2) else endpoints δ j :=
  ⟨fun L hL => FurtherTheory.SymplecticKhovanov.collision_zero δ ▸ subset_fibre hL, fun j => by
    split_ifs with h
    · have h1 : (⟨j.val / 2, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp; omega)
      rw [collision, endpoints, h1, Function.update_self, sub_self, mul_zero, add_zero]
    · have h1 : (⟨j.val / 2, by omega⟩ : Fin (n + 1)) ≠ 0 := fun h1 => by
        have h2 := congrArg Fin.val h1
        simp at h2
        omega
      rw [collision, endpoints, Function.update_of_ne h1, endpoints]⟩

open Polynomial FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith in
/-- The loci lead from the Lagrangian of the later arcs to the singular locus of the last fibre of
the collision. -/
theorem lociPath_zero_one {δ : Fin (n + 1) → ℝ → ℂ} (h : IsCrossinglessMatching δ) :
    (∀ L, IsMatchingLagrangian n (fun k => δ k.succ) L → extendByZero n '' L ⊆ lociPath δ 0) ∧
      lociPath δ 1 = {y ∈ fibre (n + 1) (collision δ 1) |
        ¬ Function.Surjective (fderiv ℂ (adjointQuotient (n + 1)) y)} := by
  refine ⟨fun L hL => lociPath_zero δ ▸ image_mono (subset_fibre hL), ?_⟩
  ext y
  rw [mem_ofPred_eq, surjective_fderiv_adjointQuotient_iff (Nat.le_add_left 1 n)]
  refine ⟨fun hy => ⟨mem_fibre_collision_one h hy, fun h1 => ?_⟩, fun ⟨hy, h1⟩ => ?_⟩
  · obtain ⟨a, b, hab⟩ := h1 (lociParameter δ 1).1
    exact hab ((two_le_finrank_ker_iff y _).1 hy.2 a b)
  push Not at h1
  obtain ⟨z, hz⟩ := h1
  -- the characteristic polynomial has one double root
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  obtain ⟨v, hv⟩ := hε.straight 0 (left_mem_Icc.2 zero_le_one) 0
  have h2 := prod_collisionPoints (collisionData δ) 1
  rw [← centred_collision hε.pos hv (by simpa using hε.pos), Complex.ofReal_one, sub_self,
    mul_zero, zero_pow two_ne_zero, C_0, sub_zero] at h2
  have h3 : (X - C z) ^ 2 ∣ (X - C (lociParameter δ 1).1) ^ 2 *
      ∏ k, (X - C ((lociParameter δ 1).2 k)) := by
    have h4 : ∀ a b, X - C z ∣ blockPolynomial y a b := fun a b => dvd_iff_isRoot.2 (hz a b)
    have h5 := (charpoly_sliceMatrix y).symm.trans (hy.trans h2)
    rw [Matrix.det_fin_two] at h5
    rw [sq]
    exact h5 ▸ dvd_sub (mul_dvd_mul (h4 _ _) (h4 _ _)) (mul_dvd_mul (h4 _ _) (h4 _ _))
  obtain rfl : z = (lociParameter δ 1).1 := by
    by_contra hne
    have h4 := (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 hne).isUnit).pow.dvd_of_dvd_mul_left h3
    rw [sq] at h4
    exact not_isUnit_X_sub_C z
      ((separable_prod_X_sub_C_iff.2 (injective_lociParameter h 1)).squarefree _ h4)
  exact ⟨hy.trans h2, (two_le_finrank_ker_iff y _).2 hz⟩

end Construction

section Lagrangians

/-- It is diffeomorphic to a product of `n` two-spheres. -/
theorem isSpherePower (hL : IsMatchingLagrangian n δ L) : IsSpherePower n L :=
  FurtherTheory.SymplecticKhovanov.isSpherePower_of_isMatching hL

/-- It is a compact exact Lagrangian submanifold of the fibre over the endpoints. -/
theorem isCompactExactLagrangian (hn : 1 ≤ n) (hL : IsMatchingLagrangian n δ L) :
    IsCompactExactLagrangian (fibre n (endpoints δ)) L :=
  FurtherTheory.SymplecticKhovanov.isCompactExactLagrangian_of_isMatching hn hL

/-- It is unique up to Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic (hn : 1 ≤ n) (hL : IsMatchingLagrangian n δ L)
    (hL' : IsMatchingLagrangian n δ L') : AreHamiltonianIsotopic (fibre n (endpoints δ)) L L' :=
  FurtherTheory.SymplecticKhovanov.areHamiltonianIsotopic_of_isMatching hn hL hL'

/-- Transport along moving arcs carries the Lagrangian along, up to Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_transport (hn : 1 ≤ n) {δ : ℝ → Fin n → ℝ → ℂ}
    (hδ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => δ p.1 k p.2)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, IsCrossinglessMatching (δ r)) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, ∃ v : ℂ, ∀ s : ℝ, |s - 1 / 2| < ε →
      δ r k s = δ r k (1 / 2) + (s - 1 / 2) * v) (hL : IsMatchingLagrangian n (δ 0) L)
    (hL' : IsMatchingLagrangian n (δ 1) L') {c σ : ℝ} {U : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun r => fibre n (endpoints (δ r))) c σ U)
    (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) :
    AreHamiltonianIsotopic (fibre n (endpoints (δ 1))) ((fun y => U y (1 + σ)) '' L) L' :=
  FurtherTheory.SymplecticKhovanov.IsMatchingFamily.areHamiltonianIsotopic_transport
    ⟨hδ, hm, hε, hs⟩ hn hL hU hc hL'

/-- Arcs that move with fixed ends have isotopic Lagrangians. -/
theorem areHamiltonianIsotopic_of_family (hn : 1 ≤ n) {δ : ℝ → Fin n → ℝ → ℂ}
    (hδ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => δ p.1 k p.2)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, IsCrossinglessMatching (δ r)) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k, ∃ v : ℂ, ∀ s : ℝ, |s - 1 / 2| < ε →
      δ r k s = δ r k (1 / 2) + (s - 1 / 2) * v)
    (he : ∀ r ∈ Icc (0 : ℝ) 1, endpoints (δ r) = endpoints (δ 0))
    (hL : IsMatchingLagrangian n (δ 0) L) (hL' : IsMatchingLagrangian n (δ 1) L') :
    AreHamiltonianIsotopic (fibre n (endpoints (δ 0))) L L' :=
  FurtherTheory.SymplecticKhovanov.IsMatchingFamily.areHamiltonianIsotopic ⟨hδ, hm, hε, hs⟩ hn he
    hL hL'

end Lagrangians

section Nested

/-- Exactly the increasing points have a nested matching with a Lagrangian. -/
theorem exists_isNestedMatchingLagrangian_iff :
    (∃ L, IsNestedMatchingLagrangian n μ L) ↔ StrictMono μ :=
  ⟨fun ⟨_, h⟩ => h.1, FurtherTheory.SymplecticKhovanov.exists_isNestedMatchingLagrangian⟩

/-- The Lagrangians of the nested matching are those of disjoint arcs in the upper half plane that
join the first point to the last one, the second to the last but one, and so on. -/
theorem isNestedMatchingLagrangian_iff (hμ : StrictMono μ) :
    (∀ L, IsNestedMatchingLagrangian n μ L ↔ IsMatchingLagrangian n (nestedArcs μ) L) ∧
      Pairwise (fun k l => Disjoint (nestedArcs μ k '' Icc 0 1) (nestedArcs μ l '' Icc 0 1)) ∧
      (∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (nestedArcs μ k s).im) ∧
      ∀ i : Fin (2 * n), i.val < n → ∃ k, nestedArcs μ k 0 = μ i ∧ nestedArcs μ k 1 = μ i.rev := by
  refine ⟨fun L => and_iff_right hμ,
    (FurtherTheory.SymplecticKhovanov.isCrossinglessMatching_nestedArcs hμ).2,
    fun k s hs => ?_, fun i hi => ⟨⟨n - 1 - i.val, by omega⟩, ?_, ?_⟩⟩
  · rw [FurtherTheory.SymplecticKhovanov.im_nestedArcs]
    exact mul_pos (sub_pos.2 (hμ (Fin.lt_def.2 (by dsimp only; omega))))
      (FurtherTheory.SymplecticKhovanov.arch_pos hs)
  · have h1 : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by simp; omega)
    simp [nestedArcs, FurtherTheory.SymplecticKhovanov.arch_zero, h1]
  · have h1 : (⟨n + (n - 1 - i.val), by omega⟩ : Fin (2 * n)) = i.rev :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    simp [nestedArcs, FurtherTheory.SymplecticKhovanov.arch_one, h1]

/-- They are compact exact Lagrangian submanifolds of the fibre over the points. -/
theorem isCompactExactLagrangian_nested (hn : 1 ≤ n) (hL : IsNestedMatchingLagrangian n μ L) :
    IsCompactExactLagrangian (fibre n fun k => (μ k : ℂ)) L :=
  FurtherTheory.SymplecticKhovanov.isCompactExactLagrangian_of_isNested hn hL

open KhovanovStudies.SymplecticKhovanov in
/-- For two points the Lagrangian is the sphere of the Hermitian matrices in the fibre. -/
theorem isNestedMatchingLagrangian_two {a b : ℝ} (hab : a < b) {L : Set (Slice 1)} :
    IsNestedMatchingLagrangian 1 ![a, b] L ↔
      L = {y ∈ fibre 1 ![(a : ℂ), b] | (sliceMatrix y).IsHermitian} := by
  rw [isNestedMatchingLagrangian_one_iff (by simpa using hab)]
  refine Eq.congr_right (Set.ext fun y => ?_)
  have h1 : adjointMap y = y ↔ (sliceMatrix y).IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff, Subtype.ext_iff, PiLp.ext_iff]
    simp [sliceMatrix]
  rw [mem_ofPred_eq, ← h1, fibre_one]
  simp [realSphere, quadric, and_comm]

end Nested

section Symmetric

open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport

/-- Let the points be symmetric to the origin, and the arcs to the imaginary axis.  In whatever
order they come, and on whatever side of the origin they pass, the Lagrangian consists of the fixed
points, in the fibre, of an antiholomorphic isometry. -/
theorem isMatchingLagrangian_symmetric (hn : 1 ≤ n) (hμ : StrictMono μ) (hs : ∀ k, μ k.rev = -μ k)
    (hδ : IsCrossinglessMatching δ) (hδ' : ∀ k s, δ k (1 - s) = -starRingEnd ℂ (δ k s))
    {e : Equiv.Perm (Fin (2 * n))} (he : endpoints δ = fun k => (μ (e k) : ℂ)) :
    IsMatchingLagrangian n δ L ↔ L = {y ∈ fibre n fun k => (μ k : ℂ) | ∀ i a b, y.1 (i, a, b) =
      (-1) ^ (i.val + 1 + a.val + b.val) * starRingEnd ℂ (y.1 (i, a.rev, b.rev))} := by
  have hf : fibre n (endpoints δ) = fibre n fun k => (μ k : ℂ) := by
    rw [he]
    exact SeidelSmith.fibre_comp_perm (fun k => (μ k : ℂ)) e
  have h0 : ∑ k, (μ k : ℂ) = 0 := by exact_mod_cast sum_eq_zero_of_symmetric hs
  have hi : Function.Injective fun k => (μ k : ℂ) := Complex.ofReal_injective.comp hμ.injective
  have h1 : ∀ L, IsMatchingLagrangian n δ L →
      L = {y | y ∈ fibre n (fun k => (μ k : ℂ)) ∧ mirror n y = y} := fun L hL => by
    have hc : IsPreconnected L := by
      obtain ⟨h, -⟩ := simplyConnected_of_isSpherePower (isSpherePower_of_isMatching hL)
      exact isPreconnected_iff_preconnectedSpace.2 inferInstance
    refine (SeidelSmith.eq_of_subset_of_isSubmanifold (isSubmanifold_mirror_eq hn h0 hi)
      (areExactIsotopic_of_isMatching hL).right.isSubmanifold (fun y hy => ?_)
      (isCompactExactLagrangian_mirror_eq hn h0 hi).isCompact (isConnected_mirror_eq h0
        (fun k => ?_) fun k => ?_).nonempty hc).symm
    · exact mem_of_isMatching_of_mirror_eq n hδ' hL (hf ▸ hy.1) hy.2
    · rw [hs, Complex.conj_ofReal]
      push_cast
      rfl
    · exact Complex.ofReal_re (μ k) ▸ ne_zero_of_symmetric hμ hs k
  have h2 : {y | y ∈ fibre n (fun k => (μ k : ℂ)) ∧ mirror n y = y} =
      {y ∈ fibre n fun k => (μ k : ℂ) | ∀ i a b, y.1 (i, a, b) =
        (-1) ^ (i.val + 1 + a.val + b.val) * starRingEnd ℂ (y.1 (i, a.rev, b.rev))} :=
    Set.ext fun y => and_congr_right fun _ =>
      ⟨fun h i a b => (congrArg (fun z : Slice n => z.1 (i, a, b)) h).symm.trans
        (mirror_apply y i a b),
        fun h => Subtype.ext (PiLp.ext fun p => (h p.1 p.2.1 p.2.2).symm)⟩
  rw [← h2]
  refine ⟨h1 L, fun h => ?_⟩
  obtain ⟨L', hL'⟩ := exists_isMatchingLagrangian hδ
  exact h.trans (h1 L' hL').symm ▸ hL'

/-- The concentric arcs in the lower half plane. -/
def lowerArcs (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  starRingEnd ℂ (nestedArcs μ k s)

theorem endpoints_lowerArcs (μ : Fin (2 * n) → ℝ) :
    endpoints (lowerArcs μ) = endpoints (nestedArcs μ) := by
  have h1 : endpoints (lowerArcs μ) = fun j => starRingEnd ℂ (endpoints (nestedArcs μ) j) := rfl
  rw [h1, endpoints_nestedArcs]
  exact funext fun j => Complex.conj_ofReal _

theorem isCrossinglessMatching_lowerArcs (hμ : StrictMono μ) :
    IsCrossinglessMatching (lowerArcs μ) := by
  obtain ⟨h, hd⟩ := isCrossinglessMatching_nestedArcs hμ
  refine ⟨fun k => ?_, fun k l hkl => ?_⟩
  · obtain ⟨h1, h2, h3, v, hv⟩ := h k
    refine ⟨Complex.conjCLE.contDiff.comp h1, fun s hs t ht hst => h2 hs ht (star_injective hst),
      fun s hs h0 => h3 s hs ?_, starRingEnd ℂ v, hv.mono fun s hs => ?_⟩
    · have h4 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s
        ((h1.differentiable (by simp)) s).hasDerivAt
      exact star_eq_zero.1 (h4.deriv.symm.trans h0)
    · have h4 := congrArg (starRingEnd ℂ) hs
      simpa [lowerArcs, Complex.conj_ofReal, map_ofNat] using h4
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact disjoint_left.1 (hd hkl) (mem_image_of_mem _ hs) ⟨t, ht, star_injective hst⟩

/-- **Upper and lower half plane** give the same Lagrangians up to Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_lowerArcs (hn : 1 ≤ n) (hL : IsNestedMatchingLagrangian n μ L)
    (hL' : IsMatchingLagrangian n (lowerArcs μ) L') :
    AreHamiltonianIsotopic (fibre n fun k => (μ k : ℂ)) L L' := by
  -- move the points to symmetric ones, whose Lagrangians agree
  let ν (j : Fin (2 * n)) : ℝ := 2 * j.val + 1 - 2 * n
  have hν : StrictMono ν := fun i j hij => by
    have : (i.val : ℝ) < j.val := Nat.cast_lt.2 hij
    simp only [ν]
    linarith
  have hs : ∀ k, ν k.rev = -ν k := fun k => by
    simp only [ν, Fin.val_rev]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  let t (r : ℝ) (j : Fin (2 * n)) : ℝ := (1 - r) * ν j + r * μ j
  have ht : ContDiff ℝ ∞ t := contDiff_pi.2 fun j => by fun_prop
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (t r) := fun r hr i j hij => by
    have h1 := hν hij
    have h2 := hL.1 hij
    rcases hr.1.eq_or_lt with h3 | h3
    · simp only [t, ← h3]
      linarith
    · have h4 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hr.2)
      have h5 := mul_lt_mul_of_pos_left h2 h3
      simp only [t]
      linarith
  have h0 : t 0 = ν := funext fun j => by simp [t]
  have h1 : t 1 = μ := funext fun j => by simp [t]
  have hu := isMatchingFamily_nestedArcs ht hm
  have hl : IsMatchingFamily (1 / 4) fun r => lowerArcs (t r) :=
    { contDiff := fun k => Complex.conjCLE.contDiff.comp (hu.contDiff k)
      isCrossinglessMatching := fun r hr => isCrossinglessMatching_lowerArcs (hm r hr)
      pos := hu.pos
      straight := fun r hr k => by
        obtain ⟨v, hv⟩ := hu.straight r hr k
        refine ⟨starRingEnd ℂ v, fun s hs => ?_⟩
        have h4 := congrArg (starRingEnd ℂ) (hv s hs)
        simpa [lowerArcs, Complex.conj_ofReal, map_ofNat] using h4 }
  obtain ⟨M, hM⟩ := exists_isNestedMatchingLagrangian hν
  have hM' : IsMatchingLagrangian n (lowerArcs ν) M :=
    (isMatchingLagrangian_symmetric hn hν hs (isCrossinglessMatching_lowerArcs hν)
      (fun k s => congrArg (starRingEnd ℂ) (areSymmetric_nestedArcs hs k s))
      ((endpoints_lowerArcs ν).trans (endpoints_nestedArcs ν))).2
      ((isMatchingLagrangian_symmetric hn hν hs (isCrossinglessMatching_nestedArcs hν)
        (areSymmetric_nestedArcs hs) (endpoints_nestedArcs ν)).1 hM.2)
  have hMc := isCompactExactLagrangian_of_isMatching hn hM.2
  obtain ⟨c, σ, U, -, hU, hc, -⟩ := (isTameFamily_fibreEquation hn).exists_transport
    hu.contDiff_endpoints (fun r hr =>
      FurtherTheory.SymplecticKhovanov.injective_endpoints (hu.isCrossinglessMatching r hr))
    hMc.isCompact (by rw [h0, level_fibreEquation hn]; exact hMc.subset)
  simp only [level_fibreEquation hn] at hU
  have h2 := hu.areHamiltonianIsotopic_transport hn (h0 ▸ hM.2) hU hc (h1 ▸ hL.2)
  have h3 := hl.areHamiltonianIsotopic_transport hn (h0 ▸ hM')
    (by simpa only [endpoints_lowerArcs] using hU) hc (h1 ▸ hL')
  rw [h1, fibre_endpoints_nestedArcs] at h2
  rw [h1, endpoints_lowerArcs, fibre_endpoints_nestedArcs] at h3
  exact h2.symm.trans h3

end Symmetric

section Heights

/-- The real part of the arc `k` of the nested matching. -/
def base (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : ℝ :=
  (1 - s) * μ ⟨n - 1 - k.val, by omega⟩ + s * μ ⟨n + k.val, by omega⟩

theorem hasDerivAt_base (μ : Fin (2 * n) → ℝ) (k : Fin n) (s : ℝ) : HasDerivAt (base μ k)
    (μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩) s :=
  ((((hasDerivAt_id s).const_sub 1).mul_const _).add ((hasDerivAt_id s).mul_const _)).congr_deriv
    (by ring)

/-- Heights over the segments between the points: zero at the ends, constant near the midpoints, and
larger for the outer arcs. -/
structure AreHeights (μ : Fin (2 * n) → ℝ) (h : Fin n → ℝ → ℝ) : Prop where
  contDiff (k : Fin n) : ContDiff ℝ ∞ (h k)
  zero (k : Fin n) : h k 0 = 0
  one (k : Fin n) : h k 1 = 0
  eq_half (k : Fin n) : ∀ s, |s - 1 / 2| < 1 / 4 → h k s = h k (1 / 2)
  lt (k l : Fin n) : k < l → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, base μ k s = base μ l t →
    h k s < h l t

/-- The arcs with the heights `h`. -/
def graph (μ : Fin (2 * n) → ℝ) (h : Fin n → ℝ → ℝ) (k : Fin n) (s : ℝ) : ℂ :=
  ⟨base μ k s, h k s⟩

theorem straight_graph {h : Fin n → ℝ → ℝ} (hh : AreHeights μ h) (k : Fin n) :
    ∃ v : ℂ, ∀ s : ℝ, |s - 1 / 2| < 1 / 4 →
      graph μ h k s = graph μ h k (1 / 2) + (s - 1 / 2) * v :=
  ⟨((μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩ : ℝ) : ℂ), fun s hs => by
    rw [graph, graph, hh.eq_half k s hs]
    have h1 : ((s : ℂ) - 1 / 2) = ((s - 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_mul]
    refine Complex.ext ?_ ?_
    · simp only [base, Complex.add_re, Complex.ofReal_re]
      ring
    · simp⟩

theorem endpoints_graph {h : Fin n → ℝ → ℝ} (hh : AreHeights μ h) :
    endpoints (graph μ h) = endpoints (nestedArcs μ) := funext fun j => by
  rcases Nat.mod_two_eq_zero_or_one j.val with h1 | h1 <;> refine Complex.ext ?_ ?_ <;>
    simp [endpoints, graph, base, h1, hh.zero, hh.one,
      FurtherTheory.SymplecticKhovanov.re_nestedArcs,
      FurtherTheory.SymplecticKhovanov.im_nestedArcs, FurtherTheory.SymplecticKhovanov.arch_zero,
      FurtherTheory.SymplecticKhovanov.arch_one]

theorem contDiff_graph {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p => (⟨f p, g p⟩ : ℂ) := by
  have h1 : (fun p => (⟨f p, g p⟩ : ℂ)) = fun p => (f p : ℂ) + g p * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I _ _
  rw [h1]
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

theorem contDiff_base (μ : Fin (2 * n) → ℝ) (k : Fin n) : ContDiff ℝ ∞ (base μ k) := by
  unfold base
  fun_prop

theorem isCrossinglessMatching_graph (hμ : StrictMono μ) {h : Fin n → ℝ → ℝ}
    (hh : AreHeights μ h) : IsCrossinglessMatching (graph μ h) := by
  have hd : ∀ k : Fin n, μ ⟨n + k.val, by omega⟩ - μ ⟨n - 1 - k.val, by omega⟩ ≠ 0 := fun k =>
    (sub_pos.2 (hμ (Fin.lt_def.2 (by dsimp only; omega)))).ne'
  have hc : ∀ k, ContDiff ℝ ∞ (graph μ h k) := fun k =>
    contDiff_graph (contDiff_base μ k) (hh.contDiff k)
  refine ⟨fun k => ⟨hc k, fun s _ t _ hst => ?_, fun s _ h0 => hd k ?_, ?_⟩, fun k l hkl => ?_⟩
  · have h1 : base μ k s = base μ k t := congrArg Complex.re hst
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (hd k))
    simp only [base] at h1
    linear_combination h1
  · have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (((hc k).differentiable (by simp)) s).hasDerivAt
    rw [h0, map_zero] at h1
    exact (hasDerivAt_base μ k s).unique h1
  · obtain ⟨v, hv⟩ := straight_graph hh k
    exact ⟨v, Metric.eventually_nhds_iff.2 ⟨1 / 4, by norm_num, fun {s} hs => hv s hs⟩⟩
  wlog h2 : k < l generalizing k l
  · exact (this l k hkl.symm (hkl.lt_or_gt.resolve_left h2)).symm
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h3⟩
  exact (hh.lt k l h2 s hs t ht (congrArg Complex.re h3).symm).ne (congrArg Complex.im h3).symm

theorem areHeights_nestedArcs (hμ : StrictMono μ) :
    AreHeights μ fun k s => (nestedArcs μ k s).im := by
  simp only [FurtherTheory.SymplecticKhovanov.im_nestedArcs]
  exact
    { contDiff := fun k => contDiff_const.mul FurtherTheory.SymplecticKhovanov.contDiff_arch
      zero := fun k => by simp [FurtherTheory.SymplecticKhovanov.arch_zero]
      one := fun k => by simp [FurtherTheory.SymplecticKhovanov.arch_one]
      eq_half := fun k s hs => by
        rw [abs_lt] at hs
        rw [FurtherTheory.SymplecticKhovanov.arch_middle ⟨by linarith, by linarith⟩,
          FurtherTheory.SymplecticKhovanov.arch_middle (s := 1 / 2) (by constructor <;> norm_num)]
      lt := fun k l hkl s hs t ht hst => FurtherTheory.SymplecticKhovanov.arch_lt
        (hμ (Fin.lt_def.2 (by dsimp only; omega))) (hμ (Fin.lt_def.2 (by dsimp only; omega)))
        (hμ (Fin.lt_def.2 (by dsimp only; omega))) hs hst }

/-- **The heights do not matter**: arcs with other heights, the outer ones above the inner ones,
have the same Lagrangians up to Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_graph (hn : 1 ≤ n) {h : Fin n → ℝ → ℝ} (hh : AreHeights μ h)
    (hL : IsMatchingLagrangian n (graph μ h) L) (hL' : IsNestedMatchingLagrangian n μ L') :
    AreHamiltonianIsotopic (fibre n fun k => (μ k : ℂ)) L L' := by
  have hh' := areHeights_nestedArcs hL'.1
  let H (r : ℝ) (k : Fin n) (s : ℝ) : ℝ := (1 - r) * h k s + r * (nestedArcs μ k s).im
  have hH : ∀ r ∈ Icc (0 : ℝ) 1, AreHeights μ (H r) := fun r hr =>
    { contDiff := fun k => (contDiff_const.mul (hh.contDiff k)).add
        (contDiff_const.mul (hh'.contDiff k))
      zero := fun k => by simp only [H, hh.zero, hh'.zero, mul_zero, add_zero]
      one := fun k => by simp only [H, hh.one, hh'.one, mul_zero, add_zero]
      eq_half := fun k s hs => by simp only [H, hh.eq_half k s hs, hh'.eq_half k s hs]
      lt := fun k l hkl s hs t ht hst => by
        have h1 := hh.lt k l hkl s hs t ht hst
        have h2 := hh'.lt k l hkl s hs t ht hst
        rcases hr.1.eq_or_lt with h3 | h3
        · simp only [H, ← h3]
          linarith
        · have h4 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hr.2)
          have h5 := mul_lt_mul_of_pos_left h2 h3
          simp only [H]
          linarith }
  have hF : FurtherTheory.SymplecticKhovanov.IsMatchingFamily (1 / 4) fun r => graph μ (H r) :=
    { contDiff := fun k => contDiff_graph ((contDiff_base μ k).comp contDiff_snd)
        (((contDiff_const.sub contDiff_fst).mul ((hh.contDiff k).comp contDiff_snd)).add
          (contDiff_fst.mul ((hh'.contDiff k).comp contDiff_snd)))
      isCrossinglessMatching := fun r hr => isCrossinglessMatching_graph hL'.1 (hH r hr)
      pos := by norm_num
      straight := fun r hr k => straight_graph (hH r hr) k }
  have h0 : graph μ (H 0) = graph μ h := by simp [H]
  have h1 : graph μ (H 1) = nestedArcs μ := by
    funext k s
    exact Complex.ext (FurtherTheory.SymplecticKhovanov.re_nestedArcs μ k s).symm
      (by simp [H, graph])
  have h2 := hF.areHamiltonianIsotopic (L := L) (L' := L') hn
    (fun r hr => (endpoints_graph (hH r hr)).trans
      (endpoints_graph (hH 0 (left_mem_Icc.2 zero_le_one))).symm) (by rwa [h0])
    (by rw [h1]; exact hL'.2)
  rwa [endpoints_graph (hH 0 (left_mem_Icc.2 zero_le_one)),
    FurtherTheory.SymplecticKhovanov.fibre_endpoints_nestedArcs] at h2

end Heights

end SymplecticKhovanov.MatchingSanity

end
