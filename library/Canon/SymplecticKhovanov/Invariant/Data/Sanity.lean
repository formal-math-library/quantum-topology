/-
Tests of the monodromy and of the data of symplectic Khovanov cohomology.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport.Sanity
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.DehnTwist.NotIdentity
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.HalfPlane
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.NaiveTransport
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.RotatingPoints
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Turning
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Cohomology
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Matching
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.RingCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Assembly
import Canon.Lemmas.SymplecticKhovanov.InvariantModels.NoStrands
import Canon.Lemmas.SymplecticKhovanov.IsotopicImage
import Canon.SymplecticKhovanov.Braid.Sanity
import Canon.SymplecticKhovanov.Invariant.Data
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.TurnedData

/-!
# Tests of the data of symplectic Khovanov cohomology

* Monodromy: of finitely many points that turn about the origin it is the turn, in the sense of the
  path; over a constant plane the translations are monodromies, and every monodromy is on discs the
  end of a Hamiltonian flow; an open path has none.
* On the fibre of one arc the monodromy of the half twist of the two points, a loop of the
  generator, is a Dehn twist: minus the identity on the sphere of the matching.  The identity is
  none, and all monodromies agree on the sphere up to a Hamiltonian flow.
* All data, on any number of strands: every braid has data over all increasing points, both
  Lagrangians lie in the fibre, the generators come from them, and the grading of the image is
  continued from that of the Lagrangian.  The loop has the writhe of the braid; it permutes the
  first half of the eigenvalues as the braid does its strands and brings each of the others back.
* Two strands: the Floer cohomology is that of a product of two spheres for the trivial braid, and
  that of one sphere for a generator and its inverse, with other degrees for each.  So one crossing
  of the first two points moves the Lagrangian of the nested matching, up to isotopy; it would keep
  that of the matching of neighbours.
* One strand and none: the Lagrangian of all data is the sphere of Hermitian matrices, or the point,
  and the Floer cohomology is that of the sphere or of the point.
* Two points that turn and turn back: the grading grows by the angle over `π` on the way.
-/

noncomputable section

namespace SymplecticKhovanov.InvariantTest

open Set EmbeddedKahler Braid
open HeegaardFloer (CoherentOrientation)
open Models

attribute [local instance] subsingleton_slice_zero

/-! ### Monodromy -/

open KhovanovStudies.SymplecticKhovanov in
/-- **Turning points:** finitely many points of the plane turn about the origin, back into
themselves.  The monodromies of this path are the exact symplectomorphisms that turn every point by
the whole angle, in the sense of the path. -/
theorem isMonodromy_rotating_iff {S : Set ℂ} (hS : S.Finite) {a : ℝ}
    (ha : (fun z => z * spin a 1) '' S = S) {Φ : ℂ → ℂ} :
    IsMonodromy (rotating S a) Φ ↔ IsExactSymplectomorphism S Φ ∧ ∀ y ∈ S, Φ y = y * spin a 1 := by
  refine ⟨fun h => ⟨rotating_zero S a ▸ h.2.1, fun y => eq_mul_of_isMonodromy_turn hS h⟩,
    fun ⟨h, he⟩ => ⟨ha.trans (rotating_zero S a).symm, (rotating_zero S a).symm ▸ h, fun R => ?_⟩⟩
  obtain ⟨N, hN⟩ := (hS.image fun z : ℂ => ‖z‖ ^ 2 / 4).bddAbove
  have hR := le_max_right N (R ^ 2 / 4)
  refine ⟨max N (R ^ 2 / 4) + 1, 1, spinning a, fun _ _ => 0, fun _ y => y, by linarith,
    isRescaledTransport_image_mul hS (contDiff_spin a) (spin_zero a) (norm_spin a)
      (by linarith [sq_nonneg R]) fun z hz => ?_, SeidelSmith.isHamiltonianFlow_id
      (isSymplecticSubmanifold_finite (hS.image _)), fun y hy => ?_⟩
  · exact ((hN (mem_image_of_mem _ hz)).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  · simp [spinning, he y (rotating_zero S a ▸ hy.1)]

open KhovanovStudies.SymplecticKhovanov in
/-- Over a constant plane the translations are monodromies. -/
theorem isMonodromy_translation (v : ℂ) :
    IsMonodromy (fun _ => (univ : Set ℂ)) fun y => y + v := by
  refine ⟨rfl, EmbeddedKahler.Sanity.isExactSymplectomorphism_translation v, fun R => ?_⟩
  obtain ⟨H, Ψ, hΨ, h⟩ := isRegularFibre_univ.exists_compact_flow
    (EmbeddedKahler.Sanity.isExactHamiltonianIsotopy_translation v) (isCompact_closedBall 0 R)
    (subset_univ _)
  refine ⟨max (R ^ 2 / 4) 1, 1, radial, H, Ψ, le_max_left _ _,
    isRescaledTransport_radial (lt_max_of_lt_right one_pos), hΨ, fun y hy => ?_⟩
  rw [radial_two, h y hy.2 1 (right_mem_Icc.2 zero_le_one)]
  simp

/-- A monodromy of a constant plane is on each disc the time one map of a Hamiltonian flow. -/
theorem isMonodromy_plane_flow {Φ : ℂ → ℂ} (h : IsMonodromy (fun _ => (univ : Set ℂ)) Φ) (R : ℝ) :
    ∃ H Ψ, IsHamiltonianFlow (univ : Set ℂ) H Ψ ∧ EqOn (Ψ 1) Φ (Metric.closedBall 0 R) := by
  obtain ⟨c, σ, U, H, Ψ, hc, hU, hΨ, he⟩ := h.2.2 R
  refine ⟨H, Ψ, hΨ, fun y hy => ?_⟩
  have h1 := he y ⟨mem_univ y, hy⟩
  have hy' : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) (by simpa using hy) 2
  rwa [(EmbeddedKahler.TransportSanity.transport_end c σ U hU y (by linarith)).2] at h1

open KhovanovStudies.SymplecticKhovanov in
/-- The Dehn twist: two opposite points that turn clockwise by half a turn are a loop of Artin's
generator, and their monodromy on the fibre of one arc carries every point of the Lagrangian of
the matching to its negative, and some point to another. -/
theorem exists_isMonodromy_dehnTwist :
    ∃ (γ : ℝ → Fin 2 → ℂ) (Φ : Slice 1 → Slice 1),
      IsBraidLoop (![-1, 1] : Fin 2 → ℝ) (BraidGroup.σ ⟨0, Nat.one_pos⟩) γ ∧
      IsMonodromy (fun s => fibre 1 (γ s)) Φ ∧
      (∀ L, IsNestedMatchingLagrangian 1 (![-1, 1] : Fin 2 → ℝ) L → ∀ y ∈ L, Φ y = -y) ∧
      ∃ y, Φ y ≠ y := by
  obtain ⟨Φ, hΦ, h⟩ := exists_isMonodromy_halfTwist exp_neg_pi_mul_I
  refine ⟨_, Φ, isBraidLoop_halfTwist, hΦ, fun L hL y hy => h y ?_, ?_⟩
  · have h2 : ((-1 : ℝ) - 1) ^ 2 / 2 = 2 := by norm_num
    exact h2 ▸ (isNestedMatchingLagrangian_one_iff (by norm_num) L).1 hL ▸ hy
  · obtain ⟨y, hy, hne⟩ := exists_neg_ne
    exact ⟨y, (h y hy).trans_ne hne⟩

open KhovanovStudies.SymplecticKhovanov in
/-- Along the loop of the generator that exchanges the two points the identity of the fibre of one
arc is no monodromy. -/
theorem not_isMonodromy_generator_id :
    ∃ γ : ℝ → Fin 2 → ℂ,
      IsBraidLoop (![-1, 1] : Fin 2 → ℝ) (BraidGroup.σ ⟨0, Nat.one_pos⟩) γ ∧
      ¬ IsMonodromy (fun s => fibre 1 (γ s)) id :=
  ⟨_, isBraidLoop_halfTwist, not_isMonodromy_halfTwist_id exp_neg_pi_mul_I⟩

open KhovanovStudies.SymplecticKhovanov in
/-- The image of the sphere under the monodromy of the half twist is well defined up to isotopy:
every monodromy carries it to its image under a Hamiltonian flow. -/
theorem exists_flow_monodromy_generator :
    ∃ γ : ℝ → Fin 2 → ℂ,
      IsBraidLoop (![-1, 1] : Fin 2 → ℝ) (BraidGroup.σ ⟨0, Nat.one_pos⟩) γ ∧
      ∀ Φ, IsMonodromy (fun s => fibre 1 (γ s)) Φ →
        ∃ H Ψ, IsHamiltonianFlow (fibre 1 (γ 0)) H Ψ ∧
          ∀ y ∈ realSphere (E := Slice 1) adjointMap 2, Ψ 1 (-y) = Φ y :=
  ⟨_, isBraidLoop_halfTwist, fun _ => exists_flow_image_eq_of_isMonodromy exp_neg_pi_mul_I⟩

open KhovanovStudies.SymplecticKhovanov in
/-- An open path, such as that of a point turning by half a turn, has no monodromy. -/
theorem not_isMonodromy_open (Φ : ℂ → ℂ) : ¬ IsMonodromy (rotating {1} Real.pi) Φ := fun h => by
  have := h.1
  simp [rotating, spin] at this
  norm_num at this

open KhovanovStudies.SymplecticKhovanov in
/-- An embedding of the plane into a half plane that is a Hamiltonian flow on every disc is no
monodromy of a constant plane, because it is not onto. -/
theorem not_isMonodromy_toHalfPlane :
    ¬ IsMonodromy (fun _ => (univ : Set ℂ)) (toHalfPlane 1) := fun h => by
  obtain ⟨z, -, hz⟩ := h.2.1.bijOn.surjOn (mem_univ 0)
  exact (toHalfPlane_re_pos z).ne' (congrArg Complex.re hz)

/-! ### All data -/

/-- Every braid has data, over all increasing points of the line with sum zero. -/
theorem exists_data {n : ℕ} (hn : 1 ≤ n) {t : Fin (2 * n) → ℝ} (ht : StrictMono t)
    (h0 : ∑ k, t k = 0) (β : BraidGroup n) : ∃ D : InvariantData n β, D.points = t :=
  SeidelSmith.exists_invariantData hn ht h0 β

/-- The Lagrangian is carried along the loop of the braid: at each time its points lie over the
eigenvalues of that time, from those of the start on. -/
theorem transport_mem_fibre {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) {y : Slice n}
    (hy : y ∈ D.lagrangian) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.transport y 0 = y ∧ D.transport y s ∈ fibre n (D.loop s) := by
  have h0 : y ∈ fibre n (D.loop 0) := by
    rw [D.isBraidLoop.1.2.1]
    exact (FurtherTheory.SymplecticKhovanov.isExactPath_of_isNested
      D.isNestedMatchingLagrangian).mapsTo 0 (left_mem_Icc.2 zero_le_one) hy
  exact ⟨D.isRescaledTransport.start y h0 (D.norm_sq_le_radius y hy),
    (D.isRescaledTransport.isTransportLine y h0 (D.norm_sq_le_radius y hy) s hs).1⟩

/-- The Lagrangian and its image lie in the fibre over the eigenvalues. -/
theorem lagrangians_subset_fibre {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) :
    D.lagrangian ⊆ fibre n (fun k => (D.points k : ℂ)) ∧
      (fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian ⊆
        fibre n fun k => (D.points k : ℂ) := by
  obtain ⟨-, h0, h1, hs⟩ := D.isBraidLoop.1
  have hL (y) (hy : y ∈ D.lagrangian) : y ∈ fibre n (D.loop 0) := by
    have h := transport_mem_fibre D hy (left_mem_Icc.2 zero_le_one)
    exact h.1 ▸ h.2
  refine ⟨fun y hy => h0 ▸ hL y hy, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h := (D.isRescaledTransport.isLiouvilleLine y (hL y hy) (D.norm_sq_le_radius y hy)
    (1 + D.rescaling) ⟨by linarith [D.isRescaledTransport.rescaling_pos], le_rfl⟩).1
  rwa [SeidelSmith.fibre_eq_of_range_eq (Complex.ofReal_injective.comp D.strictMono.injective)
    (hs 1 ⟨zero_le_one, le_rfl⟩).1 h1] at h

/-- Two gradings of one Lagrangian differ at every point by an integer. -/
theorem exists_grading_eq_add {n : ℕ} {β β' : BraidGroup n} (D : InvariantData n β)
    (D' : InvariantData n β') (h : D'.lagrangian = D.lagrangian) {y : Slice n}
    (hy : y ∈ D.lagrangian) : ∃ m : ℤ, D'.grading y = D.grading y + m := by
  have h' := D'.isGrading.2 y (h ▸ hy)
  rw [h] at h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (GradingTest.squaredPhase_unique _ _ _ _ h' (D.isGrading.2 y hy))
  refine ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_⟩
  linear_combination hm

/-- The grading of the image is continued from that of the Lagrangian: data with one Lagrangian
and one transport whose gradings differ by an integer differ by it on the image. -/
theorem imageGrading_continued {n : ℕ} {β : BraidGroup n} (D D' : InvariantData n β)
    (hL : D'.lagrangian = D.lagrangian) (hU : D'.transport = D.transport)
    (hσ : D'.rescaling = D.rescaling) (m : ℤ)
    (hθ : ∀ y ∈ D.lagrangian, D'.grading y = D.grading y + m) :
    ∀ y ∈ D.lagrangian, D'.imageGrading (D.transport y (1 + D.rescaling)) =
      D.imageGrading (D.transport y (1 + D.rescaling)) + m := by
  intro y hy
  have hy' : y ∈ D'.lagrangian := hL ▸ hy
  have hpos : (0 : ℝ) ≤ 1 + D.rescaling := by linarith [D.isRescaledTransport.rescaling_pos]
  have e' := D'.imageGrading_eq y hy'
  rw [hU, hσ] at e'
  rw [e', D.imageGrading_eq y hy]
  have hc' := D'.continuousOn_transportedGrading
  rw [hL, hσ] at hc'
  have hline : ∀ g : Slice n → ℝ → ℝ,
      ContinuousOn (Function.uncurry g) (D.lagrangian ×ˢ Icc 0 (1 + D.rescaling)) →
      ContinuousOn (g y) (Icc 0 (1 + D.rescaling)) := fun g hg =>
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hy, hs⟩
  have h := eq_of_integer_valued
    (f := fun s => D'.transportedGrading y s - D.transportedGrading y s) isPreconnected_Icc
    ((hline _ hc').sub (hline _ D.continuousOn_transportedGrading)) (fun s hs => ?_)
    (a := 1 + D.rescaling) (b := 0) ⟨hpos, le_rfl⟩ ⟨le_rfl, hpos⟩
  · simp only [D.transportedGrading_zero y hy, D'.transportedGrading_zero y hy', hθ y hy] at h
    linarith
  · have h' := D'.hasSquaredPhase y hy' s (by rwa [hσ])
    rw [hU, hL] at h'
    obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (GradingTest.squaredPhase_unique _ _ _ _ h'
      (D.hasSquaredPhase y hy s hs))
    refine ⟨p, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_⟩
    linear_combination hp

/-- A braid of the loop of any data has the writhe of `β`. -/
theorem exponentSum_eq_of_isBraidLoop {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)
    {b : BraidGroup (2 * n)} (h : IsBraidLoop D.points b D.loop) :
    BraidGroup.exponentSum (2 * n) b = BraidGroup.exponentSum n β := by
  rw [BraidTest.braidLoop_unique _ _ _ _ h D.isBraidLoop, BraidTest.addTrivialStrands_exponentSum]

/-- The added strands are not permuted. -/
theorem toPerm_addTrivialStrands_rest (n : ℕ) (b : BraidGroup n) (k : Fin n) :
    BraidGroup.toPerm (2 * n) (addTrivialStrands n b) ⟨n + k, by omega⟩ = ⟨n + k, by omega⟩ := by
  obtain ⟨w, rfl⟩ := BraidGroup.mk_surjective n b
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [BraidGroup.mk_of, BraidTest.addTrivialStrands_σ, BraidGroup.toPerm, BraidGroup.lift_σ]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))
  | inv_of i hi => rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hi]
  | mul v w hv hw => simp only [map_mul, Equiv.Perm.mul_apply, hw, hv]

/-- The braid moves the first half of the eigenvalues: the loop of all data ends with these in the
order of the strands of the braid, and each of the others comes back to its place. -/
theorem loop_one {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) (k : Fin n) :
    D.loop 1 (Fin.castLE (by omega) k) =
        D.points (Fin.castLE (by omega) (BraidGroup.toPerm n β k)) ∧
      D.loop 1 ⟨n + k, by omega⟩ = D.points ⟨n + k, by omega⟩ := by
  constructor
  · rw [BraidTest.braidLoop_perm D.isBraidLoop, BraidTest.toPerm_addTrivialStrands]
  · rw [BraidTest.braidLoop_perm D.isBraidLoop, toPerm_addTrivialStrands_rest]

/-- Every generator lies on the Lagrangian and comes, by the perturbation, from its transport. -/
theorem generator_mem {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) (x : D.floer.Generator) :
    D.floer.ι x ∈ D.lagrangian ∧
      ∃ y ∈ D.lagrangian, D.floer.flow 1 (D.transport y (1 + D.rescaling)) = D.floer.ι x := by
  obtain ⟨hx, _, ⟨y, hy, rfl⟩, hzx⟩ := x.2
  exact ⟨hx, y, hy, hzx⟩

/-! ### One strand -/

/-- For one strand the eigenvalues are a positive number and its negative. -/
theorem points_one_strand {β : BraidGroup 1} (D : InvariantData 1 β) :
    D.points 0 = -D.points 1 ∧ 0 < D.points 1 := by
  have h := Fin.sum_univ_two D.points ▸ D.sum_eq_zero
  have hlt : D.points 0 < D.points 1 := D.strictMono Fin.zero_lt_one
  constructor <;> linarith

open KhovanovStudies.SymplecticKhovanov in
/-- For one strand the Lagrangian of all data is the sphere of Hermitian matrices in the fibre. -/
theorem lagrangian_one_strand {β : BraidGroup 1} (D : InvariantData 1 β) {y : Slice 1} :
    y ∈ D.lagrangian ↔ y ∈ fibre 1 (fun k => (D.points k : ℂ)) ∧
      (y.1 (0, 0, 0)).im = 0 ∧ y.1 (0, 1, 0) = starRingEnd ℂ (y.1 (0, 0, 1)) := by
  have h : ((D.points 0 : ℂ) - D.points 1) ^ 2 / 2 = ((D.points 0 - D.points 1) ^ 2 / 2 : ℝ) := by
    push_cast
    ring
  rw [(isNestedMatchingLagrangian_one_iff (D.strictMono (by decide)) _).1
    D.isNestedMatchingLagrangian, fibre_one, ← adjointMap_eq_self_iff, h]
  exact and_comm

open KhovanovStudies.SymplecticKhovanov in
/-- For one strand the Floer cohomology of all data is the cohomology of the 2-sphere. -/
theorem floerCohomology_one_strand {β : BraidGroup 1} (D : InvariantData 1 β) (k : ℤ) :
    (k = 0 ∨ k = 2 → Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (D.floer.cohomology k)) :=
  floer_cohomology_one D k

/-- **Two points that turn and turn back:** data whose loop turns the two eigenvalues by the angles
`π s (1 - s)`.  Transport turns the sphere with them, and on the way the continued grading is larger
than that of the start by the angle over `π`. -/
theorem exists_turned_data :
    ∃ D : InvariantData 1 (1 : BraidGroup 1), ∀ y ∈ D.lagrangian, ∀ s ∈ Icc (0 : ℝ) 1,
      D.transport y s = Circle.exp (Real.pi * (s * (1 - s))) • y ∧
        D.transportedGrading y s = D.grading y + s * (1 - s) := by
  obtain ⟨D, h⟩ := KhovanovStudies.SymplecticKhovanov.exists_invariantData_turned
    (φ := fun s => Real.pi * (s * (1 - s))) (by fun_prop) (by simp) (by simp)
  refine ⟨D, fun y hy s hs => ⟨(h y hy s hs).1, (h y hy s hs).2.trans ?_⟩⟩
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-! ### Two strands -/

/-- Over a field the homology of two disjoint circles has the dimensions one, two and one. -/
theorem finrank_homology_unlink_two (F : Type) [Field F]
    (o : (Diagram.Example.unlink 2).Orientation) (i j : ℤ) :
    Module.Finite F (KhovanovB.homology F (Diagram.Example.unlink 2) o i j) ∧
    Module.finrank F (KhovanovB.homology F (Diagram.Example.unlink 2) o i j) =
      if i = 0 ∧ (j = 2 ∨ j = -2) then 1 else if i = 0 ∧ j = 0 then 2 else 0 := by
  obtain ⟨⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := KhovanovB.HomologySanity.homology_unlink_two F o
  split_ifs with h h'
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · exact ⟨.equiv e3.symm, by simp [e3.finrank_eq]⟩
    · exact ⟨.equiv e1.symm, by simp [e1.finrank_eq]⟩
  · obtain ⟨rfl, rfl⟩ := h'
    exact ⟨.equiv e2.symm, by simp [e2.finrank_eq]⟩
  · have := KhovanovB.HomologySanity.homology_unlink_two_eq_zero F o i j
      (by simp only [ne_eq, Prod.mk.injEq]; omega)
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- Two strands at rest: over a field of characteristic zero the Floer cohomology of all data is
that of a product of two spheres, of dimension one, two and one in the degrees `0`, `2` and `4`. -/
theorem finrank_cohomologyOver_rest (F : Type) [Field F] [CharZero F]
    (D : InvariantData 2 (1 : BraidGroup 2))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) :
    Module.finrank F (D.floer.cohomologyOver F o k) =
      if k = 0 ∨ k = 4 then 1 else if k = 2 then 2 else 0 := by
  let w : List (Fin (2 - 1) × Bool) := []
  have key : ∀ β, BraidGroup.mk 2 (FreeGroup.mk w) = β → ∀ (D : InvariantData 2 β)
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet),
      Module.finrank F (D.floer.cohomologyOver F o k) =
        if k = 0 ∨ k = 4 then 1 else if k = 2 then 2 else 0 := by
    rintro _ rfl D o
    obtain ⟨e⟩ := nonempty_cohomologyOver_equiv_of_word (F := F) one_le_two w D o (k - 2)
    have hk : floerDegree (BraidGroup.mk 2 (FreeGroup.mk w)) (k - 2) = k := by
      rw [floerDegree, show (FreeGroup.mk w : FreeGroup (Fin (2 - 1))) = 1 from rfl]
      simp
    change D.floer.cohomologyOver F o (floerDegree _ (k - 2)) ≃ₗ[F] _ at e
    rw [hk] at e
    let u : (Diagram.Example.unlink 2).Orientation :=
      ⟨fun _ => true, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
    have f (i : ℤ) := (KhovanovB.HomologySanity.homology_isoCarrying_diagram F
      (Diagram.Example.unlink 2) (closureDiagram w) u (closureOrientation w) (by decide +kernel) i
      (i - (k - 2))).some
    have h (i : ℤ) := finrank_homology_unlink_two F u i (i - (k - 2))
    have (i : ℤ) := (h i).1
    have (i : ℤ) := Module.Finite.equiv (f i).symm
    rw [e.finrank_eq, Module.finrank_directSum_of_subsingleton _ {0} fun i hi => ?_,
      Finset.sum_singleton, (f 0).finrank_eq, (h 0).2]
    · split_ifs <;> omega
    · rw [← Module.finrank_zero_iff (R := F), (f i).finrank_eq, (h i).2, if_neg, if_neg] <;>
        simp_all
  exact key 1 (map_one _) D o

/-- One crossing on two strands, with the unknot as closure: over every ring the Floer cohomology of
all data is that of the sphere, from the degree `2` on for a generator (`b = true`) and from the
degree `0` on for its inverse. -/
theorem floerCohomologyOver_generator {b : Bool}
    (D : InvariantData 2 (BraidGroup.mk 2 (FreeGroup.mk [(0, b)]))) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) {m : ℤ}
    (hm : m = if b then 2 else 0) (k : ℤ) :
    (k = m ∨ k = m + 2 → Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] R)) ∧
      (k ≠ m → k ≠ m + 2 → Subsingleton (D.floer.cohomologyOver R o k)) :=
  KhovanovStudies.SymplecticKhovanov.floer_cohomologyOver_generator D R o hm k

/-- The trivial braid keeps the Lagrangian, up to a Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_rest {n : ℕ} (hn : 1 ≤ n) (D : InvariantData n (1 : BraidGroup n)) :
    AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ)) D.lagrangian
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) :=
  SeidelSmith.areHamiltonianIsotopic_image_one hn D

/-- **One crossing moves the Lagrangian** of the nested matching: no Hamiltonian isotopy carries it
to its image.  (The half turn of the first two points keeps the matching of neighbours.) -/
theorem not_areHamiltonianIsotopic_generator {b : Bool}
    (D : InvariantData 2 (BraidGroup.mk 2 (FreeGroup.mk [(0, b)]))) :
    ¬ AreHamiltonianIsotopic (fibre 2 fun k => (D.points k : ℂ)) D.lagrangian
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := fun h => by
  obtain ⟨D₀, -⟩ := SeidelSmith.exists_invariantData one_le_two D.strictMono D.sum_eq_zero 1
  obtain ⟨o⟩ := SeidelSmith.nonempty_orientations one_le_two D
  obtain ⟨o₀⟩ := SeidelSmith.nonempty_orientations one_le_two D₀
  obtain ⟨m, hm⟩ := SeidelSmith.exists_cohomologyOver_equiv_of_isotopic one_le_two D h D₀
  obtain ⟨e⟩ := hm ℚ o o₀ (2 - m)
  have h2 := finrank_cohomologyOver_rest ℚ D₀ o₀ (2 - m + m)
  rw [e.finrank_eq, if_neg (by omega), if_pos (by omega)] at h2
  obtain ⟨h3, h4⟩ := floerCohomologyOver_generator D ℚ o rfl (2 - m)
  by_cases hk : 2 - m = (if b then 2 else 0) ∨ 2 - m = (if b then 2 else 0) + 2
  · obtain ⟨e'⟩ := h3 hk
    simp [e'.finrank_eq] at h2
  · have := h4 (fun h => hk (.inl h)) fun h => hk (.inr h)
    simp [Module.finrank_zero_of_subsingleton] at h2

/-! ### No strands -/

/-- The Lagrangian of no arcs is the point. -/
theorem lagrangian_empty {β : BraidGroup 0} (D : InvariantData 0 β) : D.lagrangian = univ :=
  D.isNestedMatchingLagrangian.2

/-- Transport keeps an integral grading. -/
theorem imageGrading_eq_grading {β : BraidGroup 0} (D : InvariantData 0 β) :
    D.imageGrading 0 = D.grading 0 := by
  have h0 : (0 : Slice 0) ∈ D.lagrangian := by simp [lagrangian_empty]
  rw [← D.transportedGrading_zero 0 h0,
    show (0 : Slice 0) = D.transport 0 (1 + D.rescaling) from Subsingleton.elim _ _,
    D.imageGrading_eq 0 h0, show D.transport 0 (1 + D.rescaling) = 0 from Subsingleton.elim _ _]
  exact transported_eq h0 (by linarith [D.isRescaledTransport.rescaling_pos])
    D.continuousOn_transportedGrading fun s hs => D.hasSquaredPhase 0 h0 s hs

/-- There are data for no strands. -/
theorem nonempty_invariantData_empty : Nonempty (InvariantData 0 (1 : BraidGroup 0)) :=
  ⟨emptyData 0⟩

/-- The Floer cohomology of all data for no strands is `ℤ/2` in degree zero and vanishes in the
others. -/
theorem floerCohomology_empty {β : BraidGroup 0} (D : InvariantData 0 β) (k : ℤ) :
    (k = 0 → Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → Subsingleton (D.floer.cohomology k)) := by
  have h0 : (0 : Slice 0) ∈ D.lagrangian := by simp [lagrangian_empty]
  have h := cohomology_point D.floer rfl fibreVolume_zero (by simp [fibre_zero]) h0
    ⟨0, h0, Subsingleton.elim _ _⟩ k
  simp only [imageGrading_eq_grading, sub_self, Int.cast_eq_zero] at h
  exact ⟨h.1, fun hk => h.2 (Int.cast_ne_zero.2 hk)⟩

end SymplecticKhovanov.InvariantTest

end
