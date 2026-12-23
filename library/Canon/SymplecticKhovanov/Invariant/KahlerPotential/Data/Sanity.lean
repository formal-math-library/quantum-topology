/-
Tests of the monodromy and of the data of symplectic Khovanov cohomology for a potential.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading.Sanity
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Uniqueness
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.RotatingPoints
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FinitePoints
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FlatFloer
import Canon.Lemmas.SymplecticKhovanov.Potential.DataExist
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatComparison
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatMatching
import Canon.Lemmas.SymplecticKhovanov.Potential.Monodromy
import Canon.SymplecticKhovanov.Braid.Sanity
import Canon.SymplecticKhovanov.Invariant.GradedCohomology.Sanity
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Data

/-!
# Tests of symplectic Khovanov cohomology for a potential

* The monodromies of finitely many points do not depend on the potential: turning points are turned.
* For the potentials of the source every loop has a monodromy, unique up to isotopy, and every braid
  has data.  Over fields of characteristic zero the cohomology is the Khovanov homology of the
  closed braid.
* For the potential `‖y‖² / 4` monodromies, data and cohomology are those of the Hermitian metric.
  So the unknot and the trefoil have their known cohomology.
* For no strands, where all potentials are flat, the cohomology is that of the empty link.
-/

namespace KahlerPotential.DataTest

open Braid CategoryTheory EmbeddedKahler Set SymplecticKhovanov
open HeegaardFloer (CoherentOrientation)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → Set E} {f : E → E}

/-! ### Monodromy -/

/-- For the flat potential the monodromies are the flat ones. -/
theorem isMonodromy_flat_iff [CompleteSpace E] :
    KahlerPotential.IsMonodromy (fun y => ‖y‖ ^ 2 / 4) F f ↔
      SymplecticKhovanov.IsMonodromy F f := by
  refine and_congr_right fun _ => and_congr isExactSymplectomorphism_flat
    ⟨fun h R => ?_, fun h R => ?_⟩
  · obtain ⟨c, σ, U, H, Θ, hc, hU, hΘ, he⟩ := h (R ^ 2 / 4)
    refine ⟨c, σ, U, H, Θ, hc, isRescaledTransport_flat_iff.1 hU, isHamiltonianFlow_flat.1 hΘ,
      fun y hy => he y ⟨hy.1, ?_⟩⟩
    have := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy.2) 2
    exact (div_le_div_iff_of_pos_right four_pos).2 this
  · obtain ⟨c, σ, U, H, Θ, hc, hU, hΘ, he⟩ := h (2 * √R)
    rw [mul_pow] at hc
    refine ⟨c, σ, U, H, Θ, ?_, isRescaledTransport_flat_iff.2 hU, isHamiltonianFlow_flat.2 hΘ,
      fun y hy => he y ⟨hy.1, mem_closedBall_zero_iff.2 ?_⟩⟩
    · rcases le_total 0 R with h0 | h0
      · rw [Real.sq_sqrt h0] at hc
        linarith
      · exact h0.trans hU.level_pos.le
    · have h1 : (‖y‖ / 2) ^ 2 ≤ R := by
        have : ‖y‖ ^ 2 / 4 ≤ R := hy.2
        linarith
      linarith [Real.le_sqrt_of_sq_le h1]

/-- The monodromies of finitely many points do not depend on the potential. -/
theorem isMonodromy_iff_of_finite {Φ : E → ℝ} (hΦ : IsKahlerPotential Φ)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).Finite) :
    KahlerPotential.IsMonodromy Φ F f ↔ SymplecticKhovanov.IsMonodromy F f := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ht (s) (hs : s ∈ Icc (0 : ℝ) 1) (y w : E) (hw : w ∈ tangent (F s) y) : w = 0 := by
    rwa [SymplecticKhovanov.Models.tangent_finite (hF s hs), Submodule.mem_bot] at hw
  have hb {g g' : E → ℝ} {a : ℝ} (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, g y < a)
      (hc : IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ g p.2 ≤ a})
      (hg' : Continuous g') : ∃ N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, g' y ≤ N := by
    obtain ⟨N, hN⟩ := (hc.image (hg'.comp continuous_snd)).bddAbove
    exact ⟨N, fun s hs y hy => hN ⟨(s, y), ⟨hs, hy, (hg s hs y hy).le⟩, rfl⟩⟩
  refine and_congr_right fun _ => and_congr (isExactSymplectomorphism_iff_of_finite (hF 0 h0)
    hΦ.contDiff) ⟨fun h R => ?_, fun h R => ?_⟩
  · obtain ⟨a, _, _, _, _, -, hU, -⟩ := h 0
    have ha (s) (hs : s ∈ Icc (0 : ℝ) 1) (y) (hy : y ∈ F s) : Φ y < a :=
      hU.critical_lt s hs y hy fun w hw => by simp [ht s hs y w hw]
    obtain ⟨N, hN⟩ := hb ha (hU.isCompact_sublevel a) (g' := fun y => ‖y‖ ^ 2 / 4) (by fun_prop)
    obtain ⟨c, σ, U, H, Θ, hc, hU, hΘ, he⟩ := h a
    refine ⟨max N (R ^ 2 / 4) + 1, σ, U, H, Θ, (le_max_right _ _).trans (lt_add_one _).le,
      (isRescaledTransport_iff_of_finite hF hΦ hU.level_pos ?_ fun s hs y hy =>
        ⟨(ha s hs y hy).trans_le hc, (hN s hs y hy).trans_lt ?_⟩).1 hU,
      (isHamiltonianFlow_iff_of_finite (hF 0 h0) hΦ.contDiff).1 hΘ,
      fun y hy => he y ⟨hy.1, (ha 0 h0 y hy.1).le⟩⟩
    · have := le_max_right N (R ^ 2 / 4)
      positivity
    · exact (le_max_left _ _).trans_lt (lt_add_one _)
  · obtain ⟨a, _, _, _, _, -, hU, -⟩ := h 0
    have ha (s) (hs : s ∈ Icc (0 : ℝ) 1) (y) (hy : y ∈ F s) : ‖y‖ ^ 2 / 4 < a :=
      hU.critical_lt s hs y hy fun w hw => by simp [ht s hs y w hw]
    obtain ⟨N, hN⟩ := hb ha (hU.isCompact_sublevel a) hΦ.contDiff.continuous
    obtain ⟨c, σ, U, H, Θ, hc, hU', hΘ, he⟩ := h (2 * √a)
    rw [mul_pow, Real.sq_sqrt hU.level_pos.le] at hc
    refine ⟨max N (max R 0) + 1, σ, U, H, Θ, ?_,
      (isRescaledTransport_iff_of_finite hF hΦ ?_ hU'.level_pos fun s hs y hy =>
        ⟨(hN s hs y hy).trans_lt ?_, (ha s hs y hy).trans_le (by linarith)⟩).2 hU',
      (isHamiltonianFlow_iff_of_finite (hF 0 h0) hΦ.contDiff).2 hΘ,
      fun y hy => he y ⟨hy.1, mem_closedBall_zero_iff.2 ?_⟩⟩
    · linarith [le_max_right N (max R 0), le_max_left R 0]
    · linarith [le_max_right N (max R 0), le_max_right R 0]
    · linarith [le_max_left N (max R 0)]
    · have h1 : (‖y‖ / 2) ^ 2 ≤ a := by linarith [ha 0 h0 y hy.1]
      linarith [Real.le_sqrt_of_sq_le h1]

/-! ### Monodromy of turning points -/

section Points

variable {Φ : ℂ → ℝ} (hΦ : IsKahlerPotential Φ) {g : ℂ → ℂ}
include hΦ

open KhovanovStudies.SymplecticKhovanov in
/-- **Turning points:** for every potential of the plane the monodromies of finitely many points
that turn about the origin, back into themselves, are the exact symplectomorphisms that turn every
point by the whole angle, in the sense of the path. -/
theorem isMonodromy_rotating_iff {S : Set ℂ} (hS : S.Finite) {a : ℝ}
    (ha : (fun z => z * spin a 1) '' S = S) :
    KahlerPotential.IsMonodromy Φ (rotating S a) g ↔
      KahlerPotential.IsExactSymplectomorphism Φ S g ∧ ∀ y ∈ S, g y = y * spin a 1 := by
  rw [isMonodromy_iff_of_finite (F := rotating S a) hΦ fun s _ => hS.image _,
    InvariantTest.isMonodromy_rotating_iff hS ha,
    isExactSymplectomorphism_iff_of_finite hS hΦ.contDiff]

open KhovanovStudies.SymplecticKhovanov in
/-- An open path, such as that of a point turning by half a turn, has no monodromy. -/
theorem not_isMonodromy_open : ¬ KahlerPotential.IsMonodromy Φ (rotating {1} Real.pi) g := by
  rw [isMonodromy_iff_of_finite (F := rotating {1} Real.pi) hΦ fun s _ =>
    (finite_singleton _).image _]
  exact InvariantTest.not_isMonodromy_open g

end Points

/-! ### Monodromy for the flat potential -/

/-- Over a constant plane with the flat potential the translations are monodromies. -/
theorem isMonodromy_translation (v : ℂ) :
    KahlerPotential.IsMonodromy (fun y : ℂ => ‖y‖ ^ 2 / 4) (fun _ => univ) fun y => y + v :=
  isMonodromy_flat_iff.2 (InvariantTest.isMonodromy_translation v)

open KhovanovStudies.SymplecticKhovanov in
/-- An embedding of the plane into a half plane that is a Hamiltonian flow on every disc is no
monodromy of a constant plane, because it is not onto. -/
theorem not_isMonodromy_toHalfPlane :
    ¬ KahlerPotential.IsMonodromy (fun y : ℂ => ‖y‖ ^ 2 / 4) (fun _ => univ) (toHalfPlane 1) :=
  fun h => InvariantTest.not_isMonodromy_toHalfPlane (isMonodromy_flat_iff.1 h)

/-- **The Dehn twist:** two opposite points that turn clockwise by half a turn are a loop of Artin's
generator, and for the flat potential their monodromy on the fibre of one arc carries every point of
the Lagrangian of the matching to its negative, and some point to another. -/
theorem exists_isMonodromy_dehnTwist :
    ∃ (γ : ℝ → Fin 2 → ℂ) (g : Slice 1 → Slice 1),
      IsBraidLoop (![-1, 1] : Fin 2 → ℝ) (BraidGroup.σ ⟨0, Nat.one_pos⟩) γ ∧
      KahlerPotential.IsMonodromy (fun y => ‖y‖ ^ 2 / 4) (fun s => fibre 1 (γ s)) g ∧
      (∀ L, KahlerPotential.IsNestedMatchingLagrangian (fun _ z => ‖z‖ ^ 2 / 4) 1
        (![-1, 1] : Fin 2 → ℝ) L → ∀ y ∈ L, g y = -y) ∧ ∃ y, g y ≠ y := by
  obtain ⟨γ, g, hγ, hg, hL, hne⟩ := InvariantTest.exists_isMonodromy_dehnTwist
  exact ⟨γ, g, hγ, isMonodromy_flat_iff.2 hg,
    fun L h => hL L (h.imp_right isMatchingLagrangian_flat_iff.1), hne⟩

/-! ### All data -/

/-- **Every braid has data** for the potentials of the source, over all increasing points with sum
zero. -/
theorem exists_data {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {φ : ℕ → ℂ → ℝ} (hφ : IsSlicePotential n α φ)
    {t : Fin (2 * n) → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0) (β : BraidGroup n) :
    ∃ D : KahlerPotential.InvariantData φ n β, D.points = t :=
  exists_invariantData hn hφ ht h0 β

section Data

variable {φ φ' : ℕ → ℂ → ℝ} {n : ℕ} {β β' : BraidGroup n} (D : KahlerPotential.InvariantData φ n β)

/-- The Lagrangian is carried along the loop of the braid: at each time its points lie over the
eigenvalues of that time, from those of the start on. -/
theorem transport_mem_fibre {y : Slice n} (hy : y ∈ D.lagrangian) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.transport y 0 = y ∧ D.transport y s ∈ fibre n (D.loop s) := by
  have h0 : y ∈ fibre n (D.loop 0) := by
    rw [D.isBraidLoop.1.2.1]
    exact D.floer.isCompactExactLagrangian_fst.subset hy
  exact ⟨D.isRescaledTransport.start y h0 (D.le_level y hy),
    (D.isRescaledTransport.isTransportLine y h0 (D.le_level y hy) s hs).1⟩

/-- The Lagrangian and its image lie in the fibre over the eigenvalues. -/
theorem lagrangians_subset_fibre : D.lagrangian ⊆ fibre n (fun k => (D.points k : ℂ)) ∧
    (fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian ⊆
      fibre n fun k => (D.points k : ℂ) :=
  ⟨D.floer.isCompactExactLagrangian_fst.subset, D.floer.isCompactExactLagrangian_snd.subset⟩

/-- **The grading of the image is continued** from that of the Lagrangian: data with one Lagrangian
and one transport whose gradings differ by an integer differ by it on the image, also if they are
data for different potentials. -/
theorem imageGrading_continued (D' : KahlerPotential.InvariantData φ' n β')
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
  have hc := D'.continuousOn_transportedGrading.comp
    (continuous_const.prodMk continuous_id).continuousOn fun s (hs : s ∈ Icc _ _) => ⟨hy', hs⟩
  rw [hσ] at hc
  have h := SymplecticKhovanov.Models.eq_of_integer_valued
    (f := fun s => D'.transportedGrading y s - D.transportedGrading y s) isPreconnected_Icc
    (hc.sub (D.continuousOn_transportedGrading.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hy, hs⟩)) (fun s hs => ?_)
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
theorem exponentSum_eq_of_isBraidLoop {b : BraidGroup (2 * n)} (h : IsBraidLoop D.points b D.loop) :
    BraidGroup.exponentSum (2 * n) b = BraidGroup.exponentSum n β := by
  rw [BraidTest.braidLoop_unique _ _ _ _ h D.isBraidLoop, BraidTest.addTrivialStrands_exponentSum]

/-- The braid moves the first half of the eigenvalues, which end in the order of its strands. -/
theorem loop_one (k : Fin n) : D.loop 1 (Fin.castLE (by omega) k) =
    D.points (Fin.castLE (by omega) (BraidGroup.toPerm n β k)) := by
  rw [BraidTest.braidLoop_perm D.isBraidLoop, BraidTest.toPerm_addTrivialStrands]

/-- Every generator lies on the Lagrangian and comes, by the perturbation, from its transport. -/
theorem generator_mem (x : D.floer.Generator) : D.floer.ι x ∈ D.lagrangian ∧
    ∃ y ∈ D.lagrangian, D.floer.flow 1 (D.transport y (1 + D.rescaling)) = D.floer.ι x := by
  obtain ⟨hx, _, ⟨y, hy, rfl⟩, hzx⟩ := x.2
  exact ⟨hx, y, hy, hzx⟩

end Data

/-! ### The potentials of the source -/

section Source

open scoped DirectSum

variable {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {φ : ℕ → ℂ → ℝ} (hφ : IsSlicePotential n α φ)
  {β : BraidGroup n} (D : KahlerPotential.InvariantData φ n β)

include hn hφ

/-- **Every loop of configurations has a monodromy,** and all of them are isotopic. -/
theorem exists_isMonodromy {μ : Fin (2 * n) → ℂ} {γ : ℝ → Fin (2 * n) → ℂ}
    (hγ : IsCentredLoop μ γ) :
    ∃ f, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f ∧
      ∀ f', KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f' →
        AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f' := by
  obtain ⟨f, hf⟩ := hφ.exists_isMonodromy hn hγ
  have hi (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := (hγ.2.2.2 s hs).1
  have h0 := hγ.2.1 ▸ hi 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨g, g', hg, hm⟩ := hφ.exists_isFlatModel_monodromy hn h0
  refine ⟨f, hf, fun f' hf' => (hg.areHamiltonianIsotopicMaps_fibre_iff hφ hn h0).2 ?_⟩
  have h1 := hm γ f hγ hf
  have h2 := hm γ f' hγ hf'
  simp only [← SeidelSmith.Transport.level_fibreEquation hn] at h1 h2 ⊢
  exact (SeidelSmith.Transport.isTameFamily_fibreEquation hn).areHamiltonianIsotopicMaps_of_homotopy
    (b := fun p => γ p.2) (b₁ := γ 1) (hγ.1.comp contDiff_snd) (fun _ _ => hi) (fun _ _ => hγ.2.1)
    (fun _ _ => rfl) h1 h2

/-- **All data have a cohomology** over every commutative ring, **unique up to isomorphism**. -/
theorem exists_isCohomologyOver (R : Type) [CommRing R] : ∃ V, D.IsCohomologyOver R V ∧
    ∀ W : ℤ → ModuleCat R, D.IsCohomologyOver R W ↔ ∀ k, Nonempty (V k ≃ₗ[R] W k) := by
  obtain ⟨-, D₀, -, h⟩ := D.exists_flat hn hφ
  obtain ⟨V, hV, hW⟩ := GradedCohomologyTest.exists_isCohomologyOver D₀ R
  exact ⟨V, (h R V).2 hV, fun W => (h R W).trans (hW W)⟩

/-- **Modulo two** it is the cohomology without signs. -/
theorem isCohomologyOver_zmod_two_iff (V : ℤ → ModuleCat (ZMod 2)) :
    D.IsCohomologyOver (ZMod 2) V ↔ ∀ k, Nonempty (D.cohomology k ≃ₗ[ZMod 2] V k) := by
  obtain ⟨-, D₀, h2, h⟩ := D.exists_flat hn hφ
  rw [h, GradedCohomologyTest.isCohomologyOver_zmod_two_iff]
  exact forall_congr' fun k => (h2 k).elim fun e =>
    ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩

/-- **Khovanov homology:** over a field of characteristic zero the cohomology of the braid of a word
is the Khovanov homology of the closure, collected in the bidegrees `(i, i - k)`. -/
theorem isCohomologyOver_closure (w : List (Fin (n - 1) × Bool)) (F : Type) [Field F] [CharZero F]
    (D : KahlerPotential.InvariantData φ n (BraidGroup.mk n (FreeGroup.mk w))) :
    D.IsCohomologyOver F fun k => .of F
      (⨁ i : ℤ, KhovanovB.homology F (closureDiagram w) (closureOrientation w) i (i - k)) :=
  have ⟨_, D₀, _, h⟩ := D.exists_flat hn hφ
  (h F _).2 (GradedCohomologyTest.isCohomologyOver_closure hn w F D₀)

/-- **An unlinked unknot:** over a field of characteristic zero a strand without crossings tensors
the cohomology with that of the unknot. -/
theorem isCohomologyOver_addStrand {α' : ℝ} {φ' : ℕ → ℂ → ℝ} (hφ' : IsSlicePotential (n + 1) α' φ')
    (D' : KahlerPotential.InvariantData φ' (n + 1) (BraidGroup.inclSucc n β)) (F : Type) [Field F]
    [CharZero F] {V : ℤ → ModuleCat F} (hV : D.IsCohomologyOver F V) :
    D'.IsCohomologyOver F fun k => .of F (V (k - 1) × V (k + 1)) := by
  obtain ⟨-, D₀, -, h⟩ := D.exists_flat hn hφ
  obtain ⟨-, D₁, -, h'⟩ := D'.exists_flat (by omega) hφ'
  obtain ⟨o⟩ := (InvariantTest.cohomologyOver_orientations D₀).1
  obtain ⟨o'⟩ := (InvariantTest.cohomologyOver_orientations D₁).1
  rw [h, GradedCohomologyTest.isCohomologyOver_iff D₀ F o] at hV
  rw [h', GradedCohomologyTest.isCohomologyOver_iff D₁ F o']
  intro k
  obtain ⟨e⟩ := InvariantTest.cohomologyOver_addStrand hn F D₀ o D₁ o' k
  exact ⟨e.trans ((hV (k - 1)).some.prodCongr (hV (k + 1)).some)⟩

/-- **The Euler characteristic only counts the components of the link**, the cycles of the
permutation of the braid, over every field. -/
theorem finsum_finrank (F : Type) [Field F] {V : ℤ → ModuleCat F} (hV : D.IsCohomologyOver F V) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (V k) : ℤ) =
      (-2) ^ Diagram.numCycles (BraidGroup.toPerm n β) := by
  obtain ⟨-, D₀, -, h⟩ := D.exists_flat hn hφ
  obtain ⟨o⟩ := (InvariantTest.cohomologyOver_orientations D₀).1
  rw [h, GradedCohomologyTest.isCohomologyOver_iff D₀ F o] at hV
  rw [← InvariantTest.finsum_finrank_cohomologyOver F D₀ o]
  exact finsum_congr fun k => by rw [(hV k).some.finrank_eq]

omit hn hφ in
/-- **The unknot on one strand:** over every ring the cohomology is the ring in the degrees `-1` and
`1` and vanishes in the others. -/
theorem isCohomologyOver_unknot_iff (hφ : IsSlicePotential 1 α φ) {β : BraidGroup 1}
    (D : KahlerPotential.InvariantData φ 1 β) (R : Type) [CommRing R] (V : ℤ → ModuleCat R) :
    D.IsCohomologyOver R V ↔ ∀ k, (k = -1 ∨ k = 1 → Nonempty (V k ≃ₗ[R] R)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (V k)) :=
  have ⟨_, D₀, _, h⟩ := D.exists_flat le_rfl hφ
  (h R V).trans (GradedCohomologyTest.isCohomologyOver_one_strand_iff D₀ R V)

omit hn hφ in
/-- **The trefoil,** as the closure of three equal crossings on two strands: over a field of
characteristic zero the graded vector spaces of the dimensions one, two and one in the degrees `-1`,
`-3` and `-6`. -/
theorem isCohomologyOver_cube_iff (hφ : IsSlicePotential 2 α φ) (F : Type) [Field F] [CharZero F]
    (D : KahlerPotential.InvariantData φ 2 (BraidGroup.σ 0 ^ 3)) (V : ℤ → ModuleCat F) :
    D.IsCohomologyOver F V ↔ ∀ k, Module.Finite F (V k) ∧ Module.finrank F (V k) =
      if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 :=
  have ⟨_, D₀, _, h⟩ := D.exists_flat one_le_two hφ
  (h F V).trans (GradedCohomologyTest.isCohomologyOver_trefoil_iff F D₀ V)

end Source

/-! ### The flat potential -/

section Flat

variable {φ : ℕ → ℂ → ℝ} {n : ℕ} {β : BraidGroup n}
  (hφ : slicePotential n φ = fun y => ‖y‖ ^ 2 / 4)
  (hL : ∀ (δ : Fin n → ℝ → ℂ) L, KahlerPotential.IsMatchingLagrangian φ n δ L ↔
    SymplecticKhovanov.IsMatchingLagrangian n δ L)

/-- **Data for the flat potential are the flat data**, with the same points, Lagrangian, loop,
transport and gradings. -/
noncomputable def flatDataEquiv :
    KahlerPotential.InvariantData φ n β ≃ SymplecticKhovanov.InvariantData n β where
  toFun D := { D with
    isNestedMatchingLagrangian := D.isNestedMatchingLagrangian.imp_right (hL _ _).1
    radius := D.level
    isRescaledTransport := isRescaledTransport_flat_iff.1 (hφ ▸ D.isRescaledTransport)
    norm_sq_le_radius := fun y hy => (congrFun hφ y).symm.trans_le (D.le_level y hy)
    floer := FloerData.flatEquiv hφ D.floer }
  invFun D := { D with
    isNestedMatchingLagrangian := D.isNestedMatchingLagrangian.imp_right (hL _ _).2
    level := D.radius
    isRescaledTransport := hφ ▸ isRescaledTransport_flat_iff.2 D.isRescaledTransport
    le_level := fun y hy => (congrFun hφ y).trans_le (D.norm_sq_le_radius y hy)
    floer := (FloerData.flatEquiv hφ).symm D.floer }

variable (D : KahlerPotential.InvariantData φ n β)

/-- For the flat potential the cohomology is that of the flat data. -/
theorem cohomology_flatDataEquiv (k : ℤ) :
    Nonempty ((flatDataEquiv hφ hL D).cohomology k ≃ₗ[ZMod 2] D.cohomology k) :=
  D.floer.nonempty_cohomology_flatEquiv hφ _

/-- For the flat potential the cohomology over rings is that of the flat data. -/
theorem isCohomologyOver_flatDataEquiv_iff {R : Type} [CommRing R] {V : ℤ → ModuleCat.{0} R} :
    (flatDataEquiv hφ hL D).IsCohomologyOver R V ↔ D.IsCohomologyOver R V := by
  have h : ∀ P : D.floer.Generator → ℤ → Prop, D.floer.HasDegree = P →
      ((∃ (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
        (C : CochainComplex (ModuleCat.{0} R) ℤ)
        (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | P x i}),
        (∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.floer.Generator →₀ R) =
          D.floer.differentialOver R o (e i c)) ∧
        ∀ k, Nonempty (C.homology (floerDegree β k) ≅ V k)) ↔ D.IsCohomologyOver R V) := by
    rintro _ rfl
    rfl
  exact h _ (D.floer.hasDegree_flatEquiv hφ).symm

end Flat

/-! ### Links with the flat potential -/

section Links

/-- **Two points that turn and turn back,** for the flat potential: data whose loop turns the two
eigenvalues, and whose grading grows by the angle over `π` on the way. -/
theorem exists_turned_data : ∃ D : KahlerPotential.InvariantData (fun _ z => ‖z‖ ^ 2 / 4) 1 1,
    ∀ y ∈ D.lagrangian, ∀ s ∈ Icc (0 : ℝ) 1,
      D.transport y s = Circle.exp (Real.pi * (s * (1 - s))) • y ∧
        D.transportedGrading y s = D.grading y + s * (1 - s) :=
  let ⟨D, hD⟩ := InvariantTest.exists_turned_data
  ⟨(flatDataEquiv (slicePotential_flat 1) fun _ _ => isMatchingLagrangian_flat_iff).symm D, hD⟩

/-- **The unknot on one strand,** for the flat potential: over the field with two elements the
cohomology has dimension one in the degrees `-1` and `1` and vanishes in the others. -/
theorem cohomology_one_strand {β : BraidGroup 1}
    (D : KahlerPotential.InvariantData (fun _ z => ‖z‖ ^ 2 / 4) 1 β) (k : ℤ) :
    (k = -1 ∨ k = 1 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (D.cohomology k)) := by
  obtain ⟨e⟩ := cohomology_flatDataEquiv (slicePotential_flat 1)
    (fun _ _ => isMatchingLagrangian_flat_iff) D k
  obtain ⟨h, h'⟩ := InvariantTest.cohomology_one_strand (flatDataEquiv (slicePotential_flat 1)
    (fun _ _ => isMatchingLagrangian_flat_iff) D) k
  exact ⟨fun hk => (h hk).map e.symm.trans,
    fun h1 h2 => have := h' h1 h2; e.symm.injective.subsingleton⟩

/-- **The unknot on one strand,** for the flat potential: over every ring the cohomology is the ring
in the degrees `-1` and `1` and vanishes in the others. -/
theorem isCohomologyOver_one_strand_iff {β : BraidGroup 1}
    (D : KahlerPotential.InvariantData (fun _ z => ‖z‖ ^ 2 / 4) 1 β) (R : Type) [CommRing R]
    (V : ℤ → ModuleCat R) :
    D.IsCohomologyOver R V ↔ ∀ k, (k = -1 ∨ k = 1 → Nonempty (V k ≃ₗ[R] R)) ∧
      (k ≠ -1 → k ≠ 1 → Subsingleton (V k)) :=
  (isCohomologyOver_flatDataEquiv_iff (slicePotential_flat 1)
    (fun _ _ => isMatchingLagrangian_flat_iff) D).symm.trans
      (GradedCohomologyTest.isCohomologyOver_one_strand_iff _ R V)

/-- **The trefoil,** as the closure of three equal crossings on two strands, for the flat potential:
over a field of characteristic zero the graded vector spaces of the dimensions one, two and one in
the degrees `-1`, `-3` and `-6`. -/
theorem isCohomologyOver_trefoil_iff (F : Type) [Field F] [CharZero F]
    (D : KahlerPotential.InvariantData (fun _ z => ‖z‖ ^ 2 / 4) 2 (BraidGroup.σ 0 ^ 3))
    (V : ℤ → ModuleCat F) :
    D.IsCohomologyOver F V ↔ ∀ k, Module.Finite F (V k) ∧ Module.finrank F (V k) =
      if k = -1 ∨ k = -6 then 1 else if k = -3 then 2 else 0 :=
  (isCohomologyOver_flatDataEquiv_iff (slicePotential_flat 2)
    (fun _ _ => isMatchingLagrangian_flat_iff) D).symm.trans
      (GradedCohomologyTest.isCohomologyOver_trefoil_iff F _ V)

end Links

/-! ### No strands -/

section Empty

variable {φ : ℕ → ℂ → ℝ} {β : BraidGroup 0} (D : KahlerPotential.InvariantData φ 0 β)

/-- All potentials of the point are flat. -/
theorem slicePotential_zero (φ : ℕ → ℂ → ℝ) : slicePotential 0 φ = fun y => ‖y‖ ^ 2 / 4 :=
  have := Models.subsingleton_slice_zero
  funext fun y => by
    rw [Subsingleton.elim y 0]
    simp [slicePotential]

/-- For no strands there are data, for all potentials. -/
theorem nonempty_data_empty (φ : ℕ → ℂ → ℝ) : Nonempty (KahlerPotential.InvariantData φ 0 1) :=
  InvariantTest.nonempty_invariantData_empty.map
    (flatDataEquiv (slicePotential_zero φ) fun _ _ => Iff.rfl).symm

/-- For no strands the Lagrangian is the point. -/
theorem lagrangian_empty : D.lagrangian = univ :=
  D.isNestedMatchingLagrangian.2

/-- Transport keeps an integral grading. -/
theorem imageGrading_eq_grading : D.imageGrading 0 = D.grading 0 :=
  InvariantTest.imageGrading_eq_grading
    (flatDataEquiv (slicePotential_zero φ) (fun _ _ => Iff.rfl) D)

/-- The cohomology for no strands is `ℤ/2` in degree zero and vanishes in the others. -/
theorem cohomology_empty (k : ℤ) : (k = 0 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
    (k ≠ 0 → Subsingleton (D.cohomology k)) := by
  obtain ⟨e⟩ := cohomology_flatDataEquiv (slicePotential_zero φ) (fun _ _ => Iff.rfl) D k
  obtain ⟨h, h'⟩ := InvariantTest.cohomology_empty
    (flatDataEquiv (slicePotential_zero φ) (fun _ _ => Iff.rfl) D) k
  exact ⟨fun hk => (h hk).map e.symm.trans, fun hk => have := h' hk; e.symm.injective.subsingleton⟩

end Empty

end KahlerPotential.DataTest
