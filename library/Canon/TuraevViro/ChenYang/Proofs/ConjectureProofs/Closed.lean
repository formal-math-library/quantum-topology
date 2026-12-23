/-
The closed case of the Turaev–Viro volume conjecture, from the growth of the SO(3) invariants.
-/
import Canon.Bridge.Proofs.TuraevViro.TubesMonotone
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.TuraevViro.Invariant
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.FigureEightSurgery

/-!
# The closed case of the Chen–Yang conjecture for the Turaev–Viro invariants

On a closed connected oriented 3-manifold the state sum over all the colours at an odd level is a
positive constant times a power of `η = 2 sin (2π/r) / √r` times the square of the absolute value
of the SO(3) invariant.  So its closed case follows from the growth clause of the conjecture for
the Reshetikhin–Turaev invariants; in particular it holds for the hyperbolic integral surgeries on
the figure-eight knot.

## Main results

* `ConjectureProofs.ChenYang.exists_pos_invariant_eq_closed`: the relation of the two invariants.
* `ConjectureProofs.ChenYang.turaevViro_closed_of_growth`: the reduction.
* `ConjectureProofs.ChenYang.turaevViro_figureEightSurgery`: the special case.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Real Topology

namespace ConjectureProofs.ChenYang

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A closed manifold has an empty family of framed tubes. -/
theorem isFramedLinkTubes_empty (o : Canon.ManifoldOrientation (𝓡 3) M) :
    Canon.IsFramedLinkTubes o (fun i : Fin 0 => (i.elim0 : Circle × ℂ → M)) :=
  ⟨fun i => i.elim0, fun i => i.elim0, inferInstance⟩

/-- **The state sum of a closed manifold**: a positive constant of the triangulation times a power
of `η` times the squared absolute value of the SO(3) invariant. -/
theorem exists_pos_invariant_eq_closed (oM : Manifold.Orientation (𝓡 3) M)
    (T : TuraevViro.GluedTetrahedra M) :
    ∃ (C : ℝ) (e : ℤ), 0 < C ∧ ∀ r : ℕ, Odd r → 3 ≤ r → ∀ z : ℂ, WRT.IsSO3Value r M oM z →
      T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
        ((C * (2 * Real.sin (2 * π / r) / Real.sqrt r) ^ e * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let X : Canon.ClosedOrientedManifold 3 := ⟨M, oM.toOther⟩
  have : ConnectedSpace X.carrier := inferInstanceAs (ConnectedSpace M)
  have h : Canon.IsFramedLinkTubes X.orientation
      (fun i : Fin 0 => (i.elim0 : Circle × ℂ → X.carrier)) := isFramedLinkTubes_empty _
  let E : Set X.carrier := (⋃ i : Fin 0, (i.elim0 : Circle × ℂ → X.carrier) '' {p | ‖p.2‖ < 1})ᶜ
  have hE : E = univ :=
    eq_univ_of_forall fun x hx => (mem_iUnion.1 hx).elim fun i => i.elim0
  let e₀ : M ≃ₜ ↥E := (Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hE.symm)
  have hcard : 0 < (T.admissibleColourings 3).card := Finset.card_pos.2 ⟨fun _ => 0, by
    rw [TuraevViro.GluedTetrahedra.admissibleColourings, Finset.mem_filter,
      Fintype.mem_piFinset]
    refine ⟨fun _ => Finset.mem_range.2 (by norm_num), fun x => ?_⟩
    simp [TuraevViro.GluedTetrahedra.sideColours, TuraevViro.GluedTetrahedra.colour,
      TuraevViro.Admissible]⟩
  refine ⟨(T.admissibleColourings 3).card / 2 ^ Nat.card T.Vertex,
    -Canon.eulerCharacteristic ↥E, by positivity, fun r hodd hr z hz => ?_⟩
  obtain ⟨m, rfl⟩ := hodd
  set a : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) (Complex.exp_ne_zero _)
  have ha : (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)) := rfl
  have hm : 1 ≤ m := by omega
  have hq : ((a ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, ha, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [ha, show (π : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * π * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨huniq, -⟩ := Canon.exists_bhmv_tqft_proved (2 * m + 1) hr a hprim
  choose θ hθ using fun W => (huniq W).exists
  obtain ⟨Φ, hΦ⟩ := Canon.exists_closedFunctional hr hprim hθ X
  obtain ⟨C, eC, hC, -⟩ := h.exists_straightCores
  -- without tubes the only coloured link is the empty one
  have : IsEmpty (Fin C.numComponents) := eC.symm.isEmpty
  have hC0 : ∀ P : Fin C.numComponents → Polynomial ℂ,
      Canon.SkeinModule.threadEach X.orientation a C P =
        Canon.SkeinModule.mk X.orientation ℂ a (Canon.FramedLink.emptyLink (𝓡 3) X.carrier) :=
      fun P => by
    rw [Canon.SkeinModule.threadEach,
      show (Fintype.piFinset fun c => (P c).support) = {fun c => isEmptyElim c} from
        Finset.eq_singleton_iff_unique_mem.2
          ⟨Fintype.mem_piFinset.2 fun c => isEmptyElim c, fun _ _ => Subsingleton.elim _ _⟩,
      Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    obtain ⟨-, -, -, -, -, f, -⟩ := C.isParallelCopies_parallel fun c => isEmptyElim c
    exact Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq
      ((iUnion_eq_empty.2 fun j => isEmptyElim (f j).1).trans
        (iUnion_eq_empty.2 fun j => j.elim0).symm))
  have hΦz : Φ (Canon.SkeinModule.mk X.orientation ℂ a
      (Canon.FramedLink.emptyLink (𝓡 3) X.carrier)) = z :=
    (hΦ.isSO3RTInvariant ⟨m, rfl⟩ hθ).eq
      (hz.isSO3RTInvariant (T := X) (Canon.AreOrientedHomeomorphic.refl X.orientation))
  have hsum := h.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C eC hC
    ((T.mapHomeo e₀).toOtherTriangulation h.isTopologicalManifoldWithBoundary_exterior.1)
  rw [show T.invariant (2 * m + 1) a = T.turaevViro (2 * m + 1) a from rfl,
    T.turaevViro_eq_card_mul_turaevViroSO3 ⟨m, rfl⟩ hr (IsPrimitiveRoot.coe_units_iff.1 hprim),
    T.turaevViroSO3_eq_other_of_homeomorph e₀ h.isTopologicalManifoldWithBoundary_exterior.1
      (by omega) a]
  refine (congrArg _ hsum).trans ?_
  simp only [hC0, hΦz, Fintype.sum_unique]
  push_cast
  ring

/-- **The closed case from the growth clause**: if the SO(3) invariants of `M` are eventually not
`0` and grow at the rate `V`, then so are and do the Turaev–Viro invariants of every
triangulation. -/
theorem turaevViro_closed_of_growth (oM : Manifold.Orientation (𝓡 3) M)
    (T : TuraevViro.GluedTetrahedra M) {R : ℕ → ℂ} {V : ℝ}
    (hR : ∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r))
    (hne : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0)
    (hlim : Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 V)) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  obtain ⟨C, e, hC, heq⟩ := exists_pos_invariant_eq_closed oM T
  let N : ℕ → ℝ := fun r => 2 * Real.sin (2 * π / r) / Real.sqrt r
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Odd r ∧ 3 ≤ r :=
    (eventually_principal.2 fun r hr => hr).filter_mono inf_le_right |>.and
      ((eventually_ge_atTop 3).filter_mono inf_le_left)
  have hN : ∀ r : ℕ, 3 ≤ r → 0 < N r := fun r hr => by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    refine div_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_))
      (Real.sqrt_pos.2 (by linarith))
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hsum := ((tendsto_const_div_atTop_nhds_zero_nat (2 * π * Real.log C)).mono_left
      (inf_le_left (b := 𝓟 {r : ℕ | Odd r}))).add
    (((tendsto_log_normalisation.mono_left inf_le_left).const_mul ((e : ℝ) / 2)).add hlim)
  simp only [mul_zero, zero_add] at hsum
  refine ⟨?_, hsum.congr' ?_⟩
  · filter_upwards [hev, hne] with r hr h0
    rw [heq r hr.1 hr.2 _ (hR r hr.1 hr.2)]
    have := hN r hr.2
    exact Complex.ofReal_ne_zero.2 (by positivity)
  · filter_upwards [hev, hne] with r hr h0
    rw [heq r hr.1 hr.2 _ (hR r hr.1 hr.2), Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    have hR0 : ‖R r‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hN0 : (2 * Real.sin (2 * π / r) / Real.sqrt r) ^ e ≠ 0 := (zpow_pos (hN r hr.2) e).ne'
    rw [Real.log_mul (mul_ne_zero hC.ne' hN0) (pow_ne_zero _ hR0), Real.log_mul hC.ne' hN0,
      Real.log_zpow, Real.log_pow]
    ring

/-- **The Turaev–Viro volume conjecture for the integral surgeries on the figure-eight knot**: a
closed special case. -/
theorem turaevViro_figureEightSurgery
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) {p : ℤ} (hp : 5 ≤ |p|)
    (oM : Manifold.Orientation (𝓡 3) M) (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM)
    (T : TuraevViro.GluedTetrahedra M) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume M).toReal) := by
  obtain ⟨-, huniq, hall⟩ := closedVolume_figureEightSurgery K hK hp oM hM
  choose R hR _ using huniq
  let R' : ℕ → ℂ := fun r => if h : Odd r ∧ 3 ≤ r then R r h.1 h.2 else 1
  have hR' : ∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R' r) := fun r h1 h3 => by
    simp only [R', dif_pos (And.intro h1 h3)]
    exact hR r h1 h3
  obtain ⟨hne, -, hlim⟩ := hall R' hR'
  exact turaevViro_closed_of_growth oM T hR' hne hlim

end ConjectureProofs.ChenYang
