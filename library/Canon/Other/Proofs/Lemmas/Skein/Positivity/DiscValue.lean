import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscChords
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscJoin
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscLoopless
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscMotion

/-!
# The class of a diagram that changes in a disc

Resolving the crossings in a disc writes the class of a diagram as a combination of the classes of
diagrams without crossings and loops there, one for each matching of the rim points, and the
coefficients are read off the signed tensor of the pairing of the rim points by the chords. So two
diagrams that differ in a compact part of the disc and pair the rim points alike have, up to the
parity of their numbers of crossings, one class.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.IsRimTransverse.transfer`;
* `Canon.MarkedSurface.CurveDiagram.exists_discValue`;
* `Canon.MarkedSurface.CurveDiagram.neg_one_pow_smul_mk_eq`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Canon.MarkedSurface.CurveDiagram

open PlanarMatching (joinedPairing joinedLoops nearPairings pairingTensor
  sum_joined_pairingTensor linearIndependent_pairingTensor)

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}

/-- A diagram whose points outside a closed set are those of another one, transverse to a rim
outside that set, and which has no new crossings on the rim, is transverse to it. -/
theorem IsRimTransverse.transfer {D E : CurveDiagram S} (hφ : IsPlanarWindow S φ)
    (hD : D.IsRimTransverse φ r) {C : Set S.carrier} (hC : IsClosed C)
    (hrim : Disjoint (φ '' sphere 0 r) C) (himg : ∀ x ∈ E.image, x ∉ C → x ∈ D.image)
    (hcr : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r, φ z ∉ E.crossingPoints) :
    E.IsRimTransverse φ r := by
  refine ⟨hcr, fun k t ht hx => ?_⟩
  have hnb : ∀ᶠ u in 𝓝 t, u ∈ innerDomain (E.isArc k) ∧ E.curve k u ∉ C :=
    (show ∀ᶠ u in 𝓝 t, u ∈ innerDomain (E.isArc k) from (isOpen_innerDomain _).mem_nhds ht).and
      (((E.isTransverse.continuousOn k).continuousAt (mem_of_superset
        ((isOpen_innerDomain _).mem_nhds ht) (innerDomain_subset _))).eventually_mem
          (hC.isOpen_compl.mem_nhds (disjoint_left.1 hrim hx)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnb
  set a := t - δ / 2
  set b := t + δ / 2
  have hab : a < b := by simp only [a, b]; linarith
  have hgood : ∀ u ∈ Icc a b, u ∈ innerDomain (E.isArc k) ∧ E.curve k u ∉ C := fun u hu =>
    hball (by
      simp only [a, b, mem_Icc] at hu
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  obtain ⟨i, w, hw, -, hl, -⟩ := exists_lift_Icc (D := D) (E := E) (i := k) hab
    (fun u hu => (hgood u hu).1) fun u hu =>
      himg _ (apply_mem_image k (innerDomain_subset _ (hgood u hu).1)) (hgood u hu).2
  have htI : t ∈ Icc a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  obtain ⟨ρ, hρ, hv⟩ :=
    exists_smul_velocity_lift (D := D) hab (fun u hu => (hgood u hu).1) hw hl htI
  obtain ⟨hwt, he⟩ := hl t htI
  have hxD : D.curve i (w t) ∈ φ '' sphere 0 r := he ▸ hx
  set κ := hφ.coords
  have hsrc : E.curve k t ∈ κ.source := image_subset_range _ _ hx
  have hsrc' : D.curve i (w t) ∈ κ.source := image_subset_range _ _ hxD
  have hde : ∀ {X : CurveDiagram S} {j : Fin X.numCurves} {s : ℝ},
      s ∈ innerDomain (X.isArc j) → X.curve j s ∈ κ.source →
      HasDerivAt (fun u => ‖invFun φ (X.curve j u)‖ ^ 2) (2 * ⟪invFun φ (X.curve j s),
        κ.differential (X.curve j s) (curveVelocityWithin S (X.isArc j) (X.curve j) s)⟫_ℝ) s :=
    fun {X j s} hs hsrc => ((PlaneCoords.hasDerivWithinAt_comp (κ := κ) (X.isTransverse.2.1 j)
      (innerDomain_subset _ hs) hsrc).hasDerivAt (mem_of_superset
        ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _))).norm_sq
  have h1 := hD.2 i (w t) hwt hxD
  rw [(hde hwt hsrc').deriv] at h1
  rw [(hde ht hsrc).deriv, hv, map_smul, inner_smul_right, ← he, ← mul_left_comm]
  exact mul_ne_zero hρ h1

variable (hφ : IsPlanarWindow S φ) {l : ℕ} {P : Fin l → S.carrier}

include hφ

lemma isClosed_closedDisc (ρ : ℝ) : IsClosed (φ '' closedBall 0 ρ) :=
  ((isCompact_closedBall 0 ρ).image hφ.1.continuous).isClosed

lemma disjoint_sphere_closedDisc {ρ : ℝ} (hρ : ρ < r) :
    Disjoint (φ '' sphere 0 r) (φ '' closedBall 0 ρ) :=
  (disjoint_image_iff hφ.2.1).2 (disjoint_left.2 fun z hz hz' => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_closedBall_zero_iff] at hz'
    linarith)

/-- Diagrams with the same points outside a smaller disc meet the rim in the same points. -/
lemma image_inter_sphere_eq {D E : CurveDiagram S} {ρ : ℝ} (hρ : ρ < r)
    (h : D.image \ φ '' closedBall 0 ρ = E.image \ φ '' closedBall 0 ρ) :
    D.image ∩ φ '' sphere 0 r = E.image ∩ φ '' sphere 0 r := by
  have hd := disjoint_sphere_closedDisc hφ hρ
  ext x
  exact ⟨fun hx => ⟨(h.le ⟨hx.1, disjoint_left.1 hd hx.2⟩).1, hx.2⟩,
    fun hx => ⟨(h.ge ⟨hx.1, disjoint_left.1 hd hx.2⟩).1, hx.2⟩⟩

omit hφ in
/-- Equal points outside a disc are equal outside larger discs. -/
lemma image_sdiff_mono {D E : CurveDiagram S} {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
    (h : D.image \ φ '' closedBall 0 ρ = E.image \ φ '' closedBall 0 ρ) :
    D.image \ φ '' closedBall 0 ρ' = E.image \ φ '' closedBall 0 ρ' := by
  have hs : φ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ ⊆ φ '' closedBall 0 ρ' :=
    image_mono (closedBall_subset_closedBall hρ)
  ext x
  exact ⟨fun hx => ⟨(h.le ⟨hx.1, fun hc => hx.2 (hs hc)⟩).1, hx.2⟩,
    fun hx => ⟨(h.ge ⟨hx.1, fun hc => hx.2 (hs hc)⟩).1, hx.2⟩⟩

/-- **The class in a disc.** Among the diagrams with the points of `O` off a compact part of the
disc the class is a combination of fixed classes, one for each matching of the rim points, with
the coefficients of the signed tensor of the pairing of the rim points. -/
theorem exists_discValue (hr : 0 < r) {θ : Fin l → ℝ} (hθ : StrictMono θ)
    (hθI : ∀ a, θ a ∈ Ico 0 (2 * Real.pi)) (hθP : ∀ a, φ (polarPlane r (θ a)) = P a)
    (hP : Injective P) (O : CurveDiagram S)
    (hPO : range P = O.image ∩ φ '' sphere 0 r) :
    ∃ v : PlanarMatching l 0 → ClassicalSkeinAlgebra S, ∀ (E : CurveDiagram S),
      E.IsRimTransverse φ r →
      (∃ ρ < r, E.image \ φ '' closedBall 0 ρ = O.image \ φ '' closedBall 0 ρ) →
      ∀ π : Fin l → Fin l, Involutive π → (∀ a, π a ≠ a) →
      (∀ a, E.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) (P a) (P (π a))) →
      ∃ coef : PlanarMatching l 0 → ℤ,
        (∀ w, (-1) ^ (E.crossingPoints ∩ φ '' ball 0 r).ncard *
            (-2) ^ E.loopsIn (φ '' ball 0 r) * pairingTensor π w =
          ∑ Q, coef Q * pairingTensor Q.mate w) ∧
        ClassicalSkeinAlgebra.mk E = ∑ Q, coef Q • v Q := by
  classical
  set U := φ '' ball 0 r
  set G : CurveDiagram S → PlanarMatching l 0 → Prop := fun E Q =>
    E.IsRimTransverse φ r ∧ Disjoint U E.crossingPoints ∧ E.loopsIn U = 0 ∧
      (∃ ρ < r, E.image \ φ '' closedBall 0 ρ = O.image \ φ '' closedBall 0 ρ) ∧
      ∀ a, E.Runs U U U (P a) (P (Q.mate a))
  have hrange : ∀ {E : CurveDiagram S},
      (∃ ρ < r, E.image \ φ '' closedBall 0 ρ = O.image \ φ '' closedBall 0 ρ) →
      range P = E.image ∩ φ '' sphere 0 r :=
    fun ⟨ρ, hρ, h⟩ => hPO.trans (image_inter_sphere_eq hφ hρ h).symm
  refine ⟨fun Q => if h : ∃ E, G E Q then ClassicalSkeinAlgebra.mk h.choose else 0, ?_⟩
  intro E
  induction hn : (E.crossingPoints ∩ U).ncard using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  intro hE hO π hπ hπne hruns
  have hB : E.IsBoundary U P := hE.isBoundary hφ hP (hrange hO)
  rcases (E.crossingPoints ∩ U).eq_empty_or_nonempty with hemp | ⟨x, hx, hxU⟩
  · -- no crossing in the disc
    have hdis : Disjoint U E.crossingPoints := by
      rwa [disjoint_iff_inter_eq_empty, inter_comm]
    obtain ⟨Q, hQ⟩ := exists_planarMatching_of_runs hφ hr hθ hθI hπ hπne
      (fun a => by rw [hθP, hθP]; exact hruns a) hdis
    obtain ⟨E₀, ρ, hρ, hE₀, himg, hdis₀, hl₀, hr₀, hmk⟩ := exists_loopless hφ hr hE hdis
    have hPrim : ∀ a, P a ∈ φ '' sphere 0 r := fun a => ((hrange hO).le (mem_range_self a)).2
    obtain ⟨ρ', hρ', himg'⟩ := hO
    have hG : G E₀ Q := ⟨hE₀, hdis₀, hl₀, ⟨max ρ ρ', max_lt hρ hρ',
      (image_sdiff_mono (le_max_left _ _) himg).trans
        (image_sdiff_mono (le_max_right _ _) himg')⟩, fun a => hQ ▸ hr₀ (P a) (hPrim a) _ (hruns a)⟩
    have hex : ∃ E, G E Q := ⟨E₀, hG⟩
    refine ⟨Pi.single Q ((-2) ^ E.loopsIn U), fun w => ?_, ?_⟩
    · rw [Finset.sum_eq_single Q (fun Q' _ h => by rw [Pi.single_eq_of_ne h, zero_mul])
        (by simp), Pi.single_eq_same, ← hn, hemp, ncard_empty, pow_zero, one_mul, hQ]
    · rw [Finset.sum_eq_single Q (fun Q' _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
        (by simp), Pi.single_eq_same, hmk]
      simp only [dif_pos hex]
      obtain ⟨h1, h2, h3, ⟨σ, hσ, h4⟩, h5⟩ := hex.choose_spec
      obtain ⟨g1, g2, g3, ⟨τ, hτ, g4⟩, g5⟩ := hG
      congr 1
      refine mk_eq_of_runs hφ hr hE₀ h1 hdis₀ h2 hl₀ h3 hP (hrange ⟨τ, hτ, g4⟩)
        (max_lt hτ hσ) ((image_sdiff_mono (le_max_left _ _) g4).trans
          (image_sdiff_mono (le_max_right _ _) h4).symm) fun a b hab => ?_
      rw [(hE₀.isBoundary hφ hP (hrange ⟨τ, hτ, g4⟩)).pairing_unique hab (g5 a)]
      exact h5 a
  · -- resolve one crossing
    obtain ⟨z, hz, rfl⟩ := id hxU
    rw [mem_ball_zero_iff] at hz
    set ρ₁ := (‖z‖ + r) / 2
    have hρ₁ : ‖z‖ < ρ₁ ∧ ρ₁ < r := by constructor <;> simp only [ρ₁] <;> linarith
    have hN : φ '' ball 0 ρ₁ ∈ 𝓝 (φ z) :=
      (hφ.isOpenMap _ isOpen_ball).mem_nhds ⟨z, mem_ball_zero_iff.2 hρ₁.1, rfl⟩
    obtain ⟨F, τ, L₀, hτ, hτne, hFX, hmk, hcr, hF⟩ :=
      exists_resolution_step hB hx hN (image_mono (ball_subset_ball hρ₁.2.le))
    obtain ⟨ρ, hρ, himg⟩ := hO
    have hC := isClosed_closedDisc hφ (max ρ ρ₁)
    -- the resolutions have fewer crossings in the disc
    have hres : ∀ σ ∈ nearPairings, σ ≠ ![2, 3, 0, 1] →
        ∃ coef : PlanarMatching l 0 → ℤ,
          (∀ w, (-1) ^ (n - 1) * (-2) ^ (L₀ + joinedLoops τ σ) *
            pairingTensor (joinedPairing τ σ) w = ∑ Q, coef Q * pairingTensor Q.mate w) ∧
          ClassicalSkeinAlgebra.mk (F σ) = ∑ Q, coef Q •
            if h : ∃ E, G E Q then ClassicalSkeinAlgebra.mk h.choose else 0 := by
      intro σ hσ hσX
      obtain ⟨hBσ, himσ, hrσ, hlσ⟩ := hF σ hσ
      have hOσ : (F σ).image \ φ '' closedBall 0 (max ρ ρ₁) =
          O.image \ φ '' closedBall 0 (max ρ ρ₁) := by
        refine Eq.trans ?_ (image_sdiff_mono (le_max_left _ _) himg)
        have hs : φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) ρ₁ ⊆ φ '' closedBall 0 (max ρ ρ₁) :=
          image_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (le_max_right _ _)))
        ext y
        exact ⟨fun h => ⟨(himσ.le ⟨h.1, fun h' => h.2 (hs h')⟩).1, h.2⟩,
          fun h => ⟨(himσ.ge ⟨h.1, fun h' => h.2 (hs h')⟩).1, h.2⟩⟩
      have hEσ : (F σ).IsRimTransverse φ r := by
        refine hE.transfer hφ hC (disjoint_sphere_closedDisc hφ (max_lt hρ hρ₁.2))
          (fun y hy hyC => ((image_sdiff_mono (le_max_left _ _) himg).ge
            (hOσ.le ⟨hy, hyC⟩)).1) fun y hy h => hE.1 y hy ?_
        exact ((hcr σ hσ hσX).le h).1
      have hn' : ((F σ).crossingPoints ∩ U).ncard = n - 1 := by
        rw [hcr σ hσ hσX, ← hn, ← ncard_sdiff_singleton_of_mem
          (show φ z ∈ E.crossingPoints ∩ U from ⟨hx, hxU⟩)]
        congr 1
        ext y
        simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
        tauto
      have hpos : 0 < n := hn ▸ (ncard_pos ((finite_crossingPoints E).subset inter_subset_left)).2
        ⟨_, hx, hxU⟩
      have hrange' := hrange (E := F σ) ⟨_, max_lt hρ hρ₁.2, hOσ⟩
      obtain ⟨π', hπ', hπ'ne, hruns'⟩ := (hEσ.isBoundary hφ hP hrange').exists_pairing
      have hj : joinedPairing τ σ = π' :=
        funext fun a => (hEσ.isBoundary hφ hP hrange').pairing_unique (hrσ a) (hruns' a)
      obtain ⟨coef, h1, h2⟩ := ih _ (by omega) (F σ) hn' hEσ ⟨_, max_lt hρ hρ₁.2, hOσ⟩ π' hπ'
        hπ'ne hruns'
      exact ⟨coef, fun w => by rw [hj, ← hlσ]; exact h1 w, h2⟩
    obtain ⟨cA, hA1, hA2⟩ := hres ![1, 0, 3, 2] (by decide) (by decide)
    obtain ⟨cB, hB1', hB2'⟩ := hres ![3, 2, 1, 0] (by decide) (by decide)
    obtain ⟨-, -, hrX, hlX⟩ := hF ![2, 3, 0, 1] (by decide)
    rw [hFX] at hrX hlX
    have hπX : π = joinedPairing τ ![2, 3, 0, 1] :=
      funext fun a => hB.pairing_unique (hruns a) (hrX a)
    refine ⟨fun Q => cA Q + cB Q, fun w => ?_, by
      rw [hmk, hA2, hB2', ← Finset.sum_add_distrib]; simp only [add_smul]⟩
    have h3 := sum_joined_pairingTensor hτ hτne w
    rw [nearPairings, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h3
    simp only [add_mul, Finset.sum_add_distrib, ← hA1 w, ← hB1' w]
    have hpos : 0 < n := hn ▸ (ncard_pos ((finite_crossingPoints E).subset inter_subset_left)).2
      ⟨_, hx, hxU⟩
    rw [hπX, hlX, show n = n - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel, pow_add, pow_add,
      pow_add]
    linear_combination (-1) ^ (n - 1) * (-2) ^ L₀ * (-1 : ℤ) * h3

omit hφ in
/-- The signs of two diagrams with the same crossings outside an open set differ as inside it. -/
lemma neg_one_pow_ncard_crossingPoints {D : CurveDiagram S} (U : Set S.carrier) :
    (-1 : ℤ) ^ D.crossingPoints.ncard =
      (-1) ^ (D.crossingPoints \ U).ncard * (-1) ^ (D.crossingPoints ∩ U).ncard := by
  rw [← pow_add, add_comm, ncard_inter_add_ncard_sdiff_eq_ncard _ _ (finite_crossingPoints D)]

omit hφ in
/-- **A piece that moves in a disc keeps the signed class.** If the curve `i` changes on an
interval only, inside the disc, and both diagrams are transverse to the rim, then the two classes
with the signs of the numbers of crossings are equal. -/
theorem neg_one_pow_smul_mk_eq (D : CurveDiagram S) {i : Fin D.numCurves} {c : ℝ → S.carrier}
    (hc : IsTransverseMulticurve S D.isArc (Function.update D.curve i c))
    (hφ : IsPlanarWindow S φ) (hr : 0 < r) {a b : ℝ} (hab : a < b)
    (hin : Icc a b ⊆ innerDomain (D.isArc i))
    (hoff : ∀ t, OffPiece (D.isArc i) a b t → c t = D.curve i t)
    (hD : MapsTo (D.curve i) (Icc a b) (φ '' ball 0 r))
    (hc' : MapsTo c (Icc a b) (φ '' ball 0 r))
    (hDr : D.IsRimTransverse φ r)
    (hD'r : (⟨_, _, Function.update D.curve i c, hc⟩ : CurveDiagram S).IsRimTransverse φ r) :
    (-1 : ℤ) ^ D.crossingPoints.ncard • ClassicalSkeinAlgebra.mk D =
      (-1 : ℤ) ^ (⟨_, _, Function.update D.curve i c, hc⟩ : CurveDiagram S).crossingPoints.ncard •
        ClassicalSkeinAlgebra.mk ⟨_, _, Function.update D.curve i c, hc⟩ := by
  classical
  set D' : CurveDiagram S := ⟨_, _, Function.update D.curve i c, hc⟩
  set U := φ '' ball 0 r
  have hci : D'.curve i = c := Function.update_self _ _ _
  have hcj : ∀ j, j ≠ i → D'.curve j = D.curve j := fun j h => Function.update_of_ne h _ _
  -- a smaller disc holds both pieces
  obtain ⟨ρ, hρ, hDρ, hcρ⟩ : ∃ ρ < r, MapsTo (D.curve i) (Icc a b) (φ '' closedBall 0 ρ) ∧
      MapsTo c (Icc a b) (φ '' closedBall 0 ρ) := by
    have key : ∀ f : ℝ → S.carrier, ContinuousOn f (Icc a b) → MapsTo f (Icc a b) U →
        ∃ ρ < r, MapsTo f (Icc a b) (φ '' closedBall 0 ρ) := fun f hf hm => by
      have hg : ContinuousOn (fun u => ‖invFun φ (f u)‖) (Icc a b) := fun u hu => by
        obtain ⟨z, -, hz⟩ := hm hu
        exact ((hz ▸ hφ.contMDiffAt_invFun z).continuousAt.comp_continuousWithinAt (hf u hu)).norm
      obtain ⟨m, hmI, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hg
      refine ⟨‖invFun φ (f m)‖, ?_, fun u hu => ?_⟩
      · obtain ⟨z, hz, e⟩ := hm hmI
        rw [← e, leftInverse_invFun hφ.2.1 z]
        exact mem_ball_zero_iff.1 hz
      · obtain ⟨z, -, e⟩ := hm hu
        refine ⟨z, mem_closedBall_zero_iff.2 ?_, e⟩
        have := hmax hu
        simpa [← e, leftInverse_invFun hφ.2.1 z] using this
    obtain ⟨ρ₁, h₁, k₁⟩ := key _ ((D.continuousOn_curve i).mono
      (hin.trans (innerDomain_subset _))) hD
    obtain ⟨ρ₂, h₂, k₂⟩ := key c (hci ▸ (D'.continuousOn_curve i).mono
      (hin.trans (innerDomain_subset _))) hc'
    exact ⟨max ρ₁ ρ₂, max_lt h₁ h₂, k₁.mono_right (image_mono
      (closedBall_subset_closedBall (le_max_left _ _))), k₂.mono_right (image_mono
      (closedBall_subset_closedBall (le_max_right _ _)))⟩
  set C := φ '' closedBall 0 ρ
  have hCU : C ⊆ U := image_mono (closedBall_subset_ball hρ)
  -- the two diagrams agree at parameters with points outside the smaller disc
  have hagree : ∀ t, c t = D.curve i t ∨ (D.curve i t ∈ C ∧ c t ∈ C) := fun t => by
    rcases offPiece_or_exists (D.isArc i) a b t with h | ⟨k, hk, hm⟩
    · exact .inl (hoff t h)
    · refine .inr ⟨?_, ?_⟩
      · rw [← D.isTransverse.apply_add_int hk t]
        exact hDρ (Ioo_subset_Icc_self hm)
      · rw [← hci, ← D'.isTransverse.apply_add_int hk t, hci]
        exact hcρ (Ioo_subset_Icc_self hm)
  have hout : ∀ j t, D.curve j t ∉ C → D'.curve j t = D.curve j t := fun j t h => by
    rcases eq_or_ne j i with hj | hj
    · rw [hj] at h ⊢
      rw [hci]
      exact (hagree t).resolve_right fun h' => h h'.1
    · rw [hcj j hj]
  have hout' : ∀ j t, D'.curve j t ∉ C → D'.curve j t = D.curve j t := fun j t h => by
    rcases eq_or_ne j i with hj | hj
    · rw [hj, hci] at h
      rw [hj, hci]
      exact (hagree t).resolve_right fun h' => h h'.2
    · rw [hcj j hj]
  have himg : D.image \ C = D'.image \ C := by
    ext x
    simp only [Set.mem_sdiff, CurveDiagram.image, CurveDiagram.component, mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨⟨j, t, ht, rfl⟩, hx⟩
      exact ⟨⟨j, t, ht, hout j t hx⟩, hx⟩
    · rintro ⟨⟨j, t, ht, rfl⟩, hx⟩
      exact ⟨⟨j, t, ht, (hout' j t hx).symm⟩, hx⟩
  -- so they pair the rim points alike and have as many loops inside
  have hmem : ∀ j t, D'.curve j t ∈ U ↔ D.curve j t ∈ U := fun j t =>
    ⟨fun h => not_not.1 fun h' => h' (hout j t (fun hC => h' (hCU hC)) ▸ h),
      fun h => not_not.1 fun h' => h' (hout' j t (fun hC => h' (hCU hC)) ▸ h)⟩
  have hloops : D'.loopsIn U = D.loopsIn U :=
    congrArg ncard (Set.ext fun j => and_congr_right' (forall_congr' (hmem j)))
  obtain ⟨l, θ, hθ, hθI, hP, hrange⟩ := exists_rimEnumeration D hφ hr hDr
  set P := fun a => φ (polarPlane r (θ a))
  obtain ⟨π, hπ, hπne, hruns⟩ := (hDr.isBoundary hφ hP hrange).exists_pairing
  have hruns' : ∀ a, D'.Runs U U U (P a) (P (π a)) := fun a => by
    obtain ⟨j, s, t, ⟨hne, hst, hm, -, -⟩, e₁, e₂⟩ := hruns a
    have hS : ∀ a', P a' ∉ C := fun a' h => (disjoint_image_ball_sphere hφ).le_bot
      ⟨hCU h, (hrange.le (mem_range_self a')).2⟩
    exact ⟨j, s, t, isSpan_of_mapsTo hne hst fun u hu => (hmem j u).2 (hm hu),
      (hout j s (e₁ ▸ hS a)).trans e₁, (hout j t (e₂ ▸ hS (π a))).trans e₂⟩
  obtain ⟨v, hv⟩ := exists_discValue hφ hr hθ hθI (fun _ => rfl) hP D hrange
  obtain ⟨k, hk, hmkD⟩ := hv D hDr ⟨ρ, hρ, rfl⟩ π hπ hπne hruns
  obtain ⟨k', hk', hmkD'⟩ := hv D' hD'r ⟨ρ, hρ, himg.symm⟩ π hπ hπne hruns'
  set n := (D.crossingPoints ∩ U).ncard
  set n' := (D'.crossingPoints ∩ U).ncard
  have hkk : ∀ Q, (-1) ^ n * k Q - (-1) ^ n' * k' Q = 0 := by
    refine Fintype.linearIndependent_iff.1 PlanarMatching.linearIndependent_pairingTensor _ ?_
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hk w, ← hk' w]
    rw [← mul_assoc, ← mul_assoc ((-1 : ℤ) ^ n'), ← pow_add, ← pow_add]
    simp [← two_mul, pow_mul, show D'.loopsIn (φ '' ball 0 r) = _ from hloops, U]
  have hsd : D.crossingPoints \ U = D'.crossingPoints \ U := by
    have h := crossingPoints_sdiff_eq (isClosed_closedDisc hφ ρ) himg
    ext x
    exact ⟨fun hx => ⟨(h.le ⟨hx.1, fun hC => hx.2 (hCU hC)⟩).1, hx.2⟩,
      fun hx => ⟨(h.ge ⟨hx.1, fun hC => hx.2 (hCU hC)⟩).1, hx.2⟩⟩
  rw [neg_one_pow_ncard_crossingPoints U, neg_one_pow_ncard_crossingPoints (D := D') U, hsd,
    hmkD, hmkD', Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [smul_smul, smul_smul, mul_assoc, mul_assoc, sub_eq_zero.1 (hkk Q)]

end Canon.MarkedSurface.CurveDiagram
