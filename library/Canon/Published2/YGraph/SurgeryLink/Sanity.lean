/-
Tests for Y-links and their surgery links.
-/
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Clasper.NodeBorromean
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.SeparatedY
import Canon.Lemmas.Manifold3.YBracketExists
import Canon.Published2.YGraph.SurgeryLink

/-!
# Tests for Y-links and their surgery links

The framed link of the standard Y-graph has the linking numbers and the framings of the source's
figure, and three of its components are Borromean rings.  Finitely many Y-graphs in parallel planes
are a Y-link, and every Y-link in a 3-manifold has a framed link.
-/

namespace Published2.YGraph.Sanity

open Clasper
open scoped Manifold ContDiff

/-! ### The six components of the standard link -/

/-- The first component at the node is a circle of radius `2` about `1`, of varying height. -/
theorem standardTube_zero_false (t : ℝ) : standardTube (0, false) (t, 0) =
    (-(Real.sin (3 * t) / 4), 1 + 2 * Complex.exp (t * Complex.I)) := by
  simp [standardTube, slotRot, slotDir, stdTube]

/-- The first component at a loop is a circle of radius `2` about `21/5`, of varying height. -/
theorem standardTube_zero_true (t : ℝ) : standardTube (0, true) (t, 0) =
    (-(Real.sin (3 * t) / 4), 21 / 5 - 2 * Complex.exp (t * Complex.I)) := by
  simp only [standardTube, slotRot, slotDir, stdTube, stdFlip]
  norm_num
  ring

/-- The standard Y-graph: the flat Y-graph in the plane of height `0`. -/
noncomputable abbrev standard :=
  flatY ∅ (fun _ _ _ => id) (fun _ _ => id)

/-- The six solid tori are the surgery link of the standard Y-graph as a clasper. -/
theorem isSurgeryTube_standardTube :
    standard.IsSurgeryTube (⋃ c, flatYChart c '' chartDomain c) standardTube :=
  isSurgeryTube_flatY_slotTube

/-- The six solid tori are embedded and disjoint. -/
theorem eq_of_standardTube_eq {x y : Fin 3 × Bool} {s t : ℝ} {w z : ℂ} (hw : ‖w‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (h : standardTube x (s, w) = standardTube y (t, z)) : x = y ∧ w = z :=
  isSurgeryTube_standardTube.eq_of_apply_eq hw hz h

/-- The motion of the plane which rotates by the angle `θ` and then translates by `a`. -/
private noncomputable def move (θ : ℝ) (a : ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, a + Complex.exp (θ * Complex.I) * p.2)

private theorem move_injective (θ : ℝ) (a : ℂ) : Function.Injective (move θ a) := fun _ _ h =>
  Prod.ext (Prod.ext_iff.1 h).1
    (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel (Prod.ext_iff.1 h).2))

/-- A motion of the plane does not change linking integrals. -/
private theorem modelLinking_move (θ : ℝ) (a : ℂ) {α β : ℝ → ℝ × ℂ} (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hne : ∀ s t, α s ≠ β t) :
    modelLinking (fun s => move θ a (α s)) (fun t => move θ a (β t)) = modelLinking α β := by
  have hsm : ∀ {γ : ℝ → ℝ × ℂ}, ContDiff ℝ 2 γ → ContDiff ℝ 2 fun p : ℝ × ℝ =>
      move (p.1 * θ) (p.1 * a) (γ p.2) := by
    intro γ hγ
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => ((p.1 * θ : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
    exact (contDiff_fst.comp (hγ.comp contDiff_snd)).prodMk
      ((h1.mul contDiff_const).add ((h2.mul contDiff_const).cexp.mul
        (contDiff_snd.comp (hγ.comp contDiff_snd))))
  have key := modelLinking_eq_of_family (g₁ := fun u s => move (u * θ) (u * a) (α s))
    (g₂ := fun u t => move (u * θ) (u * a) (β t)) (hsm hα) (hsm hβ)
    (fun u s => congrArg _ (hpα s)) (fun u t => congrArg _ (hpβ t))
    (fun u s t h => hne s t (move_injective _ _ h)) 1 0
  simpa [move] using key

/-- Each of the six solid tori arises from the standard one by a motion of the plane. -/
private theorem exists_move (x : Fin 3 × Bool) :
    ∃ (θ : ℝ) (a : ℂ), ∀ p, standardTube x p = move θ a (stdTube p) := by
  obtain ⟨k, b⟩ := x
  cases b
  · exact ⟨2 * Real.pi * ((k : ℕ) : ℝ) / 3, 0, fun p => by
      simp [standardTube, slotRot, slotDir, move]⟩
  · refine ⟨2 * Real.pi * ((k : ℕ) : ℝ) / 3 + Real.pi, slotDir k * (26 / 5), fun p => ?_⟩
    simp only [standardTube, slotRot, stdFlip, move, slotDir]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    norm_num
    ring

private theorem contDiff_standardTube (x : Fin 3 × Bool) : ContDiff ℝ 2 (standardTube x) := by
  obtain ⟨θ, a, h⟩ := exists_move x
  have h1 : ContDiff ℝ 2 stdTube := contDiff_stdTube.of_le (by norm_cast)
  rw [show standardTube x = fun p => move θ a (stdTube p) from funext h]
  exact (contDiff_fst.comp h1).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp h1)))

private theorem periodic_standardTube (x : Fin 3 × Bool) (w : ℂ) :
    Function.Periodic (fun t : ℝ => standardTube x (t, w)) (2 * Real.pi) := fun t => by
  obtain ⟨θ, a, h⟩ := exists_move x
  simp only [h, stdTube_add_two_pi]

/-- All six components are zero-framed: a component and its parallel have linking number `0`. -/
theorem modelLinking_framing (x : Fin 3 × Bool) :
    modelLinking (fun s => standardTube x (s, 0)) (fun t => standardTube x (t, 1)) = 0 := by
  obtain ⟨θ, a, h⟩ := exists_move x
  have h0 := modelLinking_stdTube_parallel one_pos
  simp only [h]
  rw [← h0, Complex.ofReal_one]
  refine modelLinking_move θ a (contDiff_stdTube_core.of_le (by norm_cast))
    ((contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_cast))
    stdTube_core_periodic (fun t => stdTube_add_two_pi t 1) fun s t he => ?_
  exact zero_ne_one (eq_of_standardTube_eq (x := x) (y := x) (by simp) (by simp)
    (by rw [h, h, he])).2

/-- Two components at the node have linking number `0`. -/
theorem modelLinking_node {k l : Fin 3} (h : k ≠ l) :
    modelLinking (fun s => standardTube (k, false) (s, 0))
      (fun t => standardTube (l, false) (t, 0)) = 0 :=
  modelLinking_slotRot_stdTube h

/-- The component at the node and the component at the loop of one edge are linked once. -/
theorem modelLinking_edge (k : Fin 3) :
    modelLinking (fun s => standardTube (k, false) (s, 0))
      (fun t => standardTube (k, true) (t, 0)) = -(4 * Real.pi) := by
  have h0 : ∀ p, standardTube (0, true) p = stdFlip false (stdTube p) := fun p => slotRot_zero _
  have h1 : ∀ p, standardTube (k, false) p = move (2 * Real.pi * ((k : ℕ) : ℝ) / 3) 0 (stdTube p) :=
    fun p => by simp [standardTube, slotRot, slotDir, move]
  have h2 : ∀ p, standardTube (k, true) p =
      move (2 * Real.pi * ((k : ℕ) : ℝ) / 3) 0 (standardTube (0, true) p) :=
    fun p => by simp [standardTube, slotRot, slotDir, move]
  rw [← modelLinking_stdTube_stdFlip]
  simp only [← h0, h1, h2]
  exact modelLinking_move _ 0 (contDiff_stdTube_core.of_le (by norm_cast))
    ((contDiff_standardTube (0, true)).comp (contDiff_id.prodMk contDiff_const))
    stdTube_core_periodic (periodic_standardTube (0, true) 0)
    fun s t => h0 (t, 0) ▸ stdTube_ne_stdFlip_stdTube false s t (by simp) (by simp)

/-- Two of the three loops, and a loop and the circle of another edge at the node, lie over
disjoint discs of the plane. -/
private theorem sixteen_lt_norm_sq {k l : Fin 3} (h : k ≠ l) {c : ℝ} (hc : 1 ≤ c) :
    4 < ‖slotDir k * c - slotDir l * (21 / 5)‖ := by
  have hk : ‖slotDir k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : ∀ z : ℂ, z.re = -1 / 2 → z.im * z.im = 3 / 4 → 4 < ‖(c : ℂ) - z * (21 / 5)‖ := by
    intro z h1 h2
    have h3 : ‖(c : ℂ) - z * (21 / 5)‖ ^ 2 = c ^ 2 + 21 / 5 * c + (21 / 5) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have e1 : ((c : ℂ) - z * (21 / 5)).re = c + 21 / 10 := by
        simp [h1]
        ring
      have e2 : ((c : ℂ) - z * (21 / 5)).im = -(z.im * (21 / 5)) := by simp
      rw [e1, e2]
      linear_combination (21 / 5) ^ 2 * h2
    nlinarith [norm_nonneg ((c : ℂ) - z * (21 / 5))]
  rcases slotDir_eq_mul_of_ne h with hl | hl <;>
  · rw [hl, mul_assoc, ← mul_sub, norm_mul, hk, one_mul]
    refine key _ rfl ?_
    simp only
    linarith

/-- A component at a loop has linking number `0` with the components of the other edges. -/
theorem modelLinking_loop {k l : Fin 3} (h : k ≠ l) (b : Bool) :
    modelLinking (fun s => standardTube (k, b) (s, 0))
      (fun t => standardTube (l, true) (t, 0)) = 0 := by
  refine modelLinking_eq_zero_of_shrink
    ((contDiff_standardTube _).comp (contDiff_id.prodMk contDiff_const))
    ((contDiff_standardTube _).comp (contDiff_id.prodMk contDiff_const))
    (periodic_standardTube _ 0) (periodic_standardTube _ 0) (0, slotDir l * (21 / 5)) ?_
  intro a ha0 ha1 s t he
  have hk : ∀ j, ‖slotDir j‖ = 1 := fun j => Complex.norm_exp_ofReal_mul_I _
  obtain ⟨c, z, hc, hz, hcz⟩ : ∃ (c : ℝ) (z : ℂ), 1 ≤ c ∧ ‖z‖ = 2 ∧
      (standardTube (k, b) (s, 0)).2 = slotDir k * c + z := by
    have hn : ‖slotDir k * (2 * Complex.exp (s * Complex.I))‖ = 2 := by
      rw [norm_mul, norm_mul, hk, Complex.norm_exp_ofReal_mul_I]
      norm_num
    cases b
    · refine ⟨1, _, le_rfl, hn, ?_⟩
      simp only [standardTube, slotRot, stdTube]
      norm_num
      ring
    · refine ⟨21 / 5, _, by norm_num, (norm_neg _).trans hn, ?_⟩
      simp only [standardTube, slotRot, stdTube, stdFlip]
      norm_num
      ring
  have h2 := congrArg Prod.snd he
  rw [hcz] at h2
  have h3 : slotDir k * c - slotDir l * (21 / 5) =
      -(z + (1 - a : ℝ) * (slotDir l * (2 * Complex.exp (t * Complex.I)))) := by
    have h6 : ((1 - a) • standardTube (l, true) (t, 0) +
        a • ((0, slotDir l * (21 / 5)) : ℝ × ℂ)).2 = slotDir l * (21 / 5) -
          (1 - a : ℝ) * (slotDir l * (2 * Complex.exp (t * Complex.I))) := by
      simp only [standardTube, slotRot, stdTube, stdFlip, Prod.snd_add, Prod.smul_snd,
        Complex.real_smul]
      norm_num
      ring
    rw [h6] at h2
    linear_combination h2
  have h4 := sixteen_lt_norm_sq h hc
  rw [h3, norm_neg] at h4
  have h5 := norm_add_le z ((1 - a : ℝ) * (slotDir l * (2 * Complex.exp (t * Complex.I))))
  rw [norm_mul ((1 - a : ℝ) : ℂ), norm_mul (slotDir l), norm_mul, hk, hz, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Complex.norm_ofNat] at h5
  linarith

/-- The three components at the node are Borromean rings: although any two of them are unlinked,
the first one does not shrink to a point in the complement of the two others. -/
theorem not_exists_shrinking : ¬ ∃ G : ℝ × ℝ → ℝ × ℂ, Continuous G ∧
    (∀ u t, G (u, t + 2 * Real.pi) = G (u, t)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, G (u, t) ≠ standardTube (1, false) (s, 0) ∧
      G (u, t) ≠ standardTube (2, false) (s, 0)) ∧
    (∀ t, G (0, t) = standardTube (0, false) (t, 0)) ∧ ∀ t, G (1, t) = G (1, 0) := by
  rintro ⟨G, hG, hper, hU, h0, h1⟩
  refine not_exists_shrinking_core 0 ⟨G, hG, hper, fun u hu t => ⟨fun h => ?_, fun h => ?_⟩,
    fun t => ?_, h1⟩
  · obtain ⟨s, hs⟩ := (wallLevel_false_eq_zero_iff _ _).1 h
    exact (hU u hu s t).1 hs.symm
  · obtain ⟨s, hs⟩ := (wallLevel_false_eq_zero_iff _ _).1 h
    exact (hU u hu s t).2 hs.symm
  · rw [h0, add_zero]
    exact slotRot_zero _

/-! ### Y-links -/

/-- Finitely many flat Y-graphs in parallel planes of Euclidean space are a Y-link. -/
theorem isYLink_separatedY (n : ℕ) : IsYLink (separatedY (m := n)) :=
  ⟨inferInstance, isYGraph_separatedY, disjoint_separatedY⟩

/-- The members of a Y-link are disjoint: a Y-graph taken twice is no Y-link. -/
theorem not_isYLink_twice : ¬ IsYLink fun _ : Bool => standard := fun h => by
  obtain ⟨p, hp⟩ := (isConnected_flatY_carrier (γ := ∅) (hl := fun _ _ _ => id)
    (hn := fun _ _ => id)).nonempty
  exact Set.disjoint_left.1 (h.2.2 Bool.false_ne_true) hp hp

/-- Infinitely many disjoint Y-graphs are no Y-link. -/
theorem not_isYLink_infinite :
    (∀ n : ℕ, (separatedY (Fin.last n)).IsYGraph) ∧
      (Pairwise fun n m : ℕ => Disjoint (separatedY (Fin.last n)).carrier
        (separatedY (Fin.last m)).carrier) ∧
      ¬ IsYLink fun n : ℕ => separatedY (Fin.last n) :=
  ⟨fun _ => isYGraph_separatedY _,
    fun n m hnm => Set.disjoint_left.2 fun _ h h' => hnm (by
      simpa using (apply_zero_of_mem_separatedY h).symm.trans (apply_zero_of_mem_separatedY h')),
    fun h => Infinite.not_finite h.1⟩

/-- A basic clasper, two loops joined by an edge, is no Y-graph. -/
theorem not_isYLink_basic : ¬ IsYLink fun _ : Unit => flatPants := fun h =>
  Nat.zero_ne_one (h.2.1 ()).1

/-! ### The framed link of a Y-link -/

/-- The framed link of the standard Y-graph. -/
theorem isSurgeryLink_standard : IsSurgeryLink (fun _ : Unit => standard) fun _ => standardTube :=
  ⟨⟨inferInstance, fun _ => ⟨rfl, rfl, rfl, isConnected_flatY_carrier⟩, fun _ _ h => (h rfl).elim⟩,
    _, fun _ => isSurgeryTube_standardTube, fun _ _ h => (h rfl).elim⟩

/-- The solid tori of different members of a Y-link are disjoint. -/
theorem apply_ne_of_ne {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {o : Manifold.Orientation 𝓘(ℝ, M) M} {ι : Type*} {G : ι → GraphClasper o ∅}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M} (h : IsSurgeryLink G κ) {i j : ι}
    (hij : i ≠ j) (x : Fin (G i).numEdges × Bool) (y : Fin (G j).numEdges × Bool) (s t : ℝ) :
    κ i x (s, 0) ≠ κ j y (t, 0) := fun he => by
  obtain ⟨-, U, hκ, hU⟩ := h
  exact Set.disjoint_left.1 (hU hij) ((hκ i).apply_mem x s (by simp))
    (he ▸ (hκ j).apply_mem y t (by simp))

section Family

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M} {ι : Type*}
  {G : ι → GraphClasper oM γ} {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M}

/-- Every Y-link in a 3-manifold has a framed link. -/
theorem exists_isSurgeryLink (h : IsYLink G) : ∃ κ, IsSurgeryLink G κ := by
  have := h.1
  obtain ⟨U, κ, hκ, hU, -⟩ := GraphClasper.exists_isSurgeryTube_disjoint G h.2.2
  exact ⟨κ, h, U, hκ, hU⟩

/-- Surgery on the framed link of a single Y-graph is surgery on the Y-graph. -/
theorem isSurgeryResult {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} [Unique ι] (h : IsSurgeryLink G κ)
    (hN : IsTubeSurgery oM (κ default) oN) : (G default).IsSurgeryResult oN :=
  ⟨_, _, h.2.choose_spec.1 default, hN⟩

end Family

/-- The alternating sum over the surgeries on a family of Y-graphs uses the framed link of the
family. -/
theorem isSurgeryLink_of_isYBracket {R : Type*} [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
    {d : ℕ} {S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x : Manifold3.HomologySphereClass →₀ R} (h : Manifold3.IsYBracket R S κ x) :
    IsSurgeryLink S κ := by
  obtain ⟨U, -, -, hS, hU, -⟩ := h
  exact ⟨⟨inferInstance, fun i => (hS i).1, fun i j hij => (hU hij).mono
    (hS i).2.carrier_subset_tube (hS j).2.carrier_subset_tube⟩, U, fun i => (hS i).2, hU⟩

end Published2.YGraph.Sanity
