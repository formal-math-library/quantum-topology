/-
Diagrams of trisections of genus one with one one-handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Trisection.Proofs.DiagramPieces
import Canon.Trisection.Proofs.Move.FaceDiscs
import Canon.Trisection.Proofs.Move.GenusOneCoordinates

/-!
# Diagrams of trisections of genus one with one one-handle are one block

A trisection of genus one whose piece `i` has one one-handle and whose other pieces have none has
a diagram of three curves on the torus: those of the colours `i` and `i + 1` are parallel and
bound an annulus, and the curve of the colour `i + 2` crosses it in one arc.

## Main results

* `HandleCalculus.IsTrisection.exists_genusOneDiagram`.
-/

open Set Function Metric Topology Canon WaldhausenSphere
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A longitude of the torus crosses the meridian transversally. -/
theorem isTransverse_longitude_meridian (c : Circle) :
    (Skein.Torus.curve (1, c) 1 0 isCoprime_one_left).IsTransverse
      (Skein.Torus.curve (1, 1) 0 1 isCoprime_one_right) := by
  intro s t _
  set γ := Skein.Torus.curve (1, c) 1 0 isCoprime_one_left
  set δ := Skein.Torus.curve (1, 1) 0 1 isCoprime_one_right
  have hs : ∀ u, (γ.toFun u).2 = c := fun u => by simp [γ, Skein.Torus.curve, Skein.Torus.line]
  have ht : ∀ u, (δ.toFun u).1 = 1 := fun u => by simp [δ, Skein.Torus.curve, Skein.Torus.line]
  have h2 : (γ.velocity s).2 = 0 := by
    have := mfderiv_comp (I' := (𝓡 1).prod (𝓡 1)) s (g := (Prod.snd : Circle × Circle → Circle))
      mdifferentiableAt_snd (γ.contMDiff_toFun.mdifferentiableAt (by simp) (x := s))
    rw [show (Prod.snd : Circle × Circle → Circle) ∘ γ.toFun = fun _ => c from funext hs,
      mfderiv_const, mfderiv_snd] at this
    exact (DFunLike.congr_fun this (1 : ℝ)).symm
  have h1 : (δ.velocity t).1 = 0 := by
    have := mfderiv_comp (I' := (𝓡 1).prod (𝓡 1)) t (g := (Prod.fst : Circle × Circle → Circle))
      mdifferentiableAt_fst (δ.contMDiff_toFun.mdifferentiableAt (by simp) (x := t))
    rw [show (Prod.fst : Circle × Circle → Circle) ∘ δ.toFun = fun _ => (1 : Circle) from funext ht,
      mfderiv_const, mfderiv_fst] at this
    exact (DFunLike.congr_fun this (1 : ℝ)).symm
  have hx : (γ.velocity s).1 ≠ 0 := fun h0 => γ.immersion s (Prod.ext h0 h2)
  have hy : (δ.velocity t).2 ≠ 0 := fun h0 => δ.immersion t (Prod.ext h1 h0)
  rw [eq_top_iff]
  rintro ⟨u, v⟩ -
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin hx u
  obtain ⟨b, hb⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin hy v
  refine Submodule.mem_span_pair.2 ⟨a, b, Prod.ext ?_ ?_⟩
  · simp [ha, h1]
  · simp [hb, h2]

variable {X : Manifold.OrientedManifold.{0} (𝓡 4)} {P : Fin 3 → Set X.carrier} {i : Fin 3}

/-- **A trisection of genus one with one one-handle has a diagram of one block**, with a point
off its annulus and its crossing curve. -/
theorem IsTrisection.exists_genusOneDiagram (hP : IsTrisection 1 (Pi.single i 1) P) :
    ∃ (T : Trisection.Diagram)
      (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier),
      IsDiagramTube T X Φ P ∧ T.genus = 1 ∧ T.k = Pi.single i 1 ∧
      ∃ A : Circle × ℝ → T.surface.carrier,
        IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1) ∧
        InjOn A (univ ×ˢ Icc (0 : ℝ) 1) ∧
        range (fun u => A (u, 0)) = T.system i ∧
        range (fun u => A (u, 1)) = T.system (i + 1) ∧
        A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.system (i + 2) = A '' ({1} ×ˢ Icc (0 : ℝ) 1) ∧
        ∃ x, x ∉ A '' (univ ×ˢ Icc (0 : ℝ) 1) ∧ x ∉ T.system (i + 2) := by
  have := hP.compactSpace
  obtain ⟨S, _, _, _, _, _, _, _, Φ, h⟩ := hP.isLocallyTrisected.exists_sectorTube
    (isClosed_iInter hP.isClosed_piece)
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨R, hR⟩ := exists_orientation_preserves_prod X.orientation h.isLocalDiffeomorph
    (by rw [finrank_euclideanSpace_fin]; decide)
  obtain ⟨ψ, hi₀, hi₁, hi₂⟩ := hP.exists_genusOneCoordinates h R.toOther
  obtain ⟨hc1, hc2, hne⟩ : i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 ∧
      (i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2) := by clear hP hi₀ hi₁ hi₂; revert i; decide
  -- the three curves
  let lg : Circle → SimpleClosedCurve (𝓡 2) S := fun c =>
    (Skein.Torus.curve (1, c) 1 0 isCoprime_one_left).mapDiffeomorph ψ
  let mer : SimpleClosedCurve (𝓡 2) S :=
    (Skein.Torus.curve (1, 1) 0 1 isCoprime_one_right).mapDiffeomorph ψ
  have hlg : ∀ c t, lg c t = ψ (Circle.exp (2 * π * t), c) := fun c t => by
    simp [lg, Skein.Torus.curve, Skein.Torus.line]
  have hmer : ∀ t, mer t = ψ (1, Circle.exp (2 * π * t)) := fun t => by
    simp [mer, Skein.Torus.curve, Skein.Torus.line]
  have hsurj : Surjective fun t : ℝ => Circle.exp (2 * π * t) := fun w => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective w
    exact ⟨u / (2 * π), congrArg Circle.exp (mul_div_cancel₀ u (by positivity))⟩
  have hlgr : ∀ c, (lg c).range = range fun w => ψ (w, c) := fun c => by
    rw [← hsurj.range_comp fun w => ψ (w, c)]
    exact congrArg range (funext (hlg c))
  have hmerr : mer.range = range fun w => ψ (1, w) := by
    rw [← hsurj.range_comp fun w => ψ (1, w)]
    exact congrArg range (funext hmer)
  let e : Circle := Circle.exp 1
  have he : e ≠ 1 := fun h1 => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
    have h2 := Real.pi_gt_three
    rcases le_or_gt m 0 with hm0 | hm0
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
  let z : Fin 3 → SimpleClosedCurve (𝓡 2) S := fun c =>
    if c = i + 2 then mer else if c = i + 1 then lg e else lg 1
  have hz0 : z i = lg 1 := (if_neg hne.2.1.symm).trans (if_neg hne.1.symm)
  have hz1 : z (i + 1) = lg e := (if_neg hne.2.2).trans (if_pos rfl)
  have hz2 : z (i + 2) = mer := if_pos rfl
  have hcases : ∀ c, c = i ∨ c = i + 1 ∨ c = i + 2 := by
    clear hP hi₀ hi₁ hi₂ hz0 hz1 hz2 z hc1 hc2 hne; revert i; decide
  have hdiscs : ∀ c, HasFaceDisc P Φ c (z c) := fun c => by
    rcases hcases c with rfl | rfl | rfl
    · obtain ⟨D, hD, hDm, hDt⟩ := hi₀
      exact ⟨D, hD, hDm, fun t => (hDt t).trans (by rw [hz0, hlg])⟩
    · obtain ⟨D, hD, hDm, hDt⟩ := hi₁
      obtain ⟨D', hD', hDm', hDt'⟩ := exists_disc_of_homotopy hD hDm
        (H := fun q : ℝ × ℝ => Φ (ψ (Circle.exp (2 * π * q.2), Circle.exp q.1), 0))
        (h.isOpenEmbedding.continuous.comp
          ((ψ.continuous.comp (by fun_prop)).prodMk continuous_const))
        (fun u t => by
          show Φ _ = Φ _
          rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
        (fun q => ⟨h.core_mem _ _, h.core_mem _ _⟩) (fun t => by simp [hDt])
      refine ⟨D', hD', fun w hw => ?_, fun t => (hDt' t).trans (by rw [hz1, hlg])⟩
      rw [hc1]
      exact hDm' w hw
    · obtain ⟨D, hD, hDm, hDt⟩ := hi₂
      refine ⟨D, hD, fun w hw => ?_, fun t => (hDt t).trans (by rw [hz2, hmer])⟩
      rw [hc2]
      exact hDm w hw
  choose γ hγ hγt using fun c => (z c).exists_isSmoothEmbedding_circle R.toOther
  have hrange : ∀ c, range (γ c) = (z c).range := fun c => by
    rw [← SimpleClosedCurve.range_ofCircle (hγ c)]
    exact congrArg SimpleClosedCurve.range (SimpleClosedCurve.ext_toFun (funext (hγt c)))
  have hconn : ∀ c, IsConnected (z c).rangeᶜ := fun c => by
    have hcirc : ∀ w : Circle, IsConnected ({w}ᶜ : Set Circle) := fun w => by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
      have : ({Circle.exp θ}ᶜ : Set Circle) = Circle.exp '' Ioo θ (θ + 2 * π) := by
        ext u
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        obtain ⟨s', hs', e₀⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) s θ
        rw [e₀]
        constructor
        · intro hu
          refine ⟨_, ⟨hs'.1.lt_of_ne fun e' => hu ?_, hs'.2⟩, rfl⟩
          rw [e']; rfl
        · rintro ⟨s₁, hs₁, e'⟩ (hu : Circle.exp _ = _)
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e'.trans hu)
          have h2 : (0 : ℝ) < 2 * π := by positivity
          rcases le_or_gt m 0 with hm0 | hm0
          · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
            nlinarith [hs₁.1, hs₁.2]
          · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
            nlinarith [hs₁.1, hs₁.2]
      rw [this]
      exact (isConnected_Ioo (by linarith [Real.pi_pos])).image _ Circle.exp.continuous.continuousOn
    have h1 : ∀ a, ((lg a).range)ᶜ = ψ '' (univ ×ˢ {a}ᶜ) := fun a => by
      rw [hlgr, show (univ ×ˢ ({a}ᶜ : Set Circle)) = (range fun w : Circle => (w, a))ᶜ by
        ext p; simp [Prod.ext_iff, eq_comm], image_compl_eq (show Bijective ⇑ψ from ψ.bijective),
        ← range_comp]
      rfl
    have h2 : mer.rangeᶜ = ψ '' (({1}ᶜ : Set Circle) ×ˢ univ) := by
      rw [hmerr, show (({1}ᶜ : Set Circle) ×ˢ (univ : Set Circle)) =
          (range fun w : Circle => ((1 : Circle), w))ᶜ by
        ext p; simp [Prod.ext_iff, eq_comm], image_compl_eq (show Bijective ⇑ψ from ψ.bijective),
        ← range_comp]
      rfl
    rcases hcases c with rfl | rfl | rfl
    · rw [hz0, h1]
      exact (isConnected_univ.prod (hcirc _)).image _ ψ.continuous.continuousOn
    · rw [hz1, h1]
      exact (isConnected_univ.prod (hcirc _)).image _ ψ.continuous.continuousOn
    · rw [hz2, h2]
      exact ((hcirc _).prod isConnected_univ).image _ ψ.continuous.continuousOn
  have hdis : ∀ a b, a ≠ b → Disjoint (lg a).range (lg b).range := fun a b hab => by
    rw [hlgr, hlgr]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hab (congrArg Prod.snd (ψ.injective hv)).symm
  have htr : ∀ c c', c ≠ c' → (z c).IsTransverse (z c') := by
    have hd : ∀ a b, a ≠ b → (lg a).IsTransverse (lg b) := fun a b hab s t hst =>
      (disjoint_left.1 (hdis a b hab) ⟨s, rfl⟩ ⟨t, hst.symm⟩).elim
    have hm : ∀ a, (lg a).IsTransverse mer := fun a =>
      (isTransverse_longitude_meridian a).mapDiffeomorph ψ
    intro c c' hcc
    rcases hcases c with rfl | rfl | rfl <;> rcases hcases c' with hc' | hc' | hc' <;> subst hc'
    all_goals first
      | exact absurd rfl hcc
      | simp only [hz0, hz1, hz2]
    exacts [hd _ _ he.symm, hm _, hd _ _ he, hm _, (hm _).symm, (hm _).symm]
  have hno : Disjoint ((z 0).range ∩ (z 1).range) (z 2).range := by
    refine disjoint_left.2 fun p ⟨h0, h1⟩ h2 => ?_
    have hall : ∀ c, p ∈ (z c).range := fun c => by
      fin_cases c
      exacts [h0, h1, h2]
    exact disjoint_left.1 (hdis 1 e he.symm) (hz0 ▸ hall i) (hz1 ▸ hall (i + 1))
  have hdisc : ∀ c (j : Fin 1), BoundsFaceDisc P Φ c (γ c) := fun c _ =>
    (hdiscs c).boundsFaceDisc hP h (hγ c).isEmbedding.continuous (hγ c).isEmbedding.injective
      (hrange c)
  have hTD : Trisection.AreDiagramCurves 1 (Pi.single i 1) fun c (_ : Fin 1) => γ c :=
    { isSmoothEmbedding := fun c _ => hγ c
      transverse := fun c c' hcc _ _ s t e' =>
        linearIndependent_velocity_of_isTransverse (htr c c' hcc) (hγt c) (hγt c') e'
      noTriple := fun _ _ _ => by simpa only [hrange] using hno
      heegaard := fun c => hP.exists_heegaard h _ (fun c _ => (hγ c).isEmbedding)
        (fun c j j' hjj => absurd (Subsingleton.elim j j') hjj)
        (fun c => by simpa only [iUnion_const, hrange] using hconn c) hdisc c }
  have hsys : ∀ c, (Trisection.Diagram.ofCurves { carrier := S, orientation := R } hTD).system c =
      (z c).range := fun c => (iUnion_const (ι := Fin 1) (range (γ c))).trans (hrange c)
  have hpi : Circle.exp π = -1 := Subtype.ext (by simp [Circle.coe_exp])
  refine ⟨.ofCurves { carrier := S, orientation := R } hTD, Φ,
    ⟨h.isOpenEmbedding, h.isLocalDiffeomorph, hR, hP.iUnion_eq, h.preimage_eq, ?_, fun c => ?_,
      fun c => hP.exists_faceHomeomorph c, hdisc⟩, rfl, rfl,
    fun q => ψ (q.1, Circle.exp q.2), ?_, ?_, ?_, ?_, ?_, ψ (-1, -1), ?_, ?_⟩
  · refine Eq.trans ?_ h.iInter_eq
    ext y
    rw [mem_iInter_fin_three 0]
    exact ⟨fun hy => ⟨hy.1.1, hy.1.2, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := hP.piece c
    exact h.exists_cornerData ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨q, hq⟩
    exact IsLocalDiffeomorphAt.comp (𝓡 2) S
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1)
        (Manifold.isLocalDiffeomorph_circleExp q.2)) (ψ.isLocalDiffeomorph _)
  · rintro ⟨u, s⟩ ⟨-, hs⟩ ⟨v, t⟩ ⟨-, ht⟩ e'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ψ.injective e')
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have := Real.pi_gt_three
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
        nlinarith [hs.1, hs.2, ht.1, ht.2]
      · exact hm0
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith [hs.1, hs.2, ht.1, ht.2]
    exact Prod.ext h1 (by simpa [hm0] using hm)
  · simp only [hsys, hz0, hlgr, Circle.exp_zero]
    rfl
  · simp only [hsys, hz1, hlgr, e]
    rfl
  · simp only [hsys, hz2, hmerr]
    ext p
    constructor
    · rintro ⟨⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, w, hw⟩
      obtain rfl := congrArg Prod.fst (ψ.injective hw)
      exact ⟨(1, s), ⟨rfl, hs⟩, rfl⟩
    · rintro ⟨⟨u, s⟩, ⟨rfl : u = 1, hs⟩, rfl⟩
      exact ⟨⟨(1, s), ⟨mem_univ _, hs⟩, rfl⟩, _, rfl⟩
  · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, e'⟩
    have h2 : Circle.exp s = -1 := congrArg Prod.snd (ψ.injective e')
    rw [← hpi] at h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have := Real.pi_gt_three
    rcases le_or_gt m (-1) with hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm0
      nlinarith [hs.1, hs.2]
    · have : (0 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hm0
      nlinarith [hs.1, hs.2]
  · simp only [hsys, hz2, hmerr]
    rintro ⟨w, hw⟩
    have h1 : (1 : Circle) = -1 := congrArg Prod.fst (ψ.injective hw)
    exact Circle.exp_pi_ne_one (hpi.trans h1.symm)

end HandleCalculus

end
