/-
The triangulation of a model and its lifts.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.Manifold
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.Core

/-!
# The triangulation of a model

A compact manifold with boundary tori and a complete structure on its interior is the truncation of
the structure. So a model gives it an ideal triangulation; the lifts of its tetrahedra are the
translates of the maps of the model, followed by the lift of the homeomorphism of the cores, and
their ideal vertices are the points at infinity of the translated sites.

## Main results

* `SpineCalculus.Realisation.Model.exists_triangulation`
-/

noncomputable section

open Set Filter Function Topology Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups Manifold OnePoint

namespace SpineCalculus.Realisation.Model

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {hΓ : S.Γ ≤ orientationPreserving} {k : ℕ} {g : Fin k → SL(2, ℂ)} {ε : ℝ}
  {m l : Fin k → S.Γ} {a' b' : Fin k → ℂ} {hc : S.IsCuspCoordinates m l g a' b'}
  {hk : 0 < k} {D : Model (cuspSites (hΓ := hΓ) hk hc) (cuspSiteAction (hΓ := hΓ) hk hc)}

/-- The value of the site of a vertex on its truncation triangle is the threshold. -/
theorem IsThreshold.value_point_eq (h : D.IsThreshold ε) (t : D.Tet)
    (x : truncatedTetrahedron fun _ : Fin 4 => True) {a : Fin 4} (ha : x.1 a = 2 / 3) :
    polar (D.vertex t a).vec (ofPoint (h.point t x)) = ε := by
  obtain ⟨hm, hlt, hL⟩ := h.stretch_mem (t := t) x.2.1 fun b => x.2.2 b trivial
  have ha1 : x.1 a < 1 := by linarith
  obtain ⟨hL0, hL1⟩ := h.cornerValue_mem t x.2.1 ha1
  have hd : stretchedDist (D.cornerValue ε t a x.1) (1 - x.1 a) = D.cornerValue ε t a x.1 := by
    rw [stretchedDist, ha]
    ring
  have hs := stretch_eq (D := D) (ε := ε) (t := t) x.2.1 (show 1 / 2 ≤ x.1 a by linarith) ha1
  have hza : D.stretch ε t x.1 a = 1 - D.cornerValue ε t a x.1 := by
    rw [hs, hd]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul]
    rw [show x.1 a - 1 = -(1 - x.1 a) by ring, mul_neg, div_mul_cancel₀ _ (by linarith)]
    ring
  have hcv : D.cornerValue ε t a (D.stretch ε t x.1) = D.cornerValue ε t a x.1 := by
    rw [hs]
    exact cornerValue_ray ha1 (div_pos (hd.symm ▸ hL0) (by linarith))
  obtain ⟨h1, h2, -⟩ := h.corner_spec t hm (hlt a) (by linarith)
  have hy := D.map_mem_future t _ hm hlt
  refine le_antisymm (le_of_not_gt fun hgt => ?_) ((h.le_value_point t x).1 _)
  refine absurd (h2.1 ?_) (by rw [hcv, hza]; linarith)
  show _ < polar (D.vertex t a).vec (D.map t (D.stretch ε t x.1))
  rw [value_rayPoint hy, mul_comm]
  exact mul_lt_mul_of_pos_left hgt (Real.sqrt_pos.2 hy.2)

end SpineCalculus.Realisation.Model

namespace SpineCalculus.Realisation.Model

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- **The triangulation of a model.** A compact manifold with boundary tori has an oriented ideal
triangulation with the tetrahedra and gluings of a model, whose lifts correspond to the translated
tetrahedra, have the translated sites as ideal vertices and are glued as the model says. -/
theorem exists_triangulation {r : ℕ} (T₀ : Manifold3.BoundaryTori M r) (hS : S.IsOriented)
    (hc : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
    (D : Model (cuspSites (hΓ := hS) hk hc) (cuspSiteAction (hΓ := hS) hk hc)) :
    ∃ (T : GluedTetrahedra M) (e : S.Γ × D.Tet → T.Lift S)
      (v : T.Lift S → Fin 4 → OnePoint ℂ),
      T.IsOrientedIdeal ∧ Bijective e ∧ (∀ γ δ t, e (γ * δ, t) = Lift.smul γ (e (δ, t))) ∧
      (∀ Λ : T.Lift S, Λ.HasIdealVertices (v Λ)) ∧
      (∀ γ t c, v (e (γ, t)) c = cuspPoint hS g (γ • D.vertex t c)) ∧
      ∀ γ f, ((e (γ, (D.side (f, false)).1)).IsGlued (D.side (f, false)).2
          (e (γ * D.deck f, (D.side (f, true)).1)) ∧
        (T.neighbourSide (e (γ, (D.side (f, false)).1)).tet (D.side (f, false)).2).2 =
          (D.side (f, true)).2) ∧
        ((e (γ * D.deck f, (D.side (f, true)).1)).IsGlued (D.side (f, true)).2
          (e (γ, (D.side (f, false)).1)) ∧
        (T.neighbourSide (e (γ * D.deck f, (D.side (f, true)).1)).tet (D.side (f, true)).2).2 =
          (D.side (f, false)).2) := by
  obtain ⟨ε, h⟩ := D.exists_isThreshold
  obtain ⟨M₀, em, H, -⟩ := hc.exists_isHoroballTruncationBy (fun _ => ε⁻¹)
    fun _ => (one_lt_inv₀ h.pos).2 h.lt_one
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨Φ, -, G, -, -, hG, -, hGeq, hGhoro⟩ := exists_coreHomeomorph T₀ S H hE
    (c := fun i => (η i + ε⁻¹) / 2) (fun i => by linarith [hE.eta_lt i])
    fun i => by linarith [hE.eta_lt i]
  obtain ⟨F, hF⟩ := h.exists_core_homeomorph H
  let T : GluedTetrahedra M :=
    { Tet := D.Tet, Face := D.Face, side := D.side, perm := D.perm, perm_apex := D.perm_apex,
      ideal := fun _ _ => True, ideal_perm := fun _ _ _ => Iff.rfl, homeo := F.trans Φ }
  let inc : puncturedTetrahedron → truncatedTetrahedron (fun _ : Fin 4 => True) := fun x =>
    ⟨x.1, x.2.1, fun c _ => (x.2.2 c).le⟩
  have hincc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hval : ∀ (γ : S.Γ) (t : D.Tet) (x : puncturedTetrahedron) (v : CuspSite hS g),
      polar v.vec (ofPoint (γ.1 (h.point t (inc x)))) =
        polar (γ⁻¹ • v).vec (ofPoint (h.point t (inc x))) := fun γ t x v => by
    rw [Orbit.vec_smul, ← S.polar_linearAction hS γ (S.linearAction hS γ⁻¹ v.vec),
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      S.linearAction_ofPoint hS γ]
  have hmem : ∀ (γ : S.Γ) (t : D.Tet) (x : puncturedTetrahedron),
      S.otherHomeomorph (S.proj (γ.1 (h.point t (inc x)))) ∈
        Canon.IsHoroballTruncationBy.openCore (fun _ => ε⁻¹) E := fun γ t x => by
    rw [otherHomeomorph_proj]
    exact (proj_mem_openCore_iff hS H hE h.pos _).2 fun v =>
      ((h.le_value_point t (inc x)).2 x.2.2 _).trans_eq (hval γ t x v).symm
  have hproj : ∀ (γ : S.Γ) (p : UpperHalfSpace), S.proj (γ.1 p) = S.proj p := fun γ p =>
    congrArg S.homeomorph.symm (Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩))
  let L₁ : D.Tet → T.Lift S := fun t =>
    { tet := t
      map := ⟨fun x => G ⟨(1 : S.Γ).1 (h.point t (inc x)), hmem 1 t x⟩,
        G.continuous.comp (((1 : S.Γ).1.continuous.comp
          ((h.continuous_point t).comp hincc)).subtype_mk _)⟩
      proj_map := fun x => (hG _ (F (Quot.mk _ ⟨t, inc x⟩)) (by
        rw [hproj, otherHomeomorph_proj, hF]
        rfl)).symm }
  let e : S.Γ × D.Tet → T.Lift S := fun p => Lift.smul p.1 (L₁ p.2)
  have hemap : ∀ γ t x, (e (γ, t)).map x = G ⟨γ.1 (h.point t (inc x)), hmem γ t x⟩ := fun γ t x =>
    (hGeq γ.1 γ.2 _ _ rfl).symm
  have hbij : Bijective e := by
    refine ⟨fun p q hpq => ?_, fun Λ => ?_⟩
    · obtain ⟨γ, t⟩ := p
      obtain ⟨γ', t'⟩ := q
      obtain rfl : t = t' := congrArg GluedTetrahedra.Lift.tet hpq
      obtain ⟨δ, -, hδ⟩ := Lift.existsUnique_smul (L := L₁ t) (L' := e (γ, t)) rfl
      rw [hδ γ rfl, hδ γ' hpq.symm]
    · obtain ⟨γ, hγ, -⟩ := Lift.existsUnique_smul (L := L₁ Λ.tet) (L' := Λ) rfl
      exact ⟨(γ, Λ.tet), hγ⟩
  have hvert : ∀ γ t, (e (γ, t)).HasIdealVertices fun c =>
      cuspPoint hS g (γ • D.vertex t c) := by
    intro γ t c y hy hyc
    obtain ⟨δ, i, hδ⟩ := (γ • D.vertex t c).exists_of_eq
    show Tendsto _ _ (idealNhds (cuspPoint hS g (γ • D.vertex t c)))
    rw [← hδ, cuspPoint_of (hΓ := hS) (g := g) (moebius_deckMatrix hS δ) i]
    have hy' : ∀ d, True → y d ≤ 2 / 3 := fun d _ => by
      rcases eq_or_ne d c with rfl | hd
      · exact hyc.le
      · have := Finset.add_le_sum (fun i _ => hy.1 i) (Finset.mem_univ d) (Finset.mem_univ c) hd
        rw [hy.2, hyc] at this
        linarith
    let q : puncturedTetrahedron →
        {q // S.otherHomeomorph (S.proj q) ∈
          Canon.IsHoroballTruncationBy.openCore (fun _ => ε⁻¹) E} := fun x =>
      ⟨(δ⁻¹ * γ).1 (h.point t (inc x)), hmem (δ⁻¹ * γ) t x⟩
    have hrel : ∀ x, (e (γ, t)).map x =
        (deckMatrix hS δ * g i) • ((g i)⁻¹ • G (q x)) := fun x => by
      rw [hemap, mul_smul, smul_inv_smul]
      refine (hGeq δ.1 δ.2 (q x) _ ?_).trans (moebius_lift_apply hS δ _).symm
      show _ = δ.1 ((δ⁻¹ * γ).1 (h.point t (inc x)))
      rw [show δ.1 ((δ⁻¹ * γ).1 (h.point t (inc x))) =
        (δ * (δ⁻¹ * γ)).1 (h.point t (inc x)) from rfl, mul_inv_cancel_left]
    have hheight : ∀ x : puncturedTetrahedron, ((g i)⁻¹ • (q x).1).t =
        1 / polar (D.vertex t c).vec (ofPoint (h.point t (inc x))) := fun x => by
      have hw : (D.vertex t c).vec =
          S.linearAction hS (γ⁻¹ * δ) (horoballVector (g i)) := by
        have h1 : S.linearAction hS δ (horoballVector (g i)) =
            S.linearAction hS γ (D.vertex t c).vec := congrArg Orbit.vec hδ
        rw [map_mul, Module.End.mul_apply, h1, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
          map_one, Module.End.one_apply]
      rw [hw, ← S.polar_linearAction hS (δ⁻¹ * γ), ← Module.End.mul_apply, ← map_mul,
        show δ⁻¹ * γ * (γ⁻¹ * δ) = 1 by group, map_one, Module.End.one_apply,
        S.linearAction_ofPoint hS]
      have := polar_horoballVector (g i) ((g i)⁻¹ • (q x).1)
      rw [smul_inv_smul] at this
      rw [show (δ⁻¹ * γ).1 (h.point t (inc x)) = (q x).1 from rfl, this, one_div_one_div]
    refine ((tendsto_smul_idealNhds _ _).comp (tendsto_idealNhds_infty_of_t
      (h := fun x => (g i)⁻¹ • G (q x)) (tendsto_atTop.2 fun R => ?_))).congr fun x => (hrel x).symm
    obtain ⟨δR, hδR, hR⟩ := (hGhoro i).2 R
    have hcont : Continuous fun z : truncatedTetrahedron (fun _ : Fin 4 => True) =>
        polar (D.vertex t c).vec (ofPoint (h.point t z)) :=
      (continuous_polar _).comp (continuous_ofPoint.comp (h.continuous_point t))
    have hlim : Tendsto (fun x : puncturedTetrahedron =>
        1 / polar (D.vertex t c).vec (ofPoint (h.point t (inc x))))
        (comap Subtype.val (𝓝 y)) (𝓝 ε⁻¹) := by
      have h0 : Tendsto inc (comap Subtype.val (𝓝 y))
          (𝓝 (⟨y, hy, hy'⟩ : truncatedTetrahedron fun _ : Fin 4 => True)) := by
        rw [nhds_subtype, tendsto_comap_iff]
        exact tendsto_comap
      have h1 := (hcont.tendsto _).comp h0
      rw [h.value_point_eq t ⟨y, hy, hy'⟩ hyc] at h1
      simpa [one_div, comp_def] using h1.inv₀ h.pos.ne'
    filter_upwards [hlim.eventually_const_lt hδR] with x hx
    exact (hR (q x) ((hheight x).symm ▸ hx)).le
  choose inv hinv using hbij.2
  have hv : ∀ γ t c, (fun Λ d => cuspPoint hS g ((inv Λ).1 • D.vertex (inv Λ).2 d)) (e (γ, t)) c =
      cuspPoint hS g (γ • D.vertex t c) := fun γ t c => by
    have := hbij.1 (hinv (e (γ, t)))
    simp only [this]
  have hglued : ∀ γ f, (e (γ, (D.side (f, false)).1)).IsGlued (D.side (f, false)).2
      (e (γ * D.deck f, (D.side (f, true)).1)) := fun γ f => by
    refine ⟨(congrArg Prod.fst (T.neighbourSide_side_false f)).symm, fun x y hx hy => ?_⟩
    have hy' : y.1 = x.1 ∘ (D.perm f).symm :=
      hy.trans (congrArg (fun π : Equiv.Perm (Fin 4) => x.1 ∘ ⇑π.symm) (T.gluingPerm_side_false f))
    rw [hemap, hemap]
    refine congrArg G (Subtype.ext ?_)
    show γ.1 ((D.deck f).1 (h.point _ (inc y))) = γ.1 (h.point _ (inc x))
    rw [h.smul_point_eq f (inc x) hx (inc y) hy']
  refine ⟨T, e, fun Λ d => cuspPoint hS g ((inv Λ).1 • D.vertex (inv Λ).2 d),
    ⟨fun _ _ => trivial, D.sign_perm⟩, hbij, fun γ δ t => Lift.mul_smul γ δ (L₁ t),
    fun (Λ : T.Lift S) => ?_, hv, fun γ f =>
      ⟨⟨hglued γ f, congrArg Prod.snd (T.neighbourSide_side_false f)⟩, ?_,
        congrArg Prod.snd (T.neighbourSide_side_true f)⟩⟩
  · obtain ⟨⟨γ, t⟩, rfl⟩ := hbij.2 Λ
    rw [funext (hv γ t)]
    exact hvert γ t
  · have := Lift.isGlued_symm (hglued γ f)
    rwa [show (T.neighbourSide (e (γ, (D.side (f, false)).1)).tet (D.side (f, false)).2).2 =
      (D.side (f, true)).2 from congrArg Prod.snd (T.neighbourSide_side_false f)] at this

end SpineCalculus.Realisation.Model

end
