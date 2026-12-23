import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Parallel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Pullback
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# Degrees on the new cores of a surgery of the sphere

A small parallel of a new core decides the degree of its component. So a loop added to the graph
moves the degree by a signed linking number times its own degree, the degree vanishes where the
core runs parallel to a component of a link read as a surgery, and where the surgery agrees near
the core with another reading it is the degree of that reading.

## Main results

* `Canon.SphereSurgery.exists_degree_addLoop`
* `Canon.ColouredTriple.IsReadBy.degree_eq_zero_of_parallel`
* `Canon.ColouredTriple.IsReadBy.degree_eq_of_eventually_eq`
-/

noncomputable section

open CategoryTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology Real

namespace Canon

open UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parallels inside a thin tube that avoids a loop link it as the core does. -/
theorem exists_linkingNumber_parallel {f : ℝ × ℂ → E3} {κ : ℝ → E3} {z : ℂ}
    (hf : ∀ t v, ‖v‖ ≤ ‖z‖ → ContDiffAt ℝ ∞ f (t, v)) (hp : ∀ t v, f (t + 1, v) = f (t, v))
    (h₀ : AreDisjointLoops (fun t => f (t, 0)) κ)
    (hne : ∀ t v, ‖v‖ ≤ ‖z‖ → ∀ s, f (t, v) ≠ κ s) :
    ∃ h : AreDisjointLoops (fun t => f (t, z)) κ, linkingNumber h = linkingNumber h₀ := by
  have hz : ContDiff ℝ ∞ fun t => f (t, z) := contDiff_iff_contDiffAt.2 fun t =>
    (hf t z le_rfl).comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd : AreDisjointLoops (fun t => f (t, z)) κ :=
    ⟨hz.of_le (by simp), h₀.contDiff_right, fun t => hp t z, h₀.periodic_right,
      fun s t => hne s z le_rfl t⟩
  let c : ℝ → ℝ := fun u => max 0 (min u 1)
  have hc : Continuous c := by fun_prop
  have hnorm : ∀ u, ‖(c u : ℂ) * z‖ ≤ ‖z‖ := fun u => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_right _ _))
  have hH : Continuous (uncurry fun u t => f (t, (c u : ℂ) * z)) :=
    continuous_iff_continuousAt.2 fun q => ContinuousAt.comp
      (g := f) (f := fun q : ℝ × ℝ => (q.2, (c q.1 : ℂ) * z)) (hf q.2 _ (hnorm q.1)).continuousAt
      (by fun_prop)
  refine ⟨hd, ?_⟩
  rw [← linkingNumber_comm hd, ← linkingNumber_comm h₀]
  refine (GridPolygon.linkingNumber_eq_of_deformation h₀.symm hd.symm hH
    (fun u => by simpa using hp 0 ((c u : ℂ) * z)) (fun t => by simp [c]) (fun t => by simp [c])
    fun u t s => (hne t _ (hnorm u) s).symm).symm

variable {r : ℕ} [r.AtLeastTwo]

/-- A loop added to the graph adds to the degree of a component, up to a sign fixed by the surgery,
the linking number of the small parallels of its new core with the loop times its degree. -/
theorem SphereSurgery.exists_degree_addLoop (P : SphereSurgery)
    (c : Fin P.link.numComponents) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (r : ℕ) [r.AtLeastTwo] (R₀ R H₀ : SpaceRibbonGraph r)
      (U : SpatialFramedLink) (V : UnrolledWeightModule r)
      (hd : Disjoint U.toFramedLink.image R.1.image) (u : Fin U.numComponents) (l : ℤ)
      (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (θ' : singularHomology 1 ↥(R.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (v : ℂ)
      (g₀ g : Fin P.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      (∀ (γ₀ : ℝ → E3)
          (γ : C(Circle, ↥(R.withLoops U.toFramedLink (fun _ => V) hd).inSphere.imageᶜ))
          (γ' : C(Circle, ↥R.inSphere.imageᶜ)) (i : Fin U.numComponents)
          (h : AreDisjointLoops γ₀ (U.curve i)),
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
          (∀ w, (γ' w : SphereThree) = γ w) →
          θ' (loopHomologyClass γ) =
            θ (loopHomologyClass γ') + linkingNumber h • QuotientAddGroup.mk v) →
      (R.sphereTriple θ).IsReadBy P.link P.glue R₀ g₀ →
      ((R.withLoops U.toFramedLink (fun _ => V) hd).sphereTriple θ').IsReadBy P.link P.glue H₀ g →
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ (γ₀ : ℝ → E3) (h : AreDisjointLoops γ₀ (U.curve u)),
        (∀ t, toSphereThree (γ₀ t) = P.core c (t, z)) ∧ linkingNumber h = l) →
      g c = g₀ c + (s * l) • QuotientAddGroup.mk v := by
  obtain ⟨s, hs, hpar⟩ := P.exists_parallel_sign c
  refine ⟨s, hs, fun r _ R₀ R H₀ U V hd u l θ θ' v g₀ g hθ' h₀ hH hl => ?_⟩
  obtain ⟨z, ⟨γ', hγ', hg₀⟩, ⟨γ, hγ, hg⟩, γ₀, hd₀, hγ₀, hlk⟩ :=
    ((hpar r R₀ R θ g₀ h₀).and ((hpar r H₀ _ θ' g hH).and hl)).exists
  have e : ∀ w, (γ' w : SphereThree) = γ w := fun w => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective w
    rw [show a = 2 * π * (a / (2 * π)) by field_simp, hγ', hγ]
  rw [hg, hθ' γ₀ γ γ' u hd₀ (fun t => (hγ t).trans (hγ₀ t).symm) e, hlk, hg₀]
  rcases hs with rfl | rfl <;> simp [add_comm]

namespace ColouredTriple.IsReadBy

variable {X : ColouredTriple r} {L L' : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
  {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
  {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {cL : Fin L.numComponents → UnrolledWeightModule r}
  {hd : Disjoint L.toFramedLink.image G.1.image}
  {θ : singularHomology 1 ↥(G.withLoops L.toFramedLink cL hd).inSphere.imageᶜ →+
    ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {P : SphereSurgery} {R₀ : SpaceRibbonGraph r}
  {g₀ : Fin P.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- A component whose core has its small parallels among the parallels of a component of a link
read as a surgery has degree zero in the class of the complement of that link. -/
theorem degree_eq_zero_of_parallel
    (h₀ : ((G.withLoops L.toFramedLink cL hd).sphereTriple θ).IsReadBy P.link P.glue R₀ g₀)
    (hR : X.IsReadBy L ψ G g) (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hθ : ∀ (γ : C(Circle, ↥(G.withLoops L.toFramedLink cL hd).inSphere.imageᶜ))
      (γ' : C(Circle, ↥X.graph.imageᶜ)), (∀ w, (γ' w : X.manifold.carrier) = ψ (γ w)) →
      θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ'))
    (c : Fin P.link.numComponents) (j : Fin L.numComponents) {δ : ℝ} (hδ : 0 < δ)
    (hcore : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ w : ℂ,
      (∀ t, P.core c (t, z) = toSphereThree (τ j (t, squeeze δ w))) ∧
        ∀ t v, ‖v‖ ≤ ‖w‖ → τ j (t, squeeze δ v) ∉ G.1.image) :
    g₀ c = 0 := by
  let R := G.withLoops L.toFramedLink cL hd
  obtain ⟨s, -, hpar⟩ := P.exists_parallel_sign c
  obtain ⟨z, ⟨γ, hγ, hg₀⟩, w, hw, hdisc⟩ := ((hpar r R₀ R θ g₀ h₀).and hcore).exists
  rw [hg₀]
  refine (congrArg (s • ·) ?_).trans (smul_zero (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) s)
  have himg : R.inSphere.image = toSphereThree '' (L.toLink.image ∪ G.1.image) :=
    G.image_inSphere_withLoops L cL hd
  have hw0 : w ≠ 0 := fun e => (γ (Circle.exp (2 * π * 0))).2 <| by
    refine himg.symm.subset ?_
    rw [hγ, hw, e, squeeze_zero, hg.tubes.core]
    exact mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨j, 0, rfl⟩))
  obtain ⟨δ₀, hδ₀, hzero⟩ := hR.omega_parallel_eq_zero hg j
  set ρ : ℝ := min ‖w‖ (δ₀ / (2 * δ))
  have hρ : 0 < ρ := lt_min (norm_pos_iff.2 hw0) (by positivity)
  let c₀ : ℝ → ℝ := fun x => max 0 (min x 1)
  have hc₀ : ∀ x, 0 ≤ c₀ x ∧ c₀ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let p : ℝ → ℂ := fun x =>
    (((1 - c₀ x) * ‖w‖ + c₀ x * ρ : ℝ) : ℂ) *
      Complex.exp (((1 - c₀ x) * Complex.arg w : ℝ) * Complex.I)
  have hp : ∀ x, p x ≠ 0 ∧ ‖p x‖ ≤ ‖w‖ := fun x => by
    obtain ⟨h0, h1⟩ := hc₀ x
    have hpos : 0 < (1 - c₀ x) * ‖w‖ + c₀ x * ρ := by
      rcases h0.eq_or_lt with h | h
      · simp [← h, hw0]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (norm_nonneg _))
          (mul_pos h hρ)
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hpos.le]
    nlinarith [min_le_left ‖w‖ (δ₀ / (2 * δ))]
  have hmem : ∀ x t, τ j (t, squeeze δ (p x)) ∈ (L.toLink.image ∪ G.1.image)ᶜ := fun x t h =>
    h.elim (fun h => by
      obtain ⟨i, a, e⟩ := mem_iUnion.1 h
      exact (hp x).1 (squeeze_injective (δ := δ) <| by
        rw [squeeze_zero]
        exact (hg.tubes.eq_imp i j _ _ ((hg.tubes.core i a).trans e)).2.1.symm))
      (hdisc t _ (hp x).2)
  have hp0 : p 0 = w := by simp [p, c₀, Complex.norm_mul_exp_arg_mul_I]
  have hp1 : p 1 = (ρ : ℂ) := by simp [p, c₀]
  set ρ' : ℝ := δ * (√(1 + ρ ^ 2))⁻¹ * ρ
  have hsq : squeeze δ (ρ : ℂ) = (ρ' : ℂ) := by
    rw [squeeze_eq hδ, Complex.real_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    push_cast [ρ']
    ring
  have hρ' : ρ' ∈ Ioo 0 δ₀ := by
    refine ⟨by positivity, ?_⟩
    calc ρ' ≤ δ * 1 * ρ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hδ.le) hρ.le
          exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ρ]))
      _ ≤ δ * (δ₀ / (2 * δ)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hδ.le
      _ < δ₀ := by
          rw [show δ * (δ₀ / (2 * δ)) = δ₀ / 2 by field_simp]; linarith
  have hτc : Continuous (τ j) := (hg.tubes.smooth j).continuous
  have hpc : Continuous p := by fun_prop
  have hsc : Continuous (squeeze δ) := OpenPartialHomeomorph.continuous_univBall 0 δ
  obtain ⟨a, ha⟩ := exists_circleLoop (S := (L.toLink.image ∪ G.1.image)ᶜ)
    (f := fun t => τ j (t, squeeze δ (p 1))) (hτc.comp (by fun_prop))
    (fun t => hg.tubes.periodic j t _) (hmem 1)
  obtain ⟨J, hJ⟩ := exists_exteriorMap hg hR.disjoint hR.carried
  let aS : C(Circle, ↥R.inSphere.imageᶜ) :=
    ⟨fun x => ⟨toSphereThree (a x), fun h => (a x).2 <| by
      rwa [himg, toSphereThree_injective.mem_set_image] at h⟩,
      (continuous_toSphereThree.comp (continuous_subtype_val.comp a.continuous)).subtype_mk _⟩
  rw [loopHomologyClass_eq_of_periodic
      (H := fun x t => toSphereThree (τ j (t, squeeze δ (p x))))
      (continuous_toSphereThree.comp (hτc.comp
        (continuous_snd.prodMk (hsc.comp (hpc.comp continuous_fst)))))
      (S := R.inSphere.imageᶜ)
      (fun x t => congrArg toSphereThree (hg.tubes.periodic j t _)) (fun x _ t h =>
        hmem x t (toSphereThree_injective.mem_set_image.1 (himg.subset h)))
      (fun t => by rw [hp0, hγ, hw]) (b := aS)
      (fun t => congrArg toSphereThree (ha t)),
    hθ aS (J.comp a) fun x => hJ _]
  refine hzero ρ' hρ' _ fun t => ?_
  rw [ContinuousMap.comp_apply, hJ, ha, hp1, hsq]

/-- A component near whose core the surgery followed by one reading is another reading has the
degree of the component of that reading. -/
theorem degree_eq_of_eventually_eq
    (h₀ : ((G.withLoops L.toFramedLink cL hd).sphereTriple θ).IsReadBy P.link P.glue R₀ g₀)
    (hR : X.IsReadBy L' ψ' G' g')
    (hθ : ∀ (γ : C(Circle, ↥(G.withLoops L.toFramedLink cL hd).inSphere.imageᶜ))
      (γ' : C(Circle, ↥X.graph.imageᶜ)), (∀ w, (γ' w : X.manifold.carrier) = ψ (γ w)) →
      θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ'))
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ')
    (hL : L'.toLink.image ⊆ P.link.toLink.image) (hG : G'.1.image ⊆ R₀.1.image)
    (c : Fin P.link.numComponents) (i : Fin L'.numComponents)
    (hcurve : ∀ t, P.link.curve c t = L'.curve i t) {O : Set SphereThree} (hO : IsOpen O)
    (hcO : ∀ t, P.core c (t, 0) ∈ O)
    (heq : ∀ q ∉ P.link.toLink.sphereImage, P.glue q ∈ O → ψ (P.glue q) = ψ' q) :
    g₀ c = g' i := by
  -- a radius within which the solid torus about the core stays in the open set
  have hc : Continuous (P.core c) := continuous_iff_continuousAt.2 fun p =>
    (P.gluing.solid_localDiffeomorph c p).contMDiffAt.continuousAt
  obtain ⟨ε, hε, hthin⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun z t => P.core c (t, z) ∈ O) (x₀ := (0 : ℂ)) fun t _ =>
        ((hc.comp (continuous_snd.prodMk continuous_fst)).continuousAt
          (x := ((0 : ℂ), t))).preimage_mem_nhds (hO.mem_nhds (hcO t)))
  have hin : ∀ t z, ‖z‖ < ε → P.core c (t, z) ∈ O := fun t z hz => by
    obtain ⟨t', ht', e⟩ := Periodic.exists_mem_Ico₀ (f := fun t => P.core c (t, z))
      (fun t => P.gluing.solid_periodic c t z) one_pos t
    exact e ▸ hthin (by simpa using hz) t' (Ico_subset_Icc_self ht')
  have hτ := P.tubes.1
  set C : Set E3 := (toSphereThree ⁻¹'
    (Link.IsOpenTubeFamily.sphereTube P.tube c '' (univ ×ˢ Metric.ball (0 : ℂ) ε)))ᶜ
  have hC : IsClosed C := ((hτ.isOpenEmbedding_sphereTube c).isOpenMap _
    (isOpen_univ.prod isOpen_ball)).preimage continuous_toSphereThree |>.isClosed_compl
  have hcC : ∀ t ∈ (univ : Set ℝ), P.link.curve c t ∉ C := fun t _ h => h
    ⟨(Circle.exp (2 * π * t), 0), ⟨trivial, mem_ball_self hε⟩,
      congrArg toSphereThree ((Link.onSolidTorus_tubeCover (hτ.periodic c) (t, 0)).trans
        (hτ.core c t))⟩
  obtain ⟨μ, hμ⟩ := hτ.exists_isMeridianLoop_union R₀.1.isCompact_image.isClosed h₀.disjoint c
  obtain ⟨ν, hν, -, -⟩ := hμ.exists_avoiding hC hcC
  let K := P.link.toLink.image ∪ R₀.1.image
  let μK : C(Circle, ↥Kᶜ) :=
    (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)).comp ν
  have hμK : IsMeridianLoop (standardOrientation 3) K (P.link.curve c) univ μK :=
    hν.restrict (C := K) subset_union_left (fun t _ => .inl (mem_iUnion.2 ⟨c, t, rfl⟩))
      (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)) fun _ => rfl
  have hsub : L'.toLink.image ∪ G'.1.image ⊆ K := union_subset_union hL hG
  let μ' : C(Circle, ↥(L'.toLink.image ∪ G'.1.image)ᶜ) :=
    (ContinuousMap.inclusion (compl_subset_compl.2 hsub)).comp μK
  have hμ' : IsMeridianLoop (standardOrientation 3) (L'.toLink.image ∪ G'.1.image) (L'.curve i)
      univ μ' := by
    rw [← show P.link.curve c = L'.curve i from funext hcurve]
    exact hμK.restrict hsub (fun t _ => .inl (mem_iUnion.2 ⟨i, t, (hcurve t).symm⟩)) _
      fun _ => rfl
  -- the meridian lies where the two readings agree
  have hnL : ∀ w, toSphereThree (μK w : E3) ∉ P.link.toLink.sphereImage := fun w h =>
    (μK w).2 (.inl (toSphereThree_injective.mem_set_image.1 h))
  have hnear : ∀ w, P.glue (toSphereThree (μK w : E3)) ∈ O := fun w => by
    obtain ⟨⟨a, v⟩, ⟨-, hv⟩, e⟩ := not_not.1 fun h => (ν w).2 (.inr h)
    obtain ⟨⟨t, v'⟩, ht⟩ := Link.surjective_tubeCover (a, v)
    obtain rfl : v' = v := congrArg Prod.snd ht
    have e' : toSphereThree (P.tube c (t, v')) = toSphereThree (μK w : E3) := by
      rw [← Link.onSolidTorus_tubeCover (hτ.periodic c) (t, v'), ht]
      exact e
    have hv0 : v' ≠ 0 := fun hv0 => hnL w <| by
      rw [← e', hv0, hτ.core]
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨c, t, rfl⟩)
    have hvu : v' = (‖v'‖ : ℂ) * unitPoint (Complex.arg v' / (2 * π)) := by
      rw [unitPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
    rw [← e', hvu, ← P.gluing.gluing c _ t _ (norm_pos_iff.2 hv0)]
    refine hin _ _ ?_
    rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    simpa using hv
  obtain ⟨j', hj'⟩ := exists_exteriorMap hg' hR.disjoint hR.carried
  have himg := EmbeddedRibbonGraph.IsCarriedBy.image_eq h₀.carried
  let γ : C(Circle, ↥(G.withLoops L.toFramedLink cL hd).inSphere.imageᶜ) :=
    ⟨fun w => ⟨P.glue (toSphereThree (μK w : E3)), fun h => by
      obtain ⟨y, hy, e⟩ := himg.symm.subset h
      exact (μK w).2 (.inr (toSphereThree_injective (P.gluing.exterior_injective
        (fun h => disjoint_right.1 h₀.disjoint hy (toSphereThree_injective.mem_set_image.1 h))
        (hnL w) e) ▸ hy))⟩,
      (continuous_iff_continuousAt.2 fun w =>
        ((P.gluing.exterior_localDiffeomorph _ (hnL w)).contMDiffAt.continuousAt.comp
          (f := fun w => toSphereThree (μK w : E3))
          (continuous_toSphereThree.comp (continuous_subtype_val.comp μK.continuous)
            ).continuousAt)).subtype_mk _⟩
  rw [h₀.degree c μK γ hμK fun _ => rfl, hR.degree i μ' (j'.comp μ') hμ' fun w => hj' _]
  exact hθ γ _ fun w => (hj' _).trans (heq _ (hnL w) (hnear w)).symm

end ColouredTriple.IsReadBy

end Canon

end
