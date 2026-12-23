import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubesOffCompact
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyDeletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CoreDegrees
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CoreShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LinkingKnot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Meridians
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.PulledLink

/-!
# The formula of a dual surgery beside a linking knot

Beside a knot linking every core, the surgery formula applies to the dual surgery of two readings
for all colours of the knot near a given one of integral degree. The loops of the first link are
seen in the source as meridian circles of the moved cores, and are removed for scalars.

## Main results

* `Canon.ColouredTriple.exists_linkedFormula`
-/

noncomputable section

open CategoryTheory Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup Link SphereThree
open Link.IsOpenTubeFamily (sphereTube)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The modified dimension times the scalar of a strand encircled against its direction. -/
private lemma modifiedDim_mul_sum_neg {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (β : ℂ) :
    modifiedDim r a * ∑ j : Fin r, qPow r (-(a * hwWeight r β j)) =
      (-1) ^ (r - 1) * r * qPow r (-(a * β)) := by
  have hn : ∀ n : ℤ, -a ≠ n := fun n h => ha (-n) (by push_cast; linear_combination -h)
  simpa only [neg_mul, modifiedDim_neg ha] using modifiedDim_mul_sum (r := r) (Or.inl hn) β

/-- Classes that are not integral have a combination with non-zero coefficients that is not. -/
private lemma exists_sum_ne_intCast {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ (a : ι → ℤ), (∀ i, a i ≠ 0) ∧ ∀ m : ℤ, ∑ i, a i • g i ≠ QuotientAddGroup.mk (m : ℂ) := by
  classical
  by_cases h : ∀ m : ℤ, ∑ i, (1 : ℤ) • g i ≠ QuotientAddGroup.mk (m : ℂ)
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, h⟩
  push Not at h
  obtain ⟨m₀, hm₀⟩ := h
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨fun i => if i = i₀ then 2 else 1, fun i => by dsimp only; split <;> norm_num,
    fun m hm => ?_⟩
  refine hg i₀ (m - m₀) ?_
  have e : ∑ i, (if i = i₀ then (2 : ℤ) else 1) • g i = ∑ i, (1 : ℤ) • g i + g i₀ := by
    rw [Finset.sum_congr rfl fun i _ => show (if i = i₀ then (2 : ℤ) else 1) • g i =
      (1 : ℤ) • g i + if i = i₀ then g i else 0 by split_ifs <;> simp [two_zsmul],
      Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ g]
    simp
  rw [e, hm₀] at hm
  rw [Int.cast_sub, QuotientAddGroup.mk_sub, ← hm, add_sub_cancel_left]

/-- Cores of a surgery that avoid the added point form a link in space. -/
private lemma exists_spatialCores (P : SphereSurgery) {ι : Type*} [Fintype ι]
    (idx : ι → Fin P.link.numComponents) (hidx : Function.Injective idx)
    (hN : ∀ i t, P.core (idx i) (t, 0) ≠ northPole) :
    ∃ (M : Link) (eM : Fin M.numComponents ≃ ι),
      ∀ i t, toSphereThree (M.curve i t) = P.core (idx (eM i)) (t, 0) := by
  let eM := (Fintype.equivFin ι).symm
  have hσd : ∀ i t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun p => ofSphereThree (P.core (idx (eM i)) p)) (t, 0) := fun i t =>
    (P.gluing.solid_localDiffeomorph _ (t, 0)).comp (K := 𝓡 3) _
      (isLocalDiffeomorphAt_ofSphereThree (hN (eM i) t)).1
  let M : Link :=
    { numComponents := Fintype.card ι
      curve := fun i t => ofSphereThree (P.core (idx (eM i)) (t, 0))
      smooth := fun i => contDiff_iff_contDiffAt.2 fun t =>
        show ContDiffAt ℝ ∞ ((fun p => ofSphereThree (P.core (idx (eM i)) p)) ∘
          fun u : ℝ => (u, (0 : ℂ))) t from
        (contMDiffAt_iff_contDiffAt.1 (hσd i t).contMDiffAt).comp t
          (contDiff_id.prodMk contDiff_const).contDiffAt
      periodic := fun i t => by
        show ofSphereThree (P.core _ (t + 1, 0)) = _
        rw [P.gluing.solid_periodic]
      deriv_ne_zero := fun i t => by
        have hd' := hσd i t
        have hc := ((contMDiffAt_iff_contDiffAt.1 hd'.contMDiffAt).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
        erw [hc.deriv]
        intro e₀
        have hinj := (hd'.mfderivToContinuousLinearEquiv (by simp)).injective
        have h10 : ((1 : ℝ), (0 : ℂ)) = 0 := hinj <| by
          refine Eq.trans ?_ (map_zero (hd'.mfderivToContinuousLinearEquiv (by simp))).symm
          show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => ofSphereThree (P.core (idx (eM i)) p)) (t, 0)
            ((1 : ℝ), (0 : ℂ)) = 0
          rw [mfderiv_eq_fderiv]
          exact e₀
        exact one_ne_zero (congrArg Prod.fst h10)
      eq_imp := fun i j s t he => by
        have he' : P.core (idx (eM i)) (s, 0) = P.core (idx (eM j)) (t, 0) := by
          rw [← toSphereThree_ofSphereThree (hN (eM i) s),
            ← toSphereThree_ofSphereThree (hN (eM j) t)]
          exact congrArg toSphereThree he
        obtain ⟨hij, k, hk⟩ := P.gluing.core_eq_imp _ _ _ _ he'
        exact ⟨eM.injective (hidx hij), k, hk⟩ }
  exact ⟨M, eM, fun i t => toSphereThree_ofSphereThree (hN (eM i) t)⟩

/-- A knot off both links of the dual surgery and its graphs links every core and takes a value
that is no integer; it is pulled back beside the surgery link. -/
private lemma exists_linkingKnot {X : ColouredTriple r}
    {L L' : SpatialFramedLink} {τ₁ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ₁ ψ' : SphereThree → X.manifold.carrier}
    {σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ₁ : L.toLink.HasTubeFramings τ₁ L.framingNumber)
    (hg₁ : L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁) (hR : X.IsReadBy L ψ₁ G g)
    (P : SphereSurgery) (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents)
    {δ : ℝ} (hcoreK : ∀ j p, P.core (e (.inr j)) p = toSphereThree (τ₁ j (p.1, squeeze δ p.2)))
    (hcore' : ∀ i t, P.core (e (.inl i)) (t, 0) ∉ L.toLink.sphereImage ∧
      P.core (e (.inl i)) (t, 0) ≠ northPole)
    (hext : ∀ q ∉ P.link.toLink.sphereImage, q ∉ L'.toLink.sphereImage ∧
      P.glue q ∉ L.toLink.sphereImage ∧ ψ₁ (P.glue q) = ψ' q)
    (hdP : Disjoint P.link.toLink.image G'.1.image)
    (hcP : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere)
    (hne : L.numComponents ≠ 0) (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) :
    ∃ (U U₂ : SpatialFramedLink) (eU : Fin U₂.numComponents ≃ Fin U.numComponents)
      (i₀ : Fin U.numComponents) (z : ℂ) (γs : C(Circle, ↥(L.toLink.image ∪ G.1.image)ᶜ)),
      U.numComponents = 1 ∧ (∀ m : ℤ, z ≠ m) ∧
      Disjoint U.toLink.image (L.toLink.image ∪ G.1.image) ∧
      (∀ j, ∃ h : AreDisjointLoops (L.curve j) (U.curve i₀), linkingNumber h ≠ 0) ∧
      (∀ i, ∃ l : ℤ, l ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        ∃ (γ₀ : ℝ → E3) (hγ₀ : AreDisjointLoops γ₀ (U.curve i₀)),
          (∀ t, toSphereThree (γ₀ t) = P.core (e (.inl i)) (t, w)) ∧ linkingNumber hγ₀ = l) ∧
      Disjoint P.link.toLink.image U₂.toLink.image ∧
      (∀ i t, P.glue (toSphereThree (U₂.curve i t)) = toSphereThree (U.curve (eU i) t)) ∧
      (∀ V : UnrolledWeightModule r, EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree)
        (U₂.toFramedLink.toRibbonGraph fun _ => V).1
        (SpaceRibbonGraph.inSphere (U.toFramedLink.toRibbonGraph fun _ => V))) ∧
      (∀ t : ℝ, (γs (Circle.exp (2 * π * t)) : E3) = U.curve i₀ t) ∧
      (∀ γ : C(Circle, ↥X.graph.imageᶜ),
        (∀ w, (γ w : X.manifold.carrier) = ψ₁ (toSphereThree (γs w))) →
        X.omega (loopHomologyClass γ) = QuotientAddGroup.mk z) ∧
      ∀ γ : C(Circle, ↥X.graph.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) =
          ψ' (toSphereThree (U₂.curve (eU.symm i₀) t))) →
        X.omega (loopHomologyClass γ) = QuotientAddGroup.mk z := by
  have : Nonempty (Fin L.numComponents) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
  have hLimg := L.toFramedLink_image_eq
  have hGimg : G.inSphere.image = toSphereThree '' G.1.image := EmbeddedRibbonGraph.image_map ..
  have hcoreN : ∀ i t, P.core (e (.inl i)) (t, 0) ≠ northPole := fun i t => (hcore' i t).2
  obtain ⟨M, eM, hMS⟩ := exists_spatialCores P (fun i => e (.inl i))
    (e.injective.comp Sum.inl_injective) hcoreN
  have hM : Disjoint M.image (L.toLink.image ∪ G.1.image) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rcases hx' with h | h
    · exact (hcore' (eM i) t).1 (hMS i t ▸ mem_image_of_mem _ h)
    · obtain ⟨y, hy, he⟩ := (hGimg ▸ hcP.image_eq).symm.subset (mem_image_of_mem toSphereThree h)
      exact P.gluing.core_notMem _ t ⟨_, fun hm => disjoint_right.1 hdP hy
        (toSphereThree_injective.mem_set_image.1 hm), he.trans (hMS i t)⟩
  obtain ⟨a, ha0, haint⟩ := exists_sum_ne_intCast g hgen
  obtain ⟨U, hUn, hUd, hUlk⟩ := exists_knot_linking_eq G L M hR.disjoint hM
    (toSphereThree ⁻¹' {P.glue northPole})
    ((subsingleton_singleton.preimage toSphereThree_injective).finite) a
  simp only [disjoint_union_right] at hUd
  obtain ⟨⟨⟨hUM, hUL⟩, hUG⟩, hUp⟩ := hUd
  let i₀ : Fin U.numComponents := ⟨0, by omega⟩
  obtain ⟨J, hJ⟩ := ColouredTriple.exists_exteriorMap hg₁ hR.disjoint hR.carried
  choose μ hμ using hg₁.tubes.exists_isMeridianLoop_union G.1.isCompact_image.isClosed hR.disjoint
  have hUmem : ∀ t, U.curve i₀ t ∈ (L.toLink.image ∪ G.1.image)ᶜ := fun t h => h.elim
    (disjoint_left.1 hUL (mem_iUnion.2 ⟨i₀, t, rfl⟩))
    (disjoint_left.1 hUG (mem_iUnion.2 ⟨i₀, t, rfl⟩))
  obtain ⟨γs, hγs⟩ := exists_circleLoop (U.smooth i₀).continuous (U.periodic i₀) hUmem
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (X.omega (loopHomologyClass (J.comp γs)))
  have hzsum : (QuotientAddGroup.mk z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      ∑ i, a i • g i := by
    have h := (hUlk i₀).2.2 _ (X.omega.comp (singularHomologyMap 1 J)) γs μ hγs hμ
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass] at h
    rw [hz, h]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (a i • ·) (hR.degree i (μ i) (J.comp (μ i)) (hμ i) fun w => hJ _).symm
  -- the knot pulled back
  have hUglue : toSphereThree '' U.toLink.image ⊆ P.glue '' P.link.toLink.sphereImageᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    refine (P.gluing.cover _).resolve_right ?_
    rintro ⟨c, t, he⟩
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · obtain ⟨i', rfl⟩ := eM.surjective i
      rw [← hMS] at he
      exact disjoint_left.1 hUM hx (mem_iUnion.2 ⟨i', t, toSphereThree_injective he⟩)
    · rw [hcoreK, squeeze_zero, hτ₁.1.core] at he
      exact disjoint_left.1 hUL hx (mem_iUnion.2 ⟨j, t, toSphereThree_injective he⟩)
  obtain ⟨U₂, eU, hPU₂, hU₂glue, hU₂c⟩ := P.exists_pullback_link (r := r) U hUglue
    fun ⟨x, hx, he⟩ =>
      disjoint_left.1 hUp hx (show x ∈ toSphereThree ⁻¹' {P.glue northPole} from he)
  have hU₂n : U₂.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨eU⟩).trans hUn
  let i₂ : Fin U₂.numComponents := eU.symm i₀
  have hzX : ∀ γ : C(Circle, ↥X.graph.imageᶜ),
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) =
        ψ' (toSphereThree (U₂.curve i₂ t))) →
      X.omega (loopHomologyClass γ) = QuotientAddGroup.mk z := fun γ hγ => by
    rw [hz, show γ = J.comp γs from ContinuousMap.ext fun w => Subtype.ext ?_]
    obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    rw [show x = 2 * π * (x / (2 * π)) by field_simp, hγ, ContinuousMap.comp_apply, hJ, hγs,
      ← (hext _ fun hm => disjoint_right.1 hPU₂ (mem_iUnion.2 ⟨i₂, _, rfl⟩)
        (toSphereThree_injective.mem_set_image.1 hm)).2.2, hU₂glue, Equiv.apply_symm_apply]
  refine ⟨U, U₂, eU, i₀, z, γs, hUn, fun m hm => haint m (by rw [← hzsum, hm]),
    hUL.union_right hUG, fun j => ?_, fun i => ?_, hPU₂, hU₂glue,
    fun V => hU₂c fun _ => V, hγs, fun γ hγ => ?_, hzX⟩
  · obtain ⟨hl, hl0⟩ := (hUlk i₀).2.1 j
    exact ⟨hl.symm, by rw [linkingNumber_comm hl, hl0]; exact ha0 j⟩
  · obtain ⟨i, rfl⟩ := eM.surjective i
    obtain ⟨hl, hl0⟩ := (hUlk i₀).1 i
    refine ⟨linkingNumber hl.symm, by rwa [linkingNumber_comm hl], ?_⟩
    have hcc : Continuous (P.core (e (.inl (eM i)))) := continuous_iff_continuousAt.2 fun p =>
      (P.gluing.solid_localDiffeomorph _ p).contMDiffAt.continuousAt
    let O' : Set SphereThree := ({northPole} ∪ toSphereThree '' U.toLink.image)ᶜ
    have hO' : IsOpen O' := (isClosed_singleton.union
      (U.toLink.isCompact_image.image continuous_toSphereThree).isClosed).isOpen_compl
    have hcO' : ∀ t, P.core (e (.inl (eM i))) (t, 0) ∈ O' := fun t h =>
      h.elim (hcoreN (eM i) t) fun h => by
        rw [← hMS, toSphereThree_injective.mem_set_image] at h
        exact disjoint_left.1 hUM h (mem_iUnion.2 ⟨i, t, rfl⟩)
    obtain ⟨ε, hε, hthin⟩ := Metric.eventually_nhds_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
        (P := fun w t => P.core (e (.inl (eM i))) (t, w) ∈ O') (x₀ := (0 : ℂ)) fun t _ =>
          ((hcc.comp (continuous_snd.prodMk continuous_fst)).continuousAt
            (x := ((0 : ℂ), t))).preimage_mem_nhds (hO'.mem_nhds (hcO' t)))
    have hin : ∀ t w, ‖w‖ < ε → P.core (e (.inl (eM i))) (t, w) ∈ O' := fun t w hw => by
      obtain ⟨t', ht', he⟩ := Periodic.exists_mem_Ico₀
        (f := fun t => P.core (e (.inl (eM i))) (t, w))
        (fun t => P.gluing.solid_periodic _ t w) one_pos t
      exact he ▸ hthin (by simpa using hw) t' (Ico_subset_Icc_self ht')
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)] with w hw
    rw [mem_ball_zero_iff] at hw
    have hto : ∀ t v, ‖v‖ ≤ ‖w‖ →
        toSphereThree (ofSphereThree (P.core (e (.inl (eM i))) (t, v))) =
          P.core (e (.inl (eM i))) (t, v) := fun t v hv =>
      toSphereThree_ofSphereThree fun hN => hin t v (hv.trans_lt hw) (.inl hN)
    have h₀ : AreDisjointLoops (fun t => ofSphereThree (P.core (e (.inl (eM i))) (t, 0)))
        (U.curve i₀) := by
      simpa only [← hMS, ofSphereThree_toSphereThree] using hl.symm
    obtain ⟨hd₁, hl₁⟩ := exists_linkingNumber_parallel
      (f := fun p => ofSphereThree (P.core (e (.inl (eM i))) p)) (z := w)
      (fun t v hv => contMDiffAt_iff_contDiffAt.1 <|
        (contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds
          fun hN => hin t v (hv.trans_lt hw) (.inl hN))).comp (t, v)
          (P.gluing.solid_localDiffeomorph _ (t, v)).contMDiffAt)
      (fun t v => congrArg ofSphereThree (P.gluing.solid_periodic _ t v)) h₀
      fun t v hv s hs => hin t v (hv.trans_lt hw)
        (.inr ⟨U.curve i₀ s, mem_iUnion.2 ⟨i₀, s, rfl⟩,
          (congrArg toSphereThree hs.symm).trans (hto t v hv)⟩)
    refine ⟨_, hd₁, fun t => hto t w le_rfl, hl₁.trans ?_⟩
    simp only [Canon.linkingNumber, ← hMS, ofSphereThree_toSphereThree]
  · rw [hz, show γ = J.comp γs from ContinuousMap.ext fun w =>
      Subtype.ext ((hγ w).trans (hJ _).symm)]

/-- Parameters that are no integers, or zero and moved by non-zero multiples of a variable, are no
integers near zero of the variable. -/
private lemma eventually_ne_intCast {ι : Type*} [Finite ι] (α : ι → ℂ) (n : ι → ℤ) (u₀ : ℂ)
    (h : ∀ c, (α c = 0 ∧ n c ≠ 0) ∨ ∀ m : ℤ, α c ≠ m) :
    ∀ᶠ u in 𝓝[≠] u₀, ∀ c (m : ℤ), α c + n c * (u - u₀) ≠ m := by
  refine eventually_all.2 fun c => ?_
  have hc : ContinuousAt (fun u : ℂ => α c + (n c : ℂ) * (u - u₀)) u₀ := by fun_prop
  rcases h c with ⟨h0, hn⟩ | h
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually_mem
      (Metric.ball_mem_nhds _ (one_pos : (0 : ℝ) < 1)))] with u hu hu' m hm
    simp only [h0, zero_add] at hm
    simp only [h0, sub_self, mul_zero, add_zero, zero_add, mem_ball_zero_iff] at hu'
    rw [hm, Complex.norm_intCast] at hu'
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hu')
    rw [this, Int.cast_zero] at hm
    exact mul_ne_zero (Int.cast_ne_zero.2 hn) (sub_ne_zero.2 hu) hm
  · have ho : IsOpen {x : ℂ | ∀ m : ℤ, x ≠ m} := by
      simpa [Set.compl_ofPred, Set.range, eq_comm] using Complex.isClosed_range_intCast.isOpen_compl
    exact nhdsWithin_le_nhds (hc.eventually_mem (ho.mem_nhds (by simpa using h)))


/-- The loops about the moved cores are removed for scalars, which with the modified dimensions of
the colours of the cores give the weights of the formula. -/
private lemma term_eq (P : SphereSurgery) {L L' : SpatialFramedLink}
    (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents)
    (hne : L.numComponents ≠ 0)
    (G' : SpaceRibbonGraph r) (C U₂ : SpatialFramedLink)
    (eC : Fin C.numComponents ≃ Fin L.numComponents) (b : Fin L.numComponents → ℂ)
    (V : UnrolledWeightModule r) (a : Fin P.link.numComponents → ℂ) (ha : ∀ c (m : ℤ), a c ≠ m)
    (hC : Disjoint C.toFramedLink.image G'.1.image) (hC0 : ∀ j, C.framingNumber j = 0)
    (hU₂ : Disjoint U₂.toFramedLink.image
      (G'.withLoops C.toFramedLink ((fun j => highestWeightModule r (b j)) ∘ eC) hC).1.image)
    (hP : Disjoint P.link.toFramedLink.image
      ((G'.withLoops C.toFramedLink ((fun j => highestWeightModule r (b j)) ∘ eC) hC).withLoops
        U₂.toFramedLink (fun _ => V) hU₂).1.image)
    (hU₂G : Disjoint U₂.toFramedLink.image G'.1.image)
    (hW : Disjoint P.link.toFramedLink.image
      (G'.withLoops U₂.toFramedLink (fun _ => V) hU₂G).1.image)
    {S : Set E3} (hS : U₂.toLink.image ∪ G'.1.image ⊆ S)
    (hchart : ∀ j, ∃ (φ : E3 → E3) (s : ℝ → ℝ), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      Function.Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      StrictAnti s ∧ Continuous s ∧
      (∀ x, φ x ∈ P.link.toLink.image ∪ S ∪ (⋃ (k) (_ : k ≠ j), range (C.curve k)) ↔
        x 0 = 0 ∧ x 1 = 0) ∧
      (∀ z, φ !₂[0, 0, z] = P.link.curve (e (.inr (eC j))) (s z)) ∧
      ∀ t, C.curve j t = φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) :
    (∏ c, modifiedDim r (a c)) *
        (((G'.withLoops C.toFramedLink ((fun j => highestWeightModule r (b j)) ∘ eC) hC).withLoops
          U₂.toFramedLink (fun _ => V) hU₂).withLoops P.link.toFramedLink
            (fun c => highestWeightModule r (a c)) hP).value =
      ((∏ i, modifiedDim r (a (e (.inl i)))) *
          ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a (e (.inr j)) * b j))) *
        ((G'.withLoops U₂.toFramedLink (fun _ => V) hU₂G).withLoops P.link.toFramedLink
          (fun c => highestWeightModule r (a c)) hW).value := by
  have hU₂img := U₂.toFramedLink_image_eq
  have hCimg := C.toFramedLink_image_eq
  have hCW : Disjoint C.toFramedLink.image ((G'.withLoops U₂.toFramedLink
      (fun _ => V) hU₂G).withLoops P.link.toFramedLink
        (fun c => highestWeightModule r (a c)) hW).1.image := by
    have h₁ := hU₂
    have h₂ := hP
    rw [SpaceRibbonGraph.image_withLoops, disjoint_union_right] at h₁
    rw [SpaceRibbonGraph.image_withLoops, SpaceRibbonGraph.image_withLoops, disjoint_union_right,
      disjoint_union_right] at h₂
    rw [SpaceRibbonGraph.image_withLoops, SpaceRibbonGraph.image_withLoops]
    exact h₂.2.1.symm.union_right (h₁.1.symm.union_right hC)
  have hprod : (∏ c, modifiedDim r (a c)) *
      ∏ j, ∑ i : Fin r, qPow r (-(a (e (.inr (eC j))) * hwWeight r (b (eC j)) i)) =
      (∏ i, modifiedDim r (a (e (.inl i)))) *
        ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a (e (.inr j)) * b j)) := by
    rw [Equiv.prod_comp eC fun j => ∑ i : Fin r, qPow r (-(a (e (.inr j)) * hwWeight r (b j) i)),
      ← Equiv.prod_comp e fun c => modifiedDim r (a c), Fintype.prod_sum_type, mul_assoc,
      ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => modifiedDim_mul_sum_neg (ha _) _)
  have hrot := SpaceRibbonGraph.value_withLoops_rotate (G := G') (A := C.toFramedLink)
      (B := U₂.toFramedLink) (C := P.link.toFramedLink)
      ((fun j => highestWeightModule r (b j)) ∘ eC) (fun _ => V)
      (fun c => highestWeightModule r (a c)) hC hU₂ hP hU₂G hW hCW
  have hm := SpaceRibbonGraph.value_withLoops_meridians
    (G'.withLoops U₂.toFramedLink (fun _ => V) hU₂G) P.link C (fun j => e (.inr (eC j))) a
    (fun j => b (eC j)) hW
    (SpaceRibbonGraph.hasProjectiveStrand_withLoops_loop (A := P.link.toFramedLink) _ hW
      (e (.inr ⟨0, Nat.pos_of_ne_zero hne⟩)) (projective_highestWeightModule (ha _))) hCW hC0
    fun j => by
      obtain ⟨φ, q, hφ, hinj, hor, hq, hqc, hiff, haxis, hcirc⟩ := hchart j
      refine ⟨φ, q, hφ, hinj, hor, hq, hqc, fun x => ⟨fun hx => (hiff x).1 ?_, fun hx => ?_⟩,
        haxis, hcirc⟩
      · refine hx.imp_left fun hx => hx.imp_right fun hx => hS ?_
        rwa [SpaceRibbonGraph.image_withLoops, hU₂img] at hx
      · rw [show x = !₂[0, 0, x 2] by ext m; fin_cases m <;> simp [hx.1, hx.2], haxis]
        exact .inl (.inl (mem_iUnion.2 ⟨_, _, rfl⟩))
  rw [← hprod, mul_assoc]
  exact congrArg _ (hrot.trans hm)

/-- Beside a knot that links every core of the dual surgery of two readings, the formula of the
surgery, with the loops of the first link removed as meridians of the moved cores, holds for all
colours of the knot near one of integral degree. -/
theorem ColouredTriple.exists_linkedFormula
    (hformula : ∀ P : SphereSurgery, P.HasFormula r) {X : ColouredTriple r} (hX : X.IsCompatible)
    {L L' : SpatialFramedLink} {τ₁ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ₁ : SphereThree → X.manifold.carrier} {σ₁ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ₁ : L.toLink.HasTubeFramings τ₁ L.framingNumber)
    (hpos : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ₁))
    (hg₁ : L.toLink.IsSurgeryGluing X.manifold.orientation τ₁ ψ₁ σ₁) (hR : X.IsReadBy L ψ₁ G g)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') (hR' : X.IsReadBy L' ψ' G' g')
    (P : SphereSurgery) (e : Fin L'.numComponents ⊕ Fin L.numComponents ≃ Fin P.link.numComponents)
    (hcurve : ∀ i t, P.link.curve (e (.inl i)) t = L'.curve i t)
    (hcoreK : ∃ δ > 0, ∀ j p, P.core (e (.inr j)) p = toSphereThree (τ₁ j (p.1, squeeze δ p.2)))
    (hcore' : ∀ i t, P.core (e (.inl i)) (t, 0) ∉ L.toLink.sphereImage ∧
      P.core (e (.inl i)) (t, 0) ≠ northPole)
    (hext : ∀ q ∉ P.link.toLink.sphereImage, q ∉ L'.toLink.sphereImage ∧
      P.glue q ∉ L.toLink.sphereImage ∧ ψ₁ (P.glue q) = ψ' q)
    (hdP : Disjoint P.link.toLink.image G'.1.image)
    (hcP : EmbeddedRibbonGraph.IsCarriedBy (P.glue ∘ toSphereThree) G'.1 G.inSphere)
    (hne : L.numComponents ≠ 0)
    (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ))
    (b : Fin L.numComponents → ℂ) (hb : ∀ j, QuotientAddGroup.mk (b j + r - 1) = g j)
    (α' : Fin L'.numComponents → ℂ) (hα' : ∀ i (m : ℤ), α' i ≠ m)
    (hmk : ∀ i, QuotientAddGroup.mk (α' i) = g' i)
    (hd : Disjoint L.toFramedLink.image G.1.image) :
    ∃ (U U₂ : SpatialFramedLink) (i₀ : Fin U.numComponents) (i₂ : Fin U₂.numComponents)
      (hU : Disjoint U.toFramedLink.image
        (G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd).1.image)
      (hU₂ : Disjoint U₂.toFramedLink.image G'.1.image)
      (θ : singularHomology 1 ↥(G.withLoops L.toFramedLink
          (fun j => highestWeightModule r (b j)) hd).inSphere.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (z : ℂ) (n : Fin P.link.numComponents → ℤ),
      U.numComponents = 1 ∧ U₂.numComponents = 1 ∧
      Disjoint P.link.toFramedLink.image U₂.toFramedLink.image ∧ (∀ m : ℤ, z ≠ m) ∧
      ((G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd).sphereTriple
        θ).IsCompatible ∧
      (∃ γ : C(Circle, ↥(G.withLoops L.toFramedLink
          (fun j => highestWeightModule r (b j)) hd).inSphere.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve i₀ t)) ∧
          θ (loopHomologyClass γ) = QuotientAddGroup.mk z) ∧
      (∀ γ : C(Circle, ↥X.graph.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : X.manifold.carrier) =
          ψ' (toSphereThree (U₂.curve i₂ t))) →
        X.omega (loopHomologyClass γ) = QuotientAddGroup.mk z) ∧
      ∀ u₀ : ℂ, (QuotientAddGroup.mk (u₀ + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 →
        ∀ hW : ∀ u : ℂ, Disjoint P.link.toFramedLink.image
          (G'.withLoops U₂.toFramedLink (fun _ => highestWeightModule r u) hU₂).1.image,
        ∀ᶠ u in 𝓝[≠] u₀, ∀ a : (Fin P.link.numComponents → Fin r) →
            Fin P.link.numComponents → ℂ,
          (∀ k c, a k c = Sum.elim α' 0 (e.symm c) + n c * (u - u₀) + r - 1 - 2 * (k c : ℕ)) →
          ∑ k, ((∏ i, modifiedDim r (a k (e (.inl i)))) *
              ∏ j, (-1 : ℂ) ^ (r - 1) * r * qPow r (-(a k (e (.inr j)) * b j))) *
            ((G'.withLoops U₂.toFramedLink (fun _ => highestWeightModule r u) hU₂).withLoops
              P.link.toFramedLink (fun c => highestWeightModule r (a k c)) (hW u)).value =
            P.normalisation r *
              ((G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd).withLoops
                U.toFramedLink (fun _ => highestWeightModule r u) hU).value := by
  classical
  obtain ⟨δ, hδ, hcoreK⟩ := hcoreK
  have hLimg := L.toFramedLink_image_eq
  have hGimg : G.inSphere.image = toSphereThree '' G.1.image := EmbeddedRibbonGraph.image_map ..
  have hglueG : ∀ x ∈ G'.1.image, P.glue (toSphereThree x) ∈ toSphereThree '' G.1.image :=
    fun x hx => hGimg ▸ hcP.image_eq.subset ⟨x, hx, rfl⟩
  obtain ⟨U, U₂, eU, i₀, z, γs, hUn, hzint, hUd, hlkK, hlkI, hPU₂, hU₂glue, hU₂c, hγs, hz, hzX⟩ :=
    exists_linkingKnot hτ₁ hg₁ hR P e hcoreK hcore' hext hdP hcP hne hgen
  have hUL := (disjoint_union_right.1 hUd).1
  have hUimg := U.toFramedLink_image_eq
  have hU₂n : U₂.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨eU⟩).trans hUn
  let R := G.withLoops L.toFramedLink (fun j => highestWeightModule r (b j)) hd
  have hUR : Disjoint U.toFramedLink.image R.1.image := by
    rw [SpaceRibbonGraph.image_withLoops, hUimg, hLimg]; exact hUd
  obtain ⟨θ, hθ, hθval⟩ := SpaceRibbonGraph.exists_class_withLoops hX hg₁ hR
    (fun j => highestWeightModule r (b j))
    (fun j => (weightDegree_highestWeightModule_iff (r := r)).2 (hb j).symm) hd
  obtain ⟨J, hJ⟩ := exists_exteriorMap hg₁ hR.disjoint hR.carried
  let γU : C(Circle, ↥R.inSphere.imageᶜ) :=
    ⟨fun w => ⟨toSphereThree (γs w), fun h => (γs w).2 (toSphereThree_injective.mem_set_image.1
      ((G.image_inSphere_withLoops L _ hd).subset h))⟩,
      (continuous_toSphereThree.comp (continuous_subtype_val.comp γs.continuous)).subtype_mk _⟩
  -- the cores moved
  let S : Set SphereThree := toSphereThree '' (G.1.image ∪ U.toLink.image) ∪
    ((⋃ i, range fun t => P.core (e (.inl i)) (t, 0)) ∪ {northPole})
  have hcore_cont : ∀ c, Continuous (P.core c) := fun c => continuous_iff_continuousAt.2 fun p =>
    (P.gluing.solid_localDiffeomorph c p).contMDiffAt.continuousAt
  have hS : IsClosed S := ((G.1.isCompact_image.union U.toLink.isCompact_image).image
    continuous_toSphereThree).isClosed.union ((isClosed_iUnion_of_finite fun i =>
      (Periodic.compact_of_continuous (fun t => P.gluing.solid_periodic _ t 0) one_ne_zero
        ((hcore_cont _).comp (Continuous.prodMk_left _))).isClosed).union isClosed_singleton)
  have hFS : Disjoint (toSphereThree '' L.toLink.image) S := disjoint_left.2 fun x hx hxS => by
    rcases hxS with h | h | h
    · obtain ⟨y, hy, rfl⟩ := h
      rw [toSphereThree_injective.mem_set_image] at hx
      exact hy.elim (disjoint_left.1 hR.disjoint hx) fun hy => disjoint_left.1 hUL hy hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact (hcore' i t).1 hx
    · obtain ⟨y, -, rfl⟩ := hx
      exact toSphereThree_ne_northPole y h
  set τ : Fin L.numComponents → ℝ × ℂ → E3 := fun j p => τ₁ j (p.1, squeeze δ p.2) with hτdef
  have hτ : L.toLink.HasTubeFramings τ L.framingNumber := hτ₁.shrink fun _ => hδ
  have hposτ : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ) := by
    have he : ∀ i, sphereTube τ i = fun p => sphereTube τ₁ i (p.1, squeeze δ p.2) := fun i =>
      funext fun p => by simp only [sphereTube, comp_apply, onSolidTorus, τ]
    refine ⟨fun i => ?_, fun i j hij => ?_, hpos.finite⟩
    · have h := (hpos.tube i).comp_squeeze hδ
      rw [← he] at h
      rwa [show coreCircle (sphereTube τ i) = coreCircle (sphereTube τ₁ i) by
        simp [he, coreCircle, squeeze_zero]]
    · show Disjoint (range (sphereTube τ i)) (range (sphereTube τ j))
      rw [he, he]
      exact (hpos.disjoint hij).mono (range_comp_subset_range _ (sphereTube τ₁ i))
        (range_comp_subset_range _ (sphereTube τ₁ j))
  obtain ⟨h, C, eC, hor, hfix, -, hpar, hC0, hPC, -, hCc, hchart⟩ :=
    P.exists_coreShift (r := r) L (e ∘ .inr)
    (e.injective.comp Sum.inr_injective) hτ hposτ (fun j p => hcoreK j p) hS hFS
  let O := interior {x | h x = x}
  have hO : IsOpen O := isOpen_interior
  have hSO : S ⊆ O := subset_interior_iff_mem_nhdsSet.2 hfix
  have hOfix' : ∀ x ∈ O, h x = x := fun x hx => interior_subset (s := {x | h x = x}) hx
  have hOfix : ∀ x, h x ∈ O → h x = x := fun x hx => h.injective (hOfix' _ hx)
  let Q : SphereSurgery := ⟨P.link, P.tube, h ∘ P.glue, fun c => h ∘ P.core c, P.tubes,
    P.gluing.comp_orientationPreserving h hor⟩
  -- the graphs carried by the moved surgery
  have hev : ∀ x ∉ P.link.toLink.image, P.glue (toSphereThree x) ∈ S →
      (h ∘ P.glue ∘ toSphereThree) =ᶠ[𝓝 x] (P.glue ∘ toSphereThree) := fun x hx hxS =>
    ((P.gluing.isLocalDiffeomorphAt_comp_toSphereThree hx).contMDiffAt.continuousAt.eventually
      (hO.mem_nhds (hSO hxS))).mono fun y hy => hOfix' _ hy
  have hGh : EmbeddedRibbonGraph.IsCarriedBy (h ∘ P.glue ∘ toSphereThree) G'.1 G.inSphere :=
    hcP.congr fun x hx => hev x (disjoint_right.1 hdP hx)
      (.inl (image_mono subset_union_left (hglueG x hx)))
  obtain ⟨hdC, hR₀⟩ := SpaceRibbonGraph.isCarriedBy_withLoops_inSphere hGh
    (hCc fun j => highestWeightModule r (b j)) hd
  let R₀ := G'.withLoops C.toFramedLink ((fun j => highestWeightModule r (b j)) ∘ eC) hdC
  have hU₂img := U₂.toFramedLink_image_eq
  have hU₂S : ∀ x ∈ U₂.toLink.image, P.glue (toSphereThree x) ∈ S := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [hU₂glue]
    exact .inl (mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨_, t, rfl⟩)))
  have hloop : ∀ V, EmbeddedRibbonGraph.IsCarriedBy (h ∘ P.glue ∘ toSphereThree)
      (U₂.toFramedLink.toRibbonGraph fun _ => V).1
      (SpaceRibbonGraph.inSphere (U.toFramedLink.toRibbonGraph fun _ => V)) := fun V =>
    (hU₂c V).congr fun x hx => by
      have hx' : x ∈ U₂.toLink.image :=
        hU₂img ▸ (FramedLink.image_toRibbonGraph _ _).subset hx
      exact hev x (disjoint_right.1 hPU₂ hx') (hU₂S x hx')
  choose hdU₂ hH₀ using fun u : ℂ =>
    SpaceRibbonGraph.isCarriedBy_withLoops_inSphere hR₀ (hloop (highestWeightModule r u)) hUR
  have hU₂R : Disjoint U₂.toFramedLink.image R₀.1.image := hdU₂ 0
  have hU₂G : Disjoint U₂.toFramedLink.image G'.1.image := by
    have := hdU₂ 0
    rw [SpaceRibbonGraph.image_withLoops] at this
    exact (disjoint_union_right.1 this).2
  have hU₂C : Disjoint U₂.toFramedLink.image C.toFramedLink.image := by
    have := hdU₂ 0
    rw [SpaceRibbonGraph.image_withLoops] at this
    exact (disjoint_union_right.1 this).1
  have hPimg := P.link.toFramedLink_image_eq
  have hPR₀ : Disjoint P.link.toLink.image R₀.1.image := by
    rw [SpaceRibbonGraph.image_withLoops, C.toFramedLink_image_eq]
    exact hPC.union_right hdP
  -- the degrees without and with the knot
  obtain ⟨g₀, hread⟩ := ColouredTriple.exists_isReadBy (X := R.sphereTriple θ) Q.gluing hPR₀ hR₀
  have hg₀r : ∀ j, g₀ (e (.inr j)) = 0 := fun j =>
    hread.degree_eq_zero_of_parallel hR hg₁ hθval (e (.inr j)) j hδ <| (hpar j).mono
      fun w ⟨w', hw', hwS⟩ => ⟨w', hw', fun t v hv hG =>
        hwS t v hv (.inl (mem_image_of_mem _ (.inl hG)))⟩
  have hg₀l : ∀ i, g₀ (e (.inl i)) = g' i := fun i => by
    refine hread.degree_eq_of_eventually_eq hR' hθval hg' (fun x hx => ?_) ?_ (e (.inl i)) i
      (hcurve i) hO (fun t => ?_) fun q hq hqO => ?_
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e (.inl i), t, hcurve i t⟩
    · rw [SpaceRibbonGraph.image_withLoops]; exact subset_union_right
    · have hS' : P.core (e (.inl i)) (t, 0) ∈ O :=
        hSO (.inr (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))
      show h (P.core (e (.inl i)) (t, 0)) ∈ O
      rwa [hOfix' _ hS']
    · show ψ₁ (h (P.glue q)) = ψ' q
      rw [hOfix _ hqO]
      exact (hext q hq).2.2
  let α : Fin P.link.numComponents → ℂ := fun c => Sum.elim α' 0 (e.symm c)
  have hg₀ : ∀ c, g₀ c = QuotientAddGroup.mk (α c) := fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · simp [α, hg₀l, hmk]
    · simp [α, hg₀r]
  have hlk : ∀ c, ∃ l : ℤ, l ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      ∃ (γ₀ : ℝ → E3) (hγ₀ : AreDisjointLoops γ₀ (U.curve i₀)),
        (∀ t, toSphereThree (γ₀ t) = Q.core c (t, w)) ∧ linkingNumber hγ₀ = l := fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · obtain ⟨l, hl0, hl⟩ := hlkI i
      have hcc := hcore_cont (e (.inl i))
      obtain ⟨ε, hε, hthin⟩ := Metric.eventually_nhds_iff.1
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
          (P := fun w t => P.core (e (.inl i)) (t, w) ∈ O) (x₀ := (0 : ℂ)) fun t _ =>
            ((hcc.comp (continuous_snd.prodMk continuous_fst)).continuousAt
              (x := ((0 : ℂ), t))).preimage_mem_nhds
                (hO.mem_nhds (hSO (.inr (.inl (mem_iUnion.2 ⟨i, t, rfl⟩))))))
      refine ⟨l, hl0, ?_⟩
      filter_upwards [hl, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)]
        with w ⟨γ₀, hγ₀, hγw, hγl⟩ hw
      refine ⟨γ₀, hγ₀, fun t => (hγw t).trans ?_, hγl⟩
      obtain ⟨t', ht', he⟩ := Periodic.exists_mem_Ico₀
        (f := fun t => P.core (e (.inl i)) (t, w))
        (fun t => P.gluing.solid_periodic _ t w) one_pos t
      have hmem : P.core (e (.inl i)) (t', w) ∈ O :=
        hthin (by simpa using hw) t' (Ico_subset_Icc_self ht')
      rw [← show P.core (e (.inl i)) (t, w) = P.core (e (.inl i)) (t', w) from he] at hmem
      exact (hOfix' _ hmem).symm
    · obtain ⟨hlj, hlj0⟩ := hlkK j
      refine ⟨linkingNumber hlj, hlj0, (hpar j).mono fun w ⟨w', hw', hwS⟩ => ?_⟩
      have h₀ : AreDisjointLoops (fun t => τ j (t, 0)) (U.curve i₀) := by
        simpa only [hτ.1.core] using hlj
      obtain ⟨hd₁, hl₁⟩ := exists_linkingNumber_parallel (f := τ j) (z := w')
        (fun t v _ => (hτ.1.smooth j).contDiffAt) (hτ.1.periodic j) h₀
        fun t v hv s hs => hwS t v hv
          (.inl (mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨i₀, s, hs.symm⟩))))
      refine ⟨_, hd₁, fun t => (hw' t).symm, hl₁.trans ?_⟩
      simp only [Canon.linkingNumber, hτ.1.core]
  choose l hl0 hl using hlk
  choose s hs hdeg using fun c => Q.exists_degree_addLoop c
  refine ⟨U, U₂, i₀, eU.symm i₀, hUR, hU₂G, θ, z, fun c => s c * l c, hUn, hU₂n,
    hPimg ▸ hU₂img ▸ hPU₂, hzint, hθ, ⟨γU, fun t => congrArg toSphereThree (hγs t),
      (hθval γU (J.comp γs) fun w => hJ _).trans (hz _ fun w => hJ _)⟩, hzX,
    fun u₀ hu₀ hW => ?_⟩
  -- no degree is integral near the given colour
  have hint := eventually_ne_intCast α (fun c => s c * l c) u₀ fun c => by
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · exact .inr (by simpa [α] using hα' i)
    · exact .inl ⟨by simp [α], mul_ne_zero (by rcases hs (e (.inr j)) with h | h <;> simp [h])
        (hl0 _)⟩
  filter_upwards [hint] with u hu A hA
  -- the formula of the moved surgery
  let γ : Fin P.link.numComponents → ℂ := fun c => α c + (s c * l c : ℤ) * (u - u₀)
  let Vu := fun _ : Fin U.numComponents => highestWeightModule r u
  let H := R.withLoops U.toFramedLink Vu hUR
  let H₀ := R₀.withLoops U₂.toFramedLink (fun _ => highestWeightModule r u) (hdU₂ u)
  obtain ⟨θ', hθ', hθ'val⟩ := R.exists_class_addLoop θ hθ U hUn hUR (highestWeightModule r u)
    (u + r - 1) (weightDegree_highestWeightModule_iff.2 rfl)
  have hPH₀ : Disjoint P.link.toLink.image H₀.1.image := by
    rw [SpaceRibbonGraph.image_withLoops, hU₂img]
    exact hPU₂.union_right hPR₀
  obtain ⟨gu, hreadu⟩ :=
    ColouredTriple.exists_isReadBy (X := H.sphereTriple θ') Q.gluing hPH₀ (hH₀ u)
  have hgu : ∀ c, gu c = QuotientAddGroup.mk (γ c) := fun c => by
    rw [hdeg c r R₀ R H₀ U (highestWeightModule r u) hUR i₀ (l c) θ θ' (u + r - 1) g₀ gu hθ'val
      hread hreadu (hl c), hg₀ c, QuotientAddGroup.mk_add]
    congr 1
    rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, show u - u₀ = (u + r - 1) - (u₀ + r - 1) by ring,
      QuotientAddGroup.mk_sub _ (u + r - 1), hu₀, sub_zero]
  have hproj : H.HasProjectiveStrand := by
    refine SpaceRibbonGraph.hasProjectiveStrand_withLoops
      (SpaceRibbonGraph.hasProjectiveStrand_withLoops_loop (A := L.toFramedLink) _ hd
        ⟨0, Nat.pos_of_ne_zero hne⟩ ?_) _ _ _
    refine projective_highestWeightModule fun m hm =>
      hgen ⟨0, Nat.pos_of_ne_zero hne⟩ (m + r - 1) ?_
    refine (hb _).symm.trans (congrArg QuotientAddGroup.mk ?_)
    push_cast
    exact congrArg (fun x : ℂ => x + r - 1) hm
  have hform := hformula Q H₀ H θ' gu (fun c => kirbyColour r (γ c)) hθ' hreadu hproj
    (fun c m he => by
      rw [hgu, QuotientAddGroup.eq] at he
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 he
      exact hu c (m - k * 2) (by
        simp only [zsmul_eq_mul, γ] at hk
        push_cast at hk ⊢
        linear_combination hk))
    fun c => ⟨γ c, hu c, (hgu c).symm, rfl⟩
  have hdis : Disjoint Q.link.toFramedLink.image H₀.1.image := hPimg.symm ▸ hPH₀
  refine Eq.trans ?_ hform
  simp only [SpaceRibbonGraph.valueWithLoops, dif_pos hdis]
  refine Eq.trans ?_ (sum_piFinset_support_mul_eq (fun c => kirbyColour r (γ c)) _ _
    (fun c => kirbyColour_eq_sum_fin (γ c))
    fun c => (H₀.withLoops Q.link.toFramedLink c hdis).value).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAγ : ∀ c, A k c = γ c + r - 1 - 2 * (k c : ℕ) := fun c => hA k c
  have hAint : ∀ c (m : ℤ), A k c ≠ m := fun c m => by
    rw [hAγ]; exact add_sub_two_mul_ne_intCast (hu c) _ m
  simp only [← hAγ]
  exact (term_eq P e hne G' C U₂ eC b _ (A k) hAint hdC hC0 (hdU₂ u) hdis hU₂G (hW u)
    (S := (P.glue ∘ toSphereThree) ⁻¹' S) (union_subset hU₂S fun x hx =>
      .inl (image_mono subset_union_left (hglueG x hx))) hchart).symm

end Canon

end
