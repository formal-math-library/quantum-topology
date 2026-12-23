import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CombineAvoiding
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CorePush

/-!
# Components slid over one of degree outside a subgroup

If a component of a surgery link has a degree outside a subgroup of `ℂ / 2ℤ`, for instance a
non-integral one, surgery on the others gives a manifold in which that component is a knot whose
meridian has such a value. Their new cores are pushed across the knot, which is then pulled back:
the result is a presentation in which every degree is outside the subgroup.

## Main results

* `Canon.ColouredTriple.IsReadBy.exists_isReadBy_of_degree`
-/

noncomputable section

open Set Function Topology
open scoped Real Manifold ContDiff

namespace Canon

open Link.IsOpenTubeFamily (sphereTube)
open Link (tubeCover onSolidTorus onSolidTorus_tubeCover)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The universal cover on the core. -/
private lemma tubeCover_zero (t : ℝ) : tubeCover (t, 0) = (Circle.exp (2 * π * t), (0 : ℂ)) :=
  Prod.ext rfl rfl

namespace ColouredTriple.IsReadBy

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
  {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {H : AddSubgroup (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))}

/-- If one degree is outside `H`, then the triple is read by a link with as many components on
which every degree is outside `H`. -/
theorem exists_isReadBy_of_degree (hR : X.IsReadBy L ψ G g)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) {a : Fin L.numComponents}
    (ha : g a ∉ H) :
    ∃ (L' : SpatialFramedLink) (τ' : Fin L'.numComponents → ℝ × ℂ → E3)
      (ψ' : SphereThree → X.manifold.carrier)
      (σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier) (G' : SpaceRibbonGraph r)
      (g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      L'.numComponents = L.numComponents ∧ L'.toLink.HasTubeFramings τ' L'.framingNumber ∧
      L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ' ∧ X.IsReadBy L' ψ' G' g' ∧
        ∀ i, g' i ∉ H := by
  classical
  -- oriented tubes that avoid the pole
  obtain ⟨T, σ₀, hT, hg₀, hl, hTN⟩ := hg.exists_oriented_avoiding hτ
    (C := {SphereThree.northPole}) isClosed_singleton
    (disjoint_singleton_left.2 L.toLink.northPole_notMem_sphereImage)
  have gF := hg₀.isFramedSurgeryGluing hl
  let e : {k // k ≠ a} ⊕ Unit ≃ Fin L.numComponents :=
    { toFun := Sum.elim Subtype.val fun _ => a
      invFun := fun i => if h : i = a then .inr () else .inl ⟨i, h⟩
      left_inv := by
        rintro (⟨k, hk⟩ | ⟨⟩)
        · simp [hk]
        · simp
      right_inv := fun i => by by_cases h : i = a <;> simp [h] }
  set tk : {k // k ≠ a} → Circle × ℂ → SphereThree := fun k => sphereTube T k
  set ta : Unit → Circle × ℂ → SphereThree := fun _ => sphereTube T a
  have h₂ : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) X.manifold.orientation
      (Sum.elim tk ta) ((fun i => onSolidTorus (σ₀ i)) ∘ e) ψ := by
    rw [show Sum.elim tk ta = sphereTube T ∘ e from funext (by rintro (k | k) <;> rfl)]
    exact gF.reindex e
  -- surgery on the other components
  have hlk : IsFramedLinkTubes (ManifoldOrientation.sphere 3) tk :=
    ⟨fun k => hl.tube k, fun k l hkl => hl.disjoint (Subtype.coe_injective.ne hkl), inferInstance⟩
  obtain ⟨N, σN, ψ₁, h₁⟩ := hlk.exists_isFramedSurgery
  obtain ⟨φ, hφ, hφψ⟩ := h₁.exists_sublink_map h₂
  set U : Set SphereThree := (⋃ k, coreCircle (tk k))ᶜ
  set W : Set N.carrier := (⋃ b, coreCircle (ψ₁ ∘ ta b))ᶜ
  have hψ₁ : ∀ q ∈ U, ContinuousAt ψ₁ q := fun q hq =>
    (h₁.isLocalDiffeomorphAt hq).contMDiffAt.continuousAt
  have hcoreT : ∀ i, coreCircle (sphereTube T i) = toSphereThree '' range (L.curve i) := fun i => by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      show sphereTube T i (z, 0) ∈ _
      rw [← Link.tubeCover_arg z 0]
      exact ⟨_, mem_range_self _, congrArg toSphereThree
        ((onSolidTorus_tubeCover (hT.1.periodic i) (_, 0)).trans (hT.1.core i _)).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(tubeCover (t, 0)).1, congrArg toSphereThree
        ((onSolidTorus_tubeCover (hT.1.periodic i) (t, 0)).trans (hT.1.core i t))⟩
  have hN : SphereThree.northPole ∈ U := fun h => by
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hTN k) ⟨_, hz⟩ rfl
  have hLU : ∀ x, x ∉ L.toLink.image → toSphereThree x ∈ U := fun x hx hm => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    rw [show coreCircle (tk k) = _ from hcoreT k] at hk
    obtain ⟨_, ⟨t, rfl⟩, hy⟩ := hk
    exact hx (mem_iUnion.2 ⟨k, t, toSphereThree_injective hy⟩)
  -- the knot and the graph in the new manifold
  set K : Set E3 := G.1.image ∪ range (L.curve a)
  have hKc : IsCompact K := G.1.isCompact_image.union
    (((L.periodic a).image_Icc one_pos 0) ▸ isCompact_Icc.image (L.smooth a).continuous)
  have hKU : ∀ x ∈ K, toSphereThree x ∈ U := fun x hx => by
    rcases hx with hx | ⟨t', rfl⟩
    · exact hLU x (disjoint_right.1 hR.disjoint hx)
    intro hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    rw [show coreCircle (tk k) = _ from hcoreT k] at hk
    obtain ⟨_, ⟨t, rfl⟩, hy⟩ := hk
    exact k.2 (L.eq_imp _ _ _ _ (toSphereThree_injective hy)).1
  set Z : Set N.carrier := (fun x => ψ₁ (toSphereThree x)) '' K
  have hZc : IsClosed Z := (hKc.image_of_continuousOn fun x hx =>
    ((hψ₁ _ (hKU x hx)).comp continuous_toSphereThree.continuousAt).continuousWithinAt).isClosed
  have hpZ : ψ₁ SphereThree.northPole ∉ Z := fun ⟨x, hx, hxe⟩ =>
    toSphereThree_ne_northPole x (h₁.injOn (hKU x hx) hN hxe)
  have hmemZ : ∀ q ∈ U, ψ₁ q ∈ Z ↔ q ∈ toSphereThree '' K := fun q hq =>
    ⟨fun ⟨x, hx, hxe⟩ => ⟨x, hx, h₁.injOn (hKU x hx) hq hxe⟩,
      fun ⟨x, hx, hxe⟩ => ⟨x, hx, congrArg ψ₁ hxe⟩⟩
  have hknot : ∀ b, coreCircle (ψ₁ ∘ ta b) ⊆ Z := fun b => by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hcoreT a).subset ⟨z, rfl⟩
    exact ⟨x, .inr hx, congrArg ψ₁ hxe⟩
  have hZW : Zᶜ ⊆ W := compl_subset_compl.2 (iUnion_subset hknot)
  -- the map to the manifold takes the complement of `Z` off the graph
  have hGV : ∀ x ∈ G.1.image, φ (ψ₁ (toSphereThree x)) = ψ (toSphereThree x) := fun x hx =>
    hφψ _ fun hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      have hc' : toSphereThree x ∈ coreCircle (sphereTube T (e c)) := by
        rcases c with k | k <;> exact hc
      rw [hcoreT] at hc'
      obtain ⟨_, ⟨t, rfl⟩, hy⟩ := hc'
      exact disjoint_left.1 hR.disjoint (mem_iUnion.2 ⟨_, t, rfl⟩)
        (toSphereThree_injective hy ▸ hx)
  have hgraph : ∀ y ∉ Z, φ y ∉ X.graph.image := fun y hy h => by
    rw [← hR.carried.image_eq] at h
    obtain ⟨x, hx, hxe⟩ := h
    have hxW : ψ₁ (toSphereThree x) ∈ W := fun hm => by
      obtain ⟨b, z, hz⟩ := mem_iUnion.1 hm
      have hzU : ta b (z, 0) ∈ U := IsFramedSurgeryGluing.range_subset_compl h₂ b (mem_range_self _)
      obtain ⟨y', ⟨t, rfl⟩, hy'⟩ := (hcoreT a).subset ⟨z, rfl⟩
      have := h₁.injOn hzU (hKU x (.inl hx)) hz
      obtain rfl := toSphereThree_injective (hy'.trans this)
      exact disjoint_left.1 hR.disjoint (mem_iUnion.2 ⟨a, t, rfl⟩) hx
    exact hy ((hφ.injOn (hZW hy) hxW ((hxe.symm.trans (hGV x hx).symm))) ▸ ⟨x, .inl hx, rfl⟩)
  let j : C(↥Zᶜ, ↥X.graph.imageᶜ) :=
    ⟨fun y => ⟨φ y, hgraph y y.2⟩,
      ((hφ.contMDiffOn.continuousOn.mono hZW).domRestrict).subtype_mk _⟩
  -- the value on the meridian of the knot
  obtain ⟨χ, s, hχ, -⟩ := hT.1.exists_isMeridianChart G.1.isCompact_image.isClosed hR.disjoint a 0
  obtain ⟨μ₀, hμ₀, hμ₀χ⟩ := hχ.exists_loop
  have hχU : ∀ x, toSphereThree (χ x) ∈ U := fun x hm => by
    by_cases hx : x 0 = 0 ∧ x 1 = 0
    · refine hKU (χ x) (.inr ⟨s (x 2), ?_⟩) hm
      rw [← hχ.axis]
      congr 1
      ext i
      fin_cases i <;> simp [hx.1, hx.2]
    · exact hLU _ (fun h => hx ((hχ.mem_iff x).1 (.inl h))) hm
  have hχZ : ∀ x, ψ₁ (toSphereThree (χ x)) ∈ Z ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [hmemZ _ (hχU x), toSphereThree_injective.mem_set_image]
    refine ⟨fun h => (hχ.mem_iff x).1 (h.elim .inr fun ⟨t, ht⟩ =>
      .inl (mem_iUnion.2 ⟨a, t, ht⟩)), fun h => .inr ⟨s (x 2), ?_⟩⟩
    rw [← hχ.axis]
    congr 1
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hΛ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x => ψ₁ (toSphereThree (χ x)) := fun x =>
    ((hχ.localDiffeomorph x).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).comp _ _
      (h₁.isLocalDiffeomorphAt (hχU x))
  have hΛi : Injective fun x => ψ₁ (toSphereThree (χ x)) := fun x y h =>
    hχ.injective (toSphereThree_injective (h₁.injOn (hχU x) (hχU y) h))
  have hμZ : ∀ w, ψ₁ (toSphereThree (μ₀ w)) ∉ Z := fun w h => by
    rw [hμ₀χ, hχZ] at h
    simp at h
    exact Circle.coe_ne_zero w (Complex.ext h.1 h.2)
  let μ : C(Circle, ↥Zᶜ) := ⟨fun w => ⟨ψ₁ (toSphereThree (μ₀ w)), hμZ w⟩,
    (continuous_iff_continuousAt.2 fun w => ((hψ₁ _ (by rw [comp_apply, hμ₀χ]; exact hχU _)).comp
      continuous_toSphereThree.continuousAt).comp
      (continuous_subtype_val.comp μ₀.continuous).continuousAt).subtype_mk _⟩
  have hμS : X.omega.comp (singularHomologyMap 1 j) (loopHomologyClass μ) ∉ H := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
      ← hR.degree a μ₀ (j.comp μ) hμ₀ fun w => ?_]
    · exact ha
    refine hφψ _ fun hm => ?_
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    have hc' : toSphereThree (μ₀ w) ∈ coreCircle (sphereTube T (e c)) := by
      rcases c with k | k <;> exact hc
    rw [hcoreT] at hc'
    obtain ⟨_, ⟨t, rfl⟩, hy⟩ := hc'
    exact (μ₀ w).2 (.inl (mem_iUnion.2 ⟨_, t, toSphereThree_injective hy⟩))
  -- the complement of the knot, the graph and the point is connected
  have hσN : ∀ k t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σN k ∘ tubeCover) (t, 0) :=
    fun k t => (CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
      (h₁.newTube_isLocalDiffeomorph k _)
  have hcs : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => σN k (tubeCover (t, 0)) := fun k t =>
    ContMDiffAt.comp (f := fun t : ℝ => (t, (0 : ℂ))) (g := σN k ∘ tubeCover) t
      (hσN k t).contMDiffAt ((contDiff_id.prodMk contDiff_const).contMDiff t)
  have hcU : ∀ k t, ∀ q ∈ U, σN k (tubeCover (t, 0)) ≠ ψ₁ q := fun k t q hq hqe =>
    h₁.map_notMem_core hq k ⟨(tubeCover (t, 0)).1, hqe⟩
  have hconn : IsPreconnected (Z ∪ {ψ₁ SphereThree.northPole})ᶜ := by
    have hA : IsPreconnected
        ((fun x => ψ₁ (toSphereThree x)) '' (G.1.imageᶜ \ L.toLink.image)) := by
      refine (L.toLink.isPathConnected_sdiff_image G.1.isCompact_image.isClosed.isOpen_compl
        G.1.isPathConnected_compl_image).isConnected.isPreconnected.image _ fun x hx => ?_
      exact ((hψ₁ _ (hLU x hx.2)).comp continuous_toSphereThree.continuousAt).continuousWithinAt
    refine isPreconnected_of_subset_union_curves (n := 3) (by norm_num)
      (hZc.union isClosed_singleton).isOpen_compl hA ?_
      (c := fun k t => σN k (tubeCover (t, 0))) (fun k => (hcs k).of_le (by simp)) fun y hy => ?_
    · rintro _ ⟨x, ⟨hxG, hxL⟩, rfl⟩ h
      have hxU : toSphereThree x ∈ U := hLU x hxL
      rcases h with h | h
      · rw [hmemZ _ hxU, toSphereThree_injective.mem_set_image] at h
        exact h.elim hxG fun ⟨t, ht⟩ => hxL (mem_iUnion.2 ⟨a, t, ht⟩)
      · exact toSphereThree_ne_northPole x (h₁.injOn hxU hN h)
    · by_cases hc : y ∈ ⋃ k, coreCircle (σN k)
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hc
        exact .inr (mem_iUnion.2 ⟨k, _, congrArg (σN k) (Link.tubeCover_arg z 0)⟩)
      · obtain ⟨q, hq, rfl⟩ := h₁.image_compl.ge hc
        have hqN : q ≠ SphereThree.northPole := fun e => hy (.inr (by rw [e]; rfl))
        refine .inl ⟨ofSphereThree q, ⟨fun hm => hy (.inl ?_), fun hm => ?_⟩,
          congrArg ψ₁ (toSphereThree_ofSphereThree hqN)⟩
        · exact (hmemZ q hq).2 ⟨_, .inl hm, toSphereThree_ofSphereThree hqN⟩
        · obtain ⟨i, t, hit⟩ := mem_iUnion.1 hm
          by_cases hi : i = a
          · exact hy (.inl ((hmemZ q hq).2
              ⟨_, .inr ⟨t, hi ▸ hit⟩, toSphereThree_ofSphereThree hqN⟩))
          · refine hq (mem_iUnion.2 ⟨⟨i, hi⟩, ?_⟩)
            rw [show coreCircle (tk ⟨i, hi⟩) = _ from hcoreT i]
            exact ⟨_, mem_range_self t, hit.symm ▸ toSphereThree_ofSphereThree hqN⟩
  -- the push
  have hperN : ∀ t : ℝ, tubeCover (t + 1, 0) = tubeCover (t, 0) := fun t =>
    Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl
  obtain ⟨Φ, hΦ, hoff, hval⟩ := exists_push_curves hZc isClosed_singleton hconn hΛ hΛi hχZ
    (fun h => hpZ (h ▸ (hχZ 0).2 (by simp))) (μ := μ)
    (fun w => congrArg (fun x => ψ₁ (toSphereThree x)) (hμ₀χ w))
    (X.omega.comp (singularHomologyMap 1 j)) H hμS
    (c := fun k t => σN k (tubeCover (t, 0))) hcs
    (fun k t => congrArg (σN k) (hperN t))
    (fun i k s t h => by
      rw [tubeCover_zero, tubeCover_zero] at h
      obtain ⟨rfl, hz⟩ := h₁.newTube_eq_core h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hz
      refine ⟨rfl, -m, ?_⟩
      have : 2 * π * s = 2 * π * (t + m) := by rw [hm]; ring
      push_cast
      linarith [mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) this])
    (fun k t => curveVelocity_core_ne_zero (hσN k t))
    fun k t h => h.elim (fun ⟨x, hx, hxe⟩ => hcU k t _ (hKU x hx) hxe.symm) (hcU k t _ hN)
  have hΦp : Φ (ψ₁ SphereThree.northPole) = ψ₁ SphereThree.northPole :=
    hΦ.apply_of_notMem fun h => h rfl
  obtain ⟨D, rfl⟩ := hΦ.exists_diffeomorph
  have hoff' : ∀ k z, D (σN k (z, 0)) ∉ Z ∪ {ψ₁ SphereThree.northPole} := fun k z => by
    rw [← Link.tubeCover_arg z 0]
    exact hoff k _
  -- the knot pulled back
  obtain ⟨T', σ', hgl, hT'N, hσl, hσa⟩ := IsFramedSurgeryGluing.exists_combine_avoiding e
    (h₁.postcomp_diffeomorph D hΦ.isCompactlyIsotopicToId.isOrientationPreserving) hφ
    (p := SphereThree.northPole) (fun k q hq => disjoint_left.1 (hTN k) ⟨q, hq⟩ rfl) (by
      intro x hx hm
      rcases hm with hm | hm
      · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hm
        exact hoff' k z (.inl (hknot () hx))
      · rw [comp_apply, hΦp, mem_singleton_iff] at hm
        exact hpZ (hm ▸ hknot () hx))
  obtain ⟨L', hn, τ', hτ', hg'⟩ := hgl.exists_spatialFramedLink hT'N
  -- the class on the new cores
  have hcases : ∀ i, (∃ k, ∀ t : ℝ, σ' i (tubeCover (t, 0)) = φ (D (σN k (tubeCover (t, 0))))) ∨
      ∀ t : ℝ, σ' i (tubeCover (t, 0)) = σ₀ a (t, 0) := fun i => by
    obtain ⟨c, rfl⟩ := e.surjective i
    rcases c with k | k
    · exact .inl ⟨k, fun t => by rw [tubeCover_zero, hσl]; rfl⟩
    · refine .inr fun t => ?_
      rw [tubeCover_zero, hσa, ← tubeCover_zero]
      exact onSolidTorus_tubeCover (hg₀.solid_periodic a) (t, 0)
  obtain ⟨G', g', hR', hg'I⟩ := exists_isReadBy_of_core_class hg'
    (fun i t => by
      show σ' (Fin.cast hn i) (tubeCover (t, 0)) ∉ _
      rcases hcases (Fin.cast hn i) with ⟨k, hk⟩ | hk <;> rw [hk]
      · exact hgraph _ fun h => hoff k t (.inl h)
      · exact hR.core_notMem_graph hg₀ a t)
    (by
      show φ (D (ψ₁ SphereThree.northPole)) ∉ _
      rw [hΦp]
      exact hgraph _ hpZ)
    (fun i γ hγ => by
      rcases hcases (Fin.cast hn i) with ⟨k, hk⟩ | hk
      · obtain ⟨γN, hγN⟩ := exists_circleLoop (S := Zᶜ)
          (f := fun t => D (σN k (tubeCover (t, 0)))) (D.continuous.comp (hcs k).continuous)
          (fun t => by simp [hperN t]) fun t h => hoff k t (.inl h)
        have hj : j.comp γN = γ := ContinuousMap.ext fun w => by
          obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
          rw [show θ = 2 * π * (θ / (2 * π)) by field_simp]
          refine Subtype.ext (Eq.trans ?_ (hγ _).symm)
          show φ (γN _ : N.carrier) = σ' (Fin.cast hn i) (tubeCover (_, 0))
          rw [hγN, hk]
        have := hval k γN hγN
        rwa [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass, hj] at this
      · rw [← hR.degree_mem_iff hg₀ a (γ := γ) fun t => (hγ t).trans (hk t)]
        exact ha)
  exact ⟨L', τ', _, _, G', g', hn, hτ', hg', hR', hg'I⟩

end ColouredTriple.IsReadBy

end Canon

end
