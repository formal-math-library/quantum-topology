/-
The tori over the circles round the punctures in the mapping torus of a homeomorphism of a
punctured surface.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Manifold3.Incompressible
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.CuspComponents
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.MappingTorusLifts

/-!
# The tori round the punctures

Let `f` permute closed discs round the punctures rigidly and be homotopically aperiodic.  The
tori swept by the circles are `π₁`-injective in the mapping torus, and every subgroup isomorphic
to `ℤ²` is carried by one of them.

Route: lifts to the universal cover of the surface times the line; the cusp components of
`CuspComponents` are kept by the lifts that commute with a deck transformation of theirs.

## Main results

* `FareySet.IdealTriangulation.isPi1Injective_rimTori`
* `FareySet.IdealTriangulation.exists_le_peripheralSubgroupB_rimTori`
-/

open Filter Set Function Topology Metric MappingTorusB

noncomputable section

namespace FareySet

/-- The points of `S` that `j` sends onto one of the unit circles. -/
def rimCircles {S Y : Type*} {k : ℕ} (j : S → Y)
    (D : Fin k → EuclideanSpace ℝ (Fin 2) → Y) : Set S :=
  {s | ∃ i v, ‖v‖ = 1 ∧ j s = D i v}

/-- The tori swept by the circles in the mapping torus. -/
def rimTori {S Y : Type*} [TopologicalSpace S] {k : ℕ} (f : S ≃ₜ S) (j : S → Y)
    (D : Fin k → EuclideanSpace ℝ (Fin 2) → Y) : Set (MappingTorusB f) :=
  MappingTorusB.mk f '' (rimCircles j D ×ˢ univ)

/-- On the imaginary axis the exponential is the parametrisation of the circle. -/
theorem expPlane_mul_I (θ : ℝ) :
    expPlane (θ * Complex.I) = Surface.circlePlane (Circle.exp θ) := by
  ext i
  fin_cases i <;>
    simp [expPlane, Surface.circlePlane, Complex.orthonormalBasisOneI_repr_apply, Circle.coe_exp]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G C E : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S}
  {cusp : C → Filter E} {ι : Type*} {Y : Type*} [TopologicalSpace Y] {k : ℕ} {j : S → Y}
  {D : Fin k → EuclideanSpace ℝ (Fin 2) → Y}

/-- The punctured planes round the punctures, unrolled by the exponential. -/
theorem exists_planeMaps (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) :
    ∃ Q : Fin k → C(ℂ, S), (∀ i z, j (Q i z) = D i (expPlane z)) ∧ (∀ i, IsOpenMap (Q i)) ∧
      (∀ {i i' z z'}, Q i z = Q i' z' →
        i = i' ∧ ∃ n : ℤ, z = z' + n * (2 * Real.pi * Complex.I)) ∧
      (∀ i z (n : ℤ), Q i (z + n * (2 * Real.pi * Complex.I)) = Q i z) ∧
      ∀ s ∈ puncturedDiscs j D, ∃ i z, z.re < 0 ∧ Q i z = s := by
  have hmem : ∀ i z, D i (expPlane z) ∈ range j := fun i z =>
    mem_range_of_ne_zero hD hdisj hj i (expPlane_ne_zero z)
  let Q : Fin k → C(ℂ, S) := fun i =>
    ⟨fun z => hje.isEmbedding.toHomeomorph.symm ⟨_, hmem i z⟩,
      hje.isEmbedding.toHomeomorph.symm.continuous.comp
        (((hD i).continuous.comp continuous_expPlane).subtype_mk _)⟩
  have hQ : ∀ i z, j (Q i z) = D i (expPlane z) := fun i z =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply _)
  refine ⟨Q, hQ, fun i V hV => ?_, fun {i i' z z'} h => ?_,
    fun i z n => hje.injective ?_, ?_⟩
  · rw [hje.isOpen_iff_image_isOpen, image_image]
    simp only [hQ]
    rw [← image_image]
    exact (hD i).isOpenMap _ (isOpenMap_expPlane _ hV)
  · have h' : D i (expPlane z) = D i' (expPlane z') := by rw [← hQ, h, hQ]
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨_, rfl⟩ ⟨_, h'.symm⟩
    exact ⟨rfl, Complex.exp_eq_exp_iff_exists_int.1
      (Complex.orthonormalBasisOneI.repr.injective ((hD i).injective h'))⟩
  · rw [hQ, hQ]
    exact congrArg (fun w => D i (Complex.orthonormalBasisOneI.repr w))
      (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩)
  · rintro s ⟨i, v, hv, hsv⟩
    have hv0 : v ≠ 0 := fun h => by
      have hr : j s ∈ range j := mem_range_self s
      rw [hj] at hr
      exact hr ⟨i, (hsv.trans (by rw [h])).symm⟩
    obtain ⟨z, rfl⟩ := exists_expPlane_eq hv0
    rw [norm_expPlane, Real.exp_lt_one_iff] at hv
    exact ⟨i, z, hv, hje.injective ((hQ i z).trans hsv.symm)⟩

omit [TopologicalSpace Y] in
/-- A component over the punctured discs lies in the lift of one plane through its point. -/
theorem component_subset_range_lift (T : IdealTriangulation G π cusp ι) {Q : Fin k → C(ℂ, S)}
    (hQo : ∀ i, IsOpenMap (Q i))
    (hQi : ∀ {i i' z z'}, Q i z = Q i' z' →
      i = i' ∧ ∃ n : ℤ, z = z' + n * (2 * Real.pi * Complex.I))
    (hQp : ∀ i z (n : ℤ), Q i (z + n * (2 * Real.pi * Complex.I)) = Q i z)
    (hQs : ∀ s ∈ puncturedDiscs j D, ∃ i z, z.re < 0 ∧ Q i z = s) {i : Fin k} {M : ℂ → E}
    (hM : Continuous M) (hMp : ∀ z, π (M z) = Q i z) {e : E}
    (he : π e ∈ puncturedDiscs j D) (heM : e ∈ range M) :
    connectedComponentIn (π ⁻¹' puncturedDiscs j D) e ⊆ range M := by
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have hopen : ∀ {i} {L : ℂ → E}, Continuous L → (∀ z, π (L z) = Q i z) → IsOpen (range L) := by
    intro i L hL hLp
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨φ, hzφ, hφ⟩ := hp.isLocalHomeomorph (L z)
    refine mem_of_superset ((φ.open_source.inter
      ((hQo i _ (φ.open_source.preimage hL)).preimage hp.continuous)).mem_nhds
      ⟨hzφ, z, hzφ, (hLp z).symm⟩) ?_
    rintro x ⟨hx, w, hw, hwx⟩
    exact ⟨w, φ.injOn hw hx (by rw [← hφ, hLp, hwx])⟩
  let V : Set E := ⋃ (i' : Fin k) (L : {L : ℂ → E // Continuous L ∧ (∀ z, π (L z) = Q i' z) ∧
    Disjoint (range L) (range M)}), range L.1
  have hV : IsOpen V := isOpen_iUnion fun i' => isOpen_iUnion fun L => hopen L.2.1 L.2.2.1
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen hM hMp) hV
    (disjoint_left.2 fun y hy hyV => ?_) (fun y hy => ?_) ⟨e, mem_connectedComponentIn he, heM⟩
  · obtain ⟨i', L, hL⟩ := mem_iUnion₂.1 hyV
    exact disjoint_left.1 L.2.2.2 hL hy
  · by_cases hyM : y ∈ range M
    · exact Or.inl hyM
    obtain ⟨i', w, -, hw⟩ := hQs _
      (connectedComponentIn_subset (π ⁻¹' puncturedDiscs j D) e hy)
    obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts (Q i') w y hw.symm
    refine Or.inr (mem_iUnion₂.2 ⟨i', ⟨L, L.continuous, congrFun hLp, disjoint_left.2 ?_⟩,
      w, hL0⟩)
    rintro _ ⟨u, rfl⟩ ⟨z, hz⟩
    obtain ⟨rfl, n, hn⟩ := hQi (show Q i z = Q i' u by
      rw [← hMp, hz]; exact congrFun hLp u)
    refine hyM ⟨w + n * (2 * Real.pi * Complex.I), ?_⟩
    have h := hp.eq_of_comp_eq L.continuous
      (hM.comp (continuous_add_const (n * (2 * Real.pi * Complex.I))))
      (funext fun x => by simpa [hMp, hQp] using congrFun hLp x) u (by simp [← hn, hz])
    exact (congrFun h w).symm.trans hL0

omit [TopologicalSpace E] [SimplyConnectedSpace E] [MulAction G E] in
/-- The powers of `f` act on the planes round the punctures by the powers of `σ`. -/
theorem zpow_planeMap (hje : IsOpenEmbedding j) {Q : Fin k → C(ℂ, S)}
    (hQ : ∀ i z, j (Q i z) = D i (expPlane z)) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) (m : ℤ) (i : Fin k) {z : ℂ}
    (hz : z.re ≤ 0) : (f ^ m) (Q i z) = Q ((σ ^ m) i) z := by
  have h1 : ∀ i, f (Q i z) = Q (σ i) z := fun i => hje.injective (by
    rw [hQ, hf i (Q i z) (expPlane z) ?_ (hQ i z)]
    rw [norm_expPlane]
    exact (Real.exp_le_one_iff.2 hz).trans one_le_two)
  have h2 : ∀ i, f.symm (Q i z) = Q (σ⁻¹ i) z := fun i => by
    rw [Homeomorph.symm_apply_eq, h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  induction m using Int.induction_on generalizing i with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Equiv.Perm.mul_apply, h1, ih]
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Equiv.Perm.mul_apply]
    exact (congrArg _ (h2 i)).trans (ih _)

omit [TopologicalSpace E] [SimplyConnectedSpace E] [MulAction G E] in
/-- The points of the tori over the circles are the classes of the points over the circles. -/
theorem mk_mem_rimTori (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) {a : S × ℝ} :
    MappingTorusB.mk f a ∈ rimTori f j D ↔ a.1 ∈ rimCircles j D := by
  refine ⟨?_, fun h => ⟨a, ⟨h, mem_univ _⟩, rfl⟩⟩
  rintro ⟨b, ⟨⟨i, v, hv, hb⟩, -⟩, hba⟩
  obtain ⟨n, rfl⟩ := (isPresentation_mk f).apply_eq_iff.1 hba
  obtain ⟨Q, hQ, -, -, -, -⟩ := exists_planeMaps hje hD hdisj hj
  obtain ⟨z, rfl⟩ := exists_expPlane_eq (v := v) fun h => by simp [h] at hv
  have hz : z.re = 0 := by
    rw [norm_expPlane, Real.exp_eq_one_iff] at hv
    exact hv
  refine ⟨(σ ^ n) i, expPlane z, hv, ?_⟩
  rw [shift_apply, ← hje.injective ((hQ i z).trans hb.symm), zpow_planeMap hje hQ hf n i hz.le,
    hQ]

/-- A loop that comes from a simply connected space is null-homotopic. -/
private theorem homotopic_refl_of_map {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [SimplyConnectedSpace X] (F : C(X, Z)) {b : Z} (l : Path b b) {x : X} (ρ : Path x x)
    (h : ∀ t, F (ρ t) = l t) : l.Homotopic (Path.refl b) := by
  obtain rfl : F x = b := by rw [← ρ.source, h, l.source]
  obtain rfl : l = ρ.map F.continuous := Path.ext (funext fun t => (h t).symm)
  exact (SimplyConnectedSpace.paths_homotopic ρ (Path.refl x)).map F

/-- **The tori round the punctures are `π₁`-injective** in the mapping torus. -/
theorem isPi1Injective_rimTori [T2Space Y] [CompactSpace Y] (T : IdealTriangulation G π cusp ι)
    (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) {g : ℕ}
    (hY : Surface.IsOfType Y g 0 0) (hg : 2 < 2 * g + k) :
    Manifold3.IsPi1Injective (rimTori f j D) := by
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have hq := (isPresentation_mk f).isCoveringMap
  obtain ⟨Q, hQ, -, hQi, -, -⟩ := exists_planeMaps hje hD hdisj hj
  refine fun b => (injective_iff_map_eq_one _).2 fun u hu => ?_
  induction u using Quotient.inductionOn with
  | _ l =>
  have hnull : (l.map continuous_subtype_val).Homotopic (Path.refl (b : MappingTorusB f)) :=
    Path.Homotopic.Quotient.exact hu
  -- lift to the fibre times the line
  obtain ⟨a₁, ha₁⟩ := (isPresentation_mk f).surjective b.1
  let c := hq.liftPath (l.map continuous_subtype_val).toContinuousMap a₁
    ((l.map continuous_subtype_val).source.trans ha₁.symm)
  have hc : ∀ t, MappingTorusB.mk f (c t) = (l t : MappingTorusB f) :=
    congrFun (hq.liftPath_lifts _ _ _)
  have hrim : ∀ t, (c t).1 ∈ rimCircles j D := fun t =>
    (mk_mem_rimTori hje hD hdisj hj hf).1 (hc t ▸ (l t).2)
  -- it stays over one circle
  obtain ⟨i, v₀, hv₀, hi⟩ := hrim 0
  have hci : Continuous fun t => j (c t).1 := hje.continuous.comp (continuous_fst.comp c.continuous)
  have hin : ∀ t, j (c t).1 ∈ range (D i) := by
    let U : Set unitInterval := (fun t => j (c t).1) ⁻¹' range (D i)
    let V : Set unitInterval := ⋃ i' ∈ ({i}ᶜ : Set (Fin k)), (fun t => j (c t).1) ⁻¹' range (D i')
    intro t
    refine isPreconnected_univ.subset_left_of_subset_union
      ((hD i).isOpen_range.preimage hci)
      (isOpen_biUnion fun i' _ => (hD i').isOpen_range.preimage hci)
      (show Disjoint U V from disjoint_left.2 fun x hx hx' => by
        obtain ⟨i', hi', hx'⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hdisj (Ne.symm hi')) hx hx')
      (fun x _ => ?_) ⟨0, mem_univ _, v₀, hi.symm⟩ (mem_univ t)
    obtain ⟨i', v, -, hx⟩ := hrim x
    rcases eq_or_ne i' i with rfl | hne
    · exact Or.inl ⟨v, hx.symm⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i', hne, v, hx.symm⟩)
  let v : unitInterval → EuclideanSpace ℝ (Fin 2) := fun t =>
    (hD i).isEmbedding.toHomeomorph.symm ⟨_, hin t⟩
  have hvc : Continuous v :=
    (hD i).isEmbedding.toHomeomorph.symm.continuous.comp (hci.subtype_mk _)
  have hv : ∀ t, D i (v t) = j (c t).1 := fun t =>
    congrArg Subtype.val ((hD i).isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hin t⟩)
  have hv1 : ∀ t, ‖Complex.orthonormalBasisOneI.repr.symm (v t)‖ = 1 := fun t => by
    obtain ⟨i', w, hw, hx⟩ := hrim t
    rw [← hv] at hx
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨_, rfl⟩ ⟨_, hx.symm⟩
    rw [LinearIsometryEquiv.norm_map, (hD i).injective hx, hw]
  let w : C(unitInterval, Circle) := ⟨fun t => ⟨_, mem_sphere_zero_iff_norm.2 (hv1 t)⟩,
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp hvc).subtype_mk _⟩
  -- the angle
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, Circle.exp θ₀ = w 0 := ⟨Complex.arg (w 0), Circle.exp_arg _⟩
  let θ := Circle.isCoveringMap_exp.liftPath w θ₀ hθ₀.symm
  have hθ : ∀ t, Circle.exp (θ t) = w t := congrFun (Circle.isCoveringMap_exp.liftPath_lifts ..)
  have hθ0 : θ 0 = θ₀ := Circle.isCoveringMap_exp.liftPath_zero ..
  have hθc : ∀ t, Q i (θ t * Complex.I) = (c t).1 := fun t => hje.injective (by
    rw [hQ, ← hv, expPlane]
    congr 1
    rw [Complex.exp_mul_I, ← LinearIsometryEquiv.eq_symm_apply,
      show Complex.orthonormalBasisOneI.repr.symm (v t) = (w t : ℂ) from rfl, ← hθ,
      Circle.coe_exp, Complex.exp_mul_I])
  -- the lift to the universal cover
  obtain ⟨x₀, hx₀⟩ := T.isQuotientCoveringMap.surjective (Q i (θ₀ * Complex.I))
  obtain ⟨M, ⟨hM0, hMp⟩, -⟩ := hp.existsUnique_continuousMap_lifts (Q i) (θ₀ * Complex.I) x₀ hx₀
  let Γ : Path (x₀, (c 0).2) (M (θ 1 * Complex.I), (c 1).2) :=
    { toFun := fun t => (M (θ t * Complex.I), (c t).2)
      continuous_toFun := (M.continuous.comp
        ((Complex.continuous_ofReal.comp θ.continuous).mul continuous_const)).prodMk
          (continuous_snd.comp c.continuous)
      source' := by rw [hθ0, hM0]
      target' := rfl }
  have hΓ : ∀ t, coverProj f π (Γ t) = (l t : MappingTorusB f) := fun t => by
    rw [← hc t]
    exact congrArg (MappingTorusB.mk f) (Prod.ext ((congrFun hMp _).trans (hθc t)) rfl)
  have hend := target_eq_of_coverProj f hp hnull Γ (Path.refl (x₀, (c 0).2)) hΓ fun t => by
    rw [Path.refl_apply, Path.refl_apply]
    exact (congrArg (coverProj f π) Γ.source).symm.trans
      ((hΓ 0).trans (congrArg Subtype.val l.source))
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hend
  -- the line over the circle is embedded
  have hinj := T.injective_circleLift hje hD hdisj hj hY hg (i := i)
    (L := fun t : ℝ => M ((2 * Real.pi * t : ℝ) * Complex.I))
    (M.continuous.comp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const))
    (fun t => by
      show j (π (M _)) = _
      rw [show π (M _) = Q i _ from congrFun hMp _, hQ, expPlane_mul_I])
  have hθ1 : θ 1 = θ 0 := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h := @hinj (θ 1 / (2 * Real.pi)) (θ 0 / (2 * Real.pi)) (by
      simp only [mul_div_cancel₀ _ hpi]
      rw [h1, hθ0, hM0])
    exact (div_left_inj' hpi).1 h
  -- a loop of the plane
  have hF : ∀ a : ℝ × ℝ, MappingTorusB.mk f (Q i (a.1 * Complex.I), a.2) ∈ rimTori f j D :=
    fun a => ⟨_, ⟨⟨i, expPlane (a.1 * Complex.I), by simp [norm_expPlane], hQ _ _⟩, mem_univ _⟩,
      rfl⟩
  let F : C(ℝ × ℝ, rimTori f j D) := ⟨fun a => ⟨_, hF a⟩,
    ((isPresentation_mk f).continuous.comp (((Q i).continuous.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).prodMk
        continuous_snd)).subtype_mk _⟩
  let ρ : Path (θ 0, (c 0).2) (θ 0, (c 0).2) :=
    { toFun := fun t => (θ t, (c t).2)
      continuous_toFun := θ.continuous.prodMk (continuous_snd.comp c.continuous)
      source' := rfl
      target' := Prod.ext hθ1 h2 }
  have : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.prod
  have hFρ : ∀ t, F (ρ t) = l t := fun t => Subtype.ext (by
    rw [← hc t]
    exact congrArg (MappingTorusB.mk f) (Prod.ext (hθc t) rfl))
  exact Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_map F l ρ hFρ)

/-- A copy of `ℤ²` among the lifts of powers contains a positive shift and, as free groups have
no `ℤ²`, a deck transformation other than the identity. -/
private theorem exists_deck_and_shift {G E : Type*} [Group G] [IsFreeGroup G]
    [TopologicalSpace E] [MulAction G E] [IsCancelSMul G E] {H : Type*} [Group H]
    (ψ : H ≃* Multiplicative (ℤ × ℤ)) (hcomm : ∀ g h : H, g * h = h * g)
    (μ : H →* Multiplicative ℤ) (Θ : H →* (E ≃ₜ E)) (e₀ : E)
    (hzero : ∀ h : H, μ h = 1 → ∃ a : G, ∀ x, Θ h x = a • x)
    (hΘext : ∀ g h : H, μ g = μ h → Θ g e₀ = Θ h e₀ → g = h) :
    (∃ h : H, 0 < Multiplicative.toAdd (μ h)) ∧
      ∃ a : G, a ≠ 1 ∧ ∃ h : H, ∀ x, Θ h x = a • x := by
  let u : H := ψ.symm (Multiplicative.ofAdd (1, 0))
  let v : H := ψ.symm (Multiplicative.ofAdd (0, 1))
  have hind : ∀ p q : ℤ, u ^ p * v ^ q = 1 → p = 0 ∧ q = 0 := by
    intro p q h
    have := congrArg (fun x => Multiplicative.toAdd (ψ x)) h
    simpa [u, v, Prod.ext_iff] using this
  have hμ : ¬ (μ u = 1 ∧ μ v = 1) := by
    rintro ⟨hu, hv⟩
    obtain ⟨a, ha⟩ := hzero u hu
    obtain ⟨a', ha'⟩ := hzero v hv
    have hc : Commute a a' := IsCancelSMul.right_cancel _ _ e₀ (by
      simp only [mul_smul, ← ha, ← ha', ← Homeomorph.mul_apply, ← map_mul, hcomm u v])
    obtain ⟨z, ⟨p, hp'⟩, ⟨q, hq'⟩⟩ := IsFreeGroup.exists_mem_zpowers_of_commute hc
    dsimp only at hp' hq'
    have hpow : ∀ {h : H} {a : G}, (∀ x, Θ h x = a • x) → ∀ (n : ℤ) x, Θ (h ^ n) x = a ^ n • x := by
      intro h a ha n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        intro x
        rw [zpow_add_one, zpow_add_one, map_mul, Homeomorph.mul_apply, ih, ha, mul_smul]
      | pred n ih =>
        intro x
        rw [zpow_sub_one, zpow_sub_one, map_mul, Homeomorph.mul_apply, ih, mul_smul, map_inv]
        congr 1
        show (Θ h).symm x = _
        rw [Homeomorph.symm_apply_eq, ha, smul_inv_smul]
    have hw : u ^ q * v ^ (-p) = 1 := hΘext _ _ (by simp [hu, hv]) (by
      rw [map_one, map_mul, Homeomorph.mul_apply, hpow ha', hpow ha, ← mul_smul, ← hp', ← hq',
        ← zpow_mul, ← zpow_mul, ← zpow_add, show p * q + q * -p = 0 by ring, zpow_zero, one_smul,
        Homeomorph.one_apply])
    obtain ⟨-, hp0⟩ := hind _ _ hw
    obtain rfl : p = 0 := neg_eq_zero.1 hp0
    have ha1 : a = 1 := by rw [← hp', zpow_zero]
    have hu1 : u = 1 := hΘext _ _ (by simp [hu]) (by simp [ha, ha1])
    exact one_ne_zero (hind 1 0 (by simp [hu1])).1
  obtain ⟨h₀, hh₀⟩ : ∃ h : H, 0 < Multiplicative.toAdd (μ h) := by
    by_contra hle
    push Not at hle
    refine hμ ⟨?_, ?_⟩ <;>
      exact toAdd_eq_zero.1 (le_antisymm (hle _) (by simpa using hle _⁻¹))
  refine ⟨⟨h₀, hh₀⟩, ?_⟩
  let h : H := u ^ Multiplicative.toAdd (μ v) * v ^ (-Multiplicative.toAdd (μ u))
  have hh : μ h = 1 := toAdd_eq_zero.1 (by simp [h, mul_comm])
  obtain ⟨a, ha⟩ := hzero h hh
  refine ⟨a, fun h1 => hμ ?_, h, ha⟩
  obtain ⟨h2, h3⟩ := hind _ _ (hΘext h 1 (by simp [hh]) (by simp [ha, h1]))
  exact ⟨toAdd_eq_zero.1 (neg_eq_zero.1 h3), toAdd_eq_zero.1 h2⟩

/-- **A subgroup isomorphic to `ℤ²` is carried by a torus round a puncture.** -/
theorem exists_le_peripheralSubgroupB_rimTori [T2Space Y] [CompactSpace Y]
    [LocallyPathConnectedSpace S] [IsFreeGroup G] (T : IdealTriangulation G π cusp ι)
    (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v)
    (hap : f.IsHomotopicallyAperiodic) (y : MappingTorusB f)
    (H : Subgroup (FundamentalGroup (MappingTorusB f) y))
    (hH : Nonempty (H ≃* Multiplicative (ℤ × ℤ))) :
    ∃ (b : rimTori f j D) (γ : Path (b : MappingTorusB f) y),
      H ≤ FundamentalGroup.peripheralSubgroupB (rimTori f j D) b γ := by
  have hp := T.isQuotientCoveringMap.isCoveringMap
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  have := T.isQuotientCoveringMap.isCancelSMul
  have : LocallyPathConnectedSpace E := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨⟨e₀, t₀⟩, rfl⟩ : ∃ a : E × ℝ, coverProj f π a = y := by
    obtain ⟨⟨s₀, t₀⟩, hy⟩ := (isPresentation_mk f).surjective y
    obtain ⟨e₀, rfl⟩ := T.isQuotientCoveringMap.surjective s₀
    exact ⟨(e₀, t₀), hy⟩
  obtain ⟨ψ⟩ := hH
  have hcomm : ∀ g h : H, g * h = h * g := fun g h => ψ.injective (by simp [mul_comm])
  obtain ⟨μ, Θ, hΘ, hΓ⟩ := MappingTorusB.exists_monodromy hp (a := (e₀, t₀)) H hcomm
  have hΘext : ∀ g h : H, μ g = μ h → Θ g e₀ = Θ h e₀ → g = h := by
    intro g h hm hx
    obtain ⟨η, Γ, hη, hΓg⟩ := hΓ g
    obtain ⟨η', Γ', hη', hΓh⟩ := hΓ h
    refine Subtype.ext (hη.trans (Eq.trans ?_ hη'.symm))
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (homotopic_of_coverProj f hp.continuous Γ Γ' rfl (Prod.ext hx (by rw [hm])) hΓg hΓh))
  -- a deck transformation in `H`
  have hzero : ∀ h : H, μ h = 1 → ∃ a : G, ∀ x, Θ h x = a • x := by
    intro h hh
    refine T.isQuotientCoveringMap.exists_smul_eq_of_comp_eq (f₁ := Θ h) (f₂ := id)
      (Θ h).continuous continuous_id fun x => ?_
    rw [hΘ, hh]
    simp
  obtain ⟨⟨h₀, hh₀⟩, a, ha, hka⟩ := exists_deck_and_shift ψ hcomm μ Θ e₀ hzero hΘext
  have hΘa : ∀ (h : H) x, Θ h (a • x) = a • Θ h x := by
    obtain ⟨h', hh'⟩ := hka
    intro h x
    rw [← hh', ← hh', ← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul,
      hcomm h h']
  -- the component that `H` keeps
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hh₀.le
  obtain ⟨e, he, hae⟩ := T.exists_smul_mem_component hje hD hj hap (m := m)
    (by omega) ha (Θ h₀) (fun x => by rw [hΘ, hm, zpow_natCast]) (hΘa h₀)
  obtain ⟨Q, hQ, hQo, hQi, hQp, hQs⟩ := exists_planeMaps hje hD hdisj hj
  obtain ⟨i, z₁, hz₁, hQz⟩ := hQs _ he
  obtain ⟨M, ⟨hM1, hMp⟩, -⟩ := hp.existsUnique_continuousMap_lifts (Q i) z₁ e hQz.symm
  have hMp' : ∀ z, π (M z) = Q i z := congrFun hMp
  have hkeep : ∀ h : H, ∃ n : ℤ, Θ h (M 0) = M (n * (2 * Real.pi * Complex.I)) := by
    intro h
    have hW := T.image_component_eq_of_smul_mem hje hD hdisj hj hf ha he hae
      (Multiplicative.toAdd (μ h)) (Θ h) (hΘ h) (hΘa h)
    obtain ⟨z', hz'⟩ := T.component_subset_range_lift hQo hQi hQp hQs M.continuous hMp' he
      ⟨z₁, hM1⟩ (hW ▸ mem_image_of_mem _ (mem_connectedComponentIn (F := π ⁻¹' puncturedDiscs j D) he))
    have h1 := congrArg π hz'
    rw [hMp', hΘ, ← hM1, hMp', zpow_planeMap hje hQ hf _ i hz₁.le] at h1
    obtain ⟨hσ, n, hn⟩ := hQi h1
    refine ⟨n, ?_⟩
    have heq : EqOn (fun z => Θ h (M z)) (fun z => M (z + n * (2 * Real.pi * Complex.I)))
        {z : ℂ | z.re ≤ 0} := hp.eqOn_of_comp_eqOn
      (convex_halfSpace_le Complex.reLm.isLinear 0).isPreconnected
      ((Θ h).continuous.comp M.continuous).continuousOn
      (M.continuous.comp (continuous_add_const _)).continuousOn
      (fun z hz => by
        show π (Θ h (M z)) = π (M (z + _))
        rw [hΘ, hMp', hMp', zpow_planeMap hje hQ hf _ i hz, hQp, ← hσ])
      (a := z₁) hz₁.le (by simp only [hM1, ← hn, hz'])
    simpa using heq (show (0 : ℂ) ∈ {z : ℂ | z.re ≤ 0} by simp)
  -- the torus and the path to it
  have hrimQ : ∀ (θ : ℝ) (r : ℝ),
      MappingTorusB.mk f (Q i (θ * Complex.I), r) ∈ rimTori f j D := fun θ r =>
    ⟨_, ⟨⟨i, _, by simp [norm_expPlane], hQ _ _⟩, mem_univ _⟩, rfl⟩
  have hb : coverProj f π (M 0, t₀) ∈ rimTori f j D := by
    simpa [coverProj, hMp'] using hrimQ 0 t₀
  let γ₀ : Path (M 0, t₀) (e₀, t₀) := (PathConnectedSpace.somePath (M 0) e₀).prod (Path.refl t₀)
  let γ := γ₀.map (continuous_coverProj f hp.continuous)
  refine ⟨⟨_, hb⟩, γ, fun h hh => ?_⟩
  obtain ⟨η, Γ, hη, hΓh⟩ := hΓ ⟨h, hh⟩
  obtain ⟨n, hn⟩ := hkeep ⟨h, hh⟩
  let m' := Multiplicative.toAdd (μ ⟨h, hh⟩)
  let Δ : Path (M 0, t₀) (Θ ⟨h, hh⟩ (M 0), t₀ + m') :=
    { toFun := fun t => (M ((((t : ℝ) * n * (2 * Real.pi)) : ℝ) * Complex.I), t₀ + t * m')
      continuous_toFun := (M.continuous.comp ((Complex.continuous_ofReal.comp
        (((continuous_subtype_val).mul continuous_const).mul continuous_const)).mul
          continuous_const)).prodMk
        (continuous_const.add (continuous_subtype_val.mul continuous_const))
      source' := by simp
      target' := by simp [hn, mul_assoc] }
  have hΔ : ∀ t, coverProj f π (Δ t) ∈ rimTori f j D := fun t => by
    show MappingTorusB.mk f (π (M _), _) ∈ _
    rw [hMp']
    exact hrimQ _ _
  have hend : coverProj f π (Θ ⟨h, hh⟩ (M 0), t₀ + m') = coverProj f π (M 0, t₀) :=
    coverProj_deck (hΘ _) (M 0, t₀)
  let l : Path (⟨_, hb⟩ : rimTori f j D) ⟨_, hb⟩ :=
    { toFun := fun t => ⟨_, hΔ t⟩
      continuous_toFun :=
        ((continuous_coverProj f hp.continuous).comp Δ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (coverProj f π) Δ.source)
      target' := Subtype.ext ((congrArg (coverProj f π) Δ.target).trans hend) }
  refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2 ⟨l, hη.trans ?_⟩
  let Γ' := γ₀.symm.trans (Δ.trans (γ₀.map
    (((Θ ⟨h, hh⟩).continuous.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_const (y := (m' : ℝ)))))))
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
    (homotopic_of_coverProj f hp.continuous Γ Γ' rfl rfl hΓh fun t => ?_))
  simp only [Γ', Path.trans_apply]
  split_ifs
  · rfl
  · rfl
  · exact coverProj_deck (hΘ _) _

end IdealTriangulation

end FareySet

end
