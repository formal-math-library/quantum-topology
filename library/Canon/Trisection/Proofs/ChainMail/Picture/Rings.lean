/-
Surgery on the rings of an arch system alone.
-/
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPieces

/-!
# Surgery on the rings of an arch system

Surgery on the rings alone leaves the tubes of the strands in the exterior.  The cut map of the
arches is then the cut map of the whole system: it fills the result but the open tubes of the
strands, and keeps the angles on their boundaries.

## Main definitions

* `HandleCalculus.ChainMail.ringEmbedding`, `ringSystem`: the rings as a link with arches.

## Main results

* `HandleCalculus.ChainMail.cutImage_subset_image`, `cutMap_eq_iff`: the image and the fibres
  of the cut map of any arch system.
* `HandleCalculus.ChainMail.exists_ringCutMap`
* `HandleCalculus.ChainMail.exists_strand_or_mem_cutImage`, `strand_notMem_cutImage`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff
open Canon (SpatialFramedLink SphereThree toSphereThree toSphereThree_injective ManifoldOrientation)
open Canon.CraneYetter Canon.Link Canon.Link.IsOpenTubeFamily

noncomputable section

namespace HandleCalculus.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : SpatialFramedLink} {κ : Type} {n : ℕ} (A : ArchSystem L.toLink κ) (e : Fin n ≃ κ)

/-- The components of the rings, numbered by `e`. -/
def ringEmbedding : Fin n ↪ Fin L.numComponents :=
  ⟨fun i => A.ring (e i), A.injective_ring.comp e.injective⟩

/-- The tubes of selected components are open tubes. -/
theorem isOpenTubeFamily_select {τ : Fin L.numComponents → ℝ × ℂ → E}
    (h : L.toLink.IsOpenTubeFamily τ) (f : Fin n ↪ Fin L.numComponents) :
    (L.selectComponents f).toLink.IsOpenTubeFamily fun i => τ (f i) where
  smooth i := h.smooth (f i)
  periodic i := h.periodic (f i)
  deriv_bijective i := h.deriv_bijective (f i)
  eq_imp _ _ p q e := ⟨f.injective (h.eq_imp _ _ p q e).1, (h.eq_imp _ _ p q e).2⟩
  core i := h.core (f i)

/-- The arches of the rings alone: no strand crosses them. -/
def ringSystem : ArchSystem (L.selectComponents (ringEmbedding A e)).toLink κ where
  tube i := A.tube (A.ring (e i))
  ring t := e.symm t
  injective_ring := e.symm.injective
  arch := A.arch
  isOpenEmbedding_arch := A.isOpenEmbedding_arch
  injOn_arch := A.injOn_arch
  ring_tube t b z hz := by
    rw [← A.ring_tube t b z hz]
    simp [sphereTube]
  holes _ := ∅
  holes_subset _ := empty_subset _
  mem_strand_iff t x _ :=
    iff_of_false (fun ⟨j, hj, _⟩ => hj ⟨e j, e.symm_apply_apply j⟩) (notMem_empty _)
  mem_strandBoundary _ _ _ j hj := absurd ⟨e j, e.symm_apply_apply j⟩ hj

variable {A e} {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N} {ψ : SphereThree → N} {σ : Fin n → ℝ × ℂ → N}

section General

open Canon.Manifold.CollaredDisc (direction)
open ArchSystem (cutMap_archMap cutMap_of_notMem_window windowMap windowMap_of_le
  windowMap_eq_iff windowMap_eq_exterior_iff cases_of_mem_cutExterior cutPoint_notMem_openTubes
  notMem_sphereImage)

variable {K : Canon.Link} (A : ArchSystem K κ) {τ : Fin K.numComponents → ℝ × ℂ → N}

/-- The cut map reaches the exterior of the tubes and the new tori of the rings. -/
theorem cutImage_subset_image (g : K.IsSurgeryGluing o A.tube ψ τ) :
    A.cutImage ψ τ ⊆ A.cutMap ψ τ '' A.cutExterior := by
  have hout : ∀ q, q ∈ (⋃ i, sphereTube A.tube i '' {p | ‖p.2‖ < 1})ᶜ ↔
      ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q := fun q => by
    simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq]
  have hwin : ∀ {t x}, x ∈ windowOutside → A.cutMap ψ τ (A.archMap t x) = A.windowMap ψ τ t x :=
    fun hx => cutMap_archMap hx.1
  rintro _ (⟨q, hq, rfl⟩ | h)
  · rw [hout] at hq
    by_cases hw : ∃ t, q ∈ A.archMap t '' archWindow
    · obtain ⟨t, y, hy, rfl⟩ := hw
      rw [A.archMap_mem_openTubes_iff hy] at hq
      push Not at hq
      obtain ⟨hyh, hyd⟩ := hq
      have hy6 : (1 / 6 : ℝ) ^ 2 ≤ (‖y.1‖ - 1) ^ 2 + y.2 ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hyd 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        nlinarith
      obtain ⟨⟨r, u⟩, hp, hpe⟩ := ArchModel.exists_cut_eq (q := (‖y.1‖, y.2))
        ⟨norm_nonneg _, hy.1⟩ hy.2 hy6
      have hr0 : 0 ≤ r := hp.1.1
      set x : ℂ × ℝ := ((r : ℂ) * (direction y.1 : ℂ), u) with hxdef
      have hxn : ‖x.1‖ = r := by simp [x, Circle.norm_coe, abs_of_nonneg hr0]
      have hxw : x ∈ windowOutside := by
        refine ⟨⟨hxn.trans_le hp.1.2, hp.2.1⟩, ?_⟩
        rw [hxn]; exact hp.2.2
      have hplane : cutPlane x = (‖y.1‖, y.2) := by rw [cutPlane, hxn]; exact hpe
      have hd : 1 / 3 ≤ ‖cutOffset x‖ := by rw [cutOffset, hplane]; exact hyd
      have hpoint : cutPoint x = y := by
        refine Prod.ext ?_ (show (cutPlane x).2 = _ by rw [hplane])
        show ((cutPlane x).1 : ℂ) * _ = _
        rw [hplane]
        by_cases h0 : y.1 = 0
        · simp [h0]
        have hr : r ≠ 0 := fun h => by
          rcases cutPlane_of_fst_eq_zero hxw (by simp [x, h]) with e | e
          · rw [hplane] at e; exact h0 (norm_eq_zero.1 e)
          · rw [e] at hd; norm_num at hd
        have hc : x.1 / (‖x.1‖ : ℂ) = direction y.1 := by
          rw [hxn]; simp [x, hr]
        rw [hc, coe_direction_eq_div h0]
        field_simp [show (‖y.1‖ : ℂ) ≠ 0 by simpa using h0]
      have hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) := fun h =>
        hyh (by rw [← hpoint, fst_cutPoint_of_one_le h.2]; exact h.1)
      refine ⟨A.archMap t x, (A.archMap_mem_cutExterior_iff hxw.1).2 ⟨hxw, hh⟩, ?_⟩
      rw [hwin hxw, windowMap, if_pos hd, hpoint]
    · push Not at hw
      refine ⟨q, ⟨fun h => ?_, fun h => ?_⟩, cutMap_of_notMem_window A hw⟩
      · obtain ⟨t, b, x, hx, e⟩ := mem_iUnion₂.1 h
        obtain ⟨h1, h2⟩ := mem_openConeModel_iff.1 ⟨b, hx⟩
        exact hw t ⟨x, ⟨by linarith, by linarith⟩, e⟩
      · obtain ⟨i, -, p, hp, e⟩ := h.1
        exact hq ⟨i, p, hp, e⟩
  · obtain ⟨t, ⟨a, z⟩, hz, rfl⟩ := mem_iUnion.1 h
    replace hz : ‖z‖ ≤ 1 := hz
    set d := (‖z‖ + 1) / 6 with hd
    have hd6 : 1 / 6 ≤ d := by linarith [norm_nonneg z]
    have hd3 : d ≤ 1 / 3 := by linarith
    have hre := abs_le.1 (((Complex.abs_re_le_norm (a : ℂ))).trans (Circle.norm_coe a).le)
    have him := (Complex.abs_im_le_norm (a : ℂ)).trans (Circle.norm_coe a).le
    have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (a : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      linarith
    obtain ⟨⟨r, u⟩, hp, hpe⟩ := ArchModel.exists_cut_eq
      (q := (1 + d * (a : ℂ).re, d * (a : ℂ).im))
      ⟨by nlinarith, by nlinarith⟩
          (by rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ d)]; nlinarith)
      (by
        have : (d * (a : ℂ).re) ^ 2 + (d * (a : ℂ).im) ^ 2 = d ^ 2 := by
          linear_combination d ^ 2 * hsq
        have h36 := pow_le_pow_left₀ (by norm_num) hd6 2
        simp only [add_sub_cancel_left]
        linarith)
    have hr0 : 0 ≤ r := hp.1.1
    set x : ℂ × ℝ := ((r : ℂ) * (direction z : ℂ), u) with hxdef
    have hxn : ‖x.1‖ = r := by simp [x, Circle.norm_coe, abs_of_nonneg hr0]
    have hxw : x ∈ windowOutside := by
      refine ⟨⟨hxn.trans_le hp.1.2, hp.2.1⟩, ?_⟩
      rw [hxn]; exact hp.2.2
    have hplane : cutPlane x = (1 + d * (a : ℂ).re, d * (a : ℂ).im) := by
      rw [cutPlane, hxn]; exact hpe
    have hoff : cutOffset x = (d : ℂ) * a := by
      rw [cutOffset, hplane]; apply Complex.ext <;> simp
    have hdx : ‖cutOffset x‖ = d := by
      rw [hoff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith)]
    have hh : ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) := fun h => by
      have h1 := congrArg Prod.fst hplane
      rw [cutPlane, ArchModel.cut_fst h.2] at h1
      have h2 := mem_ball_zero_iff.1 (A.holes_subset t h.1)
      simp only at h1
      nlinarith
    refine ⟨A.archMap t x, (A.archMap_mem_cutExterior_iff hxw.1).2 ⟨hxw, hh⟩, ?_⟩
    rw [hwin hxw, windowMap_of_le g hxw (hdx.trans_le hd3), hdx, hoff,
      direction_mul (by linarith) a]
    refine congrArg (fun w => onSolidTorus (τ (A.ring t)) (a, w)) ?_
    rw [show 6 * d - 1 = ‖z‖ by rw [hd]; ring]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hr : r ≠ 0 := fun h => by
      rcases cutPlane_of_fst_eq_zero hxw (by simp [x, h]) with e | e
      · rw [hplane] at e; simp only at e; nlinarith
      · rw [hdx, hd] at e
        exact hz0 (norm_eq_zero.1 (by linarith))
    rw [show x.1 / (‖x.1‖ : ℂ) = direction z by rw [hxn]; simp [x, hr], coe_direction_eq_div hz0]
    field_simp [show (‖z‖ : ℂ) ≠ 0 by simpa using hz0]

/-- The cut map identifies only reflected points of the cones. -/
theorem cutMap_eq_iff (g : K.IsSurgeryGluing o A.tube ψ τ) {q q' : SphereThree}
    (hq : q ∈ A.cutExterior) (hq' : q' ∈ A.cutExterior) :
    A.cutMap ψ τ q = A.cutMap ψ τ q' ↔ q = q' ∨
      ∃ t b, ∃ x ∈ coneBoundaryModel b, q = A.archMap t x ∧
        q' = A.archMap t (archReflection x) := by
  have hcase := fun q hq => A.cases_of_mem_cutExterior (q := q) hq
  have hwin : ∀ {t x}, x ∈ windowOutside → A.cutMap ψ τ (A.archMap t x) = A.windowMap ψ τ t x :=
    fun hx => cutMap_archMap hx.1
  rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, hn⟩
  · rcases hcase q' hq' with ⟨t', x', hx', hh', rfl⟩ | ⟨hw', hn'⟩
    · rw [hwin hx, hwin hx', windowMap_eq_iff g hx hh hx' hh']
      constructor
      · rintro ⟨rfl, rfl | ⟨b, hb, rfl⟩⟩
        · exact .inl rfl
        · exact .inr ⟨t, b, x, hb, rfl, rfl⟩
      · rintro (e | ⟨t₁, b, y, hy, e, e'⟩)
        · obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx.1 _ hx'.1 (toSphereThree_injective e)
          exact ⟨rfl, .inl rfl⟩
        · have hyw := (coneBoundaryModel_subset hy).1
          obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx.1 _ hyw.1 (toSphereThree_injective e)
          obtain ⟨rfl, rfl⟩ := A.injOn_arch _ _ _ hx'.1 _
            (archReflection_mem_windowOutside hyw).1 (toSphereThree_injective e')
          exact ⟨rfl, .inr ⟨b, hy, rfl⟩⟩
    · rw [hwin hx, cutMap_of_notMem_window A hw', windowMap_eq_exterior_iff g hx hh hn']
      refine ⟨fun e => absurd ⟨_, cutPoint_mem_archWindow hx, e.2⟩ (hw' t), ?_⟩
      rintro (e | ⟨t₁, b, y, hy, -, e'⟩)
      · exact absurd ⟨x, hx.1, e⟩ (hw' t)
      · exact absurd ⟨_, (archReflection_mem_windowOutside (coneBoundaryModel_subset hy).1).1,
          e'.symm⟩ (hw' t₁)
  · rw [cutMap_of_notMem_window A hw]
    rcases hcase q' hq' with ⟨t', x', hx', hh', rfl⟩ | ⟨hw', hn'⟩
    · rw [hwin hx', eq_comm, windowMap_eq_exterior_iff g hx' hh' hn]
      refine ⟨fun e => absurd ⟨_, cutPoint_mem_archWindow hx', e.2⟩ (hw t'), ?_⟩
      rintro (e | ⟨t₁, b, y, hy, e, -⟩)
      · exact absurd ⟨x', hx'.1, e.symm⟩ (hw t')
      · exact absurd ⟨y, (coneBoundaryModel_subset hy).1.1, e.symm⟩ (hw t₁)
    · rw [cutMap_of_notMem_window A hw']
      refine ⟨fun e => .inl (g.exterior_injective (notMem_sphereImage g.tubes hn)
        (notMem_sphereImage g.tubes hn') e), ?_⟩
      rintro (rfl | ⟨t₁, b, y, hy, e, -⟩)
      · rfl
      · exact absurd ⟨y, (coneBoundaryModel_subset hy).1.1, e.symm⟩ (hw t₁)

end General

/-- The exterior of the whole system is that of the rings less the cut tubes of the strands. -/
theorem cutExterior_subset : A.cutExterior ⊆ (ringSystem A e).cutExterior := fun _ hq =>
  ⟨hq.1, fun ⟨⟨j, hj, _⟩, _⟩ => hj ⟨e j, e.symm_apply_apply j⟩⟩

/-- The tubes of the strands miss the rings. -/
theorem sphereTube_notMem_rings (hA : L.toLink.IsOpenTubeFamily A.tube)
    (hF : (L.selectComponents (ringEmbedding A e)).toLink.IsOpenTubeFamily (ringSystem A e).tube)
    {j : Fin L.numComponents} (hj : j ∉ range A.ring) (p : Circle × ℂ) :
    sphereTube A.tube j p ∉ (L.selectComponents (ringEmbedding A e)).toLink.sphereImage :=
  fun h => by
  obtain ⟨i, b, hb⟩ := hF.mem_sphereImage_iff.1 h
  exact hj ⟨e i, (hA.sphereTube_eq
    (show sphereTube A.tube (A.ring (e i)) (b, 0) = sphereTube A.tube j p from hb)).1⟩

/-- The open tubes of the strands stay off the exterior and the new tori of the rings. -/
theorem strand_notMem_cutImage (hA : L.toLink.IsOpenTubeFamily A.tube)
    (g : (L.selectComponents (ringEmbedding A e)).toLink.IsSurgeryGluing o
      (ringSystem A e).tube ψ σ) {σ' : Fin L.numComponents → ℝ × ℂ → N}
    (hσ' : ∀ t, σ' (A.ring t) = σ (e.symm t)) {j : Fin L.numComponents} (hj : j ∉ range A.ring)
    {p : Circle × ℂ} (hp : ‖p.2‖ < 1) : ψ (sphereTube A.tube j p) ∉ A.cutImage ψ σ' := by
  have hpL := sphereTube_notMem_rings hA g.tubes hj p
  rintro (⟨r, hr, e'⟩ | hz)
  · have hrL : r ∉ (L.selectComponents (ringEmbedding A e)).toLink.sphereImage := fun h => by
      obtain ⟨i, b, rfl⟩ := g.tubes.mem_sphereImage_iff.1 h
      exact hr (mem_iUnion.2 ⟨A.ring (e i), (b, 0), by simp, rfl⟩)
    exact hr (mem_iUnion.2 ⟨j, p, hp, (g.exterior_injective hrL hpL e').symm⟩)
  · obtain ⟨t, ⟨a, w⟩, -, e'⟩ := mem_iUnion.1 hz
    rw [hσ'] at e'
    rcases eq_or_ne w 0 with rfl | hw
    · exact g.core_notMem (e.symm t) _ ⟨_, hpL, e'.symm⟩
    obtain ⟨r, b, hr, rfl⟩ := Canon.Link.IsSurgeryGluing.exists_polar hw
    rw [g.onSolidTorus_eq (e.symm t) a b hr] at e'
    have h := g.exterior_injective hpL
      (g.tubes.sphereTube_notMem (by simp [hr.ne', Circle.coe_ne_zero])) e'.symm
    exact hj ⟨t, (hA.sphereTube_eq (h.trans (show _ = sphereTube A.tube (A.ring t)
      (b, (r : ℂ) * a) by simp [sphereTube, ringSystem]))).1.symm⟩

variable (e) in
/-- **The cut map of the rings.** After surgery on the rings alone the sphere less cones and cut
strands maps onto the result less the open tubes of the strands, keeping their angles. -/
theorem exists_ringCutMap [T2Space N] [Finite κ] (hA : L.toLink.IsOpenTubeFamily A.tube)
    (g : (L.selectComponents (ringEmbedding A e)).toLink.IsSurgeryGluing o
      (ringSystem A e).tube ψ σ) :
    ∃ (σ' : Fin L.numComponents → ℝ × ℂ → N) (χ : SphereThree → N),
      (∀ t, σ' (A.ring t) = σ (e.symm t)) ∧ IsCutMap A χ ψ σ' ∧
      ∀ q, (∀ t, q ∉ A.archMap t '' archWindow) → χ q = ψ q := by
  classical
  set A₀ := ringSystem A e with hA₀
  set σ' : Fin L.numComponents → ℝ × ℂ → N :=
    extend A.ring (fun t => σ (e.symm t)) fun _ _ => ψ (toSphereThree 0) with hσ'
  have hσt : ∀ t, σ' (A.ring t) = σ (e.symm t) := fun t => A.injective_ring.extend_apply _ _ t
  set χ := A₀.cutMap ψ σ
  have hcase : ∀ q ∈ A.cutExterior,
      (∃ t x, x ∈ windowOutside ∧ ¬(x.1 ∈ A.holes t ∧ 1 ≤ |x.2|) ∧ A.archMap t x = q) ∨
        ((∀ t, q ∉ A.archMap t '' archWindow) ∧
          ¬∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q) :=
    fun q hq => A.cases_of_mem_cutExterior hq
  have hwin : ∀ {t x}, x ∈ windowOutside → χ (A.archMap t x) = A₀.windowMap ψ σ t x :=
    fun hx => ArchSystem.cutMap_archMap (A := A₀) hx.1
  have hoff : ∀ q, (∀ t, q ∉ A.archMap t '' archWindow) → χ q = ψ q := fun q h =>
    ArchSystem.cutMap_of_notMem_window A₀ h
  have hcont : ContinuousOn χ A₀.cutExterior := ArchSystem.continuousOn_cutMap g
  -- the strands off the cut are not reached, and all else is
  have himage : χ '' A.cutExterior = A.cutImage ψ σ' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, hn⟩
      · rw [hwin hx]
        unfold ArchSystem.windowMap
        split_ifs with hd
        · refine .inl ⟨A.archMap t (cutPoint x), ?_, rfl⟩
          have := ArchSystem.cutPoint_notMem_openTubes hx hh hd
          simpa only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq] using this
        · refine .inr (mem_iUnion.2 ⟨t, _, ?_, by rw [hσt]; rfl⟩)
          show ‖_ * _‖ ≤ 1
          rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [one_sixth_le_norm_cutOffset hx])]
          nlinarith [div_self_le_one ‖x.1‖, norm_nonneg x.1, one_sixth_le_norm_cutOffset hx]
      · refine .inl ⟨q, ?_, (hoff q hw).symm⟩
        simpa only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq] using hn
    · intro z hz
      obtain ⟨q, hq, rfl⟩ : z ∈ χ '' A₀.cutExterior := by
        refine cutImage_subset_image A₀ g ?_
        rcases hz with ⟨q, hq, rfl⟩ | hz
        · refine .inl ⟨q, fun h => hq ?_, rfl⟩
          obtain ⟨i, p, hp, e'⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨_, p, hp, e'⟩
        · obtain ⟨t, p, hp, e'⟩ := mem_iUnion.1 hz
          exact .inr (mem_iUnion.2 ⟨t, p, hp, by rw [← e', hσt]; rfl⟩)
      refine ⟨q, ⟨hq.1, fun ⟨⟨j, hj, p, hp, ep⟩, hm⟩ => ?_⟩, rfl⟩
      -- a point of a cut tube goes into the open tube of a strand
      obtain ⟨j', hj', p', hp', e'⟩ : ∃ j' ∉ range A.ring, ∃ p' : Circle × ℂ, ‖p'.2‖ < 1 ∧
          χ q = ψ (sphereTube A.tube j' p') := by
        by_cases hw : ∃ t, q ∈ A.archMap t '' archWindow
        · obtain ⟨t, x, hx, rfl⟩ := hw
          have hu : 1 ≤ |x.2| := not_lt.1 fun h => hm (mem_iUnion.2 ⟨t, x, ⟨hx.1, h⟩, rfl⟩)
          have hxo := ((A₀.archMap_mem_cutExterior_iff hx).1 hq).1
          have hh : x.1 ∈ A.holes t := (A.mem_strand_iff t x hx).1 ⟨j, hj, p, hp, ep⟩
          obtain ⟨j', hj', p', hp', e'⟩ :=
            (A.mem_strand_iff t (cutPoint x) (cutPoint_mem_archWindow hxo)).2
              (fst_cutPoint_of_one_le hu ▸ hh)
          have hd : 1 / 3 ≤ ‖cutOffset x‖ := by
            have h1 : (cutPlane x).1 = ‖x.1‖ := ArchModel.cut_fst hu
            have := Complex.abs_re_le_norm (cutOffset x)
            simp only [cutOffset, h1] at this ⊢
            linarith [neg_le_abs (‖x.1‖ - 1), mem_ball_zero_iff.1 (A.holes_subset t hh)]
          refine ⟨j', hj', p', hp', ?_⟩
          rw [hwin hxo]
          unfold ArchSystem.windowMap
          rw [if_pos hd, e']
          rfl
        · push Not at hw
          exact ⟨j, hj, p, hp, by rw [hoff q hw, ep]⟩
      exact strand_notMem_cutImage hA g hσt hj' hp' (e' ▸ hz)
  refine ⟨σ', χ, hσt, ⟨hcont.mono cutExterior_subset, himage, fun q hq q' hq' => ?_, ?_⟩, hoff⟩
  · exact cutMap_eq_iff A₀ g (cutExterior_subset hq) (cutExterior_subset hq')
  · intro j hj q hq b a eq hm
    rcases hcase q hq with ⟨t, x, hx, hh, rfl⟩ | ⟨hw, -⟩
    · have hu : 1 ≤ |x.2| := not_lt.1 fun h => hm (mem_iUnion.2 ⟨t, x, ⟨hx.1.1, h⟩, rfl⟩)
      obtain ⟨hz, hvert⟩ := A.mem_strandBoundary t x hx.1 j hj b a eq.symm
      obtain ⟨b', hb'⟩ := hvert (cutPlane x).2
        (ArchModel.cut_mem (mem_outside_of_mem_windowOutside hx)).2.1
      refine ⟨b', ?_⟩
      have hd : 1 / 3 ≤ ‖cutOffset x‖ := by
        have h1 : (cutPlane x).1 = ‖x.1‖ := ArchModel.cut_fst hu
        have := Complex.abs_re_le_norm (cutOffset x)
        simp only [cutOffset, h1] at this ⊢
        linarith [neg_le_abs (‖x.1‖ - 1)]
      rw [hwin hx]
      unfold ArchSystem.windowMap
      rw [if_pos hd, hb']
      exact congrArg (fun y => ψ (A.archMap t y))
        (Prod.ext (fst_cutPoint_of_one_le hu) rfl)
    · exact ⟨b, by rw [hoff q hw, eq]⟩

/-- What the cut map of the rings does not reach is in an open tube of a strand. -/
theorem exists_strand_or_mem_cutImage
    (g : (L.selectComponents (ringEmbedding A e)).toLink.IsSurgeryGluing o
      (ringSystem A e).tube ψ σ) {σ' : Fin L.numComponents → ℝ × ℂ → N}
    (hσ' : ∀ t, σ' (A.ring t) = σ (e.symm t)) (z : N) :
    z ∈ A.cutImage ψ σ' ∨ ∃ j ∉ range A.ring, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧
      ψ (sphereTube A.tube j p) = z := by
  rcases g.cover z with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · by_cases h : ∃ i, ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube i p = q
    · obtain ⟨i, ⟨b, w⟩, hw, rfl⟩ := h
      by_cases hi : i ∈ range A.ring
      · obtain ⟨t, rfl⟩ := hi
        have hw0 : w ≠ 0 := fun h0 => hq (g.tubes.mem_sphereImage_iff.2 ⟨e.symm t, b, by
          subst h0; simp [sphereTube, ringSystem]⟩)
        obtain ⟨r, a, hr, rfl⟩ := Canon.Link.IsSurgeryGluing.exists_polar hw0
        refine .inl (.inr (mem_iUnion.2 ⟨t, (a, (r : ℂ) * b), ?_, ?_⟩))
        · have : r < 1 := by simpa [abs_of_pos hr, Circle.norm_coe] using hw
          simpa [abs_of_pos hr, Circle.norm_coe] using this.le
        · rw [hσ', g.onSolidTorus_eq (e.symm t) a b hr]
          simp [sphereTube, ringSystem]
      · exact .inr ⟨i, hi, _, hw, rfl⟩
    · refine .inl (.inl ⟨q, ?_, rfl⟩)
      simpa only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq] using h
  · refine .inl (.inr (mem_iUnion.2 ⟨e i, ((tubeCover (t, 0)).1, 0), by simp, ?_⟩))
    rw [hσ', show e.symm (e i) = i from e.symm_apply_apply i]
    exact onSolidTorus_tubeCover (g.solid_periodic i) (t, 0)

end HandleCalculus.ChainMail

end
