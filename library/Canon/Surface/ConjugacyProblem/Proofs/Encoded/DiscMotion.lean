/-
Homeomorphisms supported in an embedded closed disc.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Topology.IsotopyClasses

/-!
# Motions inside a disc of a space

A closed disc of a space is cut off when the rest of the space comes up to it only at its rim.
A homeomorphism of the closed round disc that fixes the circle is then carried to a
homeomorphism of the space which moves no point off the open disc and, by the Alexander trick, is
isotopic to the identity.  So inside such a disc an embedded closed disc can be moved onto any
other one, and a crosscut onto any other one with the same end points.

## Main definitions

* `NormalSurfaces.Conjugacy.IsCutOffDisc`: an embedded closed disc which is cut off.

## Main results

* `NormalSurfaces.Conjugacy.IsCutOffDisc.exists_motion`: a map of the round disc as a motion.
* `NormalSurfaces.Conjugacy.IsCutOffDisc.isotopicThrough_one`: motions are isotopic to the identity.
* `NormalSurfaces.Conjugacy.IsCutOffDisc.exists_motion_disc`: moving a disc inside.
* `NormalSurfaces.Conjugacy.IsCutOffDisc.exists_motion_crosscut`: moving a crosscut.
-/

open Set Metric Topology Homeomorph

namespace NormalSurfaces.Conjugacy

variable {X : Type*} [TopologicalSpace X]

/-- The continuous map `δ` of the closed round disc is injective, and the closure of the rest of
the space meets its image only in the image of the circle. -/
structure IsCutOffDisc (δ : C((closedBall (0 : ℂ) 1), X)) : Prop where
  injective : Function.Injective δ
  closure_compl_inter : closure (range δ)ᶜ ∩ range δ ⊆ δ '' {z | ‖(z : ℂ)‖ = 1}

namespace IsCutOffDisc

variable [T2Space X] {δ : C((closedBall (0 : ℂ) 1), X)} (hδ : IsCutOffDisc δ)
include hδ

/-- A continuous family of maps of the disc fixing the circle, extended by the identity, is
continuous. -/
theorem continuous_extend {K : C(unitInterval × (closedBall (0 : ℂ) 1), (closedBall (0 : ℂ) 1))}
    (hK : ∀ (t : unitInterval) (z : (closedBall (0 : ℂ) 1)), ‖(z : ℂ)‖ = 1 → K (t, z) = z) :
    Continuous fun p : unitInterval × X =>
      Function.extend δ (fun z => δ (K (p.1, z))) id p.2 := by
  have hemb : IsClosedEmbedding δ := δ.continuous.isClosedEmbedding hδ.injective
  have hcov : univ ×ˢ range δ ∪ univ ×ˢ closure (range δ)ᶜ =
      (univ : Set (unitInterval × X)) := by
    refine eq_univ_of_forall fun x => ?_
    by_cases h : x.2 ∈ range δ
    exacts [Or.inl ⟨mem_univ _, h⟩, Or.inr ⟨mem_univ _, subset_closure h⟩]
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hemb.isClosed_range)
    (isClosed_univ.prod isClosed_closure)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous fun p : (univ ×ˢ range δ : Set (unitInterval × X)) =>
        ((p.1.1, hemb.isEmbedding.toHomeomorph.symm ⟨p.1.2, p.2.2⟩) :
          unitInterval × (closedBall (0 : ℂ) 1)) := by
      fun_prop
    refine (δ.continuous.comp (K.continuous.comp hmap)).congr fun p => ?_
    obtain ⟨z, hz⟩ := p.2.2
    have he : hemb.isEmbedding.toHomeomorph.symm ⟨p.1.2, p.2.2⟩ = z :=
      hemb.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext hz.symm)
    simp only [Function.comp_apply, domRestrict_apply, he]
    rw [← hz, hδ.injective.extend_apply]
  · refine continuous_snd.continuousOn.congr fun p hp => ?_
    by_cases h : p.2 ∈ range δ
    · obtain ⟨z, hz, he⟩ := hδ.closure_compl_inter ⟨hp.2, h⟩
      rw [← he, hδ.injective.extend_apply, hK p.1 z hz]
    · exact Function.extend_apply' _ _ _ h

/-- A homeomorphism of the round disc fixing the circle is, in the disc `δ`, a homeomorphism of
the space moving no point off the open disc and isotopic to the identity through such. -/
theorem exists_motion {G : Subgroup (X ≃ₜ X)}
    (hG : ∀ g : X ≃ₜ X, (∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x) → g ∈ G)
    (k : (closedBall (0 : ℂ) 1) ≃ₜ (closedBall (0 : ℂ) 1))
    (hk : ∀ z : (closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → k z = z) :
    ∃ g : X ≃ₜ X, IsotopicThrough G g 1 ∧ (∀ z, g (δ z) = δ (k z)) ∧
      ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x := by
  obtain ⟨F, hF0, hF1, hF, hFfix⟩ := exists_isotopy_of_forall_norm_eq_one k hk
  let M : C(unitInterval × X, X) := ⟨_, hδ.continuous_extend hFfix⟩
  have hM : ∀ t z, M (t, δ z) = δ (F (t, z)) := fun t z =>
    hδ.injective.extend_apply (fun w => δ (F (t, w))) id z
  have hM' : ∀ t x, x ∉ range δ → M (t, x) = x := fun t x hx =>
    Function.extend_apply' (fun w => δ (F (t, w))) id x hx
  have hfix : ∀ t x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → M (t, x) = x := fun t x hx => by
    by_cases hr : x ∈ range δ
    · obtain ⟨z, rfl⟩ := hr
      have hz : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
        (not_lt.1 fun h => hx (mem_image_of_mem δ h))
      rw [hM, hFfix t z hz]
    · exact hM' t x hr
  have hstage : ∀ t, ∃ g : X ≃ₜ X, ∀ x, g x = M (t, x) := by
    intro t
    let h := (hF t).homeomorph
    let H : C(unitInterval × (closedBall (0 : ℂ) 1), (closedBall (0 : ℂ) 1)) :=
      ⟨fun p => h.symm p.2, by fun_prop⟩
    have hsfix : ∀ (s : unitInterval) (z : (closedBall (0 : ℂ) 1)), ‖(z : ℂ)‖ = 1 →
        H (s, z) = z := fun _ z hz =>
      h.symm_apply_eq.2 (hFfix t z hz).symm
    let N : C(unitInterval × X, X) := ⟨_, hδ.continuous_extend hsfix⟩
    have hNr : ∀ z, N (t, δ z) = δ (h.symm z) := fun z =>
      hδ.injective.extend_apply (fun w => δ (h.symm w)) id z
    have hNo : ∀ x, x ∉ range δ → N (t, x) = x := fun x hx =>
      Function.extend_apply' (fun w => δ (h.symm w)) id x hx
    refine ⟨⟨⟨fun x => M (t, x), fun x => N (t, x), fun x => ?_, fun x => ?_⟩,
      by fun_prop, by fun_prop⟩, fun x => rfl⟩ <;> dsimp only
    · by_cases hx : x ∈ range δ
      · obtain ⟨z, rfl⟩ := hx
        rw [hM, hNr]
        exact congrArg δ (h.symm_apply_apply z)
      · rw [hM' _ _ hx, hNo x hx]
    · by_cases hx : x ∈ range δ
      · obtain ⟨z, rfl⟩ := hx
        rw [hNr, hM]
        exact congrArg δ (h.apply_symm_apply z)
      · rw [hNo x hx, hM' _ _ hx]
  obtain ⟨g, hg⟩ := hstage 1
  refine ⟨g, (isotopicThrough_iff.2 ⟨M, fun x => ?_, fun x => (hg x).symm, fun t => ?_⟩).symm,
    fun z => by rw [hg, hM, hF1], fun x hx => (hg x).trans (hfix 1 x hx)⟩
  · by_cases hx : x ∈ range δ
    · obtain ⟨z, rfl⟩ := hx
      rw [hM, hF0]
      rfl
    · rw [hM' _ _ hx]
      rfl
  · obtain ⟨g', hg'⟩ := hstage t
    exact ⟨g', hG g' fun x hx => (hg' x).trans (hfix t x hx), hg'⟩

/-- A homeomorphism that moves no point off the open disc is isotopic to the identity through such
homeomorphisms. -/
theorem isotopicThrough_one {G : Subgroup (X ≃ₜ X)}
    (hG : ∀ g : X ≃ₜ X, (∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x) → g ∈ G) {g : X ≃ₜ X}
    (hg : ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x) : IsotopicThrough G g 1 := by
  have hg' : ∀ x, x ∉ range δ → g x = x := fun x hx => hg x fun h => hx (image_subset_range _ _ h)
  have hr : ∀ x, x ∈ range δ ↔ g x ∈ range δ := fun x =>
    ⟨fun hx => by_contra fun h => h (by rwa [g.injective (hg' _ h)]),
      fun h => by_contra fun hx => hx (by rwa [hg' x hx] at h)⟩
  let e := (δ.continuous.isClosedEmbedding hδ.injective).isEmbedding.toHomeomorph
  let k : (closedBall (0 : ℂ) 1) ≃ₜ (closedBall (0 : ℂ) 1) :=
    e.trans ((g.subtype hr).trans e.symm)
  have hk : ∀ z, δ (k z) = g (δ z) := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨g', h, hgz, hfix⟩ := hδ.exists_motion hG k fun z hz => hδ.injective (by
    rw [hk, hg]
    rintro ⟨w, hw, he⟩
    exact hz.not_lt (hδ.injective he ▸ hw))
  have : g' = g := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range δ
    · obtain ⟨z, rfl⟩ := hx
      rw [hgz, hk]
    · rw [hg' x hx, hfix x fun h => hx (image_subset_range _ _ h)]
  exact this ▸ h

/-- A homeomorphism of the plane fixed off the open round disc, as a motion inside `δ`. -/
theorem exists_motion_of_plane (Ψ : ℂ ≃ₜ ℂ) (hΨ : ∀ z, 1 ≤ ‖z‖ → Ψ z = z) :
    ∃ g : X ≃ₜ X, IsotopicThrough ⊤ g 1 ∧
      (∀ z w : (closedBall (0 : ℂ) 1), Ψ z = w → g (δ z) = δ w) ∧
      ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x := by
  have hmem : ∀ z, z ∈ (closedBall (0 : ℂ) 1) ↔ Ψ z ∈ (closedBall (0 : ℂ) 1) := fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩ <;> by_contra hc
    · have h1 : 1 < ‖Ψ z‖ := not_le.1 fun h => hc (mem_closedBall_zero_iff.2 h)
      rw [Ψ.injective (hΨ (Ψ z) h1.le)] at hc
      exact hc hz
    · have h1 : 1 < ‖z‖ := not_le.1 fun h => hc (mem_closedBall_zero_iff.2 h)
      rw [hΨ z h1.le] at hz
      exact hc hz
  obtain ⟨g, hg, hgz, hfix⟩ := hδ.exists_motion (G := ⊤) (fun _ _ => Subgroup.mem_top _)
    (Ψ.subtype hmem) fun z hz =>
    Subtype.ext (hΨ z hz.ge)
  exact ⟨g, hg, fun z w h => (hgz z).trans (congrArg δ (Subtype.ext h)), hfix⟩

/-- Two closed discs in the open disc of `δ` are carried onto one another by a motion inside
`δ`. -/
theorem exists_motion_disc {α β : (closedBall (0 : ℂ) 1) → (closedBall (0 : ℂ) 1)}
    (hαc : Continuous α) (hαi : Function.Injective α)
    (hαb : ∀ z, ‖(α z : ℂ)‖ < 1) (hβc : Continuous β) (hβi : Function.Injective β)
    (hβb : ∀ z, ‖(β z : ℂ)‖ < 1) :
    ∃ g : X ≃ₜ X, IsotopicThrough ⊤ g 1 ∧ g '' (δ '' range α) = δ '' range β ∧
      ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x := by
  have key : ∀ γ : (closedBall (0 : ℂ) 1) → (closedBall (0 : ℂ) 1), Continuous γ →
      Function.Injective γ → (∀ z, ‖(γ z : ℂ)‖ < 1) →
      ∃ Ψ : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → Ψ z = z) ∧
        Ψ '' (Subtype.val '' range γ) = closedBall 0 (1 / 2) := by
    intro γ hc hi hb
    let γ' : ℂ → ℂ := Function.extend Subtype.val (fun z => (γ z : ℂ)) fun _ => 0
    have hγ' : ∀ (z : ℂ) (h : z ∈ (closedBall (0 : ℂ) 1)), γ' z = γ ⟨z, h⟩ := fun z h =>
      Subtype.val_injective.extend_apply (fun u => (γ u : ℂ)) _ ⟨z, h⟩
    have hc' : ContinuousOn γ' (closedBall (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hc).congr fun z => (hγ' z z.2).symm
    obtain ⟨Ψ, hΨ, hball⟩ := Jordan.exists_homeomorph_image_ball (r := 1 / 2) (R := 1)
      (by norm_num) (by norm_num) hc'
      (fun z hz w hw h => by
        rw [hγ' w hw, hγ' z hz] at h
        exact congrArg Subtype.val (hi (Subtype.ext h)))
      (fun z hz => by rw [hγ' z hz, mem_ball_zero_iff]; exact hb _)
    refine ⟨Ψ, hΨ, ?_⟩
    have himg : Subtype.val '' range γ = γ' '' (closedBall (0 : ℂ) 1) := by
      ext w
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, z.2, hγ' z z.2⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, mem_range_self ⟨z, hz⟩, (hγ' z hz).symm⟩
    rw [← closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0), ← hball, himg,
      ← Ψ.image_closure, ← closure_ball (0 : ℂ) one_ne_zero]
    congr 1
    refine subset_antisymm (ContinuousOn.image_closure ?_) (closure_minimal (image_mono
      subset_closure) ?_)
    · rwa [closure_ball (0 : ℂ) one_ne_zero]
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact ((isCompact_closedBall 0 1).image_of_continuousOn hc').isClosed
  obtain ⟨Ψa, hΨa, hA⟩ := key α hαc hαi hαb
  obtain ⟨Ψb, hΨb, hB⟩ := key β hβc hβi hβb
  obtain ⟨g, hg, hgz, hfix⟩ := hδ.exists_motion_of_plane (Ψa.trans Ψb.symm) fun z hz => by
    rw [Homeomorph.trans_apply, hΨa z hz]
    exact Ψb.symm_apply_eq.2 (hΨb z hz).symm
  have himg : (Ψa.trans Ψb.symm) '' (Subtype.val '' range α) = Subtype.val '' range β := by
    rw [show ⇑(Ψa.trans Ψb.symm) = Ψb.symm ∘ Ψa from rfl, image_comp, hA, ← hB]
    exact Ψb.toEquiv.symm_image_image _
  refine ⟨g, hg, subset_antisymm ?_ ?_, hfix⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := himg ▸ mem_image_of_mem (Ψa.trans Ψb.symm) (mem_image_of_mem
      Subtype.val hu)
    exact ⟨v, hv, (hgz u v hv'.symm).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := himg.symm ▸ mem_image_of_mem Subtype.val hv
    exact ⟨δ u, mem_image_of_mem δ hu, hgz u v hu'⟩

/-- Two crosscuts of `δ` with the same end points on its rim are carried onto one another by a
motion inside `δ`. -/
theorem exists_motion_crosscut {A B : Set (closedBall (0 : ℂ) 1)} {p q : (closedBall (0 : ℂ) 1)}
    (hp : ‖(p : ℂ)‖ = 1)
    (hq : ‖(q : ℂ)‖ = 1) (hA : Jordan.IsArc A p q) (hAi : ∀ z ∈ A, ‖(z : ℂ)‖ = 1 → z = p ∨ z = q)
    (hB : Jordan.IsArc B p q) (hBi : ∀ z ∈ B, ‖(z : ℂ)‖ = 1 → z = p ∨ z = q) :
    ∃ g : X ≃ₜ X, IsotopicThrough ⊤ g 1 ∧ g '' (δ '' A) = δ '' B ∧
      ∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x := by
  have hJ := Jordan.isJordanCurve_sphere (r := 1) one_pos
  have hpq : (p : ℂ) ≠ q := fun h => hA.ne (Subtype.ext h)
  obtain ⟨J₁, J₂, h₁, h₂, hu, hi⟩ := hJ.exists_arcs (mem_sphere_zero_iff_norm.2 hp)
    (mem_sphere_zero_iff_norm.2 hq) hpq
  have hcut : ∀ L : Set (closedBall (0 : ℂ) 1), Jordan.IsArc L p q →
      (∀ z ∈ L, ‖(z : ℂ)‖ = 1 → z = p ∨ z = q) →
      Jordan.IsCut (sphere (0 : ℂ) 1) J₁ J₂ (Subtype.val '' L) p q := by
    intro L hL hLi
    refine ⟨hJ, h₁, h₂, hu, hi, ?_, ?_⟩
    · obtain ⟨γ, hγ, hγi, himg, h0, h1⟩ := hL
      exact ⟨fun t => (γ t : ℂ), continuous_subtype_val.comp_continuousOn hγ,
        fun s hs t ht h => hγi hs ht (Subtype.ext h), by rw [← himg, image_image],
        congrArg Subtype.val h0, congrArg Subtype.val h1⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
      · exact Or.inl (by rw [Jordan.inside_sphere one_pos]; simpa using h)
      · exact Or.inr ((hLi z hz h).imp (congrArg Subtype.val) (congrArg Subtype.val))
  obtain ⟨Ψ, hΨ, himg⟩ := (hcut A hA hAi).exists_homeomorph_fix (hcut B hB hBi)
  obtain ⟨g, hg, hgz, hfix⟩ := hδ.exists_motion_of_plane Ψ fun z hz => hΨ z fun h => by
    rw [Jordan.inside_sphere one_pos, mem_ball_zero_iff] at h
    linarith
  refine ⟨g, hg, subset_antisymm ?_ ?_, hfix⟩
  · rintro _ ⟨_, ⟨u, hu', rfl⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := himg ▸ mem_image_of_mem Ψ (mem_image_of_mem Subtype.val hu')
    exact ⟨v, hv, (hgz u v hv'.symm).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨u, hu', rfl⟩, hu''⟩ := himg.symm ▸ mem_image_of_mem Subtype.val hv
    exact ⟨δ u, mem_image_of_mem δ hu', hgz u v hu''⟩

end IsCutOffDisc

end NormalSurfaces.Conjugacy
