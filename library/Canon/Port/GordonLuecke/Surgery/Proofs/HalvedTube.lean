/-
Dehn surgery along a closed tube, read as surgery along a tube with an open collar.
-/
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph
import Canon.Lemmas.Port.Notions.Manifold.DehnFilling
import Canon.Lemmas.Port.Manifold.Surgery.FillingGluing

/-!
# Dehn surgery along half a tube

`Manifold3.IsDehnSurgeryAlong` allows any embedding `ν` of the solid torus that carries the open
solid torus onto an open set.  At half its thickness such an embedding extends to an open
embedding of `S¹ × ℂ`, has the same core, and the surgery along it with the same slope gives the
same space.

## Main results

* `Port.exists_ball_homeomorph_half`: the plane is the open disc, by a map halving the closed disc.
* `Port.isTube_comp_solidTorusShrink`: the halved embedding extends to an open embedding.
* `Port.tubeCore_comp_solidTorusShrink`: halving keeps the core.
* `Port.isDehnSurgery_comp_solidTorusShrink`: the surgery along the halved embedding.
-/

open Set Metric Topology

noncomputable section

namespace Port

/-- The plane is mapped homeomorphically onto the open unit disc by a map that halves the closed
unit disc. -/
theorem exists_ball_homeomorph_half :
    ∃ e : ℂ ≃ₜ ball (0 : ℂ) 1, ∀ w : ℂ, ‖w‖ ≤ 1 → (e w : ℂ) = w / 2 := by
  have hpos : ∀ w : ℂ, (0 : ℝ) < 1 + max 1 ‖w‖ := fun w => by
    linarith [le_max_left (1 : ℝ) ‖w‖]
  have hnorm : ∀ w : ℂ, ‖(1 + max 1 ‖w‖)⁻¹ • w‖ = ‖w‖ / (1 + max 1 ‖w‖) := fun w => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos w).le, inv_mul_eq_div]
  have hlt : ∀ y : ball (0 : ℂ) 1, ‖(y : ℂ)‖ < 1 := fun y => mem_ball_zero_iff.1 y.2
  refine ⟨{ toFun := fun w => ⟨(1 + max 1 ‖w‖)⁻¹ • w, ?_⟩
            invFun := fun y => max 2 (1 - ‖(y : ℂ)‖)⁻¹ • (y : ℂ)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, ?_⟩
  · rw [mem_ball_zero_iff, hnorm, div_lt_one (hpos w)]
    linarith [le_max_right (1 : ℝ) ‖w‖]
  · intro w
    simp only [hnorm, smul_smul]
    have h := hpos w
    rcases le_total ‖w‖ 1 with hw | hw
    · rw [max_eq_left hw, max_eq_left]
      · norm_num
      · rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
    · rw [max_eq_right hw] at h ⊢
      rw [max_eq_right]
      · rw [one_sub_div h.ne', add_sub_cancel_right, inv_div, div_one, mul_inv_cancel₀ h.ne',
          one_smul]
      · rw [one_sub_div h.ne', add_sub_cancel_right, inv_div, div_one]
        linarith
  · intro y
    apply Subtype.ext
    have h := hlt y
    have h1 : 0 < 1 - ‖(y : ℂ)‖ := by linarith
    have hn : ‖max 2 (1 - ‖(y : ℂ)‖)⁻¹ • (y : ℂ)‖ = max 2 (1 - ‖(y : ℂ)‖)⁻¹ * ‖(y : ℂ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans two_pos.le (le_max_left _ _))]
    simp only [hn, smul_smul]
    rcases le_total ‖(y : ℂ)‖ (1 / 2) with hy | hy
    · have h2 : (1 - ‖(y : ℂ)‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1 two_pos]
        linarith
      rw [max_eq_left h2, max_eq_left (by linarith)]
      norm_num
    · have h2 : 2 ≤ (1 - ‖(y : ℂ)‖)⁻¹ := by
        rw [le_inv_comm₀ two_pos h1]
        linarith
      rw [max_eq_right h2, max_eq_right (by rw [le_inv_mul_iff₀ h1]; linarith)]
      have h3 : (1 + (1 - ‖(y : ℂ)‖)⁻¹ * ‖(y : ℂ)‖)⁻¹ * (1 - ‖(y : ℂ)‖)⁻¹ = 1 := by
        rw [← mul_inv, inv_eq_one]
        field_simp
        ring
      rw [h3, one_smul]
  · exact (((continuous_const.add (continuous_const.max continuous_norm)).inv₀
      fun w => (hpos w).ne').smul continuous_id).subtype_mk _
  · exact (continuous_const.max ((continuous_const.sub continuous_subtype_val.norm).inv₀
      fun y => (sub_pos.2 (hlt y)).ne')).smul continuous_subtype_val
  · intro w hw
    change (1 + max 1 ‖w‖)⁻¹ • w = w / 2
    rw [max_eq_left hw, Complex.real_smul]
    push_cast
    ring

variable {X : Type*} [TopologicalSpace X]

/-- An embedding of the solid torus that maps the open solid torus onto an open set extends, at
half its thickness, to an open embedding of `S¹ × ℂ`. -/
theorem isTube_comp_solidTorusShrink {ν : Circle × closedBall (0 : ℂ) 1 → X}
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    IsTube (ν ∘ Manifold3.solidTorusShrink) := by
  obtain ⟨e, he⟩ := exists_ball_homeomorph_half
  let g : Circle × ball (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
    Prod.map id (Set.inclusion ball_subset_closedBall)
  have hg : IsEmbedding g := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
  have hr : range (ν ∘ g) = ν '' {x | ‖(x.2 : ℂ)‖ < 1} := by
    rw [range_comp]
    congr 1
    ext x
    exact ⟨fun ⟨p, hp⟩ => hp ▸ mem_ball_zero_iff.1 p.2.2,
      fun hx => ⟨(x.1, ⟨x.2, mem_ball_zero_iff.2 hx⟩), rfl⟩⟩
  refine ⟨fun p => ν (g (p.1, e p.2)), (IsOpenEmbedding.mk (hν.comp hg) (hr ▸ hopen)).comp
    ((Homeomorph.refl Circle).prodCongr e).isOpenEmbedding, fun p => ?_⟩
  refine congrArg ν (Prod.ext rfl (Subtype.ext ?_))
  exact (he _ (mem_closedBall_zero_iff.1 p.2.2)).symm

omit [TopologicalSpace X] in
/-- Halving the thickness of an embedded solid torus keeps its core. -/
theorem tubeCore_comp_solidTorusShrink {K : Set X} {ν : Circle × closedBall (0 : ℂ) 1 → X}
    (hK : ν '' {p | (p.2 : ℂ) = 0} = K) :
    tubeCore (ν ∘ Manifold3.solidTorusShrink) = K := by
  have h : range SolidTorus.core = {p : SolidTorus | (p.2 : ℂ) = 0} := by
    ext p
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (Subtype.ext hp.symm)⟩⟩
  rw [tubeCore, range_comp, h, image_comp, Manifold3.image_solidTorusShrink_core, hK]

/-- If a space homeomorphic to `N` is the result of Dehn surgery along an embedded solid torus
with slope `p μ + q λ`, then `N` is the result of surgery with the same slope along the solid
torus of half the thickness. -/
theorem isDehnSurgery_comp_solidTorusShrink [T2Space X] {W N : Type*} [TopologicalSpace W]
    [TopologicalSpace N] {ν : Circle × closedBall (0 : ℂ) 1 → X} {p q : ℤ}
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W) (hpq : IsCoprime p q) (e : W ≃ₜ N) :
    IsDehnSurgery (ν ∘ Manifold3.solidTorusShrink) (Slope.ofCoprime p q hpq) N := by
  obtain ⟨hν, hopen, -, c, hc, hfill⟩ := hW
  obtain ⟨j, g₁, hg₁⟩ := hfill.exists_gluing
  obtain ⟨g, rfl⟩ : ∃ g, g₁ = fun _ => g :=
    ⟨g₁ 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  set τ := ν ∘ Manifold3.solidTorusShrink with hτdef
  have hτ : IsTube τ := isTube_comp_solidTorusShrink hν hopen
  have hA : knotExterior τ = (τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ :=
    congrArg compl (iUnion_const _)
  let ε : knotExterior τ ≃ₜ ↥(τ '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := Homeomorph.setCongr hA
  let bt := hτ.isTubeFamily.boundaryTorus ()
  obtain ⟨j', hj⟩ := hg₁.exists_shrink hν hopen (fun u => Circle.norm_coe (u ^ p)) hc
    (c' := fun u => ε (bt (torusCurve p q u))) fun _ => rfl
  obtain ⟨hjc, hgc, -, hcov, hint, hbd, hmer⟩ := hj
  have hbt : IsEmbedding bt :=
    IsEmbedding.of_comp ((hτ.isEmbedding.continuous.comp
      SolidTorus.continuous_boundaryMap).subtype_mk _) continuous_subtype_val
      (hτ.isEmbedding.comp (SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).isEmbedding)
  set σ := Homeomorph.prodComm Circle ClosedDisc with hσdef
  set J := e ∘ j' ∘ ε with hJdef
  set G := e ∘ g ∘ Manifold3.solidTorusHalf with hGdef
  have hJ : IsClosedEmbedding J := e.isClosedEmbedding.comp (hjc.comp ε.isClosedEmbedding)
  have hT : ε '' range bt = Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}) := by
    rw [← range_comp]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, Circle.norm_coe t.2, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, hy⟩
      exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), Subtype.ext hy⟩
  have hJT : J '' range bt = e '' (j' '' (Subtype.val ⁻¹' (τ '' {x | ‖(x.2 : ℂ)‖ = 1}))) := by
    rw [hJdef, image_comp, image_comp, hT]
  have hJr : range J = e '' range j' := by
    rw [hJdef, range_comp e, ε.surjective.range_comp]
  have hGr : range (G ∘ σ) = e '' range (g ∘ Manifold3.solidTorusHalf) := by
    rw [σ.surjective.range_comp, hGdef, range_comp e]
  have hσ : σ '' SolidTorus.boundary = {x | ‖(x.1 : ℂ)‖ = 1} := by
    ext ⟨w, z⟩
    constructor
    · rintro ⟨-, ⟨t, rfl⟩, h⟩
      rw [← h]
      exact Circle.norm_coe t.2
    · intro hw
      exact ⟨(z, w), ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩), rfl⟩, rfl⟩
  have hb : (G ∘ σ) '' SolidTorus.boundary = J '' range bt := by
    rw [image_comp, hσ, hGdef, image_comp e, hJT]
    exact congrArg _ (hbd 0)
  refine ⟨hτ.isTubeFamily, J, fun _ => G ∘ σ,
    { isEmbedding := fun _ => hbt
      isClosedEmbedding := hJ
      isClosedEmbedding_solidTorus := fun _ =>
        (e.isClosedEmbedding.comp (hgc 0)).comp σ.isClosedEmbedding
      disjoint := fun i l hil => absurd (Subsingleton.elim i l) hil
      union_eq_univ := ?_
      inter_eq := fun _ => ?_
      image_torus := fun _ => hb.symm
      meridian_slope := fun _ => ?_ }⟩
  · simp only [iUnion_const] at hcov ⊢
    rw [hJr, hGr, ← image_union, hcov, image_univ, e.surjective.range_eq]
  · rw [hb, hJT, hJr, hGr, ← image_inter e.injective]
    exact congrArg _ (hint 0)
  · convert Slope.ofCoprime_isRepresentedBy hpq rfl using 1
    ext t
    constructor
    · rintro ⟨⟨a, u⟩, htm, hu⟩
      obtain rfl : a = 1 := htm
      exact ⟨u, hbt.injective (hJ.injective ((congrArg e (hmer 0 u)).symm.trans hu))⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(1, u), rfl, congrArg e (hmer 0 u)⟩

end Port
