import Canon.Other.Proofs.Lemmas.Skein.FramingParity.LiftedLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Directions of the components of a link in space

Signs of the components of a link give a field of velocities on it. A curve inside the link has a
sign against this field, constant on intervals. A link that is the same outside a closed set and
consists of regular arcs near it has exactly one choice of signs that agrees with the field outside
and with given signs on the arcs, as long as these agree with each other.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein.WritheForm

open FrameParity

variable (L : FramedLink (𝓡 3) E3) (σ : Fin L.numComponents → ℤˣ)

/-- The velocity at a point of a link for the signs `σ`, and zero off the link. -/
def velocityField (p : E3) : E3 :=
  open Classical in
  if h : ∃ q : Fin L.numComponents × ℝ, L.curve q.1 q.2 = p then
    ((σ h.choose.1 : ℤ) : ℝ) • tangent L h.choose.1 h.choose.2
  else 0

variable {L σ}

lemma velocityField_curve (i : Fin L.numComponents) (t : ℝ) :
    velocityField L σ (L.curve i t) = ((σ i : ℤ) : ℝ) • tangent L i t := by
  have h : ∃ q : Fin L.numComponents × ℝ, L.curve q.1 q.2 = L.curve i t := ⟨(i, t), rfl⟩
  rw [velocityField, dif_pos h]
  have hq := h.choose_spec
  generalize h.choose = q at hq ⊢
  obtain ⟨i', t'⟩ := q
  obtain ⟨rfl, k, rfl⟩ := L.isFramedLinkBand.injective i' i t' t hq
  simpa using congrArg (((σ i' : ℤ) : ℝ) • ·) ((periodic_tangent L i').int_mul k t').symm

lemma exists_curve_eq {p : E3} (hp : p ∈ L.image) : ∃ i t, L.curve i t = p :=
  FramedLink.mem_image.1 hp

lemma tangent_ne_zero (i : Fin L.numComponents) (t : ℝ) : tangent L i t ≠ 0 := by
  simpa using (independent_framing L i t).ne_zero 1

lemma curveVelocity_ne_zero_of_deriv {c : ℝ → E3} {t : ℝ} (h : deriv c t ≠ 0) :
    curveVelocity (𝓡 3) c t ≠ 0 := by
  intro h0
  rw [← curveVelocity_eq_deriv] at h
  exact h h0

/-- A regular curve in a link through a given point of a component is near it that component after
a change of parameter. -/
lemma exists_reparam_through {c : ℝ → E3} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t)
    (hv : deriv c t ≠ 0) (h : ∀ᶠ x in 𝓝 t, c x ∈ L.image) {i : Fin L.numComponents} {s : ℝ}
    (hs : L.curve i s = c t) :
    ∃ u : ℝ → ℝ, u t = s ∧ ContDiffAt ℝ ∞ u t ∧ deriv u t ≠ 0 ∧
      (∀ᶠ x in 𝓝 t, L.curve i (u x) = c x) ∧ deriv c t = deriv u t • tangent L i s := by
  obtain ⟨j, u, hu, hu0, he⟩ := L.exists_local_reparam (c := c) (t := t)
    (contMDiffAt_iff_contDiffAt.2 hc) (curveVelocity_ne_zero_of_deriv hv) h
  obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j s (u t) (hs.trans he.self_of_nhds.symm)
  have he' : ∀ᶠ x in 𝓝 t, L.curve i (u x - k) = c x := he.mono fun x hx =>
    (show L.curve i (u x - k) = L.curve i (u x) by
      simpa using (L.periodic_curve i).sub_int_mul_eq k (x := u x)).trans hx
  have hu' : DifferentiableAt ℝ u t := hu.differentiableAt (by simp)
  refine ⟨fun x => u x - k, by simp [hk], hu.sub contDiffAt_const, by simpa using hu0, he', ?_⟩
  have hd := (((contDiff_curve L i).differentiable (by simp) (u t - k)).hasDerivAt.scomp t
    (hu'.hasDerivAt.sub_const (k : ℝ)))
  have he'' : c =ᶠ[𝓝 t] L.curve i ∘ fun x => u x - k := he'.mono fun x hx => hx.symm
  rw [he''.deriv_eq, hd.deriv, deriv_sub_const, show s = u t - k by rw [hk]; ring]
  rfl

/-- A regular curve in a link has velocity a non-zero multiple of the field of velocities. -/
lemma inner_velocityField_ne_zero {c : ℝ → E3} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t)
    (hv : deriv c t ≠ 0) (h : ∀ᶠ x in 𝓝 t, c x ∈ L.image) :
    ⟪deriv c t, velocityField L σ (c t)⟫ ≠ 0 := by
  obtain ⟨i, s, hs⟩ : ∃ i s, L.curve i s = c t := exists_curve_eq h.self_of_nhds
  obtain ⟨u, -, -, hu0, -, hd⟩ := exists_reparam_through hc hv h hs
  rw [hd, ← hs, velocityField_curve, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  refine mul_ne_zero hu0 (mul_ne_zero ?_ (pow_ne_zero 2 (norm_ne_zero_iff.2 (tangent_ne_zero i s))))
  exact_mod_cast (σ i).ne_zero

/-- The field of velocities is continuous along a curve in the link. -/
lemma continuousAt_velocityField_comp {c : ℝ → E3} {t : ℝ} (hc : ContDiffAt ℝ ∞ c t)
    (hv : deriv c t ≠ 0) (h : ∀ᶠ x in 𝓝 t, c x ∈ L.image) :
    ContinuousAt (fun x => velocityField L σ (c x)) t := by
  obtain ⟨i, s, hs⟩ : ∃ i s, L.curve i s = c t := exists_curve_eq h.self_of_nhds
  obtain ⟨u, -, hu, -, he, -⟩ := exists_reparam_through hc hv h hs
  refine ((((contDiff_tangent L i).continuous.continuousAt (x := u t)).comp hu.continuousAt)
    |>.const_smul ((σ i : ℤ) : ℝ)).congr_of_eventuallyEq (he.mono fun x hx => ?_)
  simp only [← hx, velocityField_curve, Pi.smul_apply, Function.comp_apply]

/-- Along an interval in the link a curve keeps its sign against the field of velocities. -/
lemma inner_velocityField_pos_of_mem {c : ℝ → E3} {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : IsPreconnected J) (hc : ContDiff ℝ ∞ c) (hv : ∀ x ∈ J, deriv c x ≠ 0)
    (hmem : ∀ x ∈ J, c x ∈ L.image) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) {e : ℝ}
    (h : 0 < e * ⟪deriv c x, velocityField L σ (c x)⟫) :
    0 < e * ⟪deriv c y, velocityField L σ (c y)⟫ := by
  have hne : ∀ z ∈ J, e * ⟪deriv c z, velocityField L σ (c z)⟫ ≠ 0 := fun z hz =>
    mul_ne_zero (fun he => by simp [he] at h) (inner_velocityField_ne_zero hc.contDiffAt (hv z hz)
      (eventually_of_mem (hJ.mem_nhds hz) hmem))
  have hcont : ContinuousOn (fun z => e * ⟪deriv c z, velocityField L σ (c z)⟫) J := fun z hz =>
    (continuousAt_const.mul ((((contDiff_infty_iff_deriv.1 hc).2).continuous.continuousAt).inner
      (continuousAt_velocityField_comp hc.contDiffAt (hv z hz)
        (eventually_of_mem (hJ.mem_nhds hz) hmem)))).continuousWithinAt
  by_contra hle
  obtain ⟨z, hz, h0⟩ := hJ'.intermediate_value hy hx hcont ⟨not_lt.1 hle, h.le⟩
  exact hne z hz h0

/-- A link that is the link `L` outside `C` and consists of two kinds of arcs near `C`, with
signs on them that agree with `L` outside `C`, has exactly one choice of signs agreeing with
both. -/
theorem existsUnique_signs {N : FramedLink (𝓡 3) E3} {C U : Set E3} (hC : IsClosed C)
    (hCU : C ⊆ U) {J : Set ℝ} (hJ : IsOpen J) {κ : Type*} {c : κ → ℝ → E3}
    (hc : ∀ k, ContDiff ℝ ∞ (c k)) (hv : ∀ k, ∀ x ∈ J, deriv (c k) x ≠ 0)
    (hinj : ∀ k k', ∀ x ∈ J, ∀ y ∈ J, c k x = c k' y → k = k' ∧ x = y)
    (hmem : ∀ k, ∀ x ∈ J, c k x ∈ N.image)
    (hcover : ∀ p ∈ N.image, p ∈ U → ∃ k, ∃ x ∈ J, c k x = p)
    (hout : ∀ p ∈ N.image, p ∉ C → p ∈ L.image) (e : κ → ℤˣ)
    (hov : ∀ k, ∀ x ∈ J, c k x ∉ C →
      0 < ((e k : ℤ) : ℝ) * ⟪deriv (c k) x, velocityField L σ (c k x)⟫) :
    ∃! τ : Fin N.numComponents → ℤˣ,
      (∀ p ∈ N.image, p ∉ C → 0 < ⟪velocityField L σ p, velocityField N τ p⟫) ∧
        ∀ k, ∀ x ∈ J, 0 < ((e k : ℤ) : ℝ) * ⟪deriv (c k) x, velocityField N τ (c k x)⟫ := by
  have hmem' : ∀ k, ∀ x ∈ J, ∀ᶠ y in 𝓝 x, c k y ∈ N.image := fun k x hx =>
    eventually_of_mem (hJ.mem_nhds hx) (hmem k)
  have hev : ∀ j s, N.curve j s ∉ C → ∀ᶠ y in 𝓝 s, N.curve j y ∈ L.image := fun j s hs =>
    ((N.continuous_curve j).continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds hs)).mono
      fun y hy => hout _ (FramedLink.mem_image.2 ⟨j, y, rfl⟩) hy
  -- the sign wanted at a parameter of a component
  let Q : Fin N.numComponents → ℝ → ℤˣ → Prop := fun j s a =>
    (N.curve j s ∉ C ∧ 0 < ((a : ℤ) : ℝ) * ⟪velocityField L σ (N.curve j s), tangent N j s⟫) ∨
    ∃ k, ∃ x ∈ J, c k x = N.curve j s ∧
      0 < ((a : ℤ) : ℝ) * ((e k : ℤ) : ℝ) * ⟪deriv (c k) x, tangent N j s⟫
  have hsgn : ∀ r : ℝ, r ≠ 0 → ∃ a : ℤˣ, 0 < ((a : ℤ) : ℝ) * r := fun r hr => by
    rcases lt_or_gt_of_ne hr with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  have huniq : ∀ (a b : ℤˣ) (r : ℝ), 0 < ((a : ℤ) : ℝ) * r → 0 < ((b : ℤ) : ℝ) * r → a = b :=
    fun a b r ha hb => by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;>
        first
          | rfl
          | (exfalso; simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at ha hb
             linarith)
  have hpar : ∀ k, ∀ x ∈ J, ∀ j s, c k x = N.curve j s → ∃ r : ℝ, r ≠ 0 ∧
      deriv (c k) x = r • tangent N j s := fun k x hx j s he => by
    obtain ⟨u, -, -, hu0, -, hd⟩ :=
      exists_reparam_through (hc k).contDiffAt (hv k x hx) (hmem' k x hx) he.symm
    exact ⟨_, hu0, hd⟩
  have hex : ∀ j s, ∃ a, Q j s a := fun j s => by
    by_cases hs : N.curve j s ∈ C
    · obtain ⟨k, x, hx, he⟩ := hcover _ (FramedLink.mem_image.2 ⟨j, s, rfl⟩) (hCU hs)
      obtain ⟨r, hr, hd⟩ := hpar k x hx j s he
      obtain ⟨a, ha⟩ := hsgn (((e k : ℤ) : ℝ) * ⟪deriv (c k) x, tangent N j s⟫) (by
        rw [hd, real_inner_smul_left, real_inner_self_eq_norm_sq]
        exact mul_ne_zero (by exact_mod_cast (e k).ne_zero)
          (mul_ne_zero hr (pow_ne_zero 2 (norm_ne_zero_iff.2 (tangent_ne_zero j s)))))
      exact ⟨a, .inr ⟨k, x, hx, he, by rwa [mul_assoc]⟩⟩
    · obtain ⟨a, ha⟩ := hsgn _ (inner_velocityField_ne_zero (σ := σ) (contDiff_curve N j).contDiffAt
        (tangent_ne_zero j s) (hev j s hs))
      exact ⟨a, .inl ⟨hs, by rwa [real_inner_comm]⟩⟩
  have hmix : ∀ j s (a : ℤˣ) k, ∀ x ∈ J, c k x = N.curve j s → N.curve j s ∉ C →
      (0 < ((a : ℤ) : ℝ) * ((e k : ℤ) : ℝ) * ⟪deriv (c k) x, tangent N j s⟫ ↔
        0 < ((a : ℤ) : ℝ) * ⟪velocityField L σ (N.curve j s), tangent N j s⟫) := by
    intro j s a k x hx he hs
    obtain ⟨r, hr, hd⟩ := hpar k x hx j s he
    have hov' := hov k x hx (he.symm ▸ hs)
    rw [he, hd, real_inner_smul_left] at hov'
    rw [hd, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm _ (velocityField _ _ _)]
    have hn : 0 < ‖tangent N j s‖ ^ 2 := pow_pos (norm_pos_iff.2 (tangent_ne_zero j s)) 2
    set w := ⟪tangent N j s, velocityField L σ (N.curve j s)⟫
    constructor <;> intro h
    · have : 0 < ((a : ℤ) : ℝ) * ((e k : ℤ) : ℝ) * r := by
        by_contra hle; nlinarith
      by_contra hle
      nlinarith [mul_pos this hov', sq_nonneg (((e k : ℤ) : ℝ) * r)]
    · have h2 : 0 < ((a : ℤ) : ℝ) * ((e k : ℤ) : ℝ) * r := by
        by_contra hle; nlinarith [mul_pos h hov', sq_nonneg w]
      nlinarith [mul_pos h2 hn]
  have hQu : ∀ j s a b, Q j s a → Q j s b → a = b := by
    intro j s a b ha hb
    rcases ha with ⟨hs, ha⟩ | ⟨k, x, hx, he, ha⟩ <;>
      rcases hb with ⟨hs', hb⟩ | ⟨k', x', hx', he', hb⟩
    · exact huniq _ _ _ ha hb
    · exact huniq _ _ _ ha ((hmix j s b k' x' hx' he' hs).1 hb)
    · exact huniq _ _ _ ((hmix j s a k x hx he hs').1 ha) hb
    · obtain ⟨rfl, rfl⟩ := hinj k k' x hx x' hx' (he.trans he'.symm)
      exact huniq _ _ _ (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
  have hopen : ∀ j s a, Q j s a → ∀ᶠ s' in 𝓝 s, Q j s' a := by
    rintro j s a (⟨hs, ha⟩ | ⟨k, x, hx, he, ha⟩)
    · have hc' : ContinuousAt (fun s' => ((a : ℤ) : ℝ) *
          ⟪velocityField L σ (N.curve j s'), tangent N j s'⟫) s :=
        continuousAt_const.mul ((continuousAt_velocityField_comp (contDiff_curve N j).contDiffAt
          (tangent_ne_zero j s) (hev j s hs)).inner (contDiff_tangent N j).continuous.continuousAt)
      filter_upwards [continuousAt_const.eventually_lt hc' ha,
        (N.continuous_curve j).continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds hs)]
        with s' h1 h2 using .inl ⟨h2, h1⟩
    · obtain ⟨u, hus, hu, hu0, heq, -⟩ :=
        exists_reparam_through (hc k).contDiffAt (hv k x hx) (hmem' k x hx) he.symm
      have hmap : map u (𝓝 x) = 𝓝 s := hus ▸
        HasStrictDerivAt.map_nhds_eq (hu.hasStrictDerivAt (by simp)) hu0
      rw [← hmap, eventually_map]
      have hc' : ContinuousAt (fun y => ((a : ℤ) : ℝ) * ((e k : ℤ) : ℝ) *
          ⟪deriv (c k) y, tangent N j (u y)⟫) x :=
        continuousAt_const.mul
          (((contDiff_infty_iff_deriv.1 (hc k)).2.continuous.continuousAt).inner
          ((contDiff_tangent N j).continuous.continuousAt.comp hu.continuousAt))
      filter_upwards [continuousAt_const.eventually_lt hc' (by rwa [hus]), hJ.mem_nhds hx, heq]
        with y h1 h2 h3 using .inr ⟨k, y, h2, h3.symm, h1⟩
  choose d hd using hex
  have hconst : ∀ j s, d j s = d j 0 := fun j s =>
    (IsLocallyConstant.iff_eventually_eq (d j) |>.2 fun s => (hopen j s _ (hd j s)).mono
      fun s' h' => hQu j s' _ _ (hd j s') h').apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ s) (mem_univ 0)
  have hd' : ∀ j s, Q j s (d j 0) := fun j s => hconst j s ▸ hd j s
  refine ⟨fun j => d j 0, ⟨fun p hp hpC => ?_, fun k x hx => ?_⟩, fun τ ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨j, s, rfl⟩ := exists_curve_eq hp
    obtain ⟨-, h⟩ | ⟨k, x, hx, he, h⟩ := hd' j s
    · rwa [velocityField_curve, real_inner_smul_right]
    · rw [velocityField_curve, real_inner_smul_right]
      exact (hmix j s _ k x hx he hpC).1 h
  · obtain ⟨j, s, hs⟩ := exists_curve_eq (hmem k x hx)
    rw [← hs, velocityField_curve, real_inner_smul_right]
    obtain ⟨hC', h⟩ | ⟨k', x', hx', he, h⟩ := hd' j s
    · have := (hmix j s (d j 0) k x hx hs.symm hC').2 h
      calc (0 : ℝ) < _ := this
        _ = _ := by ring
    · obtain ⟨rfl, rfl⟩ := hinj k' k x' hx' x hx (he.trans hs)
      calc (0 : ℝ) < _ := h
        _ = _ := by ring
  · funext j
    refine hQu j 0 _ _ ?_ (hd j 0)
    by_cases hs : N.curve j 0 ∈ C
    · obtain ⟨k, x, hx, he⟩ :=
        hcover (N.curve j 0) (FramedLink.mem_image.2 ⟨j, 0, rfl⟩) (hCU hs)
      have h := h2 k x hx
      rw [he, velocityField_curve, real_inner_smul_right] at h
      refine .inr ⟨k, x, hx, he, ?_⟩
      calc (0 : ℝ) < _ := h
        _ = _ := by ring
    · have h := h1 (N.curve j 0) (FramedLink.mem_image.2 ⟨j, 0, rfl⟩) hs
      rw [velocityField_curve, real_inner_smul_right] at h
      exact .inl ⟨hs, h⟩

end Canon.Skein.WritheForm

end
