/-
Tests for the virtual Hopf link in the thickened torus.
-/
import Canon.Published2.VirtualLink.Hopf
import Canon.Published2.VirtualLink.SurfaceLink.Sanity
import Canon.Virtual.VirtualLinkOf.Sanity

/-!
# Tests for the virtual Hopf link in the thickened torus

The projection of the link to the torus is regular with one crossing.  Its Gauss diagram is that of
the positive virtual Hopf link if the meridian lies above the longitude, and that of the negative
one, with the longitude as its upper component, if the longitude lies above the meridian.  So the
link has the virtual link of these diagrams.
-/

namespace Published2.VirtualLinkSanity

open Published2.VirtualLink GaussDiagramB Module Virtual
open scoped Manifold

/-- In the product of two oriented lines a positive vector of the first followed by a positive
vector of the second is a positive pair. -/
theorem isPositivePair_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (c : Basis (Fin (finrank ℝ F)) ℝ F)
    (hE : finrank ℝ E = 1) (hF : finrank ℝ F = 1) (i : Fin (finrank ℝ E))
    (j : Fin (finrank ℝ F)) :
    IsPositivePair (Orientation.prod b.orientation c.orientation) (b i, 0) (0, c j) := by
  have hB : (fun k : Fin (finrank ℝ (E × F)) => if (k : ℕ) = 0 then (b i, (0 : F)) else (0, c j)) =
      (b.prod c).reindex (Orientation.finSumFinrankEquiv ℝ E F) := by
    funext k
    obtain ⟨s, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ E F).surjective k
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
    rcases s with s | s
    · have hs : i = s := by ext; omega
      have h0 : (s : ℕ) = 0 := by omega
      simp [Orientation.finSumFinrankEquiv, h0, hs]
    · have hs : j = s := by ext; omega
      simp [Orientation.finSumFinrankEquiv, hE, hs]
  refine ⟨_, Basis.det_ne_zero _, Orientation.prod_basis_orientation b c, ?_⟩
  rw [hB, Basis.det_self]
  exact one_pos

/-- On the torus the direction of the first circle followed by that of the second is a positive
frame. -/
theorem isPositivePair_torus {p : Circle × Circle} {s t : ℝ}
    (hp : p = (Circle.exp s, Circle.exp t)) :
    IsPositivePair (Surface.torusOrientation.toFun p)
      ((Manifold.circleExpVelocity s, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (0, Manifold.circleExpVelocity t) := by
  have key (s : ℝ) : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)), Surface.circleOrientation.toFun (Circle.exp s) = b.orientation ∧
        ∀ i, b i = Manifold.circleExpVelocity s := by
    exact ⟨_, rfl, fun i => ((Surface.circleFrame (Circle.exp s)).reindex_apply _ i).trans
      ((Surface.circleFrame_apply _ _).trans ((Surface.circleTangent_exp s).trans (one_smul _ _)))⟩
  subst hp
  obtain ⟨b, hb, hb'⟩ := key s
  obtain ⟨c, hc, hc'⟩ := key t
  have h := isPositivePair_prod b c (by simp) (by simp) ⟨0, by simp⟩ ⟨0, by simp⟩
  rw [hb', hc', ← hb, ← hc] at h
  exact h

/-- If the only crossing lies at the parameters `0` of two circles, the Gauss diagram is that of the
virtual Hopf link, with the upper circle first. -/
theorem isGaussDiagramOfCrossings_virtualHopf {cross pos : Fin 2 → ℝ → Fin 2 → ℝ → Prop} {ε : ℤˣ}
    {ρ : Equiv.Perm (Fin 2)}
    (hc : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
      (cross i s j t ↔ i = ρ 0 ∧ j = ρ 1 ∧ s = 0 ∧ t = 0))
    (hp : ε = 1 ↔ pos (ρ 0) 0 (ρ 1) 0) :
    IsGaussDiagramOfCrossings cross pos ((virtualHopfDiagram ε).renumber ρ) := by
  have h0 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let ends (i : Fin 2) : List (Fin 1 × Bool) := if i = ρ 0 then [(0, false)] else [(0, true)]
  have he0 : ends (ρ 0) = [(0, false)] := if_pos rfl
  have he1 : ends (ρ 1) = [(0, true)] := if_neg fun h => absurd (ρ.injective h) (by decide)
  have hends (i : Fin 2) : i = ρ 0 ∨ i = ρ 1 := by
    obtain ⟨k, rfl⟩ := ρ.surjective i
    revert k
    exact Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  have hf (x : Fin 1) (i : Fin 2) (h : (x, false) ∈ ends i) : i = ρ 0 := by
    rcases hends i with rfl | rfl
    · rfl
    · rw [he1] at h
      simp at h
  have ht (x : Fin 1) (i : Fin 2) (h : (x, true) ∈ ends i) : i = ρ 1 := by
    rcases hends i with rfl | rfl
    · rw [he0] at h
      simp at h
    · rfl
  refine ⟨ends, fun _ => 0, fun i => ?_, fun i => ?_, fun _ => ⟨le_rfl, h0⟩, fun x i j hi hj => ?_,
    fun i s j t hs hs' ht ht' h => ?_⟩
  · rcases hends i with rfl | rfl
    · exact (circle_renumber_apply _ ρ 0).trans (by rw [he0]; rfl)
    · exact (circle_renumber_apply _ ρ 1).trans (by rw [he1]; rfl)
  · rcases hends i with rfl | rfl
    · rw [he0]
      exact List.pairwise_singleton _ _
    · rw [he1]
      exact List.pairwise_singleton _ _
  · obtain rfl := hf x i hi
    obtain rfl := ht x j hj
    exact ⟨(hc _ 0 _ 0 le_rfl h0 le_rfl h0).2 ⟨rfl, rfl, rfl, rfl⟩, hp⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := (hc i s j t hs hs' ht ht').1 h
    exact ⟨(0 : Fin 1), by rw [he0]; exact List.mem_singleton_self _,
      by rw [he1]; exact List.mem_singleton_self _, rfl, rfl⟩

section

variable {a b : unitInterval} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a ≠ b)

/-- Value. The torus carries its standard orientation. -/
theorem orientation_hopf : (hopf ha hb hab).orientation = Surface.torusOrientation :=
  rfl

/-- The meridian runs in the direction of the first circle. -/
theorem tangent_hopf_zero (s : ℝ) : (hopf ha hb hab).tangent (0 : Fin 2) s =
    ((Manifold.circleExpVelocity s, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  have h := mfderiv_prodMk (Manifold.mdifferentiableAt_circleExp s)
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (x := s) (c := (1 : Circle)))
  refine (DFunLike.congr_fun h (1 : ℝ)).trans (Prod.ext rfl ?_)
  exact DFunLike.congr_fun mfderiv_const (1 : ℝ)

/-- The longitude runs in the direction of the second circle. -/
theorem tangent_hopf_one (t : ℝ) : (hopf ha hb hab).tangent (1 : Fin 2) t =
    ((0, Manifold.circleExpVelocity t) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  have h := mfderiv_prodMk
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (x := t) (c := (1 : Circle)))
    (Manifold.mdifferentiableAt_circleExp t)
  refine (DFunLike.congr_fun h (1 : ℝ)).trans (Prod.ext ?_ rfl)
  exact DFunLike.congr_fun mfderiv_const (1 : ℝ)

/-- The height of a component does not change along it. -/
theorem height_hopf (i : Fin 2) (s : ℝ) :
    (hopf ha hb hab).height i s = (![a, b] i : unitInterval) := by
  revert i
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- Property. The projection of the link to the torus is regular. -/
theorem isRegular_hopf : (hopf ha hb hab).IsRegular := by
  have hli (u v : EuclideanSpace ℝ (Fin 1)) (hu : u ≠ 0) (hv : v ≠ 0) :
      LinearIndependent ℝ ![(u, (0 : EuclideanSpace ℝ (Fin 1))), (0, v)] := by
    rw [LinearIndependent.pair_iff]
    intro x y h
    exact ⟨(smul_eq_zero.1 (by simpa using congrArg Prod.fst h)).resolve_right hu,
      (smul_eq_zero.1 (by simpa using congrArg Prod.snd h)).resolve_right hv⟩
  have hh {i j : Fin 2} (h : i = j) (s t : ℝ) :
      (hopf ha hb hab).height i s = (hopf ha hb hab).height j t := by
    rw [height_hopf, height_hopf, h]
  refine ⟨Fin.forall_fin_two.2 ⟨fun s h => ?_, fun s h => ?_⟩, fun i j k s t u _ _ => ?_,
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s t _ h => absurd (hh rfl s t) h,
      fun s t _ _ => ?_⟩, Fin.forall_fin_two.2 ⟨fun s t _ _ => ?_,
        fun s t _ h => absurd (hh rfl s t) h⟩⟩⟩
  · exact Manifold.circleExpVelocity_ne_zero s
      (congrArg Prod.fst ((tangent_hopf_zero ha hb hab s).symm.trans h))
  · exact Manifold.circleExpVelocity_ne_zero s
      (congrArg Prod.snd ((tangent_hopf_one ha hb hab s).symm.trans h))
  · have key : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
    exact (key i j k).imp (hh · s t) (Or.imp (hh · t u) (hh · s u))
  · rw [tangent_hopf_zero, tangent_hopf_one]
    exact hli _ _ (Manifold.circleExpVelocity_ne_zero s) (Manifold.circleExpVelocity_ne_zero t)
  · rw [tangent_hopf_zero, tangent_hopf_one]
    exact LinearIndependent.pair_symm_iff.1
      (hli _ _ (Manifold.circleExpVelocity_ne_zero t) (Manifold.circleExpVelocity_ne_zero s))

/-- Value. The meridian and the longitude cross in the point `(1, 1)` only. -/
theorem proj_hopf_eq_iff {s t : ℝ} (hs : 0 ≤ s) (hs' : s < 2 * Real.pi) (ht : 0 ≤ t)
    (ht' : t < 2 * Real.pi) :
    (hopf ha hb hab).proj (0 : Fin 2) s = (hopf ha hb hab).proj (1 : Fin 2) t ↔ s = 0 ∧ t = 0 := by
  have key {s : ℝ} (hs : 0 ≤ s) (hs' : s < 2 * Real.pi) : Circle.exp s = 1 ↔ s = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, Circle.exp_zero]⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans Circle.exp_zero.symm)
    rw [zero_add] at hm
    have h1 : (0 : ℝ) ≤ m := nonneg_of_mul_nonneg_left (hm ▸ hs) Real.two_pi_pos
    have h2 : (m : ℝ) < 1 := by
      by_contra h3
      nlinarith [Real.two_pi_pos]
    have h3 : m = 0 := by
      have h4 : (0 : ℤ) ≤ m := by exact_mod_cast h1
      have h5 : m < 1 := by exact_mod_cast h2
      omega
    rw [hm, h3, Int.cast_zero, zero_mul]
  rw [← key hs hs', ← key ht ht']
  exact Prod.ext_iff.trans (and_congr Iff.rfl eq_comm)

/-- The meridian followed by the longitude is a positive frame at the crossing. -/
theorem isPositivePair_hopf :
    IsPositivePair ((hopf ha hb hab).orientation.toFun ((hopf ha hb hab).proj (0 : Fin 2) 0))
      ((hopf ha hb hab).tangent (0 : Fin 2) 0) ((hopf ha hb hab).tangent (1 : Fin 2) 0) := by
  rw [tangent_hopf_zero, tangent_hopf_one]
  exact isPositivePair_torus (Prod.ext rfl Circle.exp_zero.symm)

/-- The crossings of the link: the point `(1, 1)` of the torus, where the higher component passes
over the lower one. -/
theorem cross_hopf_iff (i : Fin 2) (s : ℝ) (j : Fin 2) (t : ℝ) (hs : 0 ≤ s) (hs' : s < 2 * Real.pi)
    (ht : 0 ≤ t) (ht' : t < 2 * Real.pi) :
    (hopf ha hb hab).proj i s = (hopf ha hb hab).proj j t ∧
        (hopf ha hb hab).height j t < (hopf ha hb hab).height i s ↔
      ![a, b] j < ![a, b] i ∧ s = 0 ∧ t = 0 := by
  rw [height_hopf, height_hopf, Subtype.coe_lt_coe, and_comm]
  refine and_congr_right fun h => ?_
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl a), fun _ => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => absurd h (lt_irrefl b)⟩⟩
  · exact proj_hopf_eq_iff ha hb hab hs hs' ht ht'
  · exact eq_comm.trans ((proj_hopf_eq_iff ha hb hab ht ht' hs hs').trans and_comm)

/-- Value. With the meridian above the longitude the link is the positive virtual Hopf link. -/
theorem hasGaussDiagram_hopf_of_lt (h : b < a) :
    (hopf ha hb hab).HasGaussDiagram (virtualHopfDiagram 1) := by
  have key (i j : Fin 2) : ![a, b] j < ![a, b] i ↔ i = 0 ∧ j = 1 := by
    revert i j
    simp [Fin.forall_fin_two, h, h.le]
  refine ⟨isRegular_hopf ha hb hab, ?_⟩
  rw [← renumber_one (virtualHopfDiagram 1)]
  refine isGaussDiagramOfCrossings_virtualHopf (fun i s j t hs hs' ht ht' =>
    (cross_hopf_iff ha hb hab i s j t hs hs' ht ht').trans ?_)
    (iff_of_true rfl (isPositivePair_hopf ha hb hab))
  rw [key, and_assoc]
  exact Iff.rfl

/-- Value. With the longitude above the meridian the link is the negative virtual Hopf link, whose
upper component is the second one. -/
theorem hasGaussDiagram_hopf_of_gt (h : a < b) :
    (hopf ha hb hab).HasGaussDiagram ((virtualHopfDiagram (-1)).renumber (Equiv.swap 0 1)) := by
  have key (i j : Fin 2) : ![a, b] j < ![a, b] i ↔ i = 1 ∧ j = 0 := by
    revert i j
    simp [Fin.forall_fin_two, h, h.le]
  refine ⟨isRegular_hopf ha hb hab, ?_⟩
  refine isGaussDiagramOfCrossings_virtualHopf (fun i s j t hs hs' ht ht' =>
    (cross_hopf_iff ha hb hab i s j t hs hs' ht ht').trans ?_) ?_
  · rw [key, and_assoc, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · have h0 : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hx := (proj_hopf_eq_iff ha hb hab le_rfl h0 le_rfl h0).2 ⟨rfl, rfl⟩
    have hne : (b : ℝ) ≠ a := fun e => hab (Subtype.ext e.symm)
    exact iff_of_false (by decide) fun hp => (SurfaceLink.positivePair_iff_not_swap
      (isRegular_hopf ha hb hab) (i := (1 : Fin 2)) (j := (0 : Fin 2)) hx.symm hne).1 hp
        (isPositivePair_hopf ha hb hab)

/-- Value. The virtual link of the link is the positive virtual Hopf link or the negative one,
according to which of the two components is higher. -/
theorem hasVirtualLink_hopf :
    HasVirtualLink (hopf ha hb hab).orientation (hopf ha hb hab).link
      (ofGaussDiagram (virtualHopfDiagram (if b < a then 1 else -1))) := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [if_neg h.not_gt]
    exact hasVirtualLink_of_hasGaussDiagram (hasGaussDiagram_hopf_of_gt ha hb hab h)
      (iso_renumber (virtualHopfDiagram (-1)) _).virtualEquiv
  · rw [if_pos h]
    exact hasVirtualLink_of_hasGaussDiagram (hasGaussDiagram_hopf_of_lt ha hb hab h)
      (self_mem_diagrams _)

/-- Value. Reversing the orientation of the torus makes the positive virtual Hopf link negative. -/
theorem hasGaussDiagram_reverseSurface_hopf (h : b < a) :
    (reverseSurface (hopf ha hb hab)).HasGaussDiagram (virtualHopfDiagram (-1)) :=
  (hasGaussDiagram_reverseSurface (hopf ha hb hab) (virtualHopfDiagram 1)).2
    (hasGaussDiagram_hopf_of_lt ha hb hab h)

/-- Non-example. With the meridian above the longitude the crossing is not negative. -/
theorem not_hasGaussDiagram_hopf_neg (h : b < a) :
    ¬ (hopf ha hb hab).HasGaussDiagram (virtualHopfDiagram (-1)) := by
  intro h1
  obtain ⟨σ, -, h2⟩ := (hasGaussDiagram_hopf_of_lt ha hb hab h).exists_equiv h1
  have h3 : (1 : ℤˣ) = -1 := h2 (0 : Fin 1)
  exact absurd h3 (by decide)

end

end Published2.VirtualLinkSanity
