import Canon.Topology.Knot.Invariant.Basic

namespace ParametrizedLink

open Set
open scoped ContDiff

variable {n : ℕ}

/-- A helper lemma: if `ψ (t + 2π) = ψ t + 2π`, the map `t ↦ t + s (ψ t - t)` moves a shift of `t`
by an integer multiple of `2π` to the same shift of its value.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
theorem reparam_add_int_mul {ψ : ℝ → ℝ}
    (hψ : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) (s t : ℝ) (m : ℤ) :
    t + m * (2 * Real.pi) + s * (ψ (t + m * (2 * Real.pi)) - (t + m * (2 * Real.pi))) =
      t + s * (ψ t - t) + m * (2 * Real.pi) := by
  have hp : Function.Periodic (fun t => ψ t - t) (2 * Real.pi) := fun t => by
    show ψ (t + 2 * Real.pi) - (t + 2 * Real.pi) = ψ t - t
    rw [hψ]
    ring
  have h : ψ (t + m * (2 * Real.pi)) - (t + m * (2 * Real.pi)) = ψ t - t := hp.int_mul m t
  rw [h]
  ring

/-- A helper lemma: for `s ∈ [0, 1]` and a smooth lift `ψ : Fin n → ℝ → ℝ` of degree one with
positive derivative, there is a link whose `i`-th component at `e^{it}` is the `i`-th component
of `L` at `e^{i (t + s (ψ i t - t))}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
theorem exists_reparam_level (L : ParametrizedLink n) (ψ : Fin n → ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψ' : ∀ i t, 0 < deriv (ψ i) t)
    (hψp : ∀ i t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ M : ParametrizedLink n, ∀ i t,
      M.toFun (i, Circle.exp t) = L.toFun (i, Circle.exp (t + s * (ψ i t - t))) := by
  set g : Fin n → ℝ → ℝ := fun i t => t + s * (ψ i t - t) with hg
  have hgd : ∀ i t, HasDerivAt (g i) (1 + s * (deriv (ψ i) t - 1)) t := fun i t =>
    (hasDerivAt_id' t).add
      ((((hψ i).differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)).const_mul s)
  have hgpos : ∀ i t, 0 < deriv (g i) t := fun i t => by
    rw [(hgd i t).deriv]
    have hd := hψ' i t
    rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg hs.1 hd.le]
    · rw [h1]
      linarith
  have hgdiff : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    contDiff_id.add (contDiff_const.mul ((hψ i).sub contDiff_id))
  have hmono : ∀ i, StrictMono (g i) := fun i => strictMono_of_deriv_pos (hgpos i)
  have hgper : ∀ i t (m : ℤ), g i (t + m * (2 * Real.pi)) = g i t + m * (2 * Real.pi) :=
    fun i t m => reparam_add_int_mul (hψp i) s t m
  choose r hr using Circle.exp_surjective
  have key : ∀ i t, Circle.exp (g i (r (Circle.exp t))) = Circle.exp (g i t) := fun i t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hr (Circle.exp t))
    rw [hm, hgper]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin n × Circle → EuclideanSpace ℝ (Fin 3),
      ∀ i t, F (i, Circle.exp t) = L.toFun (i, Circle.exp (g i t)) :=
    ⟨fun p => L.toFun (p.1, Circle.exp (g p.1 (r p.2))), fun i t => by
      show L.toFun (i, Circle.exp (g i (r (Circle.exp t)))) = _
      rw [key]⟩
  have hfun : ∀ i, (fun t => F (i, Circle.exp t)) = (fun t => L.toFun (i, Circle.exp t)) ∘ g i :=
    fun i => funext fun t => hF i t
  refine ⟨⟨F, ?_, fun i => ?_, fun i t => ?_⟩, hF⟩
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    rw [← hr z, ← hr w, hF, hF] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (L.injective' h)
    simp only at h1 h2
    subst h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    rw [← hgper] at hm
    have hrm := (hmono i).injective hm
    refine Prod.ext rfl ?_
    show z = w
    rw [← hr z, ← hr w]
    exact Circle.exp_eq_exp.2 ⟨m, hrm⟩
  · rw [hfun i]
    exact (L.contDiff' i).comp (hgdiff i)
  · rw [hfun i, deriv.scomp t (((L.contDiff' i).differentiable (by simp)) _)
      ((hgdiff i).differentiable (by simp) t)]
    exact smul_ne_zero (hgpos i t).ne' (L.deriv_ne_zero' i _)

/-- A link whose components are each precomposed with an orientation-preserving diffeomorphism
of the circle (of degree one) is isotopic to the original link: `L'` with
`L' (i, z) = L (i, φ i z)` is isotopic to `L`, by an isotopy over `[0, 1]` that moves each lift of
`φ i` linearly to the identity. So reparametrizing a link does not change its link type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
theorem isotopic_of_reparam {L L' : ParametrizedLink n} (φ : Fin n → Circle → Circle)
    (hφ : ∀ i, Circle.IsDiffeoOfDegree 1 (φ i))
    (h : ∀ i z, L'.toFun (i, z) = L.toFun (i, φ i z)) : L.Isotopic L' := by
  choose ψ hψ hψ' hψp hφψ using hφ
  simp only [Units.val_one, Int.cast_one, one_mul] at hψ' hψp
  have hlev := fun s (hs : s ∈ Icc (0 : ℝ) 1) => exists_reparam_level L ψ hψ hψ' hψp hs
  choose M hM using hlev
  have hext : ∀ A B : ParametrizedLink n,
      (∀ i t, A.toFun (i, Circle.exp t) = B.toFun (i, Circle.exp t)) → A = B := by
    rintro ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩ hfg
    have hfg' : f = g := funext fun ⟨i, z⟩ => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact hfg i t
    subst hfg'
    rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Icc 0 1, fun u => if hu : u ∈ Icc (0 : ℝ) 1 then M u hu else L,
    fun i => ⟨ordConnected_Icc, ?_⟩, 0, h0, 1, h1, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        L.toFun (i, Circle.exp (p.2 + p.1 * (ψ i p.2 - p.2))) :=
      (L.contDiff' i).comp
        (contDiff_snd.add (contDiff_fst.mul (((hψ i).comp contDiff_snd).sub contDiff_snd)))
    refine hc.contDiffOn.congr fun p hp => ?_
    show (if hu : p.1 ∈ Icc (0 : ℝ) 1 then M p.1 hu else L).toFun (i, Circle.exp p.2) = _
    rw [dif_pos hp.1, hM]
  · show (if hu : (0 : ℝ) ∈ Icc (0 : ℝ) 1 then M 0 hu else L) = L
    rw [dif_pos h0]
    refine hext _ _ fun i t => ?_
    rw [hM]
    simp
  · show (if hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 then M 1 hu else L) = L'
    rw [dif_pos h1]
    refine hext _ _ fun i t => ?_
    rw [hM, h, hφψ]
    simp

end ParametrizedLink

namespace LinkType

variable {n : ℕ}

/-- Precomposing each component of a link with a degree-one diffeomorphism of the circle gives
the same link type: `L' (i, z) = L (i, φ i z)` with each `φ i` orientation preserving gives
`LinkType.mk L = LinkType.mk L'`. In the source, link types do not depend on the
parametrisation. Here this follows from the isotopy `ParametrizedLink.isotopic_of_reparam`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
theorem mk_eq_mk_of_reparam {L L' : ParametrizedLink n} (φ : Fin n → Circle → Circle)
    (hφ : ∀ i, Circle.IsDiffeoOfDegree 1 (φ i))
    (h : ∀ i z, L'.toFun (i, z) = L.toFun (i, φ i z)) : LinkType.mk L = LinkType.mk L' :=
  Quot.sound (ParametrizedLink.isotopic_of_reparam φ hφ h)

end LinkType
