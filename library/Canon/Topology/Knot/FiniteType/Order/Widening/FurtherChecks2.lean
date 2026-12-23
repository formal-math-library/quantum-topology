import Canon.Topology.Knot.FiniteType.Order

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SingularFramedKnot

/-- The derivative of `t ↦ f (e^{it})` is `2π`-periodic, so it takes one value at `t` and at
`arg e^{it}` (a lemma for `SingularFramedKnot.Resolutions.extension` of
`Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem deriv_comp_exp_arg_exp (f : Circle → ℝ³) (t : ℝ) :
    deriv (fun t => f (Circle.exp t)) (Complex.arg (Circle.exp t : ℂ)) =
      deriv (fun t => f (Circle.exp t)) t := by
  have hper : Periodic (deriv fun t => f (Circle.exp t)) (2 * Real.pi) := fun x => by
    rw [← deriv_comp_add_const]
    simp only [Circle.exp_add_two_pi]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [hm, (hper.int_mul m) t]

/-- A resolution `L` of a singular framed knot `K` is isotopic, as a framed knot, to any framed
knot `L₀` with the map and the framing of `K`: the path `K + s (L - K)`, `0 ≤ s ≤ 1`, with the
framing `σ_K + s (σ_L - σ_K)` projected to the normal plane (a lemma on
`SingularFramedKnot.IsResolution` of `Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem isotopic_of_isResolution {K : SingularFramedKnot} {N : Set ℝ³} {W : Set Circle}
    {L L₀ : FramedKnot} (h : K.IsResolution N W L) (h₀ : L₀.toFun = K.toFun)
    (h₀f : L₀.frame = K.frame.toFun) : FramedKnot.Isotopic L₀ L := by
  classical
  let c : ℝ → ℝ → ℝ³ := fun s t => deriv (fun t => K.toFun (Circle.exp t) +
    s • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t
  let w : ℝ → Circle → ℝ³ := fun s z => K.frame.toFun z + s • (L.frame z - K.frame.toFun z)
  let np : ℝ³ → ℝ³ → ℝ³ := fun x y => x - (⟪x, y⟫_ℝ / ⟪y, y⟫_ℝ) • y
  have hKd : Differentiable ℝ fun t => K.toFun (Circle.exp t) :=
    K.contDiff'.differentiable (by simp)
  have hLd : Differentiable ℝ fun t => L.toFun (Circle.exp t) :=
    L.contDiff'.differentiable (by simp)
  have hc : ∀ s t, c s t = deriv (fun t => K.toFun (Circle.exp t)) t +
      s • (deriv (fun t => L.toFun (Circle.exp t)) t -
        deriv (fun t => K.toFun (Circle.exp t)) t) := by
    intro s t
    exact ((hKd t).hasDerivAt.add (((hLd t).hasDerivAt.sub (hKd t).hasDerivAt).const_smul s)).deriv
  have hKc : ContDiff ℝ ∞ (deriv fun t => K.toFun (Circle.exp t)) :=
    (contDiff_infty_iff_deriv.1 K.contDiff').2
  have hLc : ContDiff ℝ ∞ (deriv fun t => L.toFun (Circle.exp t)) :=
    (contDiff_infty_iff_deriv.1 L.contDiff').2
  have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := by
    simp only [hc]
    exact (hKc.comp contDiff_snd).add (contDiff_fst.smul
      ((hLc.comp contDiff_snd).sub (hKc.comp contDiff_snd)))
  have hws : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 (Circle.exp p.2) :=
    (K.frame.contDiff'.comp contDiff_snd).add (contDiff_fst.smul
      ((L.frame_contDiff.comp contDiff_snd).sub (K.frame.contDiff'.comp contDiff_snd)))
  have hlin : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![c s t, w s (Circle.exp t)] :=
    fun s hs t => (h.1 s hs).2 t
  have hc0 : ∀ t, c 0 t = deriv (fun t => K.toFun (Circle.exp t)) t := fun t => by
    rw [hc, zero_smul, add_zero]
  have hc1 : ∀ t, c 1 t = deriv (fun t => L.toFun (Circle.exp t)) t := fun t => by
    rw [hc, one_smul, add_sub_cancel]
  have hcne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, c s t ≠ 0 := by
    intro s hs t
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hc0]
      exact K.deriv_ne_zero' t
    · simpa using (hlin s ⟨h0, hs.2⟩ t).ne_zero 0
  have hinne : ∀ y : ℝ³, y ≠ 0 → ⟪y, y⟫_ℝ ≠ 0 := fun y hy => by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have np_inner : ∀ x y : ℝ³, y ≠ 0 → ⟪np x y, y⟫_ℝ = 0 := fun x y hy => by
    simp only [np, inner_sub_left, real_inner_smul_left]
    rw [div_mul_cancel₀ _ (hinne y hy), sub_self]
  have np_self : ∀ x y : ℝ³, ⟪x, y⟫_ℝ = 0 → np x y = x := fun x y hxy => by
    simp only [np, hxy, zero_div, zero_smul, sub_zero]
  have np_ne : ∀ x y : ℝ³, y ≠ 0 → LinearIndependent ℝ ![y, x] → np x y ≠ 0 := by
    intro x y hy hl h0
    exact (LinearIndependent.pair_iff' hy).1 hl (⟪x, y⟫_ℝ / ⟪y, y⟫_ℝ) (sub_eq_zero.1 h0).symm
  have hcper : ∀ s t, c s (Complex.arg (Circle.exp t : ℂ)) = c s t := fun s t =>
    deriv_comp_exp_arg_exp (fun z => K.toFun z + s • (L.toFun z - K.toFun z)) t
  let G : ∀ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → FramedKnot := fun s hs =>
    { toFun := fun z => K.toFun z + s • (L.toFun z - K.toFun z)
      injective' := (h.1 s hs).1
      contDiff' := K.contDiff'.add ((L.contDiff'.sub K.contDiff').const_smul s)
      deriv_ne_zero' := fun t => hcne s ⟨hs.1.le, hs.2⟩ t
      frame := fun z => np (w s z) (c s (Complex.arg (z : ℂ)))
      frame_contDiff := by
        have he : (fun t => np (w s (Circle.exp t)) (c s (Complex.arg (Circle.exp t : ℂ)))) =
            fun t => np (w s (Circle.exp t)) (c s t) := funext fun t => by rw [hcper]
        rw [he]
        have hp : ContDiff ℝ ∞ fun t : ℝ => (s, t) := by fun_prop
        have hw' : ContDiff ℝ ∞ fun t : ℝ => w s (Circle.exp t) := hws.comp hp
        have hc' : ContDiff ℝ ∞ fun t : ℝ => c s t := hcs.comp hp
        exact hw'.sub ((ContDiff.div (hw'.inner ℝ hc') (hc'.inner ℝ hc')
          fun t => hinne _ (hcne s ⟨hs.1.le, hs.2⟩ t)).smul hc')
      frame_normal := fun t => by
        show ⟪np (w s (Circle.exp t)) (c s (Complex.arg (Circle.exp t : ℂ))), c s t⟫_ℝ = 0
        rw [hcper]
        exact np_inner _ _ (hcne s ⟨hs.1.le, hs.2⟩ t)
      frame_ne_zero := fun z => by
        show np (w s z) (c s (Complex.arg (z : ℂ))) ≠ 0
        have hl := hlin s hs (Complex.arg (z : ℂ))
        rw [Circle.exp_arg] at hl
        exact np_ne _ _ (hcne s ⟨hs.1.le, hs.2⟩ _) hl }
  let F : ℝ → FramedKnot := fun s =>
    if s = 1 then L else if hs : s ∈ Ioc (0 : ℝ) 1 then G s hs else L₀
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (F s).toFun (Circle.exp t) =
      K.toFun (Circle.exp t) + s • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t)) ∧
      (F s).frame (Circle.exp t) = np (w s (Circle.exp t)) (c s t) := by
    intro s hs t
    by_cases h1 : s = 1
    · subst h1
      simp only [F, if_pos rfl]
      refine ⟨by rw [one_smul, add_sub_cancel], ?_⟩
      have hw1 : w 1 (Circle.exp t) = L.frame (Circle.exp t) := by
        simp only [w, one_smul, add_sub_cancel]
      rw [hw1, hc1, np_self _ _ (L.frame_normal t)]
    · by_cases hs' : s ∈ Ioc (0 : ℝ) 1
      · simp only [F, if_neg h1, dif_pos hs']
        exact ⟨rfl, by show np _ (c s (Complex.arg (Circle.exp t : ℂ))) = _; rw [hcper]⟩
      · have h0 : s = 0 := by
          by_contra h0
          exact hs' ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2⟩
        subst h0
        simp only [F, if_neg h1, dif_neg hs']
        refine ⟨by rw [h₀, zero_smul, add_zero], ?_⟩
        have hw0 : w 0 (Circle.exp t) = K.frame.toFun (Circle.exp t) := by
          simp only [w, zero_smul, add_zero]
        rw [hw0, hc0, np_self _ _ (K.frame.normal' t), h₀f]
  refine ⟨Icc 0 1, F, ⟨ordConnected_Icc, ?_⟩, ⟨ordConnected_Icc, ?_⟩, 0, ⟨le_rfl, zero_le_one⟩,
    1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · refine ContDiffOn.congr (f := fun p : ℝ × ℝ => K.toFun (Circle.exp p.2) +
      p.1 • (L.toFun (Circle.exp p.2) - K.toFun (Circle.exp p.2))) ?_ ?_
    · exact ((K.contDiff'.comp contDiff_snd).add (contDiff_fst.smul
        ((L.contDiff'.comp contDiff_snd).sub (K.contDiff'.comp contDiff_snd)))).contDiffOn
    · rintro ⟨s, t⟩ ⟨hs, -⟩
      exact (hval s hs t).1
  · refine ContDiffOn.congr (f := fun p : ℝ × ℝ => np (w p.1 (Circle.exp p.2)) (c p.1 p.2)) ?_ ?_
    · refine hws.contDiffOn.sub (ContDiffOn.smul (ContDiffOn.div (hws.inner ℝ hcs).contDiffOn
        (hcs.inner ℝ hcs).contDiffOn ?_) hcs.contDiffOn)
      rintro ⟨s, t⟩ ⟨hs, -⟩
      exact hinne _ (hcne s hs t)
    · rintro ⟨s, t⟩ ⟨hs, -⟩
      exact (hval s hs t).2
  · simp only [F]
    rw [if_neg zero_ne_one, dif_neg fun h => lt_irrefl 0 h.1]
  · simp only [F, if_pos rfl]

/-- When a singular framed knot `K` has no double points and no framing zeros, any two of its
resolutions have one framed knot type (a lemma on `SingularFramedKnot.IsResolution` of
`Canon.Topology.Knot.FiniteType.Order`).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem mk_eq_of_isResolution_of_nonsingular (K : SingularFramedKnot)
    (hd : K.doublePoints = ∅) (hz : ∀ z, K.frame.toFun z ≠ 0) {N N' : Set ℝ³}
    {W W' : Set Circle} {L L' : FramedKnot} (h : K.IsResolution N W L)
    (h' : K.IsResolution N' W' L') : (Quot.mk _ L : FramedKnotType) = Quot.mk _ L' := by
  have hinj : Function.Injective K.toFun := by
    intro z w hzw
    by_contra hne
    have hp : K.toFun z ∈ K.doublePoints := K.isDoublePoint' z w hne hzw
    rw [hd] at hp
    exact hp
  let L₀ : FramedKnot :=
    { toFun := K.toFun
      injective' := hinj
      contDiff' := K.contDiff'
      deriv_ne_zero' := K.deriv_ne_zero'
      frame := K.frame.toFun
      frame_contDiff := K.frame.contDiff'
      frame_normal := K.frame.normal'
      frame_ne_zero := hz }
  exact (Quot.sound (isotopic_of_isResolution h rfl rfl : FramedKnot.Isotopic L₀ L)).symm.trans
    (Quot.sound (isotopic_of_isResolution h' rfl rfl : FramedKnot.Isotopic L₀ L'))

/-- When a singular framed knot `K` has no double points and no framing zeros, any two families
`ρ`, `ρ'` of resolutions of `K` give one extension: `ρ.extension v = ρ'.extension v` (the case
with no singularities of the independence of `SingularFramedKnot.Resolutions.extension` of
`Canon.Topology.Knot.FiniteType.Order` from the family).
Catalogue: qt-def-order-of-a-finite-type-invariant-of-framed-knots. -/
theorem Resolutions.extension_eq_of_nonsingular {K : SingularFramedKnot} (ρ ρ' : K.Resolutions)
    (hd : K.doublePoints = ∅) (hz : ∀ z, K.frame.toFun z ≠ 0) {R : Type*} [CommRing R]
    (v : FramedKnotType → R) : ρ.extension v = ρ'.extension v := by
  have hmk := mk_eq_of_isResolution_of_nonsingular K hd hz
    (ρ.isResolution ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _))
    (ρ'.isResolution ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _))
  have hzs : {z | K.frame.toFun z = 0} = (∅ : Set Circle) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hz z
  have hd1 : ρ.doubles = ∅ := Finset.coe_eq_empty.1 (ρ.coe_doubles.trans hd)
  have hd2 : ρ'.doubles = ∅ := Finset.coe_eq_empty.1 (ρ'.coe_doubles.trans hd)
  have hz1 : ρ.zeros = ∅ := Finset.coe_eq_empty.1 (ρ.coe_zeros.trans hzs)
  have hz2 : ρ'.zeros = ∅ := Finset.coe_eq_empty.1 (ρ'.coe_zeros.trans hzs)
  rw [Resolutions.extension, Resolutions.extension, hd1, hd2, hz1, hz2]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, add_zero, pow_zero,
    one_mul]
  rw [hmk]

end SingularFramedKnot
