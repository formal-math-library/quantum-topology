/-
Tests for the deformations of a complete hyperbolic structure that induce hyperbolic structures on
generalized Dehn surgeries.
-/
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Lemmas.Links2.CuspSurgery.CuspTorus
import Canon.Lemmas.Links2.CuspSurgery.Filling
import Canon.Manifold3.CoefficientFilling.Sanity
import Canon.Published2.DehnFilling.GeneralizedCoefficient.Sanity
import Canon.Published2.HyperbolicDeformation.Completion.Sanity
import Canon.Published2.HyperbolicDeformation.Deformation.Sanity
import Canon.Published2.HyperbolicDeformation.InducedStructure
import Canon.Published2.HyperbolicDeformation.PeripheralPair.Sanity

/-!
# Tests for the hyperbolic structures that deformations induce

* A deformation determines the coefficients up to sign, and they belong to `deformedCoefficients`.
* The complete structure, not deformed, induces itself on the interior of `N`, and only there.
* Dehn surgery on a cusp: let `N` be the quotient of `H³` by the translations by `a` and `b`,
  truncated along a torus. The deformation with the parameters `s w` induces a structure on `N_d`
  exactly for `d = ± (x, y)`, where `w (x a + y b) = 2 π i`, so that every coefficient but `(0, 0)`
  occurs. The meridian and the longitude are the translations by `a` and `b`.
* In this model the completion of the deformed structure is a hyperbolic manifold exactly when the
  coefficient is a pair of coprime integers, and then it is the Dehn filling. A deformation with
  another coefficient, such as `(2, 0)`, induces a structure as well.
* Non-examples: a constant family of incomplete structures; a torus at the other end of the model,
  which is no cusp.
-/

open Hyperbolic

namespace Published2.HyperbolicDeformation.InducedStructureSanity

open scoped Manifold OnePoint Topology

section General

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {k : ℕ}
  {T : Manifold3.BoundaryTori N k} {ι : X ≃ₜ (𝓡∂ 3).interior N} {m l : Fin k → S.Γ}
  {φ : unitInterval → DevelopingPair S.universalCovering.homeomorph}
  {d d' : Fin k → OnePoint (ℝ × ℝ)}

/-- The coefficients belong to those of the deformations of the complete structure. -/
theorem mem_deformedCoefficients (h : InducesStructure S T ι m l φ d) :
    d ∈ deformedCoefficients S m l :=
  ⟨φ, h.isDeformation, h.hasDehnSurgeryCoefficient⟩

/-- A deformation that induces a structure on `N_d` induces one on the spaces whose coefficients are
those of `d` up to signs, and on no others. -/
theorem inducesStructure_iff_eq_or_eq_neg (h : InducesStructure S T ι m l φ d) :
    InducesStructure S T ι m l φ d' ↔ ∀ i, d' i = d i ∨ d' i = (d i).map Neg.neg := by
  constructor
  · exact fun h' i => (h.hasDehnSurgeryCoefficient i).eq_or_eq_neg (h'.hasDehnSurgeryCoefficient i)
  · refine fun h' => ⟨h.exists_isCuspNeighbourhood, h.isPeripheralPair, h.isDeformation,
      fun i => ?_⟩
    have hi := h.hasDehnSurgeryCoefficient i
    rcases h' i with h' | h' <;> rw [h']
    · exact hi
    · generalize d i = e at hi
      induction e using OnePoint.rec with
      | infty => exact hi
      | coe e => exact hi.neg

/-- Example. The complete structure, not deformed, induces itself on the interior of `N`, the
manifold with the coefficients `∞`. -/
theorem inducesStructure_developingPair (h : InducesStructure S T ι m l φ d) :
    InducesStructure S T ι m l (fun _ => S.developingPair) d' ↔ d' = fun _ => ∞ := by
  have h0 : InducesStructure S T ι m l (fun _ => S.developingPair) fun _ => ∞ := by
    refine ⟨h.exists_isCuspNeighbourhood, h.isPeripheralPair,
      DeformationSanity.isDeformation_path (Path.refl _), fun i => ?_⟩
    have hi := (h.hasDehnSurgeryCoefficient i).isCuspGenerators
    obtain ⟨g, a, b, -, hm, hl, -⟩ := id hi
    have hc : S.developingPair.IsCuspEnd (m i) (l i) := ⟨g, g, g, horoball g, subset_rfl,
      subset_rfl, image_horoball_of_shift hm, image_horoball_of_shift hl,
      Function.injective_id.injOn, Set.image_id _⟩
    exact hc.hasDehnSurgeryCoefficient hi
  rw [inducesStructure_iff_eq_or_eq_neg h0, funext_iff]
  exact forall_congr' fun i => or_self_iff

end General

section Cusp

variable {a b : ℂ} (h : LinearIndependent ℝ ![a, b])
  (hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
    γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
  {m l : Fin 1 → (cuspModel a b h).Γ} {w : ℂ} {d : Fin 1 → OnePoint (ℝ × ℝ)}

private theorem apply_eq {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {c : ℂ}
    (hg : g = translation c) (p : Hyperbolic.UpperHalfSpace) :
    g p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos :=
  hg ▸ translation_apply c p

private theorem mem_closure
    (hm : (m 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation a)
    (hl : (l 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation b) :
    ∀ γ ∈ (cuspModel a b h).Γ, γ ∈ Subgroup.closure
      {(m 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
        (l 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} := by
  rw [hm, hl]
  exact fun γ hγ => hγ

private theorem one_mul_param : (((1 : unitInterval) : ℝ) : ℂ) * w = w := by simp

/-- Value. Let `N` be the model of a cusp, the quotient of `H³` by the translations by `a` and `b`,
truncated along a torus. The deformation with the parameters `s w`, for `w ≠ 0`, induces a
hyperbolic structure on `N_d` exactly for `d = ± (x, y)`, where `w (x a + y b) = 2 π i`. -/
theorem inducesStructure_cuspDeformation_iff (hw : w ≠ 0) :
    InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
        (TruncatedCusp.homeomorphInterior h) m l
        (fun s => DevelopingPair.cuspDeformation hΓ ((s : ℝ) * w)) d ↔
      ((m 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation a ∧
        (l 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation b) ∧
      ∃ x y : ℝ, d 0 = ((x, y) : ℝ × ℝ) ∧ (w * (x * a + y * b) = 2 * Real.pi * Complex.I ∨
        w * (x * a + y * b) = -(2 * Real.pi * Complex.I)) := by
  constructor
  · intro hφ
    have hml := (PeripheralPairSanity.isPeripheralPair_truncatedCusp_iff h _ _).1
      (hφ.isPeripheralPair 0)
    have hd := hφ.hasDehnSurgeryCoefficient 0
    rw [one_mul_param] at hd
    refine ⟨hml, ?_⟩
    generalize d 0 = e at hd
    induction e using OnePoint.rec with
    | infty =>
      exact absurd hd (DevelopingPair.not_hasDehnSurgeryCoefficient_cuspDeformation_infty hΓ
        (apply_eq hml.1) (apply_eq hml.2) hw)
    | coe e =>
      refine ⟨e.1, e.2, rfl, ?_⟩
      convert hd.mul_add_mul_of_cuspDeformation hΓ (apply_eq hml.1) (apply_eq hml.2) hw h
        using 2 <;> ring
  · rintro ⟨hml, x, y, hd, hxy⟩
    refine ⟨TruncatedCusp.exists_isCuspNeighbourhood h, fun i => ?_,
      DeformationSanity.isDeformation_cuspDeformation h hΓ w, fun i => ?_⟩
    · obtain rfl := Subsingleton.elim i 0
      exact (PeripheralPairSanity.isPeripheralPair_truncatedCusp_iff h _ _).2 hml
    · obtain rfl := Subsingleton.elim i 0
      rw [one_mul_param, hd]
      have key {x y : ℝ} := DevelopingPair.hasDehnSurgeryCoefficient_cuspDeformation hΓ (x := x)
        (y := y) (apply_eq hml.1) (apply_eq hml.2) hw h (mem_closure h hml.1 hml.2)
      rcases hxy with hxy | hxy
      · exact key (by linear_combination hxy)
      · have h2 := (key (x := -x) (y := -y) (by push_cast; linear_combination -hxy)).neg
        simpa using h2

/-- Value. Every coefficient but `(0, 0)` occurs, for the meridian and the longitude of the torus
and for no other elements of the group. -/
theorem exists_inducesStructure_truncatedCusp_iff :
    (∃ φ, InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
        (TruncatedCusp.homeomorphInterior h) m l φ d) ↔
      ((m 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation a ∧
        (l 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation b) ∧
      d 0 ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨(PeripheralPairSanity.isPeripheralPair_truncatedCusp_iff h _ _).1
      (hφ.isPeripheralPair 0),
      DeformationSanity.ne_zero_of_mem_deformedCoefficients (mem_deformedCoefficients hφ) 0⟩
  · rintro ⟨hml, hd⟩
    have hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
        γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos := fun γ hγ => by
      obtain ⟨m, n, hp⟩ := mem_closure_pair_translation_iff.1 hγ
      exact ⟨_, hp⟩
    have key (e : ℝ × ℝ) (he : e ≠ 0) :
        ∃ φ, InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
          (TruncatedCusp.homeomorphInterior h) m l φ fun _ => e := by
      have h0 : (e.1 * a + e.2 * b : ℂ) ≠ 0 := fun h0 => by
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h e.1 e.2 (by simpa using h0)
        exact he (Prod.ext h1 h2)
      exact ⟨_, (inducesStructure_cuspDeformation_iff h hΓ
        (div_ne_zero Complex.two_pi_I_ne_zero h0)).2
          ⟨hml, e.1, e.2, rfl, Or.inl (div_mul_cancel₀ _ h0)⟩⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = fun _ => e :=
      ⟨d 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    induction e using OnePoint.rec with
    | infty =>
      obtain ⟨φ, hφ⟩ := key (1, 0) (by simp)
      exact ⟨_, (inducesStructure_developingPair hφ).2 rfl⟩
    | coe e => exact key e fun he => hd (congrArg _ he)

/-- Thurston's theorem for this model. If the coefficient is a pair of coprime integers, the
completion of the deformed structure is the Dehn filling with this coefficient. -/
theorem isCompletedBy_iff_isFilling (hw : w ≠ 0)
    (hφ : InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
      (TruncatedCusp.homeomorphInterior h) m l
      (fun s => DevelopingPair.cuspDeformation hΓ ((s : ℝ) * w)) d)
    {c : Fin 1 → DehnFilling.primitiveCoefficients}
    (hc : ∀ i, DehnFilling.toGeneralized (c i) = d i) {Z : Type*} [TopologicalSpace Z] :
    IsCompletedBy (DevelopingPair.cuspDeformation hΓ w) Z ↔
      (TruncatedCusp.boundaryTori h).IsFilling (fun i => c i) Z := by
  obtain ⟨-, x, y, hd, hxy⟩ := (inducesStructure_cuspDeformation_iff h hΓ hw).1 hφ
  have hc0 := (hc 0).trans hd
  obtain h1 | ⟨p, q, ⟨u, v, huv⟩, h1⟩ := (c 0).2
  · rw [DehnFilling.toGeneralized, h1] at hc0
    exact absurd hc0.symm (OnePoint.coe_ne_infty _)
  rw [DehnFilling.toGeneralized, h1] at hc0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hc0)
  rw [show (fun i => (c i : OnePoint (ℤ × ℤ))) = fun _ => (((p, q) : ℤ × ℤ) : OnePoint (ℤ × ℤ)) from
    funext fun i => by rw [Subsingleton.elim i 0, h1]]
  rcases hxy with hxy | hxy
  · have hpq : w * (p * a + q * b) = 2 * Real.pi * Complex.I := by simpa using hxy
    rw [CompletionSanity.isCompletedBy_iff_nonempty_homeomorph
      (CompletionSanity.isCompletedBy_cuspDeformation h hΓ huv hpq),
      (CuspFilling.isFilling_orbit h huv hpq).iff_nonempty_homeomorph]
  · have huv' : -u * -p + -v * -q = 1 := by rw [neg_mul_neg, neg_mul_neg, huv]
    have hpq : w * ((-p : ℤ) * a + (-q : ℤ) * b) = 2 * Real.pi * Complex.I := by
      push_cast at hxy ⊢
      linear_combination -hxy
    rw [CompletionSanity.isCompletedBy_iff_nonempty_homeomorph
      (CompletionSanity.isCompletedBy_cuspDeformation h hΓ huv' hpq),
      ← (TruncatedCusp.boundaryTori h).isFilling_neg_iff fun _ => (p, q)]
    exact (CuspFilling.isFilling_orbit h huv' hpq).iff_nonempty_homeomorph.symm

/-- The completion is no part of the notion. A deformation with the coefficient `(2, 0)` induces a
structure, but the completion of the deformed structure, an orbifold, is no hyperbolic manifold. -/
theorem inducesStructure_two_zero
    (hml : (m 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation a ∧
      (l 0 : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) = translation b)
    (hw : w * a = Real.pi * Complex.I) :
    InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
        (TruncatedCusp.homeomorphInterior h) m l
        (fun s => DevelopingPair.cuspDeformation hΓ ((s : ℝ) * w))
        (fun _ => (((2 : ℝ), (0 : ℝ)) : ℝ × ℝ)) ∧
      ¬ ∃ (Z : Type) (_ : TopologicalSpace Z),
        IsCompletedBy (DevelopingPair.cuspDeformation hΓ w) Z := by
  have hw0 : w ≠ 0 := left_ne_zero_of_mul
    (hw ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero)
  refine ⟨(inducesStructure_cuspDeformation_iff h hΓ hw0).2 ⟨hml, 2, 0, rfl, Or.inl ?_⟩, ?_⟩
  · push_cast
    linear_combination 2 * hw
  · rw [CompletionSanity.exists_isCompletedBy_cuspDeformation_iff h hΓ hw0]
    rintro ⟨p, q, hpq, he⟩
    have h0 : (((p : ℝ) - 2) * a + (q : ℝ) * b : ℂ) = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left hw0
      push_cast
      linear_combination he - 2 * hw
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h ((p : ℝ) - 2) q (by simpa using h0)
    obtain rfl : p = 2 := by exact_mod_cast sub_eq_zero.1 h1
    obtain rfl : q = 0 := by exact_mod_cast h2
    exact absurd (Int.isCoprime_iff_gcd_eq_one.1 hpq) (by decide)

/-- Non-example. The deformation has to start with the complete structure. -/
theorem not_inducesStructure_const (hw : w ≠ 0) :
    ¬ InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
      (TruncatedCusp.homeomorphInterior h) m l
      (fun _ => DevelopingPair.cuspDeformation hΓ w) d := fun hφ =>
  hw ((DeformationSanity.isDeformation_const_cuspDeformation_iff h hΓ w).1 hφ.isDeformation)

/-- Non-example. The tori have to be at cusps. In the model, interchange the heights `t` and
`1 / t`; then the torus is at the other end, which is no cusp. -/
theorem not_inducesStructure_flip
    {φ : unitInterval → DevelopingPair (cuspModel a b h).universalCovering.homeomorph} :
    ¬ InducesStructure (cuspModel a b h) (TruncatedCusp.boundaryTori h)
      ((TruncatedCusp.flip h).trans (TruncatedCusp.homeomorphInterior h)) m l φ d := by
  intro hφ
  obtain ⟨C, hC, hN⟩ := hφ.exists_isCuspNeighbourhood 0
  obtain ⟨r, hr, rfl⟩ := (CuspSanity.isCuspNeighbourhood_iff_of_isTranslationLattice
    (fun _ => mem_closure_pair_translation_iff) h C).1 hC
  let x : TruncatedCusp a b h := TruncatedCusp.torus 1
  have hx (z) : TruncatedCusp.height h (TruncatedCusp.torus z : TruncatedCusp a b h).val = 1 :=
    (TruncatedCusp.mem_boundary_iff _).1 (TruncatedCusp.range_torus.subset ⟨z, rfl⟩)
  have hτ (τ : unitInterval) :
      TruncatedCusp.height h (TruncatedCusp.collapse (x, τ)).val = 1 / (2 - τ) := by
    refine (TruncatedCusp.height_proj _).trans ?_
    rw [Hyperbolic.UpperHalfSpace.compress_t,
      show ((cuspModel a b h).liftPoint x.val).t = 1 from hx 1, unitInterval.coe_symm_eq]
    ring_nf
  have hc : Filter.Tendsto (fun τ => TruncatedCusp.collapse (x, τ)) (𝓝[≠] 1) (𝓝 x) :=
    ((TruncatedCusp.collapse.continuous.comp (.prodMk_right x)).tendsto' 1 x
      (TruncatedCusp.collapse_one x)).mono_left nhdsWithin_le_nhds
  have hr1 : 1 / (r + 1) < TruncatedCusp.height h x.val := by
    rw [hx, div_lt_one (by linarith)]
    linarith
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := (((hc.eventually (mem_nhdsSet_iff_forall.1 hN x ⟨1, rfl⟩)).and
    (hc.eventually ((TruncatedCusp.continuous_height.comp TruncatedCusp.continuous_val).tendsto x
      |>.eventually_const_lt hr1))).and self_mem_nhdsWithin).exists
  rcases h1 with ⟨z, hz⟩ | ⟨_, ⟨p, hp, rfl⟩, hp'⟩
  · refine h3 (Subtype.ext ?_)
    have h4 := (hx z).symm.trans ((congrArg (fun y : TruncatedCusp a b h =>
      TruncatedCusp.height h y.val) hz).trans (hτ τ))
    rw [eq_comm, div_eq_one_iff_eq (by linarith [τ.2.2])] at h4
    exact by simpa using (by linarith : (τ : ℝ) = 1)
  · rw [← hp'] at h2
    exact (h2.trans_eq (TruncatedCusp.height_incl_flip p)).not_ge
      (one_div_le_one_div_of_le (by linarith) (add_le_add_left hp 1))

end Cusp

end Published2.HyperbolicDeformation.InducedStructureSanity
