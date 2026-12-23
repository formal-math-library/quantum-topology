/-
Tests for generalized Dehn surgery ends.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Published2.HyperbolicDeformation.SurgeryEnd

/-!
# Tests for generalized Dehn surgery ends

* The complex lengths `u` and `v` of the meridian and the longitude are linearly independent over
  `ℝ` and unique up to a common sign, and their real parts are translation distances.
* An end has the generalized Dehn surgery coefficient `(x, y)` exactly when it is a surgery end with
  `x u + y v = 2 π i`.
* The deformed model of a cusp has a surgery end. A cusp of the complete structure is none, and
  neither is an end of which the first element is not a generator.
-/

namespace Published2.HyperbolicDeformation.SurgeryEndSanity

open Hyperbolic

section General

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph}
  {m l : S.Γ} {u v u' v' : ℂ}

/-- The complex lengths of the meridian and the longitude are linearly independent over `ℝ`. -/
theorem linearIndependent (h : IsSurgeryEnd P m l u v) : LinearIndependent ℝ ![u, v] :=
  h.2.linearIndependent h.1

/-- The holonomies of the meridian and the longitude are not both trivial. -/
theorem hol_ne_one (h : IsSurgeryEnd P m l u v) : P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
      {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {c : ℂ}, f = 1 →
      (∀ p, f (g • p) = g • Hyperbolic.UpperHalfSpace.axial c p) → Complex.exp c = 1 := by
    intro f g c hf hg
    subst hf
    have h1 := smul_left_cancel g (hg (Hyperbolic.UpperHalfSpace.mk 1 1 one_pos))
    simpa [Hyperbolic.UpperHalfSpace.axial_z] using (congrArg Hyperbolic.UpperHalfSpace.z h1).symm
  obtain ⟨g, hg⟩ := h.2.hasAxisLengths
  exact not_exp_eq_one_and_of_linearIndependent (linearIndependent h)
    ⟨key hcon.1 fun p => (hg p).1, key hcon.2 fun p => (hg p).2⟩

/-- Link with `Hyperbolic.DevelopingPair.HasDehnSurgeryCoefficient`. The end has the coefficient
`(x, y)` exactly when it is a surgery end with `x u + y v = 2 π i`. -/
theorem hasDehnSurgeryCoefficient_coe_iff (x y : ℝ) :
    P.HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ) ↔
      ∃ u v, IsSurgeryEnd P m l u v ∧ x * u + y * v = 2 * Real.pi * Complex.I := by
  constructor
  · rintro ⟨hg, ⟨h, -⟩ | ⟨a, b, u, v, hd, -, h, huv⟩⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (OnePoint.coe_injective hd)
      exact ⟨u, v, ⟨hg, h⟩, huv⟩
  · rintro ⟨u, v, h, huv⟩
    exact ⟨h.1, Or.inr ⟨x, y, u, v, rfl, hol_ne_one h, h.2, huv⟩⟩

/-- The complex lengths are unique up to the direction of the geodesic. -/
theorem eq_or_eq_neg (h : IsSurgeryEnd P m l u v) (h' : IsSurgeryEnd P m l u' v') :
    u' = u ∧ v' = v ∨ u' = -u ∧ v' = -v := by
  obtain ⟨g, L, hL, rfl, rfl⟩ := h.2.exists_isComplexLength h.1 (hol_ne_one h)
  obtain ⟨g', L', hL', rfl, rfl⟩ := h'.2.exists_isComplexLength h'.1 (hol_ne_one h')
  rcases hL.eq_or_eq_neg hL' with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- The other direction of the geodesic. -/
theorem neg (h : IsSurgeryEnd P m l u v) : IsSurgeryEnd P m l (-u) (-v) :=
  ⟨h.1, h.2.neg⟩

/-- The real part of the complex length `u` is the distance by which the holonomy of `m` translates
along the geodesic: it moves no point by less. -/
theorem abs_re_le_dist (h : IsSurgeryEnd P m l u v) (p : Hyperbolic.UpperHalfSpace) :
    |u.re| ≤ dist p (P.hol m p) := by
  obtain ⟨g, hg⟩ := h.2.hasAxisLengths
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  rw [(hg q).1, dist_smul]
  exact Hyperbolic.UpperHalfSpace.abs_re_le_dist_axial u q

/-- Non-example. A cusp of the complete structure is no surgery end. -/
theorem not_isSurgeryEnd_developingPair : ¬ IsSurgeryEnd S.developingPair m l u v := by
  intro h
  obtain ⟨g, a, b, -, hm, hl, -⟩ := h.1
  have h1 := h.2.hol_eq_one_of_hasFixedPointLogs_zero ⟨g, a, b, fun p => by
    rw [Hyperbolic.UpperHalfSpace.axial_zero]
    exact ⟨hm p, hl p⟩⟩
  exact (hol_ne_one h).elim (fun h2 => h2 h1.1) fun h2 => h2 h1.2

/-- Non-example. The square of an element and another element never generate the group of an end. -/
theorem not_isSurgeryEnd_sq (P : DevelopingPair S.homeomorph) (m l : S.Γ) (u v : ℂ) :
    ¬ IsSurgeryEnd P (m ^ 2) l u v :=
  fun h => CompleteStructure.not_isCuspGenerators_sq m l h.1

end General

/-- Example. The quotient of `H³` by the translations by `a` and `b` has, for each `w ≠ 0`, a
deformed structure whose end is a surgery end with the complex lengths `w a` and `w b`. -/
theorem isSurgeryEnd_cuspDeformation {a b w : ℂ} (h : LinearIndependent ℝ ![a, b]) (hw : w ≠ 0)
    (hΓ : ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, ∀ p : Hyperbolic.UpperHalfSpace,
      γ p = Hyperbolic.UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    IsSurgeryEnd (DevelopingPair.cuspDeformation hΓ w)
      ⟨translation a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
      ⟨translation b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ (w * a) (w * b) :=
  ⟨CompleteStructure.isCuspGenerators_of_translations (translation_apply a) (translation_apply b) h
      fun _ hγ => hγ,
    DevelopingPair.isTubeEnd_cuspDeformation hΓ (translation_apply a) (translation_apply b) hw⟩

/-- Non-example. The translation by `2 a` and another element of this group do not generate the
group of the end. -/
theorem not_isSurgeryEnd_cuspModel_sq {a b : ℂ} (h : LinearIndependent ℝ ![a, b])
    (P : DevelopingPair (cuspModel a b h).homeomorph) (l : (cuspModel a b h).Γ) (u v : ℂ) :
    ¬ IsSurgeryEnd P
      (⟨translation a, Subgroup.subset_closure (Set.mem_insert _ _)⟩ ^ 2 : (cuspModel a b h).Γ)
      l u v :=
  not_isSurgeryEnd_sq P _ l u v

end Published2.HyperbolicDeformation.SurgeryEndSanity
