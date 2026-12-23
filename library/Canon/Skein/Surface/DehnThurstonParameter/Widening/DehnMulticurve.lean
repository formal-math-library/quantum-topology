import Canon.Skein.Surface.DehnThurstonParameter

noncomputable section

open Set DehnThurston

namespace SkeinSurfaceDehnThurstonParameter.Widening.DehnMulticurve

/-- The one-pants gluing: `∂_k T` glued to the side `0` of the annulus `k`; the three sides `1` are
left unglued, so all three edges of the dual graph are external. -/
abbrev onePants : PantsGluing where
  Pants := Unit
  Annuli := Fin 3
  glue p := (p.2, 0)
  glue_injective _ _ h := Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst h)

/-- The edge `0` of the one-pants gluing is external: the side `1` of the annulus `0` is glued to
no boundary circle. -/
theorem not_isInternalEdge_zero : ¬onePants.IsInternalEdge 0 := fun hi ↦ by
  obtain ⟨p, hp⟩ := hi 1
  exact absurd (congrArg Prod.snd hp) (by decide : (0 : Fin 2) ≠ 1)

/-- The pair `m = 2`, `t = 0` on every edge is no Dehn parameter of the one-pants gluing: it puts
length `2` on the external edge `0`. -/
theorem two_zero_not_mem_dehnParameters :
    ((fun _ ↦ 2, fun _ ↦ 0) : (Fin 3 → ℕ) × (Fin 3 → ℤ)) ∉ onePants.dehnParameters := by
  intro h
  exact absurd (h.2.2 0 not_isInternalEdge_zero) (by decide)

/-- The point `(e^{iφ(0)}, 0)` of the collar `0` lies on `C(2, 0)` of the one-pants gluing: the
strand of `A(2, 0)` from the first point of `W₂`. -/
theorem mem_dehnMulticurve_two_zero :
    (Quot.mk _ (.inr ⟨0, (Circle.exp (markingAngle 2 0), 0)⟩) : onePants.Surface) ∈
      onePants.dehnMulticurve (fun _ ↦ 2, fun _ ↦ 0) := by
  refine ⟨_, ?_, rfl⟩
  show (Circle.exp (markingAngle 2 0), (0 : unitInterval)) ∈ elementaryAnnulusMulticurve 2 0
  simp only [elementaryAnnulusMulticurve, two_ne_zero, if_false, mem_iUnion, mem_range,
    Prod.mk.injEq]
  refine ⟨0, 0, ?_, rfl⟩
  simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, Fin.val_zero, Nat.cast_zero]

/-- The printed case: `(0, (1, 0, 0))` is a Dehn parameter of the one-pants gluing. -/
theorem zero_one_mem_dehnParameters :
    ((0, ![1, 0, 0]) : (Fin 3 → ℕ) × (Fin 3 → ℤ)) ∈ onePants.dehnParameters :=
  ⟨fun _ ↦ by simp only [Pi.zero_apply, add_zero, Even.zero], fun j _ ↦ by fin_cases j <;> decide,
    fun _ _ ↦ rfl⟩

/-- The printed case: `C(0, (1, 0, 0))` of the one-pants gluing holds the point `(1, 1/2)` of the
collar `0` (the core circle of that collar). -/
theorem mem_dehnMulticurve_zero_one :
    (Quot.mk _ (.inr ⟨0, (1, ⟨1 / 2, by norm_num, by norm_num⟩)⟩) : onePants.Surface) ∈
      onePants.dehnMulticurve (0, ![1, 0, 0]) := by
  refine ⟨_, ?_, rfl⟩
  show ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈
    elementaryAnnulusMulticurve 0 1
  simp only [elementaryAnnulusMulticurve, if_true, mem_iUnion]
  refine ⟨⟨0, by decide⟩, trivial, ?_⟩
  show ((1 / 2 : ℝ)) = (((0 : ℕ) : ℝ) + 1) / (((1 : ℤ).toNat : ℝ) + 1)
  norm_num

/-- qt-def-multicurve-c-m-t-associated-to-a-dehn-parameter: on the one-pants gluing the pair
`m = 2`, `t = 0` is no Dehn parameter, yet `PantsGluing.dehnMulticurve` and
`GluedPantsDecomposition.dehnMulticurve` (at `Φ = id`) are evaluated there and are not empty;
beside it, the printed case `(0, (1, 0, 0))`, a Dehn parameter with nonempty `C`. -/
theorem dehnMulticurve_widening :
    ((fun _ ↦ 2, fun _ ↦ 0) : (Fin 3 → ℕ) × (Fin 3 → ℤ)) ∉ onePants.dehnParameters ∧
      (onePants.dehnMulticurve (fun _ ↦ 2, fun _ ↦ 0)).Nonempty ∧
      (GluedPantsDecomposition.dehnMulticurve ⟨onePants, Homeomorph.refl _⟩
        (fun _ ↦ 2, fun _ ↦ 0)).Nonempty ∧
      ((0, ![1, 0, 0]) : (Fin 3 → ℕ) × (Fin 3 → ℤ)) ∈ onePants.dehnParameters ∧
      (onePants.dehnMulticurve (0, ![1, 0, 0])).Nonempty :=
  ⟨two_zero_not_mem_dehnParameters, ⟨_, mem_dehnMulticurve_two_zero⟩,
    ⟨_, mem_dehnMulticurve_two_zero⟩, zero_one_mem_dehnParameters,
    ⟨_, mem_dehnMulticurve_zero_one⟩⟩

end SkeinSurfaceDehnThurstonParameter.Widening.DehnMulticurve
