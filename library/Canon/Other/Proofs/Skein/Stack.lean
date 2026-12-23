import Canon.Other.Proofs.Lemmas.Skein.Heights

/-!
# Stacking framed links in a thickening

For a manifold `F` the thickening is `F × (0, 1)`. Two framed links in it are stacked by pushing
the first into the upper half and the second into the lower half. Stacking respects isotopy, is
associative up to isotopy, and has the empty link as a unit.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace Skein

/-- The map `(x, t) ↦ (x, (1 + t) / 2)` of the thickening onto its upper half. -/
def raise (p : F × openUnitInterval) : F × openUnitInterval :=
  (p.1, ⟨(1 + p.2) / 2, by obtain ⟨t, h₀, h₁⟩ := p.2; constructor <;> linarith⟩)

/-- The map `(x, t) ↦ (x, t / 2)` of the thickening onto its lower half. -/
def lower (p : F × openUnitInterval) : F × openUnitInterval :=
  (p.1, ⟨p.2 / 2, by obtain ⟨t, h₀, h₁⟩ := p.2; constructor <;> linarith⟩)

/-- The upper half of the unit interval. -/
def upperHalf : Subinterval := ⟨1 / 2, 1, by norm_num, by norm_num, le_rfl⟩

/-- The lower half of the unit interval. -/
def lowerHalf : Subinterval := ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num⟩

omit [TopologicalSpace F] in
lemma raise_eq_vmap : (raise : F × openUnitInterval → _) = upperHalf.vmap F := by
  funext p
  exact Prod.ext rfl (Subtype.ext (show ((1 : ℝ) + p.2) / 2 = 1 / 2 + (1 - 1 / 2) * p.2 by ring))

omit [TopologicalSpace F] in
lemma lower_eq_vmap : (lower : F × openUnitInterval → _) = lowerHalf.vmap F := by
  funext p
  exact Prod.ext rfl (Subtype.ext (show (p.2 : ℝ) / 2 = 0 + (1 / 2 - 0) * p.2 by ring))

lemma contMDiff_raise :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (raise : F × openUnitInterval → _) := by
  rw [raise_eq_vmap]; exact Subinterval.contMDiff_vmap I _

lemma contMDiff_lower :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (lower : F × openUnitInterval → _) := by
  rw [lower_eq_vmap]; exact Subinterval.contMDiff_vmap I _

omit [TopologicalSpace F] in
lemma raise_injective : Function.Injective (raise : F × openUnitInterval → _) := by
  rw [raise_eq_vmap]; exact Subinterval.vmap_injective _

omit [TopologicalSpace F] in
lemma lower_injective : Function.Injective (lower : F × openUnitInterval → _) := by
  rw [lower_eq_vmap]; exact Subinterval.vmap_injective _

lemma injective_mfderiv_raise (p : F × openUnitInterval) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) raise p) := by
  rw [raise_eq_vmap]; exact Subinterval.injective_mfderiv_vmap I _ p

lemma injective_mfderiv_lower (p : F × openUnitInterval) :
    Function.Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) lower p) := by
  rw [lower_eq_vmap]; exact Subinterval.injective_mfderiv_vmap I _ p

omit [TopologicalSpace F] in
lemma disjoint_range_raise_lower :
    Disjoint (Set.range (raise : F × openUnitInterval → _)) (Set.range lower) := by
  rw [raise_eq_vmap, lower_eq_vmap]
  exact (Subinterval.disjoint_range _ _ le_rfl).symm

end Skein

variable [IsManifold I ∞ F]

namespace FramedLink

/-- The stack of two framed links in the thickening `F × (0, 1)`: the first is pushed affinely
into `F × (1/2, 1)` and the second into `F × (0, 1/2)`. Its class is the product in the skein
algebra.

-/
def stack (L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise).union
    (L'.map Skein.contMDiff_lower Skein.lower_injective Skein.injective_mfderiv_lower)
    (L.disjoint_image_map _ _ _ (Skein.disjoint_range_raise_lower.symm.mono_left fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_image.1 hx
      exact Set.mem_range_self _))

end FramedLink

end Canon
