/-
Classes of loops as functionals on circle-valued maps, and linking as a circle-valued map.
-/
import Canon.Other.Proofs.Lemmas.Topology.CirclePathTurn
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop
import Canon.Other.Proofs.Lemmas.Knot.Linking.LoopReparam
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom

/-!
# Classes of loops and their linking

A loop in a space is recorded by the numbers of turns that the maps of the space to `ℝ / ℤ` make
along it: an additive functional on these maps which depends only on the homotopy class of the
loop. The solid angle of a closed curve in space is such a map on its complement, and its turns
along a loop are the linking number.

## Main definitions

* `StableMappingClass.IsLoop γ`: a continuous map of the line of period one;
* `StableMappingClass.winding h γ`: the turns of `h` along `γ`;
* `StableMappingClass.loopClass hγ`: the functional `h ↦ winding h γ`;
* `StableMappingClass.angleMap hγ hp`: the solid angle of a closed curve off it.

## Main results

* `StableMappingClass.winding_eq_zero_of_lift`: a map with a real lift has no turns;
* `StableMappingClass.winding_angleMap`: the turns of the solid angle are the linking number.
-/

noncomputable section

open Set Function MeasureTheory

namespace StableMappingClass

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map of the line of period one. -/
structure IsLoop (γ : ℝ → X) : Prop where
  continuous : Continuous γ
  periodic : Periodic γ 1

/-- The image of a loop under a continuous map is a loop. -/
theorem IsLoop.map {γ : ℝ → X} (hγ : IsLoop γ) {f : X → Y} (hf : Continuous f) :
    IsLoop (f ∘ γ) :=
  ⟨hf.comp hγ.continuous, fun t => congrArg f (hγ.periodic t)⟩

/-- The turns of a map to `ℝ / ℤ` along a loop. -/
def winding (h : C(X, AddCircle (1 : ℝ))) (γ : ℝ → X) : ℤ :=
  ⌊Canon.pathTurn (h ∘ γ)⌋

variable {γ : ℝ → X} {h h' : C(X, AddCircle (1 : ℝ))}

/-- The turns along a loop are the change of any lift over a period. -/
theorem cast_winding_eq_of_lift (hγ : IsLoop γ) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hl : ∀ t, (θ t : AddCircle (1 : ℝ)) = h (γ t)) : (winding h γ : ℝ) = θ 1 - θ 0 := by
  have hc : Continuous (h ∘ γ) := h.continuous.comp hγ.continuous
  have hp := Canon.pathTurn_eq hc hθ.continuousOn fun t _ => hl t
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((θ 1 - θ 0 : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [AddCircle.coe_sub, hl, hl, show γ 1 = γ 0 by simpa using hγ.periodic 0, sub_self])
  rw [winding, hp, ← hn]
  simp

/-- The sum of two maps turns as often as both. -/
theorem winding_add (hγ : IsLoop γ) : winding (h + h') γ = winding h γ + winding h' γ := by
  obtain ⟨θ, hθ, hl⟩ := Canon.exists_addCircle_lift (h.continuous.comp hγ.continuous)
  obtain ⟨η, hη, hl'⟩ := Canon.exists_addCircle_lift (h'.continuous.comp hγ.continuous)
  have e := cast_winding_eq_of_lift (h := h + h') hγ (hθ.add hη) fun t => by
    show ((θ t + η t : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, hl, hl']
    rfl
  have e₁ := cast_winding_eq_of_lift hγ hθ hl
  have e₂ := cast_winding_eq_of_lift hγ hη hl'
  have : (winding (h + h') γ : ℝ) = (winding h γ + winding h' γ : ℤ) := by
    push_cast
    simp only [Pi.add_apply] at e
    linarith
  exact_mod_cast this

/-- A map with a real lift has no turns along any loop. -/
theorem winding_eq_zero_of_lift (hγ : IsLoop γ) (R : X → ℝ) (hR : Continuous R)
    (hl : ∀ x, (R x : AddCircle (1 : ℝ)) = h x) : winding h γ = 0 := by
  have e := cast_winding_eq_of_lift hγ (hR.comp hγ.continuous) fun t => hl (γ t)
  rw [comp_apply, comp_apply, show γ 1 = γ 0 by simpa using hγ.periodic 0, sub_self] at e
  exact_mod_cast e

/-- The class of a loop: the functional that sends a map to `ℝ / ℤ` to its turns along it. -/
def loopClass (hγ : IsLoop γ) : C(X, AddCircle (1 : ℝ)) →+ ℤ :=
  AddMonoidHom.mk' (fun h => winding h γ) fun _ _ => winding_add hγ

@[simp] theorem loopClass_apply (hγ : IsLoop γ) (h : C(X, AddCircle (1 : ℝ))) :
    loopClass hγ h = winding h γ := rfl

/-- Loops joined by a homotopy of loops have the same class. -/
theorem winding_eq_of_homotopy {Γ : ℝ → ℝ → X} (hΓ : Continuous (uncurry Γ))
    (hp : ∀ u, Periodic (Γ u) 1) (h : C(X, AddCircle (1 : ℝ))) :
    winding h (Γ 0) = winding h (Γ 1) := by
  have hl : ∀ u, IsLoop (Γ u) := fun u =>
    ⟨hΓ.comp (continuous_const.prodMk continuous_id), hp u⟩
  obtain ⟨θ, hθ, hθl⟩ := Canon.exists_addCircle_lift (h.continuous.comp (hl 0).continuous)
  obtain ⟨η, hη, hηl⟩ := Canon.exists_addCircle_lift (h.continuous.comp (hl 1).continuous)
  have e := Canon.lift_sub_eq_of_homotopy (G := fun u t => h (Γ u t)) (h.continuous.comp hΓ)
    (fun u => congrArg h (by simpa using hp u 0)) hθ hη hθl hηl
  rw [← cast_winding_eq_of_lift (hl 0) hθ hθl, ← cast_winding_eq_of_lift (hl 1) hη hηl] at e
  exact_mod_cast e

/-- The turns of a pulled back map are those along the image loop. -/
theorem winding_comp (f : C(X, Y)) (g : C(Y, AddCircle (1 : ℝ))) :
    winding (g.comp f) γ = winding g (f ∘ γ) := rfl

/-! ### The solid angle of a closed curve -/

variable {K δ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The solid angle of a closed curve, off it, in turns. -/
def angleMap (hK : ContDiff ℝ 1 K) (hKp : Periodic K 1) :
    C(↥(range K)ᶜ, AddCircle (1 : ℝ)) where
  toFun x := Canon.GaussIntegral.solidAngle K x
  continuous_toFun := continuous_iff_continuousAt.2 fun x =>
    (Canon.GaussIntegral.continuousAt_solidAngle hK hKp fun s e => x.2 ⟨s, e⟩).comp
      continuous_subtype_val.continuousAt

/-- Along a loop of class `C¹` the turns of the solid angle are the linking number. -/
theorem winding_angleMap (h : Canon.AreDisjointLoops K δ)
    {ℓ : ℝ → ↥(range K)ᶜ} (hℓ : IsLoop ℓ) (e : ∀ t, (ℓ t : EuclideanSpace ℝ (Fin 3)) = δ t) :
    winding (angleMap h.contDiff_left h.periodic_left) ℓ = Canon.loopLinking K δ := by
  have hJ := Canon.GaussIntegral.continuous_inner_integral h.contDiff_left h.contDiff_right
    h.apply_ne
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (Canon.GaussIntegral.solidAngle K (δ 0))
  have hθ : Continuous fun t : ℝ => c +
      (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, Canon.GaussIntegral.density K δ s u) /
        (4 * Real.pi) := by
    have := intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
      (μ := volume)
    fun_prop
  have ew := cast_winding_eq_of_lift (h := angleMap h.contDiff_left h.periodic_left) hℓ hθ
    fun t => by
      show _ = Canon.GaussIntegral.solidAngle K (ℓ t)
      rw [e, Canon.GaussIntegral.solidAngle_comp_loop h, AddCircle.coe_add]
      exact congrArg (· + _) hc
  rw [Canon.loopLinking_eq_linkingNumber h]
  have : (winding (angleMap h.contDiff_left h.periodic_left) ℓ : ℝ) =
      (Canon.linkingNumber h : ℝ) := by
    rw [ew, Canon.linkingNumber_cast h, Canon.gaussLinkingIntegral_eq_density]
    simp [div_eq_mul_inv, mul_comm]
  exact_mod_cast this

end StableMappingClass
