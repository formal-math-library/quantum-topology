import Canon.Published3.Hyperbolic.ParabolicGroup
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Tests for the parabolic groups of rank two
-/

namespace Published3.Hyperbolic.ParabolicGroupSanity

open _root_.Hyperbolic

variable (b : Module.Basis (Fin 2) ℝ ℂ)

/-- The group consists of the translations by the integer combinations of the basis, which leave the
heights alone. -/
theorem mem_parabolicGroup_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    g ∈ parabolicGroup b ↔
      ∃ m n : ℤ, ∀ p, (g p).z = p.z + (m * b 0 + n * b 1) ∧ (g p).t = p.t :=
  mem_closure_pair_translation.trans (exists₂_congr fun _ _ =>
    ⟨fun h _ => by rw [h]; exact ⟨rfl, rfl⟩,
      fun h => IsometryEquiv.ext fun p => UpperHalfSpace.ext (h p).1 (h p).2⟩)

/-- The group preserves the orientation of hyperbolic space. -/
theorem parabolicGroup_le : parabolicGroup b ≤ orientationPreserving :=
  closure_pair_translation_le_orientationPreserving _ _

/-- The group is free abelian of rank two. -/
theorem nonempty_mulEquiv : Nonempty (Multiplicative (ℤ × ℤ) ≃* parabolicGroup b) := by
  let f : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    translationHom.comp (AddMonoidHom.toMultiplicative
      ((zmultiplesHom ℂ (b 0)).coprod (zmultiplesHom ℂ (b 1))))
  have hf (x : Multiplicative (ℤ × ℤ)) :
      f x = translation (x.toAdd.1 * b 0 + x.toAdd.2 * b 1) := by
    change translation (x.toAdd.1 • b 0 + x.toAdd.2 • b 1) = _
    simp
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun x hx => ?_
    have h0 := (translation_apply_eq_self_iff _ _).1 (DFunLike.congr_fun ((hf x).symm.trans hx)
      (UpperHalfSpace.mk 0 1 one_pos))
    have h1 := congrArg b.equivFun h0
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_add, map_zsmul, map_zsmul,
      map_zero b.equivFun] at h1
    have h2 : x.toAdd = 0 := Prod.ext (by simpa using congrFun h1 0) (by simpa using congrFun h1 1)
    exact h2
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr ?_)⟩
  ext g
  rw [MonoidHom.mem_range, parabolicGroup, mem_closure_pair_translation]
  exact ⟨fun ⟨x, hx⟩ => ⟨x.toAdd.1, x.toAdd.2, by rw [← hx, hf]⟩,
    fun ⟨m, n, h⟩ => ⟨.ofAdd (m, n), by rw [hf, h]; rfl⟩⟩

end Published3.Hyperbolic.ParabolicGroupSanity
