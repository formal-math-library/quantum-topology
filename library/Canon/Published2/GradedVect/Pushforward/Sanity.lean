import Canon.Published2.GradedVect.Pushforward
import Canon.TensorCat.VecG.Untwisted.Sanity

/-!
# Tests for the pushforward of graded vector spaces
-/

namespace Published2.GradedVect.PushforwardTests

open CategoryTheory MonoidalCategory TensorCat UntwistedVecGSanity VecGSanity

universe u v₁ v₂ v₃

variable (k : Type u) [CommRing k] {H : Type v₁} [Group H] {K : Type v₂} [Group K]
  {L : Type v₃} [Group L]

/-- The one-dimensional space `δ_h` in degree `h` becomes the space `δ_{f h}`. -/
theorem pushforward_single (f : H →* K) (h : H) :
    (pushforward k f).obj (VecG.single k 1 h) = VecG.single k 1 (f h) :=
  rfl

/-- The spaces `δ_h` and `δ_{h'}` become isomorphic exactly when `f h = f h'`. -/
theorem pushforward_delta_iso_iff [Nontrivial k] (f : H →* K) (h h' : H) :
    Nonempty ((pushforward k f).obj (delta k H h) ≅ (pushforward k f).obj (delta k H h')) ↔
      f h = f h' :=
  delta_iso_iff k K (f h) (f h')

variable {k}

/-- The linear map of a morphism does not change, and the space of the vectors of degree `g` is
spanned by the vectors that had a degree `h` with `f h = g`. -/
theorem pushforward_component (f : H →* K) {X Y : UntwistedVecG k H} (φ : X ⟶ Y) (g : K) :
    toLin ((pushforward k f).map φ) = toLin φ ∧
      component ((pushforward k f).obj X) g = ⨆ h : {h : H // f h = g}, component X h := by
  have key (v : X.ι → k) (hv : ∀ i, f (X.deg i) ≠ g → v i = 0) :
      v ∈ ⨆ h : {h : H // f h = g}, component X h := by
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : f (X.deg i) = g
    · exact Submodule.mem_iSup_of_mem ⟨X.deg i, hi⟩ fun j hj =>
        Pi.single_eq_of_ne (fun e => hj (congrArg X.deg e)) _
    · rw [hv i hi, Pi.single_zero]
      exact Submodule.zero_mem _
  exact ⟨rfl, le_antisymm key
    (iSup_le fun h v hv i hi => hv i fun e => hi ((congrArg f e).trans h.2))⟩

/-- The functor of the identity homomorphism is the identity functor, and the functor of a composite
is the composite of the functors. -/
theorem pushforward_comp (f : H →* K) (g : K →* L) :
    pushforward k (MonoidHom.id H) = 𝟭 (UntwistedVecG k H) ∧
      pushforward k (g.comp f) = pushforward k f ⋙ pushforward k g :=
  ⟨rfl, rfl⟩

private theorem mat_pushμ {ω : groupCohomology.mulCocycles₃ H kˣ}
    {ω' : groupCohomology.mulCocycles₃ K kˣ} (φ : VecG.CocycleHom ω ω') (X Y : VecG k ω)
    (p q : X.ι × Y.ι) : VecG.mat (VecG.pushμ φ X Y).hom p q = if p = q then 1 else 0 := by
  rw [VecG.pushμ_hom_eq]
  rfl

/-- In the bases of pairs of basis vectors, the isomorphism `f_* V ⊗ f_* W ≅ f_* (V ⊗ W)` has the
identity matrix. -/
theorem mat_μ (f : H →* K) (X Y : UntwistedVecG k H) (p q : X.ι × Y.ι) :
    VecG.mat (Functor.LaxMonoidal.μ (pushforward k f) X Y) p q = if p = q then 1 else 0 :=
  mat_pushμ ⟨f, fun _ _ _ => rfl⟩ X Y p q

end Published2.GradedVect.PushforwardTests
