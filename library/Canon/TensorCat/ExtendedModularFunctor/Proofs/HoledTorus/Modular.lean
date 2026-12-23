/-
A premodular category with a modular functor is modular.
-/
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Lift
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.SeamTwists

/-!
# Modular functors of premodular categories

Let a premodular category have a modular functor, and let `k` be a transparent simple object. Give
the two holes of a torus the labels `k` and its dual. The push of one hole once round the torus is
the quotient of two twists, about curves which are the seams of the torus in another
position. So it acts by a scalar. It is isotopic to a homeomorphism which carries one seam to the
other, so `k` is the unit: the category is modular.

## Main results

* `StatementNotions.HoledTorus.exists_map_push_eq`: the push acts by a scalar.
* `StatementNotions.HoledTorus.isModular_of_extendedModularFunctor`: the category is modular.
-/

open CategoryTheory TensorCat
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FarTopology.ConformalBlocks.Separation (isDiscHomeo_symm)

universe v u

noncomputable section

namespace StatementNotions.HoledTorus

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hC : IsSemisimple C ∧ Finite (TensorCat.SimpleClass C)}

/-- **The push acts by a scalar**: the twists about the images of the two seams of another surface
act alike, when the label of a hole is transparent. -/
theorem exists_map_push_eq {hθ : IsRibbon θ} [IsFusion ℂ C] {T T' : ParametrizedSurface}
    (X' : TwoSeams T') (τ : ExtendedModularFunctor C θ hθ hC) {k : C} (hk : Simple k)
    (hkc : mugerCenter C k) {σ : T'.index ≃ T.index} (K : DiscHomeo σ) {l : T.index → C}
    (hl : l (σ X'.leftHole) = k) {s t : T.surface.carrier ≃ₜ T.surface.carrier}
    (hs : T.IsTwistAlong (K.1 '' X'.firstSeam) s) (ht : T.IsTwistAlong (K.1 '' X'.secondSeam) t)
    {a : DiscHomeo (_root_.Equiv.refl T.index)} (ha : t.trans a.1 = s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : (τ.space T).obj l, τ.map (ofHomeo a) l x = c • x := by
  subst ha
  have conj : ∀ {d : Set T'.surface.carrier} {r : T.surface.carrier ≃ₜ T.surface.carrier},
      T.IsTwistAlong (K.1 '' d) r → T'.IsTwistAlong d ((K.1.trans r).trans K.1.symm) :=
    fun {d r} h => by
      have h' := isTwistAlong_conj (isDiscHomeo_symm K.2) h
      rwa [Homeomorph.symm_symm, ← Set.image_comp, K.1.symm_comp_self, Set.image_id] at h'
  let R : DiscHomeo (_root_.Equiv.refl T.index) := ⟨t, isDiscHomeo_of_isTwistAlong ht⟩
  let S : DiscHomeo (_root_.Equiv.refl T.index) := ⟨t.trans a.1, R.2.trans a.2⟩
  obtain ⟨c, hc, e⟩ := exists_map_twist_eq τ X' (l := fun j => l (σ j)) hk hkc hl
    (s := ⟨_, isDiscHomeo_of_isTwistAlong (conj hs)⟩)
    (t := ⟨_, isDiscHomeo_of_isTwistAlong (conj ht)⟩) (conj hs) (conj ht)
  obtain ⟨p, hp, eS⟩ := exists_map_conj τ K ⟨_, isDiscHomeo_of_isTwistAlong (conj hs)⟩ S
    (Homeomorph.ext fun x => by simp [S])
  obtain ⟨q, hq, eR⟩ := exists_map_conj τ K ⟨_, isDiscHomeo_of_isTwistAlong (conj ht)⟩ R
    (Homeomorph.ext fun x => by simp [R])
  obtain ⟨m, hm, eA⟩ := exists_map_trans τ R a
  refine ⟨m⁻¹ * (p⁻¹ * (c * q)), mul_ne_zero (inv_ne_zero hm) (mul_ne_zero (inv_ne_zero hp)
    (mul_ne_zero hc hq)), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := (τ.map (ofHomeo R) l).surjective x
  obtain ⟨y, rfl⟩ := (τ.map (ofHomeo K) l).surjective z
  have h1 : τ.map (ofHomeo S) l (τ.map (ofHomeo K) l y) =
      m • τ.map (ofHomeo a) l (τ.map (ofHomeo R) l (τ.map (ofHomeo K) l y)) := eA l _
  have h2 : p • τ.map (ofHomeo S) l (τ.map (ofHomeo K) l y) =
      c • q • τ.map (ofHomeo R) l (τ.map (ofHomeo K) l y) :=
    (eS l y).symm.trans ((congrArg (τ.map (ofHomeo K) l) (e y)).trans
      ((_root_.map_smul _ _ _).trans (congrArg (c • ·) (eR l y))))
  rw [mul_smul, eq_inv_smul_iff₀ hm, mul_smul, eq_inv_smul_iff₀ hp, mul_smul]
  exact (congrArg (p • ·) h1).symm.trans h2

/-- **A premodular category with a modular functor is modular.** -/
theorem isModular_of_extendedModularFunctor (hθ : IsPremodular ℂ θ)
    (τ : ExtendedModularFunctor C θ hθ.2 hC) : IsModular ℂ θ := by
  have := hθ.1
  have := hC.1
  have := IsFusion.simple_unit ℂ C
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hθ
    fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).2 ⟨?_,
      (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun k hk hkc => ?_⟩
  · intro h
    obtain ⟨r, hr, hr'⟩ := isTotallyPositive_globalDim ℂ C 0 (by
      rw [hθ.2.globalDim_eq_premodularDim ℂ, h, minpoly.zero, Polynomial.aeval_X])
    exact hr.ne (Complex.ofReal_eq_zero.1 hr'.symm).symm
  obtain ⟨T, T', X, X', σ, K, s, t, ρ, g, a, b, hK, hσl, hσr, hs, ht, hta, hab, hg, h1, h2,
    hkeep, hgl⟩ := exists_push
  classical
  let l : T.index → C := fun j => if j = X.leftHole then k else kᘁ
  have hl : l X.leftHole = k := if_pos rfl
  have hr : l X.rightHole = kᘁ := if_neg X.leftHole_ne_rightHole.symm
  obtain ⟨c, hc, e⟩ := exists_map_push_eq X' τ hk hkc ⟨K, hK⟩ (l := l)
    ((congrArg l hσl).trans hl) hs ht hta
  have eab : ∀ x : (τ.space T).obj l, τ.map (ofHomeo b) l x = τ.map (ofHomeo a) l x := fun x =>
    congrArg (fun q => τ.map ⟨_, q, 0⟩ l x) (Quot.sound hab).symm
  exact nonempty_iso_unit X τ hk hl hr b hc (fun x => (eab x).trans (e x)) hg h1 h2 hkeep hgl

end StatementNotions.HoledTorus

end
