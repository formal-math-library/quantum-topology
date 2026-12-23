import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreProjectionCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.Fractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopShift
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistCofibre
import Mathlib.Algebra.Module.CharacterModule

/-!
# Classes of degree one seen by an Anderson dual

The projection of the fibre of the projection of the exponential is, two degrees up, a map from
the suspended character dual to the suspended twice Anderson dual whose fibre has the complex
numbers in degree one. Every class of degree one that is not zero is moved to a nonzero class of
the source of this map, as characters separate the points of a group.

## Main results

* `Canon.StableHomotopy.IsAndersonDual.exists_detecting_projection`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum

namespace Spectrum

/-- Shifting by `j` and then by one is shifting by `j + 1`. -/
def shiftShiftIso (E : Spectrum) (j : ℕ) : (E.shift j).shift 1 ≅ E.shift ((j + 1 : ℕ) : ℤ) where
  hom :=
    { app := fun n => (E.levelCast (show j + (1 + n) = j + 1 + n by omega) :)
      map_base := fun n => E.levelCast_base (show j + (1 + n) = j + 1 + n by omega)
      comm := fun n => E.levelCast_structureMap (show j + (1 + n) = j + 1 + n by omega)
        (show j + (1 + (n + 1)) = j + 1 + (n + 1) by omega) }
  inv :=
    { app := fun n => (E.levelCast (show j + 1 + n = j + (1 + n) by omega) :)
      map_base := fun n => E.levelCast_base (show j + 1 + n = j + (1 + n) by omega)
      comm := fun n => E.levelCast_structureMap (show j + 1 + n = j + (1 + n) by omega)
        (show j + 1 + (n + 1) = j + (1 + (n + 1)) by omega) }
  hom_inv_id := Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    have : ∀ {a b : ℕ} (h : a = b) (h' : b = a) (y : E.space a),
        E.levelCast h' (E.levelCast h y) = y := by
      intro a b h _ y; subst h; rfl
    exact this (show j + (1 + n) = j + 1 + n by omega) (by omega) x)
  inv_hom_id := Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    have : ∀ {a b : ℕ} (h : a = b) (h' : b = a) (y : E.space a),
        E.levelCast h' (E.levelCast h y) = y := by
      intro a b h _ y; subst h; rfl
    exact this (show j + 1 + n = j + (1 + n) by omega) (by omega) x)

/-- An isomorphism of the stable homotopy category is one to one on stable homotopy. -/
theorem inducedMap_injective_of_iso {E F : Spectrum}
    (i : stableEquivalences.Q.obj E ≅ stableEquivalences.Q.obj F) (k : ℤ) :
    Function.Injective (inducedMap i.hom k) :=
  ((stableHomotopyFunctor k).mapIso i).toEquiv.injective

/-- The suspension of a class acts on stable homotopy as the class one degree down. -/
theorem ofShift_inducedMap_suspensionClasses {A B : Spectrum} (u : HomotopyClasses A B) (k : ℤ)
    (z : (A.shift 1).StableHomotopyGroup k) :
    B.ofShift 1 k (inducedMap (suspensionClasses.map u) k z) =
      inducedMap u (k - ((1 : ℕ) : ℤ)) (A.ofShift 1 k z) := by
  obtain ⟨A', s, f, hs, hu⟩ := exists_roof u
  obtain ⟨z, rfl⟩ := (shiftMap_mem hs 1 k).2 z
  have e : ∀ {X Y : Spectrum} (φ : X ⟶ Y),
      suspensionClasses.map (stableEquivalences.Q.map φ) =
        stableEquivalences.Q.map (shiftMap φ 1) := fun φ => Category.id_comp _
  have e' := congrArg suspensionClasses.map hu
  rw [Functor.map_comp, e, e] at e'
  calc B.ofShift 1 k (inducedMap (suspensionClasses.map u) k (stableHomotopyMap (shiftMap s 1) k z))
      = B.ofShift 1 k (stableHomotopyMap (shiftMap f 1) k z) := by
        rw [← inducedMap_Q (shiftMap s 1)]
        exact congrArg _ ((inducedMap_comp _ _ k z).symm.trans
          ((congrArg (fun v => inducedMap v k z) e').trans (inducedMap_Q _ k z)))
    _ = inducedMap u _ (A.ofShift 1 k (stableHomotopyMap (shiftMap s 1) k z)) := by
        rw [ofShift_shiftMap, ofShift_shiftMap, ← inducedMap_Q s, ← inducedMap_comp, hu,
          inducedMap_Q]

end Spectrum

/-- Characters with values in the nonzero complex numbers separate the points of a group. -/
theorem exists_unitsCharacter_apply_ne_zero {A : Type} [AddCommGroup A] {a : A} (ha : a ≠ 0) :
    ∃ χ : A →+ Additive ℂˣ, χ a ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  let f : ℚ →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun q => Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero (q * (2 * Real.pi * Complex.I)))))
    fun p q => Additive.toMul.injective (Units.ext (by
      simp [add_mul, Complex.exp_add]))
  have hf : ∀ q, f q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := fun q => by
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (by simpa [f] using h')
      have := mul_right_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hn
      exact ⟨n, by exact_mod_cast (show ((n • (1 : ℚ) : ℚ) : ℂ) = q by simpa using this.symm)⟩
    · rintro ⟨n, rfl⟩
      refine Additive.toMul.injective (Units.ext ?_)
      simp [f, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨(QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) f fun q hq => (hf q).2 hq).comp c,
    fun h => hc ?_⟩
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c a)
  change QuotientAddGroup.lift _ f (fun q hq => (hf q).2 hq) (c a) = 0 at h
  rw [← hq] at h
  rw [← hq]
  exact (QuotientAddGroup.eq_zero_iff q).2 ((hf q).1 h)

namespace IsAndersonDual

/-- For an Anderson dual `J` and a nonzero class of degree one there are a map to a spectrum
isomorphic to `J` suspended twice, whose fibre has no class of order two in degree one, and a class
of maps to its source that does not kill the given class. -/
theorem exists_detecting_projection {J : Spectrum} (hJ : IsAndersonDual J) (W : Spectrum)
    {x : W.StableHomotopyGroup 1} (hx : x ≠ 0) :
    ∃ (E F : Spectrum) (δ : E ⟶ F) (χ : HomotopyClasses W E)
      (_ : stableEquivalences.Q.obj F ≅ stableEquivalences.Q.obj (J.shift ((1 : ℕ) + 1))),
      (∀ d : (homotopyFibre δ).StableHomotopyGroup 1, d + d = 0 → d = 0) ∧
        inducedMap χ 1 x ≠ 0 := by
  obtain ⟨H, K, e, ι, θ, hH, hK, -, ⟨i⟩⟩ := hJ
  obtain ⟨-, ⟨v⟩⟩ := nonempty_loopEquivalence
  let p := fibreProjection e
  let δ₀ := fibreProjection p
  let r : homotopyFibre δ₀ ⟶ H.loop := fibreToCofibreLoop δ₀ ≫ loopMap (cofibreFibreDesc p)
  have hr : stableEquivalences r :=
    MorphismProperty.comp_mem _ _ _ (fibreToCofibreLoop_mem δ₀)
      (loopMap_mem (cofibreFibreDesc_mem p))
  let R : homotopyFibre p ⟶ K.loop := fibreToCofibreLoop p ≫ loopMap (cofibreFibreDesc e)
  have hR : stableEquivalences R :=
    MorphismProperty.comp_mem _ _ _ (fibreToCofibreLoop_mem p)
      (loopMap_mem (cofibreFibreDesc_mem e))
  have : IsIso (stableEquivalences.Q.map R) := MorphismProperty.Q_inverts _ R hR
  let toE : stableEquivalences.Q.obj (((homotopyFibre p).shift 1).shift 1) ≅
      stableEquivalences.Q.obj (K.shift 1) :=
    suspensionClasses.mapIso (suspensionClasses.mapIso (asIso (stableEquivalences.Q.map R)) ≪≫
      v.app (stableEquivalences.Q.obj K))
  let z := inducedMap (v.app (stableEquivalences.Q.obj W)).inv 1 x
  have hz : z ≠ 0 := fun h => hx (inducedMap_injective_of_iso
    (v.app (stableEquivalences.Q.obj W)).symm 1 (h.trans (inducedHom _ 1).map_zero.symm))
  let T := W.loop
  have hz' : T.ofShift 1 1 z ≠ 0 := fun h => hz ((T.shiftHomotopyEquiv 1 1).injective
    (h.trans (AddMonoidHom.mk' (T.ofShift 1 1) ofShift_add).map_zero.symm))
  have key : ∀ (k : ℤ), k = 0 → ∀ a : T.StableHomotopyGroup k, a ≠ 0 →
      ∃ u : HomotopyClasses T K, inducedMap u k a ≠ 0 := by
    rintro k rfl a ha
    obtain ⟨χ, hχ⟩ := exists_unitsCharacter_apply_ne_zero ha
    obtain ⟨u, -, hu⟩ := (hK.2 T).surjOn (show T.IsAdditive 0 χ from fun n m h f g =>
      (congrArg χ (mk_add_mk h f g).symm).trans (χ.map_add _ _))
    refine ⟨u, fun h => hχ ?_⟩
    rw [← congrFun hu a]
    exact (congrArg θ h).trans hK.1.toAddMonoidHom.map_zero
  obtain ⟨u, hu⟩ := key _ (by norm_num) _ hz'
  refine ⟨_, _, shiftMap (shiftMap δ₀ 1) 1,
    (v.app (stableEquivalences.Q.obj W)).inv ≫ suspensionClasses.map u ≫ toE.inv,
    suspensionClasses.mapIso (suspensionClasses.mapIso i.symm) ≪≫
      stableEquivalences.Q.mapIso (shiftShiftIso J 1), fun d hd => ?_, fun h => hu ?_⟩
  · let T₀ := homotopyFibre δ₀
    let φ : (homotopyFibre (shiftMap (shiftMap δ₀ 1) 1)).StableHomotopyGroup 1 →+
        H.StableHomotopyGroup (1 - ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1) :=
      (AddMonoidHom.mk' (H.loopHomotopyEquiv _) fun a b => loopHomotopyEquiv_add a b).comp
        ((stableHomotopyHom r _).comp ((AddMonoidHom.mk' (T₀.ofShift 1 _)
            fun a b => ofShift_add a b).comp
          (AddMonoidHom.mk' ((T₀.shift 1).ofShift 1 1) fun a b => ofShift_add (E := T₀.shift 1) a b)))
    have hφ : Function.Injective φ :=
      (H.loopHomotopyEquiv _).injective.comp ((hr _).1.comp
        ((T₀.shiftHomotopyEquiv 1 _).injective.comp ((T₀.shift 1).shiftHomotopyEquiv 1 1).injective))
    have htf : ∀ k : ℤ, k = 0 → ∀ a : H.StableHomotopyGroup k, a + a = 0 → a = 0 := by
      rintro k rfl a ha
      refine hH.2.1.1 (Eq.trans ?_ hH.1.toAddMonoidHom.map_zero.symm)
      have h2 : ι a + ι a = 0 :=
        (hH.1.map_add a a).symm.trans ((congrArg ι ha).trans hH.1.toAddMonoidHom.map_zero)
      linear_combination h2 / 2
    refine hφ ((htf _ (by norm_num) _ ?_).trans (map_zero φ).symm)
    rw [← map_add, hd, map_zero]
  · replace h : inducedMap toE.inv 1 (inducedMap (suspensionClasses.map u) 1 z) = 0 :=
      ((inducedMap_comp _ _ 1 z).symm.trans (inducedMap_comp _ _ 1 x).symm).trans h
    have h' : inducedMap (suspensionClasses.map u) 1 z = 0 :=
      inducedMap_injective_of_iso toE.symm 1 (h.trans (inducedHom _ 1).map_zero.symm)
    exact (ofShift_inducedMap_suspensionClasses u 1 z).symm.trans
      ((congrArg (K.ofShift 1 1) h').trans
        (AddMonoidHom.mk' (K.ofShift 1 1) ofShift_add).map_zero)

end IsAndersonDual

end StableHomotopy

end Canon
