import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.Fractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductLocalization
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory
import Canon.Other.Proofs.StableHomotopy.SpherePartition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Existence of the inclusion of real structures `IZ(1)^γ → HC`

The complex numbers with conjugation are the sum of the reals with the trivial involution and of
the imaginary reals with minus one, and as additive groups both copies are `ℂ`. So `Σ^(n+1) HC`
with its conjugation is modelled by the product of a shift of `HC` with trivial action and of its
twist by `γ`, and the twist of the map `IZ(1) → HC` gives the inclusion into the second factor.
As this map is one of the stable homotopy category, it is first made honest on a source that is
equivalent to `IZ(1)`, and the cone moves it back.

## Main results

* `Canon.StableHomotopy.IsAndersonDual.exists_isRealExponentialInclusion`: every Anderson dual has
  a real exponential inclusion in every degree.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

/-- After a stable equivalence of its source, an Anderson dual maps to the Eilenberg–MacLane
spectrum of `ℂ` by a map that is one to one onto `2πi ℤ` on zeroth stable homotopy. -/
theorem IsAndersonDual.exists_periodMap {J : Spectrum} (hJ : IsAndersonDual J) :
    ∃ (H X : Spectrum) (ι : H.StableHomotopyGroup 0 → ℂ) (s : X ⟶ J) (f : X ⟶ H),
      IsEilenbergMacLane ℂ H ι ∧ stableEquivalences s ∧
        Function.Injective (ι ∘ stableHomotopyMap f 0) ∧
          Set.range (ι ∘ stableHomotopyMap f 0) = (IsRealExponentialInclusion.twistedIntegers : Set ℂ) := by
  obtain ⟨H, K, e, ι, θ, hH, hK, he, ⟨j⟩⟩ := hJ
  obtain ⟨X, s, f, hs, hf⟩ := Spectrum.exists_roof (j.hom ≫ stableEquivalences.Q.map (fibreProjection e))
  let g : X.StableHomotopyGroup 0 → (homotopyFibre e).StableHomotopyGroup 0 :=
    fun c => inducedMap j.hom 0 (stableHomotopyMap s 0 c)
  have hg : Function.Bijective g :=
    (((stableHomotopyFunctor 0).mapIso j).toEquiv.bijective).comp (hs 0)
  have hfg : ι ∘ stableHomotopyMap f 0 = (ι ∘ stableHomotopyMap (fibreProjection e) 0) ∘ g :=
    funext fun c => congrArg ι (by
      rw [← inducedMap_Q f, ← hf, inducedMap_comp, inducedMap_Q, inducedMap_comp, inducedMap_Q])
  refine ⟨H, X, ι, s, f, hH, hs, ?_, ?_⟩ <;> rw [hfg]
  · exact (hH.2.1.1.comp (injective_fibreProjection_zeroth e
      (subsingleton_of_characters (fun B => (hK.2 B).injOn) one_pos))).comp hg.1
  rw [hg.2.range_comp]
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨d, rfl⟩
    have h := he (stableHomotopyMap (fibreProjection e) 0 d)
    rw [stableHomotopyMap_fibreProjection,
      show θ 0 = 0 from hK.1.toAddMonoidHom.map_zero] at h
    obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 (h.symm.trans (by simp))
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨l, by rw [zsmul_eq_mul]; exact hl.symm⟩
  · obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    obtain ⟨x, hx⟩ := hH.2.1.2 (l • (2 * Real.pi * Complex.I))
    have hex : θ (stableHomotopyMap e 0 x) = θ 0 := Additive.toMul.injective (Units.ext
      ((he x).trans (by
        rw [hx, show θ 0 = 0 from hK.1.toAddMonoidHom.map_zero, zsmul_eq_mul,
          Complex.exp_int_mul_two_pi_mul_I]
        simp)))
    obtain ⟨d, hd⟩ := exists_fibreProjection_eq e x (n := 1) (m := 1) rfl
      (((bijective_of_characters hK.1 hK.2).1 hex).trans (mk_const_eq _ _))
    exact ⟨d, (congrArg ι hd).trans hx⟩

/-- The stable homotopy of a shift, with the degree moved. -/
theorem exists_shift_reading (E : Spectrum) (m : ℕ) (k j : ℤ) (hj : j = k - m) :
    ∃ Q : (E.shift m).StableHomotopyGroup k →+ E.StableHomotopyGroup j, Function.Bijective Q := by
  subst hj
  exact ⟨AddMonoidHom.mk' (E.ofShift m k) ofShift_add, (E.shiftHomotopyEquiv m k).bijective⟩

/-- The stable homotopy of the twist of a shift, with the degree moved, naturally in the
spectrum. -/
theorem exists_gammaTwist_reading (m : ℕ) (k j : ℤ) (hj : j = k + 1 - (1 : ℕ) - m) :
    ∃ P : ∀ E : Spectrum, (gammaTwist (trivialBorel TwoGroup (E.shift m))).V.StableHomotopyGroup k →+
        E.StableHomotopyGroup j,
      (∀ E, Function.Bijective (P E)) ∧ ∀ {E F : Spectrum} (φ : E ⟶ F) c,
        P F (stableHomotopyMap (gammaTwistFunctor.map (shiftMap φ m)).hom k c) =
          stableHomotopyMap φ j (P E c) := by
  subst hj
  refine ⟨fun E => ((AddMonoidHom.mk' (E.ofShift m _) ofShift_add).comp
      (AddMonoidHom.mk' ((E.shift m).ofShift 1 _) ofShift_add)).comp
        (AddMonoidHom.mk' (((E.shift m).shift 1).loopHomotopyEquiv k) loopHomotopyEquiv_add),
    fun E => ((E.shiftHomotopyEquiv m _).bijective.comp
      ((E.shift m).shiftHomotopyEquiv 1 _).bijective).comp
        (((E.shift m).shift 1).loopHomotopyEquiv k).bijective, fun φ c => ?_⟩
  obtain ⟨a⟩ := c
  rfl

/-- In the cone of a map `(a, b)` to a product with `a` a stable equivalence the second factor is
the whole stable homotopy, and the first factor is identified with the image of minus `b`. -/
theorem bijective_inclusion_cofibre_prodLift {E F G : Spectrum} {a : E ⟶ F}
    (ha : stableEquivalences a) (b : E ⟶ G) (k : ℤ) :
    Function.Bijective (stableHomotopyMap
        (prodLift (trivialMap G F) (𝟙 G) ≫ cofibreInclusion (prodLift a b)) k) ∧
      ∀ x, stableHomotopyMap (prodLift (𝟙 F) (trivialMap F G) ≫ cofibreInclusion (prodLift a b)) k
          (stableHomotopyMap a k x) =
        -stableHomotopyMap (prodLift (trivialMap G F) (𝟙 G) ≫ cofibreInclusion (prodLift a b)) k
          (stableHomotopyMap b k x) := by
  have comp : ∀ {A B C : Spectrum} (p : A ⟶ B) (q : B ⟶ C) (x : A.StableHomotopyGroup k),
      stableHomotopyMap (p ≫ q) k x = stableHomotopyMap q k (stableHomotopyMap p k x) :=
    fun p q x => congrFun (stableHomotopyMap_comp p q k) x
  set φ := prodLift a b
  set l₁ := prodLift (𝟙 F) (trivialMap F G) ≫ cofibreInclusion φ
  set l₂ := prodLift (trivialMap G F) (𝟙 G) ≫ cofibreInclusion φ
  have split : ∀ y, stableHomotopyMap (cofibreInclusion φ) k y =
      stableHomotopyMap l₁ k (stableHomotopyMap (prodFst F G) k y) +
        stableHomotopyMap l₂ k (stableHomotopyMap (prodSnd F G) k y) := fun y => by
    conv_lhs => rw [← inclusion_add_inclusion y, stableHomotopyMap_add, ← comp _ (cofibreInclusion φ),
      ← comp _ (cofibreInclusion φ)]
  have hfst : ∀ x, stableHomotopyMap (prodFst F G) k (stableHomotopyMap φ k x) =
      stableHomotopyMap a k x := fun x => by rw [← comp, prodLift_fst]
  have hsnd : ∀ x, stableHomotopyMap (prodSnd F G) k (stableHomotopyMap φ k x) =
      stableHomotopyMap b k x := fun x => by rw [← comp, prodLift_snd]
  have rel : ∀ x, stableHomotopyMap l₁ k (stableHomotopyMap a k x) =
      -stableHomotopyMap l₂ k (stableHomotopyMap b k x) := fun x =>
    eq_neg_of_add_eq_zero_left (by
      rw [← hfst, ← hsnd, ← split]
      exact (exact_map_cofibreInclusion φ k _).2 ⟨x, rfl⟩)
  refine ⟨⟨(injective_iff_map_eq_zero (stableHomotopyHom l₂ k)).2 fun y hy => ?_, fun c => ?_⟩, rel⟩
  · obtain ⟨x, hx⟩ := exists_map_eq_of_cofibreInclusion_eq_zero φ
      (stableHomotopyMap (prodLift (trivialMap G F) (𝟙 G)) k y) ((comp _ _ y).symm.trans hy)
    have hx₀ : x = 0 := (ha k).1 (by
      rw [← hfst, hx, ← comp, prodLift_fst, stableHomotopyMap_trivialMap, stableHomotopyMap_zero])
    have e := congrArg (stableHomotopyMap (prodSnd F G) k) hx
    rw [hsnd, hx₀, stableHomotopyMap_zero, ← comp, prodLift_snd, stableHomotopyMap_id] at e
    exact e.symm
  · have hc : cofibreBoundary φ k c = 0 := by
      apply (shiftMap_mem ha 1 k).1
      rw [show shiftMap a 1 = shiftMap φ 1 ≫ shiftMap (prodFst F G) 1 from rfl, comp, comp,
        (exact_cofibreBoundary_shiftMap φ k _).2 ⟨c, rfl⟩, stableHomotopyMap_zero,
        stableHomotopyMap_zero, stableHomotopyMap_zero]
    obtain ⟨y, rfl⟩ := exists_cofibreInclusion_eq_of_boundary_eq_zero φ c hc
    obtain ⟨x, hx⟩ := (ha k).2 (stableHomotopyMap (prodFst F G) k y)
    refine ⟨stableHomotopyMap (prodSnd F G) k y - stableHomotopyMap b k x, ?_⟩
    rw [split, ← hx, rel]
    exact ((stableHomotopyHom l₂ k).map_sub _ _).trans (sub_eq_neg_add _ _)

/-- For every Anderson dual `J` and every `n` a real exponential inclusion of `Σ^(n+1) J^γ`
exists. -/
theorem IsAndersonDual.exists_isRealExponentialInclusion {J : Spectrum} (hJ : IsAndersonDual J)
    (n : ℕ) : ∃ (H : BorelSpectrum TwoGroup)
      (i : gammaTwist (trivialBorel TwoGroup (J.shift (n + 1))) ⟶ H),
      IsRealExponentialInclusion i := by
  obtain ⟨H, X, ι, s, f, hH, hs, hinj, hrange⟩ := hJ.exists_periodMap
  let T (E : Spectrum) : BorelSpectrum TwoGroup :=
    gammaTwistFunctor.obj (E.shift ((n + 1 : ℕ) : ℤ))
  let a : T X ⟶ T J := gammaTwistFunctor.map (shiftMap s (n + 1))
  let b : T X ⟶ T H := gammaTwistFunctor.map (shiftMap f (n + 1))
  let B : BorelSpectrum TwoGroup := borelProd (trivialBorel TwoGroup (H.shift ((n + 1 : ℕ) : ℤ))) (T H)
  let b' : T X ⟶ B := borelProdLift (trivialBorelMap _ _) b
  let φ : T X ⟶ borelProd (T J) B := borelProdLift a b'
  let j₁ : T J ⟶ borelCofibre φ :=
    borelProdLift (𝟙 _) (trivialBorelMap _ _) ≫ borelCofibreInclusion φ
  let j₂ : B ⟶ borelCofibre φ :=
    borelProdLift (trivialBorelMap _ _) (𝟙 _) ≫ borelCofibreInclusion φ
  have ha : borelEquivalences TwoGroup a := gammaTwistFunctor_map_mem (shiftMap_mem hs _)
  have hcone : ∀ k, Function.Bijective (stableHomotopyMap j₂.hom k) ∧
      ∀ x, stableHomotopyMap j₁.hom k (stableHomotopyMap a.hom k x) =
        -stableHomotopyMap j₂.hom k (stableHomotopyMap b'.hom k x) := fun k =>
    bijective_inclusion_cofibre_prodLift ha b'.hom k
  refine ⟨borelCofibre φ, j₁, hJ, fun k hk => ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_shift_reading H (n + 1) k _ rfl
    obtain ⟨P, hP, -⟩ := exists_gammaTwist_reading (n + 1) k _ rfl
    have h₁ := hH.2.2 (k - (n + 1 : ℕ)) (by push_cast; omega)
    have h₂ := hH.2.2 (k + 1 - (1 : ℕ) - (n + 1 : ℕ)) (by push_cast; omega)
    have hfst := hQ.1.subsingleton
    have hsnd := (hP H).1.subsingleton
    have hB : Subsingleton (B.V.StableHomotopyGroup k) :=
      ⟨fun y z => ext_projections (hfst.elim _ _) (hsnd.elim _ _)⟩
    exact (hcone k).1.2.subsingleton
  obtain ⟨Q, hQ⟩ := exists_shift_reading H (n + 1) ((n : ℤ) + 1) 0 (by push_cast; ring)
  obtain ⟨P, hP, hPnat⟩ := exists_gammaTwist_reading (n + 1) ((n : ℤ) + 1) 0 (by push_cast; ring)
  let L : ℂ ≃+ ℝ := (LinearEquiv.ofRankEq (R := ℚ) ℂ ℝ
    (Complex.rank_rat_complex.trans Real.rank_rat_real.symm)).toAddEquiv
  let r : ℝ := 2 * Real.pi / L (2 * Real.pi * Complex.I)
  have hL : L (2 * Real.pi * Complex.I) ≠ 0 := fun h =>
    Complex.two_pi_I_ne_zero (L.injective (h.trans (map_zero L).symm))
  have hr : r ≠ 0 := div_ne_zero (by positivity) hL
  let split : ℂ × ℂ ≃+ ℂ :=
    { toFun := fun p => ⟨L p.1, r * L p.2⟩
      invFun := fun z => (L.symm z.re, L.symm (r⁻¹ * z.im))
      left_inv := fun p => by simp [hr]
      right_inv := fun z => Complex.ext (by simp) (by simp [hr])
      map_add' := fun p q => Complex.ext (by simp) (by simp [mul_add]) }
  have hperiod : ∀ z ∈ IsRealExponentialInclusion.twistedIntegers, split (0, z) = z := fun z hz => by
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    refine Complex.ext (by simp [split]) ?_
    show r * L (l • _) = _
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    simp only [r, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    field_simp
    ring
  let pair : B.V.StableHomotopyGroup ((n : ℤ) + 1) →+ ℂ × ℂ :=
    ((hH.1.toAddMonoidHom.comp Q).comp (stableHomotopyHom (prodFst _ _) _)).prod
      ((hH.1.toAddMonoidHom.comp (P H)).comp (stableHomotopyHom (prodSnd _ _) _))
  have hpair : Function.Bijective pair :=
    ((hH.2.1.comp hQ).prodMap (hH.2.1.comp (hP H))).comp (bijective_prod _ _ _)
  let e₂ := AddEquiv.ofBijective (stableHomotopyHom j₂.hom ((n : ℤ) + 1)) (hcone _).1
  let κ := (e₂.symm.trans (AddEquiv.ofBijective pair hpair)).trans (split.trans (AddEquiv.neg ℂ))
  have hκ : ∀ y, κ (stableHomotopyMap j₂.hom _ y) = -split (pair y) := fun y => by
    show -split (pair (e₂.symm (e₂ y))) = _
    rw [e₂.symm_apply_apply]
  refine ⟨κ, fun c => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (hcone _).1.2 c
    show κ (stableHomotopyMap ((borelCofibre φ).ρ (Multiplicative.ofAdd 1)) _
      (stableHomotopyMap j₂.hom _ y)) = _
    rw [← stableHomotopyMap_square (j₂.comm (Multiplicative.ofAdd 1)), hκ, hκ]
    have e : pair (stableHomotopyMap (B.ρ (Multiplicative.ofAdd 1)) _ y) =
        ((pair y).1, -(pair y).2) := by
      refine Prod.ext ?_ ?_
      · refine congrArg (fun z => ι (Q z)) ?_
        exact (stableHomotopyMap_square ((borelFst _ _).comm (Multiplicative.ofAdd 1)) _ y).trans
          (congrFun (stableHomotopyMap_id _ _) _)
      · show ι (P H _) = -ι (P H _)
        refine (congrArg (fun z => ι (P H z)) ((stableHomotopyMap_square
          ((borelSnd _ _).comm (Multiplicative.ofAdd 1)) _ y).trans
            (stableHomotopyMap_gammaTwist_trivialBorel _ (by decide) _))).trans ?_
        exact (congrArg ι ((P H).map_neg _)).trans (hH.1.toAddMonoidHom.map_neg _)
    rw [e]
    refine Complex.ext ?_ ?_ <;> simp [split]
  have hval : ∀ x, κ (stableHomotopyMap j₁.hom _ (stableHomotopyMap a.hom _ x)) =
      ι (stableHomotopyMap f 0 (P X x)) := fun x => by
    rw [(hcone _).2 x, map_neg, hκ, neg_neg]
    have e : pair (stableHomotopyMap b'.hom _ x) = (0, ι (stableHomotopyMap f 0 (P X x))) := by
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (hH.1.toAddMonoidHom.comp Q).map_zero
        refine congrArg (fun z => ι (Q z)) ?_
        exact (congrFun (stableHomotopyMap_comp b'.hom (prodFst _ _) _) x).symm.trans
          (stableHomotopyMap_trivialMap _ x)
      · refine congrArg ι ?_
        rw [← hPnat f x]
        exact congrArg (P H) (congrFun (stableHomotopyMap_comp b'.hom (prodSnd _ _) _) x).symm
    rw [e]
    exact hperiod _ ((Set.ext_iff.1 hrange _).1 ⟨P X x, rfl⟩)
  constructor
  · intro c c' h
    obtain ⟨x, rfl⟩ := (ha _).2 c
    obtain ⟨x', rfl⟩ := (ha _).2 c'
    exact congrArg _ ((hP X).1 (hinj ((hval x).symm.trans (h.trans (hval x')))))
  · rw [← hrange]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := (ha _).2 c
      exact ⟨P X x, (hval x).symm⟩
    · rintro ⟨d, rfl⟩
      obtain ⟨x, rfl⟩ := (hP X).2 d
      exact ⟨stableHomotopyMap a.hom _ x, hval x⟩

end StableHomotopy

end Canon

end
