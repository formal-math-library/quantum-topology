import Canon.Knot.Basic.Sanity
import Canon.Lemmas.Lescop.ZetaValues
import Canon.Lescop.Witnesses.TorusLink
import Canon.Published3.Knot.ConwayFunction.Sanity
import Canon.Published3.Knot.ConwayNumerator

/-!
# Tests for the numerator of the Alexander–Conway function

* Every sublink with a component has exactly one numerator.  It is read off the state sums of a
  numbered diagram, involves only the variables of the sublink, and does not change under isotopy.
* Values: unknotted components and the Hopf link have the numerator `1`, a trivial link with several
  components `0`, the torus link of type `(2, 4)` has `t₁ t₂ + t₁⁻¹ t₂⁻¹`, and a trefoil has the
  value of `t² - 1 + t⁻²` at `t = 2`.
-/

namespace Published3.ConwayNumeratorTest

open scoped Manifold
open Complex Metric Diagram Diagram.PD LinkPoly ConwayPotentialSanity

variable {m n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {f : Fin m ↪ Fin n}

/-- The monomials as characters of the additive group `ℂⁿ`. -/
noncomputable def character (s : Fin n → ℤ) : Multiplicative (Fin n → ℂ) →* ℂ where
  toFun u := exp (∑ i, (s i : ℂ) * u.toAdd i)
  map_one' := by simp
  map_mul' u v := by
    rw [← exp_add, ← Finset.sum_add_distrib]
    simp only [toAdd_mul, Pi.add_apply, mul_add]

theorem character_injective : Function.Injective (character (n := n)) := by
  intro s s' h
  funext i
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
  simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [← ofReal_intCast, ← ofReal_intCast, ← ofReal_exp, ← ofReal_exp, ofReal_inj,
    Real.exp_eq_exp] at h1
  exact_mod_cast h1

/-- The value at `tᵢ = e^{uᵢ}` as a ring homomorphism. -/
noncomputable def evalAt (u : Fin n → ℂ) : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ)
    { toFun := fun s => exp (∑ i, (s.toAdd i : ℂ) * u i)
      map_one' := by simp
      map_mul' := fun s t => by
        rw [← exp_add, ← Finset.sum_add_distrib]
        simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul] }
    fun _ _ => Commute.all _ _

theorem evalAt_apply (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) (u : Fin n → ℂ) :
    evalAt u P = valueAtExp P u := by
  rfl

/-- A Laurent polynomial is determined by its values. -/
theorem eq_of_valueAtExp_eq {P P' : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : ∀ u, valueAtExp P u = valueAtExp P' u) : P = P' := by
  have hlin := (linearIndependent_monoidHom (Multiplicative (Fin n → ℂ)) ℂ).comp _
    (character_injective (n := n))
  rw [← sub_eq_zero]
  have h0 : ∀ u, evalAt u (P - P') = 0 := fun u => by
    rw [map_sub, evalAt_apply, evalAt_apply, h, sub_self]
  have h1 : (P - P').coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero = 0 := by
    refine linearIndependent_iff.1 hlin _ (funext fun u => ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
      Finset.sum_apply]
    exact h0 u.toAdd
  ext s
  have h2 := DFunLike.congr_fun h1 s
  rw [Finsupp.mapRange_apply, Finsupp.zero_apply, Int.cast_eq_zero] at h2
  exact h2

/-- The variable of the component `i` as a unit. -/
noncomputable def variableUnit (i : Fin n) : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ where
  val := AddMonoidAlgebra.single (Pi.single i 1) 1
  inv := AddMonoidAlgebra.single (-Pi.single i 1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl

theorem variableUnit_sub_inv_ne_zero (i : Fin n) :
    (variableUnit i : AddMonoidAlgebra ℤ (Fin n → ℤ)) -
      ((variableUnit i)⁻¹ : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun P => P.coeff (Pi.single i 1)) (sub_eq_zero.1 h0)
  have hne : (-Pi.single i 1 : Fin n → ℤ) ≠ Pi.single i 1 := fun e => by
    simpa using congrFun e i
  simp [variableUnit, hne] at h1

theorem map_variableUnit (u : Fin n → ℂ) (i : Fin n) :
    Units.map (evalAt u).toMonoidHom (variableUnit i) = Units.mk0 (exp (u i)) (exp_ne_zero _) := by
  ext
  change evalAt u (AddMonoidAlgebra.single (Pi.single i 1) 1) = exp (u i)
  rw [evalAt_apply, ConwayFunctionTest.valueAtExp_single]
  simp [Pi.single_apply]

theorem evalAt_sub_inv (u : Fin n → ℂ) (i : Fin n) :
    evalAt u ((variableUnit i : AddMonoidAlgebra ℤ (Fin n → ℤ)) -
      ((variableUnit i)⁻¹ : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ)) = exp (u i) - exp (-u i) := by
  have h := map_variableUnit u i
  rw [map_sub, exp_neg]
  exact congrArg₂ (· - ·) (congrArg Units.val h) (by
    rw [← Units.val_mk0 (exp_ne_zero (u i)), ← Units.val_inv_eq_inv_val, ← h, ← map_inv]
    rfl)

/-- The numerator of a sublink is unique. -/
theorem unique {P P' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : IsConwayNumerator L f P)
    (h' : IsConwayNumerator L f P') : P = P' := by
  obtain ⟨F, hF, hP⟩ := h
  obtain ⟨F', hF', hP'⟩ := h'
  obtain rfl := ConwayFunctionTest.eq_of_isotopic (.refl _) hF hF'
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
    variableUnit_sub_inv_ne_zero i) (eq_of_valueAtExp_eq fun u => ?_)
  rw [← evalAt_apply, ← evalAt_apply, map_mul, map_mul]
  by_cases hu : ∀ i, exp (u i) ≠ exp (-u i)
  · rw [evalAt_apply P, evalAt_apply P', hP u hu, hP' u hu]
  · obtain ⟨i, hi⟩ := not_forall.1 hu
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero, mul_zero]
    rw [evalAt_sub_inv, not_not.1 hi, sub_self]

/-- The numerator is read off the state sums of a numbered diagram of the sublink: relative to a
base arc with the variable `t`, the state sum is the numerator times `t - t⁻¹`, and the numerator
itself for a knot. -/
theorem of_potentialSum {D : PD} {o : D.Orientation} {e : D.Component ≃ Fin m} (hm : m ≠ 0)
    (h : D.IsNumberedDiagramOfSphere o (L.sublink f) e) {P : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hP : ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => variableUnit (f (e (D.componentOf d)))) b =
        P * if m = 1 then 1 else
          (variableUnit (f (e (Sum.elim D.componentOf D.loopComponent b))) :
              AddMonoidAlgebra ℤ (Fin n → ℤ)) -
            ((variableUnit (f (e (Sum.elim D.componentOf D.loopComponent b))))⁻¹ :
              (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ)) :
    IsConwayNumerator L f P := by
  refine ⟨_, ⟨hm, D, o, e, h, fun _ => rfl⟩, fun u hu => ?_⟩
  have hx : ∀ i, ((Units.mk0 (exp (u i)) (exp_ne_zero _) : ℂˣ) : ℂ) -
      ((Units.mk0 (exp (u i)) (exp_ne_zero _))⁻¹ : ℂˣ) = exp (u i) - exp (-u i) := fun i => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, exp_neg]
  have hx0 : ∀ i, exp (u i) - exp (-u i) ≠ 0 := fun i => sub_ne_zero.2 (hu i)
  have hsum : ∀ b : D.Dart ⊕ Fin D.loops, potentialSum D o
      (fun d => Units.mk0 (exp (u (f (e (D.componentOf d))))) (exp_ne_zero _)) b =
        valueAtExp P u * if m = 1 then 1 else
          exp (u (f (e (Sum.elim D.componentOf D.loopComponent b)))) -
            exp (-u (f (e (Sum.elim D.componentOf D.loopComponent b)))) := fun b => by
    have h1 := congrArg (evalAt u) (hP b)
    rw [Lescop.map_potentialSum_hom, map_mul] at h1
    simp only [map_variableUnit] at h1
    rw [h1, evalAt_apply]
    split_ifs
    · rw [map_one]
    · rw [evalAt_sub_inv]
  obtain ⟨b₀, -⟩ := ConwayFunctionTest.exists_baseArc (e.symm ⟨0, Nat.pos_of_ne_zero hm⟩)
  split_ifs at hsum ⊢ with h1
  · subst h1
    rw [Fin.prod_univ_one, ← div_eq_iff (hx0 _)]
    refine (conwayPotential_eq_of_forall b₀ (by simpa only [Function.comp, hx] using hx0 _)
      fun b => ?_).symm
    refine (hsum b).trans ?_
    have h2 : e (Sum.elim D.componentOf D.loopComponent b) = 0 := Subsingleton.elim _ _
    simp only [Function.comp, hx, h2]
    rw [mul_one, div_mul_cancel₀ _ (hx0 _)]
  · rw [mul_one]
    refine (conwayPotential_eq_of_forall b₀ (by simpa only [Function.comp, hx] using hx0 _)
      fun b => ?_).symm
    refine (hsum b).trans ?_
    simp only [Function.comp, hx]

/-- A Laurent polynomial in the variables of the sublink, read in the variables of the link. -/
noncomputable def rename (f : Fin m ↪ Fin n) (Q : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    AddMonoidAlgebra ℤ (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomain (fun s => Function.extend f s 0) Q

theorem valueAtExp_rename (Q : AddMonoidAlgebra ℤ (Fin m → ℤ)) (u : Fin n → ℂ) :
    valueAtExp (rename f Q) u = valueAtExp Q (u ∘ f) := by
  rw [rename, valueAtExp, valueAtExp, AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  refine Finsupp.sum_congr fun s _ => ?_
  congr 2
  refine (Finset.sum_of_injOn f f.injective.injOn (by simp) (fun i _ hi => ?_) fun j _ => ?_).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi ⟨j, by simp, hj⟩]
    simp
  · rw [f.injective.extend_apply]
    rfl

/-- The numerator of a sublink is its own numerator as a link, read in the variables of the
surrounding link.  In particular no other variables occur. -/
theorem rename_iff (Q : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    IsConwayNumerator L f (rename f Q) ↔
      IsConwayNumerator (L.sublink f) (Function.Embedding.refl _) Q := by
  refine exists_congr fun F => and_congr Iff.rfl ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have h1 : Function.extend f u (fun _ => 1) ∘ f = u :=
      funext fun j => f.injective.extend_apply _ _ j
    have h2 := h (Function.extend f u fun _ => 1) fun i => ?_
    · rw [valueAtExp_rename, h1] at h2
      refine h2.trans ?_
      simp only [f.injective.extend_apply]
      rfl
    · by_cases hi : ∃ j, f j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [f.injective.extend_apply]
        exact hu j
      · rw [Function.extend_apply' _ _ _ hi, ← ofReal_one, ← ofReal_neg, ← ofReal_exp,
          ← ofReal_exp]
        exact fun h => by linarith [Real.exp_injective (ofReal_injective h)]
  · rw [valueAtExp_rename]
    exact h (u ∘ f) fun j => hu (f j)

/-- For a link with two or more components, the numerator is the potential polynomial of every
numbered diagram. -/
theorem of_isPotentialPolynomial {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hm : 2 ≤ m) {D : PD} {o : D.Orientation} {e : D.Component ≃ Fin m}
    (h : D.IsNumberedDiagramOfSphere o K e) {P : AddMonoidAlgebra ℤ (D.Component → ℤ)}
    (hP : Lescop.IsPotentialPolynomial D o P) :
    IsConwayNumerator K (Function.Embedding.refl _)
      (AddMonoidAlgebra.mapDomainRingHom ℤ
        (AddMonoidHom.mk' (fun v : D.Component → ℤ => v ∘ e.symm) fun _ _ => rfl) P) := by
  set Φ := AddMonoidAlgebra.mapDomainRingHom ℤ
    (AddMonoidHom.mk' (fun v : D.Component → ℤ => v ∘ e.symm) fun _ _ => rfl)
  have hvar : ∀ a, Units.map Φ.toMonoidHom (Lescop.componentVariable D a) =
      variableUnit (e a) := fun a => Units.ext <| by
    have hv : (Pi.single a 1 : D.Component → ℤ) ∘ e.symm = Pi.single (e a) 1 :=
      funext fun j => by simp [Pi.single_apply, e.symm_apply_eq]
    simp [Φ, Lescop.componentVariable, variableUnit, hv]
  refine of_potentialSum (by omega) h fun b => ?_
  have h3 := congrArg Φ (hP b)
  rw [Lescop.map_potentialSum_hom, map_mul, map_sub] at h3
  simp only [hvar] at h3
  refine h3.trans ?_
  rw [if_neg (by omega)]
  congr 2
  · exact congrArg Units.val (hvar _)
  · refine Eq.trans ?_ (congrArg (fun v => ((v⁻¹ : (AddMonoidAlgebra ℤ (Fin m → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (Fin m → ℤ))) (hvar _))
    rw [← map_inv]
    rfl

/-- Every link with a component has a numerator. -/
theorem exists_refl (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (hm : m ≠ 0) : ∃ Q, IsConwayNumerator K (Function.Embedding.refl _) Q := by
  obtain ⟨D, o, e, h⟩ := NumberedDiagramSanity.exists_isNumberedDiagramOfSphere K
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · obtain rfl : m = 1 := by omega
    have h' := h
    obtain ⟨K', D', comp, par, -, hD, hm', he⟩ := h'
    obtain ⟨_, w, _, _, lab, -, -, -, -, -, hfac⟩ :=
      Export.exists_closedBraid_hasFactor_of_isMarking.{0} one_pos hm' hD he
    let A := AddMonoidAlgebra ℤ (Fin 1 → ℤ)
    have hinj := IsFractionRing.injective A (FractionRing A)
    let φ : Fin 1 → (FractionRing A)ˣ := fun c =>
      Units.map (algebraMap A (FractionRing A)).toMonoidHom (variableUnit c)
    have hr := hfac (FractionRing A) φ fun c h0 => by
      rw [← Units.val_inv_eq_inv_val, ← map_inv] at h0
      exact variableUnit_sub_inv_ne_zero c (hinj (by rw [map_zero, ← h0, map_sub]; rfl))
    obtain ⟨b₀, -⟩ := ConwayFunctionTest.exists_baseArc (e.symm 0)
    refine ⟨potentialSum D o (fun d => variableUnit (e (D.componentOf d))) b₀,
      of_potentialSum one_ne_zero h fun b => ?_⟩
    rw [if_pos rfl, mul_one]
    apply hinj
    have h2 : ∀ b, algebraMap A (FractionRing A)
        (potentialSum D o (fun d => variableUnit (e (D.componentOf d))) b) =
          _ * ((φ 0 : FractionRing A) - ((φ 0)⁻¹ : (FractionRing A)ˣ)) := fun b => by
      rw [Lescop.map_potentialSum_hom]
      refine (hr b).trans ?_
      rw [Function.comp, Subsingleton.elim (e _) 0]
    exact (h2 b).trans (h2 b₀).symm
  · obtain ⟨K', -, hK'⟩ := NumberedDiagramSanity.isDiagramOfSphere_of_isNumberedDiagramOfSphere h
    obtain ⟨P, hP⟩ := Lescop.exists_isPotentialPolynomial h2 hK'
    exact ⟨_, of_isPotentialPolynomial h2 h hP⟩

/-- Every sublink with a component has exactly one numerator. -/
theorem existsUnique (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin m ↪ Fin n) (hm : m ≠ 0) : ∃! P, IsConwayNumerator L f P :=
  (exists_refl (L.sublink f) hm).elim fun Q hQ =>
    ⟨rename f Q, (rename_iff Q).2 hQ, fun _ hP => unique hP ((rename_iff Q).2 hQ)⟩

/-- The empty sublink has no numerator. -/
theorem not_isConwayNumerator_empty (f : Fin 0 ↪ Fin n) (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    ¬ IsConwayNumerator L f P :=
  fun ⟨_, hF, _⟩ => hF.1 rfl

/-- Isotopic links have the same numerators. -/
theorem iff_of_isotopic {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : L.IsotopicB L') (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsConwayNumerator L f P ↔ IsConwayNumerator L' f P := by
  have key : ∀ {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
      L.IsotopicB L' → IsConwayNumerator L f P → IsConwayNumerator L' f P := by
    rintro L L' hL ⟨F, ⟨hm, D, o, e, h, hF⟩, hP⟩
    exact ⟨F, ⟨hm, D, o, e,
      (NumberedDiagramSanity.isNumberedDiagramOfSphere_congr (hL.sublink f)).1 h, hF⟩, hP⟩
  exact ⟨key hL, key hL.symm⟩

/-- Value: an unknotted component has the numerator `1`. -/
theorem unknot {f : Fin 1 ↪ Fin n} (o : (HomflyExample.loops 1).Orientation)
    (h : (HomflyExample.loops 1).IsDiagramOfSphere o (L.sublink f))
    (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) : IsConwayNumerator L f P ↔ P = 1 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 h
  have h1 : IsConwayNumerator L f 1 := of_potentialSum one_ne_zero he fun b => by
    rw [if_pos rfl, mul_one]
    rcases b with d | k
    · exact d.1.elim0
    · rw [potentialSum]
      exact if_pos ⟨rfl, rfl⟩
  exact ⟨fun hP => unique hP h1, fun hP => hP ▸ h1⟩

/-- Value: a sublink that is a Hopf link with linking number `1` has the numerator `1`. -/
theorem hopf {f : Fin 2 ↪ Fin n}
    (h : HomflyExample.hopf.IsDiagramOfSphere HomflyExample.hopfPosO (L.sublink f))
    (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) : IsConwayNumerator L f P ↔ P = 1 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 h
  have h1 : IsConwayNumerator L f 1 := of_potentialSum two_ne_zero he fun b => by
    rcases b with d | k
    · exact (Checks.HopfLinkPotential.potentialSum_hopf (fun a => variableUnit (f (e a))) d).trans
        (one_mul _).symm
    · exact k.elim0
  exact ⟨fun hP => unique hP h1, fun hP => hP ▸ h1⟩

open AddMonoidAlgebra in
/-- Value: the torus link of type `(2, 4)` has the numerator `t₁ t₂ + t₁⁻¹ t₂⁻¹`. -/
theorem torus {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : Lescop.Witnesses.torusDiagram.IsDiagramOfSphere Lescop.Witnesses.torusOrientation K)
    (P : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    IsConwayNumerator K (Function.Embedding.refl _) P ↔
      P = single (fun _ => 1) 1 + single (fun _ => -1) 1 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 h
  have h1 := of_isPotentialPolynomial le_rfl he Lescop.Witnesses.isPotentialPolynomial_torus
  have h2 : mapDomainRingHom ℤ (AddMonoidHom.mk' (fun v => v ∘ e.symm) fun _ _ => rfl)
      Lescop.Witnesses.torusPolynomial = single (fun _ => 1) 1 + single (fun _ => -1) 1 := by
    have hne := Lescop.Witnesses.componentOf_ne
    set a₀ := Lescop.Witnesses.torusDiagram.componentOf ((0 : Fin 4), 0) with ha₀
    set a₁ := Lescop.Witnesses.torusDiagram.componentOf ((0 : Fin 4), 1) with ha₁
    have hall : (Pi.single a₀ 1 + Pi.single a₁ 1 : _ → ℤ) = fun _ => 1 := funext fun x => by
      obtain ⟨d, rfl⟩ | ⟨l, -⟩ :=
        Lescop.Witnesses.torusDiagram.exists_eq_componentOf_or_loopComponent x
      · rw [Lescop.Witnesses.componentOf_eq d, ← ha₀, ← ha₁]
        cases Lescop.Witnesses.side d <;> simp [hne, hne.symm]
      · exact (Fin.cast (by decide) l : Fin 0).elim0
    have hP : Lescop.Witnesses.torusPolynomial =
        single (Pi.single a₀ 1 + Pi.single a₁ 1) 1 +
          single (-Pi.single a₀ 1 + -Pi.single a₁ 1) 1 := by
      rw [← one_mul (1 : ℤ), ← single_mul_single, ← single_mul_single]
      simp only [one_mul]
      rfl
    rw [hP, ← neg_add, hall, map_add, mapDomainRingHom_apply, mapDomainRingHom_apply,
      mapDomain_single, mapDomain_single]
    rfl
  rw [h2] at h1
  exact ⟨fun hP => unique hP h1, fun hP => hP ▸ h1⟩

/-- Value: a trefoil, with `Δ(t²) = t² - 1 + t⁻²`, has the value `13 / 4` at `t = 2`. -/
theorem trefoil {f : Fin 1 ↪ Fin n}
    (h : Example.trefoilLeft.IsDiagramOfSphere Example.trefoilLeftOrientation (L.sublink f))
    {P : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hP : IsConwayNumerator L f P) :
    valueAtExp P (fun _ => log 2) = 13 / 4 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 h
  obtain ⟨F, hF, hP⟩ := hP
  have h2 : exp (log 2) - exp (-log 2) = 3 / 2 := by
    rw [exp_neg, exp_log two_ne_zero]
    norm_num
  have h1 := ConwayFunctionTest.eq_of_conwayPotential_eq hF he (Sum.inl ((0 : Fin 3), 0))
    (by decide +kernel) conwayPotential_trefoilLeft_two (u := (fun _ => log 2) ∘ f) fun _ => by
      rw [Function.comp, exp_log two_ne_zero]
      rfl
  rw [hP _ fun _ h0 => by rw [h0, sub_self] at h2; norm_num at h2, h1, if_pos rfl,
    Fin.prod_univ_one, h2]
  norm_num

/-- Value: in a trivial link every component has the numerator `1`. -/
theorem unlink_component (f : Fin 1 ↪ Fin n) (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsConwayNumerator (Knot.unlink n).toSphere f P ↔ P = 1 := by
  have h : (HomflyExample.loops 1).IsDiagramOfSphere (HomflyExample.loopsO 1)
      ((Knot.unlink n).sublink f).toSphere :=
    (isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl).of_isotopic
      (Knot.Link.Sanity.isotopic_sublink_unlink f).symm.toSphere
  exact unknot (L := (Knot.unlink n).toSphere) (HomflyExample.loopsO 1) h P

/-- Value: a trivial link with two or more components has the numerator `0`. -/
theorem unlink_refl (hn : 2 ≤ n) (P : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsConwayNumerator (Knot.unlink n).toSphere (Function.Embedding.refl _) P ↔ P = 0 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1
    (isDiagramOfSphere_unlink_of_numCrossings_eq_zero (HomflyExample.loops n)
      (HomflyExample.loopsO n) rfl)
  have h1 : IsConwayNumerator (Knot.unlink n).toSphere (Function.Embedding.refl _) 0 :=
    of_potentialSum (by omega) he fun b => by
      rw [zero_mul]
      rcases b with d | k
      · exact d.1.elim0
      · rw [potentialSum]
        exact if_neg fun h => absurd (show n = 1 from h.2) (by omega)
  exact ⟨fun hP => unique hP h1, fun hP => hP ▸ h1⟩

end Published3.ConwayNumeratorTest
