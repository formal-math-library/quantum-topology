import Canon.Published3.Knot.ConwayFunction
import Canon.Alexander.SymmetrizedRoots.Sanity
import Canon.Diagram.NumberedDiagram.Sanity
import Canon.LinkPoly.ConwayPotential.Sanity
import Canon.Lemmas.Checks.HopfLinkPotential
import Canon.Lemmas.Alexander.SymmetrizedRoots
import Canon.Lemmas.Export.Knot.NumberedStateSum
import Canon.Lemmas.StandardForms.Torres.ClosedBraid

/-!
# Tests for the Alexander–Conway function

* The function does not depend on the diagram, at any point: the state sums of the numbered
  diagrams of isotopic links are multiples of `t - t⁻¹` by one common quotient of Laurent
  polynomials along the line through the point.  So every link with a component has exactly one
  Alexander–Conway function, and isotopic links have the same.
* Values: the unknot, the two Hopf links, and the chain of three circles, whose function singles
  out the middle circle.
* The function up to sign: existence for two or more components, uniqueness up to sign, and the
  functions of the unknot, of the Hopf link and of the trefoil.
-/

namespace Published3.ConwayFunctionTest

open scoped Manifold
open Complex Metric Diagram Diagram.PD LinkPoly ConwayPotentialSanity

variable {n : ℕ}

/-- The quotient field of the Laurent polynomials. -/
abbrev Quotient := FractionRing (LaurentPolynomial ℂ)

/-- The variable of a component along the line through a point. -/
noncomputable def lineVariable (t : ℂˣ) : Quotientˣ :=
  Units.map (algebraMap (LaurentPolynomial ℂ) Quotient : LaurentPolynomial ℂ →* Quotient)
    (scaledVariable t)

theorem algebraMap_scaledVariable (t : ℂˣ) :
    algebraMap (LaurentPolynomial ℂ) Quotient ((scaledVariable t : LaurentPolynomial ℂ) -
        ((scaledVariable t)⁻¹ : (LaurentPolynomial ℂ)ˣ)) =
      (lineVariable t : Quotient) - ((lineVariable t)⁻¹ : Quotientˣ) := by
  rw [map_sub, lineVariable, ← map_inv]
  rfl

theorem lineVariable_sub_inv_ne_zero (t : ℂˣ) :
    (lineVariable t : Quotient) - (lineVariable t : Quotient)⁻¹ ≠ 0 := by
  rw [← Units.val_inv_eq_inv_val, ← algebraMap_scaledVariable]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (scaledVariable_sub_inv_ne_zero t)

variable {P : PD} {o : P.Orientation} {y : P.Component → ℂˣ} {r : Quotient}

theorem algebraMap_potentialSum (h : Lescop.HasFactor P o (fun a => lineVariable (y a)) r)
    (b : P.Dart ⊕ Fin P.loops) :
    algebraMap (LaurentPolynomial ℂ) Quotient
        (potentialSum P o (fun d => scaledVariable (y (P.componentOf d))) b) =
      r * algebraMap (LaurentPolynomial ℂ) Quotient
        ((scaledVariable (y (Sum.elim P.componentOf P.loopComponent b)) : LaurentPolynomial ℂ) -
          ((scaledVariable (y (Sum.elim P.componentOf P.loopComponent b)))⁻¹ :
            (LaurentPolynomial ℂ)ˣ)) := by
  rw [algebraMap_scaledVariable, ← h b]
  exact map_potentialSum _ b

theorem exists_baseArc (a : P.Component) :
    ∃ b : P.Dart ⊕ Fin P.loops, Sum.elim P.componentOf P.loopComponent b = a := by
  obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := P.exists_eq_componentOf_or_loopComponent a
  exacts [⟨.inl d, rfl⟩, ⟨.inr l, rfl⟩]

open LaurentPolynomial in
/-- The value at a point with a variable other than `1` and `-1`. -/
theorem conwayPotential_eq_div (h : Lescop.HasFactor P o (fun a => lineVariable (y a)) r)
    {a : P.Component} (ha : (y a : ℂ) - ((y a)⁻¹ : ℂˣ) ≠ 0) {s : LaurentPolynomial ℂ}
    (hs : algebraMap (LaurentPolynomial ℂ) Quotient s =
      r * ((lineVariable (y a) : Quotient) - ((lineVariable (y a))⁻¹ : Quotientˣ))) :
    conwayPotential P o y =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 s / ((y a : ℂ) - ((y a)⁻¹ : ℂˣ)) := by
  obtain ⟨b₀, rfl⟩ := exists_baseArc a
  refine conwayPotential_eq_of_forall b₀ ha fun b => ?_
  rw [div_mul_eq_mul_div, eq_div_iff ha, ← eval_potentialSum_scaledVariable,
    ← eval_scaledVariable_sub_inv, ← eval_scaledVariable_sub_inv, ← map_mul, ← map_mul]
  congr 1
  apply IsFractionRing.injective (LaurentPolynomial ℂ) Quotient
  rw [map_mul, map_mul, algebraMap_potentialSum h, hs, ← algebraMap_scaledVariable]
  ring

/-- The value at a point where all variables are `1` or `-1`. -/
theorem conwayPotential_eq_dite (h : Lescop.HasFactor P o (fun a => lineVariable (y a)) r)
    (a : P.Component) (hy : ∀ a, (y a : ℂ) - ((y a)⁻¹ : ℂˣ) = 0) :
    conwayPotential P o y = open Classical in
      if hr : ∃ Q, algebraMap (LaurentPolynomial ℂ) Quotient Q = r then
        LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 hr.choose else 0 := by
  obtain ⟨b₀, rfl⟩ := exists_baseArc a
  have hiff (Q : LaurentPolynomial ℂ) : (∀ b : P.Dart ⊕ Fin P.loops,
      potentialSum P o (fun d => scaledVariable (y (P.componentOf d))) b =
        Q * ((scaledVariable (y (Sum.elim P.componentOf P.loopComponent b)) :
            LaurentPolynomial ℂ) -
          ((scaledVariable (y (Sum.elim P.componentOf P.loopComponent b)))⁻¹ :
            (LaurentPolynomial ℂ)ˣ))) ↔ algebraMap (LaurentPolynomial ℂ) Quotient Q = r := by
    constructor
    · intro hQ
      have h1 := congrArg (algebraMap (LaurentPolynomial ℂ) Quotient) (hQ b₀)
      rw [algebraMap_potentialSum h, map_mul] at h1
      refine (mul_right_cancel₀ ?_ h1).symm
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (scaledVariable_sub_inv_ne_zero _)
    · rintro rfl b
      apply IsFractionRing.injective (LaurentPolynomial ℂ) Quotient
      rw [algebraMap_potentialSum h, map_mul]
  split_ifs with hr
  · exact conwayPotential_eq_eval_of_forall b₀ (fun b => hy _) ((hiff _).2 hr.choose_spec)
  · have h1 : ¬ ∃! v : ℂ, ∀ b : P.Dart ⊕ Fin P.loops,
        potentialSum P o (fun d => y (P.componentOf d)) b =
          v * ((y (Sum.elim P.componentOf P.loopComponent b) : ℂ) -
            ((y (Sum.elim P.componentOf P.loopComponent b))⁻¹ : ℂˣ)) := by
      rintro ⟨v, hv, huniq⟩
      exact absurd (huniq (v + 1) fun b => by rw [hv b, hy, mul_zero, mul_zero]) (by simp)
    unfold conwayPotential
    rw [dif_neg h1, dif_neg fun ⟨Q, hQ, _⟩ => hr ⟨Q, (hiff Q).1 hQ⟩]

/-- Numbered diagrams of isotopic links have the same potential function. -/
theorem conwayPotential_eq_of_isotopic
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.IsotopicB K') (hn : n ≠ 0) {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {e : P.Component ≃ Fin n} {e' : P'.Component ≃ Fin n}
    (hP : P.IsNumberedDiagramOfSphere o K e) (hP' : P'.IsNumberedDiagramOfSphere o' K' e')
    (x : Fin n → ℂˣ) :
    conwayPotential P o (fun a => x (e a)) = conwayPotential P' o' (fun a => x (e' a)) := by
  obtain ⟨L, D, comp, par, hL, hD, hm, he⟩ := hP
  obtain ⟨L', D', comp', par', hL', hD', hm', he'⟩ := hP'
  obtain ⟨m, w, f, B, lab, hf, hB, hlab, hlabf, -, hfac⟩ :=
    Export.exists_closedBraid_hasFactor_of_isMarking.{0} (Nat.pos_of_ne_zero hn) hm hD he
  obtain ⟨m', w', f', B', lab', hf', hB', hlab', hlabf', -, hfac'⟩ :=
    Export.exists_closedBraid_hasFactor_of_isMarking.{0} (Nat.pos_of_ne_zero hn) hm' hD' he'
  have hLL' := Knot.Link.isotopic_of_isotopic_toSphere (hL.symm.trans (hK.trans hL'))
  have hM := Braid.lMarkovEquiv_of_isotopic_closedBraids hf hf'
    ((hB.symm.trans hLL').trans hB') hlab hlabf hlab' hlabf'
  have hx (c : Fin n) := lineVariable_sub_inv_ne_zero (x c)
  have h1 := hfac Quotient (fun c => lineVariable (x c)) hx
  have h2 := hfac' Quotient (fun c => lineVariable (x c)) hx
  rw [← Lescop.topRatio_eq_of_lMarkovEquiv _ hx w w' lab lab' hlab hM] at h2
  by_cases hy : ∀ c, (x c : ℂ) - ((x c)⁻¹ : ℂˣ) = 0
  · rw [conwayPotential_eq_dite h1 (e.symm ⟨0, Nat.pos_of_ne_zero hn⟩) fun a => hy _,
      conwayPotential_eq_dite h2 (e'.symm ⟨0, Nat.pos_of_ne_zero hn⟩) fun a => hy _]
  · obtain ⟨c, hc⟩ := not_forall.1 hy
    obtain ⟨b, hb⟩ := exists_baseArc (e.symm c)
    have hs := algebraMap_potentialSum h1 b
    rw [algebraMap_scaledVariable, hb, e.apply_symm_apply] at hs
    rw [conwayPotential_eq_div h1 (a := e.symm c) (by rwa [e.apply_symm_apply])
        (by rwa [e.apply_symm_apply]),
      conwayPotential_eq_div h2 (a := e'.symm c) (by rwa [e'.apply_symm_apply])
        (by rwa [e'.apply_symm_apply]), e.apply_symm_apply, e'.apply_symm_apply]

variable {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F F' : (Fin n → ℂ) → ℂ}

/-- The Alexander–Conway function can be read off every numbered diagram. -/
theorem eq_conwayPotential (h : IsConwayFunction L F) {e : P.Component ≃ Fin n}
    (hP : P.IsNumberedDiagramOfSphere o L e) (u : Fin n → ℂ) :
    F u = conwayPotential P o fun a => Units.mk0 (exp (u (e a))) (exp_ne_zero _) := by
  obtain ⟨hn, P', o', e', hP', hF⟩ := h
  rw [hF, conwayPotential_eq_of_isotopic (.refl L) hn hP' hP
    fun i => Units.mk0 (exp (u i)) (exp_ne_zero _)]

/-- Every link with a component has exactly one Alexander–Conway function. -/
theorem existsUnique (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hn : n ≠ 0) : ∃! F, IsConwayFunction L F := by
  obtain ⟨P, o, e, h⟩ := NumberedDiagramSanity.exists_isNumberedDiagramOfSphere L
  exact ⟨_, ⟨hn, P, o, e, h, fun _ => rfl⟩, fun F hF => funext fun u => eq_conwayPotential hF h u⟩

/-- Isotopic links have the same Alexander–Conway function. -/
theorem eq_of_isotopic (hL : L.IsotopicB L') (h : IsConwayFunction L F)
    (h' : IsConwayFunction L' F') : F = F' := by
  obtain ⟨hn, P', o', e', hP', hF⟩ := h'
  funext u
  rw [hF, eq_conwayPotential h ((NumberedDiagramSanity.isNumberedDiagramOfSphere_congr hL).2 hP')]

/-- The empty link has no Alexander–Conway function. -/
theorem not_isConwayFunction_empty
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (F : (Fin 0 → ℂ) → ℂ) :
    ¬ IsConwayFunction L F :=
  fun h => h.1 rfl

/-- The function of the unknot is `1 / (t - t⁻¹)`, with `t = e^u`. -/
theorem unknot {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (o : (HomflyExample.loops 1).Orientation)
    (hK : (HomflyExample.loops 1).IsDiagramOfSphere o K) (F : (Fin 1 → ℂ) → ℂ) :
    IsConwayFunction K F ↔ F = fun u => 1 / (exp (u 0) - exp (-u 0)) := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 hK
  have hval (u : Fin 1 → ℂ) : conwayPotential (HomflyExample.loops 1) o
      (fun a => Units.mk0 (exp (u (e a))) (exp_ne_zero _)) =
        1 / (exp (u 0) - exp (-u 0)) := by
    have hu (a) : ((Units.mk0 (exp (u (e a))) (exp_ne_zero _) : ℂˣ) : ℂ) -
        ((Units.mk0 (exp (u (e a))) (exp_ne_zero _))⁻¹ : ℂˣ) = exp (u 0) - exp (-u 0) := by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← exp_neg, Subsingleton.elim (e a) 0]
    have hs (b) : potentialSum (HomflyExample.loops 1) o
        (fun d => Units.mk0 (exp (u (e ((HomflyExample.loops 1).componentOf d)))) (exp_ne_zero _))
          b = 1 := by
      rcases b with d | k
      exacts [d.1.elim0, potentialSum_inr_of_unknot k rfl rfl]
    let b₀ : (HomflyExample.loops 1).Dart ⊕ Fin (HomflyExample.loops 1).loops :=
      Sum.inr ⟨0, Nat.one_pos⟩
    by_cases h0 : exp (u 0) - exp (-u 0) = 0
    · rw [h0, div_zero]
      exact conwayPotential_eq_zero_of_potentialSum_ne b₀ ((hu _).trans h0)
        ((hs b₀).trans_ne one_ne_zero)
    · refine conwayPotential_eq_of_forall b₀ ((hu _).trans_ne h0) fun b => ?_
      rw [hs, hu, one_div_mul_cancel h0]
  constructor
  · intro h
    funext u
    rw [eq_conwayPotential h he, hval]
  · rintro rfl
    exact ⟨one_ne_zero, _, o, e, he, fun u => (hval u).symm⟩

/-- The Hopf link with linking number `1` has the function `1`. -/
theorem hopf {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hK : HomflyExample.hopf.IsDiagramOfSphere HomflyExample.hopfPosO K) (F : (Fin 2 → ℂ) → ℂ) :
    IsConwayFunction K F ↔ F = fun _ => 1 := by
  obtain ⟨e, he⟩ := NumberedDiagramSanity.isDiagramOfSphere_iff_exists_numbering.1 hK
  constructor
  · intro h
    funext u
    rw [eq_conwayPotential h he, Checks.HopfLinkPotential.conwayPotential_hopf]
  · rintro rfl
    exact ⟨two_ne_zero, _, _, e, he, fun u =>
      (Checks.HopfLinkPotential.conwayPotential_hopf _).symm⟩

/-- A rational value of the potential function of a numbered diagram is the value of the
Alexander–Conway function at the logarithms of the variables. -/
theorem eq_of_conwayPotential_eq (h : IsConwayFunction L F) {e : P.Component ≃ Fin n}
    (hP : P.IsNumberedDiagramOfSphere o L e) {x : P.Component → ℚˣ} {v : ℚ}
    (b : P.Dart ⊕ Fin P.loops) (hb : (x (Sum.elim P.componentOf P.loopComponent b) : ℚ) -
      ((x (Sum.elim P.componentOf P.loopComponent b))⁻¹ : ℚˣ) ≠ 0)
    (hv : conwayPotential P o x = v) {u : Fin n → ℂ} (hu : ∀ a, exp (u (e a)) = (x a : ℚ)) :
    F u = v := by
  have h1 := map_conwayPotential (o := o) (algebraMap ℚ ℂ) b hb
  rw [hv, eq_ratCast] at h1
  rw [eq_conwayPotential h hP, h1]
  congr 1
  funext a
  ext
  simp [hu]

/-- The Hopf link with linking number `-1` has the value `-1` at `t₁ = 2`, `t₂ = 3`. -/
theorem hopfNeg {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    {e : Example.hopf.Component ≃ Fin 2}
    (hK : Example.hopf.IsNumberedDiagramOfSphere Example.hopfOrientationNeg K e)
    {F : (Fin 2 → ℂ) → ℂ} (hF : IsConwayFunction K F) (u : Fin 2 → ℂ)
    (hu : ∀ a, exp (u (e a)) = (Directed.valuesQ Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1) a : ℚ)) :
    F u = -1 := by
  have h := eq_of_conwayPotential_eq hF hK (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel)
    conwayPotential_hopfNeg hu
  simpa using h

/-- The chain of three circles has the function `t - t⁻¹`, where `t` is the variable of the middle
circle: the value is `2 - 1 / 2` for `t = 2`, with `3` and `5` on the other circles. -/
theorem chain {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {e : Directed.chainDiagram.Component ≃ Fin 3}
    (hK : Directed.chainDiagram.IsNumberedDiagramOfSphere Directed.chain K e)
    {F : (Fin 3 → ℂ) → ℂ} (hF : IsConwayFunction K F) (u : Fin 3 → ℂ)
    (hu : ∀ a, exp (u (e a)) =
      (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1) a : ℚ)) :
    F u = 2 - 1 / 2 := by
  have h := eq_of_conwayPotential_eq hF hK (Sum.inl ((0 : Fin 4), 0)) (by decide +kernel)
    conwayPotential_chain hu
  simpa using h

/-! ### The function up to sign -/

theorem valueAtExp_one (u : Fin n → ℂ) : valueAtExp 1 u = 1 := by
  rw [valueAtExp, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
  simp

theorem valueAtExp_neg (D : AddMonoidAlgebra ℤ (Fin n → ℤ)) (u : Fin n → ℂ) :
    valueAtExp (-D) u = -valueAtExp D u := by
  rw [valueAtExp, valueAtExp, AddMonoidAlgebra.coeff_neg]
  simp [Finsupp.sum]

theorem valueAtExp_add (D D' : AddMonoidAlgebra ℤ (Fin n → ℤ)) (u : Fin n → ℂ) :
    valueAtExp (D + D') u = valueAtExp D u + valueAtExp D' u := by
  rw [valueAtExp, valueAtExp, valueAtExp, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

theorem valueAtExp_single (s : Fin n → ℤ) (u : Fin n → ℂ) :
    valueAtExp (AddMonoidAlgebra.single s 1) u = exp (∑ i, (s i : ℂ) * u i) := by
  rw [valueAtExp, AddMonoidAlgebra.coeff_single]
  simp

/-- Isotopic links have the same functions up to sign. -/
theorem upToSign_of_isotopic (hL : L.IsotopicB L') (h : IsConwayFunctionUpToSign L F) :
    IsConwayFunctionUpToSign L' F := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, (Knot.Link.RootsSanity.isSymmetrizedAlexanderPolynomialInRoots_iff_of_isotopic hL D).1
    hD, h⟩

/-- For a link with two or more components the sign is not determined. -/
theorem upToSign_neg (hn : 2 ≤ n) (h : IsConwayFunctionUpToSign L F) :
    IsConwayFunctionUpToSign L fun u => -F u := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨-D, Knot.Link.RootsSanity.isSymmetrizedAlexanderPolynomialInRoots_neg hD,
    .inl ⟨hn, fun u => ?_⟩⟩
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact (congrArg Neg.neg (h u)).trans (valueAtExp_neg D u).symm
  · omega

/-- A knot has at most one function up to sign. -/
theorem upToSign_knot_eq {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F F' : (Fin 1 → ℂ) → ℂ} (h : IsConwayFunctionUpToSign K F)
    (h' : IsConwayFunctionUpToSign K F') : F = F' := by
  obtain ⟨D, hD, ⟨h2, -⟩ | ⟨-, h0, hF⟩⟩ := h
  · omega
  obtain ⟨D', hD', ⟨h2, -⟩ | ⟨-, h0', hF'⟩⟩ := h'
  · omega
  have hne : D ≠ 0 := by
    rintro rfl
    simp [valueAtExp] at h0
  rcases Knot.Link.RootsSanity.eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomialInRoots hD hD' hne
    with rfl | rfl
  · exact funext fun u => by rw [hF, hF']
  · rw [valueAtExp_neg, h0] at h0'
    norm_num at h0'

/-- Two functions up to sign of a link with two or more components are equal or opposite. -/
theorem upToSign_eq_or_neg (hn : 2 ≤ n) (h : IsConwayFunctionUpToSign L F)
    (h' : IsConwayFunctionUpToSign L F') : F' = F ∨ F' = -F := by
  obtain ⟨D, hD, ⟨-, hF⟩ | ⟨h2, -⟩⟩ := h
  swap
  · omega
  obtain ⟨D', hD', ⟨-, hF'⟩ | ⟨h2, -⟩⟩ := h'
  swap
  · omega
  by_cases hne : D = 0 ∧ D' = 0
  · obtain ⟨rfl, rfl⟩ := hne
    exact .inl (funext fun u => by rw [hF, hF'])
  have key : D' = D ∨ D' = -D := by
    by_cases h0 : D = 0
    · rcases Knot.Link.RootsSanity.eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomialInRoots hD' hD
        fun h0' => hne ⟨h0, h0'⟩ with h | h
      exacts [.inl h.symm, .inr (neg_eq_iff_eq_neg.1 h.symm)]
    · exact Knot.Link.RootsSanity.eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomialInRoots hD hD' h0
  rcases key with rfl | rfl
  · exact .inl (funext fun u => by rw [hF, hF'])
  · exact .inr (funext fun u => by rw [hF', valueAtExp_neg, Pi.neg_apply, hF])

open AddMonoidAlgebra in
/-- Every link with two or more components has a function up to sign. -/
theorem exists_upToSign (hn : 2 ≤ n)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ F, IsConwayFunctionUpToSign L F := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨Δ, hΔ⟩ := L.exists_isMultivariableAlexanderPolynomial
  obtain ⟨ν, hν, -⟩ := StandardForms.Torres.exists_symmetry_exponents hn L hΔ
  let two : (Fin n → ℤ) →+ (Fin n → ℤ) := 2 • AddMonoidHom.id _
  have key : mapDomain (fun u : Fin n → ℤ => -u)
      (single (fun i => ν i - 1) 1 * mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) =
        (-1) ^ n * (single (fun i => ν i - 1) 1 * mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) := by
    have h1 : mapDomain (fun u : Fin n → ℤ => -u) (mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) =
        mapDomain (fun u : Fin n → ℤ => 2 • u) (mapDomain (fun u : Fin n → ℤ => -u) Δ) := by
      rw [mapDomain_mapDomain', mapDomain_mapDomain']
      congr 1
      funext u
      simp
    have h2 : mapDomain (fun u : Fin n → ℤ => 2 • u) ((-1) ^ n * single (fun i => ν i - 1) 1 * Δ) =
        (-1) ^ n * single (2 • fun i => ν i - 1) 1 * mapDomain (fun u : Fin n → ℤ => 2 • u) Δ := by
      change mapDomainRingHom ℤ two _ = (-1) ^ n * _ * mapDomainRingHom ℤ two Δ
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
      congr 2
      exact mapDomain_single
    have h3 : mapDomain (fun u : Fin n → ℤ => -u) (single (fun i => ν i - 1) 1 *
        mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) = single (-fun i => ν i - 1) 1 *
          mapDomain (fun u : Fin n → ℤ => -u) (mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) := by
      change mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ _) _ =
        _ * mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ _) _
      rw [map_mul]
      congr 1
      exact mapDomain_single
    have h4 : (single (-fun i => ν i - 1) 1 * single (2 • fun i => ν i - 1) 1 :
        AddMonoidAlgebra ℤ (Fin n → ℤ)) = single (fun i => ν i - 1) 1 := by
      rw [single_mul_single, mul_one, two_smul, neg_add_cancel_left]
    rw [h3, h1, hν, h2, ← h4]
    ring
  have hD : L.IsSymmetrizedAlexanderPolynomialInRoots
      (single (fun i => ν i - 1) 1 * mapDomain (fun u : Fin n → ℤ => 2 • u) Δ) := by
    refine (Knot.Link.isSymmetrizedAlexanderPolynomial_mapDomain_half_iff _).2
      ⟨Δ, _, hΔ, rfl, ?_⟩
    rw [key]
    rcases n.even_or_odd with h | h
    · exact .inl (by rw [h.neg_one_pow, one_mul])
    · exact .inr (by rw [h.neg_one_pow, neg_one_mul])
  exact ⟨_, _, hD, .inl ⟨hn, fun _ => rfl⟩⟩

/-- The function of the unknot is `1 / (t - t⁻¹)`, its negative is none. -/
theorem upToSign_unknot {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) (F : (Fin 1 → ℂ) → ℂ) :
    IsConwayFunctionUpToSign K F ↔ F = fun u => 1 / (exp (u 0) - exp (-u 0)) := by
  have hD := Knot.Link.RootsSanity.isSymmetrizedAlexanderPolynomialInRoots_unknot_iff K hK
  constructor
  · rintro ⟨D, h, ⟨h2, -⟩ | ⟨-, h0, hF⟩⟩
    · omega
    · funext u
      rcases (hD D).1 h with rfl | rfl
      · rw [hF, valueAtExp_one, Fin.prod_univ_one]
      · rw [valueAtExp_neg, valueAtExp_one] at h0
        norm_num at h0
  · rintro rfl
    exact ⟨1, (hD 1).2 (.inl rfl), .inr ⟨rfl, valueAtExp_one 0, fun u => by
      rw [valueAtExp_one, Fin.prod_univ_one]⟩⟩

/-- The functions of the Hopf link are `1` and `-1`. -/
theorem upToSign_hopf {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) (F : (Fin 2 → ℂ) → ℂ) :
    IsConwayFunctionUpToSign L F ↔ (F = fun _ => 1) ∨ F = fun _ => -1 := by
  have hD := Knot.Link.RootsSanity.isSymmetrizedAlexanderPolynomialInRoots_hopf_iff L h₀ h₁
  constructor
  · rintro ⟨D, h, ⟨-, hF⟩ | ⟨h2, -⟩⟩
    · rcases (hD D).1 h with rfl | rfl
      · exact .inl (funext fun u => by rw [hF, valueAtExp_one])
      · exact .inr (funext fun u => by rw [hF, valueAtExp_neg, valueAtExp_one])
    · omega
  · rintro (rfl | rfl)
    · exact ⟨1, (hD _).2 (.inl rfl), .inl ⟨le_rfl, fun u => (valueAtExp_one u).symm⟩⟩
    · exact ⟨-1, (hD _).2 (.inr rfl), .inl ⟨le_rfl, fun u => by
        rw [valueAtExp_neg, valueAtExp_one]⟩⟩

/-- The function of the trefoil is `(t² - 1 + t⁻²) / (t - t⁻¹)`. -/
theorem upToSign_trefoil (h : Int.gcd 2 3 = 1) (F : (Fin 1 → ℂ) → ℂ) :
    IsConwayFunctionUpToSign (Knot.torusKnot 2 3 h) F ↔
      F = fun u => (exp (2 * u 0) - 1 + exp (-2 * u 0)) / (exp (u 0) - exp (-u 0)) := by
  have hD := Knot.Link.RootsSanity.isSymmetrizedAlexanderPolynomialInRoots_trefoil_iff h
  have hval (u : Fin 1 → ℂ) : valueAtExp (AddMonoidAlgebra.single (fun _ => 2) 1 - 1 +
      AddMonoidAlgebra.single (fun _ => -2) 1) u = exp (2 * u 0) - 1 + exp (-2 * u 0) := by
    rw [sub_eq_add_neg, valueAtExp_add, valueAtExp_add, valueAtExp_neg, valueAtExp_one,
      valueAtExp_single, valueAtExp_single]
    simp [sub_eq_add_neg]
  constructor
  · rintro ⟨D, h, ⟨h2, -⟩ | ⟨-, h0, hF⟩⟩
    · omega
    · funext u
      rcases (hD D).1 h with rfl | rfl
      · rw [hF, hval, Fin.prod_univ_one]
      · rw [valueAtExp_neg, hval] at h0
        norm_num at h0
  · rintro rfl
    exact ⟨_, (hD _).2 (.inl rfl), .inr ⟨rfl, by rw [hval]; norm_num, fun u => by
      rw [hval, Fin.prod_univ_one]⟩⟩

end Published3.ConwayFunctionTest
