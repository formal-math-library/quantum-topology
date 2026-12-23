import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Jets
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace

/-!
# Perturbing the projection of a tangle

The strands of a tangle are pushed parallel to the plane of the drawing by trigonometric
polynomials times weights that vanish to infinite order at the ends of arcs and near the free
ones. Where the weights are not zero the values and the first two derivatives of the pushed
projection at up to six points take all values.
-/

noncomputable section

open Set Function Module
open scoped ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The projection to the plane of the drawing. -/
def planePart : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

/-- The plane of the drawing inside space. -/
def planeLift : ℝ × ℝ →L[ℝ] Space :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : Space)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1 : Space)

/-- The projection in coordinates. -/
@[simp] lemma planePart_apply (x : Space) : planePart x = (x 0, x 1) := rfl

/-- The lift has the given first coordinate. -/
@[simp] lemma planeLift_apply_zero (v : ℝ × ℝ) : planeLift v 0 = v.1 := by simp [planeLift]

/-- The lift has the given second coordinate. -/
@[simp] lemma planeLift_apply_one (v : ℝ × ℝ) : planeLift v 1 = v.2 := by simp [planeLift]

/-- The lift is level. -/
@[simp] lemma planeLift_apply_two (v : ℝ × ℝ) : planeLift v 2 = 0 := by simp [planeLift]

/-- The weight at the beginning of an arc: it vanishes to infinite order at the end, and on an
interval of length `η` if the end is free. -/
def endFactor (G : Tangle κ Coupon) (η : ℝ) (i : Fin G.numEdges) (b : Fin 2) (u : ℝ) : ℝ :=
  open Classical in Real.smoothTransition (if IsFreeEnd G i b then u - η else u)

/-- The weight of a strand: one on a loop, and on an arc the product of the weights at the two
ends. -/
def weight (G : Tangle κ Coupon) (η : ℝ) : G.Strand → ℝ → ℝ :=
  Sum.elim (fun _ _ => 1) fun i t => endFactor G η i 0 t * endFactor G η i 1 (1 - t)

/-- The parameters at which a strand is moved. -/
def movingSet (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) : Set ℝ :=
  {t | t ∈ interior (G.domain e) ∧ weight G η e t ≠ 0}

/-- The weights are smooth. -/
lemma contDiff_weight (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) :
    ContDiff ℝ ∞ (weight G η e) := by
  classical
  have h : ∀ (i : Fin G.numEdges) (b : Fin 2), ContDiff ℝ ∞ (endFactor G η i b) := fun i b => by
    unfold endFactor
    split_ifs <;> exact Real.smoothTransition.contDiff.comp (by fun_prop)
  rcases e with i | i
  · exact contDiff_const
  · exact (h i 0).mul ((h i 1).comp (contDiff_const.sub contDiff_id))

/-- The moved parameters form an open set. -/
lemma isOpen_movingSet (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) :
    IsOpen (movingSet G η e) :=
  isOpen_interior.inter ((contDiff_weight G η e).continuous.isOpen_preimage _ isOpen_ne)

/-- The coefficients of a push of the projection. -/
abbrev PushCoefficients (G : Tangle κ Coupon) : Type :=
  Fin (Fintype.card G.Strand) → TrigIndex → ℝ × ℝ

/-- The number of a strand. -/
def strandIndex (G : Tangle κ Coupon) (e : G.Strand) : Fin (Fintype.card G.Strand) :=
  Fintype.equivFin G.Strand e

/-- The displacement of a strand in the plane. -/
def pushPlane (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand) (t : ℝ) :
    ℝ × ℝ :=
  weight G η e t • trigDeriv 0 a (strandIndex G e) t

/-- The pushed strands. -/
def pushCurve (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand) (t : ℝ) :
    Space :=
  G.curve e t + planeLift (pushPlane G η a e t)

/-- The displacement is smooth in the coefficients and the parameter. -/
lemma contDiff_pushPlane (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) :
    ContDiff ℝ ∞ fun q : PushCoefficients G × ℝ => pushPlane G η q.1 e q.2 :=
  ((contDiff_weight G η e).comp contDiff_snd).smul (contDiff_trigDeriv 0 (strandIndex G e))

/-- The pushed strands are smooth. -/
lemma contDiffOn_pushCurve (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand) :
    ContDiffOn ℝ ∞ (pushCurve G η a e) (G.domain e) :=
  (contDiffOn_curve G e).add (planeLift.contDiff.comp
    ((contDiff_pushPlane G η e).comp (contDiff_const.prodMk contDiff_id))).contDiffOn

/-- The pushed loops are periodic. -/
lemma periodic_pushCurve (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G)
    (i : Fin G.numLoops) : Periodic (pushCurve G η a (Sum.inl i)) 1 := fun t => by
  simp only [pushCurve, pushPlane, periodic_curve G i t, periodic_trigDeriv 0 a _ t]
  rfl

/-- A push keeps the depths. -/
lemma pushCurve_two (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand)
    (t : ℝ) : pushCurve G η a e t 2 = G.curve e t 2 := by
  simp [pushCurve]

/-- The values and the first two derivatives of a plane curve. -/
def curveJet (c : ℝ → ℝ × ℝ) (t : ℝ) : Fin 3 → ℝ × ℝ := ![c t, deriv c t, deriv (deriv c) t]

/-- The values and derivatives of the projections of given strands at given parameters. -/
def planeJets (p : G.Strand → ℝ → Space) {k : ℕ} (s : Fin k → G.Strand) (t : Fin k → ℝ) :
    Fin k → Fin 3 → ℝ × ℝ :=
  fun l => curveJet (fun u => planePart (p (s l) u)) (t l)

/-- What a push adds to the values and derivatives at given parameters. -/
def pushJets (G : Tangle κ Coupon) (η : ℝ) {k : ℕ} (s : Fin k → G.Strand) (t : Fin k → ℝ)
    (a : PushCoefficients G) (l : Fin k) : Fin 3 → ℝ × ℝ :=
  let χ := weight G η (s l)
  let T := fun r => trigDeriv r a (strandIndex G (s l)) (t l)
  ![χ (t l) • T 0, deriv χ (t l) • T 0 + χ (t l) • T 1,
    deriv (deriv χ) (t l) • T 0 + (2 * deriv χ (t l)) • T 1 + χ (t l) • T 2]

/-- The derivatives of a push. -/
lemma curveJet_pushPlane (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) (e : G.Strand)
    (t : ℝ) :
    curveJet (pushPlane G η a e) t = pushJets G η (fun _ : Fin 1 => e) (fun _ => t) a 0 := by
  set χ := weight G η e with hχ
  have hχ' : ContDiff ℝ ∞ (deriv χ) := contDiff_deriv_top (contDiff_weight G η e)
  set T := fun r => trigDeriv r a (strandIndex G e) with hT
  have h1 : ∀ u, HasDerivAt (pushPlane G η a e) (deriv χ u • T 0 u + χ u • T 1 u) u := fun u =>
    ((((contDiff_weight G η e).differentiable (by simp)) u).hasDerivAt.smul
      (hasDerivAt_trigDeriv 0 a _ u)).congr_deriv (by rw [add_comm])
  have h2 : HasDerivAt (fun u => deriv χ u • T 0 u + χ u • T 1 u)
      (deriv (deriv χ) t • T 0 t + (2 * deriv χ t) • T 1 t + χ t • T 2 t) t := by
    refine ((((hχ'.differentiable (by simp)) t).hasDerivAt.smul
      (hasDerivAt_trigDeriv 0 a (strandIndex G e) t)).fun_add
        ((((contDiff_weight G η e).differentiable (by simp)) t).hasDerivAt.smul
          (hasDerivAt_trigDeriv 1 a (strandIndex G e) t))).congr_deriv ?_
    show deriv χ t • T 1 t + deriv (deriv χ) t • T 0 t +
      (χ t • T 2 t + deriv χ t • T 1 t) = _
    module
  simp only [curveJet, pushJets]
  rw [funext fun u => (h1 u).deriv, h2.deriv]
  rfl

/-- The jets of the pushed projection are those of the old one plus the shifts. -/
lemma planeJets_pushCurve (G : Tangle κ Coupon) (η : ℝ) (a : PushCoefficients G) {k : ℕ}
    (s : Fin k → G.Strand) (t : Fin k → ℝ) (ht : ∀ l, t l ∈ interior (G.domain (s l))) :
    planeJets (pushCurve G η a) s t = planeJets G.curve s t + pushJets G η s t a := by
  funext l
  set f : ℝ → ℝ × ℝ := fun u => planePart (G.curve (s l) u)
  set g : ℝ → ℝ × ℝ := pushPlane G η a (s l)
  have hf : ContDiffOn ℝ ∞ f (interior (G.domain (s l))) :=
    (planePart.contDiff.comp_contDiffOn (contDiffOn_curve G (s l))).mono interior_subset
  have hg : ContDiff ℝ ∞ g := (contDiff_pushPlane G η (s l)).comp
    (contDiff_const.prodMk contDiff_id)
  have hfg : (fun u => planePart (pushCurve G η a (s l) u)) = fun u => f u + g u := by
    funext u
    show planePart (G.curve (s l) u + planeLift (g u)) = _
    rw [map_add]
    congr 1
    simp
  have hd : deriv (fun u => f u + g u) =ᶠ[nhds (t l)] fun u => deriv f u + deriv g u := by
    filter_upwards [isOpen_interior.mem_nhds (ht l)] with u hu
    exact deriv_fun_add ((hf.contDiffAt (isOpen_interior.mem_nhds hu)).differentiableAt (by simp))
      (hg.differentiable (by simp) u)
  have hd2 : deriv (deriv fun u => f u + g u) (t l) = deriv (deriv f) (t l) + deriv (deriv g) (t l)
      := by
    rw [hd.deriv_eq]
    exact deriv_fun_add ((((hf.deriv_of_isOpen (m := ∞) isOpen_interior (by simp))).contDiffAt
      (isOpen_interior.mem_nhds (ht l))).differentiableAt (by simp))
      ((contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp) (t l))
  have hfinal : planeJets (pushCurve G η a) s t l = curveJet f (t l) + curveJet g (t l) := by
    show curveJet (fun u => planePart (pushCurve G η a (s l) u)) (t l) = _
    rw [hfg]
    simp only [curveJet, hd2, hd.eq_of_nhds]
    simp
  rw [hfinal, Pi.add_apply, curveJet_pushPlane]
  rfl

/-- The shifts of the jets, as a linear map of the coefficients. -/
def pushJetsMap (G : Tangle κ Coupon) (η : ℝ) {k : ℕ} (s : Fin k → G.Strand) (t : Fin k → ℝ) :
    PushCoefficients G →L[ℝ] Fin k → Fin 3 → ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := pushJets G η s t
      map_add' := fun p q => by
        funext l j
        fin_cases j <;> simp [pushJets, trigDeriv_add] <;> module
      map_smul' := fun c p => by
        funext l j
        fin_cases j <;> simp [pushJets, trigDeriv_smul] <;> module }

/-- Where the weights are not zero the shifts take all values. -/
lemma pushJetsMap_surjective (η : ℝ) {k : ℕ} (hk : k ≤ 6) (s : Fin k → G.Strand) (t : Fin k → ℝ)
    (hw : ∀ l, weight G η (s l) (t l) ≠ 0)
    (hne : ∀ l l', l ≠ l' → s l = s l' → ∀ n : ℤ, t l' ≠ t l + n) :
    Surjective (pushJetsMap G η s t) := fun J => by
  set χ := fun l => weight G η (s l)
  let T₀ : Fin k → ℝ × ℝ := fun l => (χ l (t l))⁻¹ • J l 0
  let T₁ : Fin k → ℝ × ℝ := fun l => (χ l (t l))⁻¹ • (J l 1 - deriv (χ l) (t l) • T₀ l)
  let T₂ : Fin k → ℝ × ℝ := fun l => (χ l (t l))⁻¹ •
    (J l 2 - deriv (deriv (χ l)) (t l) • T₀ l - (2 * deriv (χ l) (t l)) • T₁ l)
  obtain ⟨a, ha⟩ := exists_trigDeriv_eq hk (fun l => strandIndex G (s l)) t
    (fun l l' hll h => h.2.elim fun n hn => hne l l' hll
      ((Fintype.equivFin G.Strand).injective h.1) n hn) fun l => ![T₀ l, T₁ l, T₂ l, 0]
  refine ⟨a, funext fun l => ?_⟩
  have h0 := ha l 0
  have h1 := ha l 1
  have h2 := ha l 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  show pushJets G η s t a l = J l
  simp only [pushJets, h0, h1, h2]
  have hχ : χ l (t l) ≠ 0 := hw l
  funext j
  fin_cases j <;> simp [T₀, T₁, T₂, χ] <;> simp [χ, smul_smul, hχ]

/-- Equations on the jets at moved parameters of different points, in more dimensions than the
unknowns have, are solved by few pushes. -/
theorem dimH_setOf_pushJets_lt (η : ℝ) {k q : ℕ} (hk₀ : 0 < k) (hk : k ≤ 6)
    (s : Fin k → G.Strand) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : (Fin q → ℝ) → (Fin k → Fin 3 → ℝ × ℝ) →L[ℝ] V}
    (hL : ContDiff ℝ 1 L) (hsurj : ∀ μ, Surjective (L μ)) (c : V)
    (hdim : k + q < finrank ℝ V) :
    dimH {a : PushCoefficients G | ∃ (t : Fin k → ℝ) (μ : Fin q → ℝ),
      (∀ l, t l ∈ movingSet G η (s l)) ∧ (∀ l l', l ≠ l' → s l = s l' → ∀ n : ℤ, t l' ≠ t l + n) ∧
        L μ (planeJets (pushCurve G η a) s t) = c} < finrank ℝ (PushCoefficients G) := by
  let U : Set ((Fin k → ℝ) × (Fin q → ℝ)) :=
      (⋂ l, {x : (Fin k → ℝ) × (Fin q → ℝ) | x.1 l ∈ movingSet G η (s l)}) ∩
    ⋂ l, ⋂ l', {x : (Fin k → ℝ) × (Fin q → ℝ) | l ≠ l' → s l = s l' → ∀ n : ℤ, x.1 l' ≠ x.1 l + n}
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun l =>
      (isOpen_movingSet G η (s l)).preimage (by fun_prop)).inter
        (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' => ?_)
    by_cases h : l ≠ l' ∧ s l = s l'
    · have : {x : (Fin k → ℝ) × (Fin q → ℝ) | l ≠ l' → s l = s l' → ∀ n : ℤ, x.1 l' ≠ x.1 l + n} =
          (fun x : (Fin k → ℝ) × (Fin q → ℝ) => x.1 l' - x.1 l) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
        ext x
        simp only [h.1, h.2, ne_eq, not_false_eq_true, true_implies, mem_ofPred_eq, mem_preimage,
          mem_compl_iff, mem_range, not_exists]
        exact forall_congr' fun n => not_congr ⟨fun e => by linarith, fun e => by linarith⟩
      rw [this]
      exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage (by fun_prop)
    · have : {x : (Fin k → ℝ) × (Fin q → ℝ) | l ≠ l' → s l = s l' → ∀ n : ℤ, x.1 l' ≠ x.1 l + n} =
          univ :=
        eq_univ_of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]
      exact isOpen_univ
  have hP : 0 < finrank ℝ (PushCoefficients G) := by
    have : Nonempty (Fin (Fintype.card G.Strand)) := ⟨strandIndex G (s ⟨0, hk₀⟩)⟩
    exact finrank_pos
  have ht : ∀ l, ContDiffOn ℝ 1 (fun x : (Fin k → ℝ) × (Fin q → ℝ) => x.1 l) U := fun l =>
      by fun_prop
  let A : (Fin k → ℝ) × (Fin q → ℝ) → PushCoefficients G →L[ℝ] V := fun x => (L x.2).comp
      (pushJetsMap G η s x.1)
  have hA : ContDiffOn ℝ 1 A U := by
    refine contDiffOn_clm_apply.2 fun a =>
      (hL.comp contDiff_snd).contDiffOn.clm_apply (contDiffOn_pi.2 fun l => ?_)
    have hT : ∀ r : ℕ,
        ContDiffOn ℝ 1 (fun x : (Fin k → ℝ) × (Fin q → ℝ) => trigDeriv r a (strandIndex G (s l))
            (x.1 l)) U := fun r =>
      (((contDiff_trigDeriv r (strandIndex G (s l))).comp
        (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top)).comp_contDiffOn
          (g := fun u => trigDeriv r a (strandIndex G (s l)) u) (ht l)
    have hχ := contDiff_weight G η (s l)
    have hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiffOn ℝ 1
        (fun x : (Fin k → ℝ) × (Fin q → ℝ) => f (x.1 l)) U :=
      fun f hf => (hf.of_le (mod_cast le_top)).comp_contDiffOn (ht l)
    have h0 := hw _ hχ
    have h1 := hw _ (contDiff_deriv_top hχ)
    have h2 := hw _ (contDiff_deriv_top (contDiff_deriv_top hχ))
    refine contDiffOn_pi.2 fun j => ?_
    fin_cases j
    exacts [h0.smul (hT 0), (h1.smul (hT 0)).add (h0.smul (hT 1)),
      ((h2.smul (hT 0)).add ((contDiffOn_const.mul h1).smul (hT 1))).add (h0.smul (hT 2))]
  let b : (Fin k → ℝ) × (Fin q → ℝ) → V := fun x => L x.2 (planeJets G.curve s x.1) - c
  have hb : ContDiffOn ℝ 1 b U := by
    refine ((hL.comp contDiff_snd).contDiffOn.clm_apply
      (contDiffOn_pi.2 fun l => ?_)).sub contDiffOn_const
    have hO : IsOpen (interior (G.domain (s l))) := isOpen_interior
    have hf : ContDiffOn ℝ ∞ (fun u => planePart (G.curve (s l) u)) (interior (G.domain (s l))) :=
      (planePart.contDiff.comp_contDiffOn (contDiffOn_curve G (s l))).mono interior_subset
    have hf1 := hf.deriv_of_isOpen (m := ∞) hO (by simp)
    have hf2 := hf1.deriv_of_isOpen (m := ∞) hO (by simp)
    have hmap : MapsTo (fun x : (Fin k → ℝ) × (Fin q → ℝ) => x.1 l) U (interior (G.domain (s l))) :=
        fun x hx =>
      (mem_iInter.1 hx.1 l).1
    refine contDiffOn_pi.2 fun j => ?_
    fin_cases j
    exacts [(hf.of_le (mod_cast le_top)).comp (ht l) hmap,
      (hf1.of_le (mod_cast le_top)).comp (ht l) hmap,
      (hf2.of_le (mod_cast le_top)).comp (ht l) hmap]
  have hsurjA : ∀ x ∈ U, Surjective (A x) := fun x hx => (hsurj x.2).comp
    (pushJetsMap_surjective η hk s x.1 (fun l => (mem_iInter.1 hx.1 l).2)
      fun l l' => mem_iInter.1 (mem_iInter.1 hx.2 l) l')
  refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hU hA hb hsurjA
    (by simpa [Module.finrank_prod] using hdim) hP)
  rintro a ⟨t, μ, hm, hne, he⟩
  refine ⟨(t, μ), ⟨mem_iInter.2 hm, mem_iInter.2 fun l => mem_iInter.2 fun l' => hne l l'⟩, ?_⟩
  rw [planeJets_pushCurve G η a s t (fun l => (hm l).1), map_add] at he
  show L μ (pushJets G η s t a) + (L μ (planeJets G.curve s t) - c) = 0
  rw [← he]
  abel

end Canon.Skein.RibbonTangle
