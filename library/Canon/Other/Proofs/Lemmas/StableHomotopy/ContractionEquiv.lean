import Canon.Other.Proofs.StableHomotopy.ThomContraction
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneRotation
import Canon.Other.Proofs.Lemmas.StableHomotopy.StageLift

/-!
# A contraction with a section is a stable equivalence

Adding the omitted frame vector as a new first auxiliary coordinate inverts the contraction one
stage later: one composite is the suspension, the other is homotopic to it by turning the plane of
the omitted frame vector and the new coordinate, and by moving Milnor's space.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Filter Set
open scoped unitInterval Topology
open Topology.Homotopy

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {D : ThomDatum ι} {D' : ThomDatum ι'}

/-- A section of the homomorphism of a contraction that identifies the two subgroups. -/
structure ThomDatum.Contraction.Section (C : D.Contraction D') where
  /-- The section. -/
  hom : D'.K →* D.K
  continuous_hom : Continuous hom
  hom_hom : ∀ g, C.hom (hom g) = g
  mem_N : ∀ n ∈ D'.N, hom n ∈ D.N
  hom_hom_of_mem : ∀ n ∈ D.N, hom (C.hom n) = n

namespace ThomDatum.Contraction

variable (C : D.Contraction D') {q : ℕ}

/-- The bijection of ambient coordinates. -/
def ambientEquiv (q : ℕ) : ι' ⊕ Fin (1 + q) ≃ ι ⊕ Fin q :=
  Equiv.ofBijective _ (C.ambientFun_bijective q)

/-- A vector of the smaller coordinates in the larger ones with one more auxiliary coordinate. -/
def pushStage (w : Ambient ι' (1 + q)) : Ambient ι (q + 1) :=
  raiseVector fun k => w ((C.ambientEquiv q).symm k)

theorem pushStage_comp_ambientFun (g : Ambient ι q) :
    C.pushStage (fun k => g (C.ambientFun q k)) = raiseVector g := by
  refine congrArg raiseVector (funext fun k => ?_)
  exact congrArg g ((C.ambientEquiv q).apply_symm_apply k)

theorem pushStage_ambientFun (w : Ambient ι' (1 + q)) (k : ι' ⊕ Fin (1 + q + 1)) :
    C.pushStage w (C.ambientFun (q + 1) k) = raiseVector w k := by
  rcases k with i | b
  · simp only [pushStage, raiseVector, ambientFun, Sum.elim_inl, Function.comp_apply]
    exact congrArg w ((C.ambientEquiv q).symm_apply_eq.2 rfl)
  · induction b using Fin.cases with
    | zero => simp [pushStage, raiseVector, ambientFun]
    | succ b =>
      simp only [pushStage, raiseVector, ambientFun, Sum.elim_inr, Fin.val_succ, Fin.cons_succ,
        Function.comp_apply]
      by_cases hb : (b : ℕ) < q
      · rw [dif_pos (by omega : (b : ℕ) + 1 < q + 1), Sum.elim_inr,
          show (⟨(b : ℕ) + 1, by omega⟩ : Fin (q + 1)) = Fin.succ ⟨b, hb⟩ from rfl, Fin.cons_succ]
        exact congrArg w
          ((C.ambientEquiv q).symm_apply_eq.2 (by simp [ambientEquiv, ambientFun, hb]))
      · rw [dif_neg (by omega : ¬(b : ℕ) + 1 < q + 1), Sum.elim_inl]
        exact congrArg w
          ((C.ambientEquiv q).symm_apply_eq.2 (by simp [ambientEquiv, ambientFun, hb]))

theorem pushStage_dotProduct (v w : Ambient ι' (1 + q)) :
    C.pushStage v ⬝ᵥ C.pushStage w = v ⬝ᵥ w := by
  rw [pushStage, pushStage, raiseVector_dotProduct]
  exact (C.ambientEquiv q).symm.sum_comp fun k => v k * w k

theorem pushStage_dotProduct_newAxis (v : Ambient ι' (1 + q)) : C.pushStage v ⬝ᵥ newAxis = 0 :=
  raiseVector_dotProduct_newAxis _

theorem continuous_pushStage : Continuous (C.pushStage : Ambient ι' (1 + q) → _) :=
  continuous_raiseVector.comp (continuous_pi fun _ => continuous_apply _)

theorem isClosedEmbedding_pushStage :
    IsClosedEmbedding (C.pushStage : Ambient ι' (1 + q) → _) := by
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun w k => w ((C.ambientFun q k).map id Fin.succ)) (fun v => funext fun k => ?_)
    (continuous_pi fun _ => continuous_apply _) C.continuous_pushStage
  have h : ∀ (u : Ambient ι q) (k : ι ⊕ Fin q), raiseVector u (k.map id Fin.succ) = u k := by
    rintro u (a | a) <;> simp [raiseVector]
  exact (h _ _).trans (congrArg v ((C.ambientEquiv q).symm_apply_apply k))

theorem continuous_pushStagePoint :
    Continuous (OnePoint.map (C.pushStage : Ambient ι' (1 + q) → _)) := by
  refine OnePoint.continuous_map C.continuous_pushStage ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact C.isClosedEmbedding_pushStage.tendsto_cocompact

/-- The frame with the new coordinate vector at the special coordinate. -/
def liftFrame (f : Frame ι' (1 + q)) : Frame ι (q + 1) :=
  ⟨Function.extend C.coord (fun i => C.pushStage (f.1 i)) fun _ => newAxis, fun a b => by
    have hs : ¬∃ i, C.coord i = C.special := fun ⟨i, hi⟩ => C.coord_ne i hi
    show Function.extend C.coord _ _ a ⬝ᵥ Function.extend C.coord _ _ b = _
    by_cases ha : a = C.special <;> by_cases hb : b = C.special
    · subst ha hb
      simp [Function.extend_apply' _ _ _ hs, newAxis_dotProduct_self]
    · obtain ⟨j, rfl⟩ := C.exists_coord b hb
      subst ha
      rw [Function.extend_apply' _ _ _ hs, C.coord.injective.extend_apply, dotProduct_comm,
        pushStage_dotProduct_newAxis, if_neg (Ne.symm hb)]
    · obtain ⟨i, rfl⟩ := C.exists_coord a ha
      subst hb
      rw [Function.extend_apply' _ _ _ hs, C.coord.injective.extend_apply,
        pushStage_dotProduct_newAxis, if_neg ha]
    · obtain ⟨i, rfl⟩ := C.exists_coord a ha
      obtain ⟨j, rfl⟩ := C.exists_coord b hb
      rw [C.coord.injective.extend_apply, C.coord.injective.extend_apply, pushStage_dotProduct]
      exact (f.sum_mul i j).trans (by simp [C.coord.injective.eq_iff])⟩

theorem liftFrame_coord (f : Frame ι' (1 + q)) (i : ι') :
    (C.liftFrame f).1 (C.coord i) = C.pushStage (f.1 i) := by
  show Function.extend C.coord (fun i => C.pushStage (f.1 i)) (fun _ => newAxis) _ = _
  rw [C.coord.injective.extend_apply]

theorem liftFrame_special (f : Frame ι' (1 + q)) : (C.liftFrame f).1 C.special = newAxis := by
  show Function.extend C.coord (fun i => C.pushStage (f.1 i)) (fun _ => newAxis) _ = _
  rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => C.coord_ne i hi]

theorem continuous_liftFrame : Continuous (C.liftFrame (q := q)) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  by_cases ha : a = C.special
  · subst ha
    simp only [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => C.coord_ne i hi]
    exact continuous_const
  · obtain ⟨i, rfl⟩ := C.exists_coord a ha
    simp only [C.coord.injective.extend_apply]
    exact C.continuous_pushStage.comp (continuous_pi (Frame.continuous_coord i))

namespace Section

variable {C} (J : C.Section)

theorem liftFrame_smul {n : D'.K} (hn : n ∈ D'.N) (f : Frame ι' (1 + q)) :
    C.liftFrame (D'.ρ n • f) = D.ρ (J.hom n) • C.liftFrame f := by
  obtain ⟨h1, h2⟩ := C.extendsMatrix _ (J.mem_N n hn)
  rw [J.hom_hom] at h1
  refine Subtype.ext (funext fun a => ?_)
  rw [Frame.smul_coe]
  by_cases ha : a = C.special
  · subst ha
    have hs : C.special ∉ Set.range C.coord := fun ⟨i, hi⟩ => C.coord_ne i hi
    simp only [h2 _ _ (Or.inl hs), ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, C.liftFrame_special]
  · obtain ⟨i, rfl⟩ := C.exists_coord a ha
    rw [C.liftFrame_coord]
    refine Eq.trans ?_ (Fintype.sum_of_injective C.coord C.coord.injective
      (fun k => (D'.ρ n).1 i k • C.pushStage (f.1 k)) _ (fun b hb => ?_) fun k => ?_)
    · funext k
      simp only [pushStage, raiseVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rcases k with k | k
      · simp [Frame.smul_coe]
      · induction k using Fin.cases <;> simp [Frame.smul_coe]
    · rw [h2 _ _ (Or.inr hb), if_neg fun e => hb ⟨i, e⟩, zero_smul]
    · rw [h1, C.liftFrame_coord]

/-- The point one stage later. -/
def liftPoint (p : D'.Point (1 + q)) : D.Point (q + 1) :=
  ⟨(UniversalSpace.map J.hom p.1.1, C.liftFrame p.1.2.1, OnePoint.map C.pushStage p.1.2.2),
    fun w hw a => by
      induction hv : p.1.2.2 using OnePoint.rec with
      | infty => simp [hv] at hw
      | coe v =>
        simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
        subst hw
        show (C.liftFrame p.1.2.1).1 a ⬝ᵥ C.pushStage v = 0
        by_cases ha : a = C.special
        · subst ha
          rw [C.liftFrame_special, dotProduct_comm, pushStage_dotProduct_newAxis]
        · obtain ⟨i, rfl⟩ := C.exists_coord a ha
          rw [C.liftFrame_coord, pushStage_dotProduct]
          exact p.2 v hv i⟩

theorem continuous_liftPoint : Continuous (J.liftPoint (q := q)) :=
  Continuous.subtype_mk
    (((UniversalSpace.continuous_map J.continuous_hom).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
      ((C.continuous_liftFrame.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (C.continuous_pushStagePoint.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

/-- The class one stage later. -/
def liftClass : C(D'.ThomSpace (1 + q), D.ThomSpace (q + 1)) :=
  ⟨Quotient.map J.liftPoint fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨by simp [liftPoint, ha], by simp [liftPoint, hb]⟩
    · exact Or.inr ⟨J.hom n, J.mem_N n hn, Subtype.ext (Prod.ext
        (UniversalSpace.map_smul J.hom n a.1.1).symm
        (Prod.ext (J.liftFrame_smul hn a.1.2.1).symm rfl))⟩,
    J.continuous_liftPoint.quotient_map' _⟩

theorem liftClass_basePoint : J.liftClass (D'.basePoint (1 + q)) = D.basePoint (q + 1) :=
  Quotient.sound (Or.inl ⟨rfl, rfl⟩)

/-- Contracting after lifting is the suspension. -/
theorem point_liftPoint (p : D'.Point (1 + q)) (t : I) :
    C.point (J.liftPoint p, t) = D'.suspendPoint (t, p) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext (Subtype.ext (funext fun i => funext fun k => ?_)) ?_))
  · refine (UniversalSpace.map_map J.hom C.hom p.1.1).trans ?_
    refine Subtype.ext (funext fun l => ?_)
    show Cone.map (C.hom ∘ J.hom) (p.1.1.1 l) = p.1.1.1 l
    induction p.1.1.1 l using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (J.hom_hom a.2))
  · show (C.liftFrame p.1.2.1).1 (C.coord i) (C.ambientFun (q + 1) k) = _
    rw [C.liftFrame_coord, C.pushStage_ambientFun]
    rfl
  · show C.loopVector (source (J.liftPoint p, t)) = suspendVector (1 + q) (t, p.1.2.2)
    by_cases h : ∃ τ v, intervalChart τ = t ∧ p.1.2.2 = ((v : Ambient ι' (1 + q)) : OnePoint _)
    · obtain ⟨τ, v, rfl, hv⟩ := h
      have hl : (J.liftPoint p).1.2.2 = (C.pushStage v : OnePoint _) := by simp [liftPoint, hv]
      let z : Chart ι (q + 1) := ⟨(τ, C.liftFrame p.1.2.1, C.pushStage v), (J.liftPoint p).2 _ hl⟩
      have hz : chart z = source (J.liftPoint p, intervalChart τ) :=
        Subtype.ext (Prod.ext rfl (Prod.ext rfl hl.symm))
      rw [← hz, C.loopVector_chart, hv,
        show (intervalChart τ, (v : OnePoint (Ambient ι' (1 + q)))) =
          suspensionChart (1 + q) ((splitFirst (1 + q)).symm (τ, v)) by simp [suspensionChart],
        suspendVector, collapseMap, (isOpenEmbedding_suspensionChart _).injective.extend_apply]
      refine congrArg _ (funext fun k => ?_)
      rw [splitFirst_symm_apply]
      show C.pushStage v _ + τ * (C.liftFrame p.1.2.1).1 C.special _ = _
      rw [C.liftFrame_special, C.pushStage_ambientFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      rcases k with a | a
      · simp [newAxis, ambientFun]
      · induction a using Fin.cases with
        | zero => simp [newAxis, ambientFun]
        | succ a =>
          by_cases ha : (a : ℕ) < q
          · simp [newAxis, ambientFun, ha, Fin.succ_ne_zero, Fin.mk_eq_zero]
          · simp [newAxis, ambientFun, ha, Fin.succ_ne_zero]
    · have hr : source (J.liftPoint p, t) ∉ Set.range (chart : Chart ι (q + 1) → _) := by
        rintro ⟨x, hx⟩
        refine h ?_
        induction hv : p.1.2.2 using OnePoint.rec with
        | infty =>
          have := congrArg (fun s : Source ι (q + 1) => s.1.2.2) hx
          simp [chart, source, liftPoint, hv] at this
        | coe v => exact ⟨x.1.1, v, congrArg (fun s : Source ι (q + 1) => s.1.1) hx, rfl⟩
      rw [C.loopVector_of_notMem hr]
      symm
      unfold suspendVector collapseMap
      refine (Function.extend_apply' _ _ _ ?_).trans rfl
      rintro ⟨w, hw⟩
      exact h ⟨_, _, congrArg Prod.fst hw, (congrArg Prod.snd hw).symm⟩

/-- The composite of the homomorphism with its section, on Milnor's space. -/
def retract : C(UniversalSpace D.K, UniversalSpace D.K) :=
  ⟨fun x => UniversalSpace.map J.hom (UniversalSpace.map C.hom x),
    (UniversalSpace.continuous_map J.continuous_hom).comp
      (UniversalSpace.continuous_map C.continuous_hom)⟩

theorem retract_smul (n : D.K) (hn : n ∈ D.N) (x : UniversalSpace D.K) :
    J.retract (n • x) = n • J.retract x := by
  show UniversalSpace.map J.hom (UniversalSpace.map C.hom (n • x)) = _
  rw [UniversalSpace.map_smul, UniversalSpace.map_smul, J.hom_hom_of_mem n hn]
  rfl

end Section

theorem special_eq {n : D.K} (hn : n ∈ D.N) (f : Frame ι q) :
    (D.ρ n • f).1 C.special = f.1 C.special := by
  rw [C.smul_special (C.scales_of_mem hn)]
  simp

/-- The rotation, at the stage `r`, of the plane of the omitted frame vector and the new
coordinate. -/
def turnMap (r : I) (f : Frame ι q) : Ambient ι (q + 1) →ₗ[ℝ] Ambient ι (q + 1) :=
  planeRotation (Real.cos (r * (Real.pi / 2))) (Real.sin (r * (Real.pi / 2)))
    (raiseVector (f.1 C.special)) newAxis

theorem turnMap_dotProduct (r : I) (f : Frame ι q) (v w : Ambient ι (q + 1)) :
    C.turnMap r f v ⬝ᵥ C.turnMap r f w = v ⬝ᵥ w :=
  planeRotation_dotProduct (Real.cos_sq_add_sin_sq _)
    (by rw [raiseVector_dotProduct]; exact (f.sum_mul _ _).trans (if_pos rfl))
    newAxis_dotProduct_self (raiseVector_dotProduct_newAxis _) v w

theorem continuous_turnMap :
    Continuous fun p : (I × Frame ι q) × Ambient ι (q + 1) => C.turnMap p.1.1 p.1.2 p.2 := by
  have ha : Continuous fun p : (I × Frame ι q) × Ambient ι (q + 1) =>
      (p.1.1 : ℝ) * (Real.pi / 2) :=
    ((continuous_subtype_val.comp continuous_fst).comp continuous_fst).mul continuous_const
  have hu : Continuous fun p : (I × Frame ι q) × Ambient ι (q + 1) =>
      raiseVector (p.1.2.1 C.special) :=
    continuous_raiseVector.comp ((continuous_pi (Frame.continuous_coord C.special)).comp
      (continuous_snd.comp continuous_fst))
  exact (continuous_planeRotation newAxis).comp
    (f := fun p : (I × Frame ι q) × Ambient ι (q + 1) =>
      ((Real.cos ((p.1.1 : ℝ) * (Real.pi / 2)), Real.sin ((p.1.1 : ℝ) * (Real.pi / 2)),
        raiseVector (p.1.2.1 C.special)), p.2))
    (((Real.continuous_cos.comp ha).prodMk ((Real.continuous_sin.comp ha).prodMk hu)).prodMk
      continuous_snd)

theorem turnMap_one (f : Frame ι q) (w : Ambient ι (q + 1)) :
    C.turnMap 1 f w = w + (-(w ⬝ᵥ raiseVector (f.1 C.special)) - w ⬝ᵥ newAxis) •
      raiseVector (f.1 C.special) +
      (w ⬝ᵥ raiseVector (f.1 C.special) - w ⬝ᵥ newAxis) • newAxis := by
  simp [turnMap, planeRotation_apply, sub_eq_add_neg]

/-- The turned point. -/
def turnPoint (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (z : (I × I) × D.Point q) : D.Point (q + 1) :=
  ⟨(h (z.1.1, z.2.1.1),
    ⟨fun a => C.turnMap z.1.1 z.2.1.2.1 (z.2.1.2.1.raise.1 a), fun a b =>
      (C.turnMap_dotProduct _ _ _ _).trans (z.2.1.2.1.raise.sum_mul a b)⟩,
    OnePoint.map (C.turnMap z.1.1 z.2.1.2.1) (suspendVector q (σ z.1.2, z.2.1.2.2))),
    fun w hw a => by
      induction hv : suspendVector q (σ z.1.2, z.2.1.2.2) using OnePoint.rec with
      | infty => simp [hv] at hw
      | coe v =>
        simp only [hv, OnePoint.map_some, OnePoint.coe_eq_coe] at hw
        subst hw
        exact (C.turnMap_dotProduct _ _ _ _).trans ((D.suspendPoint (σ z.1.2, z.2)).2 v hv a)⟩

theorem continuous_turnPoint (h : C(I × UniversalSpace D.K, UniversalSpace D.K)) :
    Continuous (C.turnPoint h (q := q)) := by
  have hf : Continuous fun z : (I × I) × D.Point q => z.2.1.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp continuous_snd
  have hr : Continuous fun z : (I × I) × D.Point q => z.1.1 := continuous_fst.comp continuous_fst
  refine Continuous.subtype_mk ((h.continuous.comp (hr.prodMk
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))).prodMk
      (Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun a => ?_) _) ?_)) _
  · exact C.continuous_turnMap.comp
      (f := fun z : (I × I) × D.Point q => ((z.1.1, z.2.1.2.1), z.2.1.2.1.raise.1 a))
      ((hr.prodMk hf).prodMk ((continuous_pi (Frame.continuous_coord a)).comp
        (Frame.continuous_raise.comp hf)))
  · exact (continuous_onePointMap_of_dotProduct (F := fun p : I × Frame ι q => C.turnMap p.1 p.2)
        C.continuous_turnMap fun p w => C.turnMap_dotProduct p.1 p.2 w w).comp
      (f := fun z : (I × I) × D.Point q =>
        ((z.1.1, z.2.1.2.1), suspendVector q (σ z.1.2, z.2.1.2.2)))
      ((hr.prodMk hf).prodMk ((continuous_collapseMap (isOpenEmbedding_suspensionChart q)).comp
        ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp
            continuous_snd))))

theorem turnPoint_infty (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (z : (I × I) × D.Point q)
    (hz : z.1.2 = 0 ∨ z.1.2 = 1 ∨ z.2.1.2.2 = ∞) : (C.turnPoint h z).1.2.2 = ∞ := by
  show OnePoint.map _ (suspendVector q _) = ∞
  rw [suspendVector_collapse]
  · rfl
  · rcases hz with h | h | h
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inr h)

/-- The class of the turned point. -/
def turnClass (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hh : ∀ n ∈ D.N, ∀ r x, h (r, n • x) = n • h (r, x))
    (z : (I × I) × D.ThomSpace q) : D.ThomSpace (q + 1) :=
  Quotient.lift (fun a => Quotient.mk _ (C.turnPoint h (z.1, a))) (fun a b e => by
    rcases e with ⟨ha, hb⟩ | ⟨n, hn, rfl⟩
    · exact Quotient.sound (Or.inl ⟨C.turnPoint_infty h _ (Or.inr (Or.inr ha)),
        C.turnPoint_infty h _ (Or.inr (Or.inr hb))⟩)
    · refine Quotient.sound (Or.inr ⟨n, hn, ?_⟩)
      have hm : ∀ r, C.turnMap r (D.ρ n • a.1.2.1) = C.turnMap r a.1.2.1 := fun r => by
        rw [turnMap, turnMap, C.special_eq hn]
      refine Subtype.ext
        (Prod.ext (hh n hn _ _).symm (Prod.ext (Subtype.ext (funext fun c => ?_)) ?_))
      · show ∑ i, (D.ρ n).1 c i • C.turnMap z.1.1 a.1.2.1 (a.1.2.1.raise.1 i) =
          C.turnMap z.1.1 (D.ρ n • a.1.2.1) ((D.ρ n • a.1.2.1).raise.1 c)
        rw [hm, show (D.ρ n • a.1.2.1).raise = D.ρ n • a.1.2.1.raise from
          congrArg (fun p : D.Point (q + 1) => p.1.2.1) (D.smul_suspendPoint n z.1.2 a),
          Frame.smul_coe, map_sum]
        simp
      · show OnePoint.map _ _ = OnePoint.map (C.turnMap z.1.1 (D.ρ n • a.1.2.1)) _
        rw [hm]
        rfl) z.2

theorem continuous_turnClass (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hh : ∀ n ∈ D.N, ∀ r x, h (r, n • x) = n • h (r, x)) :
    Continuous (C.turnClass h hh (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := C.turnClass h hh)
    (continuous_quotient_mk'.comp (C.continuous_turnPoint h))

theorem turnClass_zero (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hh : ∀ n ∈ D.N, ∀ r x, h (r, n • x) = n • h (r, x)) (h0 : ∀ x, h (0, x) = x) (t : I)
    (x : D.ThomSpace q) : C.turnClass h hh ((0, t), x) = D.suspendClass (σ t, x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    refine congrArg (Quotient.mk _) ?_
    have e : ∀ w, C.turnMap (0 : I) a.1.2.1 w = w := fun w => by
      simp [turnMap, planeRotation_one_zero]
    refine Subtype.ext (Prod.ext (h0 _) (Prod.ext (Subtype.ext (funext fun c => e _)) ?_))
    show OnePoint.map _ _ = suspendVector q (σ t, a.1.2.2)
    induction suspendVector q (σ t, a.1.2.2) using OnePoint.rec with
    | infty => rfl
    | coe w => exact congrArg _ (e w)

namespace Section

variable {C} (J : C.Section)

theorem turnClass_one (h : C(I × UniversalSpace D.K, UniversalSpace D.K))
    (hh : ∀ n ∈ D.N, ∀ r x, h (r, n • x) = n • h (r, x)) (h1 : ∀ x, h (1, x) = J.retract x) (t : I)
    (x : D.ThomSpace q) :
    C.turnClass h hh ((1, t), x) = J.liftClass (C.pointClass (x, t)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    by_cases hc : ∃ τ v, intervalChart τ = t ∧ a.1.2.2 = ((v : Ambient ι q) : OnePoint _)
    · obtain ⟨τ, v, rfl, hv⟩ := hc
      refine congrArg (Quotient.mk _) ?_
      have hu := (a.1.2.1.sum_mul C.special C.special).trans (if_pos rfl)
      change a.1.2.1.1 C.special ⬝ᵥ a.1.2.1.1 C.special = 1 at hu
      refine Subtype.ext (Prod.ext (h1 _) (Prod.ext (Subtype.ext (funext fun c => ?_)) ?_))
      · show C.turnMap 1 a.1.2.1 (raiseVector (a.1.2.1.1 c)) = (C.liftFrame (C.frame a.1.2.1)).1 c
        rw [C.turnMap_one, raiseVector_dotProduct, raiseVector_dotProduct_newAxis]
        by_cases hcs : c = C.special
        · subst hcs
          rw [hu, C.liftFrame_special]
          simp
        · obtain ⟨i, rfl⟩ := C.exists_coord c hcs
          have := (a.1.2.1.sum_mul (C.coord i) C.special).trans (if_neg (C.coord_ne i))
          change a.1.2.1.1 (C.coord i) ⬝ᵥ a.1.2.1.1 C.special = 0 at this
          rw [this, C.liftFrame_coord]
          simp
          exact (C.pushStage_comp_ambientFun (a.1.2.1.1 (C.coord i))).symm
      · show OnePoint.map (C.turnMap 1 a.1.2.1) (suspendVector q (σ (intervalChart τ), a.1.2.2)) =
          OnePoint.map C.pushStage (C.loopVector (source (a, intervalChart τ)))
        let z : Chart ι q := ⟨(τ, a.1.2.1, v), a.2 v hv⟩
        have hz : chart z = source (a, intervalChart τ) :=
          Subtype.ext (Prod.ext rfl (Prod.ext rfl hv.symm))
        rw [← hz, C.loopVector_chart, ← intervalChart_neg, hv,
          show (intervalChart (-τ), (v : OnePoint (Ambient ι q))) =
            suspensionChart q ((splitFirst q).symm (-τ, v)) by simp [suspensionChart],
          suspendVector, collapseMap, (isOpenEmbedding_suspensionChart _).injective.extend_apply,
          OnePoint.map_some, OnePoint.map_some, OnePoint.coe_eq_coe]
        have hvu := a.2 v hv C.special
        change a.1.2.1.1 C.special ⬝ᵥ v = 0 at hvu
        rw [dotProduct_comm] at hvu
        rw [C.turnMap_one, splitFirst_symm_apply]
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, raiseVector_dotProduct,
          raiseVector_dotProduct_newAxis, newAxis_dotProduct_self, dotProduct_comm newAxis,
          hvu]
        refine Eq.trans ?_ (C.pushStage_comp_ambientFun
          (fun k => v k + τ * a.1.2.1.1 C.special k)).symm
        funext k
        rcases k with k | k
        · simp [raiseVector, newAxis]
        · induction k using Fin.cases <;> simp [raiseVector, newAxis, Fin.succ_ne_zero]
    · have hl : C.loopVector (source (a, t)) = ∞ := by
        refine C.loopVector_of_notMem ?_
        rintro ⟨x, hx⟩
        exact hc ⟨x.1.1, x.1.2.2, congrArg (fun s : Source ι q => s.1.1) hx,
          (congrArg (fun s : Source ι q => s.1.2.2) hx).symm⟩
      have hs : suspendVector q (σ t, a.1.2.2) = ∞ := by
        unfold suspendVector collapseMap
        refine (Function.extend_apply' _ _ _ ?_).trans rfl
        rintro ⟨w, hw⟩
        refine hc ⟨-(splitFirst q w).1, _, ?_, (congrArg Prod.snd hw).symm⟩
        rw [intervalChart_neg, show intervalChart (splitFirst q w).1 = σ t from
          congrArg Prod.fst hw, unitInterval.symm_symm]
      refine Quotient.sound (Or.inl ⟨?_, ?_⟩)
      · show OnePoint.map _ _ = ∞
        rw [hs]
        rfl
      · show OnePoint.map _ _ = ∞
        rw [show (C.point (a, t)).1.2.2 = ∞ from hl]
        rfl

end Section

/-- The contraction of a loop, as a loop one stage further with one more coordinate. -/
def contractLoop {m : ℕ} (f : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q)) :
    Ω^ (Fin (m + 1)) (D'.madsenTillmann.space (1 + q)) (D'.madsenTillmann.base (1 + q)) :=
  Spectrum.deloop (D'.madsenTillmann.shift 1) (Spectrum.mapLoop C.spectrumMap f)

end ThomDatum.Contraction

namespace ThomDatum.Contraction

variable (C : D.Contraction D')

/-- The contracted representative. -/
def contractRep {k : ℤ} (a : D.madsenTillmann.Representative k) :
    D'.madsenTillmann.Representative (k + 1 - (1 : ℕ)) :=
  ⟨1 + a.index, a.dim + 1, by have := a.dim_eq; push_cast; omega, C.contractLoop a.loop⟩

namespace Section

variable {C} (J : C.Section)

include J in
/-- A contraction with a section is a stable equivalence. -/
theorem stableEquivalences_spectrumMap : stableEquivalences C.spectrumMap := by
  obtain ⟨h, h0, h1, hh⟩ := UniversalSpace.exists_equivariant_homotopy J.retract (D.N : Set D.K)
    fun n hn => J.retract_smul n hn
  refine Spectrum.stableEquivalences_of_stageLift C.spectrumMap (fun q => J.liftClass)
    (fun q => J.liftClass_basePoint) (fun q x t => ?_)
    (fun q => ⟨fun p => C.turnClass h hh ((p.1, p.2.1), p.2.2),
      (C.continuous_turnClass h hh).comp ((continuous_fst.prodMk
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))⟩)
    (fun q t x => C.turnClass_zero h hh h0 t x) (fun q t x => J.turnClass_one h hh h1 t x)
    fun q r t x hx => ?_
  · induction x using Quotient.inductionOn with
    | _ p => exact congrArg (Quotient.mk _) (J.point_liftPoint p t)
  · rcases hx with ht | ht | rfl
    · induction x using Quotient.inductionOn with
      | _ a => exact Quotient.sound (Or.inl ⟨C.turnPoint_infty h _ (Or.inl ht), rfl⟩)
    · induction x using Quotient.inductionOn with
      | _ a => exact Quotient.sound (Or.inl ⟨C.turnPoint_infty h _ (Or.inr (Or.inl ht)), rfl⟩)
    · exact Quotient.sound (Or.inl ⟨C.turnPoint_infty h _ (Or.inr (Or.inr rfl)), rfl⟩)

include J in
theorem injective_contractRep {k : ℤ} {a b : D.madsenTillmann.Representative k}
    (h : Spectrum.StableHomotopyGroup.mk (C.contractRep a) =
      Spectrum.StableHomotopyGroup.mk (C.contractRep b)) :
    Spectrum.StableHomotopyGroup.mk a = Spectrum.StableHomotopyGroup.mk b :=
  (J.stableEquivalences_spectrumMap k).1 (((D'.madsenTillmann.shiftHomotopyEquiv 1 (k + 1)
    ).injective.comp ((D'.madsenTillmann.shift 1).loopHomotopyEquiv k).injective) h)

end Section

end ThomDatum.Contraction

end StableHomotopy

end Canon

end
