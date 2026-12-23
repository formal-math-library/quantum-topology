import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DiagramPath

/-!
# The stops of the arcs of a diagram

Seen in space, every arc of a diagram over the plane ends either at a place of a square, at right
angles to its side and framed along it as in a drawing, or at a point of one of the two objects on
a face, which it leaves strictly into the slab. Each stop is the end of one arc.

## Main definitions

* `Canon.Skein.RibbonLevel.stopPoint`: the points of the stops.
* `Canon.Skein.RibbonLevel.diagramStrands`: the strands of a diagram.

## Main statements

* `Canon.Skein.RibbonLevel.Fits.exists_stop`, `Canon.Skein.RibbonLevel.Fits.exists_end`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonTangle (Space)
open RibbonGraphCategory (cubePoint)
open SlabDiagram (spaceLinear spaceLinear_apply slabPoint)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

/-- The colour and direction of a point of an object. -/
def objectEnd (Z : SkeinObject V (𝓡 2) Plane) (i : Fin Z.size) : TangleEnd V :=
  (Z.colour i, Z.upward i)

/-- The framing vector at a point of an object. -/
def framingVector (Z : SkeinObject V (𝓡 2) Plane) (i : Fin Z.size) : Plane := (Z.point i).2

/-- The points of an object as a level. -/
def objectLevel (Z : SkeinObject V (𝓡 2) Plane) : Level (Fin Z.size) := fun i =>
  (((Z.point i).proj 0, -((Z.point i).proj 1)),
    (framingVector Z i 0, -(framingVector Z i 1)))

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
lemma isLevel_objectLevel (Z : SkeinObject V (𝓡 2) Plane) : IsLevel (objectLevel Z) := by
  refine ⟨fun i j h => Z.injective_proj ?_, fun i h => Z.framing_ne_zero i ?_⟩
  · obtain ⟨h0, h1⟩ := Prod.mk.inj h
    ext k; fin_cases k
    exacts [h0, neg_inj.1 h1]
  · obtain ⟨h0, h1⟩ := Prod.mk.inj h
    show framingVector Z i = 0
    ext k; fin_cases k
    exacts [h0, neg_eq_zero.1 h1]

variable (T : SkeinDiagram X Y)

/-- The stops of a diagram: the places on its coupons and the points of its objects. -/
abbrev DiagramStop : Type := Stop T.graph.label X.size Y.size

/-- The arc at a stop runs into it. -/
abbrev diagramArrives : DiagramStop T → Bool := stopArrives (objectEnd X) (objectEnd Y)

/-- The point and framing vector on a face. -/
def objectData : Fin X.size ⊕ Fin Y.size → Point × Point :=
  Sum.elim
    (fun i => (cubePoint ((X.point i).proj, 0), spaceLinear ((X.point i).2, (0 : ℝ))))
    fun j => (cubePoint ((Y.point j).proj, 1), spaceLinear ((Y.point j).2, (0 : ℝ)))

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
lemma objectData_eq (x : Fin X.size ⊕ Fin Y.size) :
    objectData (X := X) (Y := Y) x = Sum.elim
      (fun i => ((!₂[(objectLevel X i).1.1, -1, (objectLevel X i).1.2] : Point),
        (!₂[(objectLevel X i).2.1, 0, (objectLevel X i).2.2] : Point)))
      (fun j => ((!₂[(objectLevel Y j).1.1, 1, (objectLevel Y j).1.2] : Point),
        (!₂[(objectLevel Y j).2.1, 0, (objectLevel Y j).2.2] : Point))) x := by
  rcases x with i | j <;>
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
      (simp [objectData, objectLevel, framingVector, cubePoint, spaceLinear_apply]; try norm_num)

/-- The point of a stop, the squares being given. -/
def stopPoint (square : Fin T.graph.numCoupons → ℝ × ℝ → Point) : DiagramStop T → Point :=
  Sum.elim (fun p => square p.1 ((T.graph.label p.1).portPoint p.2))
    fun x => (objectData (X := X) (Y := Y) x).1

/-- At a stop the arc is framed along the side and leaves at right angles with the sense of the
place, or it has the data of the point and leaves into the slab. -/
def LeavesAt (square : Fin T.graph.numCoupons → ℝ × ℝ → Point) (x : Point × Point) (v : Point) :
    DiagramStop T → Prop
  | .inl p => ∀ D : ℝ × ℝ →L[ℝ] Point,
      HasFDerivAt (square p.1) D ((T.graph.label p.1).portPoint p.2) →
      ∃ k e : ℝ, 0 < k ∧ 0 < e * frameSign ((T.graph.label p.1).portEnd p.2) ∧
        x = (square p.1 ((T.graph.label p.1).portPoint p.2), D (e, 0)) ∧
        v = D (0, k * if p.2.isRight then 1 / 2 else -1 / 2)
  | .inr y => x = objectData (X := X) (Y := Y) y ∧ 0 < (if y.isRight then -1 else 1) * v 1

variable {T}

/-- The velocities of arcs at their ends, pointing away from these, in space. -/
def endVelocity (f : ℝ → Point × Point) (b : Fin 2) : Point :=
  (if b = 1 then (-1 : ℝ) else 1) • derivWithin (fun u => (f u).1) (Icc 0 1) ((b : ℕ) : ℝ)

/-- A function with an extremum at an end of the interval has no derivative into the other
side. -/
lemma mul_derivWithin_nonneg {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Icc 0 1)) (b : Fin 2)
    {σ : ℝ} (h : ∀ u ∈ Icc (0 : ℝ) 1, σ * g ((b : ℕ) : ℝ) ≤ σ * g u) :
    0 ≤ σ * ((if b = 1 then (-1 : ℝ) else 1) * derivWithin g (Icc 0 1) ((b : ℕ) : ℝ)) := by
  have hd := (((hg _ (arcEnd_mem_Icc b)).hasDerivWithinAt).const_mul σ).hasFDerivWithinAt
  have hmin : IsLocalMinOn (fun u => σ * g u) (Icc 0 1) ((b : ℕ) : ℝ) :=
    eventually_nhdsWithin_of_forall fun u hu => h u hu
  have := hmin.hasFDerivWithinAt_nonneg hd (y := if b = 1 then (-1 : ℝ) else 1)
    (mem_posTangentConeAt_of_segment_subset (by
      fin_cases b <;> norm_num [segment_eq_Icc, segment_symm ℝ (1 : ℝ) 0]))
  simpa [mul_left_comm, mul_comm, mul_assoc] using this

variable {U : SkeinDiagram X Y}

lemma differentiableOn_cube_edge (U : SkeinDiagram X Y) (i : Fin U.graph.numEdges) :
    DifferentiableOn ℝ (fun u => ((cubeTangle U).edge i u).proj) (Icc 0 1) := fun _ ht =>
  mdifferentiableWithinAt_iff_differentiableWithinAt.1
    ((cubeTangle U).mdifferentiableWithinAt_edge i ht)

lemma abs_height_le_one (U : SkeinDiagram X Y) (e : U.graph.Strand) {t : ℝ}
    (ht : t ∈ U.graph.domain e) : cubePoint (U.graph.curve e t) 1 ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨η, hη⟩ := U.collar
  have h := SkeinDiagram.IsCollarWidth.height_mem (T := U) hη e ht
  rw [cubePoint_one]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Near a face the end of an arc is a point of the object there, with its data. -/
lemma exists_objectData (U : SkeinDiagram X Y) (i : Fin U.graph.numEdges) (b : Fin 2)
    (e : Fin U.graph.numEnds) (he : U.graph.endpoint (i, b) = .inr e) :
    ∃ y : Fin X.size ⊕ Fin Y.size,
      spaceData ((cubeTangle U).edge i ((b : ℕ) : ℝ)) = objectData y ∧
      0 < (if y.isRight then -1 else 1) *
        endVelocity (fun u => spaceData ((cubeTangle U).edge i u)) b 1 ∧
      stopArrives (label := U.graph.label) (objectEnd X) (objectEnd Y) (.inr y) = decide (b = 1) ∧
      U.graph.edgeColour i =
        (stopEnd (label := U.graph.label) (objectEnd X) (objectEnd Y) (.inr y)).1 := by
  obtain ⟨η, hη⟩ := U.collar
  have hη' : U.IsCollarWidth η := hη
  have hb := arcEnd_mem_Icc b
  have hface := U.free_end i b e he
  have hn : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 ∉ Ioo η (1 - η) := fun h => by
    have h' : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 0 ∨
      (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 1 := hface
    rcases h' with e' | e' <;> rw [e'] at h <;> linarith [h.1, h.2, hη'.1]
  have hvel : derivWithin (fun u => ((cubeTangle U).edge i u).proj) (Icc 0 1) ((b : ℕ) : ℝ) =
      spaceLinear (U.graph.velocity (.inr i) ((b : ℕ) : ℝ) : Plane × ℝ) := by
    have h1 : ((cubeTangle U).velocity (.inr i) ((b : ℕ) : ℝ) : Space) =
        spaceLinear (U.graph.velocity (.inr i) ((b : ℕ) : ℝ) : Plane × ℝ) :=
      (U.graph.velocity_map _ _ _ (.inr i) hb).trans (DFunLike.congr_fun (mfderiv_cubePoint _) _)
    rw [← h1, ← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
    rfl
  have hfra : ∀ Z : SkeinObject V (𝓡 2) Plane, ∀ j, U.IsOverPoint Z j (.inr i) ((b : ℕ) : ℝ) →
      ((cubeTangle U).edge i ((b : ℕ) : ℝ)).2 = spaceLinear ((Z.point j).2, (0 : ℝ)) := by
    rintro Z j ⟨-, hf, -⟩
    show mfderiv _ _ cubePoint _ (U.graph.edge i ((b : ℕ) : ℝ)).2 = _
    rw [mfderiv_cubePoint]
    exact congrArg spaceLinear hf
  have hd : DifferentiableOn ℝ (fun u => ((cubeTangle U).edge i u).proj 1) (Icc 0 1) := fun t ht =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.comp_differentiableWithinAt t
      (differentiableOn_cube_edge U i t ht) :)
  have hw : endVelocity (fun u => spaceData ((cubeTangle U).edge i u)) b 1 =
      (if b = 1 then (-1 : ℝ) else 1) *
        derivWithin (fun u => ((cubeTangle U).edge i u).proj 1) (Icc 0 1) ((b : ℕ) : ℝ) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivWithinAt _
      ((differentiableOn_cube_edge U i _ hb).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc one_pos _ hb)
    show ((if b = 1 then (-1 : ℝ) else 1) • derivWithin (fun u => ((cubeTangle U).edge i u).proj)
      (Icc 0 1) ((b : ℕ) : ℝ)) 1 = _
    rw [PiLp.smul_apply, smul_eq_mul]
    exact congrArg _ h.symm
  have main : ∀ (Z : SkeinObject V (𝓡 2) Plane) (j : Fin Z.size) (σ h₀ : ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, σ * (2 * h₀ - 1) ≤ σ * (cubePoint (U.graph.edge i u).proj) 1) →
      (σ = 1 ∨ σ = -1) → (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = h₀ →
      U.IsOverPoint Z j (.inr i) ((b : ℕ) : ℝ) →
      spaceData ((cubeTangle U).edge i ((b : ℕ) : ℝ)) =
          (cubePoint ((Z.point j).proj, h₀), spaceLinear ((Z.point j).2, (0 : ℝ))) ∧
        0 < σ * endVelocity (fun u => spaceData ((cubeTangle U).edge i u)) b 1 ∧
        (Z.upward j = decide (0 < σ * if b = 1 then (-1 : ℝ) else 1)) ∧
        U.graph.edgeColour i = Z.colour j := by
    intro Z j σ h₀ hext hσ hh hj
    obtain ⟨hp, -, hc, r, hr, hv⟩ := id hj
    refine ⟨Prod.ext (congrArg cubePoint (Prod.ext hp hh)) (hfra Z j hj), ?_⟩
    have hnn := mul_derivWithin_nonneg hd b (σ := σ) fun u hu => by
      refine le_of_eq_of_le ?_ (hext u hu)
      show σ * cubePoint (U.graph.curve (.inr i) ((b : ℕ) : ℝ)) 1 = _
      rw [cubePoint_one, hh]
    rw [← hw] at hnn
    have hval : endVelocity (fun u => spaceData ((cubeTangle U).edge i u)) b 1 =
        (if b = 1 then (-1 : ℝ) else 1) * (2 * if Z.upward j then r else -r) := by
      show ((if b = 1 then (-1 : ℝ) else 1) • derivWithin (fun u => ((cubeTangle U).edge i u).proj)
        (Icc 0 1) ((b : ℕ) : ℝ)) 1 = _
      rw [hvel, hv]
      simp [spaceLinear_apply]; split_ifs <;> simp
    rw [hval] at hnn ⊢
    refine ⟨hnn.lt_of_ne' ?_, ?_, hc⟩
    · rcases hσ with rfl | rfl <;> split_ifs <;> simp [hr.ne']
    · rcases hσ with rfl | rfl <;> by_cases hb1 : b = 1 <;> cases hu : Z.upward j <;>
        simp [hb1, hu] at hnn ⊢ <;> linarith
  rcases hη'.exists_isOverPoint (.inr i) hb hn with ⟨hm, j, hj⟩ | ⟨hm, j, hj⟩
  · have hh : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 0 :=
      hface.resolve_right fun h => by
        have : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 1 := h
        linarith [hm.2, hη'.2.1]
    obtain ⟨h1, h2, h3, h4⟩ := main X j 1 0 (fun u hu => by
      have : cubePoint (U.graph.edge i u).proj 1 ∈ Icc (-1 : ℝ) 1 :=
        abs_height_le_one U (.inr i) hu
      linarith [this.1]) (Or.inl rfl) hh hj
    refine ⟨.inl j, h1, h2, ?_, h4⟩
    fin_cases b <;> simp_all [stopArrives, objectEnd]
  · have hh : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 1 :=
      hface.resolve_left fun h => by
        have : (U.graph.curve (.inr i) ((b : ℕ) : ℝ)).2 = 0 := h
        linarith [hm.1, hη'.2.1]
    obtain ⟨h1, h2, h3, h4⟩ := main Y j (-1) 1 (fun u hu => by
      have : cubePoint (U.graph.edge i u).proj 1 ∈ Icc (-1 : ℝ) 1 :=
        abs_height_le_one U (.inr i) hu
      linarith [this.2]) (Or.inr rfl) hh hj
    refine ⟨.inr j, h1, h2, ?_, h4⟩
    fin_cases b <;> simp_all [stopArrives, objectEnd]

namespace Fits

variable {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- Every end of an arc is at a stop, as it should be. -/
theorem exists_stop (h : Fits T U loop edge square) (i : Fin T.graph.numEdges) (b : Fin 2) :
    ∃ a, (edge i ((b : ℕ) : ℝ)).1 = stopPoint T square a ∧
      diagramArrives T a = decide (b = 1) ∧
      T.graph.edgeColour i = (stopEnd (objectEnd X) (objectEnd Y) a).1 ∧
      LeavesAt T square (edge i ((b : ℕ) : ℝ)) (endVelocity (edge i) b) a := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := h
  have hb := arcEnd_mem_Icc b
  have hv : endVelocity (edge i) b =
      endVelocity (fun u => spaceData ((cubeTangle U).edge (eE i) u)) b := by
    show _ • _ = _ • _
    rw [derivWithin_congr (fun u hu => (congrArg Prod.fst (h5 i u hu)).symm)
      (congrArg Prod.fst (h5 i _ hb)).symm]
  rw [hv, ← h5 i _ hb, ← h2 i]
  cases he : U.graph.endpoint (eE i, b) with
  | inr e =>
    obtain ⟨y, e1, e2, e3, e4⟩ := exists_objectData U _ b e he
    exact ⟨.inr y, congrArg Prod.fst e1, e3, e4, e1, e2⟩
  | inl x =>
    obtain ⟨c', p'⟩ := x
    obtain ⟨c, rfl⟩ := eC.surjective c'
    obtain ⟨hcol, hdir, hpt, a, e, ha, hae, hvel, hfr⟩ :=
      (cubeTangle U).attached (eE i) b (eC c) p' he
    clear he
    suffices key : ∀ l : CouponLabel V (CouponColour V), l = T.graph.label c → ∀ p : l.Port,
        (cubeTangle U).edgeColour (eE i) = (l.portEnd p).1 → decide (b = 1) = l.arrives p →
        ((cubeTangle U).edge (eE i) ((b : ℕ) : ℝ)).proj =
            (cubeTangle U).coupon (eC c) (l.portPoint p) →
        (0 < if (l.portEnd p).2 then a else -a) →
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => ((cubeTangle U).edge (eE i) u).proj) (Icc 0 1)
            ((b : ℕ) : ℝ) (1 : ℝ) : Space) =
          a • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((cubeTangle U).coupon (eC c)) (l.portPoint p) (0, 1) →
        (((cubeTangle U).edge (eE i) ((b : ℕ) : ℝ)).2 : Space) =
          e • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((cubeTangle U).coupon (eC c)) (l.portPoint p) (1, 0) →
        ∃ a', (spaceData ((cubeTangle U).edge (eE i) ((b : ℕ) : ℝ))).1 = stopPoint T square a' ∧
          diagramArrives T a' = decide (b = 1) ∧
          U.graph.edgeColour (eE i) = (stopEnd (objectEnd X) (objectEnd Y) a').1 ∧
          LeavesAt T square (spaceData ((cubeTangle U).edge (eE i) ((b : ℕ) : ℝ)))
            (endVelocity (fun u => spaceData ((cubeTangle U).edge (eE i) u)) b) a' from
      key _ (h3 c) p' hcol hdir hpt ha hvel hfr
    rintro _ rfl p hcol hdir hpt ha hvel hfr
    have hp := (T.graph.label c).portPoint_mem p
    refine ⟨.inl ⟨c, p⟩, hpt.trans (h6 c _ hp), hdir.symm, hcol, fun D hD => ?_⟩
    have hdiff : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((cubeTangle U).coupon (eC c))
        ((T.graph.label c).portPoint p) = D := by
      rw [differential, mfderiv_eq_fderiv]
      exact fderiv_eq_of_eqOn hp ((contMDiff_iff_contDiff.1 ((cubeTangle U).smooth_coupon (eC c))
        |>.differentiable (by simp)) _).hasFDerivAt hD (h6 c)
    rw [hdiff] at hvel hfr
    have hw : endVelocity (fun u => spaceData ((cubeTangle U).edge (eE i) u)) b =
        ((if b = 1 then (-1 : ℝ) else 1) * a) • D (0, 1) := by
      rw [mul_smul]
      show (if b = 1 then (-1 : ℝ) else 1) •
        derivWithin (fun u => ((cubeTangle U).edge (eE i) u).proj) (Icc 0 1) ((b : ℕ) : ℝ) = _
      refine congrArg _ ?_
      rw [← hvel, ← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
      rfl
    refine ⟨(if b = 1 then (-1 : ℝ) else 1) * a / (if p.isRight then 1 / 2 else -1 / 2), e, ?_, ?_,
      Prod.ext (hpt.trans (h6 c _ hp)) ?_, ?_⟩
    · rcases p with j | j <;>
        simp only [CouponLabel.arrives, Sum.elim_inl, Sum.elim_inr] at hdir <;>
        simp only [CouponLabel.portEnd, Sum.elim_inl, Sum.elim_inr] at ha <;>
        fin_cases b <;> simp_all
      all_goals linarith
    · unfold frameSign
      split_ifs at ha ⊢ <;> nlinarith
    · show ((cubeTangle U).edge (eE i) ((b : ℕ) : ℝ)).2 = _
      rw [hfr, ← map_smul]
      simp
      rfl
    · rw [hw, ← map_smul]
      congr 1
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
      rw [div_mul_cancel₀ _ (by split_ifs <;> norm_num)]

lemma square_height (h : Fits T U loop edge square) (c : Fin T.graph.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : square c p 1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨η, hη⟩ := U.collar
  have hc := SkeinDiagram.IsCollarWidth.coupon_mem (T := U) hη (eC c) hp
  rw [← h6 c p hp]
  show cubePoint (U.graph.coupon (eC c) p) 1 ∈ _
  rw [cubePoint_one]
  exact ⟨by linarith [hc.1, hη.1], by linarith [hc.2, hη.1]⟩

/-- Different stops are different points. -/
theorem stopPoint_injective (h : Fits T U loop edge square) :
    Function.Injective (stopPoint T square) := by
  have habs : ∀ y : Fin X.size ⊕ Fin Y.size, |(objectData y).1 1| = 1 := by
    rintro (i | j) <;> (simp [objectData, cubePoint_one]; try norm_num)
  have hne : ∀ (p : Σ c, (T.graph.label c).Port) y,
      stopPoint T square (.inl p) ≠ stopPoint T square (.inr y) := by
    intro p y e
    have := h.square_height p.1 ((T.graph.label p.1).portPoint_mem p.2)
    rw [show square p.1 ((T.graph.label p.1).portPoint p.2) = (objectData y).1 from e] at this
    exact (abs_lt.2 this).ne (habs y)
  rintro (⟨c, p⟩ | y) (⟨c', p'⟩ | y') e
  · obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
    have hp := (T.graph.label c).portPoint_mem p
    have hp' := (T.graph.label c').portPoint_mem p'
    have := (cubeTangle U).injOn_coupon (x₁ := (eC c, (T.graph.label c).portPoint p)) hp
      (x₂ := (eC c', (T.graph.label c').portPoint p')) hp'
      ((h6 c _ hp).trans ((show square c _ = square c' _ from e).trans (h6 c' _ hp').symm))
    obtain ⟨hc, hpp⟩ := Prod.mk.inj this
    obtain rfl := eC.injective hc
    rw [(T.graph.label c).portPoint_injective hpp]
  · exact absurd e (hne _ _)
  · exact absurd e.symm (hne _ _)
  · refine congrArg Sum.inr ?_
    rcases y with i | i <;> rcases y' with j | j <;>
      have e1 := congrArg slabPoint (show (objectData _).1 = (objectData _).1 from e) <;>
      simp only [objectData, Sum.elim_inl, Sum.elim_inr, slabPoint_cubePoint] at e1
    · rw [X.injective_proj (congrArg Prod.fst e1)]
    · exact absurd (congrArg Prod.snd e1) (by norm_num)
    · exact absurd (congrArg Prod.snd e1) (by norm_num)
    · rw [Y.injective_proj (congrArg Prod.fst e1)]

/-- Every stop is the end of an arc. -/
theorem exists_end (h : Fits T U loop edge square) (a : DiagramStop T) :
    ∃ i, ∃ b : Fin 2, (edge i ((b : ℕ) : ℝ)).1 = stopPoint T square a := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
  suffices ∃ q : Fin U.graph.numEdges × Fin 2,
      cubePoint (U.graph.edge q.1 ((q.2 : ℕ) : ℝ)).proj = stopPoint T square a by
    obtain ⟨⟨i', b⟩, hq⟩ := this
    obtain ⟨i, rfl⟩ := eE.surjective i'
    exact ⟨i, b, (congrArg Prod.fst (h5 i _ (arcEnd_mem_Icc b))).symm.trans hq⟩
  rcases a with ⟨c, p⟩ | y
  · suffices ∀ p' : (U.graph.label (eC c)).Port, ∃ q : Fin U.graph.numEdges × Fin 2,
        cubePoint (U.graph.edge q.1 ((q.2 : ℕ) : ℝ)).proj =
          square c ((U.graph.label (eC c)).portPoint p') by
      rw [h3 c] at this
      exact this p
    intro p'
    refine ⟨U.graph.endpoint.symm (.inl ⟨eC c, p'⟩), ?_⟩
    rw [← h6 c _ ((U.graph.label (eC c)).portPoint_mem p')]
    exact congrArg cubePoint (U.graph.attached _ _ (eC c) p' (by simp)).2.2.1
  obtain ⟨η, hη⟩ := U.collar
  have hη' : U.IsCollarWidth η := hη
  have main : ∀ (Z : SkeinObject V (𝓡 2) Plane) (j : Fin Z.size) (h₀ : ℝ), (h₀ = 0 ∨ h₀ = 1) →
      ((⟨((Z.point j).proj, h₀), ((Z.point j).2, (0 : ℝ))⟩,
        ⟨((Z.point j).proj, h₀), ((0 : Plane), if Z.upward j then (1 : ℝ) else -1)⟩, Z.colour j) :
          RibbonPoint V ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) ∈ U.picture.ribbons →
      ∃ q : Fin U.graph.numEdges × Fin 2,
        cubePoint (U.graph.edge q.1 ((q.2 : ℕ) : ℝ)).proj = cubePoint ((Z.point j).proj, h₀) := by
    intro Z j h₀ hh₀ hmem
    obtain ⟨e, t, ht, r, -, he⟩ := hmem
    have hw : U.graph.curve e t = ((Z.point j).proj, h₀) :=
      (congrArg (fun d : RibbonPoint V ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ) => d.1.proj) he).symm
    rcases e with l | i
    · have := hη'.loop_mem l t
      rw [show (U.graph.loop l t).proj = ((Z.point j).proj, h₀) from hw] at this
      rcases hh₀ with rfl | rfl <;> linarith [this.1, this.2, hη'.1]
    · have hend : t = 0 ∨ t = 1 := by
        by_contra hn
        push Not at hn
        have := hη'.edge_mem i ⟨ht.1.lt_of_ne' hn.1, ht.2.lt_of_ne hn.2⟩
        rw [show (U.graph.edge i t).proj = ((Z.point j).proj, h₀) from hw] at this
        rcases hh₀ with rfl | rfl <;> linarith [this.1, this.2]
      have hw' : cubePoint (U.graph.edge i t).proj = cubePoint ((Z.point j).proj, h₀) :=
        congrArg cubePoint hw
      rcases hend with rfl | rfl
      · exact ⟨(i, 0), by simpa using hw'⟩
      · exact ⟨(i, 1), by simpa using hw'⟩
  rcases y with j | j
  · exact main X j 0 (Or.inl rfl)
      ((Set.ext_iff.1 (congrArg Prod.fst hη'.2.2) _).2
        (.inl ⟨j, 0, ⟨le_rfl, hη'.1.le⟩, 1, one_pos, rfl⟩)).1
  · exact main Y j 1 (Or.inr rfl)
      ((Set.ext_iff.1 (congrArg Prod.fst hη'.2.2) _).2
        (.inr ⟨j, 1, ⟨by linarith [hη'.1], le_rfl⟩, 1, one_pos, rfl⟩)).1

/-- Different ends of arcs are different points. -/
lemma end_injective (h : Fits T U loop edge square) {i i' : Fin T.graph.numEdges} {b b' : Fin 2}
    (he : (edge i ((b : ℕ) : ℝ)).1 = (edge i' ((b' : ℕ) : ℝ)).1) : i = i' ∧ b = b' := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := h
  rw [← h5 i _ (arcEnd_mem_Icc b), ← h5 i' _ (arcEnd_mem_Icc b')] at he
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((cubeTangle U).injOn_edge
    (x₁ := (eE i, ((b : ℕ) : ℝ))) (arcEnd_mem_Icc b)
    (x₂ := (eE i', ((b' : ℕ) : ℝ))) (arcEnd_mem_Icc b') he)
  exact ⟨eE.injective e1, Fin.ext (Nat.cast_injective e2)⟩

end Fits

section Strands

variable (T)

/-- The squares of a diagram seen in space. -/
abbrev startSquare : Fin T.graph.numCoupons → ℝ × ℝ → Point := fun c p =>
  (cubeTangle T).coupon c p

/-- The stop at an end of an arc of a diagram. -/
def diagramStop (q : Fin T.graph.numEdges × Fin 2) : DiagramStop T :=
  (fits_self (T := T)).exists_stop q.1 q.2 |>.choose

lemma diagramStop_spec (q : Fin T.graph.numEdges × Fin 2) :
    ((cubeTangle T).edge q.1 ((q.2 : ℕ) : ℝ)).proj = stopPoint T (startSquare T) (diagramStop T q) ∧
      diagramArrives T (diagramStop T q) = decide (q.2 = 1) ∧
      T.graph.edgeColour q.1 = (stopEnd (objectEnd X) (objectEnd Y) (diagramStop T q)).1 :=
  let h := ((fits_self (T := T)).exists_stop q.1 q.2).choose_spec
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma diagramStop_injective : Function.Injective (diagramStop T) := fun q q' h => by
  obtain ⟨h1, h2⟩ := (fits_self (T := T)).end_injective (i := q.1) (i' := q'.1) (b := q.2)
    (b' := q'.2)
    ((diagramStop_spec T q).1.trans ((congrArg _ h).trans (diagramStop_spec T q').1.symm))
  exact Prod.ext h1 h2

lemma diagramStop_surjective : Function.Surjective (diagramStop T) := fun a => by
  obtain ⟨i, b, hib⟩ := (fits_self (T := T)).exists_end a
  exact ⟨(i, b), (fits_self (T := T)).stopPoint_injective
    ((diagramStop_spec T (i, b)).1.symm.trans hib)⟩

/-- The arcs with their ends of one kind. -/
def stopEquiv (b : Fin 2) :
    Fin T.graph.numEdges ≃ {a : DiagramStop T // diagramArrives T a = decide (b = 1)} :=
  Equiv.ofBijective (fun i => ⟨diagramStop T (i, b), (diagramStop_spec T (i, b)).2.1⟩)
    ⟨fun i i' h => congrArg Prod.fst (diagramStop_injective T
      (show diagramStop T (i, b) = diagramStop T (i', b) from congrArg Subtype.val h)),
    fun a => by
      obtain ⟨⟨i, b'⟩, h⟩ := diagramStop_surjective T a.1
      have hb : decide (b' = 1) = decide (b = 1) :=
        (diagramStop_spec T (i, b')).2.1.symm.trans ((congrArg _ h).trans a.2)
      obtain rfl : b' = b := by fin_cases b <;> fin_cases b' <;> simp_all
      exact ⟨i, Subtype.ext h⟩⟩

/-- The strands of a diagram. -/
abbrev diagramStrands : Strands V (CouponColour V) where
  numLoops := T.graph.numLoops
  numEdges := T.graph.numEdges
  numCoupons := T.graph.numCoupons
  numBottom := X.size
  numTop := Y.size
  label := T.graph.label
  bottom := objectEnd X
  top := objectEnd Y
  loopColour := T.graph.loopColour
  edgeColour := T.graph.edgeColour
  tail := stopEquiv T 0
  head := stopEquiv T 1
  colour_tail i := (diagramStop_spec T (i, 0)).2.2
  colour_head i := (diagramStop_spec T (i, 1)).2.2

end Strands

end Canon.Skein.RibbonLevel

end
