import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Drawing
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar
import Canon.Other.Proofs.Lemmas.Skein.SlabDiagram
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.BottomAgreement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Drawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# Diagrams between rows seen in the cube

A ribbon diagram over the plane between standard rows is moved inside the square by an isotopy
and is then a tangle in the cube of drawings whose ends on the two faces are those of the rows.

## Main results

* `Canon.Skein.RibbonLevel.exists_isIsotopic_inSquare`: isotopy into the square.
* `Canon.Skein.RibbonLevel.exists_isBoxed_cubeTangle`: the tangle in the cube.
* `Canon.Skein.RibbonLevel.hasEnds_cubeTangle`: its ends on the two faces.
-/

noncomputable section

open CategoryTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

universe u v

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

open RibbonGraphCategory (cubePoint)
open RibbonTangle (Space)
open SlabDiagram (spaceLinear spaceLinear_apply slabPoint space_map_spec)

/-- `cubePoint` is the inverse linear part of the slab's coordinates and a translation. -/
lemma cubePoint_eq (w : Plane × ℝ) : cubePoint w = spaceLinear w + !₂[0, -1, 0] := by
  ext i; fin_cases i <;> simp [cubePoint, spaceLinear_apply]; ring

/-- `cubePoint` is smooth. -/
lemma contMDiff_cubePoint : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ cubePoint :=
  (space_map_spec cubePoint_eq).1

/-- The derivative of `cubePoint`. -/
lemma mfderiv_cubePoint (w : Plane × ℝ) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint w = spaceLinear :=
  (space_map_spec cubePoint_eq).2.2.1 w

/-- `cubePoint` is an immersion. -/
lemma injective_mfderiv_cubePoint (w : Plane × ℝ) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint w) :=
  (space_map_spec cubePoint_eq).2.2.2.1 w

/-- `slabPoint` is a right inverse of `cubePoint`. -/
lemma cubePoint_slabPoint (z : Space) : cubePoint (slabPoint z) = z :=
  congrFun (space_map_spec cubePoint_eq).2.2.2.2 z

/-- `slabPoint` is a left inverse of `cubePoint`. -/
lemma slabPoint_cubePoint (w : Plane × ℝ) : slabPoint (cubePoint w) = w :=
  (space_map_spec cubePoint_eq).2.1 (cubePoint_slabPoint _)

section Squeeze

/-- A smooth function with positive derivative that fixes `[-a, a]` and maps the line into
`(-1, 1)`. -/
lemma exists_lineSqueeze_unit {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧ (∀ x, |x| ≤ a → ψ x = x) ∧
      ∀ x, |ψ x| < 1 := by
  obtain ⟨f, hf, hfd, hfix, hlt⟩ := exists_bounded_squeeze ha1
  have hd : ∀ y, HasDerivAt f (deriv f y) y := fun y =>
    (hf.differentiable (by simp) y).hasDerivAt
  refine ⟨fun x => -f (-(f x)), (hf.comp hf.neg).neg, fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · have h := ((hd (-(f x))).comp x (hd x).neg).neg
    have h' : HasDerivAt (fun x => -f (-(f x))) (-(deriv f (-f x) * -deriv f x)) x := h
    rw [h'.deriv]
    linarith [mul_pos (hfd (-(f x))) (hfd x)]
  · obtain ⟨hx0, hx1⟩ := abs_le.1 hx
    show -f (-(f x)) = x
    rw [hfix x hx1, hfix (-x) (by linarith), neg_neg]
  · refine abs_lt.2 ⟨by linarith [hlt (-(f x))], ?_⟩
    rcases le_or_gt (-a) (f x) with h | h
    · show -f (-(f x)) < 1
      rw [hfix (-(f x)) (by linarith), neg_neg]
      exact hlt x
    · have hm : StrictMono f := strictMono_of_deriv_pos hfd
      have := hm.monotone (show a ≤ -(f x) by linarith)
      rw [hfix a le_rfl] at this
      linarith

/-- The plane squeezed coordinate by coordinate, the heights kept. -/
def squareSqueeze (ψ : ℝ → ℝ) (s : ℝ) (w : Plane × ℝ) : Plane × ℝ :=
  (!₂[w.1 0 + Real.smoothTransition s * (ψ (w.1 0) - w.1 0),
    w.1 1 + Real.smoothTransition s * (ψ (w.1 1) - w.1 1)], w.2)

variable {ψ : ℝ → ℝ}

/-- The squeezes form a smooth family. -/
lemma contMDiff_squareSqueeze (hψ : ContDiff ℝ ∞ ψ) :
    ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun p : ℝ × (Plane × ℝ) => squareSqueeze ψ p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × Plane =>
      (!₂[p.2 0 + Real.smoothTransition p.1 * (ψ (p.2 0) - p.2 0),
        p.2 1 + Real.smoothTransition p.1 * (ψ (p.2 1) - p.2 1)] : Plane) :=
    contDiff_euclidean.2 fun i => by
      have hc : ∀ j : Fin 2, ContDiff ℝ ∞ fun p : ℝ × Plane => p.2 j := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
      have ht : ContDiff ℝ ∞ fun p : ℝ × Plane => Real.smoothTransition p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      fin_cases i <;> simp
      exacts [(hc 0).add (ht.mul ((hψ.comp (hc 0)).sub (hc 0))),
        (hc 1).add (ht.mul ((hψ.comp (hc 1)).sub (hc 1)))]
  exact (h.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
    (contMDiff_snd.comp contMDiff_snd)

/-- Each squeeze is an injective immersion. -/
lemma injective_squareSqueeze (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ x, 0 < deriv ψ x) (s : ℝ) :
    Injective (squareSqueeze ψ s) ∧
      ∀ w, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (squareSqueeze ψ s) w) := by
  set θ : ℝ → ℝ := fun x => x + Real.smoothTransition s * (ψ x - x)
  obtain ⟨hmono, hθd⟩ := strictMono_squeeze_family hψ hd s
  have hθ : ContDiff ℝ ∞ θ := contDiff_id.add (contDiff_const.mul (hψ.sub contDiff_id))
  set F : Plane → Plane := fun v => !₂[θ (v 0), θ (v 1)] with hF
  have hFd : ∀ v, ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D v ∧ Injective D := fun v => by
    have hc : ∀ j : Fin 2, HasFDerivAt (fun u : Plane => θ (u j))
        (deriv θ (v j) • (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)) v := fun j => by
      have h := (hθ.differentiable (by simp) (v j)).hasDerivAt
      exact (h.comp_hasFDerivAt v
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt :)
    have hFs : DifferentiableAt ℝ F v := differentiableAt_euclidean.2 fun i => by
      fin_cases i <;> simp [hF]
      exacts [(hc 0).differentiableAt, (hc 1).differentiableAt]
    refine ⟨fderiv ℝ F v, hFs.hasFDerivAt, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
    have he : ∀ j : Fin 2, (fun u : Plane => F u j) = fun u => θ (u j) := fun j => by
      funext u; fin_cases j <;> rfl
    ext j
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp v hFs.hasFDerivAt
    change HasFDerivAt (fun u : Plane => F u j) _ v at h
    rw [he] at h
    have e := DFunLike.congr_fun (h.unique (hc j)) u
    simp [hu] at e
    exact (e.resolve_left (hθd (v j)).ne')
  have hfun : squareSqueeze ψ s = Prod.map F id := funext fun w => rfl
  refine ⟨fun w w' h => ?_, fun w => ?_⟩
  · rw [hfun] at h
    have h1 := congrArg (fun q : Plane × ℝ => q.1 0) h
    have h2 := congrArg (fun q : Plane × ℝ => q.1 1) h
    simp [hF] at h1 h2
    have h3 : w.2 = w'.2 := (congrArg (fun q : Plane × ℝ => q.2) h :)
    refine Prod.ext ?_ h3
    ext j
    fin_cases j
    exacts [hmono.injective h1, hmono.injective h2]
  · obtain ⟨D, hD, hDinj⟩ := hFd w.1
    rw [hfun]
    intro a b h
    have e := (hD.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ)) w.2)).mfderiv
    rw [e, hD.hasMFDerivAt.mfderiv, mfderiv_id] at h
    have h1 : D a.1 = D b.1 := (congrArg (fun q : Plane × ℝ => q.1) h :)
    have h2 : a.2 = b.2 := (congrArg (fun q : Plane × ℝ => q.2) h :)
    exact Prod.ext (hDinj h1) h2

/-- A squeeze keeps the height. -/
lemma squareSqueeze_snd (s : ℝ) (w : Plane × ℝ) : (squareSqueeze ψ s w).2 = w.2 := rfl

/-- The family of squeezes starts at the identity. -/
lemma squareSqueeze_zero (w : Plane × ℝ) : squareSqueeze ψ 0 w = w := by
  refine Prod.ext ?_ rfl
  ext j
  fin_cases j <;> simp [squareSqueeze, Real.smoothTransition.zero_of_nonpos]

/-- The last squeeze has values in the square. -/
lemma abs_squareSqueeze_one_lt (hψ : ∀ x, |ψ x| < 1) (w : Plane × ℝ) (j : Fin 2) :
    |(squareSqueeze ψ 1 w).1 j| < 1 := by
  fin_cases j <;> simp [squareSqueeze, Real.smoothTransition.one_of_one_le, hψ]

/-- A squeeze fixes points deep inside the square. -/
lemma isFixedBy_squareSqueeze {V : Type u} (Z : SkeinObject V (𝓡 2) Plane) {a : ℝ}
    (hfix : ∀ x, |x| ≤ a → ψ x = x) (hZ : ∀ i j, |(Z.point i).proj j| < a) (s : ℝ) :
    Z.IsFixedBy (squareSqueeze ψ s) := fun i h => by
  have ho : IsOpen {w : Plane × ℝ | |w.1 0| < a ∧ |w.1 1| < a} :=
    (isOpen_lt (f := fun w : Plane × ℝ => |w.1 0|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun w : Plane × ℝ => |w.1 1|) (by fun_prop) continuous_const)
  filter_upwards [ho.mem_nhds ⟨hZ i 0, hZ i 1⟩] with w hw
  refine Prod.ext ?_ rfl
  ext j
  fin_cases j <;> simp [squareSqueeze, hfix _ hw.1.le, hfix _ hw.2.le]

end Squeeze

section Cube

open RibbonGraphCategory (IsRow rowEnds)
open RibbonTangle (IsBoxed HasEnds levelSet IsEnd)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane}

/-- The graph of a diagram over the plane, seen in the cube. -/
def cubeTangle (T : SkeinDiagram X Y) : RibbonTangle.Tangle V (CouponColour V) :=
  T.graph.map contMDiff_cubePoint (LeftInverse.injective slabPoint_cubePoint)
    injective_mfderiv_cubePoint

/-- The picture in the cube. -/
lemma ofGraph_cubeTangle (T : SkeinDiagram X Y) :
    RibbonPicture.ofGraph (cubeTangle T) = T.picture.map cubePoint :=
  T.graph.ofGraph_map _ _ _

/-- The height in the cube. -/
lemma cubePoint_one (w : Plane × ℝ) : cubePoint w 1 = 2 * w.2 - 1 := by simp [cubePoint]

/-- Over a point of a row a ribbon of the cube rises or falls in the middle plane, framed to the
left. -/
lemma isFramedLeft_of_isOverPoint {T : SkeinDiagram X Y} {Z : SkeinObject V (𝓡 2) Plane}
    (hZ : IsRow Z) {i : Fin Z.size} {e : T.graph.Strand} {t : ℝ} (ht : t ∈ T.graph.domain e)
    (h : T.IsOverPoint Z i e t) :
    (cubeTangle T).curve e t 2 = 0 ∧ RibbonTangle.speed (cubeTangle T) e t 1 ≠ 0 ∧
      IsFramedLeft (RibbonTangle.ribbonPointAt (cubeTangle T) e t) := by
  obtain ⟨-, hrow, hfr⟩ := hZ.2 i
  obtain ⟨hp, hf, -, r, hr, hv⟩ := h
  have hvel : ((cubeTangle T).velocity e t : Space) =
      spaceLinear (T.graph.velocity e t : Plane × ℝ) :=
    (T.graph.velocity_map _ _ _ e ht).trans
      (DFunLike.congr_fun (mfderiv_cubePoint (T.graph.curve e t)) _)
  have hfra : (((cubeTangle T).band e t).2 : Space) =
      spaceLinear ((T.graph.band e t).2 : Plane × ℝ) := by
    have hb := congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
      (T.graph.band_map contMDiff_cubePoint (LeftInverse.injective slabPoint_cubePoint)
        injective_mfderiv_cubePoint e t)
    exact hb.trans (DFunLike.congr_fun (mfderiv_cubePoint (T.graph.band e t).proj) _)
  rw [hv] at hvel
  rw [hf, hfr] at hfra
  refine ⟨?_, ?_, ?_⟩
  · rw [show (cubeTangle T).curve e t = cubePoint (T.graph.curve e t) from
      T.graph.curve_map _ _ _ e t]
    simp [cubePoint, hp, hrow]
  · show ((cubeTangle T).velocity e t : Space) 1 ≠ 0
    rw [hvel]
    cases Z.upward i <;> simp [spaceLinear_apply, hr.ne']
  · have key : ∀ v f : Space,
        v = spaceLinear ((0 : Plane), if Z.upward i then r else -r) →
        f = spaceLinear (if Z.upward i then -EuclideanSpace.single 0 1
          else EuclideanSpace.single 0 1, (0 : ℝ)) →
        f 2 = 0 ∧ 0 < v 0 * f 1 - v 1 * f 0 := by
      rintro v f rfl rfl
      cases Z.upward i <;> simp [spaceLinear_apply, hr]
    exact key _ _ hvel hfra

/-- A diagram inside the square between rows is a tangle in the cube. -/
lemma exists_isBoxed_cubeTangle (hX : IsRow X) (hY : IsRow Y) (T : SkeinDiagram X Y)
    (hsq : ∀ w ∈ T.picture.points, ∀ j, |w.1 j| < 1) :
    ∃ δ, IsBoxed (cubeTangle T) δ := by
  obtain ⟨η, hη⟩ := T.collar
  have hη' : T.IsCollarWidth η := hη
  have hcurve : ∀ e, ∀ t ∈ T.graph.domain e, T.graph.curve e t ∈ T.picture.points := fun e t ht =>
    .inl ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
  have hbox : ∀ w ∈ T.picture.points, w.2 ∈ Ioo (0 : ℝ) 1 → cubePoint w ∈ modelBox := by
    intro w hw hh j
    fin_cases j
    · simpa [cubePoint] using hsq w hw 0
    · simpa [cubePoint, abs_lt] using ⟨hh.1, by linarith [hh.2]⟩
    · simpa [cubePoint] using hsq w hw 1
  have hin : ∀ w : Plane × ℝ, w.2 ∈ Ioo η (1 - η) → |cubePoint w 1| < 1 - 2 * η := fun w hw => by
    rw [cubePoint_one, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have hmid : ∀ w : Plane × ℝ, w.2 ∈ Ioo η (1 - η) → w.2 ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨hη'.1.trans hw.1, hw.2.trans (by linarith [hη'.1])⟩
  refine ⟨2 * η, ⟨by linarith [hη'.1], fun i t => ?_, fun c p hp => ?_, fun i t ht => ?_,
    fun i b hb => ?_, fun i t ht hh => ?_⟩⟩
  · have h := hη'.loop_mem i t
    exact ⟨hbox _ (hcurve (Sum.inl i) t (mem_univ _)) (hmid _ h), hin _ h⟩
  · have h := hη'.coupon_mem c hp
    exact ⟨hbox _ (.inr (mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩, ⟨p, hp⟩, rfl⟩)) (hmid _ h), hin _ h⟩
  · exact hbox _ (hcurve (Sum.inr i) t (Ioo_subset_Icc_self ht)) (hη'.edge_mem i ht)
  · obtain ⟨k, hk⟩ := hb
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
    have hend := T.free_end i b k hk
    show |cubePoint (T.graph.edge i ((b : ℕ) : ℝ)).proj 0| < 1 ∧
      |cubePoint (T.graph.edge i ((b : ℕ) : ℝ)).proj 1| = 1 ∧
      cubePoint (T.graph.edge i ((b : ℕ) : ℝ)).proj 2 = 0
    have hn : (T.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)).2 ∉ Ioo η (1 - η) := fun h => by
      rcases hend with e | e <;> change (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = _ at e <;>
        linarith [h.1, h.2, hη'.1, show (T.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)).2 = _ from e]
    refine ⟨?_, ?_, ?_⟩
    · show |cubePoint (T.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)) 0| < 1
      simpa [cubePoint] using hsq _ (hcurve (Sum.inr i) _ hbI) 0
    · rw [cubePoint_one]
      rcases hend with e | e <;> rw [e] <;> norm_num
    · rcases hη'.exists_isOverPoint (Sum.inr i) hbI hn with ⟨-, j, hj⟩ | ⟨-, j, hj⟩
      exacts [(isFramedLeft_of_isOverPoint hX hbI hj).1, (isFramedLeft_of_isOverPoint hY hbI hj).1]
  · change 1 - 2 * η ≤ |cubePoint (T.graph.edge i t).proj 1| at hh
    have hn : (T.graph.curve (Sum.inr i) t).2 ∉ Ioo η (1 - η) := fun h =>
      hh.not_gt (hin _ h)
    rcases hη'.exists_isOverPoint (Sum.inr i) ht hn with ⟨-, j, hj⟩ | ⟨-, j, hj⟩
    exacts [isFramedLeft_of_isOverPoint hX ht hj, isFramedLeft_of_isOverPoint hY ht hj]

/-- A diagram between rows shows in the cube the ends of the row on each face. -/
lemma hasEnds_cubeTangle (hX : IsRow X) (hY : IsRow Y) (T : SkeinDiagram X Y) :
    HasEnds (RibbonPicture.ofGraph (cubeTangle T)) (levelSet (cubeTangle T) (-1)) (rowEnds X) ∧
      HasEnds (RibbonPicture.ofGraph (cubeTangle T)) (levelSet (cubeTangle T) 1) (rowEnds Y) := by
  rw [levelSet, levelSet, ofGraph_cubeTangle]
  obtain ⟨η, hη⟩ := T.collar
  have hη' : T.IsCollarWidth η := hη
  have main : ∀ (Z : SkeinObject V (𝓡 2) Plane) (y h : ℝ), IsRow Z → 2 * h - 1 = y →
      (∀ i, ((⟨((Z.point i).proj, h), ((Z.point i).2, (0 : ℝ))⟩,
        ⟨((Z.point i).proj, h), ((0 : Plane), if Z.upward i then (1 : ℝ) else -1)⟩, Z.colour i) :
          RibbonPoint V ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)) ∈ T.picture.ribbons) →
      (∀ e, ∀ t ∈ T.graph.domain e, (T.graph.curve e t).2 = h → ∃ i, T.IsOverPoint Z i e t) →
      HasEnds (T.picture.map cubePoint) {z : Space | z ∈
        (T.picture.map cubePoint : SpacePicture V (CouponColour V)).ribbonSet ∧ z 1 = y}
        (rowEnds Z) := by
    intro Z y h hZ hy hmem hover
    refine ⟨List.ofFn fun i => ((Z.colour i, Z.upward i), cubePoint ((Z.point i).proj, h)),
      by simp [rowEnds, List.map_ofFn, Function.comp_def],
      List.pairwise_ofFn.2 fun i j hij => by simpa [cubePoint] using hZ.1 hij,
      fun z => ?_, fun z hz => hz.1, ?_⟩
    · simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply]
      constructor
      · rintro ⟨⟨_, ⟨d, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩, rfl⟩, hz⟩
        change cubePoint (T.graph.curve e t) 1 = y at hz
        rw [cubePoint_one] at hz
        have hh : (T.graph.curve e t).2 = h := by linarith
        obtain ⟨i, hi, -⟩ := hover e t ht hh
        exact ⟨i, congrArg cubePoint (Prod.ext hi.symm hh.symm)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨_, ⟨_, hmem i, rfl⟩, rfl⟩, (cubePoint_one _).trans hy⟩
    · intro p hp d hd hdz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩ := hd
      have hw : T.graph.curve e t = ((Z.point i).proj, h) :=
        LeftInverse.injective slabPoint_cubePoint hdz
      obtain ⟨j, hj, -, hc, r', hr', hv⟩ := hover e t ht (congrArg Prod.snd hw)
      obtain rfl : j = i := Z.injective_proj (hj.symm.trans (congrArg Prod.fst hw))
      refine ⟨hc, ?_⟩
      have hd1 : coord 1 (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          (⟨T.graph.curve e t, r • T.graph.velocity e t⟩ :
            TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ))) =
          2 * (r * if Z.upward j then r' else -r') := by
        show EuclideanSpace.proj 1 (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          (T.graph.curve e t) (r • T.graph.velocity e t) : Space) = _
        rw [mfderiv_cubePoint]
        show spaceLinear (r • (T.graph.velocity e t : Plane × ℝ)) 1 = _
        rw [hv]
        simp [spaceLinear_apply]
      show bif Z.upward j then 0 < coord 1 _ else coord 1 _ < 0
      simp only [RibbonPoint.direction]
      rw [hd1]
      cases Z.upward j <;> simp <;> nlinarith
  constructor
  · refine main X (-1) 0 hX (by norm_num) (fun i => ?_) fun e t ht hh => ?_
    · refine ((Set.ext_iff.1 (congrArg Prod.fst hη'.2.2) _).2 (.inl ⟨i, 0, ⟨le_rfl, hη'.1.le⟩, 1,
        one_pos, rfl⟩)).1
    · refine ((hη'.exists_isOverPoint e ht fun h => ?_).resolve_right fun h => ?_).2
      · linarith [h.1, hη'.1]
      · linarith [h.1.1, hη'.2.1]
  · refine main Y 1 1 hY (by norm_num) (fun i => ?_) fun e t ht hh => ?_
    · refine ((Set.ext_iff.1 (congrArg Prod.fst hη'.2.2) _).2 (.inr ⟨i, 1,
        ⟨by linarith [hη'.1], le_rfl⟩, 1, one_pos, rfl⟩)).1
    · refine ((hη'.exists_isOverPoint e ht fun h => ?_).resolve_left fun h => ?_).2
      · linarith [h.2, hη'.1]
      · linarith [h.1.2, hη'.2.1]

/-- Every diagram between rows is isotopic to one inside the square. -/
lemma exists_isIsotopic_inSquare (hX : IsRow X) (hY : IsRow Y) (T : SkeinDiagram X Y) :
    ∃ T' : SkeinDiagram X Y, T.IsIsotopic T' ∧ ∀ w ∈ T'.picture.points, ∀ j, |w.1 j| < 1 := by
  obtain ⟨a, ha0, ha1, haX, haY⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      (∀ i, |(X.point i).proj 0| < a) ∧ ∀ i, |(Y.point i).proj 0| < a := by
    have h1 : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a ∧ a < 1 := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with a ha using ha
    have hE : ∀ x : ℝ, |x| < 1 → ∀ᶠ a in 𝓝[<] (1 : ℝ), |x| < a := fun x hx =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx)
    obtain ⟨a, ⟨ha0, ha1⟩, hx, hy⟩ := (h1.and
      ((eventually_all.2 fun i => hE _ (hX.2 i).1).and
        (eventually_all.2 fun i => hE _ (hY.2 i).1))).exists
    exact ⟨a, ha0, ha1, hx, hy⟩
  obtain ⟨ψ, hψ, hψd, hfix, hlt⟩ := exists_lineSqueeze_unit ha0.le ha1
  have hall : ∀ Z : SkeinObject V (𝓡 2) Plane, IsRow Z → (∀ i, |(Z.point i).proj 0| < a) →
      ∀ s, Z.IsFixedBy (squareSqueeze ψ s) := fun Z hZ hZ0 =>
    isFixedBy_squareSqueeze Z hfix fun i j => by
      fin_cases j
      exacts [hZ0 i, by simpa [(hZ.2 i).2.1] using ha0]
  refine ⟨_, T.isIsotopic_map (g := squareSqueeze ψ) (contMDiff_squareSqueeze hψ)
    (fun s => (injective_squareSqueeze hψ hψd s).1)
    (fun s => (injective_squareSqueeze hψ hψd s).2) squareSqueeze_snd
    (hall X hX haX) (hall Y hY haY) squareSqueeze_zero, fun w hw => ?_⟩
  rw [SkeinDiagram.picture, SkeinDiagram.map, SkeinDiagram.mapTo] at hw
  simp only at hw
  rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.points_map] at hw
  obtain ⟨x, -, rfl⟩ := hw
  exact abs_squareSqueeze_one_lt hlt x

end Cube

end Canon.Skein.RibbonLevel
