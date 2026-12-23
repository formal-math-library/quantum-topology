/-
A redundant curve of one colour of a loose system.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.RadialChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HoleRow
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.HoledDisc
import Canon.Trisection.Proofs.Loose.Isotopy
import Canon.Trisection.Proofs.Loose.SlideDisc

/-!
# A redundant curve of one colour

A further curve of a colour that bounds a disc, or is the outer circle of a disc with holes
bounded by curves of the colour, multiplies the value of a loose system by the counit of the
element of its colour.  The curves of the other colours may cross one another.

## Main results

* `HandleCalculus.HasLooseValue.snoc_disc`, `HandleCalculus.HasLooseValue.snoc_holedDisc`.
* `HandleCalculus.HasLooseValue.snoc_boundsDisc`: a curve bounding any disc.
* `HandleCalculus.HasLooseValue.snoc_cutVertex`: a curve off a maximal cut system of its colour.
-/

open Set Function Metric Filter Topology Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

universe u v

variable {I : Type v} {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F}

/-- Some curves of a loose system form one. -/
theorem IsLooseSystem.comp {J : Type*} (hl : IsLooseSystem col γ) {col' : J → Fin 3}
    {δ : J → SimpleClosedCurve (𝓡 2) F} {e : J → I} (he : Injective e)
    (hc : ∀ i, col (e i) = col' i) (hδ : ∀ i, δ i = γ (e i)) : IsLooseSystem col' δ where
  disjoint i j h hne := by
    rw [hδ, hδ]
    exact hl.disjoint _ _ (by rw [hc, hc, h]) (he.ne hne)
  transverse i j h := by
    rw [hδ, hδ]
    exact hl.transverse _ _ (by rwa [hc, hc])
  noTriple i j m h₁ h₂ h₃ z := by
    rw [hδ, hδ, hδ]
    exact hl.noTriple _ _ _ (by rwa [hc, hc]) (by rwa [hc, hc]) (by rwa [hc, hc]) z

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R' : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C} {o : ManifoldOrientation (𝓡 2) F} {c : Fin 3} {z : k}
  {T T' : SimpleClosedCurve (𝓡 2) F}

/-- The further curve may be moved in the complement of the curves of its colour. -/
theorem HasLooseValue.snoc_isotopic (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (h : HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ) z)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ))
    (hlT' : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T' γ)) {φ : F → F}
    (hφ : IsIsotopicToIdIn (𝓡 2) (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ φ)
    (hr : φ '' T.range = T'.range) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T' γ)
      z := by
  obtain ⟨X, _, M, pt, hM, rfl⟩ := h
  obtain ⟨Y, _, N, pt', hN, -⟩ := hlT'.exists_isMarkingOf o fun _ => 0
  refine ⟨Y, inferInstance, N, pt', hN, Marking.Related.value_eq P Q R' ΛA ΛB ΛC hb.isTriplet
    hb.involutoryA hb.involutoryB hb.involutoryC hb.cotraceA hb.cotraceB hb.cotraceC
    (hM.related_of_isotopy (c := c) hlT hlT' hφ.isCompactlyIsotopicToId (fun i hi => ?_)
      (fun i hi => ?_) hN)⟩
  · rcases i with _ | i
    · exact hr.symm
    · exact ((image_congr fun y hy => hφ.apply_of_notMem fun h' =>
        h' (mem_iUnion.2 ⟨⟨i, hi⟩, hy⟩)).trans (image_id _)).symm
  · rcases i with _ | i
    exacts [absurd rfl hi, rfl]

/-- A further curve bounding a disc off the curves of its colour multiplies the value by the
factor of the colour. -/
theorem HasLooseValue.snoc_disc [CompactSpace F] [ConnectedSpace F]
    (hb : IsBracketInput P Q R' ΛA ΛB ΛC) (h : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z)
    (hl : IsLooseSystem col γ)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ)) {D : ℂ → F}
    (hD : IsDiscMap D) (hDT : D '' sphere 0 1 = T.range)
    (hDa : ∀ i, col i = c → Disjoint (D '' closedBall 0 1) (γ i).range) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ)
      (colourFactor ΛA ΛB ΛC c * z) := by
  classical
  let S : ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace F›
  obtain ⟨G, hG, hGs, hGd, hGD, hGc⟩ :=
    SimpleClosedCurve.exists_planeChart_of_isDiscMap (S := S) T hD hDT
  have hGl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ G :=
    isLocalDiffeomorph_of_bijective_mfderiv hGs fun y =>
      bijective_mfderiv_of_injective (S := S) (hGd y)
  set L := Complex.orthonormalBasisOneI.repr.symm
  set f : EuclideanSpace ℝ (Fin 2) → F := G ∘ L with hfdef
  have hfl : ∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v := fun v =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (g := G) (hg := hGl (L v))
  have hfi : Injective f := hG.injective.comp L.injective
  have hfs : f '' sphere 0 1 = T.range := by
    rw [hfdef, image_comp, L.image_sphere, map_zero, hGc]
  have hfc : f '' closedBall 0 1 = D '' closedBall 0 1 := by
    rw [hfdef, image_comp, L.image_closedBall, map_zero, hGD]
  -- a point off the upper family
  let _ := Fintype.ofFinite I
  let eB := Fintype.equivFin {i // col i ≠ c}
  let b : Fin (Fintype.card {i // col i ≠ c}) → SimpleClosedCurve (𝓡 2) F :=
    fun n => γ (eB.symm n).1
  obtain ⟨p, hp, hpb⟩ : ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ i, f p ∉ (b i).range := by
    by_contra! hcov
    have hopen : IsOpen (f '' ball 0 1) :=
      (show IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f from hfl).isOpenMap _ isOpen_ball
    have hint : interior (f '' ball 0 1) = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (γ := fun i => (b i).toFun)
        (s := fun _ => univ) (by simp) (fun i t _ => ((b i).contMDiff_toFun t).of_le (by simp))
        (by
          rintro _ ⟨v, hv, rfl⟩
          obtain ⟨i, t, ht⟩ := hcov v hv
          exact mem_iUnion.2 ⟨i, t, mem_univ t, ht⟩)
    rw [hopen.interior_eq] at hint
    exact (nonempty_ball.2 one_pos).image f |>.ne_empty hint
  -- a small circle about it
  have hev : ∀ᶠ v in 𝓝 p, v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ ∀ i, f v ∉ (b i).range :=
    (eventually_mem_set.2 (isOpen_ball.mem_nhds hp)).and (eventually_all.2 fun i =>
      (hfl p).contMDiffAt.continuousAt.eventually
        ((b i).isCompact_range.isClosed.isOpen_compl.mem_nhds (hpb i)))
  obtain ⟨ε, hε, hεp⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have hp1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - p‖ < 1 := by
    rw [zero_sub, norm_neg]; exact mem_ball_zero_iff.1 hp
  obtain ⟨T₀, hT₀⟩ := exists_curve_starPoint (f := f) (z := p) (r := fun _ => ε) contDiff_const
    (fun _ => rfl) (fun _ => hε) (fun t => hfl _) hfi.injOn
  have hTr : T₀.range = f '' sphere p ε := by
    rw [← range_starPoint_const p hε, ← range_comp, ← hT₀]
    rfl
  have hT₀b : ∀ i, Disjoint T₀.range (b i).range := fun i => by
    rw [hTr, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩
    exact (hεp (sphere_subset_closedBall hv)).2 i
  have hT₀γ : ∀ i, Disjoint T₀.range (γ i).range := fun i => by
    by_cases hi : col i = c
    · rw [hTr, disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hv'
      exact disjoint_left.1 (hDa i hi) (hfc.le (mem_image_of_mem f
        (ball_subset_closedBall (hεp (sphere_subset_closedBall hv)).1))) hv'
    · simpa [b] using hT₀b (eB ⟨i, hi⟩)
  have hlT₀ : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T₀ γ) :=
    hl.option (fun i _ => (hT₀γ i).symm)
      (fun i _ => SimpleClosedCurve.isTransverse_of_disjoint (hT₀γ i))
      fun i _ _ _ _ z hz hz' => absurd hz' (disjoint_left.1 (hT₀γ i) hz)
  have hmapsU : MapsTo f (closedBall 0 1) (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ :=
    fun v hv hv' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv'
    exact disjoint_left.1 (hDa j.1 j.2) (hfc ▸ mem_image_of_mem f hv) hj
  obtain ⟨φ, hφ, hφr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o (f := f) (S := closedBall 0 1)
    (fun v _ => hfl v) hfi.injOn
    (isClosed_iUnion_of_finite fun j => (γ _).isCompact_range.isClosed).isOpen_compl hmapsU
    (r := fun _ => ε) contDiff_const (fun _ => rfl) (fun _ => hε) hp1 fun t s hs h₁ _ => by
      rw [mem_closedBall_iff_norm]
      rcases h₁ with h₁ | h₁
      · exact h₁
      · refine (mem_ball_iff_norm.1 (hεp ?_).1).le
        rwa [mem_closedBall_iff_norm, add_sub_cancel_left, norm_turnPolar, abs_of_pos hs]
  rw [range_starPoint_const p hε, hfs, ← hTr] at hφr
  obtain ⟨χ, hχ, hχl, -⟩ := hφ.exists_inverse
  exact (h.addCurve c hT₀γ).snoc_isotopic hb hlT₀ hlT hχ (by rw [← hφr, hχl.image_image])

variable [CompactSpace F] [ConnectedSpace F] {n : ℕ} {idx : Fin n → I}
  {e : EuclideanSpace ℝ (Fin 2) → F}

omit [CompactSpace F] [ConnectedSpace F] in
/-- If all curves isotopic, off their colour, to the circle before a hole give the value `z`, so
do those isotopic to the circle after it. -/
theorem HasLooseValue.snoc_circle_succ (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (hl : IsLooseSystem col γ) (hidx : ∀ i, col (idx i) = c)
    (hel : ∀ x ∈ holedDisc (rowHole n) (rowRadius n), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x)
    (hei : InjOn e (openHoledDisc (rowHole n) (rowRadius n)))
    (hea : ∀ x ∈ openHoledDisc (rowHole n) (rowRadius n), ∀ j, col j = c → e x ∉ (γ j).range)
    (hinner : ∀ i, e '' sphere (rowHole n i) (rowRadius n) = (γ (idx i)).range)
    (hinner_inj : ∀ i, InjOn e (sphere (rowHole n i) (rowRadius n))) (i₀ : Fin n)
    (ih : ∀ (S : SimpleClosedCurve (𝓡 2) F) (ψ : F → F),
      IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim S γ) →
      IsIsotopicToIdIn (𝓡 2) (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ ψ →
      ψ '' (e '' sphere 0 (‖rowHole n i₀‖ - 4 * rowRadius n)) = S.range →
      HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim S γ) z)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ)) {φ : F → F}
    (hφ : IsIsotopicToIdIn (𝓡 2) (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ φ)
    (hr : φ '' (e '' sphere 0 (‖rowHole n i₀‖ + 4 * rowRadius n)) = T.range) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ)
      z := by
  classical
  set R := rowRadius n with hRdef
  set Q := rowHole n i₀ with hQdef
  set L := ‖Q‖ with hLdef
  have hR : 0 < R := rowRadius_pos n
  have hLR : 8 * R ≤ L := by
    rw [hLdef, hQdef, norm_rowHole]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i₀.val) hR.le]
  have hQ : Q = turnPolar (0, L) := by
    rw [hLdef, hQdef, norm_rowHole, rowHole, rowRadius]
    ring_nf
  set U := (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j => (γ _).isCompact_range.isClosed).isOpen_compl
  set O := openHoledDisc (rowHole n) R
  have hOU : MapsTo e O U := fun x hx hx' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact hea x hx j.1 j.2 hj
  have hOl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := fun x hx =>
    hel x ⟨ball_subset_closedBall hx.1, fun h' => hx.2 <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩⟩
  have hmem : ∀ y, L - 7 * R < ‖y‖ → ‖y‖ < L + 7 * R → R < ‖y - Q‖ → y ∈ O := fun y h1 h2 h3 =>
    mem_openHoledDisc_row h1 h2 h3
  let _ := Fintype.ofFinite I
  let eB := Fintype.equivFin {i // col i ≠ c}
  let b : Fin (Fintype.card {i // col i ≠ c}) → SimpleClosedCurve (𝓡 2) F :=
    fun n => γ (eB.symm n).1
  -- a direction
  have h0 : Q + turnPolar ((1 / 2 : ℝ), L) = 0 := by
    rw [show (1 / 2 : ℝ) = 0 + 1 / 2 by norm_num, turnPolar_add_half, hQ, add_neg_cancel]
  obtain ⟨t₀, hM, hpb⟩ := exists_holeDirection (b := b) o hR (hinner i₀) (hinner_inj i₀)
    (fun i => hl.transverse _ _ (by rw [hidx i₀]; exact Ne.symm (eB.symm i).2)) (s := 1 / 2)
    (by norm_num)
    (p := fun t => ‖Q + turnPolar (t, L)‖ < R)
    (((continuous_const.add (contDiff_turnPolar.continuous.comp
      (continuous_id.prodMk continuous_const))).norm.tendsto' (1 / 2 : ℝ) 0
        (by rw [Pi.add_apply, comp_apply]; exact norm_eq_zero.2 h0)).eventually (gt_mem_nhds hR))
  -- coordinates about the hole
  set A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => Q + polarRotation t₀ x with hAdef
  set M := Q + turnPolar (t₀, L) with hMdef
  have hAt : ∀ t r, A (turnPolar (t, r)) = Q + turnPolar (t + t₀, r) := fun t r => by
    simp only [hAdef, polarRotation_turnPolar]
  have hAM : A (turnPolar (0, L)) = M := by rw [hAt, zero_add]
  have hAsub : ∀ x y, ‖A x - A y‖ = ‖x - y‖ := fun x y => by
    simp only [hAdef, add_sub_add_left_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  have hAQ : ∀ x, ‖A x - Q‖ = ‖x‖ := fun x => by simp [hAdef]
  have hAi : Injective A := fun x y h => (polarRotation t₀).injective (add_left_cancel h)
  have hAsph : ∀ c r, A '' sphere c r = sphere (A c) r := fun c r => by
    ext y
    have hy : A ((polarRotation t₀).symm (y - Q)) = y := by simp [hAdef]
    refine ⟨?_, fun h => ⟨_, ?_, hy⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sphere_iff_norm] at hx ⊢
      rw [hAsub, hx]
    · rw [mem_sphere_iff_norm] at h ⊢
      rw [← hAsub, hy, h]
  have hAl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ A :=
    isLocalDiffeomorph_of_bijective_mfderiv
      (contDiff_const.add (polarRotation t₀).contDiff).contMDiff fun x => by
        rw [mfderiv_eq_fderiv, show fderiv ℝ A x = _ from
          ((polarRotation t₀).toContinuousLinearEquiv.hasFDerivAt.const_add Q).fderiv]
        exact (polarRotation t₀).bijective
  have hQM : ‖Q - M‖ = L := by
    rw [hMdef, sub_add_cancel_left, norm_neg, norm_turnPolar, abs_of_nonneg (by linarith)]
  obtain ⟨ρ, τ, r, S, C, hρ, hρ0, hzS, hr', hrper, hrpos, hrD, hrnear, hrfar, hSr, hCr, hlS,
      hlC, hiff⟩ :=
    hl.exists_discSlide hb o (idx i₀) (f := e ∘ A) (D := A ⁻¹' O) (R := R)
      (L := L) (δ := R) hR (by linarith) hR
      (fun x hx => (hAl x).comp (g := e) (hg := hOl _ hx))
      (hei.comp hAi.injOn fun x hx => hx) (fun j hj x hx => hea _ hx j (hj.trans (hidx i₀)))
      (by rw [image_comp, hAsph, show A 0 = Q by simp [hAdef], hinner])
      ((hinner_inj i₀).comp hAi.injOn fun x hx => mem_sphere_iff_norm.2
        ((hAQ x).trans (mem_sphere_zero_iff_norm.1 hx)))
      (fun x hx => (hAl x).comp (g := e) (hg := hel _ (sphere_rowHole_subset i₀
        (mem_sphere_iff_norm.2 ((hAQ x).trans (mem_sphere_zero_iff_norm.1 hx))))))
      (fun x h1 h2 => by
        have hn1 := norm_le_norm_add_norm_sub' (A x) Q
        have hn2 := norm_sub_norm_le Q (A x)
        rw [hAQ] at hn1
        rw [norm_sub_rev, hAQ] at hn2
        exact hmem _ (by linarith) (by linarith) (by rwa [hAQ]))
      (fun x h1 h2 => by
        rw [← hAsub, hAM] at h1 h2
        have hn1 := norm_le_norm_add_norm_sub' (A x) M
        have hn2 := norm_sub_le_norm_sub_add_norm_sub (A x) 0 M
        have hn3 := norm_sub_le_norm_sub_add_norm_sub Q (A x) M
        rw [sub_zero, zero_sub, norm_neg] at hn2
        rw [norm_sub_rev Q (A x), hQM] at hn3
        exact hmem _ (by linarith) (by linarith) (by linarith))
      (fun i hi => by
        show e (A (turnPolar (0, R))) ∉ _
        rw [hAt, zero_add]
        simpa [b] using hpb (eB ⟨i, hidx i₀ ▸ hi⟩))
  -- the circle about `M`
  have hMj : ‖(0 : EuclideanSpace ℝ (Fin 2)) - M‖ < L - 4 * R := by
    rw [zero_sub, norm_neg]; linarith
  obtain ⟨ψ, hψ, hψr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o hOl hei hU hOU
    (r := fun _ => ρ) contDiff_const (fun _ => rfl) (fun _ => hρ0) hMj fun t s hs h1 h2 => by
      simp only [sub_zero] at h1 h2
      have hy : ‖M + turnPolar (t, s) - M‖ = s := by
        rw [add_sub_cancel_left, norm_turnPolar, abs_of_pos hs]
      have hn1 := norm_le_norm_add_norm_sub' (M + turnPolar (t, s)) M
      have hn2 := norm_sub_le_norm_sub_add_norm_sub (M + turnPolar (t, s)) 0 M
      have hn3 := norm_sub_le_norm_sub_add_norm_sub Q (M + turnPolar (t, s)) M
      have hn4 := norm_sub_norm_le Q (M + turnPolar (t, s))
      rw [sub_zero, zero_sub, norm_neg, hy] at hn2
      rw [norm_sub_rev Q (M + _), hQM, hy] at hn3
      rw [norm_sub_rev Q] at hn4
      rw [hy] at hn1
      refine hmem _ ?_ ?_ ?_
      · rcases h2 with h | h <;> linarith [hρ.1]
      · rcases h1 with h | h <;> linarith [hρ.2]
      · rcases h1 with h | h <;> linarith [hρ.2]
  have hSeq : ψ '' (e '' sphere 0 (L - 4 * R)) = S.range := by
    rw [hψr, range_starPoint_const M hρ0, hSr, image_comp, hAsph, hAM]
  rw [hidx i₀] at hlS hlC hiff
  have hCval := (hiff z).2 (ih S ψ hlS hψ hSeq)
  -- the edge about `Z`
  set Z := A (turnPolar (0, τ)) with hZdef
  have hZr : ∀ t s, A (turnPolar (0, τ) + turnPolar (t - t₀, s)) = Z + turnPolar (t, s) :=
    fun t s => by
      simp only [hZdef, hAdef, map_add, polarRotation_turnPolar, sub_add_cancel]
      abel
  have hZM : ‖Z - M‖ < ρ := by rw [hZdef, ← hAM, hAsub, norm_sub_rev]; exact hzS
  have hZρ : ‖(0 : EuclideanSpace ℝ (Fin 2)) - Z‖ < L + 4 * R := by
    have := norm_le_norm_add_norm_sub' Z M
    rw [zero_sub, norm_neg]
    linarith [hρ.2]
  set rZ : ℝ → ℝ := fun t => r (t - t₀) with hrZdef
  have hrZ1 : ∀ t, rZ t ≤ rayRadius 0 Z (L + 4 * R) t := fun t => by
    refine (norm_add_turnPolar_sub_le_iff hZρ (hrpos _).le).1 ?_
    rw [sub_zero, ← hZr]
    set y := A (turnPolar (0, τ) + turnPolar (t - t₀, r (t - t₀))) with hy
    rcases hrnear (t - t₀) with h' | h'
    · rw [mem_closedBall_iff_norm, starPoint, ← hAsub, hAM, ← hy] at h'
      linarith [norm_le_norm_add_norm_sub' y M, hρ.2]
    · rw [mem_closedBall_zero_iff, starPoint, ← hAQ, ← hy] at h'
      linarith [norm_le_norm_add_norm_sub' y Q]
  obtain ⟨χ, hχ, hχr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o hOl hei hU hOU (r := rZ)
    (hr'.comp (contDiff_id.sub contDiff_const))
    (fun t => show r (t + 1 - t₀) = r (t - t₀) by rw [add_sub_right_comm]; exact hrper _)
    (fun t => hrpos _) hZρ fun t s hs h1 h2 => by
      have hle := norm_add_turnPolar_sub_le_iff hZρ (t := t) hs.le
      have hlt := norm_add_turnPolar_sub_lt_iff hZρ (t := t) hs.le
      rw [sub_zero] at hle hlt h1 h2
      have h3 : ‖Z + turnPolar (t, s)‖ ≤ L + 4 * R :=
        h1.elim id fun h => hle.2 (h.trans (hrZ1 t))
      have h4 : r (t - t₀) ≤ s := h2.elim (fun h => (hrZ1 t).trans
        (not_lt.1 fun h' => h.not_gt (hlt.2 h'))) id
      obtain ⟨h5, h6⟩ := hrfar _ _ h4
      rw [← hAsub, hAM, hZr] at h5
      rw [← hAQ, hZr] at h6
      have hn2 := norm_sub_le_norm_sub_add_norm_sub (Z + turnPolar (t, s)) 0 M
      rw [sub_zero, zero_sub, norm_neg] at hn2
      exact hmem _ (by linarith [hρ.1]) (by linarith) h6
  have hCeq : χ '' (e '' sphere 0 (L + 4 * R)) = C.range := by
    rw [hχr, hCr, image_comp e A]
    refine congrArg _ (Subset.antisymm (range_subset_iff.2 fun t => ⟨_, ⟨t - t₀, rfl⟩, hZr t _⟩) ?_)
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t + t₀, ?_⟩
    simp only [starPoint, hrZdef]
    rw [← hZr, add_sub_cancel_right]
  obtain ⟨χ', hχ', hχl, -⟩ := hχ.exists_inverse
  exact hCval.snoc_isotopic hb hlC hlT (hφ.comp hχ')
    (by rw [← hCeq, image_comp, hχl.image_image, hr])

/-- A further curve that is the outer circle of a holed disc off its colour, with a row of holes
bounded by curves of the colour, multiplies the value by the factor of the colour. -/
theorem HasLooseValue.snoc_holedDisc (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (h : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z) (hl : IsLooseSystem col γ)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ))
    (hidx : ∀ i, col (idx i) = c)
    (hel : ∀ x ∈ holedDisc (rowHole n) (rowRadius n), IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x)
    (hei : InjOn e (openHoledDisc (rowHole n) (rowRadius n)))
    (hea : ∀ x ∈ openHoledDisc (rowHole n) (rowRadius n),
      (∀ j, col j = c → e x ∉ (γ j).range) ∧ e x ∉ T.range)
    (houter : e '' sphere 0 3 = T.range) (houter_inj : InjOn e (sphere 0 3))
    (hinner : ∀ i, e '' sphere (rowHole n i) (rowRadius n) = (γ (idx i)).range)
    (hinner_inj : ∀ i, InjOn e (sphere (rowHole n i) (rowRadius n))) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ)
      (colourFactor ΛA ΛB ΛC c * z) := by
  classical
  set R := rowRadius n with hRdef
  have hR : 0 < R := rowRadius_pos n
  set U := (⋃ i : {i // col i = c}, (γ i.1).range)ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun j => (γ _).isCompact_range.isClosed).isOpen_compl
  set O := openHoledDisc (rowHole n) R
  have hOU : MapsTo e O U := fun x hx hx' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact (hea x hx).1 j.1 j.2 hj
  have hOl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x := fun x hx =>
    hel x ⟨ball_subset_closedBall hx.1, fun h' => hx.2 <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩⟩
  -- all curves isotopic to the circle between the first `j` holes and the others
  suffices key : ∀ j ≤ n, ∀ (T' : SimpleClosedCurve (𝓡 2) F) (φ : F → F),
      IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T' γ) →
      IsIsotopicToIdIn (𝓡 2) U φ →
      φ '' (e '' sphere 0 (((j : ℝ) + 1 / 2) * (8 * R))) = T'.range →
      HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T' γ)
        (colourFactor ΛA ΛB ΛC c * z) by
    set ρ := ((n : ℝ) + 1 / 2) * (8 * R) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρ3 : ρ < 3 := by
      rw [hρdef]
      nlinarith [rowRadius_mul n]
    have hS'i : InjOn e (O ∪ sphere 0 3) := by
      rintro x (hx | hx) y (hy | hy) hxy
      · exact hei hx hy hxy
      · exact ((hea x hx).2 (hxy ▸ houter.le (mem_image_of_mem e hy))).elim
      · exact ((hea y hy).2 (hxy ▸ houter.le (mem_image_of_mem e hx))).elim
      · exact houter_inj hx hy hxy
    have hS'U : MapsTo e (O ∪ sphere 0 3) U := by
      rintro x (hx | hx) h'
      · exact hOU hx h'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact disjoint_left.1 (hlT.disjoint none (some j.1) j.2.symm (by simp))
          (houter.le (mem_image_of_mem e hx)) hj
    have h03 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ < ρ := by simpa using hρ
    obtain ⟨φ, hφ, hφr⟩ := exists_isIsotopicToIdIn_sphere_starPoint o
      (fun x hx => hx.elim (hOl x) fun h => hel x (sphere_three_subset_holedDisc_row h))
      hS'i hU hS'U (r := fun _ => (3 : ℝ)) contDiff_const (fun _ => rfl) (fun _ => three_pos) h03
      fun t s hs h1 h2 => by
        have hn : ‖(0 : EuclideanSpace ℝ (Fin 2)) + turnPolar (t, s)‖ = s := by
          rw [zero_add, norm_turnPolar, abs_of_pos hs]
        simp only [sub_zero, hn] at h1 h2
        refine mem_openHoledDisc_row_union ?_ ?_ <;> rw [hn]
        · rcases h2 with h | h <;> linarith
        · rcases h1 with h | h <;> linarith
    refine key n le_rfl T φ hlT hφ ?_
    rw [hφr, range_starPoint_const 0 three_pos, houter]
  intro j
  induction j with
  | zero =>
    intro _ T' φ hT' hφ hr
    set ρ := (((0 : ℕ) : ℝ) + 1 / 2) * (8 * R) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρv : ρ = 4 * R := by simp [hρdef]; ring
    set c₀ : ℂ → EuclideanSpace ℝ (Fin 2) := fun v => ρ • Complex.orthonormalBasisOneI.repr v
      with hcdef
    have hcO : MapsTo c₀ (closedBall 0 1) O := fun v hv => by
      refine mem_openHoledDisc_row_of_norm_le ?_
      rw [hcdef, norm_smul, Real.norm_of_nonneg hρ.le, LinearIsometryEquiv.norm_map, ← hρv]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hv)
    have hcc : Continuous c₀ := (Complex.orthonormalBasisOneI.repr.continuous).const_smul ρ
    have hcimg : c₀ '' sphere 0 1 = sphere 0 ρ := by
      rw [hcdef, ← image_image (fun v : EuclideanSpace ℝ (Fin 2) => ρ • v),
        LinearIsometryEquiv.image_sphere, map_zero, image_smul, smul_sphere' hρ.ne', smul_zero,
        Real.norm_of_nonneg hρ.le, mul_one]
    refine h.snoc_disc hb hl hT' (D := φ ∘ e ∘ c₀) ⟨?_, ?_⟩ ?_ fun j hj => ?_
    · exact hφ.contMDiff.continuous.comp_continuousOn fun v hv =>
        ((hOl _ (hcO hv)).contMDiffAt.continuousAt.comp hcc.continuousAt).continuousWithinAt
    · exact hφ.bijective.1.comp_injOn (hei.comp (fun v _ w _ hvw =>
        Complex.orthonormalBasisOneI.repr.injective (smul_right_injective _ hρ.ne' hvw)) hcO)
    · rw [image_comp, image_comp, hcimg]
      exact hr
    · rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ hv'
      exact hφ.mapsTo (hOU (hcO hv)) (mem_iUnion.2 ⟨⟨j, hj⟩, hv'⟩)
  | succ j ih =>
    intro hjn T' φ hT' hφ hr
    have hn : ‖rowHole n ⟨j, hjn⟩‖ = ((j : ℝ) + 1) * (8 * R) := norm_rowHole _
    refine HasLooseValue.snoc_circle_succ hb hl hidx hel hei (fun x hx => (hea x hx).1)
      hinner hinner_inj ⟨j, hjn⟩ (fun S ψ hS hψ hS' => ih (Nat.le_of_succ_le hjn) S ψ hS hψ ?_)
      hT' hφ ?_
    · rw [← hS', hn, ← hRdef]
      ring_nf
    · rw [← hr, hn, ← hRdef]
      push_cast
      ring_nf

/-- A further curve bounding a disc multiplies the value by the factor, whatever curves of its
colour lie in the disc. -/
theorem HasLooseValue.snoc_boundsDisc (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (h : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z) (hl : IsLooseSystem col γ)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ))
    (hd : T.BoundsDisc) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ)
      (colourFactor ΛA ΛB ΛC c * z) := by
  classical
  obtain ⟨D, hD, hDc⟩ := hd.exists_isDiscMap
  clear hd
  -- induction on the curves meeting the disc
  suffices key : ∀ (N : ℕ) (J : Type v) [Finite J] (col : J → Fin 3)
      (γ : J → SimpleClosedCurve (𝓡 2) F) (T : SimpleClosedCurve (𝓡 2) F) (z : k) (D : ℂ → F),
      IsDiscMap D → D '' sphere 0 1 = T.range →
      {i | col i = c ∧ ((γ i).range ∩ D '' closedBall 0 1).Nonempty}.ncard = N →
      IsLooseSystem col γ →
      IsLooseSystem (fun i : Option J => i.elim c col) (fun i => i.elim T γ) →
      HasLooseValue P Q R' ΛA ΛB ΛC o col γ z →
      HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option J => i.elim c col) (fun i => i.elim T γ)
        (colourFactor ΛA ΛB ΛC c * z) from
    key _ I col γ T z D hD hDc rfl hl hlT h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro J _ col γ T z D hD hDc hN hl hlT h
    by_cases hfree : ∀ i, col i = c → Disjoint (D '' closedBall 0 1) (γ i).range
    · exact h.snoc_disc hb hl hlT hD hDc hfree
    simp only [not_forall, not_disjoint_iff] at hfree
    obtain ⟨j, hj, y, hyD, hyj⟩ := hfree
    have hjT : Disjoint (γ j).range T.range := hlT.disjoint (some j) none hj (by simp)
    -- this curve bounds a disc inside
    have hopen : IsOpen (D '' ball 0 1) := hD.isOpen_image_ball
      (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
    have hin : (γ j).range ⊆ D '' ball 0 1 := by
      refine (isPreconnected_range (γ j).contMDiff_toFun.continuous).subset_left_of_subset_union
        hopen hD.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun w hw => ?_) ?_
      · refine or_iff_not_imp_right.2 fun hw' => ?_
        obtain ⟨v, hv, rfl⟩ := not_not.1 hw'
        rw [← ball_union_sphere] at hv
        exact hv.elim (mem_image_of_mem D) fun hv =>
          (disjoint_left.1 hjT hw (hDc.le (mem_image_of_mem D hv))).elim
      · obtain ⟨v, hv, rfl⟩ := hyD
        rw [← ball_union_sphere] at hv
        exact ⟨_, hyj, hv.elim (mem_image_of_mem D) fun hv =>
          (disjoint_left.1 hjT hyj (hDc.le (mem_image_of_mem D hv))).elim⟩
    obtain ⟨G, hG, hGj, hGD⟩ := SimpleClosedCurve.exists_isDiscMap_of_subset_disc hD hin
    have hGT : Disjoint T.range (G '' closedBall 0 1) := disjoint_right.2 fun w hw hwc => by
      obtain ⟨v, hv, rfl⟩ := hGD hw
      obtain ⟨u, hu, huv⟩ := hDc.ge hwc
      rw [hD.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hv) huv] at hu
      exact (mem_ball.1 hv).ne hu
    let σ : Option {i // i ≠ j} ≃ J := Equiv.optionSubtypeNe j
    let col' : {i // i ≠ j} → Fin 3 := fun i => col i.1
    let γ' : {i // i ≠ j} → SimpleClosedCurve (𝓡 2) F := fun i => γ i.1
    let τ : Option (Option {i // i ≠ j}) ≃ Option J :=
      (Equiv.swap none (some none)).trans (Equiv.optionCongr σ)
    have hcσ : ∀ i, col (σ i) = i.elim c col' := fun i => by
      rcases i with _ | i <;> simp [σ, col', hj]
    have hγσ : ∀ i, γ (σ i) = i.elim (γ j) γ' := fun i => by
      rcases i with _ | i <;> simp [σ, γ']
    have hcτ : ∀ i, (τ i).elim c col = i.elim c fun i => i.elim c col' := fun i => by
      rcases i with _ | _ | i <;> simp [τ, σ, col', hj, Equiv.swap_apply_def]
    have hγτ : ∀ i, (τ i).elim T γ = i.elim (γ j) fun i => i.elim T γ' := fun i => by
      rcases i with _ | _ | i <;> simp [τ, σ, γ', Equiv.swap_apply_def]
    have hl' : IsLooseSystem col' γ' :=
      hl.comp Subtype.val_injective (fun _ => rfl) (fun _ => rfl)
    have hlj : IsLooseSystem (fun i : Option {i // i ≠ j} => i.elim c col')
        (fun i => i.elim (γ j) γ') := hl.comp σ.injective hcσ fun i => (hγσ i).symm
    have hlT' : IsLooseSystem (fun i : Option {i // i ≠ j} => i.elim c col')
        (fun i => i.elim T γ') :=
      hlT.comp (e := Option.map Subtype.val) (Option.map_injective Subtype.val_injective)
        (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
    have hlTj : IsLooseSystem
        (fun i : Option (Option {i // i ≠ j}) => i.elim c fun i => i.elim c col')
        (fun i => i.elim (γ j) fun i => i.elim T γ') :=
      hlT.comp τ.injective hcτ fun i => (hγτ i).symm
    -- fewer curves meet the inner disc, or the outer one without this curve
    set S := {i | col i = c ∧ ((γ i).range ∩ D '' closedBall 0 1).Nonempty}
    have hJN : ∀ s : Set {i // i ≠ j}, (∀ q ∈ s, q.1 ∈ S) → s.ncard < N := fun s hs => by
      rw [← hN, ← ncard_image_of_injective s Subtype.val_injective]
      refine ncard_lt_ncard ⟨image_subset_iff.2 hs, fun h' => ?_⟩ (toFinite _)
      obtain ⟨q, -, hq⟩ := h' (show j ∈ S from ⟨hj, y, hyj, hyD⟩)
      exact q.2 hq
    have hGS : ∀ q : {i // i ≠ j}, col q.1 = c →
        ((γ q.1).range ∩ G '' closedBall 0 1).Nonempty → q.1 ∈ S :=
      fun q hq ⟨w, hw, hwG⟩ => ⟨hq, w, hw, image_mono ball_subset_closedBall (hGD hwG)⟩
    obtain ⟨z₀, hz₀⟩ := hl'.exists_hasLooseValue P Q R' ΛA ΛB ΛC o
    -- the system is that without the curve, and the curve
    have hza : z = colourFactor ΛA ΛB ΛC c * z₀ := h.unique hb hl
      ((ih _ (hJN _ fun q hq => hGS q hq.1 hq.2) _ col' γ' (γ j) z₀ G hG hGj rfl hl' hlj
        hz₀).comp_equiv σ hcσ hγσ)
    have h₁ := ih _ (hJN _ fun q hq => hq) _ col' γ' T z₀ D hD hDc rfl hl' hlT' hz₀
    have hcount : {i : Option {i // i ≠ j} | i.elim c col' = c ∧
        (((i.elim T γ') : SimpleClosedCurve (𝓡 2) F).range ∩
          G '' closedBall 0 1).Nonempty}.ncard < N := by
      refine lt_of_le_of_lt (le_of_eq ?_) (hJN {q | col' q = c ∧
        ((γ' q).range ∩ G '' closedBall 0 1).Nonempty} fun q hq => hGS q hq.1 hq.2)
      rw [← ncard_image_of_injective {q | col' q = c ∧
        ((γ' q).range ∩ G '' closedBall 0 1).Nonempty} (Option.some_injective _)]
      congr 1
      ext q
      cases q with
      | none => simp [disjoint_iff_inter_eq_empty.1 hGT]
      | some q => simp
    have h₂ := ih _ hcount _ _ _ (γ j) _ G hG hGj rfl hlT' hlTj h₁
    rw [← hza] at h₂
    exact h₂.comp_equiv τ hcτ hγτ

/-- A curve off the curves of its colour, when these are a maximal cut system, multiplies the
value by the factor. -/
theorem HasLooseValue.snoc_cutVertex {g : ℕ} (hb : IsBracketInput P Q R' ΛA ΛB ΛC)
    (h : HasLooseValue P Q R' ΛA ΛB ΛC o col γ z) (hl : IsLooseSystem col γ)
    (hlT : IsLooseSystem (fun i : Option I => i.elim c col) (fun i => i.elim T γ))
    (x : CutVertex g F) {ι : Fin g → I} (hι : ∀ a, col (ι a) = c)
    (hsurj : ∀ i, col i = c → i ∈ Set.range ι) (hx : ∀ a, (γ (ι a)).range = (x.curve a).range) :
    HasLooseValue P Q R' ΛA ΛB ΛC o (fun i : Option I => i.elim c col) (fun i => i.elim T γ)
      (colourFactor ΛA ΛB ΛC c * z) := by
  by_cases hcd : T.BoundsDisc
  · exact h.snoc_boundsDisc hb hl hlT hcd
  have hxT : ∀ a, Disjoint (x.curve a).range T.range := fun a =>
    hx a ▸ hlT.disjoint (some (ι a)) none (hι a) (by simp)
  obtain ⟨p, hp⟩ : ((⋃ a, (x.curve a).range)ᶜ \ T.range).Nonempty :=
    nonempty_iff_ne_empty.2 fun he => x.maximal T hxT (he ▸ isPreconnected_empty)
  obtain ⟨n, idx, hchart⟩ := x.exists_sideChart o hxT hcd hp
  have hR := rowRadius_pos n
  obtain ⟨f, hfl, hfi, hfo, hfout, hfouti, hfin⟩ := hchart (rowHole n) (rowRadius n)
    (2 * rowRadius n) hR (by linarith) rowHole_separated.1 rowHole_separated.2
  refine h.snoc_holedDisc hb hl hlT (idx := ι ∘ idx) (fun i => hι _) hfl hfi (fun y hy => ?_)
    hfout hfouti (fun i => by rw [(hfin i).1, comp_apply, hx]) (fun i => (hfin i).2)
  have hm := connectedComponentIn_subset _ _ (hfo (mem_image_of_mem f hy))
  refine ⟨fun i hi hy' => ?_, hm.2⟩
  obtain ⟨a, rfl⟩ := hsurj i hi
  exact hm.1 (mem_iUnion.2 ⟨a, hx a ▸ hy'⟩)

end HandleCalculus

end
