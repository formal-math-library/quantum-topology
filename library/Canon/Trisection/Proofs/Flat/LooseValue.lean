/-
The value of the system of the surface of handles seen from above.
-/
import Canon.Trisection.Proofs.Flat.Times
import Canon.Trisection.Proofs.Loose.Value

/-!
# The value of the three colours

The crossings of the system of meridians, rims and parallels and curves seen from above are named
by the crossings of the code in handle form read from them, with the same signs and in the same
orders.  So the value of the system is that of the code.

## Main results

* `HandleCalculus.Flat.hasLooseValue_systemCurve`: the value of the system.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

variable {p q g : ℕ}

/-- The meeting of a crossing of the third colour. -/
def crossingMeet (F : HandleForm p q g) : F.CrossB ⊕ F.CrossA → F.Meet :=
  Sum.elim (Sum.elim (fun b => .inl (.inr b)) .inr) (Sum.elim (fun a => .inl (.inl a)) .inr)

theorem mem_codeMeet_iff (F : HandleForm p q g) (m : F.Meet) (y : F.CrossB ⊕ F.CrossA) :
    y ∈ F.codeMeet m ↔ crossingMeet F y = m := by
  rcases m with (a | b) | v
  · simp only [HandleForm.codeMeet, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · rcases y with (b' | v') | (a' | v') <;> intro h <;> cases h; rfl
  · simp only [HandleForm.codeMeet, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · rcases y with (b' | v') | (a' | v') <;> intro h <;> cases h; rfl
  · have hy : y ∈ F.codeMeet (.inr v) ↔ y = .inl (.inr v) ∨ y = .inr (.inr v) := by
      simp only [HandleForm.codeMeet]
      split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact or_comm
    rw [hy]
    constructor
    · rintro (rfl | rfl) <;> rfl
    · rcases y with (b' | v') | (a' | v') <;> intro h <;> cases h
      exacts [.inl rfl, .inr rfl]

/-- A family of equivalences for the three colours, numbering the curves. -/
def systemNumbering (p q g : ℕ) :
    ∀ c, Fin (![p + q, p + q, g] c) ≃ {i // systemColour p q g i = c} :=
  Fin.cons
    ⟨fun i => ⟨.inl (.inl i), rfl⟩, fun i => match i with
      | ⟨.inl (.inl i), _⟩ => i
      | ⟨.inl (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 0 by decide)
      | ⟨.inr _, h⟩ => absurd h (show (2 : Fin 3) ≠ 0 by decide),
      fun _ => rfl, fun i => match i with
      | ⟨.inl (.inl _), _⟩ => rfl
      | ⟨.inl (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 0 by decide)
      | ⟨.inr _, h⟩ => absurd h (show (2 : Fin 3) ≠ 0 by decide)⟩
    (Fin.cons
      ⟨fun i => ⟨.inl (.inr i), rfl⟩, fun i => match i with
        | ⟨.inl (.inr i), _⟩ => i
        | ⟨.inl (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 1 by decide)
        | ⟨.inr _, h⟩ => absurd h (show (2 : Fin 3) ≠ 1 by decide),
        fun _ => rfl, fun i => match i with
        | ⟨.inl (.inr _), _⟩ => rfl
        | ⟨.inl (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 1 by decide)
        | ⟨.inr _, h⟩ => absurd h (show (2 : Fin 3) ≠ 1 by decide)⟩
      (Fin.cons
        ⟨fun i => ⟨.inr i, rfl⟩, fun i => match i with
          | ⟨.inr i, _⟩ => i
          | ⟨.inl (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 2 by decide)
          | ⟨.inl (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 2 by decide),
          fun _ => rfl, fun i => match i with
          | ⟨.inr _, _⟩ => rfl
          | ⟨.inl (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 2 by decide)
          | ⟨.inl (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 2 by decide)⟩
        finZeroElim))

universe u

variable {k : Type u} {A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {n : ℕ} {w : BraidWord (n + 1)} {σ : Fin (p + q) → Fin (codeWord w).length}
  {hσ : Injective σ} {γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet}
  {hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range} {F : HandleForm p q g}
  {place : F.Meet → Fin g × ℝ} {δ η : ℝ} {shift : (Σ i, Fin (F.r i)) → ℝ}
  {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}

/-- The system of the colours has the value of the code read from it. -/
theorem hasLooseValue_systemCurve (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C)
    (hR : IsPlumbedReading (charts w σ hσ) (curvesLink γ hγ) F place)
    (hvis : ∀ j, (γ j).range ⊆ visibleSet w) (hS : IsShift hσ γ F place δ η shift)
    (hA : ∀ i j, ((handledSphere w).meridian (σ i)).IsTransverse (γ j))
    (hB : ∀ i j, ((handledSphere w).rim (σ i)).IsTransverse (γ j))
    (C₀ : (surfaceFunction w).LevelCollar)
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C₀.toFun) :
    HasLooseValue P Q R ΛA ΛB ΛC (-o) (systemColour p q g) (systemCurve w σ hS.abs_le γ)
      (F.code.value P Q R ΛA ΛB ΛC) := by
  classical
  set col := systemColour p q g
  set S := systemCurve w σ hS.abs_le γ
  set Pl := charts w σ hσ
  have hv := isVisible_curve (w := w) hvis
  have hl : IsLooseSystem col S := isLooseSystem_systemCurve hvis hS hA hB hγ
  let κ : F.Meet → Fin g := fun x => (place x).1
  let τ : F.Meet → ℝ := fun x => (place x).2
  -- the times on the other two colours
  choose tA htAI htA htAy using fun x : F.CrossA =>
    show ∃ t ∈ Ioo (0 : ℝ) 1, (handledSphere w).meridian
        (σ (Sum.elim (fun a => dualHandle a.1) (fun v => dottedHandle v.1) x)) t =
        γ (κ (crossingMeet F (.inr x))) (τ (crossingMeet F (.inr x))) ∧
        parallelLevel 0 t < 3 / 8 from
    exists_meridian_time (hσ := hσ) (hv _ _) (by
      rcases x with a | v
      exacts [hR.mem_alpha a, hR.mem_dotted v])
  choose tD htDI htD using fun b : Σ i, Fin (F.m i) =>
    exists_revRim_time (hσ := hσ) (hv _ _) (hR.mem_beta b)
  choose tW htWI htW htWy using shift_mem_range hvis hS
  -- the marking
  let pos : F.CrossB ⊕ F.CrossA → ℝ :=
    Sum.elim (Sum.elim (fun b => τ (.inl (.inr b))) shift) fun x => τ (crossingMeet F (.inr x))
  let pt : Fin p ⊕ (F.CrossB ⊕ F.CrossA) → (surfaceFunction w).ZeroSet :=
    Sum.elim (fun i => (handledSphere w).meridian (σ (dualHandle i)) 0)
      fun y => γ (κ (crossingMeet F y)) (pos y)
  let miss : Fin p ⊕ (F.CrossB ⊕ F.CrossA) → Fin 3 :=
    Sum.elim (fun _ => 2) (Sum.elim (fun _ => 0) fun _ => 1)
  let crv : Fin p ⊕ (F.CrossB ⊕ F.CrossA) → Fin 3 → (Fin (p + q) ⊕ Fin (p + q)) ⊕ Fin g :=
    fun x c => match x with
    | .inl i => if c = 0 then .inl (.inl (dualHandle i)) else .inl (.inr (dualHandle i))
    | .inr (.inl y) => if c = 2 then .inr (κ (crossingMeet F (.inl y))) else
        .inl (.inr (Sum.elim (fun b => dualHandle b.1) (fun v => dottedHandle v.1) y))
    | .inr (.inr y) => if c = 2 then .inr (κ (crossingMeet F (.inr y))) else
        .inl (.inl (Sum.elim (fun a => dualHandle a.1) (fun v => dottedHandle v.1) y))
  let time : Fin p ⊕ (F.CrossB ⊕ F.CrossA) → Fin 3 → ℝ := fun x c => match x with
    | .inl _ => 0
    | .inr (.inl y) => if c = 2 then pos (.inl y) else Sum.elim tD tW y
    | .inr (.inr y) => if c = 2 then pos (.inr y) else tA y
  let sgn : Fin p ⊕ (F.CrossB ⊕ F.CrossA) → ℤˣ := Sum.elim (fun _ => 1)
    (Sum.elim (Sum.elim F.signB fun v => -F.signW v) (Sum.elim F.signA F.signW))
  have hcol : ∀ x c, c ≠ miss x → col (crv x c) = c := by
    rintro (i | (y | y)) c hc <;> fin_cases c <;>
      simp [miss, crv, col, systemColour] at hc ⊢
  have hat : ∀ x c, c ≠ miss x → S (crv x c) (time x c) = pt x := by
    have hrim : ∀ i, revRim w (σ (dualHandle i)) 0 =
        (handledSphere w).meridian (σ (dualHandle i)) 0 := fun i => by
      refine RegularFunction.isEmbedding_incl.injective ?_
      rw [revRim_apply, sub_zero]
      show handlePoint w _ (rimDisc _) = handlePoint w _ (meridianDisc _)
      congr 1
      simp only [rimDisc, meridianDisc, unitLoop_re, unitLoop_im,
        show (2 : ℝ) * Real.pi * (3 / 4) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
        Real.cos_add]
      norm_num
    intro x c hc
    rcases x with i | ((b | v) | (a | v)) <;> fin_cases c
    · show (handledSphere w).meridian (σ (dualHandle i)) 0 = _
      rfl
    · show secondCurve w σ hS.abs_le (dualHandle i) 0 = _
      rw [secondCurve_dual]
      exact hrim i
    · exact absurd rfl hc
    · exact absurd rfl hc
    · show secondCurve w σ hS.abs_le (dualHandle b.1) (tD b) = _
      rw [secondCurve_dual]
      exact htD b
    · rfl
    · exact absurd rfl hc
    · show secondCurve w σ hS.abs_le (dottedHandle v.1) (tW v) = _
      rw [secondCurve_dotted]
      exact htW v
    · rfl
    · exact htA (.inl a)
    · exact absurd rfl hc
    · rfl
    · exact htA (.inr v)
    · exact absurd rfl hc
    · rfl
  -- different crossings are different points
  have hκ : ∀ y, κ (crossingMeet F y) = (place (crossingMeet F y)).1 := fun _ => rfl
  have hnear : ∀ y, |pos y - τ (crossingMeet F y)| < η := by
    rintro ((b | v) | (a | v))
    · simpa [pos, crossingMeet] using hS.eta_pos
    · exact hS.near v
    · simpa [pos, crossingMeet] using hS.eta_pos
    · simpa [pos, crossingMeet] using hS.eta_pos
  have hwin : ∀ y, pos y ∈ Ico (-η) (-η + 1) := fun y => by
    have h1 := abs_lt.1 (hnear y)
    have h2 := hR.place_mem (crossingMeet F y)
    have h3 := hS.lt_one (crossingMeet F y)
    simp only [τ] at h1
    exact ⟨by linarith [h2.1], by linarith [hS.eta_pos]⟩
  have hsame : ∀ y y', γ (κ (crossingMeet F y)) (pos y) = γ (κ (crossingMeet F y')) (pos y') →
      crossingMeet F y = crossingMeet F y' ∧ pos y = pos y' := fun y y' e => by
    obtain ⟨hj, z, hz⟩ := (curvesLink γ hγ).eq_imp _ _ _ _ (congrArg incl e)
    have h1 : z < 1 := by exact_mod_cast
      (show (z : ℝ) < 1 by linarith [(hwin y).1, (hwin y').2])
    have h2 : -1 < z := by exact_mod_cast
      (show (-1 : ℝ) < z by linarith [(hwin y).2, (hwin y').1])
    obtain rfl : z = 0 := by omega
    rw [Int.cast_zero, add_zero] at hz
    refine ⟨by_contra fun hne => ?_, hz.symm⟩
    have h3 := abs_lt.1 (hnear y)
    have h4 := abs_lt.1 (hnear y')
    rw [hz] at h4
    rcases lt_abs.1 (hS.gap _ _ hj hne) with h | h <;> simp only [τ] at h3 h4 <;> linarith
  have hshift : ∀ v, shift v ≠ τ (.inr v) := fun v e => by
    have h := (hS.mem v).2.2
    rw [e] at h
    have h0 : (Pl.coord (dottedHandle v.1) (incl (γ (κ (.inr v)) (τ (.inr v))))).2 = 0 :=
      (hR.mem_dotted v).2.1
    linarith [h0 ▸ h, hS.pos]
  have hinj : Injective pt := by
    have hoff : ∀ i y, pt (.inl i) ≠ pt (.inr y) := fun i y e => by
      refine notMem_of_mem_meridian (σ := σ) (i := dualHandle i)
        (j := κ (crossingMeet F y)) hvis ⟨0, e⟩ ⟨pos y, rfl⟩ (dualHandle i) hσ ?_
      rw [← range_revRim, ← secondCurve_dual (hδ := hS.abs_le)]
      exact ⟨_, (hat (.inl i) 1 (show (1 : Fin 3) ≠ 2 by decide)).trans e⟩
    rintro (i | y) (i' | y') e
    · refine congrArg _ (by_contra fun hne => ?_)
      exact disjoint_left.1 ((handledSphere w).disjoint_of_ne
        (hσ.ne ((Fin.castAdd_injective p q).ne hne)) ((handledSphere w).incl_meridian_mem _)
        ((handledSphere w).incl_meridian_mem _)) ⟨0, rfl⟩ ⟨0, e.symm⟩
    · exact absurd e (hoff i y')
    · exact absurd e.symm (hoff i' y)
    · obtain ⟨hm, hp⟩ := hsame y y' e
      rcases y with (b | v) | (a | v) <;> rcases y' with (b' | v') | (a' | v') <;>
        simp [crossingMeet] at hm ⊢ <;>
        first
          | exact hm
          | (subst hm
             exact absurd hp (hshift _))
          | (subst hm
             exact absurd hp.symm (hshift _))
  let M : Marking col (Fin p ⊕ (F.CrossB ⊕ F.CrossA)) := ⟨miss, crv, time, sgn, hcol,
    fun x y c hx hy hxy he => hinj ((hat x c hx).symm.trans (by rw [hxy, he]; exact hat y c hy))⟩
  have happ : ∀ x i, M.On x i → S i (M.pos x i) = pt x := fun x i hx => by
    have := hat x (col i) hx.1
    rwa [show crv x (col i) = i from hx.2] at this
  have hbound : ∀ x i, M.On x i →
      M.pos x i ∈ Ico (if col i = 2 then -η else 0) ((if col i = 2 then -η else 0) + 1) := by
    intro x i hx
    obtain ⟨hc, he⟩ := hx
    show time x (col i) ∈ _
    revert hc
    generalize col i = c
    intro hc
    rcases x with j | ((b | v) | y) <;> fin_cases c
    · exact ⟨le_rfl, lt_add_one _⟩
    · exact ⟨le_rfl, lt_add_one _⟩
    · exact absurd rfl hc
    · exact absurd rfl hc
    · show tD b ∈ Ico (0 : ℝ) (0 + 1)
      exact ⟨by linarith [(htDI b).1], by linarith [(htDI b).2]⟩
    · exact hwin (.inl (.inl b))
    · exact absurd rfl hc
    · exact ⟨(htWI v).1.le, (htWI v).2.trans_le (zero_add (1 : ℝ)).ge⟩
    · exact hwin (.inl (.inr v))
    · exact ⟨(htAI y).1.le, (htAI y).2.trans_le (zero_add (1 : ℝ)).ge⟩
    · exact absurd rfl hc
    · exact hwin (.inr y)
  have hmv : ∀ k t, ((handledSphere w).meridian k).velocity t =
      (parallel w k (abs_lt_half abs_zero_le)).velocity t := fun k t =>
    congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f t (1 : ℝ)) (meridian_eq_parallel_zero k)
  have hM : IsMarkingOf (-o) S M pt := by
    refine ⟨hinj, happ, fun x i hi => ?_, fun i i' z hc hi hi' => ?_, fun i x y hx hy => ?_,
      fun x => ?_⟩
    · have hc : col i ≠ miss x := fun h => by
        obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (miss x)
        refine hl.noTriple (crv x (miss x + 1)) (crv x (miss x + 2)) i ?_ ?_ ?_ (pt x)
          ⟨_, hat x _ ne1⟩ ⟨_, hat x _ ne2⟩ hi
        · rw [hcol x _ ne1, hcol x _ ne2]; exact ne12
        · rw [hcol x _ ne2, h]; exact ne2
        · rw [hcol x _ ne1, h]; exact ne1.symm
      exact ⟨hc, hl.eq_of_mem (hcol x _ hc) ⟨_, hat x _ hc⟩ hi⟩
    · rcases crossing_cases hR hvis hS hc hi hi' with ⟨j, rfl⟩ | ⟨x, rfl⟩ | ⟨v, rfl⟩
      · exact ⟨.inl j, rfl⟩
      · rcases x with (a | b) | v
        exacts [⟨.inr (.inr (.inl a)), rfl⟩, ⟨.inr (.inl (.inl b)), rfl⟩,
          ⟨.inr (.inr (.inr v)), rfl⟩]
      · exact ⟨.inr (.inl (.inr v)), rfl⟩
    · have h1 := hbound x i hx
      have h2 := hbound y i hy
      exact abs_sub_lt_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
    · rcases x with i | ((b | v) | (a | v))
      · refine iff_of_true rfl ?_
        show IsPositivePair (-o) _ (((handledSphere w).meridian _).velocity 0)
          ((secondCurve w σ hS.abs_le (dualHandle i)).velocity 0)
        rw [secondCurve_dual]
        exact isPositivePair_meridian_revRim C₀ ho _ hσ
      · show F.signB b = 1 ↔ IsPositivePair (-o) (γ _ (τ (.inl (.inr b))))
          ((secondCurve w σ hS.abs_le (dualHandle b.1)).velocity (tD b)) ((γ _).velocity _)
        rw [secondCurve_dual]
        exact (hR.signB_eq_one b).trans (isPositivePair_revRim_iff C₀ ho (htDI b) (htD b)
          (hv _ _) (mem_over_two (hR.mem_beta b).1)).symm
      · show -F.signW v = 1 ↔ IsPositivePair (-o) (γ (place (.inr v)).1 (shift v))
          ((secondCurve w σ hS.abs_le (dottedHandle v.1)).velocity (tW v))
          ((γ (place (.inr v)).1).velocity (shift v))
        rw [secondCurve_dotted, (isPositivePair_parallel_iff C₀ ho hS.abs_le (htWI v) (htWy v)
          (htW v) (hv _ _) (mem_over_two (hS.mem v).1)).2, neg_eq_iff_eq_neg]
        constructor
        · intro h
          exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (((hS.sign_iff v).1 h').symm.trans h)
            (by decide)) (hS.deriv_ne v)
        · intro h
          exact (Int.units_eq_one_or _).resolve_left fun h' =>
            lt_asymm h ((hS.sign_iff v).2 h')
      · show F.signA a = 1 ↔ IsPositivePair (-o) (γ (place (.inl (.inl a))).1 (τ (.inl (.inl a))))
          ((γ (place (.inl (.inl a))).1).velocity (τ (.inl (.inl a))))
          (((handledSphere w).meridian (σ (dualHandle a.1))).velocity (tA (.inl a)))
        rw [hmv]
        exact (hR.signA_eq_one a).trans (isPositivePair_parallel_iff C₀ ho abs_zero_le
          (htAI (.inl a)) (htAy (.inl a))
          (by rw [← meridian_eq_parallel_zero]; exact htA (.inl a)) (hv _ _)
          (mem_over_two (hR.mem_alpha a).1)).1.symm
      · show F.signW v = 1 ↔ IsPositivePair (-o) (γ (place (.inr v)).1 (τ (.inr v)))
          ((γ (place (.inr v)).1).velocity (τ (.inr v)))
          (((handledSphere w).meridian (σ (dottedHandle v.1))).velocity (tA (.inr v)))
        rw [hmv]
        exact (hR.signW_eq_one v).trans (isPositivePair_parallel_iff C₀ ho abs_zero_le
          (htAI (.inr v)) (htAy (.inr v))
          (by rw [← meridian_eq_parallel_zero]; exact htA (.inr v)) (hv _ _)
          (mem_over_two (hR.mem_dotted v).1)).1.symm
  -- the lists
  have hordA : ∀ (x x' : F.CrossA) (h : Fin (p + q)),
      Sum.elim (fun a => dualHandle a.1) (fun v => dottedHandle v.1) x = h →
      Sum.elim (fun a => dualHandle a.1) (fun v => dottedHandle v.1) x' = h →
      (Pl.coord h (incl (γ (κ (crossingMeet F (.inr x'))) (τ (crossingMeet F (.inr x')))))).1 <
      (Pl.coord h (incl (γ (κ (crossingMeet F (.inr x))) (τ (crossingMeet F (.inr x)))))).1 →
      tA x < tA x' := fun x x' h hx hx' hlt => by
    refine time_lt_of_coord_fst_lt (hσ := hσ) (i := h) abs_zero_le (htAI x) (htAI x') (htAy x)
      (htAy x') ?_
    rw [← meridian_eq_parallel_zero]
    have e := htA x
    have e' := htA x'
    rw [hx] at e
    rw [hx'] at e'
    rwa [e, e']
  refine ⟨_, inferInstance, M, pt, hM, ?_⟩
  rw [Marking.value_eq_toCode P Q R ΛA ΛB ΛC M (systemNumbering p q g)]
  refine TripleCode.value_equiv P Q R ΛA ΛB ΛC F.code _ (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _)
    ⟨fun i => ⟨.inl i, rfl⟩, fun x => match x with
      | ⟨.inl i, _⟩ => i
      | ⟨.inr (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 2 by decide)
      | ⟨.inr (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 2 by decide),
      fun _ => rfl, fun x => match x with
      | ⟨.inl _, _⟩ => rfl
      | ⟨.inr (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 2 by decide)
      | ⟨.inr (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 2 by decide)⟩
    ⟨fun i => ⟨.inr (.inl i), rfl⟩, fun x => match x with
      | ⟨.inr (.inl i), _⟩ => i
      | ⟨.inl _, h⟩ => absurd h (show (2 : Fin 3) ≠ 0 by decide)
      | ⟨.inr (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 0 by decide),
      fun _ => rfl, fun x => match x with
      | ⟨.inr (.inl _), _⟩ => rfl
      | ⟨.inl _, h⟩ => absurd h (show (2 : Fin 3) ≠ 0 by decide)
      | ⟨.inr (.inr _), h⟩ => absurd h (show (1 : Fin 3) ≠ 0 by decide)⟩
    ⟨fun i => ⟨.inr (.inr i), rfl⟩, fun x => match x with
      | ⟨.inr (.inr i), _⟩ => i
      | ⟨.inl _, h⟩ => absurd h (show (2 : Fin 3) ≠ 1 by decide)
      | ⟨.inr (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 1 by decide),
      fun _ => rfl, fun x => match x with
      | ⟨.inr (.inr _), _⟩ => rfl
      | ⟨.inl _, h⟩ => absurd h (show (2 : Fin 3) ≠ 1 by decide)
      | ⟨.inr (.inl _), h⟩ => absurd h (show (0 : Fin 3) ≠ 1 by decide)⟩
    (fun i => ?_) (fun i => ?_) (fun j => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine List.map_injective_iff.2 (Marking.forget_injective (show (2 : Fin 3) ≠ 1 by decide)) ?_
    refine (Marking.map_forget_curveWord (M := M) (i := .inl (.inl i)) (by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 1 by decide)).trans (.symm ?_)
    induction i using Fin.addCases with
    | left i =>
      simp only [HandleForm.code, Fin.append_left, List.map_cons, List.map_ofFn]
      refine Marking.eq_curveList (List.pairwise_cons.2 ⟨fun x hx => ?_,
        List.pairwise_ofFn.2 fun l l' hll => ?_⟩) fun x => ?_
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
        exact (htAI (.inl ⟨i, l⟩)).1
      · exact hordA (.inl ⟨i, l⟩) (.inl ⟨i, l'⟩) _ rfl rfl (hR.alpha_lt i hll)
      · rcases x with j | ((b | v) | (a | v)) <;>
          simp [M, Marking.On, crv, miss, col, systemColour, Marking.forget]
        all_goals first
          | exact eq_comm
          | (constructor
             · rintro ⟨l, rfl⟩; rfl
             · rintro rfl; exact ⟨a.2, rfl⟩)
          | (intro h; exact absurd (congrArg Fin.val h) (by simp; omega))
    | right i =>
      simp only [HandleForm.code, Fin.append_right, List.map_ofFn]
      refine Marking.eq_curveList (List.pairwise_ofFn.2 fun l l' hll => ?_) fun x => ?_
      · exact hordA (.inr ⟨i, l⟩) (.inr ⟨i, l'⟩) _ rfl rfl (hR.dotted_lt i hll)
      · rcases x with j | ((b | v) | (a | v)) <;>
          simp [M, Marking.On, crv, miss, col, systemColour, Marking.forget]
        all_goals first
          | (constructor
             · rintro ⟨l, rfl⟩; rfl
             · rintro rfl; exact ⟨v.2, rfl⟩)
          | (intro h; exact absurd (congrArg Fin.val h) (by simp; omega))
  · refine List.map_injective_iff.2 (Marking.forget_injective (show (2 : Fin 3) ≠ 0 by decide)) ?_
    refine (Marking.map_forget_curveWord (M := M) (i := .inl (.inr i)) (by decide)
      (show (1 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 0 by decide)).trans (.symm ?_)
    induction i using Fin.addCases with
    | left i =>
      simp only [HandleForm.code, Fin.append_left, List.map_cons, List.map_ofFn]
      refine Marking.eq_curveList (List.pairwise_cons.2 ⟨fun x hx => ?_,
        List.pairwise_ofFn.2 fun l l' hll => ?_⟩) fun x => ?_
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
        show (0 : ℝ) < tD ⟨i, l⟩
        linarith [(htDI ⟨i, l⟩).1]
      · show tD ⟨i, l⟩ < tD ⟨i, l'⟩
        refine time_lt_of_coord_snd_lt (hσ := hσ) (i := dualHandle i) (htDI ⟨i, l⟩)
          (htDI ⟨i, l'⟩) ?_
        rw [htD ⟨i, l⟩, htD ⟨i, l'⟩]
        exact hR.beta_lt i hll
      · rcases x with j | ((b | v) | (a | v)) <;>
          simp [M, Marking.On, crv, miss, col, systemColour, Marking.forget]
        all_goals first
          | exact eq_comm
          | (constructor
             · rintro ⟨l, rfl⟩; rfl
             · rintro rfl; exact ⟨b.2, rfl⟩)
          | (intro h; exact absurd (congrArg Fin.val h) (by simp; omega))
    | right i =>
      simp only [HandleForm.code, Fin.append_right, List.map_ofFn]
      refine Marking.eq_curveList (List.pairwise_ofFn.2 fun l l' hll => ?_) fun x => ?_
      · show tW ⟨i, l⟩ < tW ⟨i, l'⟩
        refine time_lt_of_coord_fst_lt (hσ := hσ) (i := dottedHandle i) hS.abs_le (htWI ⟨i, l⟩)
          (htWI ⟨i, l'⟩) (htWy ⟨i, l⟩) (htWy ⟨i, l'⟩) ?_
        rw [htW ⟨i, l⟩, htW ⟨i, l'⟩]
        exact hS.anti i hll
      · rcases x with j | ((b | v) | (a | v)) <;>
          simp [M, Marking.On, crv, miss, col, systemColour, Marking.forget]
        all_goals first
          | (constructor
             · rintro ⟨l, rfl⟩; rfl
             · rintro rfl; exact ⟨v.2, rfl⟩)
          | (intro h; exact absurd (congrArg Fin.val h) (by simp; omega))
  · refine List.map_injective_iff.2 (Marking.forget_injective (show (0 : Fin 3) ≠ 1 by decide)) ?_
    refine (Marking.map_forget_curveWord (M := M) (i := .inr j) (by decide)
      (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)).trans (.symm ?_)
    have hlist : List.map (Sum.inr : F.CrossB ⊕ F.CrossA → Fin p ⊕ (F.CrossB ⊕ F.CrossA))
        (F.code.curveC j) = M.curveList (.inr j) := by
      refine Marking.eq_curveList (List.pairwise_map.2 (List.pairwise_flatMap.2
        ⟨fun m _ => ?_, (hR.meets_sorted j).imp_of_mem fun {m m'} hm hm' hlt y hy y' hy' => ?_⟩))
        fun x => ?_
      · have hp : ∀ y, M.pos (.inr y) (.inr j) = pos y := by rintro (y | y) <;> rfl
        simp only [hp]
        rcases m with (a | b) | v
        · simp [HandleForm.codeMeet]
        · simp [HandleForm.codeMeet]
        · by_cases hb : F.alphaBefore v = true <;>
            simp only [HandleForm.codeMeet, hb, if_true, Bool.false_eq_true, if_false,
              List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
              List.Pairwise.nil, and_true, false_imp_iff, implies_true]
          · show τ (.inr v) < shift v
            refine (hS.after_iff v).2 ?_
            simpa [HandleForm.alphaBefore, hR.alphaFirst_eq] using hb
          · show shift v < τ (.inr v)
            refine lt_of_le_of_ne (not_lt.1 fun h => hb ?_) (hshift v)
            simp [HandleForm.alphaBefore, hR.alphaFirst_eq, (hS.after_iff v).1 h]
      · have hp : ∀ y, M.pos (.inr y) (.inr j) = pos y := by rintro (y | y) <;> rfl
        rw [hp, hp]
        have h1 := abs_lt.1 (hnear y)
        have h2 := abs_lt.1 (hnear y')
        rw [(mem_codeMeet_iff F m y).1 hy] at h1
        rw [(mem_codeMeet_iff F m' y').1 hy'] at h2
        have h3 := hS.gap m m' (((hR.mem_meets j m).1 hm).trans ((hR.mem_meets j m').1 hm').symm)
          (fun e => hlt.ne (by rw [e]))
        simp only [τ] at h1 h2
        rw [abs_of_neg (sub_neg.2 hlt)] at h3
        linarith
      · rcases x with i | y
        · simp [M, Marking.On, crv, miss, col, systemColour]
        · rw [List.mem_map_of_injective Sum.inr_injective,
            show F.code.curveC j = (F.meets j).flatMap F.codeMeet from rfl, List.mem_flatMap]
          simp only [mem_codeMeet_iff, exists_eq_right']
          refine (hR.mem_meets j _).trans ?_
          rcases y with y | y <;> simp [M, Marking.On, crv, miss, col, systemColour, κ] <;> rfl
    rw [List.map_map]
    exact (List.map_congr_left fun s _ => by cases s <;> rfl).trans hlist

end HandleCalculus.Flat

end
