import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Window

/-!
# Resolving the two crossings of the axes of a pillowcase

The product of the two axes of a pillowcase is isotopic to a link that is the model crossing in the
cubes over the vertices `(0, 0)` and `(2π, 0)`. Resolving both gives four links at the middle height,
each made of the grid away from its vertices and one smoothing at each of the two vertices.
-/

noncomputable section

open Real Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- The plane points of the grid of multiples of `2π`. -/
def IsGridPoint (v : ℝ × ℝ) : Prop :=
  (∃ n : ℤ, v.2 = n * (2 * π)) ∨ ∃ m : ℤ, v.1 = m * (2 * π)

/-- The plane points in the windows at the vertices of the grid. -/
def IsNearVertex (v : ℝ × ℝ) : Prop :=
  ∃ m n : ℤ, |v.1 - m * (2 * π)| < 1 / 4 ∧ |v.2 - n * (2 * π)| < 1 / 4

lemma PillowRel.symm {v w : ℝ × ℝ} (h : PillowRel v w) : PillowRel w v := by
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · exact ⟨-m, -n, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨m, n, .inr ⟨by linarith, by linarith⟩⟩

lemma IsNearVertex.of_rel {v w : ℝ × ℝ} (hw : IsNearVertex w) (h : PillowRel v w) :
    IsNearVertex v := by
  obtain ⟨a, b, ha, hb⟩ := hw
  obtain ⟨m, n, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · refine ⟨a + 2 * m, b + 2 * n, ?_, ?_⟩
    · refine lt_of_eq_of_lt (congrArg abs ?_) ha; push_cast; linarith
    · refine lt_of_eq_of_lt (congrArg abs ?_) hb; push_cast; linarith
  · refine ⟨1 - a + 2 * m, 1 - b + 2 * n, ?_, ?_⟩
    · rw [abs_sub_comm] at ha; refine lt_of_eq_of_lt (congrArg abs ?_) ha; push_cast; linarith
    · rw [abs_sub_comm] at hb; refine lt_of_eq_of_lt (congrArg abs ?_) hb; push_cast; linarith

/-- Every vertex is, in the pillowcase, one of `(0, 0)` and `(2π, 0)`. -/
lemma exists_rel_vertex {v : ℝ × ℝ} (h : IsNearVertex v) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ ∃ x y : ℝ, |x| < 1 ∧ |y| < 1 ∧
      PillowRel v (k * (2 * π) + x * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + y * modelScale) := by
  obtain ⟨m, n, hm, hn⟩ := h
  obtain ⟨hm₁, hm₂⟩ := abs_lt.1 hm
  obtain ⟨hn₁, hn₂⟩ := abs_lt.1 hn
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
  · obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' m
    · refine ⟨0, .inl rfl, (v.1 - ((2 * i : ℤ) : ℝ) * (2 * π)) / modelScale,
        (v.2 - ((2 * j : ℤ) : ℝ) * (2 * π)) / modelScale, ?_, ?_, i, j, .inl ⟨?_, ?_⟩⟩ <;>
        simp only [modelScale, abs_lt] at * <;> push_cast at * <;>
        first | (constructor <;> linarith) | linarith
    · refine ⟨1, .inr rfl, (v.1 - ((2 * i + 1 : ℤ) : ℝ) * (2 * π)) / modelScale,
        (v.2 - ((2 * j : ℤ) : ℝ) * (2 * π)) / modelScale, ?_, ?_, i, j, .inl ⟨?_, ?_⟩⟩ <;>
        simp only [modelScale, abs_lt] at * <;> push_cast at * <;>
        first | (constructor <;> linarith) | linarith
  · obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' m
    · refine ⟨1, .inr rfl, -(v.1 - ((2 * i : ℤ) : ℝ) * (2 * π)) / modelScale,
        -(v.2 - ((2 * j + 1 : ℤ) : ℝ) * (2 * π)) / modelScale, ?_, ?_, i, j, .inr ⟨?_, ?_⟩⟩ <;>
        simp only [modelScale, abs_lt] at * <;> push_cast at * <;>
        first | (constructor <;> linarith) | linarith
    · refine ⟨0, .inl rfl, -(v.1 - ((2 * i + 1 : ℤ) : ℝ) * (2 * π)) / modelScale,
        -(v.2 - ((2 * j + 1 : ℤ) : ℝ) * (2 * π)) / modelScale, ?_, ?_, i, j, .inr ⟨?_, ?_⟩⟩ <;>
        simp only [modelScale, abs_lt] at * <;> push_cast at * <;>
        first | (constructor <;> linarith) | linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}

omit [TopologicalSpace F] in
lemma isNearVertex_of_mem_modelBox {k : ℤ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    IsNearVertex (k * (2 * π) + p 0 * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + p 1 * modelScale) := by
  have h₀ : |p 0| < 1 := hp 0
  have h₁ : |p 1| < 1 := hp 1
  refine ⟨k, 0, ?_, ?_⟩ <;> simp [modelScale, abs_mul] <;> linarith

namespace IsPillowMap

/-- The first axis as a curve. -/
abbrev axisCurve (hP : IsPillowMap o P) : SimpleClosedCurve I F :=
  hP.curve isPillowPath_axisLine

/-- The second axis as a curve. -/
abbrev crossCurve (hP : IsPillowMap o P) : SimpleClosedCurve I F :=
  hP.curve isPillowPath_crossLine

lemma axisCurve_apply (hP : IsPillowMap o P) (t : ℝ) : hP.axisCurve t = P (4 * π * t, 0) := by
  show P (linePath (0, 0) 1 0 t) = _
  simp [linePath, mul_comm]

lemma crossCurve_apply (hP : IsPillowMap o P) (t : ℝ) : hP.crossCurve t = P (0, 4 * π * t) := by
  show P (linePath (0, 0) 0 1 t) = _
  simp [linePath, mul_comm]

/-- The two heights of the family from the stack to the crossing model. -/
def stackHeight (u : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => (1 - u) * (3 / 4) + u * crossHeight (2 * t), fun _ => (1 - u) / 4 + u / 2]

/-- The two axes, the first above the second. -/
def axisPair (hP : IsPillowMap o P) : Fin 2 → SimpleClosedCurve I F :=
  ![hP.axisCurve, hP.crossCurve]

lemma crossHeight_double_mem (u t : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    stackHeight u i t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := crossHeight_mem (2 * t)
  fin_cases i <;> simp only [stackHeight, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> constructor <;> nlinarith [hu.1, hu.2]

/-- At the crossings the first axis stays above the second. -/
lemma stackHeight_lt (hP : IsPillowMap o P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : hP.axisCurve s = hP.crossCurve t) : stackHeight u 1 t < stackHeight u 0 s := by
  rw [axisCurve_apply, crossCurve_apply,
    hP.eq_iff _ (mem_pillowDomain_iff.2 fun m n e => by
      have e' : ((2 * n + 1 : ℤ) : ℝ) = 0 := by
        push_cast; exact (mul_eq_zero.1 e.2.symm).resolve_right Real.pi_ne_zero
      have : 2 * n + 1 = 0 := by exact_mod_cast e'
      omega) _ (mem_pillowDomain_iff.2 fun m n e => by
      have e' : ((2 * m + 1 : ℤ) : ℝ) = 0 := by
        push_cast; exact (mul_eq_zero.1 e.1.symm).resolve_right Real.pi_ne_zero
      have : 2 * m + 1 = 0 := by exact_mod_cast e'
      omega)] at h
  have hbump : ∃ j : ℤ, 2 * π * (2 * s) = 0 + (j : ℝ) * (2 * π) := by
    obtain ⟨m, n, ⟨h₁, -⟩ | ⟨h₁, -⟩⟩ := h
    · exact ⟨2 * m, by push_cast; linarith⟩
    · exact ⟨1 + 2 * m, by push_cast; linarith⟩
  obtain ⟨j, hj⟩ := hbump
  have hpos : (1 : ℝ) / 2 < crossHeight (2 * s) := by
    rw [crossHeight, hj, (periodic_periodicBump Real.two_pi_pos).int_mul j 0]
    linarith [periodicBump_zero Real.two_pi_pos]
  simp only [stackHeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1; linarith
  · nlinarith [mul_nonneg hu.1 (sub_pos.2 hpos).le]

lemma contDiff_stackHeight (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stackHeight p.1 i p.2 := by
  fin_cases i
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (contDiff_crossHeight.comp (contDiff_const.mul contDiff_snd)))
  · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)

lemma stackHeight_periodic (u : ℝ) (i : Fin 2) : Periodic (stackHeight u i) 1 := fun t => by
  fin_cases i
  · show _ * _ + u * crossHeight (2 * (t + 1)) = _
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, crossHeight_periodic, crossHeight_periodic]
    rfl
  · rfl

/-- The member of the family from the stack to the crossing model. -/
def stackBand (hP : IsPillowMap o P) (u : ℝ) (i : Fin 2) (t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (hP.axisPair i).verticalBand (toHeight (stackHeight u i t)) ((1 - u) / 2 + u / 8) t

theorem isFramedLinkBand_stackBand (hP : IsPillowMap o P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsFramedLinkBand (hP.stackBand u) := by
  have hmem := fun i t => crossHeight_double_mem u t hu i
  have hw : (0 : ℝ) < (1 - u) / 2 + u / 8 := by linarith [hu.1, hu.2]
  have one : ∀ i, IsFramedLinkBand fun (_ : Fin 1) t => hP.stackBand u i t := fun i => by
    have h := isFramedLinkBand_graphLift (fun _ : Fin 1 => hP.axisPair i)
      (fun a b hab => absurd (Subsingleton.elim a b) hab) (h := fun _ => stackHeight u i)
      (w := fun _ _ => (1 - u) / 2 + u / 8)
      (fun _ => (contDiff_stackHeight i).comp (contDiff_const.prodMk contDiff_id))
      (fun _ => contDiff_const) (fun _ => stackHeight_periodic u i) (fun _ _ => rfl)
      (fun _ => hmem i) (fun _ _ => hw)
    convert h using 3 with a t
    exact congrArg (fun x => (hP.axisPair i).verticalBand x ((1 - u) / 2 + u / 8) t)
      (Subtype.ext (coe_toHeight (hmem i t)))
  refine ⟨fun i => (one i).smooth 0, fun i => (one i).periodic 0, fun i j s t hst => ?_,
    fun i => (one i).independent 0⟩
  have h₁ : hP.axisPair i s = hP.axisPair j t := congrArg Prod.fst hst
  have h₂ : stackHeight u i s = stackHeight u j t := by
    rw [← coe_toHeight (hmem i s), ← coe_toHeight (hmem j t)]
    exact congrArg Subtype.val (congrArg Prod.snd hst)
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, (hP.axisPair 0).injective_mod s t h₁⟩
  · exact absurd h₂ (hP.stackHeight_lt hu h₁).ne'
  · exact absurd h₂ (hP.stackHeight_lt hu h₁.symm).ne
  · exact ⟨rfl, (hP.axisPair 1).injective_mod s t h₁⟩

/-- The two axes as the crossing model at both vertices. -/
def crossedAxes (hP : IsPillowMap o P) : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  ⟨2, hP.stackBand 1, hP.isFramedLinkBand_stackBand (right_mem_Icc.2 zero_le_one)⟩

theorem stack_isIsotopic_crossedAxes [T2Space F] (hP : IsPillowMap o P) :
    (hP.axisCurve.flatLift.stack hP.crossCurve.flatLift).IsIsotopic hP.crossedAxes := by
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞
      fun p : ℝ × ℝ => hP.stackBand (τ p.1) i p.2 := fun i => by
    have hτ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => stackHeight (τ p.1) i p.2 :=
      (contDiff_stackHeight i).comp (hτ'.prodMk contDiff_snd)
    have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - τ p.1) / 2 + τ p.1 / 8 :=
      ((contDiff_const.sub hτ').div_const 2).add (hτ'.div_const 8)
    have hmem : ∀ p : ℝ × ℝ, stackHeight (τ p.1) i p.2 ∈ Ioo (0 : ℝ) 1 := fun p =>
      crossHeight_double_mem _ _ (hτ p.1) i
    have e : (fun p : ℝ × ℝ => hP.stackBand (τ p.1) i p.2) = fun p => (hP.axisPair i).verticalBand
        ⟨stackHeight (τ p.1) i p.2, hmem p⟩ ((1 - τ p.1) / 2 + τ p.1 / 8) p.2 :=
      funext fun p => congrArg (fun x => (hP.axisPair i).verticalBand x _ p.2)
        (Subtype.ext (coe_toHeight (hmem p)))
    rw [e]
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (hP.axisPair i).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
        (contMDiff_height_tangent hh hw hmem))
  refine .trans _ ⟨2, hP.stackBand 0, hP.isFramedLinkBand_stackBand (left_mem_Icc.2 zero_le_one)⟩ _
    (FramedLink.isIsotopic_of_support_eq ?_) ?_
  · rw [FramedLink.stack, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
    show tangentMap _ _ raise '' (⋃ _ : Fin 1, range hP.axisCurve.flatBand) ∪
      tangentMap _ _ lower '' (⋃ _ : Fin 1, range hP.crossCurve.flatBand) =
      ⋃ i : Fin 2, range (hP.stackBand 0 i)
    rw [iUnion_const, iUnion_const, ← range_comp, ← range_comp]
    have e₀ : tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) raise ∘ hP.axisCurve.flatBand =
        hP.stackBand 0 0 := funext fun t => by
      refine (congrArg (fun f => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) f
        (hP.axisCurve.verticalBand middleHeight 1 t)) raise_eq_vmap).trans ?_
      rw [tangentMap_vmap_verticalBand]
      show hP.axisCurve.verticalBand _ _ t = hP.axisCurve.verticalBand _ _ t
      congr 1
      · refine Subtype.ext ?_
        rw [coe_toHeight (crossHeight_double_mem 0 t (left_mem_Icc.2 zero_le_one) 0)]
        show upperHalf.lo + (upperHalf.hi - upperHalf.lo) * (middleHeight : ℝ) = _
        norm_num [stackHeight, upperHalf, middleHeight]
      · norm_num [upperHalf]
    have e₁ : tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) lower ∘ hP.crossCurve.flatBand =
        hP.stackBand 0 1 := funext fun t => by
      refine (congrArg (fun f => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) f
        (hP.crossCurve.verticalBand middleHeight 1 t)) lower_eq_vmap).trans ?_
      rw [tangentMap_vmap_verticalBand]
      show hP.crossCurve.verticalBand _ _ t = hP.crossCurve.verticalBand _ _ t
      congr 1
      · refine Subtype.ext ?_
        rw [coe_toHeight (crossHeight_double_mem 0 t (left_mem_Icc.2 zero_le_one) 1)]
        show lowerHalf.lo + (lowerHalf.hi - lowerHalf.lo) * (middleHeight : ℝ) = _
        norm_num [stackHeight, lowerHalf, middleHeight]
      · norm_num [lowerHalf]
    rw [e₀, e₁]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
  · refine .rel _ _ ⟨Equiv.refl _, fun _ => false, fun i p => hP.stackBand (τ p.1) i p.2, hsm,
      fun s => hP.isFramedLinkBand_stackBand (hτ s), fun i t => ?_, fun i t => ?_⟩
    · simp [τ, Real.smoothTransition.zero]
    · simp [τ, Real.smoothTransition.one, crossedAxes]
      rfl

/-- The grid away from its vertices, at the middle height. -/
def gridRest (P : ℝ × ℝ → F) : Set (F × openUnitInterval) :=
  (fun v => (P v, toHeight (1 / 2))) '' {v | IsGridPoint v ∧ ¬IsNearVertex v}

lemma eq_of_rel (hP : IsPillowMap o P) {v w : ℝ × ℝ} (hv : v ∈ pillowDomain)
    (hw : w ∈ pillowDomain) (h : PillowRel v w) : P v = P w :=
  (hP.eq_iff v hv w hw).2 h

lemma mem_pillowDomain_of_grid {v : ℝ × ℝ} (h : IsGridPoint v) : v ∈ pillowDomain := by
  rw [mem_pillowDomain_iff]
  rintro a b ⟨ha, hb⟩
  obtain ⟨n, hn⟩ | ⟨n, hn⟩ := h
  · have e : ((2 * b + 1 - 2 * n : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    have := Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right Real.pi_ne_zero)
    omega
  · have e : ((2 * a + 1 - 2 * n : ℤ) : ℝ) * π = 0 := by push_cast; linarith
    have := Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right Real.pi_ne_zero)
    omega

lemma mem_crossedAxes_image (hP : IsPillowMap o P) {x : F × openUnitInterval} :
    x ∈ hP.crossedAxes.image ↔ (∃ t, (P (4 * π * t, 0), toHeight (crossHeight (2 * t))) = x) ∨
      ∃ t, (P (0, 4 * π * t), toHeight (1 / 2)) = x := by
  have e₀ : ∀ t, (hP.stackBand 1 0 t).proj = (P (4 * π * t, 0), toHeight (crossHeight (2 * t))) :=
    fun t => by
      show (hP.axisCurve t, toHeight (stackHeight 1 0 t)) = _
      rw [axisCurve_apply]; simp [stackHeight]
  have e₁ : ∀ t, (hP.stackBand 1 1 t).proj = (P (0, 4 * π * t), toHeight (1 / 2)) := fun t => by
    show (hP.crossCurve t, toHeight (stackHeight 1 1 t)) = _
    rw [crossCurve_apply]; simp [stackHeight]
  rw [FramedLink.mem_image]
  refine (Fin.exists_fin_two (p := fun i => ∃ t, (hP.stackBand 1 i t).proj = x)).trans ?_
  simp only [e₀, e₁]

/-- At a vertex the crossed axes are the model crossing. -/
theorem crossedAxes_inter_cube (hP : IsPillowMap o P) {k : ℤ} (hk : k = 0 ∨ k = 1) :
    hP.crossedAxes.image ∩ gridCube P k 0 '' modelBox =
      gridCube P k 0 '' (crossingModel ∩ modelBox) := by
  have hπ := Real.pi_gt_three
  have hmem : ∀ p ∈ modelBox,
      ((k : ℝ) * (2 * π) + p 0 * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + p 1 * modelScale) ∈
        pillowDomain := fun p hp => mem_pillowDomain_of_near (k := k) (by
      simp [modelScale, abs_mul]; linarith [hp 0])
  have hb : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ modelBox →
      periodicBump Real.two_pi_pos (p 0 * modelScale) = bend (p 0 ^ 2) := fun {p} hp => by
    rw [periodicBump_eq_of_abs]
    · congr 2; unfold modelScale; ring
    · rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
      linarith [hp 0]
  have hh : ∀ {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)}, p ∈ modelBox → ∀ j : ℤ,
      4 * π * t = p 0 * modelScale + j * (2 * π) →
      crossHeight (2 * t) = Window.height (bend (p 0 ^ 2)) := fun {t p} hp j hj => by
    rw [crossHeight, show 2 * π * (2 * t) = p 0 * modelScale + j * (2 * π) by linarith,
      (periodic_periodicBump Real.two_pi_pos).int_mul j _, hb hp, Window.height]
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp⟩, rfl⟩
    have hp₀ := abs_lt.1 (show |p 0| < 1 from hp 0)
    have hp₁ := abs_lt.1 (show |p 1| < 1 from hp 1)
    have hp2 : Window.height (p 2) ∈ Ioo (0 : ℝ) 1 :=
      Window.height_mem ((hp 2).trans (by norm_num))
    rw [gridCube_apply hp, mem_crossedAxes_image] at hx
    obtain ⟨t, ht⟩ | ⟨t, ht⟩ := hx <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj ht
    · have hz := congrArg Subtype.val h₂
      rw [coe_toHeight hp2, coe_toHeight ⟨by linarith [(crossHeight_mem (2 * t)).1],
        by linarith [(crossHeight_mem (2 * t)).2]⟩] at hz
      obtain ⟨m, n, ⟨a, b⟩ | ⟨a, b⟩⟩ := (hP.eq_iff _
        (mem_pillowDomain_of_grid (.inl ⟨0, by simp⟩)) _ (hmem p hp)).1 h₁ <;>
        simp only [modelScale] at a b <;> push_cast at a b
      · have hn : n = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        subst hn
        refine .inl ⟨by push_cast at b; linarith, ?_⟩
        rw [hh hp (k + 2 * m) (by rw [modelScale]; push_cast; linarith)] at hz
        simp only [Window.height] at hz
        linarith
      · have : (1 + 2 * n : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
          (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
        omega
    · have hz := congrArg Subtype.val h₂
      rw [coe_toHeight hp2, coe_toHeight (by norm_num)] at hz
      refine .inr ⟨?_, by simp only [Window.height] at hz; linarith⟩
      obtain ⟨m, n, ⟨a, b⟩ | ⟨a, b⟩⟩ := (hP.eq_iff _
        (mem_pillowDomain_of_grid (.inr ⟨0, by simp⟩)) _ (hmem p hp)).1 h₁ <;>
        simp only [modelScale] at a
      · have e : (k + 2 * m : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
          (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
        have e' : (k : ℝ) + 2 * m = 0 := by exact_mod_cast e
        linear_combination -4 * a - 8 * π * e'
      · have e : (1 - k + 2 * m : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
          (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
        have e' : (1 : ℝ) - k + 2 * m = 0 := by exact_mod_cast e
        linear_combination 4 * a + 8 * π * e'
  · rintro ⟨p, ⟨hcr, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    rw [gridCube_apply hp, mem_crossedAxes_image]
    obtain ⟨h₁, h₂⟩ | ⟨h₀, h₂⟩ := hcr
    · refine .inl ⟨((k : ℝ) * (2 * π) + p 0 * modelScale) / (4 * π), ?_⟩
      have e : 4 * π * (((k : ℝ) * (2 * π) + p 0 * modelScale) / (4 * π)) =
          (k : ℝ) * (2 * π) + p 0 * modelScale := by field_simp
      rw [hh hp k (by rw [e]; ring), e, h₂, h₁]
      simp
    · have hg : Window.height (p 2) = 1 / 2 := by rw [h₂]; simp [Window.height]
      rw [hg, h₀]
      refine .inr ?_
      rcases hk with rfl | rfl
      · exact ⟨p 1 * modelScale / (4 * π), by simp [mul_div_cancel₀, Real.pi_ne_zero]⟩
      · refine ⟨(2 * π - p 1 * modelScale) / (4 * π), Prod.ext (hP.eq_of_rel
          (mem_pillowDomain_of_grid (.inr ⟨0, by simp⟩)) (by simpa [h₀] using hmem p hp)
          ⟨0, 0, .inr ⟨by simp, ?_⟩⟩) rfl⟩
        rw [mul_div_cancel₀ _ (by positivity : (4 * π) ≠ 0)]
        simp

/-- The two cubes are disjoint. -/
theorem disjoint_cubes (hP : IsPillowMap o P) :
    Disjoint (gridCube P 0 0 '' modelBox) (gridCube P 1 0 '' modelBox) := by
  have hπ := Real.pi_gt_three
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  rw [gridCube_apply hp, gridCube_apply hq] at e
  have hp₀ := abs_lt.1 (show |p 0| < 1 from hp 0)
  have hp₁ := abs_lt.1 (show |p 1| < 1 from hp 1)
  have hq₀ := abs_lt.1 (show |q 0| < 1 from hq 0)
  have hq₁ := abs_lt.1 (show |q 1| < 1 from hq 1)
  obtain ⟨m, n, ⟨a, b⟩ | ⟨a, b⟩⟩ := (hP.eq_iff _
    (mem_pillowDomain_of_near (k := 1) (by simp [modelScale, abs_mul]; linarith [hq 0])) _
    (mem_pillowDomain_of_near (k := 0) (by simp [modelScale, abs_mul]; linarith [hp 0]))).1
      (congrArg Prod.fst e) <;> simp only [modelScale] at a b <;> push_cast at a b
  · have : (1 - 2 * m : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    omega
  · have : (1 + 2 * n : ℤ) = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    omega

/-- A point over a vertex of the grid, at a height near the middle, lies in one of the cubes. -/
lemma mem_cubes_of_near (hP : IsPillowMap o P) {v : ℝ × ℝ} (hv : v ∈ pillowDomain)
    (hnear : IsNearVertex v) {z : ℝ} (hz : |z - 1 / 2| < 1 / 8) :
    (P v, toHeight z) ∈ gridCube P 0 0 '' modelBox ∪ gridCube P 1 0 '' modelBox := by
  obtain ⟨k, hk, x, y, hx, hy, hrel⟩ := exists_rel_vertex hnear
  let p : EuclideanSpace ℝ (Fin 3) := !₂[x, y, (z - 1 / 2) * 8]
  obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hz
  have hp : p ∈ modelBox := fun i => by
    fin_cases i
    · simpa [p] using hx
    · simpa [p] using hy
    · show |(z - 1 / 2) * 8| < 1
      rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num]
      linarith
  have hw : ((k : ℝ) * (2 * π) + x * modelScale, ((0 : ℤ) : ℝ) * (2 * π) + y * modelScale) ∈
      pillowDomain := mem_pillowDomain_of_near (k := k) (by
        simp [modelScale, abs_mul]; linarith [Real.pi_gt_three])
  have e : gridCube P k 0 p = (P v, toHeight z) := by
    rw [gridCube_apply hp, hP.eq_of_rel hv hw hrel]
    simp [p, Window.height]
  rcases hk with rfl | rfl
  exacts [.inl ⟨p, hp, e⟩, .inr ⟨p, hp, e⟩]

/-- Outside the cubes the crossed axes are the grid at the middle height. -/
theorem crossedAxes_diff_cubes (hP : IsPillowMap o P) :
    hP.crossedAxes.image \ (gridCube P 0 0 '' modelBox ∪ gridCube P 1 0 '' modelBox) =
      gridRest P := by
  have hbump : ∀ {t : ℝ}, ¬IsNearVertex (4 * π * t, 0) → crossHeight (2 * t) = 1 / 2 :=
    fun {t} h => by
      rw [crossHeight, periodicBump_eq_zero, zero_div, add_zero]
      intro n
      by_contra hc
      push Not at hc
      refine h ⟨-n, 0, ?_, by simp⟩
      refine lt_trans (lt_of_eq_of_lt (congrArg abs ?_) hc) (by norm_num)
      push_cast; ring
  have hnot : ∀ {v : ℝ × ℝ}, IsGridPoint v → ¬IsNearVertex v →
      (P v, toHeight (1 / 2)) ∉ gridCube P 0 0 '' modelBox ∪ gridCube P 1 0 '' modelBox := by
    intro v hg hn hmem
    obtain ⟨k, p, hp, e⟩ : ∃ k : ℤ, ∃ p ∈ modelBox,
        gridCube P k 0 p = (P v, toHeight (1 / 2)) := by
      obtain h | h := hmem
      exacts [⟨0, h⟩, ⟨1, h⟩]
    rw [gridCube_apply hp] at e
    refine hn ((isNearVertex_of_mem_modelBox hp).of_rel ((hP.eq_iff _
      (mem_pillowDomain_of_grid hg) _ (mem_pillowDomain_of_near (k := k) ?_)).1
        (congrArg Prod.fst e).symm))
    simp [modelScale, abs_mul]
    linarith [hp 0, Real.pi_gt_three]
  ext x
  constructor
  · rintro ⟨hx, hout⟩
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := hP.mem_crossedAxes_image.1 hx
    · have hg : IsGridPoint (4 * π * t, 0) := .inl ⟨0, by simp⟩
      have hn : ¬IsNearVertex (4 * π * t, 0) := fun hn => by
        refine hout (hP.mem_cubes_of_near (mem_pillowDomain_of_grid hg) hn ?_)
        obtain ⟨a, b⟩ := crossHeight_mem (2 * t)
        rw [abs_lt]; constructor <;> linarith
      exact ⟨_, ⟨hg, hn⟩, by rw [hbump hn]⟩
    · have hg : IsGridPoint (0, 4 * π * t) := .inr ⟨0, by simp⟩
      exact ⟨_, ⟨hg, fun hn => hout
        (hP.mem_cubes_of_near (mem_pillowDomain_of_grid hg) hn (by norm_num))⟩, rfl⟩
  · rintro ⟨v, ⟨hg, hn⟩, rfl⟩
    refine ⟨hP.mem_crossedAxes_image.2 ?_, hnot hg hn⟩
    have hv := mem_pillowDomain_of_grid hg
    obtain ⟨n, hn'⟩ | ⟨n, hn'⟩ := hg
    · obtain ⟨s, j, hs⟩ : ∃ (s : ℝ) (j : ℤ), PillowRel v (4 * π * s, 0) ∧ j = 0 := by
        obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
        · exact ⟨v.1 / (4 * π), 0, ⟨0, j, .inl ⟨by push_cast; field_simp; ring, by
            push_cast at hn' ⊢; linarith⟩⟩, rfl⟩
        · exact ⟨(2 * π - v.1) / (4 * π), 0, ⟨0, j, .inr ⟨by push_cast; field_simp; ring, by
            push_cast at hn' ⊢; linarith⟩⟩, rfl⟩
      have hw : IsGridPoint (4 * π * s, 0) := .inl ⟨0, by simp⟩
      refine .inl ⟨s, ?_⟩
      show _ = (P v, _)
      rw [hbump fun h => hn (h.of_rel hs.1), hP.eq_of_rel hv (mem_pillowDomain_of_grid hw) hs.1]
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, PillowRel v (0, 4 * π * s) := by
        obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' n
        · exact ⟨v.2 / (4 * π), j, 0, .inl ⟨by push_cast at hn' ⊢; linarith, by
            push_cast; field_simp; ring⟩⟩
        · exact ⟨(2 * π - v.2) / (4 * π), j, 0, .inr ⟨by push_cast at hn' ⊢; linarith, by
            push_cast; field_simp; ring⟩⟩
      have hw : IsGridPoint (0, 4 * π * s) := .inr ⟨0, by simp⟩
      exact .inr ⟨s, (by rw [hP.eq_of_rel hv (mem_pillowDomain_of_grid hw) hs] :
        (P (0, 4 * π * s), toHeight (1 / 2)) = (P v, toHeight (1 / 2)))⟩

/-- A link at the middle height made of the grid away from its vertices and a smoothing at each
of the two vertices. -/
structure IsSmoothed (P : ℝ × ℝ → F) (S T : Set (EuclideanSpace ℝ (Fin 3)))
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop where
  framing : HasWindowFraming L
  image_eq : L.image = gridRest P ∪
    (gridCube P 0 0 '' (S ∩ modelBox) ∪ gridCube P 1 0 '' (T ∩ modelBox))

/-- The product of the axes resolves into the four smoothed links. -/
theorem exists_smoothings [T2Space F] (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ LAA LAB LBA LBB : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      SkeinAlgebra.mk o R A hP.axisCurve.flatLift * SkeinAlgebra.mk o R A hP.crossCurve.flatLift =
        ((A : R) * A) • SkeinAlgebra.mk o R A LAA +
          ((↑A⁻¹ : R) * ↑A⁻¹) • SkeinAlgebra.mk o R A LBB +
            (SkeinAlgebra.mk o R A LAB + SkeinAlgebra.mk o R A LBA) ∧
      IsSmoothed P smoothingModelA smoothingModelA LAA ∧
      IsSmoothed P smoothingModelA smoothingModelB LAB ∧
      IsSmoothed P smoothingModelB smoothingModelA LBA ∧
      IsSmoothed P smoothingModelB smoothingModelB LBB := by
  have hfr : HasWindowFraming hP.crossedAxes := fun i t => by
    show ((0 : E), ((1 - 1 : ℝ) / 2 + 1 / 8)) = _
    norm_num
  obtain ⟨LA, LB, h₀, ⟨hA, hAi⟩, hB, hBi⟩ :=
    hP.exists_resolution hE R A 0 0 hfr (hP.crossedAxes_inter_cube (.inl rfl))
  have hdis := hP.disjoint_cubes
  have hmod : ∀ {S} {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      L.image = (hP.crossedAxes.image \ gridCube P 0 0 '' modelBox) ∪
        gridCube P 0 0 '' (S ∩ modelBox) →
      L.image ∩ gridCube P 1 0 '' modelBox = gridCube P 1 0 '' (crossingModel ∩ modelBox) := by
    intro S L h
    rw [h, ← hP.crossedAxes_inter_cube (.inr rfl)]
    ext x
    constructor
    · rintro ⟨hx | hx, hx₁⟩
      · exact ⟨hx.1, hx₁⟩
      · exact (Set.disjoint_left.1 hdis (image_mono inter_subset_right hx) hx₁).elim
    · exact fun hx => ⟨.inl ⟨hx.1, fun h₀ => Set.disjoint_left.1 hdis h₀ hx.2⟩, hx.2⟩
  obtain ⟨LAA, LAB, hAeq, ⟨hAA, hAAi⟩, hAB, hABi⟩ :=
    hP.exists_resolution hE R A 1 0 hA (hmod hAi)
  obtain ⟨LBA, LBB, hBeq, ⟨hBA, hBAi⟩, hBB, hBBi⟩ :=
    hP.exists_resolution hE R A 1 0 hB (hmod hBi)
  have himg : ∀ {S T} {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      L.image = (hP.crossedAxes.image \ gridCube P 0 0 '' modelBox) ∪
        gridCube P 0 0 '' (S ∩ modelBox) →
      L'.image = (L.image \ gridCube P 1 0 '' modelBox) ∪ gridCube P 1 0 '' (T ∩ modelBox) →
      L'.image = gridRest P ∪
        (gridCube P 0 0 '' (S ∩ modelBox) ∪ gridCube P 1 0 '' (T ∩ modelBox)) := by
    intro S T L L' h h'
    rw [h', h, ← hP.crossedAxes_diff_cubes, union_sdiff_distrib, sdiff_sdiff_left,
      (hdis.mono_left (image_mono inter_subset_right)).sdiff_eq_left, union_assoc]
    rfl
  refine ⟨LAA, LAB, LBA, LBB, ?_, ⟨hAA, himg hAi hAAi⟩, ⟨hAB, himg hAi hABi⟩,
    ⟨hBA, himg hBi hBAi⟩, hBB, himg hBi hBBi⟩
  rw [SkeinAlgebra.mk_mul_mk,
    SkeinAlgebra.mk_eq_of_isIsotopic o R A hP.stack_isIsotopic_crossedAxes, h₀, hAeq, hBeq]
  simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, one_smul]
  abel

end IsPillowMap

end Canon.QuantumCommutation
