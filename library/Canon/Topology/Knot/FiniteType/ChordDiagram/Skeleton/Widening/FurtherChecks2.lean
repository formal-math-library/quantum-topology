import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton


noncomputable section

namespace UniTrivalentGraph

open Set unitInterval Real

variable {α : Type*} (D : UniTrivalentGraph α)

theorem rotOrbit_eq_of_mem {h h' : D.HalfEdge}
    (hh : h' ∈ ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)) :
    ({h', D.rot h', D.rot (D.rot h')} : Finset D.HalfEdge) = {h, D.rot h, D.rot (D.rot h)} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · rfl
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, D.rot_rot_rot]
    tauto
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, D.rot_rot_rot]
    tauto

theorem rotOrbit_eq_iff (h x : D.HalfEdge) :
    ({x, D.rot x, D.rot (D.rot x)} : Finset D.HalfEdge) = {h, D.rot h, D.rot (D.rot h)} ↔
      x ∈ ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge) := by
  refine ⟨fun e => ?_, D.rotOrbit_eq_of_mem⟩
  rw [← e]
  exact Finset.mem_insert_self _ _

theorem card_rotOrbit_of_fixed {h : D.HalfEdge} (hh : D.rot h = h) :
    ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge).card = 1 := by
  simp [hh]

theorem card_rotOrbit_of_ne {h : D.HalfEdge} (hh : D.rot h ≠ h) :
    ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge).card = 3 := by
  refine Finset.card_eq_three.2 ⟨h, D.rot h, D.rot (D.rot h), Ne.symm hh, fun e => hh ?_,
    fun e => hh ?_, rfl⟩
  · have h3 := D.rot_rot_rot h
    rw [← e] at h3
    exact h3
  · have h3 := D.rot_rot_rot h
    rw [← e] at h3
    exact e.trans h3

theorem two_dvd_card_halfEdge : 2 ∣ Fintype.card D.HalfEdge := by
  have hfib : ∀ h, (Finset.univ.filter fun x => ({x, D.pair x} : Finset D.HalfEdge) =
      {h, D.pair h}) = {h, D.pair h} := by
    intro h
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro e
      have : x ∈ ({x, D.pair x} : Finset D.HalfEdge) := Finset.mem_insert_self _ _
      rw [e] at this
      simpa using this
    · rintro (rfl | rfl)
      · rfl
      · rw [D.pair_pair, Finset.pair_comm]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun x => ({x, D.pair x} :
    Finset D.HalfEdge)) Finset.univ, Finset.sum_const_nat (m := 2)]
  · exact dvd_mul_left _ _
  · intro v hv
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hfib]
    exact Finset.card_pair (D.pair_ne h).symm

theorem card_fixed_eq_card_image :
    (Finset.univ.filter fun h => D.rot h = h).card =
      ((Finset.univ.filter fun h => D.rot h = h).image fun h =>
        ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)).card := by
  refine (Finset.card_image_of_injOn fun a ha b hb e => ?_).symm
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  have : a ∈ ({b, D.rot b, D.rot (D.rot b)} : Finset D.HalfEdge) := by
    rw [← (D.rotOrbit_eq_iff b a)]
    exact e
  simpa [hb] using this

theorem card_ne_eq_three_mul_card_image :
    (Finset.univ.filter fun h => D.rot h ≠ h).card =
      3 * ((Finset.univ.filter fun h => D.rot h ≠ h).image fun h =>
        ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)).card := by
  rw [Finset.card_eq_sum_card_image (fun h => ({h, D.rot h, D.rot (D.rot h)} :
    Finset D.HalfEdge)), Finset.sum_const_nat (m := 3), mul_comm]
  intro v hv
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
  rw [← D.card_rotOrbit_of_ne hh]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [D.rotOrbit_eq_iff h x]
  refine ⟨fun hx => hx.2, fun hx => ⟨fun hfix => ?_, hx⟩⟩
  have h1 := D.card_rotOrbit_of_fixed hfix
  rw [D.rotOrbit_eq_of_mem hx, D.card_rotOrbit_of_ne hh] at h1
  exact absurd h1 (by decide)

theorem degree_div_exact :
    3 ∣ (Finset.univ.filter fun h => D.rot h ≠ h).card ∧
      2 * D.degree = (Finset.univ.filter fun h => D.rot h = h).card +
        (Finset.univ.filter fun h => D.rot h ≠ h).card / 3 := by
  have h3 := D.card_ne_eq_three_mul_card_image
  have h2 := D.two_dvd_card_halfEdge
  have hN : (Finset.univ.filter fun h => D.rot h = h).card +
      (Finset.univ.filter fun h => D.rot h ≠ h).card = Fintype.card D.HalfEdge := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  refine ⟨⟨_, h3⟩, ?_⟩
  unfold degree
  omega

theorem two_mul_degree_eq_card_rotOrbits :
    2 * D.degree = (Finset.univ.image fun h =>
      ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)).card := by
  set o := fun h : D.HalfEdge => ({h, D.rot h, D.rot (D.rot h)} : Finset D.HalfEdge)
  have hu : Finset.univ.image o = (Finset.univ.filter fun h => D.rot h = h).image o ∪
      (Finset.univ.filter fun h => D.rot h ≠ h).image o := by
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  have hd : Disjoint ((Finset.univ.filter fun h => D.rot h = h).image o)
      ((Finset.univ.filter fun h => D.rot h ≠ h).image o) := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hva
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hvb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h1 := D.card_rotOrbit_of_fixed ha
    have h3 := D.card_rotOrbit_of_ne hb
    simp only [o] at e
    rw [e, h1] at h3
    exact absurd h3 (by decide)
  rw [hu, Finset.card_union_of_disjoint hd, (D.degree_div_exact).2]
  have h3 := D.card_ne_eq_three_mul_card_image
  have h1 := D.card_fixed_eq_card_image
  simp only [o]
  omega

theorem degree_eq_of_rot_equiv {D' : UniTrivalentGraph α} (e : D.HalfEdge ≃ D'.HalfEdge)
    (he : ∀ h, D'.rot (e h) = e (D.rot h)) : D.degree = D'.degree := by
  have hF : (Finset.univ.filter fun h => D.rot h = h).card =
      (Finset.univ.filter fun h => D'.rot h = h).card :=
    Finset.card_equiv e fun h => by simp [he]
  have hNF : (Finset.univ.filter fun h => D.rot h ≠ h).card =
      (Finset.univ.filter fun h => D'.rot h ≠ h).card :=
    Finset.card_equiv e fun h => by simp [he]
  unfold degree
  rw [hF, hNF]

variable {X : TangleSkeleton}

theorem skeletonRel_refl {k : ℕ} (D : SkeletonGenerator X k) :
    ∃ (e : D.1.HalfEdge ≃ D.1.HalfEdge) (φ : X.Reparam), ∀ h, D.1.pair (e h) = e (D.1.pair h) ∧
      D.1.rot (e h) = e (D.1.rot h) ∧ D.1.foot (e h) = (D.1.foot h).map φ.toFun := by
  let φ : X.Reparam := ⟨fun _ => id, fun _ => id, fun _ => continuous_id,
    fun _ => strictMono_id, fun _ _ => rfl, fun _ => continuous_id, fun _ => strictMono_id,
    fun _ => rfl, fun _ => rfl⟩
  have hφ : φ.toFun = id := by
    funext p
    rcases p with ⟨i, z⟩ | ⟨j, s⟩
    · simp [φ, TangleSkeleton.Reparam.toFun, Circle.exp_arg]
    · simp [φ, TangleSkeleton.Reparam.toFun]
  exact ⟨Equiv.refl _, φ, fun h => ⟨rfl, rfl, by simp [hφ]⟩⟩

theorem reparam_circ_add_int_mul (ψ : X.Reparam) (i : Fin X.circles) (x : ℝ) (m : ℤ) :
    ψ.circ i (x + m * (2 * π)) = ψ.circ i x + m * (2 * π) := by
  have hg : Function.Periodic (fun t => ψ.circ i t - t) (2 * π) := fun t => by
    simp only [ψ.circ_add]
    ring
  have : ψ.circ i (x + m * (2 * π)) - (x + m * (2 * π)) = ψ.circ i x - x := (hg.int_mul m) x
  linarith

theorem exists_reparam_comp (φ ψ : X.Reparam) :
    ∃ χ : X.Reparam, χ.toFun = ψ.toFun ∘ φ.toFun := by
  refine ⟨⟨fun i => ψ.circ i ∘ φ.circ i, fun j => ψ.arc j ∘ φ.arc j,
    fun i => (ψ.circ_continuous i).comp (φ.circ_continuous i),
    fun i => (ψ.circ_strictMono i).comp (φ.circ_strictMono i),
    fun i t => by simp [φ.circ_add, ψ.circ_add],
    fun j => (ψ.arc_continuous j).comp (φ.arc_continuous j),
    fun j => (ψ.arc_strictMono j).comp (φ.arc_strictMono j),
    fun j => by simp [φ.arc_zero, ψ.arc_zero], fun j => by simp [φ.arc_one, ψ.arc_one]⟩, ?_⟩
  funext p
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · simp only [TangleSkeleton.Reparam.toFun, Function.comp_apply, Sum.map_inl, Prod.mk.injEq,
      Sum.inl.injEq, true_and]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (φ.circ i (z : ℂ).arg)))
    rw [hm, reparam_circ_add_int_mul]
    exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩
  · simp only [TangleSkeleton.Reparam.toFun, Function.comp_apply, Sum.map_inr, Prod.mk.injEq,
      Sum.inr.injEq, true_and]
    have hs : φ.arc j s ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [← φ.arc_zero j]
        exact (φ.arc_strictMono j).monotone s.2.1
      · rw [← φ.arc_one j]
        exact (φ.arc_strictMono j).monotone s.2.2
    rw [Set.projIcc_of_mem _ hs]

theorem skeletonRel_trans {k : ℕ} {D D' D'' : SkeletonGenerator X k}
    (h₁ : ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam), ∀ h,
      D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
        D'.1.foot (e h) = (D.1.foot h).map φ.toFun)
    (h₂ : ∃ (e : D'.1.HalfEdge ≃ D''.1.HalfEdge) (φ : X.Reparam), ∀ h,
      D''.1.pair (e h) = e (D'.1.pair h) ∧ D''.1.rot (e h) = e (D'.1.rot h) ∧
        D''.1.foot (e h) = (D'.1.foot h).map φ.toFun) :
    ∃ (e : D.1.HalfEdge ≃ D''.1.HalfEdge) (φ : X.Reparam), ∀ h,
      D''.1.pair (e h) = e (D.1.pair h) ∧ D''.1.rot (e h) = e (D.1.rot h) ∧
        D''.1.foot (e h) = (D.1.foot h).map φ.toFun := by
  obtain ⟨e₁, φ, hφ⟩ := h₁
  obtain ⟨e₂, ψ, hψ⟩ := h₂
  obtain ⟨χ, hχ⟩ := exists_reparam_comp φ ψ
  refine ⟨e₁.trans e₂, χ, fun h => ⟨?_, ?_, ?_⟩⟩
  · simp only [Equiv.trans_apply, (hψ _).1, (hφ h).1]
  · simp only [Equiv.trans_apply, (hψ _).2.1, (hφ h).2.1]
  · simp only [Equiv.trans_apply, (hψ _).2.2, (hφ h).2.2, Option.map_map, hχ]

theorem exists_reparam_inv (φ : X.Reparam) :
    ∃ ψ : X.Reparam, ∀ p, ψ.toFun (φ.toFun p) = p := by
  have hpi : 0 < 2 * π := by positivity
  have hsurj : ∀ i, Function.Surjective (φ.circ i) := by
    intro i y
    have ha : φ.circ i (0 + (⌊(y - φ.circ i 0) / (2 * π)⌋ : ℤ) * (2 * π)) ≤ y := by
      rw [reparam_circ_add_int_mul]
      have := Int.floor_le ((y - φ.circ i 0) / (2 * π))
      rw [le_div_iff₀ hpi] at this
      linarith
    have hb : y ≤ φ.circ i (0 + ((⌊(y - φ.circ i 0) / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π)) := by
      rw [reparam_circ_add_int_mul]
      have := Int.lt_floor_add_one ((y - φ.circ i 0) / (2 * π))
      rw [div_lt_iff₀ hpi] at this
      push_cast
      linarith
    have hle : (0 : ℝ) + (⌊(y - φ.circ i 0) / (2 * π)⌋ : ℤ) * (2 * π) ≤
        0 + ((⌊(y - φ.circ i 0) / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle (φ.circ_continuous i).continuousOn ⟨ha, hb⟩
    exact ⟨x, hx⟩
  have hc : ∀ t, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = max 0 (min 1 t) := fun t => rfl
  let f : Fin X.arcs → ℝ → ℝ := fun j t =>
    φ.arc j (projIcc (0 : ℝ) 1 zero_le_one t) + (t - projIcc (0 : ℝ) 1 zero_le_one t)
  have hf0 : ∀ j t, t ≤ 0 → f j t = t := by
    intro j t ht
    simp only [f, Set.projIcc_of_le_left _ ht, φ.arc_zero]
    ring
  have hf1 : ∀ j t, 1 ≤ t → f j t = t := by
    intro j t ht
    simp only [f, Set.projIcc_of_right_le _ ht, φ.arc_one]
    ring
  have hfI : ∀ j t, t ∈ Icc (0 : ℝ) 1 → f j t = φ.arc j t := by
    intro j t ht
    simp only [f, Set.projIcc_of_mem _ ht]
    ring
  have hcont : ∀ j, Continuous (f j) := fun j =>
    ((φ.arc_continuous j).comp (continuous_subtype_val.comp continuous_projIcc)).add
      (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc))
  have hmono : ∀ j, StrictMono (f j) := by
    intro j s t hst
    have hlip : (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) - projIcc (0 : ℝ) 1 zero_le_one s ≤
        t - s := by
      rw [hc, hc]
      have h2 := abs_min_sub_min_le_max (1 : ℝ) t 1 s
      rw [sub_self, abs_zero, abs_of_pos (sub_pos.2 hst), max_eq_right (sub_pos.2 hst).le] at h2
      have h1 := max_sub_max_le_max (0 : ℝ) (min 1 t) 0 (min 1 s)
      rw [sub_self] at h1
      exact h1.trans (max_le (by linarith) ((le_abs_self _).trans h2))
    rcases (monotone_projIcc zero_le_one hst.le).lt_or_eq with hlt | heq
    · have := φ.arc_strictMono j (Subtype.coe_lt_coe.2 hlt)
      simp only [f]
      linarith
    · simp only [f, heq]
      linarith
  have hsurj' : ∀ j, Function.Surjective (f j) := by
    intro j y
    have hle : min y 0 ≤ max y 1 := (min_le_left y 0).trans (le_max_left y 1)
    have hy : y ∈ Icc (f j (min y 0)) (f j (max y 1)) := by
      rw [hf0 j _ (min_le_right _ _), hf1 j _ (le_max_right _ _)]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle (hcont j).continuousOn hy
    exact ⟨x, hx⟩
  let E : Fin X.circles → ℝ ≃o ℝ := fun i =>
    StrictMono.orderIsoOfSurjective (φ.circ i) (φ.circ_strictMono i) (hsurj i)
  let F : Fin X.arcs → ℝ ≃o ℝ := fun j =>
    StrictMono.orderIsoOfSurjective (f j) (hmono j) (hsurj' j)
  let ψ : X.Reparam := ⟨fun i => (E i).symm, fun j => (F j).symm,
    fun i => (E i).symm.continuous, fun i => (E i).symm.strictMono,
    fun i t => (E i).symm_apply_eq.2 (by
      change t + 2 * π = φ.circ i ((E i).symm t + 2 * π)
      rw [φ.circ_add]
      change t + 2 * π = (E i) ((E i).symm t) + 2 * π
      rw [OrderIso.apply_symm_apply]),
    fun j => (F j).symm.continuous, fun j => (F j).symm.strictMono,
    fun j => (F j).symm_apply_eq.2 (hf0 j 0 le_rfl).symm,
    fun j => (F j).symm_apply_eq.2 (hf1 j 1 le_rfl).symm⟩
  have hψc : ∀ i x, ψ.circ i (φ.circ i x) = x := fun i x => (E i).symm_apply_apply x
  have hψa : ∀ j s, s ∈ Icc (0 : ℝ) 1 → ψ.arc j (φ.arc j s) = s := by
    intro j s hs
    rw [← hfI j s hs]
    exact (F j).symm_apply_apply s
  refine ⟨ψ, ?_⟩
  rintro (⟨i, z⟩ | ⟨j, s⟩)
  · simp only [TangleSkeleton.Reparam.toFun, Sum.map_inl, Prod.mk.injEq, Sum.inl.injEq, true_and]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (φ.circ i (z : ℂ).arg)))
    rw [hm, reparam_circ_add_int_mul, hψc]
    exact (Circle.exp_eq_exp.2 ⟨m, rfl⟩).trans (Circle.exp_arg z)
  · simp only [TangleSkeleton.Reparam.toFun, Sum.map_inr, Prod.mk.injEq, Sum.inr.injEq, true_and]
    have hs : φ.arc j s ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [← φ.arc_zero j]
        exact (φ.arc_strictMono j).monotone s.2.1
      · rw [← φ.arc_one j]
        exact (φ.arc_strictMono j).monotone s.2.2
    simp only [Set.projIcc_of_mem _ hs, hψa j s s.2, Set.projIcc_val]

theorem skeletonRel_symm {k : ℕ} {D D' : SkeletonGenerator X k}
    (h₁ : ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam), ∀ h,
      D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
        D'.1.foot (e h) = (D.1.foot h).map φ.toFun) :
    ∃ (e : D'.1.HalfEdge ≃ D.1.HalfEdge) (φ : X.Reparam), ∀ h,
      D.1.pair (e h) = e (D'.1.pair h) ∧ D.1.rot (e h) = e (D'.1.rot h) ∧
        D.1.foot (e h) = (D'.1.foot h).map φ.toFun := by
  obtain ⟨e, φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := exists_reparam_inv φ
  refine ⟨e.symm, ψ, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [e.eq_symm_apply, ← (hφ _).1, e.apply_symm_apply]
  · rw [e.eq_symm_apply, ← (hφ _).2.1, e.apply_symm_apply]
  · have := (hφ (e.symm h)).2.2
    rw [e.apply_symm_apply] at this
    rw [this, Option.map_map]
    have hid : ψ.toFun ∘ φ.toFun = id := funext hψ
    rw [hid, Option.map_id, id]

theorem skeletonRel_equivalence (k : ℕ) :
    Equivalence fun D D' : SkeletonGenerator X k =>
      ∃ (e : D.1.HalfEdge ≃ D'.1.HalfEdge) (φ : X.Reparam), ∀ h,
        D'.1.pair (e h) = e (D.1.pair h) ∧ D'.1.rot (e h) = e (D.1.rot h) ∧
          D'.1.foot (e h) = (D.1.foot h).map φ.toFun :=
  ⟨skeletonRel_refl, skeletonRel_symm, skeletonRel_trans⟩

end UniTrivalentGraph
