/-
Triangulations of simple polyhedra without boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Models.InvarianceOfDomain.Final
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones

/-!
# Triangulations of simple polyhedra without boundary

Each of the three models holds a plane patch at the origin and has no interior in space.  So by
invariance of domain a triangulated simple polyhedron without boundary has no tetrahedron, no face
outside the triangles and no free edge.

* `HandleCalculus.Shadow.triangles_of_isClosedPLSimplePolyhedron`: these three facts.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex SpineModel Canon

namespace HandleCalculus.Shadow

/-- Each of the three models contains an injective continuous patch of the plane at the origin. -/
theorem exists_planePatch {m : Set (Fin 3 → ℝ)}
    (hm : m = disc ∨ m = tripleLine ∨ m = vertexCone) :
    ∃ φ : (Fin 2 → ℝ) → Fin 3 → ℝ, Continuous φ ∧ Function.Injective φ ∧ φ 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, φ u ∈ m := by
  have hsmall : ∀ᶠ u : Fin 2 → ℝ in 𝓝 0, |u 0| ≤ 1 / 2 ∧ |u 1| ≤ 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Fin 2 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hu
    exact ⟨hu 0, hu 1⟩
  rcases hm with rfl | rfl | rfl
  · refine ⟨fun u => ![u 0, u 1, 0], by fun_prop, fun u v h => ?_, by ext i; fin_cases i <;> simp,
      ?_⟩
    · ext i; fin_cases i
      exacts [congrFun h 0, congrFun h 1]
    · filter_upwards [hsmall] with u hu
      simp [disc]
      exact ⟨hu.1.trans (by norm_num), hu.2.trans (by norm_num)⟩
  · refine ⟨fun u => ![u 0, max (u 1) 0, max (-u 1) 0], by fun_prop, fun u v h => ?_,
      by ext i; fin_cases i <;> simp, ?_⟩
    · have h1 : max (u 1) 0 = max (v 1) 0 := congrFun h 1
      have h2 : max (-u 1) 0 = max (-v 1) 0 := congrFun h 2
      ext i; fin_cases i
      · exact congrFun h 0
      · have hu := max_zero_sub_eq_self (u 1)
        have hv := max_zero_sub_eq_self (v 1)
        rw [h1, h2, hv] at hu
        exact hu.symm
    · filter_upwards [hsmall] with u hu
      rw [mem_tripleLine_iff]
      rw [abs_le, abs_le] at hu
      refine ⟨by simp [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2], ?_⟩
      obtain ⟨-, hu1, hu2⟩ := hu
      rcases le_total 0 (u 1) with h | h
      · left; simp [h]; linarith
      · right; left; simp [h]; linarith
  · refine ⟨fun u => ![|(u 0 + u 1) / 2| - |(u 0 - u 1) / 2|, u 0, u 1], by fun_prop,
      fun u v h => ?_, by ext i; fin_cases i <;> simp, ?_⟩
    · ext i; fin_cases i
      exacts [congrFun h 1, congrFun h 2]
    · filter_upwards [hsmall] with u hu
      have h1 : |(u 0 + u 1) / 2| ≤ 1 / 2 := by
        simp only [abs_le] at hu ⊢
        constructor <;> linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2]
      have h2 : |(u 0 - u 1) / 2| ≤ 1 / 2 := by
        simp only [abs_le] at hu ⊢
        constructor <;> linarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2]
      refine (modelCone_vertexCone.mem_iff _ (mem_cube_iff.2 ?_)).2 (Or.inr (Or.inr (by simp)))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      refine ⟨abs_le.2 ⟨?_, ?_⟩, hu.1.trans (by norm_num), hu.2.trans (by norm_num)⟩ <;>
        linarith [abs_nonneg ((u 0 + u 1) / 2), abs_nonneg ((u 0 - u 1) / 2)]

/-- The three models have no interior in space. -/
theorem interior_model_eq_empty {m : Set (Fin 3 → ℝ)}
    (hm : m = disc ∨ m = tripleLine ∨ m = vertexCone) : interior m = ∅ := by
  let ℓ : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ := fun i c q => q i + c * (q 1)
  let P : Set (Fin 3 → ℝ) → Prop := fun S => IsClosed S ∧ interior S = ∅
  have hline : ∀ (i : Fin 3) (c : ℝ), i ≠ 1 → P {q | ℓ i c q = 0} := fun i c hi => by
    refine ⟨isClosed_eq (by fun_prop) continuous_const, eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • Pi.single i 1 ∈ {q | ℓ i c q = 0} :=
      ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually
        (mem_interior_iff_mem_nhds.1 hq)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have h0 : ℓ i c q = 0 := interior_subset (s := {q | ℓ i c q = 0}) hq
    simp only [ℓ, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hi)] at ht h0
    linarith
  have hunion : ∀ {S S'}, P S → P S' → P (S ∪ S') := fun h h' =>
    ⟨h.1.union h'.1, by rw [interior_union_isClosed_of_interior_empty h.1 h'.2, h.2]⟩
  have hy : P {q : Fin 3 → ℝ | q 1 = 0} := by
    refine ⟨isClosed_eq (by fun_prop) continuous_const, eq_empty_iff_forall_notMem.2 fun q hq => ?_⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • Pi.single 1 1 ∈ {q : Fin 3 → ℝ | q 1 = 0} :=
      ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually
        (mem_interior_iff_mem_nhds.1 hq)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    have h0 : q 1 = 0 := interior_subset (s := {q : Fin 3 → ℝ | q 1 = 0}) hq
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at ht
    have htpos' : 0 < t := htpos
    linarith
  suffices h : ∃ S, P S ∧ m ⊆ S by
    obtain ⟨S, hS, hmS⟩ := h
    exact subset_empty_iff.1 ((interior_mono hmS).trans hS.2.le)
  rcases hm with rfl | rfl | rfl
  · refine ⟨_, hline 2 0 (by decide), fun q hq => ?_⟩
    obtain ⟨h, -, -⟩ := hq
    simp [ℓ, h]
  · refine ⟨_, hunion (hunion (hline 2 0 (by decide)) hy) (hline 2 (-1) (by decide)), fun q hq => ?_⟩
    rcases (mem_tripleLine_iff.1 hq).2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl (Or.inl (by simp [ℓ, h]))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by simp [ℓ, h])
  · refine ⟨_, hunion (hunion (hline 2 (-1) (by decide)) (hline 2 1 (by decide)))
      (hunion (hunion (hline 0 1 (by decide)) (hline 0 (-1) (by decide)))
        (hunion (hline 0 0 (by decide)) ⟨isClosed_eq (f := fun q : Fin 3 → ℝ => |q 0|)
          (g := fun q => |q 2|) (by fun_prop) (by fun_prop), ?_⟩)), fun q hq => ?_⟩
    · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q + t • Pi.single 0 1 ∈
            {q : Fin 3 → ℝ | |q 0| = |q 2|} ∧
          q + (2 * t) • Pi.single 0 1 ∈ {q : Fin 3 → ℝ | |q 0| = |q 2|} :=
        (((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually
          (mem_interior_iff_mem_nhds.1 hq)).and
        ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually
          (mem_interior_iff_mem_nhds.1 hq))).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht, ht'⟩, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
      have h0 : |q 0| = |q 2| := interior_subset (s := {q : Fin 3 → ℝ | |q 0| = |q 2|}) hq
      simp at ht ht'
      rw [← h0, abs_eq_abs] at ht ht'
      have : 0 < t := htpos
      rcases ht with h | h <;> rcases ht' with h' | h' <;> linarith
    · rcases (modelCone_vertexCone.mem_iff q (modelCone_vertexCone.subset_cube hq)).1 hq with
        ⟨h, -⟩ | ⟨h, -⟩ | h
      · exact Or.inl (Or.inl (by simp [ℓ, h]))
      · exact Or.inl (Or.inr (by simp [ℓ, h]))
      · rcases abs_cases ((q 1 + q 2) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases abs_cases ((q 1 - q 2) / 2) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] at h
        · exact Or.inr (Or.inr (Or.inr (by
            simp only [mem_ofPred_eq]; rw [show q 0 = q 2 by linarith])))
        · exact Or.inr (Or.inl (Or.inr (by simp [ℓ]; linarith)))
        · exact Or.inr (Or.inl (Or.inl (by simp [ℓ]; linarith)))
        · exact Or.inr (Or.inr (Or.inr (by
            simp only [mem_ofPred_eq]; rw [show q 0 = -q 2 by linarith, abs_neg])))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near no point is a simple polyhedron without boundary inside a closed half plane through that
point on its border. -/
theorem false_of_halfPlane {X Z : Set E} {p : E}
    (hX : IsClosedPLSimplePolyhedron X) (hp : p ∈ X) (hZ : Z ∈ 𝓝[X] p) {π : E → Fin 2 → ℝ}
    (hπ : ContinuousOn π Z) (hinj : InjOn π Z) (hge : ∀ z ∈ Z, 0 ≤ π z 1) (hπp : π p 1 = 0) :
    False := by
  obtain ⟨m, hm, f, hf, hf0, hfX, -⟩ : ∃ m, (m = disc ∨ m = tripleLine ∨ m = vertexCone) ∧
      IsPLPointOfKind X m p := by
    rcases hX.2.2 p hp with h | h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr (Or.inl rfl), h⟩, ⟨_, Or.inr (Or.inr rfl), h⟩]
  obtain ⟨φ, hφ, hφi, hφ0, hφm⟩ := exists_planePatch hm
  have h0m : (0 : Fin 3 → ℝ) ∈ m := hφ0 ▸ hφm.self_of_nhds
  have hfc : ContinuousOn f m := hf.continuousOn
  have hev : ∀ᶠ u in 𝓝 (0 : Fin 2 → ℝ), φ u ∈ m ∧ f (φ u) ∈ Z := by
    refine hφm.and ?_
    have h1 : Tendsto φ (𝓝 0) (𝓝[m] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hφ.tendsto' 0 0 hφ0, hφm⟩
    have h2 : Tendsto f (𝓝[m] 0) (𝓝[X] p) := tendsto_nhdsWithin_iff.2
      ⟨hf0 ▸ hfc 0 h0m, eventually_mem_nhdsWithin.mono fun z hz => hfX (mem_image_of_mem f hz)⟩
    exact (h2.comp h1).eventually_mem hZ
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 hev
  have hcont : ContinuousOn (π ∘ f ∘ φ) U :=
    hπ.comp (hfc.comp hφ.continuousOn fun u hu => (hUsub hu).1) fun u hu => (hUsub hu).2
  have hinjU : InjOn (π ∘ f ∘ φ) U := fun u hu v hv h =>
    hφi (hf.1 (hUsub hu).1 (hUsub hv).1 (hinj (hUsub hu).2 (hUsub hv).2 h))
  have hopen := InvarianceOfDomain.invarianceOfDomain 2 (Fin 2 → ℝ) (Fin 2 → ℝ) (by simp) (by simp)
    U _ hUo hcont hinjU
  have hmem : π p ∈ (π ∘ f ∘ φ) '' U := ⟨0, hU0, by simp [hφ0, hf0]⟩
  have hev' : ∀ᶠ t in 𝓝[<] (0 : ℝ), π p + t • Pi.single 1 1 ∈ (π ∘ f ∘ φ) '' U :=
    ((Continuous.tendsto' (by fun_prop) 0 (π p) (by simp)).eventually
      (hopen.mem_nhds hmem)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨u, hu, he⟩, ht⟩ := (hev'.and self_mem_nhdsWithin).exists
  have h1 := congrFun he 1
  simp only [Function.comp_apply, Pi.add_apply, hπp, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, zero_add] at h1
  exact absurd (hge _ (hUsub hu).2) (by rw [h1]; exact not_le.2 ht)

/-- In a triangulated simple polyhedron without boundary there are no tetrahedra. -/
theorem card_le_three {K : Geometry.SimplicialComplex ℝ E}
    (hX : IsClosedPLSimplePolyhedron K.space) {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ 3 := by
  classical
  by_contra hcard
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (n := 4) (s := s) (by omega)
  have ht : t ∈ K.faces := K.down_closed hs hts (Finset.card_pos.1 (by omega))
  let v : Fin 4 → E := fun i => (t.equivFinOfCardEq htc).symm i
  have hv : AffineIndependent ℝ v :=
    (K.indep ht).comp_embedding (t.equivFinOfCardEq htc).symm.toEmbedding
  have hvt : ∀ i, v i ∈ (t : Set E) := fun i => ((t.equivFinOfCardEq htc).symm i).2
  let ψ : (Fin 3 → ℝ) → E := fun u => v 0 + ∑ i, u i • (v i.succ - v 0)
  have hψc : Continuous ψ := by fun_prop
  let W : (Fin 3 → ℝ) → Fin 4 → ℝ := fun u => Fin.cons (1 - ∑ i, u i) u
  have hW1 : ∀ u, ∑ i, W u i = 1 := fun u => by simp [W, Fin.sum_univ_succ]
  have hψW : ∀ u, ψ u = ∑ i, W u i • v i := fun u => by
    simp only [ψ, W, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel
  have hψi : Function.Injective ψ := fun u u' h => by
    have := hv.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := W u - W u')
      (by simp [Finset.sum_sub_distrib, hW1])
      (by simp [sub_smul, Finset.sum_sub_distrib, ← hψW, h])
    funext i
    simpa [W, sub_eq_zero] using this i.succ (Finset.mem_univ _)
  set u₀ : Fin 3 → ℝ := fun _ => 1 / 4 with hu₀
  have hin : ∀ᶠ u in 𝓝 u₀, ψ u ∈ convexHull ℝ (t : Set E) := by
    have hpos : ∀ᶠ u in 𝓝 u₀, ∀ i, 0 ≤ W u i := eventually_all.2 fun i => by
      have hc : Continuous fun u => W u i := by
        induction i using Fin.cases with
        | zero => simp only [W, Fin.cons_zero]; fun_prop
        | succ i => simp only [W, Fin.cons_succ]; fun_prop
      have h0 : 0 < W u₀ i := by
        induction i using Fin.cases with
        | zero => simp [W, u₀]; norm_num
        | succ i => simp [W, u₀]
      exact (hc.continuousAt.eventually (lt_mem_nhds h0)).mono fun u hu => hu.le
    exact hpos.mono fun u hu => hψW u ▸ (convex_convexHull ℝ _).sum_mem (fun i _ => hu i) (hW1 u)
      fun i _ => subset_convexHull ℝ _ (hvt i)
  have hp : ψ u₀ ∈ K.space := K.convexHull_subset_space ht hin.self_of_nhds
  obtain ⟨m, hm, f, hf, hf0, -, hfn⟩ : ∃ m, (m = disc ∨ m = tripleLine ∨ m = vertexCone) ∧
      IsPLPointOfKind K.space m (ψ u₀) := by
    rcases hX.2.2 _ hp with h | h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr (Or.inl rfl), h⟩, ⟨_, Or.inr (Or.inr rfl), h⟩]
  have hmc : IsCompactPolyhedron m := by
    obtain ⟨-, T, hT, hfin, -⟩ := hf
    exact ⟨T, hfin, hT⟩
  have hev : ∀ᶠ u in 𝓝 u₀, ψ u ∈ f '' m :=
    (tendsto_nhdsWithin_iff.2 ⟨hψc.tendsto u₀,
      hin.mono fun u hu => K.convexHull_subset_space ht hu⟩).eventually_mem hfn
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 hev
  let g := Function.invFunOn f m
  have hg : ContinuousOn (g ∘ ψ) U :=
    (hf.continuousOn_invFunOn (GluingSpines.isCompact_of_isCompactPolyhedron hmc)).comp hψc.continuousOn fun u hu => hUsub hu
  have hgi : InjOn (g ∘ ψ) U := fun u hu u' hu' h => hψi (by
    rw [← Function.invFunOn_eq (hUsub hu), ← Function.invFunOn_eq (hUsub hu')]
    exact congrArg f h)
  have hopen := InvarianceOfDomain.invarianceOfDomain 3 (Fin 3 → ℝ) (Fin 3 → ℝ) (by simp) (by simp)
    U _ hUo hg hgi
  have hsub : (g ∘ ψ) '' U ⊆ m := by
    rintro _ ⟨u, hu, rfl⟩
    exact Function.invFunOn_mem (hUsub hu)
  exact Set.notMem_empty _ (interior_model_eq_empty hm ▸
    interior_maximal hsub hopen (mem_image_of_mem _ hU0))

variable [DecidableEq E] [FiniteDimensional ℝ E]

/-- A triangulated simple polyhedron without boundary consists of triangles, at least two at each
edge. -/
theorem triangles_of_isClosedPLSimplePolyhedron {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hX : IsClosedPLSimplePolyhedron K.space) :
    (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) ∧
      ∀ a b : E, a ≠ b → ({a, b} : Finset E) ∈ K.faces →
        2 ≤ {t | t ∈ K.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t}.ncard := by
  have hstar : ∀ {s : Finset E} {p : E}, s ∈ K.faces → p ∈ openFace s → ∀ {t : Finset E},
      (∀ u ∈ K.faces, s ⊆ u → u ⊆ t) →
        convexHull ℝ (t : Set E) ∈ 𝓝[K.space] p := by
    intro s p hs hp t ht
    obtain ⟨U, hU, hpU, hsub⟩ := exists_star_nhds hK hs hp
    refine mem_nhdsWithin.2 ⟨U, hU, hpU, fun y ⟨hyU, hyK⟩ => ?_⟩
    obtain ⟨u, hu, hsu, hyu⟩ := hsub y ⟨hyK, hyU⟩
    exact convexHull_mono (Finset.coe_subset.2 (ht u hu hsu)) (openFace_subset_convexHull u hyu)
  have hcentre : ∀ s ∈ K.faces, ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ openFace s := fun s hs => by
    have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces hs).card_pos
    exact ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hn, by simp [hn.ne'], rfl⟩
  have hno : ∀ (t : Finset E) (f₁ f₂ : E), t ∈ K.faces → (∀ x ∈ t, x = f₁ ∨ x = f₂ ∨
      ∀ y ∈ t, y ≠ f₁ → y ≠ f₂ → y = x) → ∀ s ∈ K.faces, f₂ ∉ s →
        (∀ u ∈ K.faces, s ⊆ u → u ⊆ t) → False := by
    intro t f₁ f₂ ht hthree s hs hf₂ hmax
    set p := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v
    have hp := hcentre s hs
    refine false_of_halfPlane hX (openFace_subset_space hs hp)
      (hstar hs hp hmax) (π := fun x => ![bary K f₁ x, bary K f₂ x]) ?_ ?_
      (fun z hz => by simpa using (bary_spec ht hz).1 f₂) ?_
    · refine (continuousOn_pi.2 fun i => ?_).mono (K.convexHull_subset_space ht)
      fin_cases i
      · simpa using Ends.continuousOn_bary hK f₁
      · simpa using Ends.continuousOn_bary hK f₂
    · intro x hx y hy h
      obtain ⟨-, -, hx1, hxs⟩ := bary_spec ht hx
      obtain ⟨-, -, hy1, hys⟩ := bary_spec ht hy
      have h1 : bary K f₁ x = bary K f₁ y := congrFun h 0
      have h2 : bary K f₂ x = bary K f₂ y := congrFun h 1
      rw [← hxs, ← hys]
      refine Finset.sum_congr rfl fun v hv => congrArg (· • v) ?_
      rcases hthree v hv with rfl | rfl | hv3
      · exact h1
      · exact h2
      · by_cases hv1 : v = f₁
        · exact hv1 ▸ h1
        by_cases hv2 : v = f₂
        · exact hv2 ▸ h2
        have rest : ∀ z, (∀ w ∈ t, w ≠ v → bary K w z = bary K w z) →
            ∑ w ∈ t, bary K w z = bary K v z + ∑ w ∈ t.erase v, bary K w z := fun z _ =>
          (Finset.add_sum_erase _ _ hv).symm
        have heq : ∑ w ∈ t.erase v, bary K w x = ∑ w ∈ t.erase v, bary K w y := by
          refine Finset.sum_congr rfl fun w hw => ?_
          obtain ⟨hwv, hwt⟩ := Finset.mem_erase.1 hw
          by_cases hw1 : w = f₁
          · exact hw1 ▸ h1
          by_cases hw2 : w = f₂
          · exact hw2 ▸ h2
          exact absurd (hv3 w hwt hw1 hw2) hwv
        rw [rest x fun _ _ _ => rfl] at hx1
        rw [rest y fun _ _ _ => rfl] at hy1
        linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (bary_spec hs (openFace_subset_convexHull s hp)).2.1 f₂ hf₂
  have htri : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, hst, ht⟩ := hK.exists_le_maximal hs
    refine ⟨t, ht.prop, ?_, hst⟩
    have hle := card_le_three hX ht.prop
    by_contra hne
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces ht.prop
    obtain ⟨z, hz⟩ : ∃ z, z ∉ t := by
      by_contra! hall
      have : Finite E := Finite.of_injective (fun x : E => (⟨x, hall x⟩ : t))
        fun x y h => congrArg Subtype.val h
      have : Subsingleton E := by
        by_contra hsub
        rw [not_subsingleton_iff_nontrivial] at hsub
        exact (Module.Free.infinite ℝ E).not_finite ‹_›
      exact false_of_halfPlane hX (K.subset_space ht.prop ha) (Z := {a})
        (mem_of_superset self_mem_nhdsWithin fun x _ => Subsingleton.elim x a)
        (π := fun _ => 0) continuousOn_const (subsingleton_singleton.injOn _) (by simp) (by simp)
    refine hno t a z ht.prop (fun x hx => ?_) t ht.prop hz fun u hu htu => (ht.eq_of_le hu htu).ge
    by_cases hxa : x = a
    · exact Or.inl hxa
    refine Or.inr (Or.inr fun y hy hya _ => ?_)
    have hcard : (t.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
    exact Finset.card_le_one.1 hcard y (Finset.mem_erase.2 ⟨hya, hy⟩) x
      (Finset.mem_erase.2 ⟨hxa, hx⟩)
  refine ⟨fun s hs => card_le_three hX hs, htri, fun a b hab hmem => ?_⟩
  have hfin : {t | t ∈ K.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t}.Finite := hK.subset fun t h => h.1
  by_contra hlt
  obtain ⟨t, ht, htc, hsub⟩ := htri _ hmem
  have hmemt : t ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t} :=
    ⟨ht, htc, hsub (by simp), hsub (by simp)⟩
  have huniq : ∀ u ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t}, u = t := fun u hu => by
    by_contra hne
    exact hlt ((Set.one_lt_ncard hfin).2 ⟨u, hu, t, hmemt, hne⟩)
  obtain ⟨z, hz, hzab⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset E).card < t.card by rw [Finset.card_pair hab, htc]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzab
  have hteq : ({a, b, z} : Finset E) = t := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hmemt.2.2.1, hmemt.2.2.2, hz])
    (by rw [htc]; simp [hab, Ne.symm hzab.1, Ne.symm hzab.2])
  refine hno t b z ht (fun x hx => ?_) _ hmem (by simp [hzab.1, hzab.2]) fun u hu hsu => ?_
  · rw [← hteq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine Or.inr (Or.inr fun y hy hyb hyz => ?_)
      rw [← hteq] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [rfl, absurd rfl hyb, absurd rfl hyz]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases (show u.card = 2 ∨ u.card = 3 by
      have h1 := card_le_three hX hu
      have h2 := Finset.card_le_card hsu
      rw [Finset.card_pair hab] at h2
      omega) with h2 | h3
    · rw [← Finset.eq_of_subset_of_card_le hsu (by rw [h2, Finset.card_pair hab])]
      exact hsub
    · exact (huniq u ⟨hu, h3, hsu (by simp), hsu (by simp)⟩).le

end HandleCalculus.Shadow
