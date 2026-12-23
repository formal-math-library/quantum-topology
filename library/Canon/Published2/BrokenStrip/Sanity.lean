/-
Tests for the convergence of strips to a broken holomorphic strip.
-/
import Canon.Lemmas.Links2.BrokenTrajectory.Convergence
import Canon.Published2.BrokenStrip
import Canon.Published2.BrokenTrajectory.Sanity
import Canon.Published2.HolomorphicStrip.Sanity

/-!
# Tests for the convergence of strips to a broken holomorphic strip

* Properties: it is enough that a subsequence converges; the strips may be translated.
* Examples: the constant sequence of a holomorphic strip; in `ℂ²`, a sequence of holomorphic strips
  that breaks into two, and has no other limit.
* Non-examples: constant strips at a point off `Tα ∩ Tβ`; strips that run away; strips that converge
  to a strip that is not holomorphic.
-/

namespace Published2.BrokenStrip.Sanity

open BrokenTrajectory Complex Filter FloerAnalysis HeegaardFloer HolomorphicStrip
  HolomorphicStripSanity Set Topology

open scoped Manifold ContDiff

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X} {x y : X}
  {u : ℕ → ℝ → C(unitInterval, X)} {f : ℝ × ℝ → X}

/-- It is enough that a subsequence has a broken limit. -/
theorem hasBrokenLimit_of_comp {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : HasBrokenLimit I J Tα Tβ (u ∘ φ)) : HasBrokenLimit I J Tα Tβ u := by
  obtain ⟨ψ, hψ, h⟩ := h
  exact ⟨φ ∘ ψ, hφ.comp hψ, h⟩

/-- The strips may be translated, each by its own time. -/
theorem hasBrokenLimit_translate (h : HasBrokenLimit I J Tα Tβ u) (c : ℕ → ℝ) :
    HasBrokenLimit I J Tα Tβ fun n t => u n (t + c n) := by
  obtain ⟨φ, hφ, k, x, w, hx, hw, h1, h2, τ, h3, h4, h5, h6⟩ := h
  refine ⟨φ, hφ, k, x, w, hx, hw, h1, h2, fun i n => τ i n - c (φ n), fun i j hij => ?_, by simp,
    fun i t => ?_, fun i U hU => ?_⟩
  · simpa using h3 i j hij
  · refine (h5 i t).congr fun p => ?_
    simp [add_assoc]
  · obtain ⟨T, hT⟩ := h6 i U hU
    refine ⟨T, hT.mono fun n hn t _ h h' => hn _ trivial (fun j hj => ?_) fun j hj => ?_⟩
    · linarith [h j hj]
    · linarith [h' j hj]

/-- The constant strips at a point have a broken limit if and only if it is an intersection point:
the limit has no components. -/
theorem hasBrokenLimit_point_iff [T2Space X] :
    HasBrokenLimit I J Tα Tβ (fun _ _ => .const _ x) ↔ x ∈ Tα ∩ Tβ := by
  constructor
  · rintro ⟨φ, hφ, k, y, w, hy, -, h⟩
    obtain ⟨rfl, -⟩ := BrokenTrajectory.Sanity.components_unique
      (BrokenTrajectory.Sanity.const_zero (ContinuousMap.const unitInterval x)) h
    obtain ⟨-, -, τ, -, -, -, h6⟩ := h
    by_contra hx
    have hne : ContinuousMap.const unitInterval (y 0) ≠ .const _ x := fun he => by
      have h0 : y 0 = x := ContinuousMap.congr_fun he 0
      exact hx (h0 ▸ hy 0)
    obtain ⟨T, hT⟩ := h6 0 _ (isOpen_compl_singleton.mem_nhds hne)
    obtain ⟨n, hn⟩ := hT.exists
    exact hn 0 trivial nofun nofun rfl
  · refine fun hx => ⟨id, strictMono_id, 0, fun _ => x, ![], fun _ => hx, nofun, ?_⟩
    have e : (fun _ : Fin 1 => ContinuousMap.const unitInterval x) = ![.const _ x] :=
      funext (Fin.forall_fin_one.2 rfl)
    exact e ▸ BrokenTrajectory.Sanity.const_zero (ContinuousMap.const unitInterval x)

/-- The path of arcs of a function that is continuous on the closed strip. -/
def arcs (f : ℝ × ℝ → X) (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) (t : ℝ) : C(unitInterval, X) where
  toFun s := f (s, t)
  continuous_toFun := hf.comp_continuous (by fun_prop) fun s => ⟨s.2, trivial⟩

/-- It is continuous. -/
theorem continuous_arcs (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) : Continuous (arcs f hf) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| hf.comp_continuous
    (f := fun p : ℝ × unitInterval => ((p.2 : ℝ), p.1)) (by fun_prop) fun p => ⟨p.2.2, trivial⟩

/-- A limit of the function that is uniform in `s` is a limit of the arcs. -/
theorem tendsto_arcs (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) {l : Filter ℝ}
    (h : Tendsto f (comap Prod.snd l ⊓ 𝓟 (Icc 0 1 ×ˢ univ)) (𝓝 x)) :
    Tendsto (arcs f hf) l (𝓝 (.const _ x)) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hm => ?_
  obtain rfl | ⟨s, hs⟩ := K.eq_empty_or_nonempty
  · exact .of_forall fun t => mapsTo_empty _ _
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff.1 (h (hU.mem_nhds (hm hs)))
    obtain ⟨C, hC, hCA⟩ := mem_comap.1 hA
    filter_upwards [hC] with t ht s _
    exact (hAB.symm ▸ ⟨hCA ht, hB ⟨s.2, trivial⟩⟩ : ((s : ℝ), t) ∈ f ⁻¹' U)

/-- The arcs are a holomorphic strip if and only if the function is one. -/
theorem isStripBetween_arcs_iff (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) :
    IsStripBetween I J Tα Tβ x y (Icc 0 1 ×ˢ univ)
        (fun p => arcs f hf p.2 (projIcc 0 1 zero_le_one p.1)) ↔
      IsStripBetween I J Tα Tβ x y (Icc 0 1 ×ˢ univ) f :=
  isStripBetween_congr fun p hp => by simp [arcs, projIcc_of_mem zero_le_one hp.1]

/-- **Example.** The constant sequence of a holomorphic strip between intersection points, which is
not constant, converges to it. -/
theorem hasBrokenLimit_const (hf : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (h : IsStripBetween I J Tα Tβ x y (Icc 0 1 ×ˢ univ) f) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (hc : ∃ s t, arcs f hf s ≠ arcs f hf t) : HasBrokenLimit I J Tα Tβ fun _ => arcs f hf := by
  refine ⟨id, strictMono_id, 1, ![x, y], ![arcs f hf], Fin.forall_fin_two.2 ⟨hx, hy⟩,
    Fin.forall_fin_one.2 ((isStripBetween_arcs_iff hf).2 h), ?_⟩
  have e : (fun i => ContinuousMap.const unitInterval (![x, y] i)) = ![.const _ x, .const _ y] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [e]
  exact convergesToBroken_const (continuous_arcs hf) (tendsto_arcs hf h.2.1)
    (tendsto_arcs hf h.2.2) hc

end Manifold

section Plane

/-- The set of the right half of the unit circle. -/
abbrev rightArc : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.re}

/-- The left half of the unit circle. -/
abbrev leftArc : Set ℂ := {z | ‖z‖ = 1 ∧ z.re ≤ 0}

/-- Multiplication by `i` on the tangent spaces of `ℂ²`. -/
noncomputable def squareStructure :
    ℝ → ∀ p : ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) p :=
  fun _ _ => (I • ContinuousLinearMap.id ℝ (ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ)

/-- Two holomorphic strips in the plane are one in `ℂ²`. -/
theorem isStripBetween_prod {A B : Set ℂ} {x y x' y' : ℂ} {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℂ}
    (hf : IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) A B x y U f)
    (hg : IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) A B x' y' U g) :
    IsStripBetween 𝓘(ℝ, ℂ × ℂ) squareStructure (A ×ˢ A) (B ×ˢ B) (x, x') (y, y') U
      fun p => (f p, g p) := by
  obtain ⟨⟨hU, hfs, hfe⟩, hfb, hft⟩ := hf
  obtain ⟨⟨-, hgs, hge⟩, hgb, hgt⟩ := hg
  have hfs' := contMDiffOn_iff_contDiffOn.1 hfs
  have hgs' := contMDiffOn_iff_contDiffOn.1 hgs
  refine ⟨⟨hU, contMDiffOn_iff_contDiffOn.2 (hfs'.prodMk hgs'), fun p hp => ⟨?_, fun h => ?_,
    fun h => ?_⟩⟩, hfb.prodMk_nhds hgb, hft.prodMk_nhds hgt⟩
  · have h1 := (hfe p hp).1
    have h2 := (hge p hp).1
    rw [mfderivWithin_eq_fderivWithin] at h1 h2 ⊢
    rw [DifferentiableWithinAt.fderivWithin_prodMk (hfs'.differentiableOn (by simp) p hp)
      (hgs'.differentiableOn (by simp) p hp) (hU p hp)]
    exact Prod.ext h1 h2
  · exact ⟨(hfe p hp).2.1 h, (hge p hp).2.1 h⟩
  · exact ⟨(hfe p hp).2.2 h, (hge p hp).2.2 h⟩

/-- A point of both subsets is a constant strip. -/
theorem isStripBetween_point {A B : Set ℂ} {x : ℂ} (hx : x ∈ A ∩ B) :
    IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) A B x x (Icc 0 1 ×ˢ univ) fun _ => x := by
  refine ⟨⟨(uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ, contMDiffOn_const, fun p hp =>
    ⟨?_, fun _ => hx.1, fun _ => hx.2⟩⟩, tendsto_const_nhds, tendsto_const_nhds⟩
  have h : (0 : ℂ) + I * 0 = 0 := by simp
  rw [mfderivWithin_const]
  exact h

open scoped Pointwise in
/-- A translate of a holomorphic strip in the plane is one. -/
theorem isStripBetween_translate {A B : Set ℂ} {x y : ℂ} {f : ℝ × ℝ → ℂ}
    (hf : IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) A B x y (Icc 0 1 ×ˢ univ) f)
    (c : ℝ) :
    IsStripBetween 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) A B x y (Icc 0 1 ×ˢ univ)
      fun p => f (p + (0, c)) := by
  obtain ⟨⟨hU, hfs, hfe⟩, hfb, hft⟩ := hf
  have hm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p + (0, c) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨by simpa using hp.1, trivial⟩
  have hs : ((0, c) : ℝ × ℝ) +ᵥ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = Icc 0 1 ×ˢ univ := by
    ext p
    simp [mem_vadd_set_iff_neg_vadd_mem]
  have hl : ∀ {l : Filter ℝ}, Tendsto (fun t => t + c) l l →
      Tendsto (fun p : ℝ × ℝ => p + (0, c)) (comap Prod.snd l ⊓ 𝓟 (Icc 0 1 ×ˢ univ))
        (comap Prod.snd l ⊓ 𝓟 (Icc 0 1 ×ˢ univ)) := fun {l} h => by
    have h' : Tendsto (Prod.snd ∘ fun p : ℝ × ℝ => p + (0, c)) (comap Prod.snd l) l :=
      h.comp tendsto_comap
    exact tendsto_inf.2 ⟨(tendsto_comap_iff.2 h').mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right hm)⟩
  refine ⟨⟨hU, contMDiffOn_iff_contDiffOn.2 ((contMDiffOn_iff_contDiffOn.1 hfs).comp
    (contDiff_id.add contDiff_const).contDiffOn hm), fun p hp => ⟨?_, fun h => ?_, fun h => ?_⟩⟩,
    hfb.comp (hl (tendsto_atBot_add_const_right _ c tendsto_id)),
    hft.comp (hl (tendsto_atTop_add_const_right _ c tendsto_id))⟩
  · have h1 := (hfe _ (hm p hp)).1
    rw [mfderivWithin_eq_fderivWithin] at h1 ⊢
    rw [fderivWithin_comp_add_right, hs]
    exact h1
  · exact (hfe _ (hm p hp)).2.1 (by simpa using h)
  · exact (hfe _ (hm p hp)).2.2 (by simpa using h)

/-- The closed unit disk as a path of arcs from `-i` to `i`. -/
noncomputable def disc : ℝ → C(unitInterval, ℂ) :=
  arcs (stripForm ModelDisk.incl) isStripBetween_incl.1.2.1.continuousOn

/-- It leads from `-i` to `i`. -/
theorem tendsto_disc : Tendsto disc atBot (𝓝 (.const _ (-I))) ∧
    Tendsto disc atTop (𝓝 (.const _ I)) :=
  ⟨tendsto_arcs _ isStripBetween_incl.2.1, tendsto_arcs _ isStripBetween_incl.2.2⟩

/-- It is not constant. -/
theorem exists_disc_ne : ∃ s t, disc s ≠ disc t := by
  by_contra! h
  have h1 : disc = fun _ => disc 0 := funext fun t => h t 0
  obtain ⟨h2, h3⟩ := tendsto_disc
  rw [h1, tendsto_const_nhds_iff] at h2 h3
  have h4 : -I = I := ContinuousMap.congr_fun (h2.symm.trans h3) 0
  exact I_ne_zero (self_eq_neg.1 h4.symm)

/-- **Example.** The disk, as a constant sequence of strips. -/
theorem hasBrokenLimit_disc :
    HasBrokenLimit 𝓘(ℝ, ℂ) (ModuliSanity.mulStructure I) rightArc leftArc fun _ => disc :=
  hasBrokenLimit_const _ isStripBetween_incl (by simp) (by simp) exists_disc_ne

/-- The pair of the disk and of the disk translated by `n`, a sequence of strips in `ℂ²`. -/
noncomputable def pair (n : ℕ) (t : ℝ) : C(unitInterval, ℂ × ℂ) := (disc t).prodMk (disc (t - n))

/-- They are holomorphic strips from `(-i, -i)` to `(i, i)`. -/
theorem isStripBetween_pair (n : ℕ) :
    IsStripBetween 𝓘(ℝ, ℂ × ℂ) squareStructure (rightArc ×ˢ rightArc) (leftArc ×ˢ leftArc)
      (-I, -I) (I, I) (Icc 0 1 ×ˢ univ) fun p => pair n p.2 (projIcc 0 1 zero_le_one p.1) := by
  refine (isStripBetween_congr fun p hp => ?_).1 (isStripBetween_prod isStripBetween_incl
    (isStripBetween_translate isStripBetween_incl (-n)))
  have h : p + (0, -(n : ℝ)) = (p.1, p.2 - n) := Prod.ext (by simp) (by simp [sub_eq_add_neg])
  simp [pair, disc, arcs, projIcc_of_mem zero_le_one hp.1, h]

/-- The sequence breaks at `(i, -i)`. -/
theorem convergesToBroken_pair : ConvergesToBroken (fun _ => univ) pair
    ![.const _ (-I, -I), .const _ (I, -I), .const _ (I, I)]
    ![fun t => (disc t).prodMk (.const _ (-I)), fun t => .prodMk (.const _ I) (disc t)] := by
  have h := (convergesToBroken_prod (continuous_arcs _) (continuous_arcs _)
    tendsto_disc.1 tendsto_disc.2 tendsto_disc.1 tendsto_disc.2 exists_disc_ne exists_disc_ne).map
    (F := fun p : C(unitInterval, ℂ) × C(unitInterval, ℂ) => p.1.prodMk p.2)
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      simp only [Function.uncurry_def, ContinuousMap.prod_eval]
      fun_prop))
    fun p q hpq => Prod.ext (ContinuousMap.ext fun s => congrArg Prod.fst
      (ContinuousMap.congr_fun hpq s)) (ContinuousMap.ext fun s => congrArg Prod.snd
      (ContinuousMap.congr_fun hpq s))
  convert h using 1
  · rfl
  · exact funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
  · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- **Example.** A sequence of holomorphic strips in `ℂ²` that breaks into two. -/
theorem hasBrokenLimit_pair : HasBrokenLimit 𝓘(ℝ, ℂ × ℂ) squareStructure (rightArc ×ˢ rightArc)
    (leftArc ×ˢ leftArc) pair := by
  refine ⟨id, strictMono_id, 2, ![(-I, -I), (I, -I), (I, I)],
    ![fun t => (disc t).prodMk (.const _ (-I)), fun t => .prodMk (.const _ I) (disc t)],
    Fin.forall_fin_succ.2 ⟨by simp, Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
  · refine (isStripBetween_congr fun p hp => ?_).1 (isStripBetween_prod isStripBetween_incl
      (isStripBetween_point (x := -I) (by simp)))
    simp [disc, arcs, projIcc_of_mem zero_le_one hp.1]
  · refine (isStripBetween_congr fun p hp => ?_).1 (isStripBetween_prod
      (isStripBetween_point (x := I) (by simp)) isStripBetween_incl)
    simp [disc, arcs, projIcc_of_mem zero_le_one hp.1]
  · have e : (fun i => ContinuousMap.const unitInterval (![(-I, -I), (I, -I), (I, I)] i)) =
        ![.const _ (-I, -I), .const _ (I, -I), .const _ (I, I)] :=
      funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
    rw [e]
    exact convergesToBroken_pair

/-- All limits of its subsequences have two components. -/
theorem card_eq_two {φ : ℕ → ℕ} (hφ : StrictMono φ) {k : ℕ}
    {g : Fin (k + 1) → C(unitInterval, ℂ × ℂ)} {w : Fin k → ℝ → C(unitInterval, ℂ × ℂ)}
    (h : ConvergesToBroken (fun _ => univ) (pair ∘ φ) g w) : k = 2 :=
  (BrokenTrajectory.Sanity.components_unique (convergesToBroken_pair.comp hφ) h).1

/-- **Non-example.** The constant strips at a point that is not in both subsets have no broken
limit. -/
theorem not_hasBrokenLimit_zero
    (J : ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p) :
    ¬HasBrokenLimit 𝓘(ℝ, ℂ) J {0} {1} fun _ _ => .const _ 0 := fun h =>
  zero_ne_one (hasBrokenLimit_point_iff.1 h).2

/-- **Non-example.** Constant strips that run away have no broken limit. -/
theorem not_hasBrokenLimit_natCast
    (J : ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p) :
    ¬HasBrokenLimit 𝓘(ℝ, ℂ) J univ univ fun n _ => .const _ (n : ℂ) := by
  rintro ⟨φ, hφ, k, x, w, -, -, -, -, τ, -, -, -, h⟩
  have hU : {f : C(unitInterval, ℂ) | ‖f 0‖ < ‖x 0‖ + 1} ∈ 𝓝 (ContinuousMap.const _ (x 0)) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  obtain ⟨T, hT⟩ := h 0 _ hU
  obtain ⟨n, hn, hn'⟩ := (hT.and (eventually_ge_atTop ⌈‖x 0‖ + 1⌉₊)).exists
  obtain ⟨t, ht⟩ := (finite_range fun j => τ j n - T).bddBelow
  have h1 : ‖((φ n : ℕ) : ℂ)‖ < ‖x 0‖ + 1 :=
    hn t trivial nofun fun j _ => ht (mem_range_self j)
  rw [norm_natCast] at h1
  have h2 : (n : ℝ) ≤ φ n := Nat.cast_le.2 (hφ.le_apply (x := n))
  linarith [Nat.ceil_le.1 hn']

/-- **Non-example.** The strip `arctan t` in the plane, as a constant sequence: the limit would be a
translate of it, but this is not holomorphic. -/
theorem not_hasBrokenLimit_arctan : ¬HasBrokenLimit 𝓘(ℝ, ℂ) (X := ℂ)
    (fun _ _ => (I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) univ univ
      fun _ t => .const _ (Real.arctan t : ℂ) := by
  have hc : Continuous fun x : ℂ => ContinuousMap.const unitInterval x :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      simp only [Function.uncurry_def, ContinuousMap.const_apply]
      fun_prop)
  have hd : ∃ s t : ℝ, ContinuousMap.const unitInterval (Real.arctan s : ℂ) ≠
      .const _ (Real.arctan t : ℂ) := ⟨0, 1, fun h => by
    have := Real.arctan_injective (ofReal_injective (ContinuousMap.congr_fun h 0))
    norm_num at this⟩
  rintro ⟨φ, hφ, k, x, w, -, hw, h⟩
  have h0 := convergesToBroken_const (hc.comp (continuous_ofReal.comp Real.continuous_arctan))
    ((hc.comp continuous_ofReal).continuousAt.tendsto.comp
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot))
    ((hc.comp continuous_ofReal).continuousAt.tendsto.comp
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)) hd
  obtain ⟨rfl, h1⟩ := BrokenTrajectory.Sanity.components_unique h0 h
  obtain ⟨c, hc⟩ := h1 0
  have h2 := (isStripBetween_congr (g := fun p => ((Real.arctan (p.2 + c) : ℝ) : ℂ)) fun p _ =>
    ContinuousMap.congr_fun (hc p.2) _).1 (hw 0)
  have h3 := (h2.1.2.2 (0, 0) (by simp)).1
  have h4 : HasFDerivAt (fun p : ℝ × ℝ => ((Real.arctan (p.2 + c) : ℝ) : ℂ))
      (ofRealCLM.comp ((1 / (1 + (0 + c) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) := by
    have h : HasFDerivAt (fun p : ℝ × ℝ => p.2 + c) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd.add_const c
    have h' := (Real.hasDerivAt_arctan (0 + c)).comp_hasFDerivAt ((0, 0) : ℝ × ℝ) h
    exact ofRealCLM.hasFDerivAt.comp ((0, 0) : ℝ × ℝ) h'
  rw [show mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun p : ℝ × ℝ => ((Real.arctan (p.2 + c) : ℝ) : ℂ))
    (Icc 0 1 ×ˢ univ) (0, 0) = _ from mfderivWithin_strip h4 (by simp)] at h3
  have h5 : ((1 / (1 + (0 + c) ^ 2) * 0 : ℝ) : ℂ) + I * ((1 / (1 + (0 + c) ^ 2) * 1 : ℝ) : ℂ) = 0 :=
    h3
  have h6 := congrArg im h5
  rw [mul_zero, mul_one, ofReal_zero, zero_add, I_mul_im, ofReal_re, zero_im] at h6
  have : 0 < 1 + (0 + c) ^ 2 := by positivity
  exact (one_div_pos.2 this).ne' h6

end Plane

end Published2.BrokenStrip.Sanity
