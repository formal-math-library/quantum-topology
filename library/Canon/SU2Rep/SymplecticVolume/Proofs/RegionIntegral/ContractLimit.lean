/-
The limit of the averages over the letters of a cut, weighted at its relations.
-/
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.HandleLimit
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.LoopStep
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.MergePull

/-!
# The weighted averages of a cut tend to the integral against the Liouville measure

The faces of a cut merge along the tree, the weights to their convolutions, and the other edges
become handles, until one face of handles is left, whose averages are known.

## Main statements

* `ConjectureProofs.SymplecticVolume.tendsto_integral_cut`: the limit.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SU2Rep

noncomputable section

namespace ConjectureProofs.SymplecticVolume

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

variable {α κ : Type*} {c u : κ → α}

/-- A relation only sees the letters of the faces. -/
theorem faceVal_congr {M : Type*} [Group M] {Fs : List (Face α κ)} {F : Face α κ} (hF : F ∈ Fs)
    {x y : α → M} (h : ∀ a, Letter c u Fs a → x a = y a) : faceVal c u x F = faceVal c u y F := by
  have hl := letter_of_mem (c := c) (u := u) hF
  rw [faceVal, faceVal, handlesVal_congr fun p hp =>
    ⟨h _ (hl.1 _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
      h _ (hl.1 _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩,
    sidesVal_congr fun s hs => ⟨h _ (hl.2 s hs).1, h _ (hl.2 s hs).2⟩]

/-- Admissibility does not see from which side the first face is seen. -/
theorem IsAdmissible.flip_head {M X : Type*} [Group M] {V : Face α κ} {rest : List (Face α κ)}
    {φ : (α → M) → X} (h : IsAdmissible c u (V :: rest) φ) :
    IsAdmissible c u (V.flip :: rest) φ where
  congr x y hxy := h.congr x y fun a ha => hxy a (by
    simpa only [Letter, List.flatMap_cons, List.mem_append, V.handleLetters_flip.mem_iff,
      V.ends_flip.mem_iff] using ha)
  gauge F hF k x := by
    rcases List.mem_cons.1 hF with rfl | hF
    · refine Eq.trans (congrArg φ ?_) (h.gauge V List.mem_cons_self k x)
      funext a
      have hl : LeftLetter c u V.flip a ↔ LeftLetter c u V a :=
        or_congr V.handleLetters_flip.mem_iff (or_congr
          (exists_congr fun _ => and_congr_left' V.ends_flip.mem_iff)
          (exists_congr fun _ => and_congr_left' V.ends_flip.mem_iff))
      have hr : RightLetter c u V.flip a ↔ RightLetter c u V a :=
        or_congr V.handleLetters_flip.mem_iff
          (exists_congr fun _ => and_congr_left' V.ends_flip.mem_iff)
      simp only [SymplecticVolume.gauge, gaugeLeft, gaugeRight]
      rw [propext hl, propext hr]
    · exact h.gauge F (List.mem_cons_of_mem _ hF) k x

variable {Γ : Type*} [Group Γ] [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [Fintype α] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
  [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ] {g : ℕ} {a₀ b₀ : Fin g → Γ}

/-- The averages weighted at the relations of faces with weights tend to a multiple of the
integral against the Liouville measure, for the admissible functions. -/
def HasCutLimit (c u : κ → α) (g : ℕ) (Γ : Type*) [Group Γ] [MeasurableSpace (RepSpace Γ)]
    [BorelSpace (RepSpace Γ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
    (Fs : List (Face α κ × (ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ))) : Prop :=
  ∀ val : α → Γ, IsCut c u val g (Fs.map Prod.fst) →
    (∀ p ∈ Fs, IsApproxUnit atTop μ p.2 ∧ ∀ n k z, p.2 n (k * z * k⁻¹) = p.2 n z) →
    ∀ G : C(α → (specialUnitaryGroup (Fin 2) ℂ), ℝ), IsAdmissible c u (Fs.map Prod.fst) G →
    ∀ F : C(RepSpace Γ, ℝ), (∀ ρ, F (RepSpace.mk ρ) = G fun a => ρ (val a)) →
      Tendsto (fun n => ∫ x, (Fs.map fun p => p.2 n (faceVal c u x p.1)).prod * G x
          ∂Measure.pi fun _ : α => μ) atTop
        (𝓝 (volumeFactor g * ∫ q, F q ∂liouvilleMeasure g Γ))

variable (hinj : Function.Injective (Sum.elim c u))

include hinj in
/-- **Merging two faces.** The limit for the merged faces gives that for the faces before. -/
theorem HasCutLimit.of_merge {V W : Face α κ} {χ₁ χ₂ : ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    {pre post : List (Face α κ × (ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ))}
    {A B C D : List (κ × Bool × Bool)} {e : κ}
    {b d : Bool} (hV : V.sides = A ++ (e, b, d) :: B) (hW : W.sides = C ++ (e, !b, !d) :: D)
    (ih : HasCutLimit c u g Γ μ
      (pre ++ (mergedFace V W A B C D, fun n => convUnit μ (χ₁ n) (χ₂ n)) :: post))
    {val : α → Γ} (hu : val (u e) = 1)
    (hcut : IsCut c u val g (V :: (pre.map Prod.fst ++ W :: post.map Prod.fst)))
    (hχ : ∀ p ∈ (V, χ₁) :: (pre ++ (W, χ₂) :: post),
      IsApproxUnit atTop μ p.2 ∧ ∀ n k z, p.2 n (k * z * k⁻¹) = p.2 n z)
    (G : C(α → (specialUnitaryGroup (Fin 2) ℂ), ℝ))
    (hG : IsAdmissible c u (V :: (pre.map Prod.fst ++ W :: post.map Prod.fst)) G)
    (F : C(RepSpace Γ, ℝ)) (hF : ∀ ρ, F (RepSpace.mk ρ) = G fun a => ρ (val a)) :
    Tendsto (fun n => ∫ x, (((V, χ₁) :: (pre ++ (W, χ₂) :: post)).map
        fun p => p.2 n (faceVal c u x p.1)).prod * G x ∂Measure.pi fun _ : α => μ) atTop
      (𝓝 (volumeFactor g * ∫ q, F q ∂liouvilleMeasure g Γ)) := by
  set M := mergedFace V W A B C D
  set ψ : ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ := fun n => convUnit μ (χ₁ n) (χ₂ n) with hψ
  set μ' := Measure.pi fun _ : α => μ
  have hwf := hcut.wellFormed
  obtain ⟨hχ₁, hc₁⟩ : IsApproxUnit atTop μ χ₁ ∧ ∀ n k z, χ₁ n (k * z * k⁻¹) = χ₁ n z :=
    hχ (V, χ₁) List.mem_cons_self
  obtain ⟨hχ₂, hc₂⟩ : IsApproxUnit atTop μ χ₂ ∧ ∀ n k z, χ₂ n (k * z * k⁻¹) = χ₂ n z :=
    hχ (W, χ₂) (by simp)
  have hchi' : ∀ p ∈ pre ++ (M, ψ) :: post,
      IsApproxUnit atTop μ p.2 ∧ ∀ n k z, p.2 n (k * z * k⁻¹) = p.2 n z := by
    intro p hp
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · exact hχ p (by simp [hp])
    · exact ⟨isApproxUnit_convUnit μ hχ₁ hχ₂, fun n => convUnit_conj μ (hχ₁.continuous n)
        (hχ₂.continuous n) (hc₁ n) (hc₂ n)⟩
    · exact hχ p (by simp [hp])
  have hfst : (pre ++ (M, ψ) :: post).map Prod.fst =
      pre.map Prod.fst ++ M :: post.map Prod.fst := by simp
  have hcut' := hcut.contract hV hW hu
  -- the function after the merge
  set f : (α → (specialUnitaryGroup (Fin 2) ℂ)) → (specialUnitaryGroup (Fin 2) ℂ) → ℝ :=
    fun x z => G (mergePull c u V A B C e d z x) with hf
  have hfc : Continuous f.uncurry := G.continuous.comp continuous_mergePull
  let G' : C(α → (specialUnitaryGroup (Fin 2) ℂ), ℝ) :=
    ⟨fun x => f x 1, (hfc.comp (continuous_id.prodMk (continuous_const (y := 1))) :)⟩
  have hG' : IsAdmissible c u (pre.map Prod.fst ++ M :: post.map Prod.fst) G' :=
    hG.comp_mergePull hinj hV hW hwf
  have hF' : ∀ ρ, F (RepSpace.mk ρ) =
      G' fun a => ρ (conjHandles V (fun x => sidesVal c u x (C ++ B)) val a) := fun ρ => by
    rw [hF]
    refine congrArg G (funext fun a => ?_)
    rw [← map_one ρ, ← map_mergePull, mergePull_val hinj hV hW hu hcut]
  have hlim := ih _ (hfst ▸ hcut') hchi' G' (hfst ▸ hG') F hF'
  have hlim1 := ih _ (hfst ▸ hcut') hchi' 1 ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ 1 fun _ => rfl
  -- the other weights
  set R : ℕ → (α → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ :=
    fun n x => ((pre ++ post).map fun p => p.2 n (faceVal c u x p.1)).prod with hR
  have hrest : ∀ p ∈ pre ++ post, p ∈ (V, χ₁) :: (pre ++ (W, χ₂) :: post) := fun p hp => by
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  have hmemfst : ∀ p ∈ pre ++ post, p.1 ∈ pre.map Prod.fst ++ post.map Prod.fst := fun p hp => by
    rw [← List.map_append]
    exact List.mem_map_of_mem hp
  have hmemL : ∀ p ∈ pre ++ post, p.1 ∈ V :: (pre.map Prod.fst ++ W :: post.map Prod.fst) :=
    fun p hp => by
      have := hmemfst p hp
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
  have hne : ∀ p ∈ pre ++ post, p.1 ≠ V := fun p hp h => by
    have hnd := hwf.nodup_ends
    rw [List.flatMap_cons, List.nodup_append] at hnd
    have hb : (e, b) ∈ V.ends := (Face.mem_ends _).2 ⟨d, by simp [hV]⟩
    refine hnd.2.2 (e, b) hb (e, b) (List.mem_flatMap.2 ⟨p.1, ?_, h ▸ hb⟩) rfl
    have := hmemfst p hp
    simp only [List.mem_append, List.mem_cons] at this ⊢
    tauto
  have hRc : ∀ n, Continuous (R n) := fun n => continuous_list_prod _ fun p hp =>
    ((hχ p (hrest p hp)).1.continuous n).comp (continuous_faceVal p.1)
  have hR0 : ∀ n x, 0 ≤ R n x := fun n x => List.prod_nonneg fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (hχ p (hrest p hp)).1.nonneg n _
  have hRd : ∀ n (x y : α → (specialUnitaryGroup (Fin 2) ℂ)),
      (∀ a, Letter c u (pre.map Prod.fst ++ post.map Prod.fst) a → x a = y a) → R n x = R n y :=
    fun n x y h => congrArg List.prod (List.map_congr_left fun p hp => by
      rw [faceVal_congr (hmemfst p hp) h])
  have hRg : ∀ n k x, R n (gauge c u V k x) = R n x := fun n k x =>
    congrArg List.prod (List.map_congr_left fun p hp => by
      rw [hwf.faceVal_gauge hinj List.mem_cons_self (hmemL p hp), if_neg (hne p hp)])
  have hI : ∀ n x, (((V, χ₁) :: (pre ++ (W, χ₂) :: post)).map
      fun p => p.2 n (faceVal c u x p.1)).prod * G x =
        χ₁ n (faceVal c u x V) * (χ₂ n (faceVal c u x W) * (R n x * G x)) := fun n x => by
    simp only [hR, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
    ring
  have hJ : ∀ (G₀ : (α → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ) n x,
      ((pre ++ (M, ψ) :: post).map fun p => p.2 n (faceVal c u x p.1)).prod * G₀ x =
        ψ n (faceVal c u x M) * (R n x * G₀ x) := fun G₀ n x => by
    simp only [hR, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
    ring
  simp only [hJ] at hlim hlim1
  simp only [ContinuousMap.one_apply, mul_one] at hlim1
  set L₁ := volumeFactor g * ∫ _q : RepSpace Γ, (1 : ℝ) ∂liouvilleMeasure g Γ
  have hdiff : Tendsto (fun n =>
      ∫ x, χ₁ n (faceVal c u x V) * (χ₂ n (faceVal c u x W) * (R n x * G x)) ∂μ' -
        ∫ x, ψ n (faceVal c u x M) * (R n x * G' x) ∂μ') atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε' := ε / (2 * (|L₁| + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    filter_upwards [hχ₁.eventually_eq_zero _ (eventually_abs_sub_le hfc hε'0),
      (Metric.tendsto_nhds.1 hlim1) 1 one_pos] with n hn hn1
    rw [Real.dist_eq, sub_zero]
    refine (abs_integral_merge_le μ hinj hV hW hwf (hχ₁.continuous n) (hχ₂.continuous n)
      (hχ₁.nonneg n) (hχ₂.nonneg n) (hc₁ n) (hc₂ n) (hRc n) (hR0 n) G.continuous (hRd n)
      (hRg n) (hG.gauge V List.mem_cons_self) (ε := ε') fun z hz => ?_).trans_lt ?_
    · by_contra hc
      exact hz (hn z hc)
    · rw [Real.dist_eq, abs_lt] at hn1
      calc ε' * _ ≤ ε' * (|L₁| + 1) := mul_le_mul_of_nonneg_left
              (le_trans (sub_lt_iff_lt_add.1 hn1.2).le (by linarith [le_abs_self L₁])) hε'0.le
        _ = ε / 2 := by rw [hε']; field_simp
        _ < ε := half_lt_self hε
  have h := hlim.add hdiff
  simp only [add_zero] at h
  refine h.congr fun n => ?_
  simp only [hI]
  exact add_sub_cancel _ _

include hinj in
/-- **The weighted averages of a cut tend to the integral against the Liouville measure.** -/
theorem tendsto_integral_cut (hab : IsStandardGenerators a₀ b₀) (hg : 2 ≤ g)
    {Fs : List (Face α κ × (ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ))} {val : α → Γ}
    (hcut : IsCut c u val g (Fs.map Prod.fst))
    (hχ : ∀ p ∈ Fs, IsApproxUnit atTop μ p.2 ∧ ∀ n k z, p.2 n (k * z * k⁻¹) = p.2 n z)
    (G : C(α → (specialUnitaryGroup (Fin 2) ℂ), ℝ)) (hG : IsAdmissible c u (Fs.map Prod.fst) G)
    (F : C(RepSpace Γ, ℝ))
    (hF : ∀ ρ, F (RepSpace.mk ρ) = G fun a => ρ (val a)) :
    Tendsto (fun n => ∫ x, (Fs.map fun p => p.2 n (faceVal c u x p.1)).prod * G x
        ∂Measure.pi fun _ : α => μ) atTop
      (𝓝 (volumeFactor g * ∫ q, F q ∂liouvilleMeasure g Γ)) := by
  suffices h : ∀ (N : ℕ) (Fs : List (Face α κ × (ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ))),
      Fs.length + ((Fs.map Prod.fst).flatMap Face.ends).length = N → HasCutLimit c u g Γ μ Fs from
    h _ Fs rfl val hcut hχ G hG F hF
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Fs hN val hcut hχ G hG F hF
  have ih' : ∀ Fs' : List (Face α κ × (ℕ → (specialUnitaryGroup (Fin 2) ℂ) → ℝ)),
      Fs'.length + ((Fs'.map Prod.fst).flatMap Face.ends).length < N →
      HasCutLimit c u g Γ μ Fs' := fun Fs' h => ih _ h Fs' rfl
  rcases Fs with _ | ⟨⟨V, χ₁⟩, rest⟩
  · exact absurd rfl hcut.ne_nil
  simp only [List.map_cons] at hcut hG hN
  obtain ⟨hχ₁, hc₁⟩ : IsApproxUnit atTop μ χ₁ ∧ ∀ n k z, χ₁ n (k * z * k⁻¹) = χ₁ n z :=
    hχ (V, χ₁) List.mem_cons_self
  rcases hcut.tree.1 with hnil | ⟨e, b, hu, heV, heW⟩
  · -- one face
    obtain rfl : rest = [] := List.map_eq_nil_iff.1 hnil
    simp only [List.map_nil] at hcut hG hN
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rcases hV : V.sides with _ | ⟨⟨e, b, d⟩, sides⟩
    · exact tendsto_integral_faceVal_of_sides_eq_nil μ hab hg hcut hV hχ₁ hc₁ G hG F hF
    obtain ⟨d', hd'⟩ : ∃ d', (e, !b, d') ∈ sides := by
      have h : (e, b) ∈ [V].flatMap Face.ends :=
        mem_flatMap_ends List.mem_cons_self ((Face.mem_ends _).2 ⟨d, by simp [hV]⟩)
      have h' := hcut.wellFormed.both_ends e b h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Face.mem_ends, hV,
        List.mem_cons, Prod.mk.injEq, true_and] at h'
      obtain ⟨d', h' | h'⟩ := h'
      · exact absurd h'.1 (by simp)
      · exact ⟨d', h'⟩
    obtain ⟨B, C, rfl⟩ := List.append_of_mem hd'
    obtain rfl : d' = !d := hcut.opposite hab hV
    have hlt : [(loopFace c u V e B C, χ₁)].length +
        (([(loopFace c u V e B C, χ₁)].map Prod.fst).flatMap Face.ends).length < N := by
      rw [← hN]
      simp [Face.ends, loopFace, hV]
    let G' : C(α → (specialUnitaryGroup (Fin 2) ℂ), ℝ) :=
      ⟨fun x => G (loopPull c u (e, b, d) B x), G.continuous.comp (continuous_loopPull _ _)⟩
    have hcut' := hcut.loop hinj hV
    have hG' : IsAdmissible c u [loopFace c u V e B C] G' :=
      hG.comp_loopPull hV hcut.wellFormed hcut'.wellFormed
    have hB : ∀ s ∈ B, s.1 ≠ e := fun s hs =>
      ne_of_mem_loop hV hcut.wellFormed (List.mem_append_left C hs)
    have h := ih' [(loopFace c u V e B C, χ₁)] hlt (loopVal c u (e, b, d) B val) hcut'
      (fun p hp => by obtain rfl := List.mem_singleton.1 hp; exact ⟨hχ₁, hc₁⟩) G' hG' F fun ρ => by
        rw [hF]
        refine congrArg G (funext fun a => ?_)
        rw [← map_loopPull, loopPull_loopVal hinj hB]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    refine h.congr fun n => ?_
    exact (integral_loop hinj hV hcut.wellFormed μ (hχ₁.continuous n) G.continuous).symm
  · -- the first face merges into a later one
    obtain ⟨W, hWmem, heW'⟩ := List.mem_flatMap.1 heW
    obtain ⟨⟨W', χ₂⟩, hmem, rfl⟩ := List.mem_map.1 hWmem
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    obtain ⟨d, hd⟩ := (Face.mem_ends _).1 heV
    obtain ⟨A, B, hV⟩ := List.append_of_mem hd
    obtain ⟨d', hd'⟩ := (Face.mem_ends _).1 heW'
    obtain ⟨C, D, hW⟩ := List.append_of_mem hd'
    simp only [List.map_append, List.map_cons] at hcut hG hN
    -- the same for the first face seen from either side
    have main : ∀ (V₁ : Face α κ) (A B : List (κ × Bool × Bool)) (d₁ : Bool),
        V₁.sides = A ++ (e, b, d₁) :: B → d' = !d₁ → V₁.ends.length = V.ends.length →
        IsCut c u val g (V₁ :: (pre.map Prod.fst ++ W' :: post.map Prod.fst)) →
        IsAdmissible c u (V₁ :: (pre.map Prod.fst ++ W' :: post.map Prod.fst)) G →
        Tendsto (fun n => ∫ x, (((V₁, χ₁) :: (pre ++ (W', χ₂) :: post)).map
            fun p => p.2 n (faceVal c u x p.1)).prod * G x ∂Measure.pi fun _ : α => μ) atTop
          (𝓝 (volumeFactor g * ∫ q, F q ∂liouvilleMeasure g Γ)) := by
      intro V₁ A B d₁ hV₁ hdd hlen hcut₁ hG₁
      subst hdd
      refine HasCutLimit.of_merge μ hinj hV₁ hW (ih' _ ?_) hu hcut₁ ?_ G hG₁ F hF
      · rw [← hN]
        have h1 := (ends_contract (pre := pre.map Prod.fst) (post := post.map Prod.fst) hV₁ hW
          (A := A) (B := B) (C := C) (D := D)).length_eq
        simp only [List.flatMap_cons, List.length_append, List.length_cons, hlen] at h1
        simp only [List.map_append, List.map_cons, List.flatMap_cons, List.length_append,
          List.length_cons] at h1 ⊢
        omega
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [⟨hχ₁, hc₁⟩, hχ p (List.mem_cons_of_mem _ hp)]
    by_cases hdd : d' = !d
    · exact main V A B d hV hdd rfl hcut hG
    have hV' : V.flip.sides = (B.reverse.map fun s => (s.1, s.2.1, !s.2.2)) ++
        (e, b, !d) :: A.reverse.map fun s => (s.1, s.2.1, !s.2.2) := by
      simp [Face.flip, hV]
    refine (main V.flip _ _ (!d) hV' (by cases d <;> cases d' <;> simp_all) V.ends_flip.length_eq
      hcut.flip_head hG.flip_head).congr fun n => integral_congr_ae (.of_forall fun x => ?_)
    simp only [List.map_cons, List.prod_cons, faceVal_flip]
    congr 2
    have h := hc₁ n (handlesVal x V.handles)⁻¹ (faceVal c u x V)⁻¹
    rw [inv_inv] at h
    rw [h, apply_inv_of_conj (hc₁ n)]

end ConjectureProofs.SymplecticVolume
