import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre

universe u

namespace DeltaGeneratedQuillen

open Topology Topology.Homotopy unitInterval

section Loops

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The clamp sends `1` to `1`. -/
theorem clamp_one : clamp 1 = 1 := by simpa using clamp_val 1

/-- The tent `min (2 s) (2 - 2 s)` of the first coordinate of a point of `Iⁿ⁺¹`. -/
noncomputable def firstTent {n : ℕ} (x : I^(Fin (n + 1))) : ℝ :=
  min (2 * (x 0 : ℝ)) (2 - 2 * (x 0 : ℝ))

/-- The tent is continuous. -/
theorem continuous_firstTent (n : ℕ) : Continuous (firstTent (n := n)) :=
  (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).min
    (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))))

/-- The tent vanishes where the first coordinate is an end. -/
theorem firstTent_eq_zero {n : ℕ} {x : I^(Fin (n + 1))} (h : x 0 = 0 ∨ x 0 = 1) :
    firstTent x = 0 := by
  rcases h with h | h <;> simp [firstTent, h]

/-- The fibres of a Serre fibration that is bijective on every `πₙ` have trivial `πₖ`. -/
theorem fibreLoopsTrivial {p : C(X, Y)} (hp : IsSerreFibration p)
    (h : ∀ (n : ℕ) (x : X), Function.Bijective (piMap p (x := x) rfl n)) (k : ℕ) :
    FibreLoopsTrivial p k := by
  intro y x₀ hx₀ γ hγ hpγ
  subst hx₀
  let γl : Ω^ (Fin k) X x₀ := ⟨γ, hγ⟩
  have hcl : piMap p rfl k (Quotient.mk' γl) = piMap p rfl k (Quotient.mk' GenLoop.const) := by
    rw [piMap_mk, piMap_mk]
    exact congrArg Quotient.mk' (Subtype.ext (ContinuousMap.ext fun c => hpγ c))
  obtain ⟨N⟩ : γ.HomotopicRel (GenLoop.const (x := x₀)).1 (Cube.boundary (Fin k)) :=
    Quotient.exact' ((h k x₀).1 hcl)
  have hN0 : ∀ c, N (0, c) = γ c := N.apply_zero
  have hN1 : ∀ c, N (1, c) = x₀ := N.apply_one
  have hNb : ∀ t, ∀ c ∈ Cube.boundary (Fin k), N (t, c) = x₀ := fun t c hc =>
    (N.eq_fst t hc).trans (hγ c hc)
  let Nc : C(I^(Fin (k + 1)), X) := ⟨fun x => N (x 0, cubeTail x),
    N.continuous.comp ((continuous_apply 0).prodMk (continuous_cubeTail k))⟩
  let ω : Ω^ (Fin (k + 1)) Y (p x₀) := ⟨p.comp Nc, fun x hx => by
    change p (N (x 0, cubeTail x)) = p x₀
    rcases (mem_boundary_succ_iff x).1 hx with (h0 | h0) | h0
    · rw [h0, hN0, hpγ]
    · rw [h0, hN1]
    · rw [hNb (x 0) (cubeTail x) h0]⟩
  obtain ⟨a, ha⟩ := (h (k + 1) x₀).2 (Quotient.mk' ω)
  obtain ⟨δ, rfl⟩ := Quotient.mk'_surjective a
  rw [piMap_mk] at ha
  obtain ⟨M⟩ : (p.comp δ.1).HomotopicRel ω.1 (Cube.boundary (Fin (k + 1))) := Quotient.exact' ha
  obtain ⟨δ', hδ'b, hpδ'⟩ := exists_lift_of_homotopyRel hp (k + 1) δ.1 ω.1 M
  have hδ'x : ∀ x ∈ Cube.boundary (Fin (k + 1)), δ' x = x₀ := fun x hx =>
    (hδ'b x hx).trans (δ.2 x hx)
  have hpδ'x : ∀ x, p (δ' x) = p (Nc x) := fun x => DFunLike.congr_fun hpδ' x
  have hend : ∀ c : I^(Fin k), δ' (cubeCons 1 c) = x₀ := fun c =>
    hδ'x _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))
  let N' : C(I^(Fin (k + 1)), X) := ⟨fun x => if (x 0 : ℝ) ≤ 1 / 2 then
      N (clamp (2 * (x 0 : ℝ)), cubeTail x)
    else δ' (cubeCons (clamp (2 - 2 * (x 0 : ℝ))) (cubeTail x)), by
    have h0 : Continuous fun x : I^(Fin (k + 1)) => (x 0 : ℝ) :=
      continuous_subtype_val.comp (continuous_apply 0)
    refine continuous_if_le h0 continuous_const ?_ ?_ ?_
    · exact (N.continuous.comp ((clamp.continuous.comp (continuous_const.mul h0)).prodMk
        (continuous_cubeTail k))).continuousOn
    · exact (δ'.continuous.comp ((continuous_cubeCons k).comp
        ((clamp.continuous.comp (continuous_const.sub (continuous_const.mul h0))).prodMk
        (continuous_cubeTail k)))).continuousOn
    · intro x hx
      rw [hx, show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        clamp_one, hN1, hend]⟩
  have hpN' : ∀ x, p (N' x) = p (N (clamp (firstTent x), cubeTail x)) := fun x => by
    change p (if (x 0 : ℝ) ≤ 1 / 2 then N (clamp (2 * (x 0 : ℝ)), cubeTail x)
      else δ' (cubeCons (clamp (2 - 2 * (x 0 : ℝ))) (cubeTail x))) = _
    split_ifs with hx
    · rw [firstTent, min_eq_left (by linarith)]
    · rw [hpδ'x, firstTent, min_eq_right (by linarith)]
      rfl
  have hKb : ∀ u : I, ∀ x ∈ Cube.boundary (Fin (k + 1)),
      p (N (clamp ((1 - (u : ℝ)) * firstTent x), cubeTail x)) = p x₀ := fun u x hx => by
    rcases (mem_boundary_succ_iff x).1 hx with h0 | h0
    · rw [firstTent_eq_zero h0, mul_zero, clamp_zero, hN0, hpγ]
    · rw [hNb _ (cubeTail x) h0]
  let K : (p.comp N').HomotopyRel (ContinuousMap.const _ (p x₀))
      (Cube.boundary (Fin (k + 1))) :=
    { toFun := fun q => p (N (clamp ((1 - (q.1 : ℝ)) * firstTent q.2), cubeTail q.2))
      continuous_toFun := p.continuous.comp (N.continuous.comp ((clamp.continuous.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_firstTent k).comp continuous_snd))).prodMk
        ((continuous_cubeTail k).comp continuous_snd)))
      map_zero_left := fun x => by
        change p (N (clamp ((1 - ((0 : I) : ℝ)) * firstTent x), cubeTail x)) = p (N' x)
        rw [hpN', Set.Icc.coe_zero, sub_zero, one_mul]
      map_one_left := fun x => by
        change p (N (clamp ((1 - ((1 : I) : ℝ)) * firstTent x), cubeTail x)) = p x₀
        rw [Set.Icc.coe_one, sub_self, zero_mul, clamp_zero, hN0, hpγ]
      prop' := fun u x hx => by
        change p (N (clamp ((1 - (u : ℝ)) * firstTent x), cubeTail x)) = p (N' x)
        have h0 := hKb 0 x hx
        rw [Set.Icc.coe_zero, sub_zero, one_mul] at h0
        rw [hKb u x hx, hpN', h0] }
  obtain ⟨N'', hN''b, hpN''⟩ := exists_lift_of_homotopyRel hp (k + 1) N' _ K
  refine ⟨N''.comp ⟨fun q => cubeCons q.2 q.1,
    (continuous_cubeCons k).comp (continuous_snd.prodMk continuous_fst)⟩, fun c => ?_,
    fun c => ?_, fun c hc t => ?_, fun q => DFunLike.congr_fun hpN'' _⟩
  · change N'' (cubeCons 0 c) = γ c
    rw [hN''b _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))]
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then N (clamp (2 * ((0 : I) : ℝ)), c)
      else δ' (cubeCons (clamp (2 - 2 * ((0 : I) : ℝ))) c)) = γ c
    rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clamp_zero, hN0]
  · change N'' (cubeCons 1 c) = x₀
    rw [hN''b _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))]
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then N (clamp (2 * ((1 : I) : ℝ)), c)
      else δ' (cubeCons (clamp (2 - 2 * ((1 : I) : ℝ))) c)) = x₀
    rw [if_neg (by norm_num), Set.Icc.coe_one, show (2 : ℝ) - 2 * 1 = 0 by norm_num,
      clamp_zero]
    exact hδ'x _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))
  · change N'' (cubeCons t c) = x₀
    rw [hN''b _ ((mem_boundary_succ_iff _).2 (Or.inr hc))]
    change (if (t : ℝ) ≤ 1 / 2 then N (clamp (2 * (t : ℝ)), c)
      else δ' (cubeCons (clamp (2 - 2 * (t : ℝ))) c)) = x₀
    split_ifs
    · exact hNb _ _ hc
    · exact hδ'x _ ((mem_boundary_succ_iff _).2 (Or.inr hc))

/-- A Serre fibration that is onto on `π₀` and bijective on every `πₙ` at every basepoint has
fillers for every square from `∂Iⁿ → Iⁿ`. -/
theorem hasCubeLifts_of_bijective {p : C(X, Y)} (hp : IsSerreFibration p)
    (h0 : Function.Surjective (pi0Map p))
    (h : ∀ (n : ℕ) (x : X), Function.Bijective (piMap p (x := x) rfl n)) : HasCubeLifts p :=
  hasCubeLifts_of_fibreLoopsTrivial hp h0 (fibreLoopsTrivial hp h)

end Loops

end DeltaGeneratedQuillen
