import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Plateau

/-!
# A full turn of the framing on a plateau

The turns of the framing of one strand at the level of a plateau may be changed by one: the model
of the twist undoes the difference.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Whole turns more leave a turned vector. -/
lemma GraphData.turnedUp_two_pi_add (k : ℤ) (θ : ℝ) :
    GraphData.turnedUp (2 * Real.pi * k + θ) = GraphData.turnedUp θ := by
  have : ((2 * Real.pi * k + θ : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) + θ * Complex.I := by
    push_cast
    ring
  rw [turnedUp, turnedUp, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- A height among finitely many different ones has a window free of the others in the unit
interval. -/
lemma exists_height_window {N : ℕ} {h : Fin N → ℝ} (hinj : Injective h)
    (hmem : ∀ j, h j ∈ Ioo (0 : ℝ) 1)
    (p : Fin N) : ∃ ρ > (0 : ℝ), Icc (h p - 2 * ρ) (h p + 2 * ρ) ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ i, i ≠ p → h i ∉ Icc (h p - 2 * ρ) (h p + 2 * ρ) := by
  have h₁ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ < h p ∧ 2 * ρ < 1 - h p := by
    have ht : Tendsto (fun ρ : ℝ => 2 * ρ) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds (hmem p).1)).and
      (ht.eventually (gt_mem_nhds (sub_pos.2 (hmem p).2)))
  have h₂ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, i ≠ p → 2 * ρ < |h i - h p| := eventually_all.2 fun i => by
    by_cases hi : i = p
    · exact .of_forall fun _ hne => absurd hi hne
    · have hd : (0 : ℝ) < |h i - h p| := abs_pos.2 (sub_ne_zero.2 (hinj.ne hi))
      exact mem_of_superset (Ioo_mem_nhdsGT (half_pos hd)) fun ρ hρ _ => by linarith [hρ.2]
  obtain ⟨ρ, hρ, ⟨ha, hb⟩, hc⟩ := (eventually_mem_nhdsWithin.and (h₁.and h₂)).exists
  refine ⟨ρ, hρ, fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩, fun i hi hm => ?_⟩
  have := hc i hi
  rcases abs_cases (h i - h p) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith [hm.1, hm.2]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}

namespace Plateau

variable {S : GraphSite b e N} (A : Plateau S) [Finite ι] [DecidableEq ι] {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v) (hS : IsSliceInvariant b v)
include hP hS

/-- **Twist**: one strand may make a turn more or less. -/
theorem value_moved_twist {q : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hh : Injective fun j => (q j).im) (k : Fin N → ℤ) (p : Fin N) (ε : ℤˣ) :
    S.value hb v A.level (A.moved q k) =
      S.value hb v A.level (A.moved q (update k p (k p + ε))) := by
  classical
  have hw := A.width_pos
  set u : ℝ → ℝ := fun x => levelBump (A.width / 8) (x - A.level) with hu
  set θ : Fin N → ℝ → ℝ := fun j x =>
    A.movedAngle k j x + if j = p then 2 * Real.pi * (ε : ℤ) * u x else 0
  have huout : ∀ x ∉ Ioo (A.level - A.width / 16) (A.level + A.width / 16), u x = 0 :=
    fun x hx => levelBump_eq_zero (by linarith) fun hm =>
      hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hu0 : u A.level = 1 := by simp [u, levelBump_zero]
  have h₀ := A.fits_moved hq k
  have hfit : A.Fits (A.movedPlace q) θ := by
    refine ⟨h₀.contDiff_place, fun j => (h₀.contDiff_angle j).add ?_, fun j x hx =>
      ⟨(h₀.outside j x hx).1, ?_⟩, h₀.injective, h₀.height_mem⟩
    · by_cases hj : j = p
      · simp only [hj, if_true]
        exact contDiff_const.mul
          ((contDiff_levelBump _).comp (contDiff_id.sub contDiff_const))
      · simpa only [hj, if_false] using contDiff_const
    · simp [θ, (h₀.outside j x hx).2,
        huout x fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩]
  have hk' : A.Fits (A.movedPlace q) (A.movedAngle (update k p (k p + ε))) := A.fits_moved hq _
  have hlev : ∀ j, θ j A.level = 2 * Real.pi * (update k p (k p + ε) j) := fun j => by
    by_cases hj : j = p
    · subst hj
      simp [θ, (A.moved_level q k j).2, hu0]
      ring
    · simp [θ, (A.moved_level q k j).2, hj]
  have hheights : ∀ l ∈ Icc (0 : ℝ) 1, Injective fun j =>
      ((1 - l) • A.movedPlace q j A.level + l • A.movedPlace q j A.level).im := fun l _ => by
    simp only [← add_smul, sub_add_cancel, one_smul, fun j => (A.moved_level q k j).1]
    exact hh
  have step : S.value hb v A.level (A.put (A.movedPlace q) θ) =
      S.value hb v A.level (A.moved q (update k p (k p + ε))) := by
    refine A.value_put_eq hP hfit hk' (fun l _ x => ?_) hheights fun j => ⟨?_, _, hlev j⟩
    · simpa only [← add_smul, sub_add_cancel, one_smul] using h₀.injective x
    · rw [hlev, (A.moved_level q _ j).2]
  rw [← step]
  obtain ⟨ρ, hρ, hwin, hout⟩ := exists_height_window hh (fun j => A.gate_height j _ (hq j)) p
  obtain ⟨o⟩ : Nonempty (Fin (Fintype.card {i // i ≠ p}) ≃ {i // i ≠ p}) :=
    ⟨(Fintype.equivFin _).symm⟩
  set τ : Fin (Fintype.card {i // i ≠ p}) → ℂ := fun i => q (o i).1
  have hwindow : IsWindow ρ (q p) τ := ⟨hρ, hwin, fun i => hout _ (o i).2,
    fun i j h => o.injective (Subtype.ext (hh h))⟩
  have hlocal : ∀ φ : Fin N → ℝ → ℝ,
      (A.put (A.movedPlace q) φ).localPart A.level (A.width / 8) =
        {z | ∃ j, ∃ x ∈ Icc (-(A.width / 8)) (A.width / 8),
          z = ((x, q j), GraphData.turnedUp (φ j (A.level + x) - 2 * Real.pi * k j))} := by
    intro φ
    refine Set.ext fun z => exists_congr fun j => exists_congr fun x => and_congr_right fun hx => ?_
    have hmem : A.level + x ∈ Icc (A.level - A.width) (A.level + A.width) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₁ : plateauBump A.level A.width (A.level + x) = 1 :=
      plateauBump_eq_one hw ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [put, (GraphData.patch_of_mem _ _ hmem j).1, (GraphData.patch_of_mem _ _ hmem j).2]
    have h₂ := GraphData.turnedUp_two_pi_add (k j) (φ j (A.level + x) - 2 * Real.pi * k j)
    rw [add_sub_cancel] at h₂
    simp [GraphData.ofAngle, movedPlace, h₁, h₂]
  have hang : ∀ j, ∀ x ∈ Icc (-(A.width / 8)) (A.width / 8),
      A.movedAngle k j (A.level + x) = 2 * Real.pi * k j := fun j x hx => by
    simp [movedAngle, plateauBump_eq_one (y := A.level) hw
      (x := A.level + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  refine (GraphSite.value_eq_of_slice S hb hP (y := A.level) (w := A.width / 8) (by linarith)
    (by linarith [A.lower_mem]) (by linarith [A.upper_mem]) hfit.allows h₀.allows
    (fun j x hx => ?_) (A.isAdmissibleLevel_put
      (by simpa [fun j => (A.moved_level q k j).1] using hh)
      fun j => ⟨_, hlev j⟩)
    (A.isAdmissibleLevel_put (by simpa [fun j => (A.moved_level q k j).1] using hh)
      fun j => ⟨k j, (A.moved_level q k j).2⟩) fun α β hα hβ hαβ => ?_).symm
  · have hx' : u x = 0 := huout x fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    by_cases hm : x ∈ Icc (A.level - A.width) (A.level + A.width)
    · simp [GraphData.coordsAt, put, GraphData.patch_of_mem _ _ hm, GraphData.ofAngle, θ, hx']
    · simp [GraphData.coordsAt, put, GraphData.patch_of_notMem _ _ hm]
  · refine hS.twist e α β (A.width / 8) ρ (q p) ε _ τ hwindow hα hβ ?_
    convert hαβ using 1 <;>
      rw [hlocal] <;> ext z <;> constructor
    · rintro (⟨i, x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(o i).1, x, hx, by simp [θ, τ, hang _ x hx, (o i).2, GraphData.turnedUp_zero]⟩
      · exact ⟨p, x, hx, by simp [θ, u, hang _ x hx, GraphData.turnedUp]⟩
    · rintro ⟨j, x, hx, rfl⟩
      by_cases h₁ : j = p
      · exact .inr ⟨x, hx, by simp [θ, u, h₁, hang _ x hx, GraphData.turnedUp]⟩
      · exact .inl ⟨o.symm ⟨j, h₁⟩, x, hx,
          by simp [θ, τ, h₁, hang _ x hx, GraphData.turnedUp_zero]⟩
    · rintro (⟨i, x, hx, rfl⟩ | ⟨i, x, hx, rfl⟩)
      · exact ⟨(o i).1, x, hx, by simp [τ, hang _ x hx, GraphData.turnedUp_zero]⟩
      · exact ⟨p, x, hx, by simp [hang _ x hx, GraphData.turnedUp_zero]⟩
    · rintro ⟨j, x, hx, rfl⟩
      by_cases h₁ : j = p
      · exact .inr ⟨0, x, hx, by simp [h₁, hang _ x hx, GraphData.turnedUp_zero]⟩
      · exact .inl ⟨o.symm ⟨j, h₁⟩, x, hx,
          by simp [τ, hang _ x hx, GraphData.turnedUp_zero]⟩

end Plateau

end Canon.Skein
