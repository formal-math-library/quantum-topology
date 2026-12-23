import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ConvexPaths

/-!
# Transports along a reference family

Levels lying in convex sets of levels round the points of a reference family are joined by going
straight to the family, along it, and straight on. Words that follow the family commute with these
transports; a word round which the turns of the family cancel commutes with the turns.

## Main definitions

* `Canon.Skein.RibbonLevel.Reference.transport`: the word of such a joining path.

## Main statements

* `Canon.Skein.RibbonLevel.Reference.wordIsotopic_follows_transport`: following commutes with it.
* `Canon.Skein.RibbonLevel.Reference.wordIsotopic_turned`: a word round which turns cancel
  commutes with them.
-/

noncomputable section

open Set AffineMap

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- A continuous family of levels over the line, each in a convex set of levels. -/
structure Reference (ι : Type w) where
  /-- The level at a time. -/
  level : ℝ → Level ι
  /-- The convex set round it. -/
  near : ℝ → Set (Level ι)
  continuous_level : Continuous level
  convex_near : ∀ θ, Convex ℝ (near θ)
  isLevel_near : ∀ θ, ∀ c ∈ near θ, IsLevel c
  level_mem : ∀ θ, level θ ∈ near θ

namespace Reference

variable (R : Reference ι) [Fintype ι] {e : ι → TangleEnd κ}

/-- The word of the family run through from one time to another. -/
def along (e : ι → TangleEnd κ) (s t : ℝ) : List (Slice κ Coupon) :=
  levelWord e (fun u : ℝ => R.level (lineMap s t u)) 0 1

/-- The word of the path straight to the family, along it and straight on. -/
def transport (e : ι → TangleEnd κ) (x y : Level ι) (s t : ℝ) : List (Slice κ Coupon) :=
  levelWord e (fun u : ℝ => lineMap x (R.level s) u) 0 1 ++
    (R.along e s t ++ levelWord e (fun u : ℝ => lineMap (R.level t) y u) 0 1)

omit [Fintype ι] in
theorem isLevel_level (θ : ℝ) : IsLevel (R.level θ) := R.isLevel_near θ _ (R.level_mem θ)

theorem isLevelWord_along (s t : ℝ) :
    IsLevelWord e (fun u : ℝ => R.level (lineMap s t u)) 0 1
      (R.along (Coupon := Coupon) e s t) :=
  isLevelWord_levelWord zero_le_one
    (R.continuous_level.comp lineMap_continuous).continuousOn fun _ _ => R.isLevel_level _

theorem isPath_along (s t : ℝ) : IsPath (levelEnds e (R.level s)) (R.along (Coupon := Coupon) e s t)
    (levelEnds e (R.level t)) := by
  simpa using (R.isLevelWord_along (Coupon := Coupon) (e := e) s t).isPath

/-- A transport leads from the ends of the first level to those of the last. -/
theorem isPath_transport {x y : Level ι} {s t : ℝ} (hx : x ∈ R.near s) (hy : y ∈ R.near t) :
    IsPath (levelEnds e x) (R.transport (Coupon := Coupon) e x y s t) (levelEnds e y) :=
  (isPath_lineMap (R.convex_near s) (R.isLevel_near s) hx (R.level_mem s)).append
    ((R.isPath_along s t).append
      (isPath_lineMap (R.convex_near t) (R.isLevel_near t) (R.level_mem t) hy))

/-- The family at one time has the empty word. -/
theorem wordIsotopic_along_self (s : ℝ) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (R.level s)) (levelEnds e (R.level s))
      (R.along e s s) [] := by
  simpa using wordIsotopic_nil_of_const (R.isLevelWord_along (Coupon := Coupon) (e := e) s s)
    (R.isLevel_level _) fun u _ => by simp

/-- Two stretches of the family in a row make one. -/
theorem wordIsotopic_along_trans (r s t : ℝ) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (R.level r)) (levelEnds e (R.level t))
      (R.along e r s ++ R.along e s t) (R.along e r t) := by
  set H : ℝ × ℝ → Level ι := fun p => R.level (lineMap (lineMap r s p.1) t p.2)
  have hH : Continuous H := by
    refine R.continuous_level.comp ?_
    simp only [lineMap_apply_module]
    fun_prop
  have htop : IsLevelWord e (fun a : ℝ => H (a, 1)) 0 1
      (levelWord (Coupon := Coupon) e (fun _ : ℝ => R.level t) 0 1) := by
    simpa [H] using isLevelWord_levelWord (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
      (γ := fun _ => R.level t) continuousOn_const fun _ _ => R.isLevel_level t
  have sq := wordIsotopic_square (Coupon := Coupon) (e := e) zero_le_one zero_le_one
    hH.continuousOn (fun _ _ => R.isLevel_level _)
    (by simpa [H] using R.isLevelWord_along (e := e) r s)
    (by simpa [H] using R.isLevelWord_along (e := e) s t)
    (by simpa [H] using R.isLevelWord_along (e := e) r t) htop
  have hn := (wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e)
    (zero_le_one (α := ℝ)) (γ := fun _ => R.level t) continuousOn_const fun _ _ =>
      R.isLevel_level t) (R.isLevel_level t) fun _ _ => rfl).appendLeft
      (R.isPath_along (Coupon := Coupon) (e := e) r t)
  simpa [H] using sq.trans (by simpa [H] using hn)

/-- A path through the family has the word of the direct stretch between its ends. -/
theorem wordIsotopic_levelWord_level {p q : ℝ} (hpq : p < q) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc p q)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (R.level (φ p))) (levelEnds e (R.level (φ q)))
      (levelWord e (fun s => R.level (φ s)) p q) (R.along e (φ p) (φ q)) := by
  set ψ : ℝ → ℝ := fun s => (s - p) / (q - p)
  have hne : q - p ≠ 0 := (sub_pos.2 hpq).ne'
  have hψp : ψ p = 0 := by simp [ψ]
  have hψq : ψ q = 1 := div_self hne
  have hψ : Continuous ψ := by fun_prop
  set H : ℝ × ℝ → Level ι := fun x =>
    R.level (lineMap (φ x.1) (lineMap (φ p) (φ q) (ψ x.1)) x.2)
  have hH : ContinuousOn H (Icc p q ×ˢ Icc 0 1) := by
    refine R.continuous_level.comp_continuousOn ?_
    simp only [lineMap_apply_module]
    exact ((continuousOn_const.sub continuousOn_snd).smul
      (hφ.comp continuousOn_fst fun _ hx => hx.1)).add (continuousOn_snd.smul
        ((continuous_const.sub (hψ.comp continuous_fst)).smul continuous_const |>.add
          ((hψ.comp continuous_fst).smul continuous_const)).continuousOn)
  have hfix : ∀ s, φ s = lineMap (φ p) (φ q) (ψ s) →
      ∀ u ∈ Icc (0 : ℝ) 1, H (s, u) = H (s, 0) := fun s hs u _ => by simp [H, ← hs]
  have straight : ContinuousOn (fun s => R.level (lineMap (φ p) (φ q) (ψ s))) (Icc p q) :=
    (R.continuous_level.comp (lineMap_continuous.comp hψ)).continuousOn
  have hom := wordIsotopic_homotopy (Coupon := Coupon) (e := e) hpq.le zero_le_one hH
    (fun _ _ => R.isLevel_level _) (hfix p (by simp [hψp])) (hfix q (by simp [hψq]))
    (by
      simpa [H, Function.comp_def] using isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq.le
        (R.continuous_level.comp_continuousOn hφ) fun _ _ => R.isLevel_level _)
    (by
      simpa [H, Function.comp_def] using isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq.le
        straight fun _ _ => R.isLevel_level _)
  have comp := wordIsotopic_levelWord_comp (Coupon := Coupon) (e := e)
    (γ := fun u : ℝ => R.level (lineMap (φ p) (φ q) u)) hpq.le hψ.continuousOn
    (fun a _ b _ hab => by simp only [ψ]; gcongr)
    (R.continuous_level.comp lineMap_continuous).continuousOn fun _ _ => R.isLevel_level _
  simp only [H, lineMap_apply_zero] at hom
  simp only [hψp, hψq, lineMap_apply_zero, lineMap_apply_one] at comp
  exact hom.trans comp

/-- A transport of a level to itself has the empty word. -/
theorem wordIsotopic_transport_self {x : Level ι} {s : ℝ} (hx : x ∈ R.near s) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e x) (R.transport e x x s s) [] := by
  have hl := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near s) (R.isLevel_near s) hx
    (R.level_mem s)
  have hr := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near s) (R.isLevel_near s)
    (R.level_mem s) hx
  exact ((((R.wordIsotopic_along_self s).appendRight hr).appendLeft hl).trans
    (wordIsotopic_lineMap_back (R.convex_near s) (R.isLevel_near s) hx (R.level_mem s)))

/-- Families in the same convex sets give the same transports. -/
theorem wordIsotopic_transport_change {R' : Reference ι} (hR : R'.near = R.near) {x y : Level ι}
    {s t : ℝ} (hx : x ∈ R.near s) (hy : y ∈ R.near t) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e y) (R.transport e x y s t)
      (R'.transport e x y s t) := by
  have hU : ∀ u : ℝ, Convex ℝ (R.near (lineMap s t u)) := fun u => R.convex_near _
  have main := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := e) (zero_le_one (α := ℝ))
    (fun u _ => hU u) (fun u _ => R.isLevel_near _)
    (R.continuous_level.comp lineMap_continuous).continuousOn
    (R'.continuous_level.comp lineMap_continuous).continuousOn (fun u _ => R.level_mem _)
    (fun u _ => hR ▸ R'.level_mem _)
  have ms : R'.level s ∈ R.near s := hR ▸ R'.level_mem s
  have mt : R'.level t ∈ R.near t := hR ▸ R'.level_mem t
  have sx := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near s) (R.isLevel_near s) hx
    (R.level_mem s)
  have sy := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near t) (R.isLevel_near t)
    (R.level_mem t) hy
  have h₀ := wordIsotopic_lineMap_trans (Coupon := Coupon) (e := e) (R.convex_near s)
    (R.isLevel_near s) hx (R.level_mem s) ms
  have h₁ := wordIsotopic_lineMap_trans (Coupon := Coupon) (e := e) (R.convex_near t)
    (R.isLevel_near t) mt (R.level_mem t) hy
  simp only [Function.comp_def, lineMap_apply_zero, lineMap_apply_one] at main
  have k := ((main.appendRight sy).appendLeft sx)
  have k' := h₀.append ((WordIsotopic.refl (R'.isPath_along s t)).append h₁)
  simp only [transport, along, List.append_assoc] at k k' ⊢
  exact k.trans k'

variable {x y x' y' : Level ι} {s t m : ℝ}

/-- The word from a level to another that follows the family, and the transport on from there,
are the transport and the word of the following one. -/
theorem wordIsotopic_follows_transport (hx : x ∈ R.near s) (hy : y ∈ R.near t)
    (hx' : x' ∈ R.near m) (hy' : y' ∈ R.near m) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e y')
      (R.transport e x y s t ++ R.transport e y y' t m)
      (R.transport e x x' s m ++ R.transport e x' y' m m) := by
  have sx := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near s) (R.isLevel_near s) hx
    (R.level_mem s)
  have sy := isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near m) (R.isLevel_near m)
    (R.level_mem m) hy'
  have bt := wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (R.convex_near t)
    (R.isLevel_near t) (R.level_mem t) hy
  have bm := wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (R.convex_near m)
    (R.isLevel_near m) (R.level_mem m) hx'
  have atm := R.wordIsotopic_along_trans (Coupon := Coupon) (e := e) s t m
  have pa := R.isPath_along (Coupon := Coupon) (e := e)
  have l1 := ((bt.appendLeft (pa s t)).appendRight ((pa t m).append sy)).appendLeft sx
  have l2 := (atm.appendRight sy).appendLeft sx
  have r1 := ((bm.appendLeft (pa s m)).appendRight ((pa m m).append sy)).appendLeft sx
  have r2 := (((R.wordIsotopic_along_self (Coupon := Coupon) (e := e) m).appendLeft
    (pa s m)).appendRight sy).appendLeft sx
  simp only [transport, List.append_assoc, List.append_nil] at l1 l2 r1 r2 ⊢
  exact (l1.trans l2).trans (r1.trans r2).symm

/-- A family that stands still has the empty word. -/
theorem wordIsotopic_along_of_const (h : ∀ θ, R.level θ = R.level s) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (R.level s)) (levelEnds e (R.level t))
      (R.along e s t) [] := by
  simpa using wordIsotopic_nil_of_const (R.isLevelWord_along (Coupon := Coupon) (e := e) s t)
    (R.isLevel_level _) fun u _ => by simp [h (lineMap s t u)]

/-- A path in the set at one time to the family is straight up to isotopy. -/
theorem wordIsotopic_path_to_level {p q : ℝ} (hpq : p ≤ q) {γ : ℝ → Level ι}
    (hγ : ContinuousOn γ (Icc p q)) (hU : ∀ u ∈ Icc p q, γ u ∈ R.near s) (hq : γ q = R.level s) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q)) (levelWord e γ p q)
      (levelWord e (fun u : ℝ => lineMap (γ p) (R.level s) u) 0 1) := by
  have k := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := e) hpq
    (fun _ _ => R.convex_near s) (fun _ _ => R.isLevel_near s) hγ
    (δ := fun _ => R.level s) continuousOn_const hU fun _ _ => R.level_mem s
  have n := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq
    (γ := fun _ => R.level s) continuousOn_const fun _ _ => R.isLevel_level s)
    (R.isLevel_level s) fun _ _ => rfl
  have self := wordIsotopic_lineMap_self (Coupon := Coupon) (e := e) (R.convex_near s)
    (R.isLevel_near s) (R.level_mem s)
  rw [hq] at k ⊢
  simpa using k.trans ((n.append self).appendLeft (isPath_lineMap (R.convex_near s)
    (R.isLevel_near s) (hU p (left_mem_Icc.2 hpq)) (R.level_mem s)))

/-- A path in the set at one time from the family is straight up to isotopy. -/
theorem wordIsotopic_path_from_level {p q : ℝ} (hpq : p ≤ q) {γ : ℝ → Level ι}
    (hγ : ContinuousOn γ (Icc p q)) (hU : ∀ u ∈ Icc p q, γ u ∈ R.near s) (hp : γ p = R.level s) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q)) (levelWord e γ p q)
      (levelWord e (fun u : ℝ => lineMap (R.level s) (γ q) u) 0 1) := by
  have k := wordIsotopic_levelWord_convex (Coupon := Coupon) (e := e) hpq
    (fun _ _ => R.convex_near s) (fun _ _ => R.isLevel_near s) hγ
    (δ := fun _ => R.level s) continuousOn_const hU fun _ _ => R.level_mem s
  have n := wordIsotopic_nil_of_const (isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq
    (γ := fun _ => R.level s) continuousOn_const fun _ _ => R.isLevel_level s)
    (R.isLevel_level s) fun _ _ => rfl
  have self := wordIsotopic_lineMap_self (Coupon := Coupon) (e := e) (R.convex_near s)
    (R.isLevel_near s) (R.level_mem s)
  rw [hp] at k ⊢
  have j := (self.append n).appendRight (isPath_lineMap (Coupon := Coupon) (e := e)
    (R.convex_near s) (R.isLevel_near s) (R.level_mem s) (hU q (right_mem_Icc.2 hpq)))
  simp only [List.append_assoc, List.nil_append] at j
  exact k.trans j

/-- Before a straight path to the family a transport along turns is the turns after it. -/
theorem wordIsotopic_transport_push (hm : R.level m = R.level 0) (hx : x ∈ R.near 0)
    (hxm : x ∈ R.near m) :
    WordIsotopic (Coupon := Coupon) (levelEnds e x) (levelEnds e (R.level m))
      (R.transport e x x 0 m ++ levelWord e (fun u : ℝ => lineMap x (R.level 0) u) 0 1)
      (levelWord e (fun u : ℝ => lineMap x (R.level 0) u) 0 1 ++ R.along e 0 m) := by
  have k := ((wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (R.convex_near m)
    (R.isLevel_near m) (R.level_mem m) hxm).appendLeft (R.isPath_along 0 m)).appendLeft
      (isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near 0) (R.isLevel_near 0) hx
        (R.level_mem 0))
  simp only [transport, hm, List.append_assoc, List.append_nil] at k ⊢
  exact k

/-- After a straight path from the family a transport along turns is the turns before it. -/
theorem wordIsotopic_transport_pull (hm : R.level m = R.level 0) (hx : x ∈ R.near 0)
    (hxm : x ∈ R.near m) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (R.level 0)) (levelEnds e x)
      (levelWord e (fun u : ℝ => lineMap (R.level 0) x u) 0 1 ++ R.transport e x x 0 m)
      (R.along e 0 m ++ levelWord e (fun u : ℝ => lineMap (R.level 0) x u) 0 1) := by
  have k := (wordIsotopic_lineMap_back (Coupon := Coupon) (e := e) (R.convex_near 0)
    (R.isLevel_near 0) (R.level_mem 0) hx).appendRight ((R.isPath_along 0 m).append
      (isPath_lineMap (Coupon := Coupon) (e := e) (R.convex_near m) (R.isLevel_near m)
        (R.level_mem m) hxm))
  simp only [transport, hm, List.append_assoc, List.nil_append] at k ⊢
  exact k

section Turned

variable {ι' : Type w'} [Fintype ι'] (R' : Reference ι') {e' : ι' → TangleEnd κ}
  {v : List (Slice κ Coupon)}

/-- A word round which the turns of two families cancel commutes with the turns. -/
theorem wordIsotopic_turned (hv : IsPath (levelEnds e (R.level 0)) v (levelEnds e' (R'.level 0)))
    (hturn : WordIsotopic (levelEnds e (R.level m)) (levelEnds e' (R'.level m))
      (R.along e m 0 ++ (v ++ R'.along e' 0 m)) v) :
    WordIsotopic (levelEnds e (R.level 0)) (levelEnds e' (R'.level m))
      (v ++ R'.along e' 0 m) (R.along e 0 m ++ v) := by
  have c := ((R.wordIsotopic_along_trans (Coupon := Coupon) (e := e) 0 m 0).trans
    (R.wordIsotopic_along_self 0)).appendRight (hv.append (R'.isPath_along 0 m))
  have d := hturn.appendLeft (R.isPath_along 0 m)
  simp only [List.append_assoc, List.nil_append] at c d
  exact c.symm.trans d

end Turned

end Reference

end Canon.Skein.RibbonLevel

end
