/-
Tests for Bigelow's configuration, its base point, the generators of the fundamental group of the
configuration space of pairs, and standard forks.
-/
import Canon.Topology.Knot.Braid.LawrenceKrammer.Representation
import Canon.Lemmas.BraidGroup.ExchangeClass
import Canon.Lemmas.BraidGroup.GeneratorClass
import Canon.Lemmas.BraidGroup.PairLoop
import Canon.Lemmas.BraidGroup.PunctureLoopDistinct
import Canon.Lemmas.BraidGroup.StandardFork

/-!
# Tests for `Canon.Topology.Knot.Braid.LawrenceKrammer.Representation`

* `ConfigTests`: the two configurations of the source's pictures (two and three punctures, base
  points `(∓3 - 4i)/5`), a configuration for every number of punctures, what fails to be a
  configuration, the puncture set, the two base points and the base point `c₀`.
* `GeneratorTests`: for every configuration and every puncture there is a loop `ξⱼ` of the kind
  that defines `xⱼ`, and there are arcs `τ₁`, `τ₂` of the kind that defines `y`; the generators
  are sent to `q` and `t`, so the winding homomorphism is onto; the unit, inverses and products
  of generators are not generators.  The class `xⱼ` does not depend on the loop `ξⱼ` nor `y` on
  the arcs, different punctures give different classes, and there are exactly `n + 1` generators.
* `StandardForkTests`: for every configuration there is a standard fork `F_{j,k}` exactly when
  `j < k`; a fork is standard exactly when its tine edge has the ends `p_j`, `p_k` and it lies in
  the closed lower half plane; the pair `(j, k)` is determined by the fork; a standard fork is
  based at `d₁` and avoids the other punctures; a fork through the upper half plane is not
  standard.
-/

namespace LKConfigSanity

section ConfigTests

open BraidGroup

/-- The base point `(-3 - 4i)/5` of the unit circle. -/
noncomputable def west : ℂ := ⟨-3 / 5, -4 / 5⟩

/-- The base point `(3 - 4i)/5` of the unit circle. -/
noncomputable def east : ℂ := ⟨3 / 5, -4 / 5⟩

/-- The two base points lie on the unit circle. -/
theorem norm_west : ‖west‖ = 1 := norm_mk_neg_three_fifths

/-- The two base points lie on the unit circle. -/
theorem norm_east : ‖east‖ = 1 := norm_mk_three_fifths

/-- The configuration with the two punctures `∓1/2` and the base points `(∓3 - 4i)/5`. -/
noncomputable def config₂ : LKConfig 2 where
  p := ![-1 / 2, 1 / 2]
  strictMono_p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num
  abs_p_lt := by
    intro k
    fin_cases k <;> simp [abs_lt] <;> norm_num
  d₁ := west
  d₂ := east
  norm_d₁ := norm_west
  norm_d₂ := norm_east
  im_d₁ := by norm_num [west]
  im_d₂ := by norm_num [east]
  re_lt := by norm_num [west, east]

/-- The configuration with the three punctures `-1/2`, `0`, `1/2` and the base points
`(∓3 - 4i)/5`. -/
noncomputable def config₃ : LKConfig 3 where
  p := ![-1 / 2, 0, 1 / 2]
  strictMono_p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  abs_p_lt := by
    intro k
    fin_cases k <;> simp [abs_lt] <;> norm_num
  d₁ := west
  d₂ := east
  norm_d₁ := norm_west
  norm_d₂ := norm_east
  im_d₁ := by norm_num [west]
  im_d₂ := by norm_num [east]
  re_lt := by norm_num [west, east]

/-- There is a configuration with any number `n` of punctures: the points
`(k + 1)/(n + 1) - 1/2`, `k < n`, with the base points `(∓3 - 4i)/5`. -/
theorem nonempty_config (n : ℕ) : Nonempty (LKConfig n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨{ p := fun k => ((k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) - 1 / 2
            strictMono_p := ?_
            abs_p_lt := ?_
            d₁ := west
            d₂ := east
            norm_d₁ := norm_west
            norm_d₂ := norm_east
            im_d₁ := by norm_num [west]
            im_d₂ := by norm_num [east]
            re_lt := by norm_num [west, east] }⟩
  · intro i j hij
    have h : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have := div_lt_div_of_pos_right (by linarith : ((i : ℕ) : ℝ) + 1 < ((j : ℕ) : ℝ) + 1) hn
    show ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) - 1 / 2 < ((j : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) - 1 / 2
    linarith
  · intro k
    have hk : ((k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
    have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      linarith
    have h2 : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [abs_lt]
    constructor <;> linarith

variable {n : ℕ} (X : LKConfig n)

/-- The two base points of a configuration are different. -/
theorem d₁_ne_d₂ : X.d₁ ≠ X.d₂ := fun h => X.re_lt.ne (congrArg Complex.re h)

/-- The base points may not be exchanged: `(3 - 4i)/5` lies to the right of `(-3 - 4i)/5`. -/
theorem not_exists_config_swapped : ¬ ∃ X : LKConfig 2, X.d₁ = east ∧ X.d₂ = west := by
  rintro ⟨X, h1, h2⟩
  have := X.re_lt
  rw [h1, h2] at this
  norm_num [west, east] at this

/-- No base point lies above the real axis. -/
theorem not_exists_config_upper : ¬ ∃ X : LKConfig 2, X.d₂ = Complex.I := by
  rintro ⟨X, h⟩
  have := X.im_d₂
  rw [h] at this
  norm_num at this

/-- No base point lies inside the disc. -/
theorem not_exists_config_interior : ¬ ∃ X : LKConfig 2, X.d₁ = -Complex.I / 2 := by
  rintro ⟨X, h⟩
  have := X.norm_d₁
  rw [h] at this
  norm_num at this

/-- No puncture lies on the boundary circle. -/
theorem not_exists_config_boundary_puncture : ¬ ∃ X : LKConfig 1, X.p 0 = 1 := by
  rintro ⟨X, h⟩
  have := X.abs_p_lt 0
  rw [h] at this
  norm_num at this

/-- The punctures are numbered from left to right. -/
theorem p_zero_le (X : LKConfig (n + 1)) (k : Fin (n + 1)) : X.p 0 ≤ X.p k :=
  X.strictMono_p.monotone (Fin.zero_le k)

/-- The punctures are pairwise different. -/
theorem p_injective : Function.Injective X.p := X.strictMono_p.injective

/-- The punctures lie in the open unit disc. -/
theorem p_mem_ball (k : Fin n) : (X.p k : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
  exact X.abs_p_lt k

/-- The base points lie on the unit circle. -/
theorem d_mem_sphere : X.d₁ ∈ Metric.sphere (0 : ℂ) 1 ∧ X.d₂ ∈ Metric.sphere (0 : ℂ) 1 := by
  simp [X.norm_d₁, X.norm_d₂]

/-- A complex number is a puncture exactly when it is one of the `pₖ`. -/
theorem mem_P_iff (z : ℂ) : z ∈ X.P ↔ ∃ k, z = X.p k := by
  simp only [LKConfig.P, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- Each `pₖ` is a puncture. -/
theorem p_mem_P (k : Fin n) : (X.p k : ℂ) ∈ X.P := (mem_P_iff X _).2 ⟨k, rfl⟩

/-- There are exactly `n` punctures. -/
theorem card_P : X.P.card = n := by
  have h : Function.Injective fun k => (X.p k : ℂ) := fun a b hab =>
    X.strictMono_p.injective (Complex.ofReal_injective hab)
  rw [LKConfig.P, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-- The punctures are real. -/
theorem im_eq_zero_of_mem_P (z : ℂ) (hz : z ∈ X.P) : z.im = 0 := by
  obtain ⟨k, rfl⟩ := (mem_P_iff X z).1 hz
  exact Complex.ofReal_im _

/-- The punctures lie in the open unit disc. -/
theorem P_subset_ball : (X.P : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
  intro z hz
  obtain ⟨k, rfl⟩ := (mem_P_iff X z).1 (Finset.mem_coe.1 hz)
  exact p_mem_ball X k

/-- The punctures of the first configuration are `-1/2` and `1/2`. -/
theorem config₂_P : config₂.P = {(-1 / 2 : ℂ), (1 / 2 : ℂ)} := by
  ext z
  rw [mem_P_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · left
      simp [config₂]
    · right
      simp [config₂]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [config₂]⟩
    · exact ⟨1, by simp [config₂]⟩

/-- The punctures of the second configuration are `-1/2`, `0` and `1/2`. -/
theorem config₃_P : config₃.P = {(-1 / 2 : ℂ), (0 : ℂ), (1 / 2 : ℂ)} := by
  ext z
  rw [mem_P_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · left
      simp [config₃]
    · right; left
      simp [config₃]
    · right; right
      simp [config₃]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp [config₃]⟩
    · exact ⟨1, by simp [config₃]⟩
    · exact ⟨2, by simp [config₃]⟩

/-- The two base points of `D ∖ P` lie below the real axis. -/
theorem pt_im_neg : (X.pt₁ : ℂ).im < 0 ∧ (X.pt₂ : ℂ).im < 0 := ⟨X.im_d₁, X.im_d₂⟩

/-- The two base points of `D ∖ P` lie on the boundary circle of the disc. -/
theorem norm_pt : ‖(X.pt₁ : ℂ)‖ = 1 ∧ ‖(X.pt₂ : ℂ)‖ = 1 := ⟨X.norm_d₁, X.norm_d₂⟩

/-- Neither base point of `D ∖ P` is a puncture. -/
theorem pt_notMem_P : (X.pt₁ : ℂ) ∉ X.P ∧ (X.pt₂ : ℂ) ∉ X.P :=
  ⟨fun h => X.pt₁.2.2 (Finset.mem_coe.2 h), fun h => X.pt₂.2.2 (Finset.mem_coe.2 h)⟩

/-- The first base point lies to the left of the second. -/
theorem pt₁_re_lt_pt₂_re : (X.pt₁ : ℂ).re < (X.pt₂ : ℂ).re := X.re_lt

/-- The two base points are different points of `D ∖ P`. -/
theorem pt₁_ne_pt₂ : X.pt₁ ≠ X.pt₂ := fun h =>
  d₁_ne_d₂ X (congrArg Subtype.val h)

/-- In the first configuration the base points are `(-3 - 4i)/5` and `(3 - 4i)/5`. -/
theorem config₂_pt : (config₂.pt₁ : ℂ) = west ∧ (config₂.pt₂ : ℂ) = east := ⟨rfl, rfl⟩

/-- The base point `c₀` is an unordered pair: it is also the pair `{d₂, d₁}`. -/
theorem c₀_eq_mk_swap : X.c₀ = UnorderedConfigTwo.mk X.pt₂ X.pt₁ (pt₁_ne_pt₂ X).symm :=
  Quot.sound rfl

/-- The base point `c₀` is the base point `{d₁, d₂}` of the configuration space of the disc. -/
theorem c₀_eq_configBasepoint :
    X.c₀ = configBasepoint X.P (P_subset_ball X) X.d₁ X.d₂ X.norm_d₁ X.norm_d₂ (d₁_ne_d₂ X) :=
  rfl

/-- Both points of `c₀` lie on the unit circle below the real axis. -/
theorem c₀_points (a b : puncturedDisc X.P) (hab : a ≠ b)
    (h : X.c₀ = UnorderedConfigTwo.mk a b hab) :
    (a : ℂ).im < 0 ∧ (b : ℂ).im < 0 ∧ ‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1 := by
  have h' := Quot.eqvGen_exact h
  have key : ∀ u v : {p : puncturedDisc X.P × puncturedDisc X.P // p.1 ≠ p.2},
      Relation.EqvGen (fun p q : {p : puncturedDisc X.P × puncturedDisc X.P // p.1 ≠ p.2} =>
        q.1 = p.1.swap) u v →
      (((u.1.1 : ℂ).im < 0 ∧ (u.1.2 : ℂ).im < 0 ∧ ‖(u.1.1 : ℂ)‖ = 1 ∧ ‖(u.1.2 : ℂ)‖ = 1) ↔
        ((v.1.1 : ℂ).im < 0 ∧ (v.1.2 : ℂ).im < 0 ∧ ‖(v.1.1 : ℂ)‖ = 1 ∧ ‖(v.1.2 : ℂ)‖ = 1)) := by
    intro u v huv
    induction huv with
    | rel u v h => rw [h]; simp only [Prod.fst_swap, Prod.snd_swap]; tauto
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ h').1 ⟨X.im_d₁, X.im_d₂, X.norm_d₁, X.norm_d₂⟩

/-- The square of the difference of the two points of `c₀` is `(d₁ - d₂)²`, and the product over
the punctures is `∏ (d₁ - p)(d₂ - p)`. -/
theorem discriminant_c₀ : (discriminant X.P X.c₀ : ℂ) = (X.d₁ - X.d₂) ^ 2 ∧
    (punctureProduct X.P X.c₀ : ℂ) = ∏ p ∈ X.P, (X.d₁ - p) * (X.d₂ - p) :=
  ⟨rfl, rfl⟩

end ConfigTests

section GeneratorTests

open BraidGroup

variable {n : ℕ} (X : LKConfig n)

/-- For every puncture `pⱼ` of every configuration there is a loop `ξⱼ` of the kind that defines
the generator `xⱼ`. -/
theorem exists_isPunctureLoop (j : Fin n) : ∃ ξ h, X.IsPunctureLoop j ξ h := by
  classical
  obtain ⟨r, hr, hgap⟩ : ∃ r > 0, ∀ k, k ≠ j → r ≤ |X.p k - X.p j| := by
    by_cases hne : (Finset.univ.erase j).Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ :=
        (Finset.univ.erase j).exists_min_image (fun k => |X.p k - X.p j|) hne
      refine ⟨|X.p k₀ - X.p j|, abs_pos.2 (sub_ne_zero.2 fun h =>
        (Finset.mem_erase.1 hk₀).1 (p_injective X h)), fun k hk =>
        hmin k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)⟩
    · exact ⟨1, one_pos, fun k hk => (hne ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩).elim⟩
  have hgap' : ∀ p' ∈ X.P, p' ≠ (X.p j : ℂ) → r ≤ ‖p' - (X.p j : ℂ)‖ := by
    intro p' hp' hne
    obtain ⟨k, rfl⟩ := (mem_P_iff X p').1 hp'
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hgap k fun hk => hne (by rw [hk])
  obtain ⟨ξ, h, hreg, hφ⟩ := exists_lasso X.P (im_eq_zero_of_mem_P X) (X.p j) (p_mem_P X j)
    (by rw [Complex.norm_real]; exact X.abs_p_lt j) r hr hgap' X.pt₁ X.pt₂ X.norm_d₁ X.norm_d₂
    X.im_d₁ (pt₁_ne_pt₂ X)
  exact ⟨ξ, h, ⟨r, hr, hgap, hreg⟩, hφ _ _ fun _ => rfl⟩

/-- For every configuration there are arcs `τ₁`, `τ₂` of the kind that defines the generator
`y`. -/
theorem exists_isExchangeArcs : ∃ τ₁ τ₂ h, X.IsExchangeArcs τ₁ τ₂ h := by
  obtain ⟨τ₁, τ₂, h, him, hinj, hφ⟩ := exists_exchange X.P (im_eq_zero_of_mem_P X) X.pt₁ X.pt₂
    X.norm_d₁ X.norm_d₂ X.im_d₁ X.im_d₂ X.re_lt
  exact ⟨τ₁, τ₂, h, ⟨him, hinj⟩, hφ _ _ fun _ => rfl⟩

/-- The class of a loop about a puncture is a generator. -/
theorem pointLoopClass_mem_generators (j : Fin n) (ξ : Path X.pt₁ X.pt₁) (h : ∀ s, ξ s ≠ X.pt₂)
    (hξ : X.IsPunctureLoop j ξ h) : X.pointLoopClass ξ h ∈ X.generators :=
  Or.inl ⟨j, ξ, h, hξ, rfl⟩

/-- The class of an exchange of the base points is a generator. -/
theorem exchangeLoopClass_mem_generators (τ₁ : Path X.pt₁ X.pt₂) (τ₂ : Path X.pt₂ X.pt₁)
    (h : ∀ s, τ₁ s ≠ τ₂ s) (hτ : X.IsExchangeArcs τ₁ τ₂ h) :
    X.exchangeLoopClass τ₁ τ₂ h ∈ X.generators :=
  Or.inr ⟨τ₁, τ₂, h, hτ, rfl⟩

/-- The winding homomorphism sends every generator to `q` or to `t`. -/
theorem windingHom_generator (g : FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀)
    (hg : g ∈ X.generators) :
    windingHom X.P X.c₀ g = LKMonomial.q ∨ windingHom X.P X.c₀ g = LKMonomial.t := by
  rcases hg with ⟨j, ξ, h, hξ, rfl⟩ | ⟨τ₁, τ₂, h, hτ, rfl⟩
  · exact Or.inl hξ.2
  · exact Or.inr hτ.2

/-- If there is a puncture, some generator (an `xⱼ`) is sent to `q`. -/
theorem exists_generator_q (j : Fin n) :
    ∃ g ∈ X.generators, windingHom X.P X.c₀ g = LKMonomial.q := by
  obtain ⟨ξ, h, hξ⟩ := exists_isPunctureLoop X j
  exact ⟨_, pointLoopClass_mem_generators X j ξ h hξ, hξ.2⟩

/-- Some generator (`y`) is sent to `t`. -/
theorem exists_generator_t : ∃ g ∈ X.generators, windingHom X.P X.c₀ g = LKMonomial.t := by
  obtain ⟨τ₁, τ₂, h, hτ⟩ := exists_isExchangeArcs X
  exact ⟨_, exchangeLoopClass_mem_generators X τ₁ τ₂ h hτ, hτ.2⟩

/-- The monomials `q` and `t` are different, and neither is the unit. -/
theorem q_ne_t : LKMonomial.q ≠ LKMonomial.t ∧ LKMonomial.q ≠ 1 ∧ LKMonomial.t ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) h)
  · exact one_ne_zero (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) h)
  · exact one_ne_zero (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) h)

/-- The class of a loop about a puncture is never the class of an exchange. -/
theorem pointLoopClass_ne_exchangeLoopClass (j : Fin n) (ξ : Path X.pt₁ X.pt₁)
    (h : ∀ s, ξ s ≠ X.pt₂) (hξ : X.IsPunctureLoop j ξ h) (τ₁ : Path X.pt₁ X.pt₂)
    (τ₂ : Path X.pt₂ X.pt₁) (h' : ∀ s, τ₁ s ≠ τ₂ s) (hτ : X.IsExchangeArcs τ₁ τ₂ h') :
    X.pointLoopClass ξ h ≠ X.exchangeLoopClass τ₁ τ₂ h' := fun e =>
  q_ne_t.1 (by rw [← hξ.2, e, hτ.2])

/-- A loop that stays below the real axis is not a puncture loop: it goes round no puncture. -/
theorem not_isPunctureLoop_of_im_neg (j : Fin n) (ξ : Path X.pt₁ X.pt₁) (h : ∀ s, ξ s ≠ X.pt₂)
    (hlow : ∀ s, (ξ s : ℂ).im < 0) : ¬ X.IsPunctureLoop j ξ h := by
  intro hj
  have key : (Multiplicative.toAdd (windingHom X.P X.c₀ (X.pointLoopClass ξ h))).1 = 0 :=
    windingHom_fst_eq_zero_of_rays X.P X.pt₁ X.pt₂ ξ h (fun p hp s _ => by
      rw [Complex.sub_im, im_eq_zero_of_mem_P X p hp, sub_zero]
      exact hlow s) X.c₀ _ fun _ => rfl
  rw [hj.2] at key
  exact one_ne_zero key

/-- The constant loop is not a puncture loop. -/
theorem not_isPunctureLoop_refl (j : Fin n) (h : ∀ s, Path.refl X.pt₁ s ≠ X.pt₂) :
    ¬ X.IsPunctureLoop j (Path.refl X.pt₁) h :=
  not_isPunctureLoop_of_im_neg X j _ h fun _ => X.im_d₁

/-- A loop is a puncture loop for at most one puncture: the loops that define `xⱼ` and `xₖ` are
different for `j ≠ k`. -/
theorem isPunctureLoop_unique (j k : Fin n) (ξ : Path X.pt₁ X.pt₁) (h : ∀ s, ξ s ≠ X.pt₂)
    (hj : X.IsPunctureLoop j ξ h) (hk : X.IsPunctureLoop k ξ h) : j = k := by
  by_contra hne
  obtain ⟨⟨r, -, hgap, hreg⟩, hφ⟩ := hj
  obtain ⟨⟨r', -, hgap', hreg'⟩, -⟩ := hk
  have aux : ∀ (m i : Fin n) (ρ : ℝ) (s : unitInterval), (∀ k, k ≠ i → ρ ≤ |X.p k - X.p i|) →
      ((ξ s : ℂ).im < 0 ∨ ‖(ξ s : ℂ) - X.p i‖ < ρ) → m ≠ i →
      ((ξ s : ℂ) - X.p m).re = 0 → ((ξ s : ℂ) - X.p m).im < 0 := by
    intro m i ρ s hg hr hmi h0
    rcases hr with hlt | hball
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hlt
    · exfalso
      have h1 := hg m hmi
      have h2 := Complex.abs_re_le_norm ((ξ s : ℂ) - X.p i)
      have h3 : ((ξ s : ℂ) - X.p i).re = X.p m - X.p i := by
        rw [Complex.sub_re, Complex.ofReal_re] at h0 ⊢
        linarith
      rw [h3] at h2
      linarith
  have key : (Multiplicative.toAdd (windingHom X.P X.c₀ (X.pointLoopClass ξ h))).1 = 0 :=
    windingHom_fst_eq_zero_of_rays X.P X.pt₁ X.pt₂ ξ h (fun p hp s h0 => by
      obtain ⟨m, rfl⟩ := (mem_P_iff X p).1 hp
      by_cases hmj : m = j
      · exact aux m k r' s hgap' (hreg' s) (fun e => hne (hmj.symm.trans e)) h0
      · exact aux m j r s hgap (hreg s) hmj h0) X.c₀ _ fun _ => rfl
  rw [hφ] at key
  exact one_ne_zero key

/-- The distance bound on the other punctures, read in the plane. -/
theorem gap_of_abs {j : Fin n} {r : ℝ} (hgap : ∀ k, k ≠ j → r ≤ |X.p k - X.p j|) :
    ∀ z ∈ X.P, z ≠ (X.p j : ℂ) → r ≤ ‖z - (X.p j : ℂ)‖ := by
  intro z hz hne
  obtain ⟨k, rfl⟩ := (mem_P_iff X z).1 hz
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact hgap k fun hk => hne (by rw [hk])

/-- **`xⱼ` is one class.**  Any two loops of the kind that defines `xⱼ` give the same class. -/
theorem pointLoopClass_eq_of_isPunctureLoop (j : Fin n) (ξ ξ' : Path X.pt₁ X.pt₁)
    (h : ∀ s, ξ s ≠ X.pt₂) (h' : ∀ s, ξ' s ≠ X.pt₂) (hξ : X.IsPunctureLoop j ξ h)
    (hξ' : X.IsPunctureLoop j ξ' h') : X.pointLoopClass ξ h = X.pointLoopClass ξ' h' := by
  obtain ⟨⟨r, hr, hgap, hreg⟩, hφ⟩ := hξ
  obtain ⟨⟨r', -, hgap', hreg'⟩, hφ'⟩ := hξ'
  exact fromPath_pairPathPoint_eq_of_im_neg_or_norm_lt X.P (im_eq_zero_of_mem_P X) (X.p j)
    (p_mem_P X j) (by rw [Complex.norm_real]; exact X.abs_p_lt j) X.pt₁ X.pt₂ X.norm_d₂ r r' hr
    (gap_of_abs X hgap) (gap_of_abs X hgap') ξ ξ' h h' hreg hreg' X.c₀ _ _ (fun _ => rfl)
    (fun _ => rfl) hφ hφ'

/-- **`y` is one class.**  Any two exchanges of the kind that defines `y` give the same class. -/
theorem exchangeLoopClass_eq_of_isExchangeArcs (τ₁ τ₁' : Path X.pt₁ X.pt₂)
    (τ₂ τ₂' : Path X.pt₂ X.pt₁) (h : ∀ s, τ₁ s ≠ τ₂ s) (h' : ∀ s, τ₁' s ≠ τ₂' s)
    (hτ : X.IsExchangeArcs τ₁ τ₂ h) (hτ' : X.IsExchangeArcs τ₁' τ₂' h') :
    X.exchangeLoopClass τ₁ τ₂ h = X.exchangeLoopClass τ₁' τ₂' h' :=
  fromPath_pairPath_eq_of_im_neg X.P (im_eq_zero_of_mem_P X) X.pt₁ X.pt₂ τ₁ τ₁' τ₂ τ₂' h h'
    hτ.1.1 hτ'.1.1 X.c₀ _ _ (fun _ => rfl) (fun _ => rfl) hτ.2 hτ'.2

/-- **The `xⱼ` are distinct.**  Loops about different punctures give different classes. -/
theorem pointLoopClass_ne_of_ne (j k : Fin n) (hjk : j ≠ k) (ξ ξ' : Path X.pt₁ X.pt₁)
    (h : ∀ s, ξ s ≠ X.pt₂) (h' : ∀ s, ξ' s ≠ X.pt₂) (hξ : X.IsPunctureLoop j ξ h)
    (hξ' : X.IsPunctureLoop k ξ' h') : X.pointLoopClass ξ h ≠ X.pointLoopClass ξ' h' := by
  obtain ⟨⟨r, -, hgap, hreg⟩, hφ⟩ := hξ
  obtain ⟨⟨r', -, hgap', hreg'⟩, -⟩ := hξ'
  exact fromPath_pairPathPoint_ne_of_ne X.P (im_eq_zero_of_mem_P X) (X.p j) (X.p k)
    (p_mem_P X j) (p_mem_P X k) (fun e => hjk (p_injective X (Complex.ofReal_injective e)))
    X.pt₁ X.pt₂ r r' (gap_of_abs X hgap) (gap_of_abs X hgap') ξ ξ' h h' hreg hreg' X.c₀ _ _
    (fun _ => rfl) (fun _ => rfl) hφ

/-- **`G` has `n + 1` elements**: it is in bijection with the indices of `x₁, …, xₙ` and `y`. -/
theorem nonempty_equiv_generators : Nonempty (Option (Fin n) ≃ X.generators) := by
  choose ξ hξd hξ using exists_isPunctureLoop X
  obtain ⟨τ₁, τ₂, hd, hτ⟩ := exists_isExchangeArcs X
  let g : Option (Fin n) → X.generators := fun o => o.elim
    ⟨_, exchangeLoopClass_mem_generators X τ₁ τ₂ hd hτ⟩
    fun j => ⟨_, pointLoopClass_mem_generators X j (ξ j) (hξd j) (hξ j)⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · rintro (_ | j) (_ | k) e
    · rfl
    · exact absurd (congrArg Subtype.val e).symm
        (pointLoopClass_ne_exchangeLoopClass X k _ _ (hξ k) τ₁ τ₂ hd hτ)
    · exact absurd (congrArg Subtype.val e)
        (pointLoopClass_ne_exchangeLoopClass X j _ _ (hξ j) τ₁ τ₂ hd hτ)
    · by_contra hne
      exact pointLoopClass_ne_of_ne X j k (fun e' => hne (congrArg some e')) _ _ _ _ (hξ j) (hξ k)
        (congrArg Subtype.val e)
  · rintro ⟨x, ⟨j, ξ', h', hξ', rfl⟩ | ⟨τ₁', τ₂', h', hτ', rfl⟩⟩
    · exact ⟨some j, Subtype.ext
        (pointLoopClass_eq_of_isPunctureLoop X j _ ξ' _ h' (hξ j) hξ')⟩
    · exact ⟨none, Subtype.ext
        (exchangeLoopClass_eq_of_isExchangeArcs X τ₁ τ₁' τ₂ τ₂' hd h' hτ hτ')⟩

/-- The number of generators is one more than the number of punctures. -/
theorem natCard_generators : Nat.card X.generators = n + 1 := by
  obtain ⟨e⟩ := nonempty_equiv_generators X
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- The unit is not a generator. -/
theorem one_notMem_generators :
    (1 : FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀) ∉ X.generators := by
  intro h
  rcases windingHom_generator X 1 h with h | h
  · exact q_ne_t.2.1 (h.symm.trans (map_one _))
  · exact q_ne_t.2.2 (h.symm.trans (map_one _))

/-- The inverse of a generator is not a generator. -/
theorem inv_notMem_generators (g : FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀)
    (hg : g ∈ X.generators) : g⁻¹ ∉ X.generators := by
  intro h
  have e1 := windingHom_generator X g hg
  have e2 := windingHom_generator X g⁻¹ h
  have key : ∀ a b : LKMonomial, (a = LKMonomial.q ∨ a = LKMonomial.t) →
      (b = LKMonomial.q ∨ b = LKMonomial.t) → b ≠ a⁻¹ := by
    rintro a b (rfl | rfl) (rfl | rfl) e
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) e) (by
        simp [LKMonomial.t])
  exact key _ _ e1 e2 (map_inv _ _)

/-- The product of two generators is not a generator. -/
theorem mul_notMem_generators
    (g g' : FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀)
    (hg : g ∈ X.generators) (hg' : g' ∈ X.generators) : g * g' ∉ X.generators := by
  intro h
  have e1 := windingHom_generator X g hg
  have e2 := windingHom_generator X g' hg'
  have e3 := windingHom_generator X (g * g') h
  have key : ∀ a b : LKMonomial, (a = LKMonomial.q ∨ a = LKMonomial.t) →
      (b = LKMonomial.q ∨ b = LKMonomial.t) → ¬ (a * b = LKMonomial.q ∨ a * b = LKMonomial.t) := by
    rintro a b (rfl | rfl) (rfl | rfl) (e | e)
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e) (by
        simp [LKMonomial.q, LKMonomial.t])
    · exact absurd (congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).2) e) (by
        simp [LKMonomial.t])
  exact key _ _ e1 e2
    (e3.imp (fun e => (map_mul _ _ _).symm.trans e) fun e => (map_mul _ _ _).symm.trans e)

/-- With at least one puncture there are two different generators. -/
theorem exists_ne_generators (X : LKConfig (n + 1)) :
    ∃ x ∈ X.generators, ∃ y ∈ X.generators, x ≠ y := by
  obtain ⟨x, hx, hxq⟩ := exists_generator_q X 0
  obtain ⟨y, hy, hyt⟩ := exists_generator_t X
  exact ⟨x, hx, y, hy, fun e => q_ne_t.1 (by rw [← hxq, e, hyt])⟩

/-- With at least one puncture the images of the generators generate `⟨q, t⟩`: the winding
homomorphism is onto. -/
theorem windingHom_surjective (X : LKConfig (n + 1)) :
    Function.Surjective (windingHom X.P X.c₀) := by
  obtain ⟨x, -, hxq⟩ := exists_generator_q X 0
  obtain ⟨y, -, hyt⟩ := exists_generator_t X
  intro m
  refine ⟨x ^ (Multiplicative.toAdd m).1 * y ^ (Multiplicative.toAdd m).2, ?_⟩
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) (map_zpow _ _ _) (map_zpow _ _ _))).trans ?_
  rw [hxq, hyt]
  apply Multiplicative.toAdd.injective
  ext <;> simp [LKMonomial.q, LKMonomial.t]

/-- Without punctures every generator is sent to `t`. -/
theorem windingHom_generator_zero (X : LKConfig 0)
    (g : FundamentalGroup (UnorderedConfigTwo (puncturedDisc X.P)) X.c₀)
    (hg : g ∈ X.generators) : windingHom X.P X.c₀ g = LKMonomial.t := by
  rcases hg with ⟨j, -⟩ | ⟨τ₁, τ₂, h, hτ, rfl⟩
  · exact j.elim0
  · exact hτ.2

end GeneratorTests

section StandardForkTests

open BraidGroup

variable {n : ℕ} (X : LKConfig n)

/-- For every configuration and all `j < k` there is a standard fork `F_{j,k}`. -/
theorem exists_isStandard (j k : Fin n) (hjk : j < k) :
    ∃ F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁, Fork.IsStandard X F j k := by
  obtain ⟨F, hF, hF'⟩ := Braid.Fork.exists_below X.P (im_eq_zero_of_mem_P X) (X.p j) (X.p k)
    (p_mem_P X j) (p_mem_P X k) (X.strictMono_p hjk) (X.abs_p_lt j) (X.abs_p_lt k) X.d₁
    X.norm_d₁ X.im_d₁
  exact ⟨F, hjk, hF, hF'⟩

/-- The pairs `(j, k)` for which a standard fork exists are exactly those with `j < k`, so there
is a standard fork for each of the `n (n - 1) / 2` pairs of punctures. -/
theorem exists_isStandard_iff (j k : Fin n) :
    (∃ F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁, Fork.IsStandard X F j k) ↔ j < k :=
  ⟨fun ⟨_, h⟩ => h.1, exists_isStandard X j k⟩

/-- The source's wording gives the same notion: whatever three edges cover the fork `F`, it is
a standard fork `F_{j,k}` exactly when `j < k`, the two tines end at `p_j` and `p_k` in some
order, so that the tine edge has the ends `p_j` and `p_k`, and `F` lies in the closed lower half
plane. -/
theorem isStandard_iff_tine_ends {F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁}
    (j k : Fin n) {z pᵢ pⱼ : ℂ} {handle : Path z X.d₁} {tine₁ : Path z pᵢ} {tine₂ : Path z pⱼ}
    (hE : Braid.IsForkEdges (Metric.closedBall (0 : ℂ) 1) X.P handle tine₁ tine₂)
    (hF : F.carrier = Set.range handle ∪ Set.range tine₁ ∪ Set.range tine₂) :
    Fork.IsStandard X F j k ↔ j < k ∧
      ((pᵢ = X.p j ∧ pⱼ = X.p k) ∨ (pᵢ = X.p k ∧ pⱼ = X.p j)) ∧ ∀ x ∈ F.carrier, x.im ≤ 0 := by
  unfold Fork.IsStandard
  rw [hF, hE.inter_marked, Set.pair_eq_pair_iff]

/-- A fork is standard for at most one pair of indices. -/
theorem isStandard_unique {F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁}
    (j k j' k' : Fin n) (h : Fork.IsStandard X F j k) (h' : Fork.IsStandard X F j' k') :
    j = j' ∧ k = k' := by
  obtain ⟨hjk, hs, -⟩ := h
  obtain ⟨hjk', hs', -⟩ := h'
  have inj : ∀ a b : Fin n, (X.p a : ℂ) = X.p b → a = b := fun a b hab =>
    p_injective X (Complex.ofReal_injective hab)
  rcases Set.pair_eq_pair_iff.1 (hs.symm.trans hs') with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨inj _ _ e1, inj _ _ e2⟩
  · have e1' := inj _ _ e1
    have e2' := inj _ _ e2
    subst e1' e2'
    exact absurd hjk (lt_asymm hjk')

/-- No fork is standard for a pair `(j, j)` or for a pair in the wrong order. -/
theorem not_isStandard_of_le {F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁}
    (j k : Fin n) (hkj : k ≤ j) : ¬ Fork.IsStandard X F j k := fun h => absurd h.1 (not_lt.2 hkj)

/-- A standard fork `F_{j,k}` passes through the punctures `p_j` and `p_k` and through no
other puncture. -/
theorem isStandard_puncture_mem_iff {F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁}
    {j k : Fin n} (h : Fork.IsStandard X F j k) (m : Fin n) :
    (X.p m : ℂ) ∈ F.carrier ↔ m = j ∨ m = k := by
  have hm : (X.p m : ℂ) ∈ F.carrier ↔ (X.p m : ℂ) ∈ F.carrier ∩ (X.P : Set ℂ) :=
    ⟨fun hx => ⟨hx, p_mem_P X m⟩, fun hx => hx.1⟩
  rw [hm, h.2.1, Set.mem_insert_iff, Set.mem_singleton_iff]
  have inj : ∀ a b : Fin n, (X.p a : ℂ) = X.p b ↔ a = b := fun a b =>
    ⟨fun hab => p_injective X (Complex.ofReal_injective hab), fun hab => by rw [hab]⟩
  rw [inj, inj]

/-- A standard fork `F_{j,k}` meets the boundary circle and the punctures exactly in its three
ends: the base point `d₁` and the punctures `p_j` and `p_k`. -/
theorem isStandard_inter_ends {F} {j k : Fin n} (h : Fork.IsStandard X F j k) :
    F.carrier ∩ (Metric.sphere (0 : ℂ) 1 ∪ (X.P : Set ℂ)) =
      {X.d₁, (X.p j : ℂ), (X.p k : ℂ)} := by
  rw [Set.inter_union_distrib_left, F.inter_sphere, h.2.1]
  rfl

/-- A standard fork is based at `d₁` and not at `d₂`: it does not pass through `d₂`. -/
theorem isStandard_d₂_notMem {F} {j k : Fin n} (h : Fork.IsStandard X F j k) :
    X.d₂ ∉ F.carrier := by
  intro h2
  have h3 : X.d₂ ∈ F.carrier ∩ (Metric.sphere (0 : ℂ) 1 ∪ (X.P : Set ℂ)) :=
    ⟨h2, Or.inl (mem_sphere_zero_iff_norm.2 X.norm_d₂)⟩
  rw [isStandard_inter_ends X h] at h3
  rcases h3 with h3 | h3 | h3
  · exact d₁_ne_d₂ X h3.symm
  · have := X.im_d₂
    rw [h3, Complex.ofReal_im] at this
    exact lt_irrefl _ this
  · have := X.im_d₂
    rw [Set.mem_singleton_iff.1 h3, Complex.ofReal_im] at this
    exact lt_irrefl _ this

/-- In the configuration with the three punctures `-1/2`, `0`, `1/2` there is a standard fork
`F_{1,3}`, and every such fork avoids the middle puncture `0`. -/
theorem config₃_isStandard :
    (∃ F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) config₃.P config₃.d₁,
      Fork.IsStandard config₃ F 0 2) ∧
    ∀ F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) config₃.P config₃.d₁,
      Fork.IsStandard config₃ F 0 2 → (0 : ℂ) ∉ F.carrier := by
  refine ⟨exists_isStandard config₃ 0 2 (by decide), fun F h h0 => ?_⟩
  have h1 : ((config₃.p 1 : ℝ) : ℂ) ∈ F.carrier := by
    have e : config₃.p 1 = 0 := by simp [config₃]
    rw [e, Complex.ofReal_zero]
    exact h0
  have h2 := (isStandard_puncture_mem_iff config₃ h 1).1 h1
  revert h2
  decide

/-- A point of the segment from `i/2` to the real point `w` that is a puncture of the first
configuration is the end of the segment. -/
theorem segment_half_I_mem_P (w : ℝ) (s : unitInterval)
    (h : segmentPath (Complex.I / 2) (w : ℂ) s ∈ config₂.P) : s = 1 := by
  have him := im_eq_zero_of_mem_P config₂ _ h
  rw [segmentPath_im] at him
  simp only [Complex.div_ofNat_im, Complex.I_im, Complex.ofReal_im, mul_zero, add_zero] at him
  exact Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)

/-- The fork of the first configuration whose central vertex is `i/2`, with straight handle and
tines: it passes through the upper half plane. -/
noncomputable def upperFork : Braid.Fork (Metric.closedBall (0 : ℂ) 1) config₂.P config₂.d₁ :=
  Braid.Fork.ofSegments config₂.P west (Complex.I / 2) ((-1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
    norm_west (by norm_num) (by rw [Complex.norm_real]; norm_num)
    (by rw [Complex.norm_real]; norm_num) (by rw [config₂_P]; simp) (by rw [config₂_P]; simp)
    (by
      intro s hs
      have him := im_eq_zero_of_mem_P config₂ _ hs
      rw [config₂_P] at hs
      have hre : (segmentPath (Complex.I / 2) west s).re = -1 / 2 ∨
          (segmentPath (Complex.I / 2) west s).re = 1 / 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with hs | hs
        · left; rw [hs]; norm_num
        · right; rw [hs]; norm_num
      rw [segmentPath_im] at him
      rw [segmentPath_re] at hre
      simp only [Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.I_im, Complex.I_re, west,
        zero_div, mul_zero, zero_add] at him hre
      rcases hre with hre | hre <;> linarith [s.2.1, s.2.2])
    (segment_half_I_mem_P _) (segment_half_I_mem_P _)
    (by
      intro s s' h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      rw [segmentPath_re, segmentPath_re] at hre
      rw [segmentPath_im, segmentPath_im] at him
      simp only [Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.I_im, Complex.I_re, west,
        zero_div, mul_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im, add_zero] at him hre
      exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.2.1, s'.2.1]))
    (by
      intro s s' h
      have hre := congrArg Complex.re h
      rw [segmentPath_re, segmentPath_re] at hre
      simp only [Complex.div_ofNat_re, Complex.I_re, west, zero_div, mul_zero, zero_add,
        Complex.ofReal_re] at hre
      exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.2.1, s'.2.1]))
    (by
      intro s s' h
      have hre := congrArg Complex.re h
      rw [segmentPath_re, segmentPath_re] at hre
      simp only [Complex.div_ofNat_re, Complex.I_re, zero_div, mul_zero, zero_add,
        Complex.ofReal_re] at hre
      exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.2.1, s'.2.1]))

/-- The fork through `i/2` meets the punctures of the first configuration in both of them, as
the standard fork `F_{1,2}` does. -/
theorem upperFork_inter_P :
    upperFork.carrier ∩ (config₂.P : Set ℂ) = {(config₂.p 0 : ℂ), (config₂.p 1 : ℂ)} := by
  unfold upperFork
  rw [Braid.Fork.ofSegments_inter_marked]
  simp [config₂]

/-- The fork through `i/2` is not standard, although it joins the same punctures as the standard
fork `F_{1,2}`: it leaves the closed lower half plane. -/
theorem upperFork_not_isStandard (j k : Fin 2) : ¬ Fork.IsStandard config₂ upperFork j k := by
  intro h
  have h1 := h.2.2 (Complex.I / 2)
    (Or.inl (Or.inl ⟨0, (segmentPath (Complex.I / 2) west).source⟩))
  have h2 : (Complex.I / 2).im = 1 / 2 := by simp
  linarith

/-- Joining `p_j` and `p_k` does not make a fork standard: a fork of some configuration with two
punctures meets the punctures exactly in `p₁` and `p₂` and is not the standard fork `F_{1,2}`. -/
theorem exists_inter_P_not_isStandard :
    ∃ (X : LKConfig 2) (F : Braid.Fork (Metric.closedBall (0 : ℂ) 1) X.P X.d₁),
      F.carrier ∩ (X.P : Set ℂ) = {(X.p 0 : ℂ), (X.p 1 : ℂ)} ∧ ¬ Fork.IsStandard X F 0 1 :=
  ⟨config₂, upperFork, upperFork_inter_P, upperFork_not_isStandard 0 1⟩

end StandardForkTests

end LKConfigSanity
