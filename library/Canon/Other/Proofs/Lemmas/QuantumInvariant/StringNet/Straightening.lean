import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Extension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.RadialChains

/-!
# Contracted chains and extensions

When all chains of a graph are straight and contracting them leaves an annulus graph extended
along the rays of its legs, the graph has the class of that annulus graph: the extension is undone
by an isotopy.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- An increasing radius from the squeezed outer circle gives an extension there. -/
theorem isExtension_two {lam : ℝ} {ρ N : ℝ → ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1)
    (hρ : IsRadiusChange ρ) (h1 : ρ 1 = 1) (hs : N lam = ρ 2) (he : N 1 = 2)
    (hc : ContinuousOn N (Icc lam 1)) (hm : StrictMonoOn N (Icc lam 1)) :
    IsExtension 2 lam ρ N := by
  have hmem := left_mem_Icc.2 hl.2
  have h12 : ρ 1 < ρ 2 := hρ.strictMono one_lt_two
  refine ⟨.inr rfl, hl, hρ, by norm_num [h1], hs, he, hc, hm.injOn, fun t ht => ?_,
    fun t ht r hr => ?_, fun t ht => ?_⟩
  · have h := hm.monotoneOn hmem ⟨ht.1, ht.2.le⟩ ht.1
    exact ⟨by linarith, he ▸ hm ⟨ht.1, ht.2.le⟩ (right_mem_Icc.2 hl.2) ht.2⟩
  · have h := hm hmem ⟨ht.1.le, ht.2⟩ ht.1
    have := hρ.strictMono hr.2
    intro e; linarith
  · have h := hm hmem ⟨ht.1.le, ht.2.le⟩ ht.1
    exact ⟨fun e => by linarith, fun e => by linarith⟩

/-- A decreasing radius from the squeezed inner circle gives an extension there. -/
theorem isExtension_one {lam : ℝ} {ρ N : ℝ → ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1)
    (hρ : IsRadiusChange ρ) (h2 : ρ 2 = 2) (hs : N lam = ρ 1) (he : N 1 = 1)
    (hc : ContinuousOn N (Icc lam 1)) (hm : StrictAntiOn N (Icc lam 1)) :
    IsExtension 1 lam ρ N := by
  have hmem := left_mem_Icc.2 hl.2
  have h12 : ρ 1 < ρ 2 := hρ.strictMono one_lt_two
  refine ⟨.inl rfl, hl, hρ, by norm_num [h2], hs, he, hc, hm.injOn, fun t ht => ?_,
    fun t ht r hr => ?_, fun t ht => ?_⟩
  · have h := hm.antitoneOn hmem ⟨ht.1, ht.2.le⟩ ht.1
    exact ⟨he ▸ hm ⟨ht.1, ht.2.le⟩ (right_mem_Icc.2 hl.2) ht.2, by linarith⟩
  · have h := hm hmem ⟨ht.1.le, ht.2⟩ ht.1
    have := hρ.strictMono hr.1
    intro e; linarith
  · have h := hm hmem ⟨ht.1.le, ht.2.le⟩ ht.1
    exact ⟨fun e => by linarith, fun e => by linarith⟩

theorem strictMonoOn_interpolate {f g : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s)
    (hg : StrictMonoOn g s) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (1 - τ) * f t + τ * g t) s := fun a ha b hb hab => by
  have h1 := mul_le_mul_of_nonneg_left (hf ha hb hab).le (sub_nonneg.2 hτ.2)
  have h2 := mul_le_mul_of_nonneg_left (hg ha hb hab).le hτ.1
  rcases eq_or_lt_of_le hτ.1 with h | h
  · subst h; simpa using hf ha hb hab
  · have := mul_lt_mul_of_pos_left (hg ha hb hab) h
    show (1 - τ) * f a + τ * g a < (1 - τ) * f b + τ * g b
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {V W : BoundaryValue Circle C} (k : Type w) [Field k] [Preadditive C]
  [Linear k C] (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))

/-- An extension by nothing has the class of the graph. -/
theorem toSpace_extendGraph_one {r₀ lam : ℝ} {ρ N : ℝ → ℝ} (h : IsExtension r₀ lam ρ N)
    (hl : lam = 1) (hρ : ∀ r ∈ Icc (1 : ℝ) 2, ρ r = r) :
    toSpace k _ _ _ (extendGraph G h) = toSpace k _ _ _ G := by
  subst hl
  obtain ⟨r⟩ := extendGraph_one G h hρ
  exact (toSpace_eq_of_reindexing k G _ r).symm

/-- An extension at the outer circle from `3/2` is isotopic to the graph. -/
theorem toSpace_extendGraph_outer {N : ℝ → ℝ} (hc : Continuous N)
    (hm : StrictMonoOn N (Icc (1 / 4) 1)) (h : IsExtension 2 (1 / 4) innerRadius N) :
    toSpace k _ _ _ (extendGraph G h) = toSpace k _ _ _ G := by
  have hr := isRadiusChange_innerRadius
  obtain ⟨-, -, hi1, hi2⟩ := innerRadius_mem (r := 0)
  let lin : ℝ → ℝ := fun t => 2 - 2 * (1 - t) / 3
  have hlin : StrictMono lin := fun a b hab => by simp only [lin]; linarith
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsExtension 2 (1 / 4) innerRadius fun t => (1 - τ) * N t + τ * lin t := fun τ hτ =>
    isExtension_two ⟨by norm_num, by norm_num⟩ hr hi1
      (by rw [h.start, hi2]; simp only [lin]; ring) (by rw [h.stop]; simp only [lin]; ring)
      (by fun_prop) (strictMonoOn_interpolate hm (hlin.strictMonoOn _) hτ)
  have hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsExtension 2 (1 / 4 + 3 / 4 * τ)
      (fun r => (1 - (1 - τ)) * r + (1 - τ) * innerRadius r) lin := fun τ hτ =>
    isExtension_two ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (hr.interpolate ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) (by rw [hi1]; ring)
      (by rw [hi2]; simp only [lin]; ring) (by simp [lin]) (by fun_prop) (hlin.strictMonoOn _)
  have e1 := toSpace_extendGraph_eq G k hA continuousOn_const
    ((continuous_radialMap hr).comp continuous_snd) continuous_const (by fun_prop)
  have hρc : Continuous fun x : ℝ × ℂ =>
      radialMap (fun r => (1 - (1 - x.1)) * r + (1 - x.1) * innerRadius r) x.2 :=
    (continuous_radialMap_interpolate hr).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have e2 := toSpace_extendGraph_eq G k hB (by fun_prop) hρc (by fun_prop) (by fun_prop)
  have key : ∀ {lam lam' : ℝ} {ρ ρ' N N' : ℝ → ℝ} (h : IsExtension 2 lam ρ N)
      (h' : IsExtension 2 lam' ρ' N'), lam = lam' → ρ = ρ' → N = N' →
      toSpace k _ _ _ (extendGraph G h) = toSpace k _ _ _ (extendGraph G h') := by
    intro lam lam' ρ ρ' N N' h h' e1 e2 e3
    subst e1 e2 e3
    rfl
  exact (key h (hA 0 (left_mem_Icc.2 zero_le_one)) rfl rfl (by funext t; simp)).trans
    (e1.trans ((key (hA 1 (right_mem_Icc.2 zero_le_one)) (hB 0 (left_mem_Icc.2 zero_le_one))
      (by norm_num) (by funext r; ring) (by funext t; simp)).trans
      (e2.trans (toSpace_extendGraph_one k G _ (by norm_num) fun r _ => by ring))))

/-- An extension at the inner circle from `7/4` is isotopic to the graph. -/
theorem toSpace_extendGraph_inner {N : ℝ → ℝ} (hc : Continuous N)
    (hm : StrictAntiOn N (Icc (1 / 4) 1)) (h : IsExtension 1 (1 / 4) outerRadius N) :
    toSpace k _ _ _ (extendGraph G h) = toSpace k _ _ _ G := by
  have hr := isRadiusChange_outerRadius
  obtain ⟨-, -, ho1, ho2⟩ := outerRadius_mem (r := 0)
  let lin : ℝ → ℝ := fun t => 2 - t
  have hlin : StrictAnti lin := fun a b hab => by simp only [lin]; linarith
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsExtension 1 (1 / 4) outerRadius fun t => (1 - τ) * N t + τ * lin t := fun τ hτ =>
    isExtension_one ⟨by norm_num, by norm_num⟩ hr ho2
      (by rw [h.start, ho1]; simp only [lin]; ring) (by rw [h.stop]; simp only [lin]; ring)
      (by fun_prop) fun a ha b hb hab => by
        have := strictMonoOn_interpolate (f := fun t => -N t) (g := fun t => -lin t) hm.neg
          ((hlin.strictAntiOn _).neg) hτ ha hb hab
        simp only at this ⊢
        linarith
  have hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsExtension 1 (1 / 4 + 3 / 4 * τ)
      (fun r => (1 - (1 - τ)) * r + (1 - τ) * outerRadius r) lin := fun τ hτ =>
    isExtension_one ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (hr.interpolate ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) (by rw [ho2]; ring)
      (by rw [ho1]; simp only [lin]; ring) (by simp [lin]; norm_num) (by fun_prop)
      (hlin.strictAntiOn _)
  have e1 := toSpace_extendGraph_eq G k hA continuousOn_const
    ((continuous_radialMap hr).comp continuous_snd) continuous_const (by fun_prop)
  have hρc : Continuous fun x : ℝ × ℂ =>
      radialMap (fun r => (1 - (1 - x.1)) * r + (1 - x.1) * outerRadius r) x.2 :=
    (continuous_radialMap_interpolate hr).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have e2 := toSpace_extendGraph_eq G k hB (by fun_prop) hρc (by fun_prop) (by fun_prop)
  have key : ∀ {lam lam' : ℝ} {ρ ρ' N N' : ℝ → ℝ} (h : IsExtension 1 lam ρ N)
      (h' : IsExtension 1 lam' ρ' N'), lam = lam' → ρ = ρ' → N = N' →
      toSpace k _ _ _ (extendGraph G h) = toSpace k _ _ _ (extendGraph G h') := by
    intro lam lam' ρ ρ' N N' h h' e1 e2 e3
    subst e1 e2 e3
    rfl
  exact (key h (hA 0 (left_mem_Icc.2 zero_le_one)) rfl rfl (by funext t; simp)).trans
    (e1.trans ((key (hA 1 (right_mem_Icc.2 zero_le_one)) (hB 0 (left_mem_Icc.2 zero_le_one))
      (by norm_num) (by funext r; ring) (by funext t; simp)).trans
      (e2.trans (toSpace_extendGraph_one k G _ (by norm_num) fun r _ => by ring))))

variable {G}

/-- A graph whose chains are straight and leave an extension of `G` has the class of that
extension. -/
theorem toSpace_eq_extendGraph {Γ : ColouredGraph SurfaceOrientation.plane annulus
    (annulusValue V W)} {ι : Type} [Fintype ι] [DecidableEq ι] (D : Chains Γ ι)
    (hD : ∀ x, ∃ R δ, IsStraightChain D x R δ)
    (vi : Fin G.numVertices → Fin Γ.numVertices) (ei : Fin G.numEdges → Fin Γ.numEdges)
    (hvi : Injective vi) (hei : Injective ei)
    (hvk : ∀ v x, vi v ≠ D.near x ∧ vi v ≠ D.far x)
    (hek : ∀ e x, ei e ≠ D.mid x ∧ ei e ≠ D.last x)
    (hvs : ∀ w, (∃ v, vi v = w) ∨ ∃ x, w = D.near x ∨ w = D.far x)
    (hes : ∀ f, (∃ e, ei e = f) ∨ ∃ x, f = D.mid x ∨ f = D.last x)
    {r₀ lam : ℝ} {ρ N : ℝ → ℝ} (h : IsExtension r₀ lam ρ N)
    (hv : ∀ v, Γ.vertex (vi v) = radialMap ρ (G.vertex v))
    (hcol : ∀ e, Γ.colour (ei e) = G.colour e)
    (hhe : ∀ v, Γ.halfEdges (vi v) = (G.halfEdges v).map fun a => (ei a.1, a.2))
    (hvc : ∀ v, ∃ he : G.ends v = Γ.ends (vi v),
      G.vertexColour v ≫ eqToHom (congrArg (endsObject id) he) = Γ.vertexColour (vi v))
    (hedge : ∀ e, EqOn (D.path Finset.univ (ei e)) (extendPath G r₀ lam ρ N e) (Icc 0 1)) :
    toSpace k _ _ _ Γ = toSpace k _ _ _ (extendGraph G h) := by
  exact D.toSpace_eq_of_contract (H := extendGraph G h) k hD vi ei hvi hei hvk hek hvs hes hv hcol
    hhe hvc hedge

end Canon.StringNet
