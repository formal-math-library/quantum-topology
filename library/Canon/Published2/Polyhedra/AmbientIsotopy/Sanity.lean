import Canon.Published2.LevelIsotopy
import Canon.Published2.Polyhedra.AmbientIsotopy
import Canon.StatementNotions.PLHomeo.Sanity

/-!
# Tests for piecewise-linear ambient isotopy

It is an equivalence relation.  Translations are isotopies of the whole space, and on the line a
point can be pushed about inside an interval.  Nothing changes outside the support, isotopic sets
are piecewise-linearly homeomorphic, and the isotopy is one of topological spaces.  The two
half-lines from the origin are not isotopic in the line, although a reflection exchanges them.
-/

namespace Published2.AmbientIsotopyTests

open Polyhedra PLBlob Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B P Q R : Set E}

/-- Every set is isotopic to itself. -/
theorem ambientIsotopicIn_refl (B P : Set E) : AmbientIsotopicIn B P P :=
  ⟨.refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- An isotopy can be inverted. -/
theorem ambientIsotopicIn_symm (h : AmbientIsotopicIn B P Q) : AmbientIsotopicIn B Q P := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have h1' (p) : (H.symm p).1.1 = p.1.1 := by
    rw [← h1 (H.symm p), H.apply_symm_apply]
  refine ⟨H.symm, h1', fun p hp => ?_, fun p hp => ?_⟩
  · conv_lhs => rw [← h2 p hp, H.symm_apply_apply]
  · rw [h3 _ ((h1' p).trans hp), H.apply_symm_apply]

/-- Isotopies can be composed. -/
theorem ambientIsotopicIn_trans (h : AmbientIsotopicIn B P Q) (h' : AmbientIsotopicIn B Q R) :
    AmbientIsotopicIn B P R := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', h2', h3'⟩ := h'
  refine ⟨H.trans H', fun p => (h1' _).trans (h1 p), fun p hp => ?_, fun p hp => ?_⟩
  · rw [PLHomeo.trans_apply, h2 p hp, h2' p hp]
  · exact (h3 p hp).trans (h3' _ ((h1 p).trans hp))

/-- Nothing changes outside the support. -/
theorem diff_eq_of_ambientIsotopicIn (h : AmbientIsotopicIn B P Q) : P \ B = Q \ B := by
  obtain ⟨H, -, h2, h3⟩ := h
  ext x
  refine and_congr_left fun hx => ?_
  have := h3 ⟨(1, x), right_mem_Icc.2 zero_le_one, mem_univ x⟩ rfl
  rwa [h2 _ (.inr hx)] at this

/-- A subset, moved to the level `1` of the cylinder. -/
noncomputable def liftOne (P : Set E) : PLHomeo P (({1} : Set ℝ) ×ˢ P) :=
  .ofAffine ((AffineMap.const ℝ E (1 : ℝ)).prod (.id ℝ E)) (LinearMap.snd ℝ ℝ E).toAffineMap
    (continuous_const.prodMk continuous_id) continuous_snd (fun _ hx => ⟨rfl, hx⟩)
    (fun _ hx => hx.2) (fun _ _ => rfl) fun _ hx => Prod.ext hx.1.symm rfl

/-- Isotopic sets are piecewise-linearly homeomorphic. -/
theorem nonempty_plHomeo_of_ambientIsotopicIn (h : AmbientIsotopicIn B P Q) :
    Nonempty (PLHomeo P Q) := by
  obtain ⟨H, h1, -, h3⟩ := h
  have hC (P : Set E) : ({1} : Set ℝ) ×ˢ P ⊆ Icc 0 1 ×ˢ univ :=
    prod_mono (singleton_subset_iff.2 (right_mem_Icc.2 zero_le_one)) (subset_univ P)
  refine ⟨(liftOne P).trans ((H.restrict (hC P) (hC Q) fun p => ?_).trans (liftOne Q).symm)⟩
  have h1' := h1 p
  exact ⟨fun hp => ⟨h1'.trans hp.1, (h3 p hp.1).1 hp.2⟩, fun hp =>
    ⟨h1'.symm.trans hp.1, (h3 p (h1'.symm.trans hp.1)).2 hp.2⟩⟩

/-- The isotopy is one of topological spaces: it leads from the identity to a homeomorphism that
carries the one set to the other, relative to the complement of the support. -/
theorem exists_levelIsotopicRel_of_ambientIsotopicIn (h : AmbientIsotopicIn B P Q) :
    ∃ f : E ≃ₜ E, LevelIsotopicRel Bᶜ (.refl E) f ∧ f '' P = Q := by
  obtain ⟨H, h1, h2, h3⟩ := h
  let e : unitInterval × E ≃ₜ (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × E)) :=
    { toFun := fun p => ⟨(p.1, p.2), p.1.2, mem_univ _⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1' (p) : (H.symm p).1.1 = p.1.1 := by
    rw [← h1 (H.symm p), H.apply_symm_apply]
  have he (p : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × E))) (hp : p.1.1 = 1) : e (1, p.1.2) = p :=
    Subtype.ext (Prod.ext hp.symm rfl)
  let f : E ≃ₜ E :=
    { toFun := fun x => (H (e (1, x))).1.2
      invFun := fun x => (H.symm (e (1, x))).1.2
      left_inv := fun x => by
        beta_reduce
        rw [he _ (h1 _), H.symm_apply_apply]
        rfl
      right_inv := fun x => by
        beta_reduce
        rw [he _ (h1' _), H.apply_symm_apply]
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨f, ⟨fun t x => (H (e (t, x))).1.2, ?_, ?_, rfl, fun t x hx => ?_⟩, ?_⟩
  · have h : (fun p : unitInterval × E => (p.1, (H (e (p.1, p.2))).1.2)) =
        e.trans (H.toHomeomorph.trans e.symm) :=
      funext fun p => Prod.ext (Subtype.ext (h1 (e p)).symm) rfl
    rw [IsLevelIsotopy, h]
    exact Homeomorph.isHomeomorph _
  · funext x
    exact congrArg (fun p => p.1.2) (h2 (e (0, x)) (.inl rfl))
  · exact congrArg (fun p => p.1.2) (h2 (e (t, x)) (.inr hx))
  · ext y
    refine ⟨?_, fun hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (h3 (e (1, x)) rfl).1 hx
    · refine (h3 (e (1, f.symm y)) rfl).2 ?_
      change f (f.symm y) ∈ Q
      rwa [f.apply_symm_apply]

/-- **Example.**  A translation is an isotopy. -/
theorem ambientIsotopicIn_image_add (v : E) (P : Set E) :
    AmbientIsotopicIn univ P ((v + ·) '' P) := by
  let a (v : E) : ℝ × E →L[ℝ] ℝ × E :=
    .prod (.fst ℝ ℝ E) ((ContinuousLinearMap.fst ℝ ℝ E).smulRight v + .snd ℝ ℝ E)
  have ha (v : E) : MapsTo (a v) (Icc (0 : ℝ) 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨.ofAffine (a v).toAffineMap (a (-v)).toAffineMap (a v).continuous (a (-v)).continuous
    (ha v) (ha (-v)) (fun p _ => ?_) fun p _ => ?_, fun p => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact Prod.ext rfl (by simp [a])
  · exact Prod.ext rfl (by simp [a])
  · refine Subtype.ext (Prod.ext rfl ?_)
    have := hp.resolve_right (not_not_intro (mem_univ _))
    simp [a, this]
  · simp [a, hp]

/-- Non-example.  A segment is not isotopic to an arc of a parabola. -/
theorem not_ambientIsotopicIn_parabola :
    ¬ AmbientIsotopicIn univ PLHomeoSanity.parabola (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) := fun h => by
  obtain ⟨e⟩ := nonempty_plHomeo_of_ambientIsotopicIn h
  let f : PLHomeo (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (Icc (0 : ℝ) 1) :=
    .ofAffine (LinearMap.fst ℝ ℝ ℝ).toAffineMap (LinearMap.inl ℝ ℝ ℝ).toAffineMap continuous_fst
      (continuous_id.prodMk continuous_const) (fun _ h => h.1) (fun _ h => ⟨h, rfl⟩)
      (fun _ h => Prod.ext rfl h.2.symm) fun _ _ => rfl
  exact PLHomeoSanity.isEmpty_parabola.false (e.trans f)

/-- At the time `t` the push of the line moves the point `0` to `t / 2`. -/
noncomputable def push (t x : ℝ) : ℝ :=
  max x (min (x + t / 2) (min ((3 * x + 1) / 2) ((x + 1) / 2)))

/-- The inverse of the push. -/
noncomputable def pull (t x : ℝ) : ℝ :=
  min x (max (x - t / 2) (max ((2 * x - 1) / 3) (2 * x - 1)))

theorem pull_push {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pull t (push t x) = x := by
  grind [push, pull, ht.1, ht.2]

theorem push_pull {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : push t (pull t x) = x := by
  grind [push, pull, ht.1, ht.2]

/-- A continuous map that is one of finitely many affine maps at every point is piecewise linear. -/
theorem isPL_of_forall_exists {C D : Set E} {k : C → D} (hk : Continuous k)
    (A : Finset (E →ᵃ[ℝ] E)) (h : ∀ p, ∃ a ∈ A, (k p : E) = a p) : IsPL k :=
  isPL_iff.2 ⟨hk, fun _ => ⟨univ, Filter.univ_mem, A, fun q _ => h q⟩⟩

/-- **Example.**  On the line the point `0` can be pushed to `1 / 2` inside the interval between
`-1` and `1`. -/
theorem ambientIsotopicIn_point : AmbientIsotopicIn (Ioo (-1) 1) {(0 : ℝ)} {1 / 2} := by
  have hm (f : ℝ → ℝ → ℝ) : MapsTo (fun p : ℝ × ℝ => (p.1, f p.1 p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc 0 1 ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  let a (α β γ : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    ((LinearMap.fst ℝ ℝ ℝ).prod (α • LinearMap.fst ℝ ℝ ℝ + β • LinearMap.snd ℝ ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (0, γ)
  have ha (α β γ : ℝ) (p : ℝ × ℝ) : a α β γ p = (p.1, α * p.1 + β * p.2 + γ) := by simp [a]
  have hpush : Continuous ((hm push).restrict _ _ _) :=
    Continuous.restrict _ (by unfold push; fun_prop)
  have hpull : Continuous ((hm pull).restrict _ _ _) :=
    Continuous.restrict _ (by unfold pull; fun_prop)
  classical
  refine ⟨⟨⟨⟨(hm push).restrict _ _ _, (hm pull).restrict _ _ _, fun p => ?_, fun p => ?_⟩, hpush,
    hpull⟩, isPL_of_forall_exists hpush
      {a 0 1 0, a (1 / 2) 1 0, a 0 (3 / 2) (1 / 2), a 0 (1 / 2) (1 / 2)} fun p => ?_,
    isPL_of_forall_exists hpull {a 0 1 0, a (-1 / 2) 1 0, a 0 (2 / 3) (-1 / 3), a 0 2 (-1)}
      fun p => ?_⟩, fun p => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact Subtype.ext (Prod.ext rfl (pull_push p.2.1))
  · exact Subtype.ext (Prod.ext rfl (push_pull p.2.1))
  · have : push p.1.1 p.1.2 = p.1.2 ∨ push p.1.1 p.1.2 = p.1.2 + p.1.1 / 2 ∨
        push p.1.1 p.1.2 = (3 * p.1.2 + 1) / 2 ∨ push p.1.1 p.1.2 = (p.1.2 + 1) / 2 := by
      grind [push]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ha]
    exact this.imp (fun h => Prod.ext rfl (h.trans (by ring))) (.imp
      (fun h => Prod.ext rfl (h.trans (by ring))) (.imp
      (fun h => Prod.ext rfl (h.trans (by ring))) (fun h => Prod.ext rfl (h.trans (by ring)))))
  · have : pull p.1.1 p.1.2 = p.1.2 ∨ pull p.1.1 p.1.2 = p.1.2 - p.1.1 / 2 ∨
        pull p.1.1 p.1.2 = (2 * p.1.2 - 1) / 3 ∨ pull p.1.1 p.1.2 = 2 * p.1.2 - 1 := by
      grind [pull]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ha]
    exact this.imp (fun h => Prod.ext rfl (h.trans (by ring))) (.imp
      (fun h => Prod.ext rfl (h.trans (by ring))) (.imp
      (fun h => Prod.ext rfl (h.trans (by ring))) (fun h => Prod.ext rfl (h.trans (by ring)))))
  · refine Subtype.ext (Prod.ext rfl ?_)
    have h : p.1.1 = 0 ∨ p.1.2 ≤ -1 ∨ 1 ≤ p.1.2 := by simpa [Ioo, or_iff_not_imp_left] using hp
    change push p.1.1 p.1.2 = p.1.2
    grind [push]
  · change p.1.2 = 0 ↔ push p.1.1 p.1.2 = 1 / 2
    rw [hp]
    refine ⟨fun h => by norm_num [h, push], fun h => ?_⟩
    rw [← pull_push (right_mem_Icc.2 zero_le_one) (x := p.1.2), h]
    norm_num [pull]

/-- Non-example.  The two half-lines from the origin are not isotopic in the line. -/
theorem not_ambientIsotopicIn_Iic : ¬ AmbientIsotopicIn univ (Ici (0 : ℝ)) (Iic 0) := by
  rintro ⟨H, h1, h2, h3⟩
  let c (t : unitInterval) (x : ℝ) : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) :=
    ⟨(t, x), t.2, mem_univ x⟩
  have hc (x : ℝ) : Continuous fun t => (H (c t x)).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp ((map_continuous H).comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)))
  have key (x : ℝ) (hx : 0 < x) : (H (c 1 0)).1.2 < (H (c 1 x)).1.2 := by
    by_contra! h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge ((hc x).sub (hc 0)) ⟨1, sub_nonpos.2 h⟩
      ⟨0, by
        change 0 ≤ (H (c 0 x)).1.2 - (H (c 0 0)).1.2
        rw [h2 _ (.inl rfl), h2 _ (.inl rfl)]
        exact sub_nonneg.2 hx.le⟩
    have := EquivLike.injective H (Subtype.ext (Prod.ext ((h1 (c t x)).trans (h1 (c t 0)).symm)
      (sub_eq_zero.1 ht)))
    exact hx.ne' (congrArg (fun p => p.1.2) this)
  have h0 : (H (c 1 0)).1.2 ≤ 0 := (h3 (c 1 0) rfl).1 (mem_Ici.2 le_rfl)
  obtain ⟨p, hp⟩ := EquivLike.surjective H (c 1 ((H (c 1 0)).1.2 - 1))
  have hp1 : p.1.1 = 1 := (h1 p).symm.trans (congrArg (fun p => p.1.1) hp)
  have hp2 : (H p).1.2 = (H (c 1 0)).1.2 - 1 := congrArg (fun p => p.1.2) hp
  have hpc : p = c 1 p.1.2 := Subtype.ext (Prod.ext hp1 rfl)
  obtain h | h := (mem_Ici.1 ((h3 p hp1).2 (hp2.trans_le (by linarith)))).eq_or_lt
  · rw [hpc, ← h] at hp2
    linarith
  · have := key _ h
    rw [← hpc] at this
    linarith

end Published2.AmbientIsotopyTests
